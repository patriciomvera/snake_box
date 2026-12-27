import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s25846 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1105972) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 11543150636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972619) (lf 138001058430984) (lf 14966972619) (lf 14966972619)) (node (lf 2056413) (lf 104462731952136) (lf 2056413) (lf 2056413))) (node (node (lf 1400971) (lf 123151745466379) (lf 1400971) (lf 1400971)) (node (lf 91880723694654925561987088) (lf 1026937269984591924) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232909840411) (lf 16845553686) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260711) (lf 7010456383720266088468) (lf 3260711) (lf 3260711))) (node (node (lf 117108525670547) (lf 85767678754844) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559197) (lf 125356808634426) (lf 12953559197) (lf 12953559197)) (node (lf 1099008066820260036) (lf 1130511270018580522) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440993) (lf 101166478606368) (lf 3440993) (lf 3440993))) (node (node (lf 121506572230797) (lf 864791188308672552) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276495052932) (lf 8486529211176512684116) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1007735) (lf 138003608305758) (lf 1007735) (lf 1007735)) (node (lf 10469212171) (lf 118760007204926) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1204363) (lf 100064887128118) (lf 1204363) (lf 1204363)) (node (lf 58827831894059) (lf 900814490588217388) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933972254741) (lf 134702523580428) (lf 48933972254741) (lf 48933972254741)) (node (lf 3449251) (lf 8191327221019652587528) (lf 3449251) (lf 3449251))) (node (node (lf 81605370723245044590002182) (lf 14630838362) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 1026943867054456884) (lf 12282388627) (lf 12282388627)) (node (lf 15101304989) (lf 134702523695130) (lf 15101304989) (lf 15101304989)) (node (lf 3359031) (lf 7305793440084505690132) (lf 3359031) (lf 3359031))) (node (node (lf 819742003734659206) (lf 954848890023739420) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7084410014100092207262) (lf 981890278997311552) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 131407143297191) (lf 1130525564072607792) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539307) (lf 12349390886) (lf 3539307) (lf 3539307))) (node (node (lf 6375596055) (lf 105558888153128) (lf 6375596055) (lf 6375596055)) (node (lf 8486430125394151096454) (lf 1035951066443415638) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056439) (lf 81372987424776) (lf 2056439) (lf 2056439)) (node (lf 125351036780555) (lf 14496366680) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 9463472261) (lf 1035933476472012864) (lf 9463472261) (lf 9463472261)) (node (lf 3288702989) (lf 123156845821996) (lf 3288702989) (lf 3288702989)) (node (lf 52232775720983) (lf 1103475377126588436) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 828747003226963980) (lf 3244303) (lf 3244303))) (node (node (lf 1187857) (lf 15301640203) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 837769593363054646) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843297) (lf 138000118136864) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 7453250300183650320406) (lf 3440961) (lf 3440961))) (node (node (lf 118759605043336) (lf 8486529180390187106332) (lf 118759605043336) (lf 118759605043336)) (node (lf 106115624304816) (lf 9150539933640156676168) (lf 106115624304816) (lf 106115624304816)) (node (lf 66527500509225) (lf 1130525565012131902) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506553) (lf 7305703380186586021930) (lf 3506553) (lf 3506553))) (node (node (lf 1335331) (lf 119852807929896) (lf 1335331) (lf 1335331)) (node (lf 12101532535098123517960) (lf 1117012562409242714) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2040053) (lf 747672307484590088) (lf 2040053) (lf 2040053)) (lf 864785690750451723))) (node (node (node (lf 1122313) (lf 13422911560) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 12214255668) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769429) (lf 137998775877654) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 8191120057635816423436) (lf 3277083) (lf 3277083))) (node (node (lf 5570224147) (lf 774704900767809564) (lf 5570224147) (lf 5570224147)) (node (lf 34638576115739) (lf 119858981978166) (lf 34638576115739) (lf 34638576115739)) (node (lf 6913024035) (lf 134702523793446) (lf 6913024035) (lf 6913024035)) (node (lf 3473749) (lf 909811792090497050) (lf 3473749) (lf 3473749))) (node (node (lf 8043492070650799079562) (lf 1026915279751708712) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6778560579) (lf 136352864600136) (lf 6778560579) (lf 6778560579)) (node (lf 892973) (lf 16443326538) (lf 892973) (lf 892973)) (node (lf 774704907143184412) (lf 891820490707484740) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 6778429485) (lf 126450951569448) (lf 6778429485) (lf 6778429485)) (node (lf 119860392116362) (lf 136354743648356) (lf 119860392116362) (lf 119860392116362)) (node (lf 1693419988264583256) (lf 7231889363602151653384) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 105557411659787)))) (node (node (node (node (lf 548883) (lf 954863185621057590) (lf 548883) (lf 548883)) (node (lf 8486322024707295297670) (lf 8264961094718503436332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845519) (lf 16442785800) (lf 16040845519) (lf 16040845519)) (node (lf 2007229) (lf 882780300735184904) (lf 2007229) (lf 2007229))) (node (node (lf 1946296333) (lf 9329000534) (lf 1946296333) (lf 1946296333)) (node (lf 12953460911) (lf 119852807929908) (lf 12953460911) (lf 12953460911)) (node (lf 12765696388194831515674) (lf 1130525562327777302) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244331) (lf 8781343814799604269076) (lf 3244331) (lf 3244331))) (node (node (lf 117108525670533) (lf 1116978477548339228) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356244527) (lf 7822320312737077985344) (lf 35738356244527) (lf 35738356244527)) (node (lf 134156258156740) (lf 16845717546) (lf 134156258156740) (lf 134156258156740)) (node (lf 3391845) (lf 107759119400992) (lf 3391845) (lf 3391845))) (node (node (lf 990895282651873420) (lf 1008906378532012072) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 56629748359235) (lf 1035944469642133588) (lf 56629748359235) (lf 56629748359235)) (node (lf 1007715) (lf 5534653800828964536328) (lf 1007715) (lf 1007715)) (node (lf 100064618266664) (lf 108864805060676) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 1597587) (lf 900822189384204346) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 116559775957036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12544308436063486509076) (lf 16442818572) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3178761) (lf 6272559594774731063308) (lf 3178761) (lf 3178761))) (node (node (lf 1433745) (lf 123154631311456) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 15033172020) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 1103489671180615706) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359035) (lf 891794097059708948) (lf 3359035) (lf 3359035))) (node (node (lf 12416376969) (lf 1026906483659030556) (lf 12416376969) (lf 12416376969)) (node (lf 864796144030826654) (lf 123158187999296) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1108012517094375590) (lf 134703463465030) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342703) (lf 855775195645329446) (lf 3342703) (lf 3342703))) (node (node (lf 14966579355) (lf 1008916274136809512) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 1035953265466703958) (lf 1646665) (lf 1646665)) (node (lf 2056419) (lf 7231799291609604079624) (lf 2056419) (lf 2056419)) (lf 9329000488))) (node (node (node (lf 13221601413) (lf 12885426187) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 1035922479409578028) (lf 130304007577741) (lf 130304007577741)) (node (lf 65427317907479) (lf 1130507970007253012) (lf 65427317907479) (lf 65427317907479)) (node (lf 3178773) (lf 7969687071156861091852) (lf 3178773) (lf 3178773))) (node (node (lf 2214731785) (lf 15436144742) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925158) (lf 954863182332723254) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556818464) (lf 138001460477984) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162439) (lf 7305766419586253045782) (lf 3162439) (lf 3162439))) (node (node (lf 50031738707987) (lf 1035913683316555804) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033730115) (lf 1117002666804428872) (lf 5033730115) (lf 5033730115)) (node (lf 61030076801067) (lf 16443277380) (lf 61030076801067) (lf 61030076801067)) (node (lf 3375485) (lf 7453340383171314171946) (lf 3375485) (lf 3375485))) (node (node (lf 3422871587) (lf 136347495612456) (lf 3422871587) (lf 3422871587)) (node (lf 118760746303684) (lf 1026943867457142880) (lf 118760746303684) (lf 118760746303684)) (node (lf 8121147495) (lf 999873890375434248) (lf 8121147495) (lf 8121147495)) (lf 94563771711499))) (node (node (node (lf 9740205152082650513412) (lf 1008922874092453972) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879702699) (lf 12482723892) (lf 11879702699) (lf 11879702699)) (node (lf 136904298930389) (lf 1130496975025029142) (lf 136904298930389) (lf 136904298930389)) (node (lf 3490077) (lf 108861046964236) (lf 3490077) (lf 3490077))) (node (node (lf 14161191059) (lf 85767678656540) (lf 14161191059) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 123157516910646) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15369789603) (lf 1130512369261789222) (lf 15369789603) (lf 15369789603)) (node (lf 3424599) (lf 6494019610548032061466) (lf 3424599) (lf 3424599))) (node (node (lf 1286173) (lf 11543085096) (lf 1286173) (lf 1286173)) (node (lf 6778691653) (lf 116555346788436) (lf 6778691653) (lf 6778691653)) (node (lf 1957999) (lf 134703731245130) (lf 1957999) (lf 1957999)) (node (lf 864776894657298443) (lf 999906881764573252) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 1368103) (lf 16643981352) (lf 1368103) (lf 1368103)) (node (lf 182526178574404) (lf 134700107522068) (lf 182526178574404) (lf 182526178574404)) (node (lf 136905708437688) (lf 8191120055436793167880) (lf 136905708437688) (lf 136905708437688)) (lf 116557561364532)))) (node (node (node (node (lf 1138821) (lf 981884783653765174) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 8412553061706957799468) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107603027) (lf 1130484879725854732) (lf 6107603027) (lf 6107603027)) (node (lf 1126034063100707004) (lf 8191246156226359771144) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 95118293082253) (lf 1106006) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460881) (lf 7114244148) (lf 12953460881) (lf 12953460881)) (node (lf 9224371956933029675162) (lf 134700509429786) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244337) (lf 855765297221861396) (lf 3244337) (lf 3244337))) (node (node (lf 10256632915856606773254) (lf 100066027552796) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576148511) (lf 8265096213702441074752) (lf 34638576148511) (lf 34638576148511)) (node (lf 57731273252903) (lf 134701583761450) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539301) (lf 118754235842592) (lf 3539301) (lf 3539301))) (node (node (lf 2214846491) (lf 12214255656) (lf 2214846491) (lf 2214846491)) (node (lf 56630687948871) (lf 136353669906516) (lf 56630687948871) (lf 56630687948871)) (node (lf 811059) (lf 7010393326728413020168) (lf 811059) (lf 811059)) (node (lf 109960223064104) (lf 909835983359918150) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 872488965) (lf 102263910383674) (lf 872488965) (lf 872488965)) (node (lf 837765199746654346) (lf 11543429164) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 119311307415701) (lf 134699570495500) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293449) (lf 7453151215494289850380) (lf 3293449) (lf 3293449))) (node (node (lf 1695883) (lf 15033491552) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578662) (lf 15301640244) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025195727) (lf 16845586458) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506491) (lf 693636808134836246) (lf 3506491) (lf 3506491))) (node (node (lf 14563844233) (lf 8265123215508996046876) (lf 14563844233) (lf 14563844233)) (node (lf 175926223028272) (lf 1035933474525855808) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273498697) (lf 134704671424600) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424627) (lf 8191246172719034187814) (lf 3424627) (lf 3424627))) (node (node (lf 999903581552459926) (lf 116554004594728) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57730333745223) (lf 15435874390) (lf 57730333745223) (lf 57730333745223)) (node (lf 1859763) (lf 8191029983444245594120) (lf 1859763) (lf 1859763)) (lf 1105960))) (node (node (node (lf 73735) (lf 1008916276754251848) (lf 73735) (lf 73735)) (node (lf 8707709976289488486540) (lf 136350985551916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1777753) (lf 16442884116) (lf 1777753) (lf 1777753)) (node (lf 3162391) (lf 855760899175350284) (lf 3162391) (lf 3162391))) (node (node (lf 11879456909) (lf 136348770959466) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 116560447045686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101313244) (lf 2056224) (lf 15101313244) (lf 15101313244)) (node (lf 3342663) (lf 8191246163922941165590) (lf 3342663) (lf 3342663))) (node (node (lf 87421711769747) (lf 136349911810076) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161584323) (lf 1008916274808094792) (lf 14161584323) (lf 14161584323)) (node (lf 109412288176133265261412394) (lf 16443293766) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3473789) (lf 101166881767472) (lf 3473789) (lf 3473789))) (node (node (lf 15235080355) (lf 14630469672) (lf 15235080355) (lf 15235080355)) (node (lf 118760746287240) (lf 9150621011627589025888) (lf 118760746287240) (lf 118760746287240)) (node (lf 7986798647) (lf 828753600028393480) (lf 7986798647) (lf 7986798647)) (lf 1026915279751708683))) (node (node (node (lf 900799099506311300) (lf 116557561544788) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 954873077803057204) (lf 11745452199) (lf 11745452199)) (node (lf 16711885013) (lf 1103486372377247766) (lf 16711885013) (lf 16711885013)) (node (lf 3244321) (lf 9396092940) (lf 3244321) (lf 3244321))) (node (node (lf 29139004465171) (lf 1116978477548240924) (lf 29139004465171) (lf 29139004465171)) (node (lf 9224227824150620029082) (lf 136351656640566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930430972003) (lf 1130522264866586662) (lf 59930430972003) (lf 59930430972003)) (node (lf 3440987) (lf 855785094605422618) (lf 3440987) (lf 3440987))) (node (node (lf 18143888187405) (lf 116553870114856) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377215173) (lf 981901274113589332) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911023) (lf 16846094424) (lf 16040911023) (lf 16040911023)) (node (lf 981870490002604060) (lf 972888582535184458) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 30239724199971) (lf 900814488306352172) (lf 30239724199971) (lf 30239724199971)) (node (lf 1695823) (lf 1130484879457419272) (lf 1695823) (lf 1695823)) (node (lf 1007723) (lf 891813890416492552) (lf 1007723) (lf 1007723)) (lf 119856096297012)))) (node (node (node (node (lf 1138823) (lf 1008906381418037302) (lf 1138823) (lf 1138823)) (node (lf 7046766601) (lf 9150449846254446313516) (lf 7046766601) (lf 7046766601)) (node (lf 14295916691) (lf 1130488178260787212) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 8191264170624869285896) (lf 3227907) (lf 3227907))) (node (node (lf 774704907479523466) (lf 1026940571136852058) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3959857203) (lf 1026940568519524404) (lf 3959857203) (lf 3959857203)) (node (lf 15101305051) (lf 765696606900404250) (lf 15101305051) (lf 15101305051)) (node (lf 3391797) (lf 1071938082556870676) (lf 3391797) (lf 3391797))) (node (node (lf 84023517546408279781031942) (lf 864776897476165660) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691405471) (lf 1008911876090413120) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407143526599) (lf 1130507971886301232) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359083) (lf 765703203097755686) (lf 3359083) (lf 3359083))) (node (node (lf 2080595991) (lf 1035930175722176552) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 119853881704534) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056437) (lf 5682263782215928414216) (lf 2056437) (lf 2056437)) (node (lf 9060401192) (lf 972886378143219782) (lf 9060401192) (lf 9060401192)))) (node (node (node (lf 1409392645) (lf 12482723851) (lf 1409392645) (lf 1409392645)) (node (lf 3288703019) (lf 119858310889516) (lf 3288703019) (lf 3288703019)) (node (lf 9002984002601856041108) (lf 134700106776596) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260685) (lf 675616916899020812) (lf 3260685) (lf 3260685))) (node (node (lf 1433759) (lf 1117018059967332363) (lf 1433759) (lf 1433759)) (node (lf 105015777091735) (lf 16643981364) (lf 105015777091735) (lf 105015777091735)) (node (lf 123160269373598) (lf 1130534358689366042) (lf 123160269373598) (lf 123160269373598)) (node (lf 3309887) (lf 7969741119849947774998) (lf 3309887) (lf 3309887))) (node (node (lf 118757323341960) (lf 8412724189696705167388) (lf 118757323341960) (lf 118757323341960)) (node (lf 106115691389105) (lf 954873077937373256) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273269289) (lf 1130512370872401982) (lf 57731273269289) (lf 57731273269289)) (node (lf 3408249) (lf 11140923430) (lf 3408249) (lf 3408249))) (node (node (lf 53330676293649) (lf 1035944469373550632) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933166948361) (lf 123159932829786) (lf 48933166948361) (lf 48933166948361)) (node (lf 991349) (lf 7231817306008113594376) (lf 991349) (lf 991349)) (lf 94567328546860))) (node (node (node (lf 1122439) (lf 1035937874518523976) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 981884780365135924) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348809) (lf 134700107366420) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293463) (lf 76972793528332) (lf 3293463) (lf 3293463))) (node (node (lf 1543675923) (lf 16643981319) (lf 1543675923) (lf 1543675923)) (node (lf 16711688377) (lf 100062672371766) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 16442523680) (lf 6913040483) (lf 6913040483)) (node (lf 3490125) (lf 747682203089240090) (lf 3490125) (lf 3490125))) (node (node (lf 102815008776339) (lf 864785690750451752) (lf 102815008776339) (lf 102815008776339)) (node (lf 15235342531) (lf 9150611991234194735176) (lf 15235342531) (lf 15235342531)) (node (lf 893035) (lf 1130525565549002822) (lf 893035) (lf 893035)) (node (lf 102263909990407) (lf 12752191550) (lf 102263909990407) (lf 102263909990407))) (node (node (lf 6778363945) (lf 15033172008) (lf 6778363945) (lf 6778363945)) (node (lf 7181393995) (lf 136354475212896) (lf 7181393995) (lf 7181393995)) (node (lf 16577781943) (lf 747672311913824264) (lf 16577781943) (lf 16577781943)) (lf 1116987274916986924))) (node (node (node (lf 352267) (lf 14227767307) (lf 352267) (lf 352267)) (node (lf 16040452263) (lf 13422362676) (lf 16040452263) (lf 16040452263)) (node (lf 16711885001) (lf 1130512368188047382) (lf 16711885001) (lf 16711885001)) (node (lf 3309861) (lf 675621314945531924) (lf 3309861) (lf 3309861))) (node (node (lf 10182836931262867980292) (lf 8412490002516081475612) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953559227) (lf 119859250413626) (lf 12953559227) (lf 12953559227)) (node (lf 6778806341) (lf 1130500274902138922) (lf 6778806341) (lf 6778806341)) (node (lf 3244383) (lf 108861986488346) (lf 3244383) (lf 3244383))) (node (node (lf 1279039888305586188) (lf 125351036878888) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1026937276696404162) (lf 8486511196778003169364) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15973843120) (lf 2056296) (lf 15973843120) (lf 15973843120)) (node (lf 85771235967004) (lf 108864402407486) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 88859811120685952419553286) (lf 1008900880973856812) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989319) (lf 137997836353544) (lf 6375989319) (lf 6375989319)) (node (lf 2056379) (lf 101164197412872) (lf 2056379) (lf 2056379)) (lf 125353654517812))))) (node (node (node (node (node (lf 286725) (lf 425995) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 7379517379178834346028) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 1130507969201946632) (lf 16040714443) (lf 16040714443)) (node (lf 2056381) (lf 8191210127429340741640) (lf 2056381) (lf 2056381))) (node (node (lf 1663115) (lf 123154631229526) (lf 1663115) (lf 1663115)) (node (lf 11215841098488869093392) (lf 116555346772020) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12765696389844703002698) (lf 1103500666028621846) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3309863) (lf 7305604288900155785236) (lf 3309863) (lf 3309863))) (node (node (lf 10537312389) (lf 1008892084880834588) (lf 10537312389) (lf 10537312389)) (node (lf 12684992669) (lf 126456320278586) (lf 12684992669) (lf 12684992669)) (node (lf 134156258156770) (lf 1103490771766001706) (lf 134156258156770) (lf 134156258156770)) (node (lf 3490145) (lf 96764002959392) (lf 3490145) (lf 3490145))) (node (node (lf 846763051944411276) (lf 900819985864507432) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026937276696404100) (lf 1026937270387376212) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 974947) (lf 1130534363252768862) (lf 974947) (lf 974947)) (node (lf 10470121500) (lf 122058542137406) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1335435) (lf 1116992772475125814) (lf 1335435) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 109962706092076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12544308436063486623812) (lf 1103486371706159116) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3514795) (lf 972852293282758664) (lf 3514795) (lf 3514795))) (node (node (lf 1187979) (lf 14630469643) (lf 1187979) (lf 1187979)) (node (lf 12550824099) (lf 1035951066443415604) (lf 12550824099) (lf 12550824099)) (node (lf 14832803997) (lf 138001058578458) (lf 14832803997) (lf 14832803997)) (node (lf 3408183) (lf 882786897804951572) (lf 3408183) (lf 3408183))) (node (node (lf 10134659209) (lf 116558702215196) (lf 10134659209) (lf 10134659209)) (node (lf 864796144299327662) (lf 119859653066816) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1108016365720846534) (lf 138001461477438) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3211631) (lf 972878685722574886) (lf 3211631) (lf 3211631))) (node (node (lf 6375858207) (lf 105560230330408) (lf 6375858207) (lf 6375858207)) (node (lf 1035937878814244998) (lf 123152416637014) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2023651) (lf 666607518621007880) (lf 2023651) (lf 2023651)) (node (lf 125353654517800) (lf 14899019870) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 10000343173) (lf 105560230330375) (lf 10000343173) (lf 10000343173)) (node (lf 7315234829) (lf 1026915280154820652) (lf 7315234829) (lf 7315234829)) (node (lf 48934106488855) (lf 1130496974890811412) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 7010456379322219577356) (lf 3260687) (lf 3260687))) (node (node (lf 1140957193) (lf 15301959780) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841255) (lf 900819986804178998) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690018337) (lf 16443179040) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506497) (lf 12349259798) (lf 3506497) (lf 3506497))) (node (node (lf 1269787) (lf 1026906484061798428) (lf 1269787) (lf 1269787)) (node (lf 106115490054320) (lf 116561655005256) (lf 106115490054320) (lf 106115490054320)) (node (lf 61030211084331) (lf 134702925938750) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539321) (lf 909828291207708714) (lf 3539321) (lf 3539321))) (node (node (lf 319523) (lf 123151745466408) (lf 319523) (lf 319523)) (node (lf 110514274869385) (lf 14630600794) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007269) (lf 765686706262507528) (lf 2007269) (lf 2007269)) (lf 900814492534374444))) (node (node (node (lf 9740061023700435124228) (lf 116554004594699) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228243495) (lf 102260353220660) (lf 4228243495) (lf 4228243495)) (node (lf 66526426865737) (lf 1103473178237517846) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375389) (lf 12349177868) (lf 3375389) (lf 3375389))) (node (node (lf 10134659219) (lf 85765396955164) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 8486511180285328752694) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181459523) (lf 138001058676774) (lf 7181459523) (lf 7181459523)) (node (lf 3490133) (lf 972862187813208090) (lf 3490133) (lf 3490133))) (node (node (lf 8043618172539944263818) (lf 1035922479140667432) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5704851525) (lf 1008922871206690900) (lf 5704851525) (lf 5704851525)) (node (lf 1941733) (lf 16845979722) (lf 1941733) (lf 1941733)) (node (lf 85771235524636) (lf 909834889216999492) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 6778429445) (lf 1117019159478976552) (lf 6778429445) (lf 6778429445)) (node (lf 981897982089117834) (lf 15435907174) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1693419988130267224) (lf 7305676339897124077576) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 109960223064116)))) (node (node (node (node (lf 548899) (lf 954863185889493046) (lf 548899) (lf 548899)) (node (lf 3288670247) (lf 8412535047308448284716) (lf 3288670247) (lf 3288670247)) (node (lf 1071978770998051014) (lf 16845438984) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1941725) (lf 7453376393276635529224) (lf 1941725) (lf 1941725))) (node (node (lf 1946263557) (lf 136348502523990) (lf 1946263557) (lf 1946263557)) (node (lf 106114751766673) (lf 123151745466420) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610379350171) (lf 134700241584150) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309867) (lf 747678904554356756) (lf 3309867) (lf 3309867))) (node (node (lf 954848892909928580) (lf 10469408796) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244511) (lf 8265042170506912530496) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892455) (lf 1103500667370799146) (lf 1892455) (lf 1892455)) (node (lf 3424613) (lf 13288128544) (lf 3424613) (lf 3424613))) (node (node (lf 8117414155484147122316) (lf 1026920777309929512) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630151028807) (lf 126458065109076) (lf 56630151028807) (lf 56630151028807)) (node (lf 1007699) (lf 5682227753418909384712) (lf 1007699) (lf 1007699)) (node (lf 100064886702120) (lf 118760409858116) (lf 100064886702120) (lf 100064886702120)))) (node (node (node (lf 1597603) (lf 981886982677020730) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 1008900880974135340) (lf 102816082665643) (lf 102816082665643)) (node (lf 119311307530437) (lf 16845471756) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211529) (lf 828743704692031500) (lf 3211529) (lf 3211529))) (node (node (lf 1695889) (lf 1117015861950873696) (lf 1695889) (lf 1695889)) (node (lf 34638307680295) (lf 1035953265466703924) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332690034767) (lf 1130511268944838682) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391803) (lf 9932963860) (lf 3391803) (lf 3391803))) (node (node (lf 14563860617) (lf 85769021210652) (lf 14563860617) (lf 14563860617)) (node (lf 860289795624386718) (lf 1026926275271098432) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1108016365720617126) (lf 138002266783818) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3482023) (lf 7453376409769309945894) (lf 3482023) (lf 3482023))) (node (node (lf 12819095703) (lf 1026930672914726952) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 125351439925334) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056403) (lf 7305586267904576503816) (lf 2056403) (lf 2056403)) (lf 136347495235595))) (node (node (node (lf 13221666949) (lf 954873081225707592) (lf 13221666949) (lf 13221666949)) (node (lf 846773498580123788) (lf 126455380754476) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 103367511432038939215151174) (lf 1103490770289606676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195157) (lf 8191048000041778364428) (lf 3195157) (lf 3195157))) (node (node (lf 3288473609) (lf 15435874315) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925142) (lf 8265096208204882935862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556769312) (lf 138001997414432) (lf 193520556769312) (lf 193520556769312)) (node (lf 3227975) (lf 7969849206241004863510) (lf 3227975) (lf 3227975))) (node (node (lf 85231410240267290920763402) (lf 126454307012636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 13422477384) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 1130525565414785092) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391869) (lf 108863060230186) (lf 3391869) (lf 3391869))) (node (node (lf 6644097059) (lf 704552) (lf 6644097059) (lf 6644097059)) (node (lf 110514207752328) (lf 9150612004428334268512) (lf 110514207752328) (lf 110514207752328)) (node (lf 8121147479) (lf 74773770272776) (lf 8121147479) (lf 8121147479)) (lf 981879286095626284))) (node (node (node (lf 9740205152083120300038) (lf 1026937272601968724) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11879702695) (lf 105560230330420) (lf 11879702695) (lf 11879702695)) (node (lf 15101272277) (lf 1130500273559961622) (lf 15101272277) (lf 15101272277)) (node (lf 3522845) (lf 891789699013197836) (lf 3522845) (lf 3522845))) (node (node (lf 10403111059) (lf 1008892084880736284) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276699) (lf 125356540198966) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007363) (lf 1130514568285077542) (lf 15504007363) (lf 15504007363)) (node (lf 3490135) (lf 828755800259641370) (lf 3490135) (lf 3490135))) (node (node (lf 18143888236565) (lf 100059182432296) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853827) (lf 1117009263874195540) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076833871) (lf 138002266128458) (lf 61030076833871) (lf 61030076833871)) (node (lf 900805696709787676) (lf 107764488405060) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 30239321546787) (lf 819749693805723692) (lf 30239321546787) (lf 30239321546787)) (node (lf 182526178574348) (lf 16443179131) (lf 182526178574348) (lf 182526178574348)) (node (lf 1121531563521802424) (lf 96766150443016) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 9060401204)))) (node (node (node (node (lf 1204357) (lf 1008906378532012039) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 837764095804915756) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107619411) (lf 1103464381473275916) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 891787499989942280) (lf 3162371) (lf 3162371))) (node (node (lf 6346382602072256233604) (lf 704523) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 864788446912544912) (lf 136347495612468) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9224371956933029609626) (lf 137999044313114) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260721) (lf 891794094777696276) (lf 3260721) (lf 3260721))) (node (node (lf 10256777031044682629126) (lf 8043618171436002656284) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 96111964126363120197550110) (lf 954868681233039424) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029808136231) (lf 138000118644778) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408231) (lf 122052770775072) (lf 3408231) (lf 3408231))) (node (node (lf 2214846487) (lf 954865381221548072) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 1008926169741606998) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 679987) (lf 7305541231908302716936) (lf 679987) (lf 679987)) (node (lf 109960491499560) (lf 8781560015069509140550) (lf 109960491499560) (lf 109960491499560)))) (node (node (node (lf 1409359877) (lf 1116994970222805003) (lf 1409359877) (lf 1409359877)) (node (lf 837764100167843978) (lf 8265123224305089069100) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510330671253) (lf 1130485979774369812) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 7969660049559096819724) (lf 3178765) (lf 3178765))) (node (node (lf 1302663) (lf 15033171979) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578646) (lf 15435874356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025195679) (lf 1103500666297057306) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522875) (lf 828747003898052630) (lf 3522875) (lf 3522875))) (node (node (lf 14564139157) (lf 981870487788011548) (lf 14564139157) (lf 14564139157)) (node (lf 175926223028256) (lf 126456722931776) (lf 175926223028256) (lf 175926223028256)) (node (lf 57731273498665) (lf 134705074077790) (lf 57731273498665) (lf 57731273498665)) (node (lf 3506547) (lf 891803992664358950) (lf 3506547) (lf 3506547))) (node (node (lf 53328528793629) (lf 981901273039798312) (lf 53328528793629) (lf 53328528793629)) (node (lf 48933166964745) (lf 868438) (lf 48933166964745) (lf 48933166964745)) (node (lf 1728691) (lf 675614717875765256) (lf 1728691) (lf 1728691)) (lf 327691))) (node (node (node (lf 188423) (lf 1008916274136809483) (lf 188423) (lf 188423)) (node (lf 1062952877763674252) (lf 900819985864507444) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53332287348821) (lf 16845537300) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211543) (lf 891789696731185164) (lf 3211543) (lf 3211543))) (node (node (lf 11879456905) (lf 1106026) (lf 11879456905) (lf 11879456905)) (node (lf 12953526455) (lf 981884780365398070) (lf 12953526455) (lf 12953526455)) (node (lf 15101313240) (lf 134704670638112) (lf 15101313240) (lf 15101313240)) (node (lf 3457353) (lf 10067181590) (lf 3457353) (lf 3457353))) (node (node (lf 102814874558611) (lf 94561490010152) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235326147) (lf 9150593976835685220424) (lf 15235326147) (lf 15235326147)) (node (lf 109412288167125515646877738) (lf 16845946950) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3506557) (lf 7305766433879904206896) (lf 3506557) (lf 3506557))) (node (node (lf 15235113123) (lf 1026943867054456872) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 126458870415456) (lf 1663051) (lf 1663051)) (node (lf 7986667575) (lf 7305658325498614562824) (lf 7986667575) (lf 7986667575)) (lf 1035922481355735084))) (node (node (node (lf 1138699) (lf 1117009263874179083) (lf 1138699) (lf 1138699)) (node (lf 12819226795) (lf 109956934729780) (lf 12819226795) (lf 12819226795)) (node (lf 136904298930377) (lf 1130507970141470742) (lf 136904298930377) (lf 136904298930377)) (node (lf 3277089) (lf 972854492306014220) (lf 3277089) (lf 3277089))) (node (node (lf 46732801122323) (lf 10469310492) (lf 46732801122323) (lf 46732801122323)) (node (lf 9224227824150619963546) (lf 954865382698156090) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731139264581) (lf 1130525563401519142) (lf 57731139264581) (lf 57731139264581)) (node (lf 3473755) (lf 882806692369694746) (lf 3473755) (lf 3473755))) (node (node (lf 1279039888305635348) (lf 5771788328) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 117111478853765) (lf 9150566961834990714964) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407076245678) (lf 16443490398) (lf 131407076245678) (lf 131407076245678)) (node (lf 1008892084880637963) (lf 14497022040) (lf 1008892084880637963) (lf 1008892084880637963))) (node (node (lf 88858040197222780681601030) (lf 954857684640104492) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302214727) (lf 1103464381204840456) (lf 5302214727) (lf 5302214727)) (node (lf 1007707) (lf 909828288926007304) (lf 1007707) (lf 1007707)) (lf 123151745187851)))) (node (node (node (node (lf 1204359) (lf 1026920779927552054) (lf 1204359) (lf 1204359)) (node (lf 57727649128457) (lf 105564659515436) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698569875) (lf 134699569905676) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 118756383326216) (lf 3252619) (lf 3252619))) (node (node (lf 253969) (lf 1035947770391609434) (lf 253969) (lf 253969)) (node (lf 3959873587) (lf 119853881704500) (lf 3959873587) (lf 3959873587)) (node (lf 14832853205) (lf 1103475377529241626) (lf 14832853205) (lf 14832853205)) (node (lf 3424565) (lf 747678908983590932) (lf 3424565) (lf 3424565))) (node (node (lf 10671546515) (lf 9150449837458353291292) (lf 10671546515) (lf 10671546515)) (node (lf 106115691372703) (lf 105560230510656) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407143526567) (lf 1130514568956166192) (lf 131407143526567) (lf 131407143526567)) (node (lf 3441003) (lf 828759099599880230) (lf 3441003) (lf 3441003))) (node (node (lf 4228112411) (lf 102261695397928) (lf 4228112411) (lf 4228112411)) (node (lf 127007083520195) (lf 1117012562409111638) (lf 127007083520195) (lf 127007083520195)) (node (lf 2007267) (lf 666607513789169672) (lf 2007267) (lf 2007267)) (node (lf 119856096297000) (lf 999907975907491910) (lf 119856096297000) (lf 119856096297000)))) (node (node (node (lf 106501) (lf 12483387450) (lf 106501) (lf 106501)) (node (lf 26941055131661) (lf 8412724198492798189612) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002017000365523092) (lf 137998641659924) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293453) (lf 6125012663782550487052) (lf 3293453) (lf 3293453))) (node (node (lf 1695903) (lf 1117018061242564708) (lf 1695903) (lf 1695903)) (node (lf 135802505339063) (lf 837769592020877366) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008928926708908190) (lf 134701314785312) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3350935) (lf 8191102048734865047574) (lf 3350935) (lf 3350935))) (node (node (lf 118759605059732) (lf 8486511165991677591580) (lf 118759605059732) (lf 118759605059732)) (node (lf 106115557171377) (lf 8265096218100487585864) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500738633) (lf 1130514569895690302) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424633) (lf 8191327237512327004198) (lf 3424633) (lf 3424633))) (node (node (lf 10625612834976808796176) (lf 116555346772008) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729259970569) (lf 1026940568922259546) (lf 57729259970569) (lf 57729259970569)) (node (lf 958565) (lf 7305604282303086018568) (lf 958565) (lf 958565)) (lf 819749693805658123))) (node (node (node (lf 1237127) (lf 1117002668079775816) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 1008906378532012084) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769431) (lf 1103466581167652886) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162395) (lf 91268860657676) (lf 3162395) (lf 3162395))) (node (node (lf 1812111379) (lf 16644104312) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 1116992771199778870) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181475939) (lf 138004682096672) (lf 7181475939) (lf 7181475939)) (node (lf 3375445) (lf 765696601867157530) (lf 3375445) (lf 3375445))) (node (node (lf 120409073901723) (lf 954857684640038952) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161633475) (lf 125357748158536) (lf 14161633475) (lf 14161633475)) (node (lf 7315742765) (lf 134703462809670) (lf 7315742765) (lf 7315742765)) (node (lf 9060401163) (lf 999903583229689918) (lf 9060401163) (lf 9060401163))) (node (node (lf 3557105669) (lf 125351439925288) (lf 3557105669) (lf 3557105669)) (node (lf 58829979607107) (lf 126459138850916) (lf 58829979607107) (lf 58829979607107)) (node (lf 2039929) (lf 8781397851398063046664) (lf 2039929) (lf 2039929)) (lf 11543830572))) (node (node (node (lf 614411) (lf 119855827861590) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 116554004594740) (lf 16040583343) (lf 16040583343)) (node (lf 1117015867454554312) (lf 1103492969447112726) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162407) (lf 6125012668180596998164) (lf 3162407) (lf 3162407))) (node (node (lf 10182981046450943836164) (lf 774704904928591900) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685107373) (lf 1008908578226700346) (lf 12685107373) (lf 12685107373)) (node (lf 59930430971973) (lf 138001058709546) (lf 59930430971973) (lf 59930430971973)) (node (lf 3318163) (lf 972862188887408666) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 126450682724392) (lf 86322065875085) (lf 86322065875085)) (node (lf 954873085387358340) (lf 1008922871877861460) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15973843120) (lf 16846274670) (lf 15973843120) (lf 15973843120)) (node (lf 1116978477548142603) (lf 7969885257028256448574) (lf 1116978477548142603) (lf 1116978477548142603))) (node (node (lf 88859811120685952352403462) (lf 1026915279751774252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 1130494775062216712) (lf 7449731143) (lf 7449731143)) (node (lf 1007725) (lf 7231979435594699227144) (lf 1007725) (lf 1007725)) (lf 7113965579))))) (node (node (node (node (node (lf 548869) (lf 1138740) (lf 548869) (lf 548869)) (node (lf 1035927981061849222) (lf 7822239236948668891180) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972615) (lf 1130512367248523272) (lf 14966972615) (lf 14966972615)) (node (lf 2007277) (lf 107761266884616) (lf 2007277) (lf 2007277))) (node (node (lf 1155085) (lf 125353654517846) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681310224) (lf 1117009263874179124) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12765696389844703002650) (lf 1130522263792844822) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162411) (lf 7453178241490100633620) (lf 3162411) (lf 3162411))) (node (node (lf 14295474325) (lf 1026906483658752028) (lf 14295474325) (lf 14295474325)) (node (lf 1564735) (lf 12483117114) (lf 1564735) (lf 1564735)) (node (lf 134155788370116) (lf 1130512369530224682) (lf 134155788370116) (lf 134155788370116)) (node (lf 3514795) (lf 1507360) (lf 3514795) (lf 3514795))) (node (node (lf 990878240020267148) (lf 954863182198259752) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 9150611997831264501844) (lf 1630279) (lf 1630279)) (node (lf 974931) (lf 138004682096744) (lf 974931) (lf 974931)) (node (lf 94560953106443) (lf 12751536190) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 1597579) (lf 12214919222) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 8412670155297269645356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308436063486623764) (lf 1130507969470382092) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3547567) (lf 999873891047030792) (lf 3547567) (lf 3547567))) (node (node (lf 1187975) (lf 14630871130) (lf 1187975) (lf 1187975)) (node (lf 12550824083) (lf 123152416636980) (lf 12550824083) (lf 12550824083)) (node (lf 1008927827197329564) (lf 1103486372645683226) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3424567) (lf 108861583835156) (lf 3424567) (lf 3424567))) (node (node (lf 12416376981) (lf 981870486714236956) (lf 12416376981) (lf 12416376981)) (node (lf 864796144299327646) (lf 1008911876761583680) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1108016365720846502) (lf 134703329247300) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3285391) (lf 999900283486847014) (lf 3285391) (lf 3285391))) (node (node (lf 10671579287) (lf 12885426216) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177416278150) (lf 1117015860944044118) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023635) (lf 6272568599774962565128) (lf 2023635) (lf 2023635)) (node (lf 126452897726504) (lf 999917871512141912) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 13221568645) (lf 1116998270033264704) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 9150611975841031946284) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641470487) (lf 134702523645972) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293455) (lf 7305604284502109274124) (lf 3293455) (lf 3293455))) (node (node (lf 2214731789) (lf 126453166194790) (lf 2214731789) (lf 2214731789)) (node (lf 105015642742935) (lf 8265042165009354391606) (lf 105015642742935) (lf 105015642742935)) (node (lf 193520556818520) (lf 16845832224) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522881) (lf 972878684648833046) (lf 3522881) (lf 3522881))) (node (node (lf 50031738724379) (lf 9150611967044938924060) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 1008916274136924232) (lf 1597507) (lf 1597507)) (node (lf 59930565173291) (lf 138001460822078) (lf 59930565173291) (lf 59930565173291)) (node (lf 3187075) (lf 12349423658) (lf 3187075) (lf 3187075))) (node (node (lf 352291) (lf 125351037157416) (lf 352291) (lf 352291)) (node (lf 119310502125705) (lf 136354072559706) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007253) (lf 891787497707929608) (lf 2007253) (lf 2007253)) (lf 954857684640038923))) (node (node (node (lf 9740205138888510980100) (lf 116557561380948) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 1008908577555300404) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769417) (lf 1130494776001740822) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391773) (lf 972878683977744396) (lf 3391773) (lf 3391773))) (node (node (lf 10403094675) (lf 819740897712603164) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 1008906379203444790) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504023779) (lf 1130507971215212582) (lf 15504023779) (lf 15504023779)) (node (lf 3539285) (lf 6272640667264605274138) (lf 3539285) (lf 3539285))) (node (node (lf 8043618171440365453450) (lf 94565113888808) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6778593349) (lf 1026937269984608340) (lf 6778593349) (lf 6778593349)) (node (lf 1941677) (lf 1130522267282505802) (lf 1941677) (lf 1941677)) (node (lf 819740903416971292) (lf 13154844740) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 10773132750418941853700) (lf 15435874344) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 7315480645) (lf 136354877866086) (lf 7315480645) (lf 7315480645)) (node (lf 136905775325369) (lf 7453250292487068925960) (lf 136905775325369) (lf 136905775325369)) (lf 109955995041803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618528822) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782921) (lf 819749697295401004) (lf 2751782921) (lf 2751782921)) (node (lf 1728595) (lf 1130525561388253192) (lf 1728595) (lf 1728595)) (node (lf 1941693) (lf 108860778528776) (lf 1941693) (lf 1941693))) (node (node (lf 3020136461) (lf 136348770959446) (lf 3020136461) (lf 3020136461)) (node (lf 12953460909) (lf 125351037157428) (lf 12953460909) (lf 12953460909)) (node (lf 121510733373595) (lf 137998776467478) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326251) (lf 765693303332274196) (lf 3326251) (lf 3326251))) (node (node (lf 1237015) (lf 8264961085922410414108) (lf 1237015) (lf 1237015)) (node (lf 35738356211759) (lf 9150485886046581620800) (lf 35738356211759) (lf 35738356211759)) (node (lf 61029942616135) (lf 1130522265135022122) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457381) (lf 108858631045152) (lf 3457381) (lf 3457381))) (node (node (lf 990895282651824268) (lf 1035927976698888232) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 56630687899719) (lf 1117009263874359380) (lf 56630687899719) (lf 56630687899719)) (node (lf 1007667) (lf 630578716770140168) (lf 1007667) (lf 1007667)) (node (lf 102258474024967) (lf 122058944790596) (lf 102258474024967) (lf 102258474024967)))) (node (node (node (lf 7158066364012550996100) (lf 1026922976333217799) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102815948431523) (lf 1026915279752052780) (lf 102815948431523) (lf 102815948431523)) (node (lf 117112149942421) (lf 1103500665357533196) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227913) (lf 7010429357724455305228) (lf 3227913) (lf 3227913))) (node (node (lf 1302667) (lf 1117015862219309152) (lf 1302667) (lf 1302667)) (node (lf 34638307581975) (lf 125351439925300) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034719) (lf 1130512368456482842) (lf 53332690034719) (lf 53332690034719)) (node (lf 3440955) (lf 972858890352525332) (lf 3440955) (lf 3440955))) (node (node (lf 14564139159) (lf 1116978477548617756) (lf 14564139159) (lf 14564139159)) (node (lf 1581121) (lf 9150611986836148224064) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 2007224) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359091) (lf 108862791794726) (lf 3359091) (lf 3359091))) (node (node (lf 14966579351) (lf 1117002666804314152) (lf 14966579351) (lf 14966579351)) (node (lf 57729259987013) (lf 1117018059967332438) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056371) (lf 7453160220494521352200) (lf 2056371) (lf 2056371)) (lf 136348770959400))) (node (node (node (lf 882786900221427845) (lf 109960223178824) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1062952877965025450) (lf 1116987273641803820) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 103367511432038939215151126) (lf 1130512368053829652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227925) (lf 747674506507845644) (lf 3227925) (lf 3227925))) (node (node (lf 3288604689) (lf 15436177510) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 8486457137089800208438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709958095064) (lf 138002265882656) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260743) (lf 8191210135125922136086) (lf 3260743) (lf 3260743))) (node (node (lf 85232590831888008332066826) (lf 1116978477548781596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 119860189937736) (lf 13356277955) (lf 13356277955)) (node (lf 109412288176133265261609034) (lf 134703328591940) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3416479) (lf 972870984980430890) (lf 3416479) (lf 3416479))) (node (node (lf 11476983971) (lf 1008926169741606952) (lf 11476983971) (lf 11476983971)) (node (lf 972888033719779464) (lf 125359358771296) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121147447) (lf 6272640657369000624136) (lf 8121147447) (lf 8121147447)) (lf 1008900880973791243))) (node (node (node (lf 13490004101) (lf 1035944471588290644) (lf 13490004101) (lf 13490004101)) (node (lf 12819243183) (lf 1116998268757737524) (lf 12819243183) (lf 12819243183)) (node (lf 136903762026697) (lf 134702523662358) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178785) (lf 8191264172823892541452) (lf 3178785) (lf 3178785))) (node (node (lf 7748434236364146507923) (lf 1026906483658653724) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 126456051843126) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007331) (lf 16845684774) (lf 15504007331) (lf 15504007331)) (node (lf 3359067) (lf 7453250302382673575962) (lf 3359067) (lf 3359067))) (node (node (lf 18143888236557) (lf 102258474123304) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571876035) (lf 14227783764) (lf 125907571876035) (lf 125907571876035)) (node (lf 1648378493358686254) (lf 1130534361910591562) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 954848892238331932) (lf 13289062470) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 56628003282983) (lf 837764092583641132) (lf 56628003282983) (lf 56628003282983)) (node (lf 1495254454881517580) (lf 138002266234954) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 136905573990584) (lf 792708308187611144) (lf 136905573990584) (lf 136905573990584)) (lf 5771788299)))) (node (node (node (node (lf 1335429) (lf 1008906381149601846) (lf 1335429) (lf 1335429)) (node (lf 3288670217) (lf 8412580083304722071596) (lf 3288670217) (lf 3288670217)) (node (lf 14698586323) (lf 1130485979237498892) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 8781541966586139164680) (lf 3187075) (lf 3187075))) (node (node (lf 702640716170477700) (lf 1138774) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1466419) (lf 704564) (lf 1466419) (lf 1466419)) (node (lf 9224362949183415074970) (lf 1103473178505953306) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309873) (lf 909808493555613716) (lf 3309873) (lf 3309873))) (node (node (lf 10256777044238822162438) (lf 837755299711893532) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11732412989545260630046) (lf 9150539929242110165056) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 108203214782563847118798918) (lf 1103512761998884906) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457383) (lf 828755801064947750) (lf 3457383) (lf 3457383))) (node (node (lf 4228128799) (lf 102260353220648) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821732469624815622) (lf 1026940568519524438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 111830139851395718072385586) (lf 76974940848136) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 116557292929064) (lf 118760544075846) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 73733) (lf 1116994971498381370) (lf 73733) (lf 73733)) (node (lf 837765199679471754) (lf 981879283881033772) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9003002018649834406084) (lf 1103466581033435156) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195149) (lf 8781316788803793485836) (lf 3195149) (lf 3195149))) (node (node (lf 1433735) (lf 15033524320) (lf 1433735) (lf 1433735)) (node (lf 11437512780695877238806) (lf 136347495776308) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123160269373646) (lf 1130525562596212762) (lf 123160269373646) (lf 123160269373646)) (node (lf 3244351) (lf 891795194289324054) (lf 3244351) (lf 3244351))) (node (node (lf 14564139145) (lf 9150566931048665137180) (lf 14564139145) (lf 14564139145)) (node (lf 175926222913568) (lf 12885770304) (lf 175926222913568) (lf 175926222913568)) (node (lf 66527500755017) (lf 138003608961118) (lf 66527500755017) (lf 66527500755017)) (node (lf 3252619) (lf 909818391173873702) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293663) (lf 1008922871206674472) (lf 53330676293663) (lf 53330676293663)) (node (lf 57729259986953) (lf 16643981398) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224480056518695862450) (lf 693629111553441800) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1138728))) (node (node (node (lf 319495) (lf 1008916277022687304) (lf 319495) (lf 319495)) (node (lf 1062952877965025420) (lf 954863182198259764) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 48934106603593) (lf 1103503964429336596) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227927) (lf 909804095509102604) (lf 3227927) (lf 3227927))) (node (node (lf 96766755176584) (lf 868363) (lf 96766755176584) (lf 96766755176584)) (node (lf 136902151184567) (lf 1008906378532274230) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101296856) (lf 138003205521440) (lf 15101296856) (lf 15101296856)) (node (lf 3391821) (lf 8191327228716233981974) (lf 3391821) (lf 3391821))) (node (node (lf 120407060603027) (lf 819749693805658152) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 123158724870216) (lf 13624729795) (lf 13624729795)) (node (lf 1941613) (lf 1103500669249847366) (lf 1941613) (lf 1941613)) (node (lf 3539325) (lf 108863462883376) (lf 3539325) (lf 3539325))) (node (node (lf 3557105699) (lf 123152416636968) (lf 3557105699) (lf 3557105699)) (node (lf 6107553867) (lf 1117015860944126048) (lf 6107553867) (lf 6107553867)) (node (lf 16712130791) (lf 7453232278088559411208) (lf 16712130791) (lf 16712130791)) (lf 94567328989228))) (node (node (node (lf 106507) (lf 1117009265149542484) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 1026930672914726964) (lf 16040452267) (lf 16040452267)) (node (lf 15101272265) (lf 1103489670912180246) (lf 15101272265) (lf 15101272265)) (node (lf 3195173) (lf 999876090070286348) (lf 3195173) (lf 3195173))) (node (node (lf 46732801187861) (lf 774704901304713244) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224218816401005428890) (lf 116560715481146) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7047258211) (lf 137999850209318) (lf 7047258211) (lf 7047258211)) (node (lf 3490139) (lf 999900282681540634) (lf 3490139) (lf 3490139))) (node (node (lf 1279039888305635340) (lf 119852807651368) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125907571875973) (lf 119860995244116) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040960177) (lf 16846143582) (lf 16040960177) (lf 16040960177)) (node (lf 1026906486276390940) (lf 1507432) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 88859811084653856798556166) (lf 94563771777068) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989323) (lf 1130485978969063432) (lf 6375989323) (lf 6375989323)) (node (lf 1007675) (lf 12349145096) (lf 1007675) (lf 1007675)) (lf 123154631229492)))) (node (node (node (node (lf 1335431) (lf 1035927978913873974) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 900814489246040108) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 137998104789004) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 122054918258696) (lf 3260675) (lf 3260675))) (node (node (lf 385035) (lf 119856096428122) (lf 385035) (lf 385035)) (node (lf 12550856883) (lf 1117012562409111604) (lf 12550856883) (lf 12550856883)) (node (lf 14832853149) (lf 1130496975293464602) (lf 14832853149) (lf 14832853149)) (node (lf 3506485) (lf 12349243412) (lf 3506485) (lf 3506485))) (node (node (lf 12282159251) (lf 8265042150715703230492) (lf 12282159251) (lf 12282159251)) (node (lf 105015911309487) (lf 1116998268757917760) (lf 105015911309487) (lf 105015911309487)) (node (lf 127008828350631) (lf 16845766704) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457387) (lf 792724800862027814) (lf 3457387) (lf 3457387))) (node (node (lf 6375596059) (lf 12482723880) (lf 6375596059) (lf 6375596059)) (node (lf 127007486189767) (lf 14630469718) (lf 127007486189767) (lf 127007486189767)) (node (lf 2007251) (lf 7231790284410349322248) (lf 2007251) (lf 2007251)) (node (lf 123154362794024) (lf 972888577166475338) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 172037) (lf 954868679756480523) (lf 172037) (lf 172037)) (node (lf 3020251149) (lf 1008900881645305900) (lf 3020251149) (lf 3020251149)) (node (lf 9003002018649834291348) (lf 1103473178103300116) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162383) (lf 6272586616372495335436) (lf 3162383) (lf 3162383))) (node (node (lf 1695919) (lf 15301640199) (lf 1695919) (lf 1695919)) (node (lf 101717107859607) (lf 8043618185729653817398) (lf 101717107859607) (lf 101717107859607)) (node (lf 123160269275294) (lf 137999849668640) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375425) (lf 747680008495218710) (lf 3375425) (lf 3375425))) (node (node (lf 972878684649324680) (lf 1008892085552283676) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 869299194305118384) (lf 8486457146985404858440) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66527500738601) (lf 16845881406) (lf 66527500738601) (lf 66527500738601)) (node (lf 3449251) (lf 972868785957175334) (lf 3449251) (lf 3449251))) (node (node (lf 10625756950164884652048) (lf 1117009263874179112) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57730333745161) (lf 125358956118106) (lf 57730333745161) (lf 57730333745161)) (node (lf 958549) (lf 7453178234893030866952) (lf 958549) (lf 958549)) (lf 819749699509993516))) (node (node (node (lf 1368199) (lf 13422878792) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 1026920777309929524) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882121) (lf 1130488178931875862) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195163) (lf 747674510937079820) (lf 3195163) (lf 3195163))) (node (node (lf 1812127763) (lf 16643981323) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 12214517814) (lf 1531963) (lf 1531963)) (node (lf 7181492323) (lf 1130496976098770982) (lf 7181492323) (lf 7181492323)) (node (lf 3391829) (lf 855768595756744730) (lf 3391829) (lf 3391829))) (node (node (lf 120409073868947) (lf 94563771711528) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 126457259802696) (lf 15235375299) (lf 15235375299)) (node (lf 893029) (lf 138001997692998) (lf 893029) (lf 893029)) (node (lf 1105931) (lf 104465953521726) (lf 1105931) (lf 1105931))) (node (node (lf 6778429481) (lf 1117018059967332392) (lf 6778429481) (lf 6778429481)) (node (lf 113263322349706) (lf 1117018059967381604) (lf 113263322349706) (lf 113263322349706)) (node (lf 13872496543863466164312) (lf 6494019600652427411464) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 11543085067))) (node (node (node (lf 1155211) (lf 119856096297046) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 981901273039798324) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 1130514567211335702) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 6272586620770541846548) (lf 3211559) (lf 3211559))) (node (node (lf 10537312403) (lf 9150359765465805717532) (lf 10537312403) (lf 10537312403)) (node (lf 12685107357) (lf 123157785346106) (lf 12685107357) (lf 12685107357)) (node (lf 7047258181) (lf 1130507971483648042) (lf 7047258181) (lf 7047258181)) (node (lf 3375457) (lf 792724797103849504) (lf 3375457) (lf 3375457))) (node (node (lf 121506572230805) (lf 136347495333928) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026930679425286276) (lf 9150593983432754987092) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1949872) (lf 134704670769240) (lf 1949872) (lf 1949872)) (node (lf 1116978478823964700) (lf 8191246185913173721150) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 127005875298467) (lf 94565113954348) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 1130496974085505032) (lf 7449862223) (lf 7449862223)) (node (lf 208915397509228) (lf 7305766411889671651336) (lf 208915397509228) (lf 208915397509228)) (lf 9329000500))))) (node (node (node (node (node (lf 286739) (lf 837769595577647158) (lf 286739) (lf 286739)) (node (lf 1035927981531652230) (lf 8043600165833586163756) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714439) (lf 1130514566271811592) (lf 16040714439) (lf 16040714439)) (node (lf 2007261) (lf 8191237149027105013768) (lf 2007261) (lf 2007261))) (node (node (lf 24740957921293) (lf 126452897726550) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702701) (lf 14227767348) (lf 11879702701) (lf 11879702701)) (node (lf 12765696389844702937114) (lf 1103503964563554326) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195179) (lf 7969687075554907602964) (lf 3195179) (lf 3195179))) (node (node (lf 14295408773) (lf 85769020932124) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244535) (lf 136351925076026) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099008066820260036) (lf 1130514568553513002) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3539297) (lf 12751192096) (lf 3539297) (lf 3539297))) (node (node (lf 990895282651873428) (lf 100061329932328) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 47833655337027) (lf 125358553464916) (lf 47833655337027) (lf 47833655337027)) (node (lf 974899) (lf 5460866824533992112136) (lf 974899) (lf 974899)) (node (lf 9328558120) (lf 8191327250706466537534) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 1335443) (lf 12214951990) (lf 1335443) (lf 1335443)) (node (lf 90068884532267570048622602) (lf 954857686116761644) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12544308434414017740820) (lf 1130512367516958732) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3383707) (lf 6124985642184786214924) (lf 3383707) (lf 3383707))) (node (node (lf 1302673) (lf 1035951068658057312) (lf 1302673) (lf 1302673)) (node (lf 1387172460461703188) (lf 1117015860944044084) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1826911) (lf 1130507970409906202) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 8191246162823429537812) (lf 3522871) (lf 3522871))) (node (node (lf 14563860629) (lf 1008892084881113116) (lf 14563860629) (lf 14563860629)) (node (lf 864796144299262110) (lf 9150593972437638709312) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1071983720075411622) (lf 107764488560708) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3309935) (lf 101166210678822) (lf 3309935) (lf 3309935))) (node (node (lf 12819095707) (lf 954873077803057192) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177349128326) (lf 15033172054) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023603) (lf 7010438362724686807048) (lf 2023603) (lf 2023603)) (node (lf 126453166161960) (lf 1071975465952804952) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 10000375941) (lf 12886007872) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511117) (lf 125355869110316) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232641372183) (lf 1103486372243030036) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 7453178237092054122508) (lf 3326223) (lf 3326223))) (node (node (lf 3288473613) (lf 1117019160754192486) (lf 3288473613) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 109963377180726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457315872) (lf 134702925594656) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3547567) (lf 999900282413105174) (lf 3547567) (lf 3547567))) (node (node (lf 50031738740763) (lf 125354795368476) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 109958277021768) (lf 4765294659) (lf 4765294659)) (node (lf 59930564976683) (lf 1130534361105285182) (lf 59930564976683) (lf 59930564976683)) (node (lf 3219847) (lf 101166479114282) (lf 3219847) (lf 3219847))) (node (node (lf 2886000675) (lf 7114244136) (lf 2886000675) (lf 2886000675)) (node (lf 119310502109321) (lf 8486529217773582450784) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023543) (lf 9127067656) (lf 2023543) (lf 2023543)) (lf 954857688331354156))) (node (node (node (lf 79791760605864921497911300) (lf 981901276328181844) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449600047) (lf 102261695397940) (lf 7449600047) (lf 7449600047)) (node (lf 123709622493385) (lf 1103475377260806166) (lf 123709622493385) (lf 123709622493385)) (node (lf 3440925) (lf 882782499758440460) (lf 3440925) (lf 3440925))) (node (node (lf 12013707411) (lf 954848888546983964) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 9150593966940080570422) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15369789635) (lf 1130511269750145062) (lf 15369789635) (lf 15369789635)) (node (lf 3359063) (lf 828753601236353050) (lf 3359063) (lf 3359063))) (node (node (lf 8043618172539877081226) (lf 1116987273641295912) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042054213) (lf 1035944469373567060) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676909) (lf 1130525565817438282) (lf 15906676909) (lf 15906676909)) (node (lf 837755301926486044) (lf 972885284000301124) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 10773348923201055637508) (lf 868392) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 5033730061) (lf 16643981418) (lf 5033730061) (lf 5033730061)) (node (lf 136905708437720) (lf 93467615510536) (lf 136905708437720) (lf 136905708437720)) (lf 116553870114827)))) (node (node (node (node (lf 1106053) (lf 100064886964278) (lf 1106053) (lf 1106053)) (node (lf 7046766631) (lf 100067101294636) (lf 7046766631) (lf 7046766631)) (node (lf 5839167571) (lf 1103463281961631756) (lf 5839167571) (lf 5839167571)) (node (lf 1810621) (lf 7969885227341442498568) (lf 1810621) (lf 1810621))) (node (node (lf 80999653353768227677749252) (lf 704519) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879686289) (lf 126450683002932) (lf 11879686289) (lf 11879686289)) (node (lf 9224371956933029675210) (lf 1130534358420930582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178801) (lf 101165002129428) (lf 3178801) (lf 3178801))) (node (node (lf 47832446984211) (lf 9150404801462079504412) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638576148527) (lf 109964048269376) (lf 34638576148527) (lf 34638576148527)) (node (lf 61029942616103) (lf 1130525563669954602) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506533) (lf 852000) (lf 3506533) (lf 3506533))) (node (node (lf 1302559) (lf 100062672109608) (lf 1302559) (lf 1302559)) (node (lf 56630687883331) (lf 14227947604) (lf 56630687883331) (lf 56630687883331)) (node (lf 811091) (lf 6272523563778688778248) (lf 811091) (lf 811091)) (node (lf 105557411561483) (lf 13154189380) (lf 105557411561483) (lf 105557411561483)))) (node (node (node (lf 1089541) (lf 1026922978950807610) (lf 1089541) (lf 1089541)) (node (lf 783720904639398026) (lf 94565114232876) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510599237829) (lf 1130525561656688652) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260681) (lf 7305577262904345001996) (lf 3260681) (lf 3260681))) (node (node (lf 1433739) (lf 15033171975) (lf 1433739) (lf 1433739)) (node (lf 65425170161703) (lf 1117018059967332404) (lf 65425170161703) (lf 65425170161703)) (node (lf 105784551419033653416149022) (lf 1130514567479771162) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473723) (lf 999880488116797460) (lf 3473723) (lf 3473723))) (node (node (lf 12416360585) (lf 10469687324) (lf 12416360585) (lf 12416360585)) (node (lf 35738356162593) (lf 125357211287616) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500755045) (lf 2056376) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391859) (lf 7969885243834116915238) (lf 3391859) (lf 3391859))) (node (node (lf 14966841503) (lf 13422362664) (lf 14966841503) (lf 14966841503)) (node (lf 40136939708425) (lf 15301640278) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859795) (lf 82472499068936) (lf 1859795) (lf 1859795)) (lf 327687))) (node (node (node (lf 1105927) (lf 981894679258415176) (lf 1105927) (lf 1105927)) (node (lf 1062946280693907596) (lf 11543593004) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511405016791359471638) (lf 1130514567077117972) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293461) (lf 765688905285763084) (lf 3293461) (lf 3293461))) (node (node (lf 9731940489) (lf 136347495776267) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 9150539923744552026166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709958095064) (lf 2007072) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293511) (lf 108861718052886) (lf 3293511) (lf 3293511))) (node (node (lf 85232590957989897410068490) (lf 10469851164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 8486511190180933402696) (lf 13624713411) (lf 13624713411)) (node (lf 109412288176133265261609002) (lf 1130514570432561222) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3441021) (lf 12349472816) (lf 3441021) (lf 3441021))) (node (node (lf 12013854883) (lf 119853881704488) (lf 12013854883) (lf 12013854883)) (node (lf 118760746303624) (lf 1035951066711900256) (lf 118760746303624) (lf 118760746303624)) (node (lf 7986798679) (lf 6494001586253917896712) (lf 7986798679) (lf 7986798679)) (lf 1008900883859898412))) (node (node (node (lf 13490069641) (lf 1035944471856726100) (lf 13490069641) (lf 13490069641)) (node (lf 16040468655) (lf 12885426228) (lf 16040468655) (lf 16040468655)) (node (lf 14564368585) (lf 138001058545686) (lf 14564368585) (lf 14564368585)) (node (lf 3211553) (lf 122055186694156) (lf 3211553) (lf 3211553))) (node (node (lf 1220629) (lf 85769020833820) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 12214681654) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 1103500667102363686) (lf 1876069) (lf 1876069)) (node (lf 3391835) (lf 765696606027989018) (lf 3391835) (lf 3391835))) (node (node (lf 15944730714125) (lf 105557411659816) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 8265123246295321624660) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911055) (lf 16443441240) (lf 16040911055) (lf 16040911055)) (node (lf 85771235803164) (lf 999907981276201030) (lf 85771235803164) (lf 85771235803164))) (node (node (lf 56628540153895) (lf 864785690750517292) (lf 56628540153895) (lf 56628540153895)) (node (lf 182526178525196) (lf 1130480481410842632) (lf 182526178525196) (lf 182526178525196)) (node (lf 2056315) (lf 882806691161735176) (lf 2056315) (lf 2056315)) (lf 119852807651339)))) (node (node (node (node (lf 1597573) (lf 1008906378532012043) (lf 1597573) (lf 1597573)) (node (lf 7046832169) (lf 864785693569187884) (lf 7046832169) (lf 7046832169)) (node (lf 14295916739) (lf 1103466580496564236) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 111059801817096) (lf 3195139) (lf 3195139))) (node (node (lf 774698310208405636) (lf 1008926172627337306) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691421747) (lf 1008926169741606964) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956382669815962) (lf 1130494776270176282) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375413) (lf 972858889278324756) (lf 3375413) (lf 3375413))) (node (node (lf 10256777044239291965446) (lf 102265050841116) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115691405495) (lf 116561118134336) (lf 106115691405495) (lf 106115691405495)) (node (lf 108203214782563847118798886) (lf 1130534359763107882) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539303) (lf 7453250308979743342630) (lf 3539303) (lf 3539303))) (node (node (lf 6375612447) (lf 1008908577555300392) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768226848774) (lf 1035947767908483158) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023669) (lf 8190984947447971807240) (lf 2023669) (lf 2023669)) (node (lf 116557561364520) (lf 13288407110) (lf 116557561364520) (lf 116557561364520)))) (node (node (node (lf 4630585349) (lf 12483354682) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 9150566939844758159404) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 1130488178797658132) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244301) (lf 5682272791614206427148) (lf 3244301) (lf 3244301))) (node (node (lf 1695879) (lf 125353654567012) (lf 1695879) (lf 1695879)) (node (lf 105015777091751) (lf 868404) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008928926708908190) (lf 134700510019610) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277119) (lf 82470351667222) (lf 3277119) (lf 3277119))) (node (node (lf 101165137297544) (lf 119857237147676) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115691421873) (lf 136352327729216) (lf 106115691421873) (lf 106115691421873)) (node (lf 66527500754985) (lf 16443179112) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375481) (lf 8781559997477323096102) (lf 3375481) (lf 3375481))) (node (node (lf 53330676293661) (lf 1026937269984591912) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333745221) (lf 1008926170412744794) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007157) (lf 7010456377123196321800) (lf 2007157) (lf 2007157)) (lf 94561490010123))) (node (node (node (lf 581639) (lf 1026930675263766600) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 100061329932340) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 1130525562193559572) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277079) (lf 972854491231813644) (lf 3277079) (lf 3277079))) (node (node (lf 1204243) (lf 1138794) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 1026920777310191670) (lf 16711622839) (lf 16711622839)) (node (lf 1859683) (lf 138003608223776) (lf 1859683) (lf 1859683)) (node (lf 3457357) (lf 999881587628425238) (lf 3457357) (lf 3457357))) (node (node (lf 120409073885339) (lf 837764092583575592) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161600707) (lf 1026930673317609544) (lf 14161600707) (lf 14161600707)) (node (lf 7315742821) (lf 1103503967784779846) (lf 7315742821) (lf 7315742821)) (node (lf 3383707) (lf 891817192172601406) (lf 3383707) (lf 3383707))) (node (node (lf 3557138473) (lf 1117015860944044072) (lf 3557138473) (lf 3557138473)) (node (lf 7181262915) (lf 15033253984) (lf 7181262915) (lf 7181262915)) (node (lf 16712130743) (lf 91268592222216) (lf 16712130743) (lf 16712130743)) (lf 1116987273641295883))) (node (node (node (lf 221195) (lf 14228185172) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 1035937872303685684) (lf 12819226791) (lf 12819226791)) (node (lf 16711950553) (lf 1103490770423824406) (lf 16711950553) (lf 16711950553)) (node (lf 3227941) (lf 5682272796012252938260) (lf 3227941) (lf 3227941))) (node (node (lf 46732801122309) (lf 774704903586414620) (lf 46732801122309) (lf 46732801122309)) (node (lf 9224227823600260169882) (lf 102261695627322) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693667) (lf 1130534359494672422) (lf 7315693667) (lf 7315693667)) (node (lf 3539291) (lf 882790196339834906) (lf 3539291) (lf 3539291))) (node (node (lf 1279038238836817932) (lf 123151745187880) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182341) (lf 8412724220483030745172) (lf 125908377182341) (lf 125908377182341)) (node (lf 1949932) (lf 2007144) (lf 1949932) (lf 1949932)) (node (lf 1035913685531148316) (lf 999917876880851032) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 88859811120682653817520134) (lf 981879282806980652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731147) (lf 1130488177992351752) (lf 7449731147) (lf 7449731147)) (node (lf 2056411) (lf 972878683709308936) (lf 2056411) (lf 2056411)) (lf 125351036878859)))) (node (node (node (node (lf 1597575) (lf 1035927979182309430) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 8265042159511796252716) (lf 58827831877675) (lf 58827831877675)) (node (lf 46734814781461) (lf 1130494775330652172) (lf 46734814781461) (lf 46734814781461)) (node (lf 3318163) (lf 9127657480) (lf 3318163) (lf 3318163))) (node (node (lf 385055) (lf 1117012563684425818) (lf 385055) (lf 385055)) (node (lf 12282388643) (lf 14630469684) (lf 12282388643) (lf 12282388643)) (node (lf 15101305045) (lf 1130500273828397082) (lf 15101305045) (lf 15101305045)) (node (lf 3522869) (lf 999900282278887444) (lf 3522869) (lf 3522869))) (node (node (lf 12282224791) (lf 9150485866255372320796) (lf 12282224791) (lf 12282224791)) (node (lf 105015911309471) (lf 12885606464) (lf 105015911309471) (lf 105015911309471)) (node (lf 135805726941383) (lf 1130522265537675312) (lf 135805726941383) (lf 135805726941383)) (node (lf 3506539) (lf 855785095410728998) (lf 3506539) (lf 3506539))) (node (node (lf 4228112407) (lf 954868679756480552) (lf 4228112407) (lf 4228112407)) (node (lf 927851487757353094) (lf 1026943867054456918) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2007219) (lf 7305577260705321746440) (lf 2007219) (lf 2007219)) (node (lf 125353386082344) (lf 1071967769371410506) (lf 125353386082344) (lf 125353386082344)))) (node (node (node (lf 565253) (lf 105562176667712) (lf 565253) (lf 565253)) (node (lf 7315234859) (lf 9150593961442522431532) (lf 7315234859) (lf 7315234859)) (node (lf 52232775721031) (lf 1130494775867523092) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211535) (lf 6493947545257412608012) (lf 3211535) (lf 3211535))) (node (node (lf 7600842271574581133446) (lf 15301927012) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802102669479) (lf 8264979114614571089974) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610177917086) (lf 134701583253536) (lf 122610177917086) (lf 122610177917086)) (node (lf 3408193) (lf 828755799991205910) (lf 3408193) (lf 3408193))) (node (node (lf 118759605059720) (lf 123155772080156) (lf 118759605059720) (lf 118759605059720)) (node (lf 106115624304824) (lf 954873079279550536) (lf 106115624304824) (lf 106115624304824)) (node (lf 57731139051561) (lf 1103500668712976446) (lf 57731139051561) (lf 57731139051561)) (node (lf 3473785) (lf 999890383721447462) (lf 3473785) (lf 3473785))) (node (node (lf 10625756967207516225552) (lf 14227767336) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12101532535098123534404) (lf 126458467762266) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 958517) (lf 84671522357256) (lf 958517) (lf 958517)) (lf 837764092583575559))) (node (node (node (lf 1630343) (lf 13422362635) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 100062672109620) (lf 4228243499) (lf 4228243499)) (node (lf 53332287332425) (lf 134700240994326) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244315) (lf 828755799320117260) (lf 3244315) (lf 3244315))) (node (node (lf 3422740499) (lf 16644137080) (lf 3422740499) (lf 3422740499)) (node (lf 34638576115755) (lf 981884781439172662) (lf 34638576115755) (lf 34638576115755)) (node (lf 6913024067) (lf 1130500274633703462) (lf 6913024067) (lf 6913024067)) (node (lf 3424597) (lf 891797393312579610) (lf 3424597) (lf 3424597))) (node (node (lf 6862900449933387776138) (lf 981879282806915112) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1613893) (lf 13422641224) (lf 1613893) (lf 1613893)) (node (lf 7315693613) (lf 1130534361642156102) (lf 7315693613) (lf 7315693613)) (node (lf 85771235426332) (lf 1071961177267748926) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 3557138437) (lf 15301640232) (lf 3557138437) (lf 3557138437)) (node (lf 119860593516682) (lf 15301689444) (lf 119860593516682) (lf 119860593516682)) (node (lf 1693419988264583272) (lf 7010528434717234380808) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 11543863340))) (node (node (node (lf 1269899) (lf 123154362794070) (lf 1269899) (lf 1269899)) (node (lf 35737416605737) (lf 1008922871206674484) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232909905947) (lf 16442900502) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227943) (lf 828747003763834900) (lf 3227943) (lf 3227943))) (node (node (lf 14295408787) (lf 94568469331996) (lf 14295408787) (lf 14295408787)) (node (lf 12953559213) (lf 1026922976736215098) (lf 12953559213) (lf 12953559213)) (node (lf 107598678076773038304280644) (lf 1103489672254357546) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408225) (lf 91266444738592) (lf 3408225) (lf 3408225))) (node (node (lf 103914386186381) (lf 426024) (lf 103914386186381) (lf 103914386186381)) (node (lf 8412670170696942895236) (lf 123159530176596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1933488) (lf 134705073422430) (lf 1933488) (lf 1933488)) (node (lf 10470088732) (lf 891817186803892286) (lf 10470088732) (lf 10470088732))) (node (node (lf 127005875364007) (lf 1116987273641361452) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 1130500272620437512) (lf 13893198023) (lf 13893198023)) (node (lf 2056429) (lf 7453340364479616499720) (lf 2056429) (lf 2056429)) (lf 136347495333899))))))
set_option maxRecDepth 524288 in
private def p25846 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30ce80981a9191230940d38c7304c63184064818f00a202e462480a10c7a1d14314908d186600cc1068062989301e403a8c6921b23052612c5f707ea0fe463e8fd518f102760d380b9015a01442fb85f9055a423c66480c900c618a431587450e8e18f432886351892027412c825d1a3233f484890d9046a08dc6128027011e05a40b24c49834e332406481a91a82063c02885f720a6312406c8113088e34e47ea8d3b00f60fd40505053834e332406481a91a82063c05d80ad00a24234612807501420fd48298d3aa1c334641568c6a8d0309740e380790c861a0405081fb0a1615ac2b98d5f1b05424e2fc826d2125437e822865ea067003405090330c2d437615c909ca1b709bc2b946d18d761b4286cc07d0bf2091411850d78c7e028286ac26f0aed42062fb85f92102044403f80d702c9434e04090aea1a342c419a50cfa0f606ea866c0510186023c03290790c6d432e06e8110a1930b8c11150c7882612a424250c58bf2430e0d390c184da0c9a85fc0790445058e03f86030c0217dc2fc826b0526029c06881630c4a03940c6427f84fe0cd2857c5f9215d42f62d485990bfe140a85dd0130b5a168409b8d6d05951aae3a686aaa17301440648193037604448228670a16f114426750b58c0217dc859c4d5096942c639d86c0a15f07341388234a15b130425a50ab84d60802854c5df214f17f439c874d0e9542960098041031a0592851c603025e0cfa850c5690a59188e31186e2a13f3f6c263509d8bf20ce419146ef8e9a1bba84dc9e70b3216a42ff8ab703ba140c5ef473b8e7a1cea84cc6450141425e169833ea12b404c65146dd8e9a1b72354c5bf05320a9a313c3310c4e1aa2848c07f0bf24242849c1a7065542461198231004e02e43125013834a404a846c07f0bee17e4846508f80fe17dc2fc803100663094624908d81ca05ec0b2508b993a152c65744b989722fda844c27d210f17fc2bf5085881212ea6b6c0e5204530de05380ad1ad930468428c37182205ac60c4c3782e205b461b50859876324c0b78c1ca10717e419582d3064d41ae666819318f931768358c5d03223182840c11101ba036461b507f844a028481986868d0b1d14342507d8bee341c7ea8d04a0f719c483cc7350c5941a602a821120d1046602980a10d2a046283ac0d701ba41d283bc7570d5141d68118c96a0e702ec195507181060f7a837c0cd01962fe2836c07d012d41ae0c98199192541a60198062a0cf33ac2898d4ea0cb1d1c31a50638bee325c65785131faa32b27dbc5950bfa3edc396467d8cfa41863a38686a0ab015482a505f880a414282ec07d0082024a82dc123030d186e32080a08c2b028431e86410c2a186c31486cb000b001403350598e6a1b2a367c6830df61b3a82bc05500ae33a282ac1c703e9414e2fb83de87330d2c2238398a0a317dc25f504f804e08d2809c07f202541367ea8d58a09732b47ea8caea093018c0008110a08f1a5405050458e6a195234ac6550e6a190230fc61f0d2900160028392a08701dc03c8c9ca0831d14328503f80a600d4064901180c6028480886288cc31c94330503d83ba2e7a81dc5f906720adc191501d80fa025233dd01d0cf540e60cc8110a06f1d1433d50358e8e1972819c7470c7d40c633681bc8ecf180c30085f900fa01fc0c48779043e1d9a817c5f9064e02fc19683f1205b06ec05090110cd940ae2fc85f7205301fc0b15027865609b41a1500f8b5a168402d805d059a403a812c0a70525408e0d38624a0430444031901f8ca240763a286288c971d1c32550178bf2020480b501b8c3e1a0a80cc6830142187c32250138bf217dc809501784e608c280ac1c703e5404e0758166a0231d1431e4d6d808e024a6afc5f707f20fd46af8fd51ad9403e2fc80b3016a0caa806c5ff0aed1d2602f834d07451a9e3a485fc8c4b17e42fb832580fe059a191c32501720c8a0e8c6250d4d073e0e781d10b693ae60f78eb8a017170416c85eaa013170423685e68c47188c3a050078b9214d42ee50058e721a663a686988c431cec31086c10661400e2eb90018b820b5c2f44fff8b9e0e342254ffd8bae3fd62e082d70bd51af62fe84c91fea1d2a313c6270d791a863ab86a09ff711e47f64ff98c1615da7fbc6dd1feb1d3437f4fc5836e0cca34dc2a70bfa3f1434d45e18b721782398c7310b293fce33386df8e7a1b7a376c6ed0eae198a7f8c6db1fdf1d5c3764fed8b82179a7f5c44b0db61b9e3ab86e69fd317e417882f3054608ba7f3c73d0d353f961488289017d3f8e18086109fc309c41174fdf8bba3f762628fdb8e761cf438045018b86140430584349fb316f422a840f08453f5e009802906f53f5604183ff06aa0f8a7e9ce1b1c3e0ec470642f58bf20bec17a4fd18bf20bd27e7c2ff0c210e7e02f839e9f9b1b347e5c7250cad3f2605880b700593f1e2fe870b1f8b1cf43a74fc38aee15fc1378fc1881202fa2f6c5c10bd93efe30084d48973301c2408c0c896b12e405d84b49f7b17f4198874b0e9a1afa7ddc5f307b215647dcc4830bfa1bb47dbc7570e911c263a687089f6b17cc1ec84889f6716e42a084650bc53ec62dc85cd0bc1106620b841900593ebe2fa829b060e0b927d6c5f30952104c2414fab88b20efa7d4cfa91586119456a4fa988b6117456245dd8b7217721dfc38d077d) (q (ReplayFast.packedGroup 6 0xd3c11a8d0119ba0abc83e42ab87fa30cc0c7805100ee028432187250d6e00bc0d580bb015a17dc1ef82aa855f144c32242ab831e17dc15586351a750aae2fb85ef0bf20b8c57c8315160a120423f85490a8633ac5f682af05563eda31cd01903e900be0178c808c6b12042a58bc28c5b00bc0d68c80850b099402880cb05090f5e1469016872b0e841d4806685031d343978594805f00bc6684223846e088a087c5f70bf20f5c1838af880d717dc591402f8c6a18e4087802f072a0aa484e8ce2805f18e40d78635021e33cc83a80c9031e02ec05c80510b52168466f900d0ae633d4294821b050201ac031803707520ef4017803319ce33c461f834d08620dea140c6290c5a1d1439a86510ce2044c35a81be821f17e408780c90002063c05c80ad00a2083406f86290c5a1d1439a86510ce21a440df81bb0e4e327c12c8281046e08e41188c9c8e4f05a40d7818f01ba05ac0b681130d6a34846178c5704b20a0411b8c368d6b17dc25489d0821f043c154909d1a5d1a0e31480df80a2037a31ccd3d031e1a0c31c80c904c6083460a4693851a0d0231cc683021a00040d886350192063c05c8051192e339406e90cb0c7242e432a8c1f02d205ac39a8c3f0d6a30dc3498cdd04be1b2617183128d07043400081b10c6a03240c780b900a21b2464b8ce500ee03746718639183e1a0c0b4816b187e30dc11b869319ba097c1718133006a071467882230d121a1c39a87470c5a19543378065022611640df4693846e014486c8cdf04b6085401a828100c641e434846838c72307c0008c970c6a03240c780b9015a17e40dd86830ce60c3c171872519ba1a4c11890d9046e337c10a82808c73000464b80770c6a03240c780b9015a17e40b681bb0d0619cc171872519ba18e411882370062023a341c0dd00ee1a0c0a546358bf20cb41ca82a9064618d4364c2ad1a791a3e028803500c91a0e2fb865d0e8e19bc85681bc8c6b0cb42fc839505520c8c0648001031e01443018601192e339403b80dd060e338c31a8169030e052c08281330cbe197457a8cf10e6a1d1c32a866f0226114c0de46358002325c05380ad0bf2245c0b5816d187e307c0238094872b33b4087c10f019200040c780bb0172014410681c3182a1a3c13286fb19721a0c1ca410f80a2063c08740df841a037a1cac1f70a1615ca087d0cb0ca21d14314820d0192014406fc03500c5000662480bb017202b42fb90d3021e02746128000813b01e46844001800200168698d08800330cc04e8005034e063c02880df0002423c088825f208d037e619810f013a00140d3818f017602e405980ad00a217dc2fc80df02ca009c01480d707c6044432b87250c861b34050825f04c2080c69d8d470a1614841cc8d3883d7097c12b8d1881bf05a408781a7031e01441ca8c3301be028412f8d3c81bf027400281a72026063c02885f70b5a168431e86410c861d1439a87250c5219b432a806300ca044406c80df0c6a07ac0de8ae105960b5c54f8bc50b7e0a9c8028fb28c6b30748468c3a872b05a411e80c3021e027400281a7031e02ec0598051011e433431b863507521cd43a386550c7e045c050844704be098469c8d470a420e92087c1a91ae90276002809d0352069c0c780bb017202cc05680510bee0aa43938cf31a82335c86980c91a1e01e412f8035038a323481f80630c521d14364861319b6359c7ea83e31ab200ac1a2834f041200346a5850b021e0ebc1ca4cdb817602e41f983f71ab2360c664c5210ae5323639381a904323602393c72718930274676403780a200dc1dd80648e4f02ec05c80ad0bee1c9c612c3f507fa0fe46af85730a420f7c6a74727834e014439386c90e8a18a401a8c251992032403182191a89309601a87270d921d1431490d300a2312466080c9184a018a624c7270d961cd4320818f00a201e412f80a11867032466847278e4e434c1548005034e063c05d80b9016602b42fb820100560f8c6668d3b1a0e01e412f903f043235aa393d0d3000a426c0d3818f00f61c9c2a58cfd1982099c81f8c258432344a393c2a9000a1c9c03d90d3000a069c0c780bb017230cc2b9807b21a6014428583990a4234e46658c251a0930ce6a38cdb1a2e309612f903e8e4f02e40598051040e142c1cc872704323612393c52104323572322c3af0725001680981a9191230940d38c73013a31948698c6904be3184064818f00a201e405086450df61c9c32087350d9618f43a28629213602ec05c80b3015a17dc6198005191e152c63e83e3005615b42858202800b02ec05c80510ae614842858c79191a0ed40024c33a02608646464c1580a21a3c37d868303e6001c00190208d1f01443188659209107a61fe8d5e813b083404e9013034e16b42d081e905a226421ebc5f715c107ae3398657031e02b402885f70bf2044408b80d7095205940b481bc813b069c0f582ad013a084c6a241eb834e404c028860318c231cc064826303d60d048708211065e21248098c61034e31cc19781a9191230940c78285814218f43a2868f050907ae8098c33182a00c40d48c89184a069c639826318c203240c7805101723124050863f0e8e185c31e87450cda18a4319909b014e02b42fb85f900c607ac1eb816502d206ec047832d046e0a4a1ebd013017602b42fb802901ae0f8c00683d718f9) (ReplayFast.packedGroup 6 0x4660058409021e100c1f880b1000217dc2fc81a3195e359c675901302ce31f406b82ad02310aae00282aa8c6b03440c642ab84de000415585ef00be30fc68442ab84de02c420181a305550a1600580010bee17e465682851a090aae00580010bee17e46578d07050b413c0b341a387b2426a087c19f034632248098cb48017002c0658d1d021e002c0648284821f002c06180cb1a3a34f4155891680d7043c03543df85c60ab455e400ba10e002c31c83de88ff10246ba43df9a7a0f7c2fb85f908fe001400545438bee17e457c4395888e044a04bc28d012d0aae1ef8542850b000413685f9064e0ce4662400b8002002c13685f9064e0ce46974267833a19120f4c25d2029002e69e83df000217dc00583f1097e0fc42fb826703d2360c1fd83f7050a310a133c3f10bee17bc7ea82ab1ae9002e00586b507be17dc2d485a1080a10243938c15184a33b2005cced033601dc0288c570c6a099c05083df0bee17e43488d7b08fe17dc7ea8385033601dc6ba800b20fa09a41ca400b80be0f7c00085f7114a002c05f82691a11002e0a186030c02034448b8cd1031205b4005469187be00042fb85a90b4214b46218c190d2118d600085ef04de017c61f8ced1a12098c0e3863498af066c03b805118ae099c050863d0e8a18a406f8cec8d230f7c2fb85f908fe1a4262bc19b00ee014420184071ac633b46a9834b04c6028432087350d96315c1c983b51af1315e2888d789893020413480be988717dc2fc8af911420b8c6828269187f17e40408231186f0a3c05f4c278bde4032612c52d1833144c5df469581421a5408943df87be17dc0008c19097d307e0688bec983b17dc1f1c08307c530661ef8409201930562028d5297db017413580be922f30ac3288d088bdf16a42d085ee8e5f09e4664463580a215cc28586351af117be13785ee8e4f10246bd46b580024142348c63d0e8a18a468b8081215e037c67b4683855a305233fc409097d194613490d88c7340ec697439580a217e404090af046a33ac00e802b03820994050820d006a18f431c87450a160e5483343df87be4032323d0790d1119160c88cd68c6b084c31c406780ce0282316c4811ac50f7e1ef8d748c2b17e40408275046a00ac2fb840307c50f7e24085f707be358a2f7c5290ae50f7e041840307bd019e320907900cd000661980008a930b8c69e40039a720b8c0014001800240322a1c5f70bf211fe1718af887fb191c05043979912120463e4223991e0fdc63e400382d2332c0b5816d189a088c61340018002000c05d80b9062b33246a9400180024032157c447173908a6660816b1885088e61b81c5044506c605380ad0129002e2fb8481126d000605d80ad0bee00041f983df1ac500066bc80bb031e000c8698001208602e42b9850b00160ed4684825f04320aba005d087000600040058ca72076328a005cd79001606bc69e400ba10e000c0058d41207634d2005c3b5017602e42b9850b031e34f40d581b101ba002a0d8d087000600040d8903b18dd002e028844702263f341cb400984be0b8c004800b029e0f6c11442af80a21852142cfd51acd0466223811884b718f4050402f83d6096c67e400399da18b46ba802f017602e414285730a1600040c780ad00a217dc2fc820d0006324c06482af062a08d401581c107c618e403d8cae862b410c64e81c70c710abe2fb83f507f2412a001ccd100ee083401780bb01720a142b9850b031e02b402885f70b5216842fc80c90a520e147ea82af0382000c0e3823520fa0fd480842af8c720aae1fa8d62805f00bc0d58ced04c634f2142c02f03560a14133c2ab04ca099c67242ab99ee098c6a34285986618b4000818f00a20a1467b8cb91b06357c03b80a10c7a1d143414285986600bc0d5862d000217dc1428cf31a8232d41558d0f05c60abc1fb83fb209a359a157c2ab1a1e071c0008cb500ee063c05d80ad00a217dc050863f0c821d1c39a86870d9608a42a58d671faa0f8c6ac8345069e144c3228d4a8557000465a8077031e02ec05c80b3015a01442fb85f9046a00ac0e083e31ace083401a83f70c72028428585130c7a35643a28394850b30cc01781ab031e014430185f707fa0c541a082ab08fe01dc05086410e6a1b2c1578285197a3394675854319bd0a160e1820d0509150e197848116450a161fe818f00a201dc05086410e6a19fc30181ab068218e40f98513055215242a18285199a120408745498a1602ec05c80b3015a17e469c8cfd046a00ac1d34543850a0cbc2a1810e850b01dc1fe85f716460a142a1c4811a3511fe301802f03560d041fe8001031e325c6538c93193e0844197884905090aae01781ab062a0ff4000818f00f20aac64b8ca71926327c108832f05090c561fe8c330002063c05d80ad00a217dc18a909b192e11fc8218c9d211602842a58fd507c619048318cad068a0d3c39a8cab0d96191223fc001031e02ec05c80b3015a01442fc823521b200ac0e08c1900ea00c410680a10c7218f428585130e8a32b41cac62907290c561fe8c33031e014403b80a10c7a1d14314831501be32f218ac3fd1866063c02880770142190439a86cb05560abc31e87450c52000405c83151866037a18ac6030c0217dc6758cdd090243640c48c1f02da24da157c0bb017202b402885f70bf20f4c1f1802b068a))) (q (q (ReplayFast.packedGroup 6 0x8ec0d48c0d07ea028431e86410e8a1cd43368655037e044408982a9095201aa11dc00120262fd4029807b0bee40ac0b481bb0ce61c9432180a107e20fd425f8c0c846300045fe8bff0c0617fc8468bef04a208ec50d41a39a7a358c0018005202616b42d082d10c060d040d1806a82c701ec0508d1d019a3342087d01318c231ac0ca80cd065e028431e87450cda06fc0dd8c85098605a464481a92055025e06c8110800b34f46978003012e017400290ab004e18941ca8015014e04d4097802b201a18042d58599086e017403885a90bfe0f7c1e48503070100166b185ff0aee0e5400183db012e017406981350c02135403d82d302c608dc097807107520aa480981430bee0f7c1e484b5021e0d1418a8c8100a608c400286fb0d1607141124345812e097c00243158c02135480985ab07be0fdc1358599086e16a42ff85030bce02ec2b9850b19020e041a286350e6a1be466885f7096a0f7c1fb83151aea35c422384c307b212ba31ac0530d9619541c9811101b231322f3c07f0bee17e40b3822780520e020a7c0011801025e69e8003202616b42d082d1029e426c03f86030c0217dc2fc80970ca209a411343db808601fc30186010bee17e485242318cb2044406c8c52844f08d40138165031a428c0978226812f000c80985ad0b420b4484d8603012e0cfc03583d91ac5025e0a785990b4204d404b85e705b5025e6b1814f01a601fc1188041012d08c6684909b0c0617fc1298231043e0f642a142318bee0f6451c4227855634aa0cdc05300aa31920a7d09b202600042fb8bfb180e2fd415683d915c1000e0018cb0801304740764003a10e403469e8d63046209ac113840907be434c821839501a6000c149800505c600240a78cd104be08dc1ef83f701a609ac2b9850b00ba11fc18a80410696071403890c907521a343688392829f0b8c12f823707ee066c050863f0e8e1974343814e80130f7c20485f900a6015c3ac8c79035a2fb2001c23107be0fdc869904304d6089c20485730a160e5430185990b5217fc196833f051a140c00282e30012000c1ed854999a211fe0628c2a87b7034c301860107b50fde1f98d528007000c66840098bf21e3441681d90f7d000e12f80d303360174050863d0c7e190432187450e8e1cd4392866d0cba1a1c36586b700121b2415490ab002a008c0388bed075206ec1c98002844f34f46b183f70461053e8648227000e0f640a743f7a1a635d41fb8d0887bf101c39743db8bde4172118c231210d0e5e09482d0846308c465841b1808206c2118cd3d1ac60e5c05c80ad0002180c30085f70b5a16842fc83db05a215243288231051a01ac31c818908fe0f7c5fd863519c511fe035847f028a244231cc4811ae915262d685a107b60b442a44635826a42ca316c47509a9152668482e308fe32041568cec87b70e5c05c8549014e02cc05686030c0216642d685a90b4217fc2fc81ad07b6194411882350a0606241468015072a04a403882c902460f0c0358c110902251c6c084fd1a950f6e1cb8d0905c60f6c0d6862c88ff17dc2fc847e8a9315241cb45ef825e061a2a4c0bb184d11fe56083d915790e5e1cb900c87bf0ab4640439799620e5c23f840707be34f223fc5f9010209a411a801d187d0f7e1cb808104d217e411a839507be358c00585a10b5a0b442fc808104d208c46ba8481051a01aa1efc027003a16b42d08129059204821cbd00d196211fc2a485ef00be101c82f826f0b5a168416883df01a602fc69e85f70bf20b8c403882b10620e5c1ec82ad19d517be2d685a105a217dc2f7800b0c6a34ec6728d391a8231cc223848115a627040f7856f172d18d600585f905c6150c1cb863519d6353c6b382ad088e2aea31ac5f9072e120467982ad07b22b021efc5ad0b420b4400085f70bf22fec5fa8c0309720f7a2a4c26f0b5a168416880010bee2ff467e8d0719ba31a402c80d3055a152420380bf10420f64408454998d217dc0058d051a1e111c2408ad288ff40346588d0908fe17bc82f85490c5b000460681291a69152631685490a8511fe6848d3d1ac611fc1fbc2e307b712042a143958002302a04ad05b01290aae1ec806a8233120469a400b881217ba000c119055600042fc827706560adc2fc800b0002046419580612175002e08c82ab000217e413b832b056e002c65142afa18a424c19c82cc8557421c08c800b000216b42d085f904da0c9c1958339212a0b32142c3f71af507ae1428c8e82330464843402f83d600bc67c411982324032142c54b18d1046669e826f0016000430186010bee17e41558119001617dc1428cb108fe404c1578c80850b002c204810f080e0fc405b80b1186609bc00080510bee17e41428cad00f2097c8098167014231e406b86410e6a195408883db055a33a208ccd3d186609bc00580010c0618042fb85f902320aae658807f2056059c00d80e50c6a02fa08cc00b0812043c203840307e202dc05882ab04be01e402880a10c821cd432a8119072a0f6e005800100a217dc2fc8cad2026059c63c802701ae044415490aa872b002c00080510bee17e40d18caf1ace404c0b38c7d01ae0e5208cc2ab00f2097c0058409021e0fc402880a10c7e1d1c30b8407080602c408c80790016426c00080510bee17e46568ce91a9e059c0e383db01ae039400680331899) (ReplayFast.packedGroup 6 0x4072125c24f0c1a092a335c27b065119a62f4843c8c6f023c31b907900c50d4e24a861706650d461a983510b691996031865da03e0fda32dc2b10d421a5a30ec1e50c3a1a2232bc4930cab17bc26246518b5a124a167c41106c6108a163c2c70b4e0b3a0fcc1f90d9e0e4a326c193207d191603c90c887330fd41cc44b980ea433204bc193012d000600084b880c70144031406980a201a2032c05100c915462f885508aa717c42a9454f8be2153a2a6c5f10a99121e2f98486890717cc241414b80ee052a0f9c05503e5089603c82248727015c1c9408f80ea023a0fbc05503ed07ee02a81fa83eb01540fa41f980aa07e2089c053022504560298114822f014c08b411180a60442153c5bf054d10a62de8428884f16f421344258b7a10922efc5b90bbd0b962fa82e4891317cc24444858be61212174c5f505d10b9e2fa82e68bc716e42f144238b7a108a27fc5bb09fd190e39e87308c831cf4374463f8e7a1a9231ec73d0e1512463a684908c731d3436a46358e9a199221cc7350871187639a86768c331cd4326425b8e8a096a21ac7450869185e36386c48c271b1c35945ff8d8e1a7a2fec6c70cd517be38287028bd71c1437a45e98e0a1baa2f3c7050dc516b638286d88b331c1433445958e561c722a4c72b0e29150e39586d68a131cac36945078e561c3221dc757087514163ab87188a071aec39444cf8df619e2257c7250ce510de3a38436892f1d1c33a44958eaa17f2249c7530bf912463a585fc891f1d442fe447f8e9e17f221ec7330b2910ee3968594801b187400644398c32003221bc617001910d6309800c829f0324028814e83d301540f443f781ba014c81c414d832205321f0c05d21550f762f990c687b702047f043d78b86140a100c05d04010e9e04183dc874b020c1f0420980ba0822102c05d0409080e02e8202840f01741034235810208d2117c081045d08ce040823285e317e417843a38b8a10da1d0c5f709210e562fb8492868b17dc24a432f8bee123a18ac05f0741048602d8120812701f4049409980fa026217bc5c30a110bce2e1850485df170c28342af8b8a10f2155c5c508710a162e2843484cf171421d407180b201c211dc5c10bd108c62e085ea845317e417b42238bf20bca110c5f905dd058603f816082bf01fc0af416580fe05920f5c5f7092d06fe02f83a28377017c1d2400587a600120d8c5d51fd9068e0008c0c833700046034185800230120c1c00117fd059e0008bfa82c700045fa414fa19e018a0a6c07701b605ac0a54119819641a2087c2ff049902860c2860f0305025604a816d02d638c204ace5502de3a52035c20b050500be02f83a680171bec35c4005800616b42d0800520260aba002c0030bf2001419183d72136000c002909d19460014001800b213a17e41918cfb051a17dc2a1821f1471002e001826d0bf20cac0d7909d02310016001826d0b5a16842fc8005059a06ac19383d7014216842d68005059a01ac00586030c020624091802e80d716842d682cd01a601f402086030c020252005c0030b4216b400282cd035601ac82f800b201901ae65886030c02000c0c480a10bf209b42d085ad000a0b340d583270bee043c035814d19ad01ae3018601031217dc035814d89021dc40918c1080d7343c0358c2e821f33440018267014216842d68005059a06ac807810f000616842d68005059a06ac136900f0142034c05f86030c02062403d85f70bf233ec80684070a92415c0918c1112260884817410f84da034c133807b090233cc6878c2f00aa09740b680c5205d0286002814e80d705b414687670ec100be608894e800b0aa484d8005000617e41368339064e06bc86e8c5d033601ec3018601005e194480b8189046e01ac09790811822195439a865f196201ec06e83d9029901ae0008bf717f212e45f780dd007605b4062808f029a18cc3a2865a805f17e4001826d06720c9c86e8395000a06bc01780a100d63342050c5f9000609b419c83270c0618042f781b080d702ec62e819b0c0618040c4847f025e420432b87250d0233b2017c6030c0217dc64e8cc11a1e120409a812f099e34340c38229098624c2002c00321ba3202001c02f1a56000c002802f0b5a168480982cb2136180c19e82ab1a4500be69e8603000a0d040019013000218040178c071a36333463e812f019a0cbc09a8d6500d606a46b384cf0882130c58c406b9aca404c63e8c4f01b2014c666906b205605a40dd86710e6a19540898441216a359a017c0050346434c01786030682000c035812f026a0284029819f021e02e40d481bf02c630ec66a8cd701b2110411141638c02133c0cf8167019a0cbc0b141bf87ea336a0b1c05300f601fc2fb85f902c605940b4902c82cf347c690844109862e9a0b1c05300ba009c06b82010552058c088410f80060014301834121a600bc03580a1033e014c03f86010bee17e48158167031a035c06781bf021e07ac111c11302c7195c392864302c507ae66a8441216a335a0dfc05d07e202fc13c8284821f000c8158169000a434c01780a1033e014c03d810f019a0cbc816410f800a3472050c07b000a434c01786030682000c8098c6118d60cbc050810f07e6088c1ef8c788143434c02b884318f20f7c0f5406b80f6404c0008bff20de2fd45fc8053033e0cbc1188bf101b2)) (q (ReplayFast.packedGroup 6 0xcec64c80af00fa008c03f8cc90f9608043ea818b0f7a326405780ad00fe05147598ee7055a0cac77847d599921f2c14d85b90bea01fc2518761028a1f547598ee7092a0ab4651418b8ec20c040c5433b867632243ef4cb1854e17fc3a185e098e701f403f8189014212740778cdd0f951f562ac87d48d03323c63982e30d01329e233828499130bfc03e8081051a330260bc297054d0cee19d883a90e301f403f87f58946062e082818a8ec70c04644433b85b2237c64c807d010201fc3fa833b0ec61d7c6478ca719921e6c0a2808d1c791d8e0578023040202040eb88710ec6305c6e682191e31305e03e8081041a305c6d28d8f0672377c6e182ad02da1d923b1c12f191e1d8a438c08100fe3b941078eee86770cec64c82d911be1fd405780230402087c65883390bea16e4410877910e21a040778561011a2fee5fd84948d0301f403f868118e532c619d860f015e02b4195834090e317d42dc88211962173424d849910e215843854c17841a082c6ee433b85b2237c3fa8ce5182e0cec16c88df0fea335c65a8ca71992339a60bcc9905b2237c3fa8ccb182e33143c18cb5991e087c46b4c8f810232d4647816d02de3a32647ccb500fa0204714816b1c9d305e041807f0c221674647834519ca305c673c7f103ae1e6a672c76303ae1d7a60bc07d00fe051460b8c3502e23242665c0af015a020c1958002998b329c664812f004602bc100807d00fe33143b2878b102205146724cc5994e33246628cca99af01f4040807f028a023471f82391c793316041808100fe07643af879b0f5205146624ccb825e329c66480ef0106020466583390ac6226466b88b699970d04182807d00fe332c10f87790f5232c4672c08d1c7608346c54ccb85360b9435885990ac61dd444c808100fe05146658176996332c43bc474f8b721184249847f0bce1d3a3fac30100fa01fc64480a1031203bc082849d0fd21aa42ff85f50b72338a3f4c5f50b721fd43f487f10ac23212671c5610929337e1ec848299bb10442124cdb884a10444084cc9810601fc24d8cc899af087c1ec8f491d820ab478b4cd5884a33461538ccd8bfe1b92665c2411dd1332620a8344998b087c1ec8eec8d031a041568e771d6205c471b4c99815a0084090468180fa01fc76c8e7b02e238ea174c5f5010201fc1748c990d0133062b282508d5f16543574cbd891e141c27f4cb580fa020403f8e3d1db605c473e472b8e56153a658c145113932ae2fa84908ffb1ee42ad87fc98af17d462b4c7380fa01fc637cc7318de3a440b78e5098e731cc76e4c798bfe31e2653c0210022042a651c61305cd327e2ad882099270a6434d4c8f804200442e2810a90e321c423088a8991b202c2308818991301f403f84a103113216230841119031d5423f4c7d9632108a63cc7430bbd31ce74081711c8531be0b5816d1c5931ae0b78e5698d309c40e68202806f00dc632d01f022131864db8365134d31762df82430921315e2ad821f0d4e41dc172405580aa070c21a4c5381ba1a52627c4c31c393136068824520d9310e0d382ed02bd06ee20381ba987f09a41174c3b8b7230de8538fb08d1b140c3464c3384da0c82617c5ef092530ae21b862a8d2b014c34a4c278332052c86f81128c8f191c85f4c25838e42fa60cc1c5047a42fa60ac24901a241b2608cfe70d81303618b829d0441302e20784530849301e24f8610980b127c1424c0381ca057a600c27306512ffe20a828497fb11a45694bfb8bfa05da5fcc5630afd2fde2b1861097eb17041c1c3030aca18421bcc379002e0e0a5f8c5a90c212fbe7f68bed8b460f5a58cc5e709252b4e24d841507452b062ab870c957b1b7438484ff0b1e108a55dc41504cd286e2ad85518d4e14142a849c188c21782498c371055d245e24785950aa5244e2d783d68d5b1ab47f386a89087129c1d0483188ae1d64212482d893a1e32403c59909251efe37f84c48f1b055c1d0450186e214023b3c295054d1d662f387578e8217823aac6df08491d4e13983268ea31ce42f0474f8e7610942c285e08e9b13a4273802c8e9710541974747850e30da3a2c2fb0c211cf685883328e6b1cec7d8473388d61332398c10507451cbe07a81768e5b115c385472b8b2a123a394c133030d1c9e33385fd0e7612542c085e08e4b1a9c14c907705d11c7685385dc8e330a342bd471585320ba2386c07b00f21ba2385d0a70bc11c1637586668e0701dc03a86fb836e05d237cc3dd0deb1bc4375c73b0bc11ba626d85528dc7104424446d98092407236bc03900a603141898097208218ca189c171011d002e84c800b062503e601e80f88dab0694075815e8da711d4269466f811e19bc0de4575809241b2074c5750c21039e01480e701d200bc28fc5190a3e16d2368c60d0aed1b3e10681e88d97091c3084359894618421abc35906ae16d233dc35106f507ce0e180df0cf607ca07cc1d701f11b2602d81ab017d1b1e19d86108d8b011c83646b9864e0ca417e86b884df09bc14946bb86521ae614e8fd08d6f0c0c2b282528d6706bc359466fa0ca19ba35ac03102da053a359c27b1f811a9632580fa8d3f41ec0de469185320b92345c48f0a860fb2343cfcb00191a0683b86a68cf3170430846778c1a15fa33ac25b206119ce1a6802e862b101c1a683148cdb10ec34b424f8082) (ReplayFast.packedGroup 6 0x229c40e48d38b0e0a9a454c52b036a22a445548a7914e22a622e887e914f0ea400f800f06f610c402f80591c1e22967ca83bd1f2d207602f8ea510da20720e5c01f001e11ac1bd41c98396072421d481d80b23682295c059098214ac6d084c11039222e1d68e04902320446ec481d8a5606d402c8887103a386a443c059026637d242cc3b30bca3e92295c52b10b2017c443888b077a04cc7ca488b836a207402f81331f31221e1d983b50a5621640998fa08a5714ac436c3b51d5514ae05b80b300be12f475345278a56168c29348599d3a016c02c813f075206d423d843110a1215e7b083b51ed5214602f884d9eda212e1d78f64908310c423d483f81f6107423d483b90763b7c0b78e52907705c40b58e44903b119422c888a902b0bf4193480d816e007c1d348099012366c6c3816d1b3120264048d8d02de36d2404c17102d6362a3f1cff708511e96149857e8f3f03bc09b479985fa1faa3cac2ff051a0d0a3c4c5d705aa08ea383c5670c21084e2078422836b179438382d9036a1e5402e8f3b00b63b5444887910e0e02d405982d704261e2415683291f0d084e1098fa48f2b06d4448879500b6017c768805d1d761e4476b8511042606c43d247958e0e0b6402e805f1122110c79881b50f221c1c05a80b305ae1e543c482ad06523df23cac05d00be3cc41098f9a8f23017c02d80591c4236c42218e108e0f06d42f2805b00be01747bb8f6f1d8e3c942218fed0baa175c443880d03de1e622f2c0b7016612f20dac45108f211c440e82d90bca0b5c09987910f3e20940da8795112106d638381b48f2b174c02f805d0f2a14a426b8877100222fc46985bd081e0a5c3f1479f8a1606d40f7881510121e7c406481d816602dc25e881d04761754448883b071a232241dc47910b9207602f8f6e9023082c6f647eb893a055c0c347e38aae17c47db47c38c22128c1bd475b80be01741da82131e59086e02e8059043620446e5421b80ba016410d820f1b81086e109821b1df91c0624e861087170e2c02e80590c7f083c10c8dd68717017402c830d9c3e083479c41b580ba01640da8859114e21b4443881d081e174c26286ff0e021b74320842308960eb41d78dd8836b017c02e805b0f86213443f875b101a20fc3f585390ba20a5c77f8ebd1e663a6c26281b9036a03641c587010d2a18fc18682b08f871f0c428884b0f3f1e7c26247c380be017429c838d1e651e7e20786ff0e021b7432084231ffe0d7c3f181dd03ae215c3e1879d8ace0bda383c8a710da207442084c50e021c1c320861704160cc4443840f0ba60ab4226479580be0174413479180be01743ce87990f221e5420784c50dfe1c0436e86411fb23ffc1b387a50f3e209e27285288cd3173c3348ffe90430a7440cc2fb05e1204678182111dfd203e05580a90ae507ee12e81fa9017033c03847fd88060d741d347f5891e16542a647e98b2a1bca3e9c2f918191f0e3e98fff0f851bb637681748fbf17e417c86108fb317242ee47d589b613fa3dec5850b0e33523dcc4a109a11b16306860b03121b140c3478389ca0bba3bec53109b2157427f876d87d216b4387436d86da0dd401642278026089a3b0c46b15a51ad60f78f2685d33224043418b88e208c2043c83b0d6a021c3ef87630f060cec0c5833b114a1264041807f05d1021e35a8763010e0cec3ec877d011a1d8410f88d08ec301f40408e5e8d6b0cec04386b50fb202043b687ad11a2087c7a3820f1e291ad644a87b90ec106460c886b48f730c0419d80af015a0cac19f47798baa08ea3b0c33b016202b403f8761096e1de477a88a5028a1e0a3bcc8a5095222d23b7c34b20651db60578765804608023b0c33b047602c4056808300fe169425e81ea862330bc26342e9868a169411fc4770461021e04388268317051403e807f011a3902043c18b010e0cec11f878311ae087c2ad829b00fa02041748e5f02da3c0211fc763103208fc188430f887a179c211423f8ec6020c0408cc9112e22a410f83d91e85021e0c5807d00fe021c11f830f06021fd2187c18b010e08fc66487710b7217d418786a71fde1de43b784c987b23eb2187c55b0ef108fe18784c1062208fa121c369084508fe19d830f0b9a16e42fa807d01021db423085e10e721244121823f1cbd0c4614d85b90bea01f403f83010312028424e80ef0fd20a9c2ff8ce2861f13042dc85f500fa01fc64f876506020c3c646880b0926179c0c480a1093a03bc66d430f860221c2043c18b0b7217d43b08087193e202c3538cc91fde20440a283dd101d021e64c833b031617342dc85f5010601f4039808100fe158424984910bde1ce42f0845b11120a6c10f8c571dd63afc72f8f4306220c3c043816d18a60fd42644761831616e42fa833b08c21d843dc85cd0bc21ce4248855b0abe22da3dcc4610b72327c24887390bc2172c407476188c21d842f3841d02d217d403e802100221ee407a810b084a16142f08e2b18ba1ce23dcc4610b7217d43dc87bd0102208410f8f470a6e207c3e7c5630f8f13941eb47bd9f621ce43fe84908f7311842dc85f50f72124439c8fb10f151ee62ad87a88ec316e42fa874109263ec464f418b86761ef40c587c70f9e1d8403e8021002201fc3dc810b01ea3a3c73f816d1c551f3e2e683010ec61f3c23085e10e721b74639418b8f7a)))) (q (q (ReplayFast.packedGroup 6 0x34c2428c5f1156d213622d870a908306dc0cd483f8002184234fc0c90d3d1c9e2dc87268cdf0314337408f819a023a35ac5370d691df61b2877c8e1b03240de40e7880e039a352c3b51115191606e8c26862700e418944b984be19121ccc057073100c601884b88cd7127c6534615893a1c322d0c49b0d4914b60d7866a812f014c04b41a380ee17dc03d8caf1faa32b403c8c9d21a6325c30a8cb90b52168429641858bee17e40b28029205202ec1f181a700050006059805900be06142fb80b7000212fc0d1480b8082202a3add01d00921d6a3fdc7570fe641b23c6d071074e10541a78266846741c41d3802b06b61e3411947f3802a005c3f7c22f017a0e9a386c157072919262b2870d0c911fb6306860b0fcf055c3f2c3a10b663f42386c5630e1a07740eb87d08f4301dc03c87148eb7005c0238abb07491d5e05480ab045e00ac1d3470d8f4207843c2452d8a2614b446546f5820a099a365c4950bfa05d2363c5f311451a960ab83b28d2b123c2a183ea8d070a74164464f8b961bd47d646498c16155403d80750ac61fec3fb870d0e3e16b42f583ed06ca1f9432487f30c9e1fbc7d687ec8c9f182c2aa87fb0ac61fdc386871f0b5a01ec03a83ed06ca1f941b487e706be1c6c39d8415050a114423687ff10ae1fb2324c07700f60d7c1b487e708ce0a14206841509121fba31bc26b040d133e2d88528897710240d784ba83f7071c0fd44b7899e31ac7714435893e0e8a215c5cf0b962f921edcfd318ba22920fac03103e9093e067824e876710541d0438b8b6a0d441c4c4ed00590e1e195832907070be47e8425b839a0f6a0fac0c30c6d07c60f881f511ea077447c41f583ae076448241f191c223b40f088e283971594149417f89420e0a0b1c55d09fd024e14b8fb68067016c02c8033012636bc02d83b51da5023e0b8808e8233104421140df8e721044341403382c6024c60683b30066037c40683a9003e003c1be80d90752017402c804f003e003c0bf80750072385c6eb8dc707e60d2c0c98171018a0dec20e846b08e203ec08c8649208210d40f88096833730bc265417f83360ea402c8dc71b2a05fc6f5887f0336221c0078c150d8d05fe1d480591c2e0fcc03d805d1bae036412c81f5088e38740e5887f110e02dc05980a5001e12dc0da847b08560d14836817f0e0d07d60c980cd0d29066e05a80b32106000a08cc0d904b6192441f40df833600ce04983b502c60ecc02e864f070e037c79c83b5075e00cc06c83a91f1e0e2c08c40df81920ed401980d900ba013c06f81f51e71037e06480b70166017472d80df0c52410432384bd1cdd07d603a81f4870f0ed478741f5838607d406f8387185504660e1811883eb070c10680750186037c3149041206e01540898389013e07d2341c6dd0845193e23583b5075e0ea44208f8e87670ecc04944cf82e205ac7244119814a007c007837d20da046427782370c9e133c0f346478342111c0894119814a007c007901d06f605a408c408f8482023a108cf8907763e5a049c09300be3c2a08cc41d01f5024e04986cb02c6016c02f8ecf01b2032401983a9003e003c7cb83bb0eb63e24031837b0c56107435240938d96058c06480b3014a017c02e805b0036003c0b4817102d63cb47678e691df2064c049815f046e0b7408c82451e96037c0e1825d0c8d046600d80b302be0b7402d805f1d9e01747968f550eae046410886830c523de43428c43184a3d2a3abc05f00360964131825d1ea6310c7a045e9881e172c22585e90ead05fe05980a50036003c0bf88ab01251b2e02c805f1c1918962d782668337017c02c8e0d1116387a0b1c84d0d96017c02c816310b237c20b1c84d0336017c02c81630266367a0b1c6cb109a21440cd4001894e02dc059805b00b2007c00d85f702c630743128447000221ea428cc4f00b20eb44284c4f80b204cc6d148518266367234fc69f00c5213662983bb109a2144627805f1d512146365885098a72134365819b00be3d840998ea090db158c3c1484d876a0ebc365819b00be21340998ea28d97066c1d4801f001e314c1bd843110da01641d4801f001e0dec2188da08d8f02d405286c70d960a4a629c05f1d4a3034627c1330335303602c8c0d1bea0ed47ba4c0d80be3db243fc01f001e10bc1bd48578b961782295c1b70995066e0cd84a700be134c1d9852a903b177c80282a6876731741d9452b914a129c02f805b00b237147078c4f1b56110443f43b380be01647e9419b8752207442b8c53181a0ebc1d9852b03363e2a295c52b10ae1352639c25d183131761d983b51f41303640e852b10ae314c1d4805f18ba0ee46068f8898bb017c7ca4c5784ba41520f9c20d03e5314e42b852b103a017c02c8e0d00b2386c02c83a907563814606c19b09a922ae17d815e91530c846fe48a798f2305a443c01f001e17142e1837e8337007c007843306f50016002819a90af2074443881d10ae0d7c60648578a5620741d4805f026611ac42b8841803e003c1bd47918d3e037a295c81d114e14ac3c881b500b2210409988599bf20eb46f74841875221023c8c1b50752017c0998841109914ae453852b076a2162295c52b016e02cc43f84bd0f21229e455881d1152229c606c05f02662132455c81d1152017c02c81331be122a602f88a91f29229e29581b51156) (q (ReplayFast.packedGroup 6 0x17c46138a251272286c5c085690a4d002e13a84cd001605e43f781d304b634e41fc894e8aa309f42bf44cd893a055c3ef859d07410fe610e83d307f21274613894687f316f43ef859d0b2e166c1d08157184e156449c855121422502005c27502f21fbc0e987f3043a05a4085800b07f21334607cbdf0eaf078452744cd843a0f4c2f880f50b7a156462e43f987a6214434585bd1a720f4c69d8d35120a15a426b892919722aba005c25b043a34e41e98757099a31e407a85bd0ff6096c69c8bdf001612341b489c1182e2bbc131c2f9053a0c5c178400b865a0b743ef859d17d2312c61e8c55181e0e8424a805707f201d40a182ed0bfa17fc0b98c47182e065c0628263001531e62ae85611485133607a821d0be216f448285590926245c2f3858f084a114423084cd19f51d5e428868b0b7a34ec48285690a4e24a213ac1790eae31e41d3802b04d308bc134827498f302f45eac293193d1a2e2de868a8fdf009c01487ee8d1727f4556856106d2023434541d38fe633ac1d381d31f911b2e4fe8561011a1b2a418c4610eab03d43a7417985f617e4418875502f219e424682231fa20a745ea8cfd163a0ca25eac0a701760e9c00b901d04a51f660db835282f305e45c7883102f2248c0bc8755163a2a1c58b8ce30b7e17c417d8559092a185c126827d066a06dc5bf46eb8a5e1f620bcc83102f21bac4a78bd509322adc07a8c7917cd2f565ea8aa501ea33943a746eb82f220c43aa83d30dd617c42de82fb127e126464085c30ab2124c2d68d45128a0da46904d45a16e348a375c6eb19c712642684c79a16e1d3e3de8ce28dd705e45548bd901ea17c42de8559092a17fc15385930dd62e9a0bcc8310eaa05e44a78b1d166a2f9c17d8c7882f320c458e81790e9d33f605480bd050e0e9c128801720392c76146857e8e9f25442f884611216156445285cb125d05e62f887550b7a05e43a78a6d0ab203d424985e718162c723a7c5f10e9d05e62f885bd05f606dc6a28ab901ea156424a85fd19fa05e26a2c461036e17c42de8559033531e663c8ab68e9f29bc07a874e98f331e469ec27d049934ae3fa85690aed348e2de849309221c2c2f387390b0a178c21184fd128d1d3e2ac874e9a430fb467ec08504a51d563fe875499f30e9c657c4030aed1ff61eb87fd0aed31e607a84610f7a31e2656ce891d3205b471a4c8189321d1263cc461036e33f2555c41b02ba0e824e0c69d0bfe179c24a858b084d24a6556893915551d5610e83d30eaa2e1c6138b8e914b16fc38547559a7a16fc10e883105f617e41e988a50cf212643aa8451036224a46138bb308a62f5a494c92912722eac2298bc8927315646564929978e114c5d44755843a1d546138cae8eab2f7c10e89470be216fc07a85590ea9229669e85bf043a20c41e988a5184e24a45f384511a56133624c84cc9253309c4a780f517ce1ef42f087390d32299c69048a59a7a20c41e98939093242dc63c85f10b7e270407a89451252156445249c18be216fc4e08bad0ab2103c640493998f216fc10e89391a5633e45e54c7997ba2eac63c89429273087449c80f51a4627062f885bf1a8924e649c8559138135163de85590e1535061b482129a7b0f4c10e8c2b0b7a2adc4828ab09a7715642a84d3986aa0ffc1d34d358ab2245a695c46108ae2e8c4828b9e9a4733dc5f34d218dba16fc212842301ea347c1b489429a3f17c42ac84909a3b0f2402283ce906312740ab88308d77058435d4d1b8b861d123fac5f109b6155c3fa4d1988b62e6268bc08308320a141d1834f020200b2689c5c50e8b17e43a24d0f81760ca2684c34f1a11343638d863d0fa9342623882849a0f16e42dd8aae8e7b0c1c39e4d0580662172680c1450e2921362e5884c87c7009c0148235017a0f8a674c0b9017633a2678c1a7064d1efe37787be803f007c6784cfda1a2178267dc457173d1ba62ab86e899f3114c5d64cf78b7e24145f04cf582861b8a679c53d13cd33c605b83e299db17d4649c5bf19251c3e2f3870e99d70d741a782ee83a7074c1eb4ce9846a00ac1f14ce788ae118c5a34ce588ae2e8a336c2970cda305a0d2c1a501d60582671c5e117f71ce434c86dd17f5336e666842499af0d7c17747058e0a30923aac91708fe163c3aa4cd5860a3f124e0c5f10b7e24142488917128a1ce42c189c09997124423f87391fce234c2ef4cc589ca32e258ccb19084d330618f82ca997317542914cb588f20f22657c9e703ba2f7a656c4dd122d2ce622d84651671304607a8c10994f10443718ff1084530460db8c1718220cd2651c3352162177a63cc40f18f11bf67f786fc993f100c2bd4c9d88c210a2145c28b04a9325e2e58a94991b03d46054c89816a00b263cc0f50dd520c61d0859d0bee1d12375c5cb10611b062e5845b0dd61b02635c6e50bfe305a39ec73d1f61317624a89170bfe16441534c539fce0a9a627c5b90b7a2a1248bc5f1122d310e39c85dc985f04ec1e3813698572a045418c278b762412612c1b702e53056207809284eb09d42bc4c0d839a09c411a4b4988be11842298b48920b17c42ab890497f71094533c593054d1c962fa8724920b136c48b48f58b7a03d45fd48aba14e178a452c5cb0e15222e55785571569221e0db86ca90ff17d42f88a6690f711842298a928aa317c42a8485985b6) (ReplayFast.packedGroup 6 0xf4c20a849b0b420e840a182410fbe15542b28563110e222c683890904ea27fa445c8870016126c12085c50fbe158c2b285a1111623f40f089449117221c005849b048217143ef85651116285450cc1dd12cd28560058241110e0784445c5bf093617143ef85630aca15542f88a45011a2d12443c00b0b42222c485888b0482002c20a849b074217143ef85630aca15540a185f107a6221c2b289fb940227be0ec897e910f16e44fd888691170904005888b093617143ef85630aca168466d48f98a7a23ca445c241001616e420a849b074217143ef85630aca15540a185f107a6222c0f08b80911709d45234887891e12542a185fd19a11df624d8415050a2b4c1a7804b06f90906005849b0efa0902266c7450ac61332420c08d0df51fd6452847f0b0f161c629478d8ac613342b18c848efb158c26685631a2509063be800b0b4232d420a849b074209043c687f503c223f23fac00b082a126c2d083a10efa32d4120878d0fea078450c47f58016105424d85a107421ccc3be8cb504821e343fa81e1147d1fd620a849b0742050c420477d8016168465a841509360e84120878d0b7e17c4522855b165a25140a187330efa2f2a3c6c5f11a0e222c4ff890914da050c3998aa70efb023444346bf943e1174515468d83ae274a120c00b0b4232d43468cdb196a1a341e9800b0be2105424d83a10286156439982410efa16e450a8275892602342cc85ad19a109062ac85b9001617c41e98493092216642d686bf04821fd42b482750dd707845204275836e09d419a4241882a126c1d0814307a609046718a3a8483105424d83a1028606dc37d83350482291a346c68d00161684485468d996a002c20a849b07420b7447c85b9028617c41e9873308fe124c39d85990b5a33ec4f786fb184a27ec07787f5184e0e8c3c6826108a20fc4375856d0d1a30624f7cce313dd33ee4fc8ce3811a33461f6817706be03bc13349fb811a27ea65cc565190932d62b2800b190b126c68948418ab217c42df84930b32309407783a308a22102635c46f07450e2e2ec838a9857158c675408b8ac615da005c00b0116288e2b183f999d60e92045ca230116002c8388a8708060fe438cc5650e31188631085de9447002c83880bd0156100c2bb81cb0af9286e24985eb1f5a2db24acc41316d524e62078b9a8efb07840ee89588e6b060412946b98aca15da256cfc70fa9022e615860b09a230ac0059071074a158c1a7835d080615547ea83d3011632e42568bc317be1df42f9841106d20f2422887e4895b002c615808b0aca158c1d2835d20e2100c7ea8cb9069e0f4c2568cb51436288a256c5bd190a2f32045c00b1856158c2b28cfb001630ac2aa860d0aca158c1e9893920e202f405d83a5005200ac117808b0be20b7435c87d30e6a334463584ad19c531ae2f8848d14811cd62de873517c1022e16e81690d76022c6358ce28117022c55c477d97be2f8c3be8b5e84871ce436e824289e713cc7db47578eae2ada67dcc7917862f7c5f38bd70be610442308ce499eb1574672c3690fc9288e511877d1495336e4a381e111fd31f620887e48ea30a5c14087508e470da455e44ad88c2155c20885f10b7a1fd4613847f0d4e098439d86df1fde1bac21284830dc603cc25584ad0ada052c81a87228e6b2f3439a8aea8d7341c405e83a5005608bc05d85590be216f404183d319b61a9c7f78ce30dc631f40a182fd0d723fa2671cbe11436294266dcbbd19a3286c51c49399272280264fc457174d32165de84111f7632062548bae98fb17c449f855908c2348a635c0f50be216f4635855b08fe1a9c7f38fef182e07845758bbd19ea098a635c5f10b7a291c51c8a410aae3212615c00b195e41c235dc1610d76088a4a0c5690af91a2e0eb89b680172504345800b0ac62e1c0f08565145125063458a868fdb0874374468b801615941e987ed1282253c2b1856517be1d5c428868a92830f4c2f88941091a30aa62ec4790bd9312e66884289857002c2b185650fda251c4a0800b0aaa02342f885bd168b0f4c34a4941801625045a28565170307744b44b458ac615945234a1b8be212324a0c9410016159450047ed8c16074c3f6494187a6002c2b189398be212345584905852e174421d48f98aae156c4fd48f5a1aa15fa3fed0db0afd1fee6358c0a8fe7103c66d8c168fdf0d7c17b47e788ae118c5a247e58b7a31f23b3c2a70b26161c21384fd0bbd1cd623f84610e69133667584cc82f311cc7f6400b80162e3c3fe800b02f20f4c1fc8a810b7634aa1fcca2903c22e1a13ac27d0af9002e00583f904ea253c3fe817900160fe413a87670be20f4c24689468ecf16f41e98d2b11f112361b485590b7a124c48285ad047a0fb21fcc49d05fa1f9a13ac7fd02f209d460783d310a21ff434542758ffa0fe400581790ab203d42f885bd092a17fc13a860f091a1d9c7e8427584ea17c42ac808d11ea050c3f283a105f20d6c266c4cd074d09d61e98275148d187622b8461173d0fe63fe83f8899b02f40558bd487f30f4c2de8d2b156109d62de8d2a81172ac42de890506d2136c2f885bd092611fc3fa85ad0c7a09841f68163011a022c0e28c190a7a18720e9c7fb05fa055c0c4400b801605e43f781d307f22e3c2df825b043a34e41e9827487f30f4c0bc821d0fde074c0058c2a84eb))) (q (q (ReplayFast.packedGroup 6 0x52e420814b189e336c4578a9d108229f437e81c9151122be420814b115e2a145538c4f08222ad45498fba915f052c4208c4f115e2a1c23088410296313c66d8a870dfa124c2f385eb19a122be4208a7f19b61bf40e48a8a8efb336c37e84930bd62a940a184e38ac631f20a5c14b09c62f12322c2970d35138e2df8a6b120e124c2f58be717b20f644fd414b8296138a2c8c1c508721a2485f44e38efa138c2c884610efa16fc38286450b0a1c2a322c77d08c21c143f2835f0c8a1724396c86d177d191638288a48b2321045ba44e3994621045b785bf03922e4a0a5c4e30296118450c84110be616fc24984cd0bce17ac1af842501de16440a183dd1f6a2eca2c8c2fd162107262e5872c82972f5c59e85910b7e17cc24985eb08223ed403b847f0d4e1a840b482dd1436115c32288af15d20a5c2e682b50d36072401e814a94371bd45744591853a17cc2df8b3d092617ac5eb841105fa0f647da81431fa2087448b859105fa1a6c0778ce318f9138e271884119d617cc2df8b8f07b2286a271c84116fd052e2f98fbb0c863ed40ce84e301b6052a689cc3714b10fa620883d908be0d8c21183e90a861b82684c5cd0cc133f61af8cfb8ac60bda67bc5610ab2283266bc4d719ad19863ac81188297052c330800c99d715842ac8a2699a3336c17e841119a21334212814306be03bc588cb1105de338e305818699b715642b089fc99a31b8c1ec8ab6996b10447da4caf802a00ac1bd4ca38be617c45db4c858b0a1f9263ecb1107ad1c162f887048efb15643be4b3d8ab2158451e49a7967a14d429b89a698a70d8c5aa4b3d967a15044dc4c2b8be617c45b84b7d8b9a17245664b49852e17341584b118b6213a454c4b09962211945844727815a1c9a59cc40f0fc91f9e3f38b49167230aa59dca9104411f9e59d87e718a52cee5b18b7d08ba2cea629cb5308aa2e92615cb6b08b22d0260cc5cd0b922bb237ec5f30be22a6a243c4c50dfa121a549c4a91525303e20084bc97ef2a7c2548a9497ab0bf40c34aa5952e3ed45524bc18b7222aa5a3c2f1044602045484aad80fe02041114aab9f06130c7834a9185460a94016469b8b7e1a6a535c5f30be22f02526c3d90f7d28ae2f985f115bd288e3538fef1f6928662ac8561149d24a622d846516951efe25487bf1f59241e2ac85611499210625187f585fa170c2fc8bf68f1b128c082846f055d1df62b08a348eb7158c33c47338a521494203839e8e4f02e40d78fe88e0b17cc5e146f58b9a2292266c5f318f9100e2e68aee84eb1fd42c0858d1961007e0058a1f04ea41c420186b90dea007c13a83a5185631e455283d3155a16ec54d85f309991bd613a907108061ae400f8275074a30ac63c83d30dea2f0c2df85f30d4e3fbc7d68bb28deb28f40f08bc8899b1a9c7f78fad152109d6005849b0e66002c13a84cd0d9711c42d0c2d90bd9133600585c50936161c20a83a10286168400f84cd181e29ac4838aa5155a21440db85bb0d950d6e077847115a509d6005849b082a0e840a185a1003e17141e9835b0fbe15542b285630dea241c4fe8d0710a209d237ac5c509361f7c2b18565181d0d6e00f835b156d161e2b28744899b158c266435b803e002c3c686f50aca2f9c17d849b082a0e8455585a106b61144569828500960d3c1d380ab1f921d6c116825286b7253c5eb8b350286161c0778ad308de0d6a2c3cc250e0a161c33346f5803e2f9c005801f082a126c2d083a102861e3463c8bd70dea114422d8ad301de24ac3938c2502ee023450b47278b7e199c2fe8fe7092a163415346f58016007c2d0878d17ae253c63c849b082a0e840a18b350e4e210452746bb88b611945a3435b966a2f9c5ef894f16be06dc29d84650bc61d042f784ca803f1aec838801f0c1632ba00fc6bb0016007c1d2835b1a111aee00584150936007c69c8d09074e100c04586bb08e21df235dc46d15a617b409783ce848309ac2bc401f803e2ae412083a5069e0d6c00586f5048241c420189290e320bec1d28029017602f400f83d30d76087467b824112520e942b28cea93f73eb45da49298482007c1d28c2b045e2f82469c5d909da16d2117c1e11431007e120801f045e41c42018719144627ec558422f8016287c12083a5069e0d6c005822f11a61bd426d855705f60e940149071017602f42dc83d31455234e12083a5069e0d6c00586f50482007c83883a5005208bc17d80bb017a1aec2ac8565074a0d3c1ae85f107a624a43e388d2925308742dc83d31252222e2b282ee845f09041d2834f06b600a40159071017a002c117888b0deb128c37a488b817602ac05e888a968b096c1104a999fa20bc4139822e91a716e43538fef15322a847d68a8c803f090400588d3074a00ac1a7835b002e007c5a284a31a2e099c22880ef0ab217c43fac5b90fe92d1683884030e320e9401580bd045e0d3c1ad802901760be40b08fd1052a100c7fc85590be2099c07785b90d352cb62f889458b721c2a469c241001625141d2834f06b6128c2f8855911a5251683884030d72251251fc5c90b962ec2515c6bb043a245a38ec5b90e39234e2dc847f1fce0a14133845101de234c4524a1f893e1cca50ac1b7194525161d2802b20e202f41178029017602ac445c6bb0c1a2f521d8c3b707623e22443d09f0bc109062f8800b0b8a) (ReplayFast.packedGroup 6 0xc1a7802c87d32e441f48bd8940f1f0c673808b0ac61f1c24e83d705ee15fc2738fd705120dec2b980bb0096281a673c5630f860c040a58c79851a09521f4cbe716c20fa45e24c5384e608d2627d0890305313601580270bee0c9481180bb183b30740014c378b5e0d1260ac5bf189d3006164812d05a12f5613b820297a309ec2b94b73960e0c1c5784a5581a22cfa06fca5501bd25665dc8b7f18a604623e1c7c319f5055624e841b02aa2564502c9070689256624e8a0507420e9c0aa8fc89273256449c8b72858317e416d829d08f60d441608138971b08dc50c84908f87158c3e18b8c9737176458685b4972715645c74b8d8aea03442bf4b5d96ba14dc4d74b819322267418389a496d704644e840a98152029c1934b3f901e15ea593c85109212c8e23d8140961f11ac26a470b8b7230643854b0d853e0a840164b0b9b66111c70946f9939627a437c89d0961309e41014abf8a6e279a54ec37b1537139c1eb47c380921f0a54cc4230232103c5c943e98ab20fa23e1c3030ac6170c1eb85a909ce1f0a450c8b1114212a44484a8390ee114c4484a5f823e04e252acb0f06c62c5a0facdf703ea3992392c5bf0e4928de51b8b0d162a117c5934a379612118c2308b0a81bf2cdc5998b0f162e2c8c06f90069437128433c4a0f89460632503c3250141281624e832e93fb0a6414b8abe93ef0e347b7484193ae07bc5e847ed8b96272a3bec5c917611bf625086108cc310141e7464396be11745d9455f99ce2cfc22e8b688967055c1a241d383a6052c201c4a109a9074e0a5846b03a508ce26d854c83a7074c32181d309661bf41198403143628dc1b486608967052c2af85b309651bf626d85f10296074c11986fd0b660a74259877d1506283a3bec29d14091bf626d85f103a608cc2af8643141e157c52a86fd05fa1fb2321c2fd1081157e0ab8a9883a71df40e9829d0466190c63c8a37170217cc2af89fc8efb297c2ab81d3053a0a54119864313ee07843be8a0693ef17c426d85bb06d22a0c4fb89eb082217341874a83891a1bf2321c5f9029612842cf82fd0c86184252fc1d3053a08cc502c5570be229544f986f5140929562ab85f10b7630dc0f08a5483a71d5c17e8c1503a6297c3f68a3894bf305417e87ed03a630022afc5bb0abe30dc0f08a5e946f343454d4a1b9506078451346f38be22e3a119c233143608bc55c44b38942055c1a2880d0ec6128417e8157105a12cc25886f319c5286e0a584770b4e3fb2321c29d0b66052c25082fd02ae20b41a284b30106286c05486c4846734ac321823317ce0bf43f68a3703c22a72420c317212d1bce39484d48467052c3ad8d2b04660bf425081571081190e3ad8d2b046627ec2dd8b6b171a136c54c814302ae2dcc4ac83d91f6a1bc437985950dd208743e98acf0c862a1254cc14b09420bf4420ca991fa22f540c48015189a0d0c30ac13309a908ce4fd82fd1722074c420895913f61fb45cd41d385fa055c7e8823315260bf40a584a102ae2a640c38fd104b600ac0e984b109aa0e9c0938133068a169416642338296128405d84b304661852695c14b1a47128423b84d49a43175c0bc4aa5954a1a9a68bc47507a133962ea8178973733945c6484190822e6a4acc41112b11fa63f48fb4909b16e44264d1388b62a32686c1e114692e060f08b391701338e7f2834292bb104c4ae4a0f941e28a2511c5f114450e262758388948317345204cb58a7a27625c0c6f514191be622d86f893df2e040f089ee941f28e420885b914021d445074c15945207845434a07967228d450385570de91bf62af85bb03c21bf46894b6f9a1a2dba520c5bb052e10ec187873709fa17723a8c5cd0ea1090e207824289931b9c39b4427999a109a21ec5d3052e10f20a5ca410992052c51d868d154112362f8848c968b0a745a286829483132452081e11551190e14b85d30c852e065c08a009463114c6a0472785b20cfa264c727029613245de8bdf175e2ac420984a90b7e3eea264c14b0e4e30543ad85bb0e0a1a9c7f78cb5149e13245184cb58b761c143538fef196a33460f08ab6996b0f647d681e1152931f62ea9000982b1c9c51c8c0183c22a7a246c3d909192fde082847107452dbe26d854e8e4f12740ab82fd16de16cc54c8fd1002a074c39384bd015641b40c441d3893a055c0e9839496df12740ab82fd105a0d143938c0e895b17c42564b398be617c451a4b118be617c45dd451783de145a387c4270e1e1f523f6c3d906d2046465386e1028616543f68fd090830da459c477d86d213323adc55918f1138e1ab802e82970bf4271849d0bf21d6c0a546f98b961be2271c77d09c62ada3bec77d09c62a7a3becb111082138c17e8a7f0b7a10443be4b1189c6210454384e30b7a10445fb8fba956b10048384aa59fde1212535c4790b41138e0a582fd0bf2138c24e875a89c7158c3e382fd02962a943828a6b0b7e210480185590926138c2f58143156a2efc5ba8ae1173a13742e88c14956b0f7465a8b6c954b29ac17e87050b7e286424984e30bd6050c5e183dd17652a4e7e88c0105e129f62b183d694d70bf427181571946050c2df8841167a124c2f58bd714d632d45dc4a6b96de3ed42098b628feb02ac25e414b8fea052a50dc3291fd127ee2f88be68feb12743fa490788020e9a457c3631fb1)) (q (ReplayFast.packedGroup 6 0x3aa2173c47d02c1018e10a8062856b127c58742b185360b9a138caab1f0107360e682710401044e1ff8355005d043e2b2810e80a70ad408980530d0d09d613c8206843712a426341d58c46215a0e4c5bf0ea106d62d783a1068a0d74483411385620ad40cf8112809f17dc02740b585fe1a4a059c5650fbd016e02d8b4701d600b201fc55d17b900361a4803f0019019e0288066814b126c1d9404f893a19e2019c6a9199a302a007c8010392003c0da88910436114445880330b96013c099882510ba2324169846f10ee20c43bf80a50f3209d2052c0b501660c9c68d404f8392029400781b51122086c09984511162215c39c86dd006602d4059805d00b6013c3ae882510ba1ec4169846f10ee20c4109877f06be07544508799064e20dc16885f50b6221340ee8d8283ab215c39c86dd181603dc079840f0e6e1b9c2e58887089a112c04b838f0ca6075421b41c98552003c0da88910436114401985db10ba04cc23782db1162215c39c86dd10ee302c07a877f0b961ec418081c9106e1fac4588275914236120e4c8570e721b74109835f081e16e42fa87510392077426b8d828437114442b87390dba00cc6ba885c836b236c00784791a0902de3668fcb0225003e007805b00b204e2007c0a51002003c05b8891036a03bc458805d00b604143bf8fed11b6172c6588857052a0a5c3a188250c2e0b4c1688cd5108d06d6458805f00b6116c46d81b5088210fc2618eb4816f016c02c813e801f224440080ef014a22c402d80590036003c54188770216302c37285e70bfe1d0409f8891016e02cc25e80b50d5220dc17e885711b606d480582d711420ca441681570b660bc2052c5a50fb602945fb88b11506171a052c5c708a2016c02c813904ea22c43ed81b51142171c26185e50b2e169405a80b3014a006c007810b09360e840af85870526086c3d847db9162171c6c388da8e5312740ab82fd0e51171e2e387db036a236a3edc8910fb6171c46d47db8bae1754412803310ba11e4464805d00b6358c6b245c78b8e228440088b1101a126c3ed883110ed203640685c68fb71dfc3ed87b0901b1694253880c8b8f171c45847db8b2e12740eb81dd0fb622fc1818567107d1cc6251873084eb22c46b382751b0f116c448427584ea22c46b385c78b8e36167ee85e09b0305141ee4d798eb625126b8c0f5182d31ae251810518d513e607080d90849111614c82e684eb22446bc84451162359c22d88a1100216e42e385a30b4a00cc42b885d0e721a6436e8275106e17d414c86a9050203bc6b8877f093a360443b821303920d7c27c8d838aaa0bbc45f4d8184ce0dc445f855d109909d66b388b108b6215c39c86dd0066217445084a71002165c2d2882d0efe35c4605827510ee15546bdc49b0fbd35c607780f51ae221da6bcc8011162359c2e3889108b6215c39b86a11af20b4c41287b1052e0ad402d8059041a083c6d94d799122359c458845b10ae1ce436e803310ba016c7628d7588de22c402d805910ee1e7e3cf8c0a9ae311bc5694d6d85360ac26b3cd6711b535ae1d78f8e9acf29ac6824d659d721ec2406c80d065d358e02f805d088e110446487b103de3cba6afc37105e5221e23088869abb017402d85b10b460b326acc5f5053210ea6a9c29b060e0ac268dc05f00ba016c683c5d9085616c416846258c4a0bba644c563189b0dc43c1408f8072023a119c557046512ce24e84b297ef128c5fb47d58aae1f52189c0c506252ffe2b382c0972f126c5ff4b738b7e341a55ac5f9189908fe2eb82d7047d024e2df80928f2303243c84a9d9a96052a54dc0f50d5128de7f28ce3134f18342bd437b80960dea4acc46b0869203e0db84c68ffb1ff42bb428b81220a2a3e1c11d05990dbe273836f05dd1df654e82f68df302bc64446018b62168c165442b8bb214a2000c001101e0c0c3e18105141d0b0627483d680031f3c40783030f86158c2e180010e8a0b021f4cb73166d0006250849d07d21f0c40783030582000440785631a35000640783030f860004160c56304a6095416083d683eb13a453e40018002128424e87c303ea10ac23d87e71cca3dc41f38f6688572ad40054351805a054c5a341f58ac62a6c25087e70ac6203c3e1830306f6094c63480450002128411b816908f637dc0fa820d1e450b0614384e9046900060008cfa82fb054c06fc0fd0011000640783030f86158c0008d530056353a000c0df06be000416d84a1093a203c18187c30ac6170c14e817d06f601143f3825304aa31a413e847b06a2178439c82c10dba25621a8c42b0ef90b0639c87430dba185c198830505e2050c37c82bb134e14dc2118119081e2e5a15dce23041a3cf20bec2db053a12843008303002e0d4415d82f102fa0b04038828f167d037e00084a1093a28dc06f4d538606158c1bd80151a9f094c12a8287046922ae2a088aa9a9717e417e86fc9a8f08e41984b058bea17c45824af98be617d457c4d4580fe02047e84d3b835e0bc269ac30714c134ae2a0853513c90e5625e8394940f02f4503480f901e2fe2686c54113a1339e05c9024901f158c3e38001011609be407826e940f02ac14940018f86158c50384a10001281e3e18a070ac6128c000c5c306020002503c3010f86158c2e18a0700031f7c30885a905de00040c4818d00fe31340728d6d0096) (ReplayFast.packedGroup 6 0xc8605880ad010601fc1ca4019803202c4012802f0162009400c839f05d317547fd42e385f23512161c08d07dd0a4e23a83ce84230ed41084019803208643da412187e61dba06ec4130909006600c900311bd02de040807f053a0bd2039c16f1c99006603980b7016202bc056801901460e3c41385d511bd02de1618073016e02bc051808100fe0a4c2b1867d05d20cdc7e885b107ad02de03982c305c6020403f80b705d21e2c17a833901ba169c11d88c6816f01cc2b382c305c602c40578321024202dc2b980dd16ed048603e807f1fda08ec7fd81330142202409042e385c6159c05887fc864301f404082db06420bec12942e3815e028c008807105c60a4a190c0af015a0c8401182091046211441a88c7060e1d7219dc83b098d0b8e53588de858701cc05880af0f9e15cc2b1857881bb02bc0588573004608245ee851101b904863af87770a721daa039c0730586048446f41998b4e133a090c0b1015e02b400c80a300420044040807f00e20e3c7fd847914d604842d385d50bda0ca4114812f05c6066446642e380fa01fc050881b0eea1a0441742c380e6237c2eb80a3002201c423c8ff4847b072c2bb407380e6233446181998a661ed206ec0af016215cc05780230412020c6ea808101ba376c28688c4816f169c05780ad010201fc1c388d7193202bc0118209016202042b980b701ba144446640dd9b9a152c6ed40b7815e008c10480831bfe36b46ea85e5055a207a039c0af015a020403f8073016e169c2ec8386816f03741c180b700e608f405780ad010201fc0cc85b1070e4004041889f11a2223422383d91c31066603980af004614a41618529033201ca06ec073010601fc06e81eb0b4a16bc2d9852903330cec11d88de81bb01cc06e808300fe12641a285a50b5e16cc294833b10ee08ec45d87ad0a7e216a05bc0b1015a020c03e8025002202dc0cc8d891b5a0e0c66484bd07ce36a443b837e833301cc05880ad0106008403f8121097a12fc1628499186e10aa05bcdaf00e602b401080b70242020c15c8df2816f01cc05b80ad00420f6409085d9057208ec46840b7815a0084090808300fe176415c82c5085616bc0f5823b113d01ce11e88df18fa326405b80731b5d02de63e8c99016e02c405683831992066417184bd0102020c6f2807d1b1e00940088ce506fe0f9c6f042e387063324041807d004a004403f82e31b1636f406e8ce506fe0f9c6dc4199870602c405684bd1992020c0128011010201fc672849906fe0d142d986a5045220a2039cc7d193202dc0cf850b00ae020c03e80730102066470c8d971bd20fcc12f837d20b2186c0628dc886fb020c70c834b07e60094008839307520eb41be8e068333111c44a40b78a16020c03f8dff1b6e06646d380b71c0506660418dff00fa36442ea802500220374672846906fe0f9c6fd40dd816202b425e40b78332037422380b7073119f6174808100fe19f23c5c08100fe0bec111467d85f2088a11ec78b047a237a1c1c0b1015a12fa19dc0af015a020403f82b7070d08f62ea823b05ae175428580af0102008c03f82010a5216c411e8383067508f605780230402374c0408de3041e08f433e8c56847b02046f181c700fe36ec03e8d93015e02b411e8c7309720b74454478b8f4e32c460e87a30a6614c405780ad0042008c10187931ba60b5c090878b1b560ab46fe8a6b06511e8e0578023175a1e8a658c8bb0a661eb243bc02500220f3c43b83ca983b08ec05880af0046175c2b9820917bb38542878dd28f4f1e9c0578023175b080c1078dd296ef02046f180831c1638542a588d1198a23125b2c5650cf12cee17d8b65045a2cea5b2c02d02ba2d1a55ec56706ee0bba557c25301a240723eac3690fa92a2e1b48a8483ef070c10681f695072e140ee89bc9477251c0ee88f290f70b6c69b471792ee2a840ec89f88dd71c5c54184510c0e170443d84d515151a36375868d14752aae0ee88f08e2f2a0c2e185c10e2e11844e481dd17591c5e30384510b86135481e89c283a3074438b4a838b8617144d88b6503ba29ea53fc5c30b8a2ddc4da81dd14fd297666784c31ae512b62ab84ac9423114430385c308c214f426a8b9e93db03d447549eb8c0e13524b3c4430882355a4abc5d905a1145e2e8851684eb09d431b857891b70c1c7d78331043a34f2464c5f109b6024a45fc5c506060d62458cabd18850b0e16182009143159c1eb4891835234ea1c5cb0d0715221e0f78d6c9023204410682151e3921de1c0846706f92176305860d031100760158023003a005417e8b3a908f17142fb849b0c2120fe2e584a91fbd20de24c84a102c1209650889ed03ba255a406cc1d069e000a400c4611a111fae02582848fb7084c2078fea8f63104c66f42678946099a3bfc6090c0e061a3b2c17102d638ea3aecf570a223c7a3a8c5d103de354a313cfaf060e189a366c6cd1ea2082c79346cd842e083c78d469386ca058a343c5bd092111a62348fec8c47179479a8f910a263e7a2f2c5e51e56143479b45e58a22143c7c944c7898e38ba226c44d1c4d171e7198e8702da3a5a263ce9302da3a0a226ce7b02da3a2a21bc9dd12fa07844b343ff83ae076455743b3876629740eb8a0a876707740ec89ea871f1d9405f4063806a018a15fc20704060afc0e74355860206221a4ceaf088e))))) (q (q (q (ReplayFast.packedGroup 6 0xadc3678c3c831f194c83084b882d7005480e4065801a01a2018cc9b18ce32fc0648664801700342b2860904a6006c2e28287051a08dc0c780310216005c0258c290c0e17142ce800b02d500c601a86070c1217040b481890062306c06480650c5218bc82084af041e308c0ca81bd1842130416d8133024a0aa46168c13075e045a107c1a705da0c9a0c7cc51001a08dc614803102e2333a0b5cd6107ce3522005c3a7120e0e9405d800b02be0e82023c0470215045602485c30b8a045208dc04b021504561a7838081c7182414785650e8e312406bc07d04a5006e2e185c5044e083c01a828d0b8234b416d82a9003603f407280e300260a3c08a80d7023608646a641158192030c80e8c1a81af0a342e08d2d05b60aa400d813301c6083c06b86070b8617140b583b90d1e18a482084d5075e0454645821909fa26dc4ee846113a505ae14685c11a5a0b6c154801b02660394071820f19660034641865d0d1d04f664583f7196d046e654866518e9027e064809b9f9618bc028c00d00c9006e10780350036167c2ce811b01da0a342e0820f00c204dc16d82a90352063c04d80d70c0e171404f84d108f60ea40328c6518fd006e04d84cf041e170c01385c10b8a0a1c00d811d025a03ac1008cc30efe32845f58c4519c205ac10688ed11ce238c47488f111ca103c2e988a509ee290200dc20f01ae006c0108747013e0a3c2b28c7f027a18a4820850d1aa2191c0288d728a1b101c2bb413d841e0034347409f8192333a04dc4cf041e018406b828d006a1434154811d027a320c04d81111f9618bc0068069043235f204dc2a9013e026c0cf81f31a7e0adc677450d8b822162267c45107c3181c1e2c4d50dd60ebe2e085c5078a0ebc229845b15090ebe1e285c1075e29fa1e2c5c30b820f1453f8457179607744eb43c58b8617042e2845308b62a0a107c28f00263024038828d0b86006c010859b0b2e17042e282870aca15dc267856f017e046c6bb83e10a5214341e183c505b634946988ce109fa083c4db89dd08ae27121f0c577023635dc01385970b3e14841f0854713d61794165812f00a2186c6b78a5d0b8e110c21f8c868bcb009c1f0801b00421acc15b8d3114ba171c6368d29088e34ca2e3c5c10b8a2d8c4e18a111749151e08d85970b3e167409a81310596069c076450d8b2e167c2ce8957059a069c09780ec899f15941468287051e30242bb801b0042009c2cb859f0406133c286811d05a20b3464586b3026a35fc6be84410dd5133e2a38287004e080c1468c090b2e167c2b285c70bca133c08e81350599133e2b2828f002630242e384ce8c3731dc6aa89670dd517962e082db1a52144467045c78aee00a42a545478aca15dc01485470a97101c0174547851e30242b28547002601c42e183c7026a04ac09880511a4a34cc6368d2909fa111c5d44547851e004c60484cf80e2170c2e282270791131e08d80ec875f115c5534051803600842cf859d1f8606b40d480ec801b00341d485c30b8a0de46a4400d851a08dc263806100a20ee41d783bb1afa356c28682a90a8e04b409984cf18b2336406c80970dae3f2c61882451a2234e403c81c5001a35a22a3c4c7077634da263c4c7181114362e0887a899f2fcc1dd8c8a898f0ea41478071008a35246bb83b71ade12de09a8d2c890b1214793820d1bf1121610782191ba10bd617a81a704410e7e0d4848b20510e3e5688af5060e2c5a10bc811042e08641078dce870f15fc1bfc0d3064301140384095802a00ac1bf401980320c843e788cc804715645114019803214dc3d4809507b2156426e8023015e142c10185f30b7202c404180250d4e14142a68569005e188a190c0190f6a14f44614095812a0e1c1cf80110042042c24e807f010601f442e83450b5e1214177832109820e3c26a448580220084085807d00fe127404183450b5e217401283d707010e7e3f88011004202541c3810b00fe01f442e83830f96219c077801903c20e7c44c869d0f8e0bdc2f3889b06be327429a8897109e119e250862c873f0e1c3f8807f00fa004401080950216217407783830f96078444c85c3153a1aa44154387803233241c38563199200643e782f711360dc423343958be2235a1c9c39308ae1184441439390ca116c4344095872a006404a8387913214f43cd4095872a1fc444e80190726025443e845d08b6213c1c38896812b01f403f80a10ee2025464785470be20e7c2358897109a21f21c9c07d00fe02843b8889d0726219a233c535109d0e561ca846710090e4e07a839288cf1f3c00c807d00fe02846648467090a03d43a7839308ae2222242c0190f2e14dc437446780321d7c29b877687e7126426a439580fa01fc0508019072a332400c846707e603d425b43f387e60062233c01908ce0fce1f987f888cf119c04a8c8f199200642a38485096f21ac29e8796871f230c45a8475071d12162f885b90d0e124c23f87390bce3f9c2128767110910962078457084911a607a869a88cf006445b853d0f5110d61ec8c2687e714f43c3439f896e171a1c7c0190a76218204ac08300fa01fc04a838f1dc205c4723439988ce13521cac7750a7a1d7a1c9c38f191e02c4057807d00fe152c65687cf0ae50e3e041807d00fe02547424387893e119c498438380fa020435b437d88ce10d200cc01911bd) (q (ReplayFast.packedGroup 6 0x15b63a9824a85630c1c158454f81ea324a2a6c5bd0b7e25c22a3c143108514d62e68adc8a53174c578410781fe041c016438b823a0e2a0aac55d0e4502262518088804f009c0aa428b86020a2a0e9c4ef03a5143623784488367166c0d941e585ae0792281c07d183d043e146810e853f159414f44fd89361d2a187c5bd061d0d4617e835089eb15946a744d98b7a27020aac01302a90a7e17f8c7884ef155c5b74265853e234a0fcc26503f106ce2d185b10b5206ca103c277040d13361b484611161120e4dd853d170508e624984cd0bd608e424144cf86be3eaa25dc46f126112e62b288be896f174444344af85222fe2255c06f0122035224bc3d10ce60f3a243c301212d1126083837305550b3e23182ce8877170c38343fd8aaa352a1fdc5c5180d0fde29c81ef1e650fd620487fc83f30fec28981f887e30bf402743eb80f241fa1f3c5ff14cd0f861ec87e90a99058e26c8162878f17341e2c5b921510ebe2fa829b05010d7622d885686b306b425e427b878e0de202ec40904f606bc1ac835d00fe0ebc180818d00ba338c30a840904f60d640d7835d075e0c0402e807f19c642140ab82d30655017613d81af06b20d741d781af081212fc02f805d035e09ec204815706560b4c6ae842b17a10ebe13d81af06b20d74204832702ae12fa1aec18906aa20521acc49d094212ea186c5b105420a7c1b682f282bf057c0b281a9065d0bd60c9869e85cb29d416fc36914e10af663082bd06c626aa15ec36918c1097e17c8317067d08e61f28656824301ec090423188fe162427f422986d21c3a0e8c88703a2145a10cc54f0d5e0b92107c55d0ab22f7a08ac2ff0229066e0728160811302240cd8471176906ce1ab81be8337066c044849b093e11440d98471149a2f120d9c47117b1066e044847117cd0226044849b1786127c5eb842f08a211bc5af8bb3107e14ec29a8bdf10da2f8a044c08909361c1424d84510ab20f642378b4d173a172c686871c8113127c10c8089033611bc5aa419b89360864044845108de2d343278b4a82db26bc29e8b5a811316e424d8705085e11442ac816d0112066c5de847f0e76401c396416d8ab205b20cdc559041d05b624f85b911562762044c49b0e0a10bc305845104521504044853b09ae0bbc4ef40898452150429a85590b721a542ac80750112066c2478917036605b42ca84870a9a12ac130856d0a061ebc1fe42298ab216e411483eb0462161438e42318ab2066c0b68a22845315642dc86508433253c24d893707b2127c49f84510f7e24ba107c53b06ca136c3b6869283ef159436241f386ba0e920f4c5bf1f79079e31f830c83cb11e42eb8230839f047c14e8cc0838b159458e416386d2058a0e1c303030d067e0ee89d0832b15942bf418f8b4a16cc165417b86e20aac2d782f282230bf4088413d8a7a270a092c4571a81044641681110965045e18181158aca211a088c891181d038e65a8bcc81c306bc25e40d385fa17e42e28358813f16c42d182c88137069c0504069839a094a033c1cf0405019640c825b0451018e065806280c3095c11c828280a3016406980be808f2ccc581830715d900c65758b2f060e2c0200dc2fb05e9003658a891b01ea29b2005c00b181212dc1f08d6e801701440648d2d051a170416d803105720adc154800b048a00d400d8237001a1a3c314862b208240dc24b804703e607dc132820d0a16070c0f481e71a22144427e8d151a0633fc2038672808f1714631809707ee30f464a817b008d0146696828d0b820b6c01882b70552002c1228035197e32ec10681e9206e18a40324031851a170469682db055200d4018812d026601446638c3918be067c06c81111f9618bc0068cd9043201a2028c0511a5a17041468031025a0184638825f032a03240e280790b3e165c16d82d100ba002c01a8237001a322c34782190c5218ac0338685092e0fc425c81e701c6316c27e81a918ea321c08a83f518f501860648051038a01e42cf8597051a170469682db006204b4168805d02660aa401a85b7046e064c0308be9188e083c12f8c35001a316434782190c5218ac32686852082125c1f890bf0222045c0f281e701c60b7c07086a909ea06a434b8c55089210ea030c0c9051a170469682db055200d404d809680a30a342e08d2d05b600c409681330552002c122803518ce310465f809f012d00c614685c11a5a0b6c154800b048a00d4030801b0b8a0f140928139008e05ec028803104323442028c00b00c217041468d2d048a0b6c1e281250272171400d804702f60aa411b81c5027a0324028413d998e317c09e8c9080a3002c03085c1051a34b412282db078a049409c85c50036011c0bd82a9006a01446388ca50cca08646a14051838a002c03085c1051a34b409c85c50036011c0bd82db055208dc0288c83196604f60c783f680a3071400580610272171400d804702f600d411b813d18b612e4344907900a104f60ca800b00c217041468d2d0272171400d804702f605a416d82a9006a0af4386869f0ce20864822813c857b065414685c11a5a0b6c154803509820ebc04d8116824b0aa409282bd187231046238c3d0192097c0f943c5851a170469682db0552002c12280610c0e03bc09c82bd078a334c6858cef019209740f9420f838a0aa41fb86530cb2418480d84b9188e) (ReplayFast.packedGroup 6 0xdc19981ff03ee0ccc0ff900d08de176400c857d009a148c1e7853b00a2126c0f982c8809b07f40ff839b073a1474083850300a206841b9804c8667176400c85250c2a16bc168850d023a0e2218ec0190e2e06520fdc5c500320f2468e836b0e9d06862e284190e9d00de01b816d034206bc0fd823d8ade02a20d4c57d015202ac0e541a1834207f401b84a702da17640fd856f07be02a40d4823d027a1ea42f087410caa038a11ec0a70bd611d423384d50792182c36c857f09ea339a0fdc1a103fe00dc00c81fb015602ec2be81cb83961c320fdc16d034200dc0ff80a903ef15f40e7c0a70479068601b81a1035e05b43c980a8834305b43c98037094e006405481ad12ae0a840cc838507361d1c03681a1027a1e9c2f487e8834311d42338d17023604e2054c4bd097e11d41f940658f2618541ac8ff90c5900de0b686d30152068418e801f059205b43d481a10da6178439c86dd006e019416282b700321ebc03787a70fd21e7c07140a980ca00dc0ff816d015202ec164801f064d02a60b687a90342119c2f087430c2e00dc03282b7060a07fc2ec8019039e02a467881f70aa21f0a0e7c1cf03f50c7658287a90bc21ce436e87a70fd2038c426821309f6056e5588755128d03062b7839d059207cc291406582da1b4c060803703fe05b42ec829d063a17e43d481a10bc21ce436e8019003e0194164815b017e01bc199851b07be0f2c1af8397081a108c24187a316590e5e19786070b690cce00c86d10f6a15f218ec16d006e0a743d481a10da6178439c86ef0dba01940a187a70fd2038c1ee8125177907ee0fd814a859315bc1ce840a83f702fc38b84aa83431b4c09e40d5872e0b2201bc16d0da600dc060cb05027a025e3d4820f128900de0b687930da604f42ec87a90552006414e801f0d060c143d7831d018201bc3e587970f4e1eb442b87390e6e1d0c36e86e70c2e0cc4199827d0c0a03543f4803708560f2c2d7804903d605741c440378bf2142c1c2851f081a112c22781a105ba084c21284f9006e025c3298659206a406c0a68dd71b7e07ec1768de68f2f14942d78ff90f2d1fa64df853d170d1f2e0b6870500321e4c3d7806f063e04f43d487cb027a1ea410b85e10e721e9c4ec89bf13be1b7451847cb8e2e35e2341c5d9053a17e40b687930da604f43d4868305a23004094811f0bc20f3c1e887cb0e721cdc36e86e71ade147c206878706be108c0f389b08f97006429286d10afa13b41108717187d1f0e19887ac827b04f43d3845b16fd18765828944827b187422b846102791ed6110871704b50d662ec835905a11ebe18e831f017d1816302857e8f5b269429e8b2e8f53172c3d3cbaf0a7a272a2a0c4f3092114ee27685af09d6041c1d1416d82da150429d400f834e003a29dc53b13bd1e8e2ac84828f371fac1d14797865e0e8400f8cf08f2715bc1ce85268f0f176420685af0b6610ac1688385021a113a3bfc2a10f851dde22d89c48eeb17c45ef47718be22bfa3b7c0ef182e2ada3b6c60b0af11b3e3678b428ed707744d742f581ea207201ac03505e906a614e81ad035201941684767834a0b42376c5bb19790c46254831084330c1c10c44f38aba13ca244c6ed09111d7e1af86928d7b12a435e46bf8d7e116c50e459589462c3a068c5cb078902660688098801f003c2ca4673801e19ca083c00f020d188e00786228717003c1c5430d801e0c321c4c00f07111d4e0078b3a8e9f003c5cd474d801e1d323a5c00f146d0d4600783508e8f003c586472d801e2a42391c00f168d0db6007836c8e2f003c3a346b3801e1aca387c00f1fc91c360078fc2817f003c05f402d801e00b220cc00f083113ce2ac8b568433087c10c4349869239e2278c4f309e213ec18747078fca16144a2415582aa310a375c5f116bd12ce2d984b28d9f115c5a546c596820da45ac46b78be63ee2357c29701de2072354ce21041a3cea34fc40f061d0a4e24d8aba80bf159c45f4059860e351c7d7400f9a0a017c02c8293001d1a5e2f9847e8883110476644cd8aba13320eac45703aa1a5a279c4f30fc91a762358c048d2f115c109469588823b2a1ccc49f0731164e70f8d6b1f2d13662e485cd13190a9e26c82a70b1a164c58c42f39fda168c179469389460aba280c5a30b4a11b4280468f8ac611c45f7417b88de05ea344c29905021a1626b8a7c8d031a3438b418d8c160632172c2e506c62a0233ecf0f1ce21b5c75540c79cc6031c7a740a18142052c19243ad875a3e5229ac2fb0441110e2e585348883110c22384411ef5110e7be84431f0d19ce08382aa838712840e145958b5e16520c5c2d70bae062a334c5f5160d19961c6833a8cbb2c2c712441b82ba106c0764657958a2b8c1c68ad48ca312a45a5464f85f2088227ec01f09f919360cb81a11d6d130e78784c31f41191e0ec81dd140118fe02283808c5f2a5422b8a868c5710242bd462989b20a9a311c56705ee2ffc1b6461b900e309221fc43f08823b2230ac5a70b621492304c413028a0f822f5c60f0c59116622c8413095219a2004c2a1001117966668cdc895b16ec25645c78b72332a1f5c5c90a6e177a12bc93f08c2248a066c257019a0faa2dbc8f9128d145e26e85168b3f0b6c09d456d85f60bfc860856c8b3b00a400b810a8b373f5c08d45979a6a29a22cac0ed0711))) (q (q (ReplayFast.packedGroup 6 0x8f407f8335027d0806002804d028207142ed82db017a02ec19480190c4600a40098bff19f613d43a9872300b6066c61741d5832a01320b5c005009a0504073803700d302f42b2856f0f261b44100816b00d106b62ac8bc8827f15644d185371661039e073810b809a15943fe40e78f9e01342b28141000a176c00c83c305b607540ca857708ea27ac3698717035a3efc2cf813f0b3a01b431f810b01ce0f220eac2c9000a110c09e85e10e7216dc3f487a70eaa1a1c0ea84fb15610f0e0e2804c872f0cec2888073889a1d940398ed8871717d42f8899a81ff00145768537132101360a0804d01fe18b430586d307ea15da07fc0ff02820adc0268036856f0dc467d40ff856e03fa0fbcae308c22b3207fc04d1432001460c870b01fe2afc0fb42b7852a01360a0838b08ce05041cb82b71912013434043b38ac6170c7f1439b87360f221cbc38b0282119c3e78396856f00141c5814b08860ada1cbc75b0716052c582813d072d0cd61988335060e06dc57e439d800a00c429e87ad073a0c1c4c8439d933a14f4580438b8f9e1d6c1c5839d0a7a291a1cec39d0b9a23844b0895312ca232414b85f101fe11a434d845101de256c569895d12bd0e760028a0b0a7a25521cbc005128a17341cb8990871705041ce838b076614f40eb83c30732344c55043c39502115c54643b382820ecc1cc83c303c21ddc4e943c392ee116c4b943b38766276c55b88ef09060a5c07a83690c510ece2dc85f108fe3f9c1d9897103c226da1d9c3b311da35c44bc43b388c211440f08977091a0fcc4ba439d87160b2461d438b800a0e2c1cbc00507650e2e4b581e113150b262f88cf30ee905b64b189e1131a1584164414182da050207fc5b901fe17821c4c0f518950e162e280b286b315842ac8a20842308443528e0c82b30564263433d861a1c1a0b6c7cf02d90c362c58422859709f42b489a6859317c461d42c18bea17c450940fd98d203f215fc5cb14f50ae62728827069a1cca0fbc5f117c5047e2f889e681fb080c135824c800b047c00280fd03ee09962b1857705721024369423d91e614dc4a5415186e21e3207ec00503ee047c1328563047a0afc1eb84e90b4616bc00c830d023a03f4076815102a61ff405e8203064e0b42120c2031612090215fc56300320bdc0fa836c84cb07dc002856304ca073e1b8846f039d099608f8265052b0a5415f845b05810a562308457174214dc4e1426584ca02ec05580bd000a07dc14a811f00320c342b182f707ae07d41af83750db2168c3a68203023a0b441828327147e0b2c2f0856d0e721d0c12a86dd0c2e09f41648331162d0cce2ac8b70859b04bc1e842cb8bc21ce436e800500320f5c3a6811d059233ac379894485930464214821301de106c544875512490b1651f82b685832de429b89b4857f2d9c29b89b08573158c3fe42b7960a28644a24295800a047c0fb823d85a633ec1ba8563047a29f2132c0050ac6047c3fe423d803204ec08e874c83ff2dfc22d8b6c83fb2cf42308cea83f7156455b41f7823e05020e7c36f00320bbc2d784e90ce504ee2d8813a83530ddc3a6413b8b4604ea0d0c4a917a504ee166813b0595063e274810682b709ac15f41419a562d7209dc2c117a9047e3e7800481ff347c39c40e389321842054c5f50ee1019605d8572800b001401bc03713be14dc5ed404d88b61e9a01bc52f0a7a2792002c00505a6013418d80a90ade15dc30580370c5a05b201bc005009a0b4c18d80a90ade15dc2aa8317006e04f43d4861c809b0014169804d067e17ac0b6404d8bb2001416981c5009a0be45a2404d806e001409e87a900ca0b4c00c804d0e1e047c2ec82cb052a121c58285b90fd21e9c20784f102b503064f689b480cb0014169856f0da20cfa01bc00505a6019405d831b023e0cfc01b82c7031e1804301852102da11bc0fd4065800a0b4c2ec8065015300643878677068501962b785770c1605b400c846f073a14ec291404d8cee0cf201bc0190da21d2c18d833e801f029c3fa4005806e05b40328005035e08f40d781a903410016032816d006e11bc00c804d000a07f41ef82c5056e0f241b58107027500160b6803700ca01342b8856f08de00640028359079e10ac0cc838900de047407f800f017d00160b6803700ca013423785c500320e6c28c80a9034e02947ea80c10786297c083842d04ca001462740c182da00dc032804d0a3202a408f839b0da60c1423785d900320f440368747059a04bc157860b0afe09f43d380e30d821f0a054c16d006e0194026856f0ae211bc2e285d9003202fc193806f0bf20a741e885b5085a014609c82b90281013623780a903ee11bc054900d0bb20064193857d034201341e7805109fa03020d0c01908de02a42be900d0b8a17643c9852500a216bc27684eb07a214341c58107027102a62ec801903fe09b4292876d0a7501960b6803708de00640d080650ade02a40d683330732341c1ac84b503fa146c20c85f703f5019603281ff0afa073c0d4c01903fe06a20d0c16d006e11bc00c82c90ade0e1408f83331a3a0f24683836b101a07f428d81a0870b05b401b82c90ade1b4c2b8846f0b8a006405f806f079e0f441cd83df06660dcc406838b0f521e9c071845b06ba13243c3435988de01b41b983cc86670e6c1ef89570b6614343a342c982da) (ReplayFast.packedGroup 6 0xd7c14084f7006d06d60da8297004e173440e80ef0bbe1cec3cc82310b72078451a81c38eb61a5a0dac5cd004e177c39c86ab0e6e1a843a1861700b1034e04b806d156e02a43ad80d3029606d2069c75b004e17342ef87430c2e1ce435580d3004e0b041e340a9812e02a4595413d8bbe1ce439d8709027902a604b806d19a2285a036c5cd004e177c39c86990152025c2ed8ab7038601b40e48d7103ea1f3c16d89bb040a1ad45c441c9812e02a40e1806d0bb607d43e788ef05b6081435a894880db173401385df0e721a6455b8c170e121cec0368d71040101b6013806d12862484210855d0279070e15a83c3004e025c55b85cd0bbe1ce434c85db0386095c0e48d7116f628540fa87cf04fa0b6c4dd82050d99072611e80970152173401385df0e722adc12b85fb0386159c36e893d124211840e4892a84af070c2b385cd0786009c2ef87390d32025c55b8c1701de02a4158825717ae173401385df0e8217bc1144257804e17342ef87410bde1cdc350892b127a116c26287cf094e12a4477894912661d4427e8914847b070c0548097078608f42e680270bbe1ce434c8567156e095c6b88b7b0aa2285212bc02704ae0f84490423d8786009c04b8ab70b9a177c39c8699182e03bc0e185670562170c05487410bde1cec2dc8697129e32ac1148bb7047a2bea114c1b704510ac6237837105de16bc15542298d76132a0e1c0a9012e2adc2e683c3004e177c39c8699036a15740e189431ae22e0a0e1c09701520f0c0da85cd004e177c3a085ef0aba250c5e48bab036e116c39e821b15fe32e45dd41b58b9a009c2ef87390d322adc3a085ef036a08a46b88b7b03862da2114c25700d906d62e680270bbe1cec2dc86970e721a6455b8c1701de1d042f78709078e16240da822905262b4c1af845109fe14ac5e442298b9a009c2ef83c70e7616e434b87410bde2e6465181c388b614aa0dac94312660c7409e40a98786173401385df0e721aac05480970d321dbc0e181430562426c36e83030bb606d41cd855d0aaa2bfc1fd846702ae08a427982cf177506d605480970786173401385df0e721a643b781c30b2a04262e680270bbe1ce435581430562025c36e873b0b72119c2af869702120cf41e383630dd50426579815716e102a6054856707a217341e180270bbe1ce404b85b9036a17ec1d28ba308ae042455b43a58ace173401385df0e721a643b787430c2e1b74355830308c22adc46d83a503922bdc3cc8b988393103c0e48212836b0f4405485670b9a0f0c01385df0e6e1a8439c86dd012e0fcc5d1845704260d7c3c18ab7179e275437a875119462bec177849d02ae06d21f9c5670b9a009c2ef87390dba11843f7833c87c317342ef87390dba33f419e40a98b9a009c2ef87390dba0f4404b83e1041e02a21f0cba3024a2f22054c5cd004e177c39c86dd099a2eac60580ef109a02a43cc8b1087a3025c1e88b8f07bb176c0ff43d1812e0f445bd8b6904522adc2e680270bbe1ce434c8c17109a03bc2fa8c2b0f322bca1e8c097156e04142e680270bbe1cec2dc820f0d2e0f442288ad317850f464528b050f321c121e1c09716690e9623084111002072666b81c8873b135c17740d78102035a1cdc46700010bd614b82f484670f641194261970e115c5d74233958208cc37482610b210e46307860d0c490e3e407854718490cd63a68a7c8037041417d8d450036041a18ec35f05250b261ec83ec82130a5c08442a38bbe0a5639c819b8b72347a00dc2a3045a3f4400d819a847b126c2c34097804e025a084c6dd081e084c66b8280812f156404b40a5882a281405240978b9a17c41e24059804e016408481d7012d01664b28059133508c64ed81d7148508a62ae8b8284032e0c0ee89ba82131734310820b1691040608481010e9907fe15b800083ab132c51e40d383c2034a036c06d1285074626e856b072214520e7c561142505ae2df8d1e82b316fc6ac41558b9614a20a0c45b107d04fe2f8872a827b16ec11841218ba2074202bc0570241042e2ae822881ff15641f040e98b7e241202dcaad00b5039e3c5875281a7016457f4097860e284a036c02702aa2482034c56507f50136367845d08c62db201bc5b908fe0f1431e85830b96173427f8ad6805300a40738aca8053118422d8ac8804f01340a080270aca073c01b804d038a009c2b28141189a00142ed82db00520e741918f588053009c026856501a6001402681c500520c8c2ed82db004e15940a08c4d073a3d62014c04d03aa0a3c17d85f9004e17142b28141003203fc2b780e90e2e00a480e8253045a0064237806908660e6c083406988de1064155836b0e5a056401640298282009c1b9846f00da0f42013c069009a050400285db0032071416d813d012e170c3118bff002600a401383a5021602f405d832906a2000c0bf8005017a02ec1948cfb052a0d7c0028c190bc21ce436e8f59008e0e3c29b8b6a8217042c09ec7cf012f01a404b8451080604f207fc6b90099025e164809681cf115c56a40a783fe118464f4069809a01a405380ab063901a60a080e7009a15940028069003203fc14a80bb0e1a114426940ff8282013400281c50bb60b6c07f84751ee503fe002804d0282039c0ea827d003205ac3118013203a01a41008005009a30640e285e10e86185c17d8b050e16)) (q (ReplayFast.packedGroup 6 0x23fc18280b4822b00dc22b8115038a23a40eb88f6822b009c2e682f4821b03d42e3409981ea109c6b84059856e016401b82ff056a009c0a7829f051a202c04c8341060a3ea422885cd052e177c39b86a1056604343578138813300dc02c8099051a04540a782ff056a009c2f187390682065c0ef816b15b2050456f41df82d62b920cbc0270bc61cdc3508305169207bc3e787410bde1ce40cb82310989065e0b58210829f00dc02c82b5004e053c52d811514b2050452b414f804e17342ef8295156d026601387cf09b2177c39c809902d6279a04cc2b500b200dc0138977022a25d40a0897280b30e9415a8059006e009c2e185630f9e0264232814f06b20ee20a7c3b7075615841f540998f9e00dc2b183a500b20ad401385c307e6177c39c873b01322cf41dc40998b720edc2b083c280b3009c2dc819700b2178c39c8d1f141901660cb83e100b20fd401385cd0bba1d042f784c5094e009c1fb83c680b30f840cb814f07220ad459e83590f9e18dc01385cd0bba1ce434c8c17013201642ac8a4911f607bc0b88e5c832f0f840eb814f87c2009c3e784d90bba1ce40a7816b12c9053e01387cf09b2177439c83e1029e05ac4c7414f806e0ad41f080270f9e13642ee87390ac21a6460b80ef03be1d042f7873f0a1218e42b1832d075a0e9c2f985f1077a0d7c1fe84cb098a0f041618197029d0ff62fa85f3139a265c17c884687c3009c66d83d087230ad401383a507220f841fe83b988a2075c1dc43fd856a0f841c880370f9e158c1d280270b860eac1f5c5c90b720fac1e287390e761bac23283c287c30f8450083f5004e178c3a085ef098a129c013839107c22f041fbc5f10bea284c27e8b3887eb009c2f18739056a05ac51e43e1874a075c1f043f38b92173457143ef804e0f462dc83d087c316e41c8802707a3178c5938738878732ac34b8a651af62a5a1c8c2b50722158435f82b508ca2cf21c8c3590ac2156450680270bc60e9439f850919b600dc2b083c30ab21cdc35087cf0b9a229c0778a4903de2d241828341145e133c1c843c3856a2cf21dcc3b908ca1bac1e38a02877328242e688a7078e03bc2f98ad314650ede4f8846513f10e9601387cf09b20e942b183b7078a17cc2c685f1103a03bc1dc8ad3139d0ee62f985f101de0ef437585f5004e13642ef873f0a120ad401b85c307710ef614989ce87730d7c21787df132a26647d58996876f009c3e784d90bbe1ce42dc83b70ab225921dbc5fb17190e961d283b190a20f121d6cbc1078e26242328982828b2a240a28900875729dc2328aa2874f1bac5e043a58ac2254a186c30d09210e763b3881884df09bc2bb41198ac233ac08c85591469073e2ac81ce873702ec1d341f783ee2f0201fc559007d07de0fb83c484e71594143827304990d5e1c683f6862306dc188434f8cc2125a156c2ad0d8907de2e485cd03ed0cf61b18b5a865708841948221034e3f420ddc1bb0aed0c761ab8fc909c50c5605e8d0e860f17dc38042cf95fa2ca41838ae8846308c45e942c1859e0ec41608f8e859f3e841d68f8a85830eac7cb42b1955e0932156c36506c62e12140c3a103d6182c67c40e38bee038a12bc39310ea22b4229888c847b10440854231977e12a45d8422997b22f142548bb484232f3c4ea81ef15c9082e18a83da80e701cc4044201841608041de83b71c09082e1008f8f0772387a100cf8b1c360eec7d041678416059a0eac56309d20bba039c20d00e5072624f8fce83233c2477b8e67032238220e1cf5b1d8e0ab479241b5969a19445aa41878422164a0b6cf6d109637d2084c0bd20e502a60d780e1017a0caa052c5f7093a10ea04bc415014a0d3c1a2406d8b96116c38e405988ca132c7ed8fb2806f016401b8aee80b3156401385b90be211fc39d84430bbd00de04b8ab7004e01640eb85cd052e207401b806d11de03d44dd406d856a02a202cc097156e0a5c01385cd00da207401b80a911f603d415a8a26806f025c0368ab70b9a009c1e185df0e721cdc3a186ab0d42185c02c80370152025c55b8297004e17341e1881d01de165425085c305fa061c1fe810881a70e741d740a98152025c0368ab70b9a009c2ef87390e86185c39b86a10d56016450b81d7134502a604b806d006e2adc2e680270bbe1cec14b881d01de1ce431c814b01521d042f780d30ac2155451e88fb106206dc51382b106b211940ea40d3812e01b401b8ab70b9a009c2ef873b052e207407787390c721a640a580a90e8217bc1e380d303ae05b40da809700da00dc55b85cd004e177c39c873b052e2074077863901520f1c3a085ef01a6075c47741b59ae226ea0b6c5cd012e009c2ef8739156e01b401b8297103a03bc3a085ef02961cec31c80a9078e034c0eb85f3139e025c55b8297004e1734036881d01de00dc2ef87390e8217bc0a5873b0c7202a41e380d303ae126c5698293097611441af86eb012e01b42e680270bbe1cfc28480370f9e05b44ea8fab138d034e51e88fb167220c4513849b097608a2054c5b9142e2c9448c88311626158434b808d16420a4c1af83ee806f173405480270bbe1ce434c873b00da025c2dc8ab7052e207407780d3036a00dc4a18d7117061d840e18bba806f0a5c01385cd103a03bc2ef87390d3216e40f088fb1ae2289c235849f0ec225641578b39081a) (ReplayFast.packedGroup 6 0x16e40f08139027a078c077835f06c20a4c38283c50d4e172c282892f111e2ecc5ce80f1046504062ae890b14de04f41af836514f204042f98581153e177c24d8415172e0a4c39c87410cd6114407786350bde0e3c55441238282001409180050aba07740a7410f8282043c0a08005156e21fc0ac855d000a16e425683c517820d7c2c285cb08a22e5c5318a89028a008a0acc55d095a0f141b482be821f15740ee8005027a04e41af80ef02b20a4c57c810e82b31574002814f827a0da44df41238aba048c09e4141809a00da09ec5b9027a160c2c08cbc8273171c2c0858d1039049e2e781d0822b1404804410d8b7e19b2085c5f31549034e306818c816717cc22c40a182b60b42026c027009901b6228875e809b013408a80290142047c4ec820f00d9028601481dd0eea2f341078126809b013406980a0809b0134050810b021a2c14059855d021f1fb41e240b3814202cc085410d893e0e12085c04d022a077447989bf13ce03d43ea810b07ce1c42026c115014200a44ef810d0b2a028408a802913be04341078b87009a119c5ad410d8052083c4a3810d0167171424f80b3021d04363ba810d170d01b603689ca824f01b45d7412386d22a1a08ac029156215744bf853d10a20402087c2ff0aca0a34087829f07f6303412781670305040664b83c481fb224425e40d389421d8c2b280b509a20a2c3598718814b291c55881d713bd028605280290141029632380291562075c52340a192d2277c0f0897e811b0c04183405986060292026c46306c60232014c7cf009a040405083830c4607d453e856700b200a408a85a30b6216bc18180fd023a037c16890c301a5045653e85b10b5e0e0c0be86228203073c02640d398a6093204bc5f30be23464651404d812e013415b8027147e177c39c819b0c85025e02682b70ac601640138a3f0bba1d042f7809701a60d7c17781d509ce040408a83c482031c141ca8100822b156459a894f0a562f5a069ca3f0bba1d042f780d30e7e14241518be316be3eac5eb4097809a0adc0138097022a2c145e0835f147e177439f85090ab22ecc5f183bf16bd025e0268097022b158c17785af0d39025e026849f0b86161c50c8027147e025c38283c4812f01341bb849f1992025c19a4101820e0a4a04bc15d012d034e5d38b1f0a5624ba046c5b9011a1ce42ee85811909023636e830c809b0134053808c809b28fc0508567004e170c04685df0e721cdc3558115024601340698139066604040fd8b6d171e1514093412385f6038c5c980d2822b023422b8a3f004e177c39c86990142159c08a804d01a6048c0fd8a9b125d048e2ac8af6809b170c07185eb00990456046845719f602842b382fb022a09f40fa80fd0b86038c014829d147e016401385df01a61d0c30b812306620c1409d839c8247156458d408d99f6009c0918a3f004e2e4c04641398ab22bca091ca3f06be177439c86dd0426048a093c41302b1048e4978755152904560cb825482032bd45438b751a02248a050c0590141034e38283c50b92252c559810d171502862b1826f17f1023638e85f110a21bcc0a7894e80b31f3c02c82b70119027e2d7810104cd0236046802905a60164233830107520aa401385c30ac629f40e284af19f607d404f83070482034c1fc85a90b62168c273857506ea0c6c3bf80a106da3f2418e812702460e4c5e88f99090a3e9c79e8f9d069607e2046c029011a016408a886d06e21f1c2aa8139062e2c140538140822b016415b8029027201645fc8339066e023418b831b0ac629f467d81f50482034c08a85af0b46139c1ba877f0daa12947e484bd050104e63e7802905a6027e2b18a7d03ea090404f408d8272016602c808d056a013402c408d925202345aa405980b2073e2ed800080b31f3c5fc828d005201642b182d3058a0be418b87d304c6211c12d81a5058d01665fc828d19f601640e7859b17f2176c14883211645073e02c8caf039e2fe4014829105120c8410181df066e027c53e41df9432170c2b180e314fa135c2bb84850ad223cc4ce89cb13ce18244e841cf97f200a43e98c3f195e07520cbcb3f0db104ee2d18a7c823318ac25e41158b862fc41eb40d382760f5a046c45d174d016616980298bb600a40ff8037038a02342e18029006e0c042b1830714561f3c02c802719ee07da046c08d038a00da046c02907ba1f3c2b1808d022a0164014814b15f2173401385b90bbe07dc453873919d6073c0fe86dd02320d7c20f80d2811b0164014814b0b9a009c66d808c822b00a424e80370bee0eca046c87f078901660148059060200da02cc5630b8642f437e4029806e023402c8029022a26fc0eb8a28822b00dc08a808d811a0a7a08ac05900521f3c5be802713e615841d8408d895e1b6467d4029822a115c2318059011a2b0c09c8028822b045404680271222053e07a87bd17f6177208ac08d022a118c2308a530272296a08acab70ab20fba046c08d022a07ea0a0c0271781023608a8027006e1f3c0fa820502820f443e7802708c2240c4bb8aa3095e33ec0f786d9053e397404689f88283009c08a81410b9a177439c86dd0e7e152455b87cf0ac633ec2bb835f0ad2084c547851712e50506231845714e604e63e78264822b1f3c01b8027022a17342ee87390d3235c439b86a111e6252c0f781d71692)))) (q (q (ReplayFast.packedGroup 6 0x1b8c7d68862811b01dc03a88dd0b8216840ad8aa908f211c4440885316fe192404687730e5e3fcc457415b82b617040b28649011a1e020b2c2f90c92211c40188790b42114403b807501ea1cbc33386df0852302c23c807282b7056c41c85a100ee01d440187810f421ac42cc84710e5e21e20b0c55911a9056e2e083010c920c1a092c49d0bee2fd208bc5cb024a115c3ac40a7809a045c0f080a715522a54543824306b905562fc81ce803b00740a5413b82aa2ed2019c1d703ba1a344128033144904e60998231151904ce0ee8132824f0f6c3a4820081a30c043934097929603d45c5406d80da025c2ca804c812f049c22b86f3012e15740684097824e115c37980971706156406841279766025c013862f04c22db42ab84ad084204e204bc06500db029c0368105009901b6026845115a6025c01481270eb6009c068806d151a2714099c1d71459049e01484510d260d7c5698097004e16e41818a0f010a049c24780d100da150c5d582c91729049e093845b0aba06b2093c5590aba2eaa091c20d1be903e6181860b0e6902e60ab826481670a5c32d8c1680b3400c23881210ac61f3c07c8479135e05f402c856305de168c11d8135030d01664d787cf0ac611441af8a7d0b5e135c2d1823b0a9a049c099805912d625ec4b885d3071a048c3ed81f7094e12a44b6882d12e901662b181330f9e114402c8985131e103c2ac87e480b3158c09984510b82174c14b80b90d3e26e405989b3060e1ca402c899303be256a05cc9e1017226ea099c5f30be20e2c1f889ce824f15344b7899f1302268c20782130be2179c21e40f988f211c409089af137e23cc4d280f912fd04862b182d917da08ea086c5f3021903e607a80f88203179460b40f988be14ac1b187e281bf0a8406f40c98802007a045c5c5039100d604587cf0069022e09d8ffa806b2f4c2b381c51552032416d81bb011600d40ad8b7f01f2173c2e88ad481f32bf407c8567037627f40648bff040a049c1918685026604844e185390201048609989c30a720482099c5f502460d7c3ce412795fa03e42fa85bf1026205c4c48ad50cae14e422a840f1f363ccc7cc868903da04b409a81330e26193458583491e1a2b9407a81270415056e0e280c90d1e0b6a07cc5f50b7e2b144d48b4b169e174425b86a301f21a22045cafd006a071455480c905b616fc0458ac513522d2c5a78b510ba212dc26e86a3075e03e6207868f16fd022e2b381c50192022c01a800f04c604d419082c0811714b40d78c330af100d63ce8035069a152c0454035838a2aa406482db06be0c140648bff040a159c2e182cf05f6161c53e868f17de135c2d88b7f025a11e409a81330a6a0bc40fc8bd301f226245628ad50a72085c0ed83490cba091401a40f9852e2f5c5aa8ba70be2048a064cbff040a3c8401b80c9027608ea064c84115cd030e2178378813f158c04f40498efa012427a406580ca12642b184d109620a22050c0f5041d00d601a80c90186396201ac0351e2639d476b817103261e441208f3e806b1934050844701b239ac7868171037a00d433786710c3203e2050ce391d6e05c43c882411d7901ce1b18b4a80cb158c1eb829b08d60a4c2b1877d19f60a6c23b829300020a6c23b84e500520124273829308d60dec00981b309d216c414a856300ca0a7c13481d102c20592032c29b08ee13940148be50092139c149846b06f606cc0f984e9052a158c0328137034a0904039823280cb00a402484e705260a6c235837b002613942b1891308ee0a5403285c3025a13442bf82db0b52056c5f281b303e602841198073034e20da119c8f1129a24d448f824f0a7208ca0e8c29f0482074214dc06509a50a5614980650ac6170c1eb8cfb0b5216c42d18045143e19ea149c0650da50a2e14e839c85131f3c3fe4065811619fc3e7806480e701cc19d8be513920e344d6428193de0292133cb3717b206dc4a8426589663f42128c30104a20d54116821e839702ec05580bd0162072a131cf851ef20ed4700425f82860c14410425b83de3c82127c92d071a247a119c3d91f21034601380d0846325cc0ec89f4845f130c7d141618c9e0c640b0422197ca0fa43ae8f5c843f0bb4629421985f62d920efc29b043e137431382cb03bd08466d1820d1d35043620880f50219083e2de82a6813f027c000420b819219d20ffc20b040107f648780f5159d06a60d4869480bb1acc03e805c83f711f425a41f5886e07d41ff822f13fd07e624584b483ef0a6414d896a83eb27741ff8a4483c70b5412f41df8ab608620eac471036102862d185b1014218020e8c1d113c626b447886651391074603988fd03ae242209eca250d162a0208bc027020a04f408b81050e0a1574036413d89de1d6c3ab85f100db04f40368bc0839f0c8c00141a9887e110204fc371013e0bba0cdcc6917aa08820cbc67d1da5063e2d78abd083106362f986bc830717cc188417b8ac6357c0bd836f031d05f60d9874905dd059e0d4809e82b327a42998be4829f03d44de41458fca163c376412388aa02e620785cf061d0076116801c80cb02e4032410fa04e0cfa065c0cb1be904067bf85131e5101360a0804d000a0404068810e809b01340148774821f01340148bae820300a410740f186e60aba026c141021e0014026812302020504002855d05ba) (q (ReplayFast.packedGroup 6 0x65a00dcf3d1f3239cc7a68efb1f4a3c447ce8ead018a00e412e81c7033a036c02b4013838a000416d803717fe1f3c450820509ce3c845f2832307d208847ae854b0a1e3d7a007c1c500ca159c3e787fd0176072c08c40018002003c2d888a0801f0bec5ff87cf0335000603282fb0002004c00d85670ffa02c4007401b8332149c20480fc801f0004032800f0ace1ff405d870c80270bec0328567080a12f407e80ad0b4e16c4152862311160ae40be40018ace0f5c2d1801b000217e42e184e50b5e16c429a822b0026019c014881905f63514311815d0516039407581c500ca0adc03a822905b62ae40e181fd1d3d004e2d884e50036000400981c50b46139c2fc85c30b5e14d4115806700520144801823b1fda04d42b384710afe09f4027c1e700b205840ad804f029e30444744051838a06fc5ff80650ace014417b804506ee11ec1ed8b6080a32f940df82fb00b6039c168822905b601e44fb8b608027139c27281bf000216c400d853504560bec2d185af0bf22ffc0e280650ace170c033801300b60b4401b80511fda11c43be405197ca2d4c4eb8ba506ae2b9a009c0650ace0bdc014804506ee004c7f68be516a61f9c4eb85390575004e032856705ee0ddc5bf8013023601141af8aa908f6400c0288bb1081e0592028c45100ca2aa402880f507120a5c56381610a720842028c91d11d6249c1ab890c800316c400d85350456206417d8d4509ca139c2d184d70b5e17e45ff80650ace170c088835102a61c14311816705ee019c000835f008a400c7f6845100a22aa45e98b7f15322ee436d841101d22ba2028c1e700b2272a027c0591341006e0e28181062a02ac17d85af003e159c801804f003607ac17682530db20bda027c2fb0b6235142d78001009e188a00dc5c30b0e0bec2d88d4500ca006c0bd84a48037170c0c081c5062a400c2c380650036022423d401b838a01942e18587062a139c2d88567017a15e402e80510036129205ec5a30bf2170c27285af017a019c0e28065062a400c27385b10ace15fc02e805103fe006c4d781b50fce1aa20c0c4e50ace1ff20adc06502b62aa20bac55917cd05c652a86d880eb0bec2fc807516c901ce39c807280f30b6c03c416595c6026449d416180ca261c02c898881ff137407f415b80b225ca0a7c06516fe01644d8405d86fe0bda029c0050e7216e424885f3029d0016002805c8007000c029405580060152092c00321ad0456001843881c318341eb87cf09d2090205ac6f9040501e603c8be4813b0c54070409186ca0b7a00ec01d06a1022e05a8bc501222d3404581150249022e04e8bbd00ca2dd45dc8b9d08a627440a78ae10ba602d45e2808b013a2ef454f829703ae28e417988a106be1c1426b869e811702d45e280910115053e05a8bc5012207945a640b5953e067c0148bbc8123274404880b500522f1205ac0b50f9e049604e8bbc816b274405a809081bf0bf450d40b5977e27441d48563200609d45708b9d02fa0d5a048c091177902764e8809183ba2a7a045c479169901ee0a7897c80f32b6c12d89c880ef019401f400380ee2354001802700f21c6c39d805c80f301e446587cf118101e603d807909ba15642a94077900607743d9407580ca1292039c02700bb01b42f1400380e601743c7807300ba1f8400181d70f8101ce00180730f6e000c0398785013a000c03980750f9a1c0c33386df11ba01dc3dd818b0f8a32343e44077800601cc04e80750f9a1c0c3338fe711ba35c40ee87c50d1e1f4203ac073000601943e881dd0f0901ce3d9809d00ee01d403981750b321b0c13f407383ae02740db8aa903ae076403287f6800701cc001807700f601d44518781011621e437186f70bfa037a045c08b056a22ca045c0030f020174039807700f601d44518849036e1224209889280e7200c048883905f60174424809d00e622cc38180b50cce21e436f80f51816224a039c09110720bec46e80030116192403940b58c92211a04ec0030f010246001878111ba02d404888b317fa03bc04e409180ee01d443c80910d62166406fc72f100502d605a87030cc641dc04840b591ba000c02e807700ea1da43f087a10d621664397817706b620f2039c4990cf1000e46e8d230005013e0a980de8007000c3ee880303ae1eca001c07b009e01d40018125016a056c736404f809e01d40018079016a3984092815a809f013c0928073016a0494001807700ea392c0adc893116612a445140b5824a12d2027c5f9009d02760ad88028007000c0d1804f8606159425c804f0d8e01dc03d88a310f216f43718fef02c21a9a048c7a11005000e0c0800317e901ce67483e30649000e0d18ab50bee17e404e821f046a000c05e907080bb01cc02e808d88ee1682045c1850345017603981650c92233c0398ac10e421c7c30980910fae023402e883310e617e4045409183b21eaa02ec05d0ef601dc03a85990e5e1ffa02ec8cf0ffe05c405a80730942061c45c8ac10e42184c3d088330aca0a3412880910f7201742bd418780ca01ca0b8c7d70ffe01cc0f0816580ca22e205ac7ff016a1f5c0eb87aa811b1e843ff4073811a22cc03988dc82b71ab43d0407391461684238847908a201dc03d815b10c601cc653415b8952104c16c85a108f211c40ad86f10c8211443bc88cb1ffe217a0adc07700f6) (ReplayFast.packedGroup 6 0x5bc170869b0105008e37d802307d901a611b80e6806f01941cc8026800f03840138065000e027c01b808301aa03f42ae869b01de039c1be83030b5601a2003c00701fa16ec2ae8027014601942378105031a02fa003c0e100da029c03983090616035407e85bb0aba1a9c7f78027014602d403281b908de041463580bf01d6020c00383d5024901b607080d500e603f42dd80a70aba1a9c7f784950c26130401384a3014602f405a806508de041463580bf01d601b404180b90f6203741ea81c103d20d4c34880e3028e0332039c05b015501b623784170832041c078406581fa02bc002805901f1016e0e2803c809f013403940278106009c032804f010e016c60a85f50926179c051821308a6027a032c06501c2029a032c04f00b6021c050807e804f020c0328026809f021c027856506be0da417b80fc809f0d7c67d80e6807b020c05681d7015d002e026807b08de02fc142836b01ca002a011c14307a60212003c64b20c233b401e846f083a05a4398815101f6103407e800702923ed40f082250e4900860d08bb080170214483808a8003002c00980790001004e03b80208003027c0098081000203f40368557018a022404140138156020403f800101fa01b42ab80c50b76013a005c00b0286000407e806d018a0204041807901b6155c2dd84950bfe299c011400b80da002c00080fd05f6004c111408981b60222027c0db009d0226322808881b7036c04340f981fa12b403640e581ca057c1cd8c0281d7103402684a90d6d019e033869e81c70784041409d91220272070c0e10102019407340e1829602062fc805101c201f4040800101fa0bf4005822305e208742d9806d010a0f4c61340e180da000407e80790b76021c20880b91f75037e07282e681b7020c07a807e8193023403281c501cd024e200809280e701ec03940bf809a01ec1d140b9813e12a405140058a7e001205bc3bb0009027623e84be812711f4838408b8742022a042c345011502060ab808a80fb1274045407b8936022a03bc499011501762fb808a80b71564036404f8c36097c3ec403f937e264402e897e803f0f241608004801b049c002400b80f201b42f88001007e071417d8565009e09341298085050e0a3c13e80d70016016c006832b013a16cc175801f03d500363d7800d019202e202dc06d000203f426d85f1007e071417d8565009e09341298085050e09f402d832b001a0bec0278001007e01b42f880fd09b6016c7e880f90041016e06d829d011203ac0498082801b3054182829d1fa212547de81430bfa02040068176809f000401f811104fa01b418281c50be22dcc7de80aa8027087421a400b832a159417d800b011617e4034804f00ca071400980bb063e06ac0d381af05b6134c03b807b00b6089c08d827b026d01ee36980de80ef159417d800b20e1004e14782fb04e6071419480b7017e159417d800b011617cc027806501fa17e4034806d00ee136c03d801301c21bb203dc06501fa15dc2b780e2802701b400981dd00fa01ec11e4111843a01b400080fd09b6155c5b98941027d01e60418009004f03f40ee80ae8013002418180268027004c03c40fd80262f8201bc013006d0026009800880ef004c03b407b802601ea075c013027503a6009826681cf004c0fa40e380260562070c0131515037e00982ac81b7004c49c40d5802619a2006c0130019031600989fa817b004c46f40b580262362057c01313d102b60098a508157004c59b40a780262c1a051c0131769027e0098bd88113004c578408780262e42041c01315710206009891a80ff004c4a8407d802626f2036c01317cd014e2988004807f004c01f404d882a022a014c13d01ea07c2013c871013d006e1008004802700a40098ab1004e01b40098baf0b96177439c816b17bd004e0a0801b00260134181805280e70cbc0454013809a01f40098557149d004e03985b900262c14248407d814e07842ca8a87022e2a52009c013009901e6555890880eb28ec485406788aa001202fc4110471014e2b2805280bb23cc04c840f1395016e7b48f6309023bca02cc3650009015e6728bb08017002c071405380160c1a028c00b02fd013e0058d4a8093002c3a240398016184201bcab905322c1a01ac2e3010d00be0b68004804b0d9c00240218016161a00dc55d00a5002e302800b0b860a02002c005001e2d6c3b58a78803317e406f814a802701b40e9400596c200140148b5a800b2d840a080050e7213bc2dc86eb0a8100460a680dc801f04842b187cf17f209bc00088a10b520044007856705ee2ffc181805f0091003e45085a30022159c5fc805d17fe13941208fed001e07142388bf904fa400c02740119142168c7fd400f800201948018034801305d4000866900262ffc2b3800f0022063c55c85bf092a184c5838ced01de228417b85b10b460ddc3a68009023a050c2228715060a087416880e1056100460008ab9160a2c1c0ba89510a9e2e42007c7cf00260aa40078065046e004401280a301620064017801b00e233ec01083db045e2152010c01900fa11ec218803680371f3c01280b1005e2ffc0108011016a01940e280af015a004c154800f000208dc00d888b0b62168c01c83cd064e035201cc0af015a0c9c600401b8032020c03e8021010201fc1b882570236006c01bcf75025a))) (q (q (ReplayFast.packedGroup 6 0x601f8001000e2ac2000c009000a13bc14080230aca00b4031805300c215dc26985a700020d3c02a8409006a010403784d500560e7c637890a805b00242b28023155200a400b8275150e298454a8ab303de114c2998f3c804700ec02c8009000b001455b80910959007602e8064801f0024017400d80122ec404b87fa801700b47d1400980660ad40078009008e01cc0364009801a008c007800b0072002402582850f360e8c02485a706d6125c1e780b10176019c2a5801d01be1b4402b40238046013c089800d00720f3a011c023001b011c006402380720d3a007c5a5008e012a005c029001e008c260803703f6013402d800b007900de00782b7004600dc03a803100d200aa03ac03904e1003e02380090096169401d800f074501a60ee8068806b009c039834e80470ad401a400f8046003a039c12f001d01c609a800e804b009419e406b80d62eba032c07d00c901be17d809d002501b600483a28083033c0208467203900ae2cb802a80d712a401a401980320552034c0191701019e00c83148003348c000406597ea0002031cd21000100c600c803080c305e4000405b97ee000202ccffb0001015e00c8a9280ab0064296405388e60002025cfed000101262eb800080771754000403988da000201bc019064500ae00c8a6e803f0064597401b85d2000200bc4790001005602b8000801f000462e8001001e0a0401b8237002a3d3c00b8e63018e092c00d8df5025604c47618e9d1e0a1b5c04782a90c76073430f8f2104b201aa00dc2150035005e11b880b000237d403186310c3e0854065877900c20a0c7a2825918d23c8200ac001006e34bc00a8e6310160924123801b02463c8413580390ef2080c061802b003d00560008237006e00ec3bc828f050e0124095813106fe01c47618e9d1e0a3d9400a801701b20c4c10181bf0c663c847b6834700a90126000803708e2006c0918f21040600ac04a801e8037000401b84710035002e005800100f6017410c40438086000201ec0190002011c05f803f006e012416b81b1007a281c24b403d800206c401e8216809304bc01b404788e2000201fc001007e010e0078280807f000402389bf007e23cc25c85ab17ed00fe00c800113ce003c4ef85570aca047c02389bf139625fc2df803f13b2269402187d90092062c5c04047939600fc4ec840f08a6001c08f8cf513bd00fe08f800713be00fc233800713be00fc0238595137d011e000800713be01644bf89e709b608fc4c882971396174c033404588ee000201fc001056a26fc1b484771ffa00fa021c07b001211440c1403580022aa40078bcd03ba2762019c1d5000100be4df8a87000207740078b868053400c000401980020b6401489cb005200bc4df8001006600a453580190086003c01a4043808e00a400c80430dca17fc6b888f2806700040238029005e023402185a108a201140194047805226443c48000806b000402185a108a200d2019c7f316fd00a6000800f0032011c0e280010086023401781d70d0204cc09e80290ff600cc0f18a0a8053010c0178028808f0774021404581920064021802f018100d61098c8d004a23b200dc379057a3d9200cc01900021e54022800f005e0de47b281390579006600083010f12071411d85a7006a0234068834304da0a440a581090d92000404680450f1203441808343038a0a440a5800f0ef2081c00c8485005e02a415e8379065a04dc081906d003606240c8802d00fa12a4340401980020c040688789038a01142d0880b0262026c0698019021d01165358000808700045358001001e01140178a87008600bc1bc8ab100020b6469385a108a200142ae8144808b0004021802f05b21684228897312e225e410986e10a0e1de44bd805302c5010e017809105c900f6000800f0afa09e41ef8209079e0f2c00a802b08da0e02017c6cb000100b670e80b71f19007e0df802e8037069c087400980023fb42d285ed09460024000860b0b42006c00f806f11ea1e9200fc00100363fb42ea860b0aee0f3c2038496803700047f685d50c1606ec00d860b070e007a013c1b10001002600081b10c16009c0b8860f0c160954013800906fe006a004c0010c1e182c0c58009004e06c41588c6901ae01ec24f81fb001e10cc1af85a106d600f405d83150aee152c1e78129008a00b4173822d008608bc1388075072e011a022c001079e04a42b48fed0b4e08740fd800f036203b40a18045045e2aa402d8bc700962e7a02dc27703ba2752022c001001e06c402d8045000206c44f289cb082603fc4f3405b97b62ebc025c41301fe2f7a022c5bb0a662ec4010855d0826042a01ec001036200f2021c0010b420b3c0d48ba6807b182c3fe40378bda0002013c001055617b47f685d5059a008e097800c8013112401182ab00860022011c045003700047f685d500190026025801a800f003c000c03d000200240134001806e027c003807f00b603f42ae8027014601942dd8069015a000406a80a70d4e3fbc6c0807b009a008c23782848047009c02d8069015a0004053800700fe00dc04f80a301fa16ec2ae80d50d4e3fbc6c084930b3203a4032802302e603bc23780be804701cc07e855d000e01fc01b809f00b616ec03480ad0002035424985990b5a029c01380a30d4e3fbc6c0807b009a0d7c01180e906a6) (ReplayFast.packedGroup 3 0x245c54011804600240178029128e2bac012800300020a5c04c8389081e11440138bb08007001c0018023003d000e00380030052004c0218023128e1ee400e805101260062001c0130046251c0118bcd0012008c5c3800308a62eba001c00900462e1c0148001007e010c2df801d117a2bac2f98101052e03dc07980030056320402f400383de174420885f308460c3c36d86dd09be13847f786a10dfe045400187510cbe086c254801080570f943df8bae80270024017800101ea00fc0218023000e00a457585d103de02cc018802b179a004c08684dd17bd00ae004802f000e03d43fd8bae80470004002c1dd007d)) (q (ReplayFast.packedGroup 2 0x6c5ed4009800a000c0048029002e009c5764009800a006c001800f0b7a0004004800c8017003c2288453004e000c5d840098012078452540098982004c00e85f30042157402f4005800e008c0528005004e0114008801d000a008c013800900e207ec035800a800b0004001800517b5002600483788027) (ReplayFast.packedGroup 1 0x1400d8003000e0024002801317b62f4c0008063002a2bb420783690132119c4a540098016002400280070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25846 : (runProg 6 (evenMask 217) (s25846,get4 s25846 0) p25846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h18 h28 h30 h38 h40 h46 h63 h64 h76 h80 h84 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u82 := (R u18 Z864 18)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s25846 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5207 u63 63) u90 90) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2018 71),(R Z5992 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3198 126),(R (R Z6851 u40 40) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4595 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1203,(R Z5376 u90 90),Z1203,Z1203⟩,⟨Z2310,(R (R Z6216 u40 40) u104 104),Z2310,Z2310⟩,⟨Z3503,Z7059,Z3503,Z3503⟩⟩,⟨⟨Z473,(R (R Z4943 u90 90) u107 107),Z473,Z473⟩,⟨(R u126 Z1542 126),(R (R Z5576 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2607 u116 116),Z6464,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3760,(R (R Z7424 u28 28) u80 80),Z3760,Z3760⟩⟩,⟨⟨Z687,(R Z5089 u84 84),Z687,Z687⟩,⟨(R Z1763 u102 102),Z5774,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2938 57),(R Z6704 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R (R Z4119 u63 63) u127 127),(R (R Z7787 u40 40) u104 104),(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4356 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1038,(R Z5254 u117 117),Z1038,Z1038⟩,⟨Z2151,(R Z6062 u28 28),Z2151,Z2151⟩,⟨Z3333,Z6878,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4646 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R Z5397 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2390 126),(R Z6254 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3572,Z7145,Z3572,Z3572⟩⟩,⟨⟨(R Z545 u107 107),(R Z5017 u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1600,(R Z5628 u117 117),Z1600,Z1600⟩,⟨Z2658,Z6524,Z2658,Z2658⟩,⟨Z3809,(R (R (R Z7592 u28 28) u40 40) u104 104),Z3809,Z3809⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5118 u84 84) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1814,(R Z5797 u107 107),Z1814,Z1814⟩,⟨(R u121 Z2954 121),(R (R Z6743 u40 40) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4167 u84 84),(R (R (R Z7844 u40 40) u104 104) u116 116),(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4450,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z1088 18),(R (R Z5297 u63 63) u127 127),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z2196,Z6122,Z2196,Z2196⟩,⟨Z3385,(R Z6922 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z334,(R (R Z4691 u63 63) u127 127),Z334,Z334⟩,⟨Z1377,(R Z5427 u117 117),Z1377,Z1377⟩,⟨Z2454,(R Z6304 u80 80),Z2454,Z2454⟩,⟨Z3616,Z7232,Z3616,Z3616⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5042,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5670,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2686,Z6592,Z2686,Z2686⟩,⟨Z3863,Z7636,Z3863,Z3863⟩⟩,⟨⟨Z811,(R (R Z5157 u84 84) u107 107),Z811,Z811⟩,⟨(R Z1844 u40 40),(R Z5833 u117 117),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6780 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4203⟩⟩,⟨⟨⟨Z141,(R (R Z4512 u63 63) u127 127),Z141,Z141⟩,⟨(R u7 Z1145 7),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2254,(R Z6176 u80 80),Z2254,Z2254⟩,⟨Z3446,Z6979,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z402 1),(R Z4904 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1459,(R (R Z5487 u63 63) u127 127),Z1459,Z1459⟩,⟨(R u57 Z2522 57),(R Z6410 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3712,(R Z7301 u80 80),Z3712,Z3712⟩⟩,⟨⟨Z647,(R Z5067 u84 84),Z647,Z647⟩,⟨(R u38 Z1718 38),(R (R Z5707 u63 63) u127 127),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R (R Z6654 u40 40) u104 104),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z4056,(R Z7741 u28 28),Z4056,Z4056⟩⟩,⟨⟨(R u18 Z882 18),(R (R Z5183 u84 84) u117 117),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5862 u63 63) u127 127),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6821,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4330,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z969,Z5215,Z969,Z969⟩,⟨(R u71 Z2023 71),(R (R Z6010 u40 40) u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3206 126),(R Z6861 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4608 u107 107) u117 117),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u120 Z1217 120),(R (R Z5382 u90 90) u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2320 u46 46),Z6224,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3521,Z7067,Z3521,Z3521⟩⟩,⟨⟨Z484,(R Z4950 u90 90),Z484,Z484⟩,⟨Z1555,Z5588,Z1555,Z1555⟩,⟨(R (R Z2612 u82 82) u116 116),(R (R Z6476 u40 40) u104 104),(R (R Z2612 u82 82) u116 116),(R (R Z2612 u82 82) u116 116)⟩,⟨Z3776,(R (R Z7466 u80 80) u116 116),Z3776,Z3776⟩⟩,⟨⟨(R Z702 u80 80),(R Z5095 u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1768,(R Z5779 u117 117),Z1768,Z1768⟩,⟨(R u57 Z2942 57),Z6714,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4130 u84 84),(R (R Z7798 u40 40) u104 104),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4376,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,(R (R Z5276 u63 63) u127 127),Z1049,Z1049⟩,⟨(R Z2162 u46 46),(R (R Z6082 u40 40) u104 104),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3351,Z6889,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z321 71),(R Z4660 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1341,Z1341⟩,⟨Z2402,Z6262,Z2402,Z2402⟩,⟨Z3589,(R Z7156 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u76 Z580 76),(R Z5023 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1604 u127 127),(R (R Z5637 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2663 u116 116),(R Z6542 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3825,(R Z7603 u116 116),Z3825,Z3825⟩⟩,⟨⟨(R u71 Z746 71),(R Z5131 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1818,(R Z5802 u107 107),Z1818,Z1818⟩,⟨(R u121 Z2958 121),Z6756,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4467 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,(R Z5303 u117 117),Z1118,Z1118⟩,⟨Z2208,Z6136,Z2208,Z2208⟩,⟨Z3412,Z6928,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4706 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1389,(R Z5464 u107 107),Z1389,Z1389⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6316 u80 80),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3642,Z7258,Z3642,Z3642⟩⟩,⟨⟨Z618,(R Z5047 u117 117),Z618,Z618⟩,⟨(R u1 Z1666 1),(R Z5678 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2732,(R (R Z6610 u40 40) u104 104),Z2732,Z2732⟩,⟨Z3873,Z7654,Z3873,Z3873⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5163 u84 84) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5839 u117 117),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u57 Z3020 57),(R Z6790 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4564,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u71 Z1158 71),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2280,Z6188,Z2280,Z2280⟩,⟨Z3456,(R (R Z7017 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4912 u84 84) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),(R (R Z5493 u63 63) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2542 121),Z6424,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3719,Z7332,Z3719,Z3719⟩⟩,⟨⟨Z652,(R (R (R Z5072 u63 63) u84 84) u127 127),Z652,Z652⟩,⟨(R u38 Z1729 38),(R (R Z5757 u107 107) u117 117),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2825,(R Z6666 u116 116),Z2825,Z2825⟩,⟨Z4071,(R Z7745 u28 28),Z4071,Z4071⟩⟩,⟨⟨Z917,(R (R (R Z5192 u63 63) u84 84) u127 127),Z917,Z917⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),Z5883,(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6826,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4276 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4340,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z976,Z5229,Z976,Z976⟩,⟨(R u57 Z2089 57),Z6032,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6866,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z287,(R (R (R Z4618 u63 63) u107 107) u127 127),Z287,Z287⟩,⟨(R u120 Z1228 120),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2344,(R Z6234 u80 80),Z2344,Z2344⟩,⟨Z3547,(R Z7073 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4965 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1565,Z5610,Z1565,Z1565⟩,⟨Z2623,(R Z6486 u116 116),Z2623,Z2623⟩,⟨Z3783,(R (R Z7484 u80 80) u116 116),Z3783,Z3783⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1782,(R (R Z5788 u63 63) u127 127),Z1782,Z1782⟩,⟨(R u57 Z2946 57),Z6722,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4142 u84 84),(R Z7821 u116 116),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4408 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1073 u117 117),(R (R (R Z5284 u63 63) u107 107) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2177,(R Z6094 u116 116),Z2177,Z2177⟩,⟨Z3357,Z6895,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4670 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2429,(R (R Z6276 u40 40) u104 104),Z2429,Z2429⟩,⟨Z3595,(R Z7173 u80 80),Z3595,Z3595⟩⟩,⟨⟨(R u76 Z587 76),Z5029,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5643 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2669,(R Z6554 u28 28),Z2669,Z2669⟩,⟨Z3837,Z7615,Z3837,Z3837⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5148 u84 84) u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1826,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1826,Z1826⟩,⟨(R u121 Z2962 121),Z6761,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4486,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1126,(R (R Z5312 u63 63) u127 127),Z1126,Z1126⟩,⟨Z2242,(R (R Z6150 u40 40) u104 104),Z2242,Z2242⟩,⟨Z3422,(R Z6937 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z363 71),(R Z4716 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,(R (R Z5472 u63 63) u127 127),Z1393,Z1393⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z6332 u40 40) u80 80) u104 104),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3651,Z7275,Z3651,Z3651⟩⟩,⟨⟨Z626,(R (R Z5056 u63 63) u127 127),Z626,Z626⟩,⟨(R u65 Z1694 65),(R Z5689 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2743,(R (R Z6634 u40 40) u104 104),Z2743,Z2743⟩,⟨Z3877,(R (R Z7695 u28 28) u116 116),Z3877,Z3877⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5845,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z3033 57),(R Z6808 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4231⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4576 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1167 71),(R Z5353 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2284 76),Z6198,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3471,(R (R (R Z7029 u40 40) u104 104) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z446,(R Z4919 u84 84),Z446,Z446⟩,⟨Z1496,(R (R Z5508 u63 63) u127 127),Z1496,Z1496⟩,⟨Z2561,Z6436,Z2561,Z2561⟩,⟨Z3737,(R Z7353 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z663,(R (R Z5078 u84 84) u90 90),Z663,Z663⟩,⟨Z1752,(R Z5764 u117 117),Z1752,Z1752⟩,⟨(R u120 Z2858 120),(R (R Z6676 u40 40) u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z4092,(R Z7755 u28 28),Z4092,Z4092⟩⟩,⟨⟨Z928,(R Z5196 u90 90),Z928,Z928⟩,⟨Z1977,Z5960,Z1977,Z1977⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6841 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4284 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4344,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z986 18),Z5245,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u121 Z2119 121),Z6040,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,Z6871,Z3321,Z3321⟩⟩,⟨⟨(R Z297 u102 102),Z4628,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u57 Z1242 57),(R Z5391 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2377 126),Z6245,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3564,(R Z7081 u80 80),Z3564,Z3564⟩⟩,⟨⟨Z519,(R Z4987 u117 117),Z519,Z519⟩,⟨Z1582,(R Z5618 u107 107),Z1582,Z1582⟩,⟨Z2651,Z6500,Z2651,Z2651⟩,⟨Z3801,(R Z7576 u116 116),Z3801,Z3801⟩⟩,⟨⟨(R u7 Z716 7),(R Z5110 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,(R (R Z5792 u107 107) u117 117),Z1791,Z1791⟩,⟨(R u121 Z2950 121),Z6732,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4154 u84 84) u107 107),(R Z7828 u116 116),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4419 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u18 Z1077 18),(R (R Z5291 u63 63) u127 127),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z2186,(R Z6110 u80 80),Z2186,Z2186⟩,⟨Z3376,(R Z6915 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z330 71),Z4687,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1373,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1373,Z1373⟩,⟨(R (R Z2450 u107 107) u127 127),Z6292,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3611,Z7223,Z3611,Z3611⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5036,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1637,(R Z5663 u107 107),Z1637,Z1637⟩,⟨Z2676,Z6576,Z2676,Z2676⟩,⟨Z3859,(R (R (R Z7625 u40 40) u104 104) u116 116),Z3859,Z3859⟩⟩,⟨⟨Z778,(R Z5152 u84 84),Z778,Z778⟩,⟨Z1833,(R (R Z5822 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6771,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4494,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5319 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2247,(R Z6162 u116 116),Z2247,Z2247⟩,⟨Z3428,(R (R Z6944 u80 80) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4729 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u76 Z1439 76),(R (R Z5477 u107 107) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2509 57),(R (R Z6342 u80 80) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3677,(R Z7294 u80 80),Z3677,Z3677⟩⟩,⟨⟨Z637,(R Z5060 u84 84),Z637,Z637⟩,⟨(R u65 Z1701 65),Z5696,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6644,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3918,(R (R (R Z7736 u28 28) u40 40) u104 104),Z3918,Z3918⟩⟩,⟨⟨(R u18 Z877 18),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨(R u38 Z1879 38),(R (R Z5852 u63 63) u127 127),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u121 Z3059 121),(R Z6816 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4587 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2288 76),Z6208,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3495,(R Z7051 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R Z461 u12 12),Z4931,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1530 126),(R (R Z5565 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u18 Z2570 18),Z6452,(R u18 Z2570 18),(R u18 Z2570 18)⟩,⟨Z3753,(R (R Z7378 u40 40) u104 104),Z3753,Z3753⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5082 u84 84) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1759 u102 102),Z5769,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R (R Z6684 u40 40) u104 104) u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨(R Z4108 u117 117),(R (R Z7777 u40 40) u104 104),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨Z942,(R Z5201 u90 90),Z942,Z942⟩,⟨(R u7 Z1995 7),(R Z5972 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6846 u28 28) u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4292 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),Z5210,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),Z5996,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3199 126),Z6853,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4596 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1205 u56 56),(R (R Z5378 u90 90) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2316 u46 46),Z6218,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3505,Z7061,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z477 76),(R Z4945 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u126 Z1546 126),(R (R Z5580 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2608 u82 82) u116 116),Z6466,(R (R Z2608 u82 82) u116 116),(R (R Z2608 u82 82) u116 116)⟩,⟨Z3762,(R (R Z7442 u80 80) u116 116),Z3762,Z3762⟩⟩,⟨⟨(R Z699 u80 80),(R Z5090 u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1764 u102 102),(R Z5775 u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2939 57),Z6708,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4120 u63 63) u127 127),(R (R Z7788 u40 40) u104 104),(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4364,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1044,(R (R Z5257 u63 63) u127 127),Z1044,Z1044⟩,⟨(R Z2157 u46 46),Z6066,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3337,(R Z6879 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4647 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),(R Z5398 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2393 126),(R Z6256 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3574,(R Z7150 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5020 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1601 u127 127),(R (R Z5631 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2660 u116 116),(R Z6536 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3820,(R Z7593 u28 28),Z3820,Z3820⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5123 u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1815 u107 107),(R (R Z5798 u107 107) u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2955 121),(R Z6746 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4168 u84 84),(R (R (R Z7846 u40 40) u104 104) u116 116),(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4453 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z1095 18),(R Z5299 u117 117),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2198,Z6124,Z2198,Z2198⟩,⟨Z3386,Z6923,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4692 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1378,(R Z5445 u107 107),Z1378,Z1378⟩,⟨Z2461,(R (R Z6310 u28 28) u80 80),Z2461,Z2461⟩,⟨Z3618,(R (R (R Z7252 u28 28) u40 40) u104 104),Z3618,Z3618⟩⟩,⟨⟨Z599,(R Z5043 u117 117),Z599,Z599⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5671 u63 63) u127 127),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2723,(R Z6594 u116 116),Z2723,Z2723⟩,⟨Z3864,(R Z7646 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R u18 (R u1 Z814 1) 18),(R (R Z5158 u84 84) u107 107),(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨Z1848,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1848,Z1848⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6781 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4206⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4555 u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1146 7),(R (R Z5331 u90 90) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2256,Z6182,Z2256,Z2256⟩,⟨Z3451,(R (R (R Z6996 u28 28) u40 40) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4905 u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,Z5489,Z1461,Z1461⟩,⟨(R u57 Z2524 57),(R Z6412 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3713,(R Z7303 u80 80),Z3713,Z3713⟩⟩,⟨⟨Z649,(R Z5068 u84 84),Z649,Z649⟩,⟨(R u38 Z1723 38),(R Z5754 u107 107),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6656 u40 40) u104 104),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨(R Z4060 u90 90),(R Z7742 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨(R u18 Z884 18),(R Z5185 u84 84),(R u18 Z884 18),(R u18 Z884 18)⟩,⟨(R Z1923 u117 117),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6822,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4332,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u18 Z971 18),Z5216,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R Z2024 u104 104),(R (R Z6012 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3207 126),Z6863,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u38 Z265 38),(R Z4614 u107 107),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1222,(R (R Z5383 u90 90) u107 107),Z1222,Z1222⟩,⟨Z2325,(R Z6226 u116 116),Z2325,Z2325⟩,⟨Z3524,(R Z7069 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1556,Z5591,Z1556,Z1556⟩,⟨Z2613,Z6478,Z2613,Z2613⟩,⟨Z3778,(R (R (R Z7469 u40 40) u80 80) u104 104),Z3778,Z3778⟩⟩,⟨⟨Z703,(R Z5096 u84 84),Z703,Z703⟩,⟨Z1771,(R (R Z5782 u63 63) u127 127),Z1771,Z1771⟩,⟨(R u57 Z2943 57),Z6715,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4132 u84 84),(R (R Z7808 u40 40) u104 104),(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4392,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1051,(R Z5278 u107 107),Z1051,Z1051⟩,⟨Z2164,(R (R Z6084 u40 40) u104 104),Z2164,Z2164⟩,⟨Z3352,(R Z6891 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z322 71),Z4666,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1352,(R Z5403 u90 90),Z1352,Z1352⟩,⟨Z2403,Z6264,Z2403,Z2403⟩,⟨Z3591,(R (R (R Z7165 u40 40) u104 104) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5025 u107 107) u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1605 u127 127),(R Z5639 u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2664 u116 116),(R Z6548 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3830,Z7612,Z3830,Z3830⟩⟩,⟨⟨(R u71 Z748 71),(R Z5132 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1820,(R (R Z5803 u107 107) u117 117),Z1820,Z1820⟩,⟨(R u121 Z2959 121),Z6757,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4474,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1123 u82 82),(R (R Z5306 u63 63) u127 127),(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨Z2210,Z6142,Z2210,Z2210⟩,⟨Z3413,Z6929,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4707 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1390,Z5466,Z1390,Z1390⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6324 u80 80),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3645,Z7261,Z3645,Z3645⟩⟩,⟨⟨Z620,(R (R Z5050 u63 63) u127 127),Z620,Z620⟩,⟨(R u1 Z1672 1),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,Z6620,Z2735,Z2735⟩,⟨Z3874,(R (R Z7668 u40 40) u104 104),Z3874,Z3874⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5841,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z3021 57),(R (R Z6791 u80 80) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4224⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4568,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1161 71),(R (R Z5348 u90 90) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2281 76),Z6192,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3458,(R Z7020 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z424 65),(R Z4914 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1485,(R (R Z5498 u63 63) u127 127),Z1485,Z1485⟩,⟨(R u121 Z2547 121),Z6428,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3722,(R Z7333 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z653,(R (R Z5073 u84 84) u90 90),Z653,Z653⟩,⟨Z1740,(R Z5759 u107 107),Z1740,Z1740⟩,⟨Z2837,(R Z6668 u116 116),Z2837,Z2837⟩,⟨Z4076,(R (R Z7746 u28 28) u116 116),Z4076,Z4076⟩⟩,⟨⟨Z919,(R Z5193 u90 90),Z919,Z919⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),(R Z5915 u28 28),(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨(R Z3120 u128 128),(R (R Z6834 u40 40) u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4341,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,(R Z5231 u117 117),Z980,Z980⟩,⟨(R u57 Z2095 57),Z6034,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,(R Z6867 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z294,(R (R (R Z4619 u63 63) u107 107) u127 127),Z294,Z294⟩,⟨(R Z1229 u84 84),(R (R Z5388 u90 90) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2345,(R Z6236 u80 80),Z2345,Z2345⟩,⟨Z3548,(R Z7075 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R Z515 u12 12),Z4971,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1574,(R Z5613 u117 117),Z1574,Z1574⟩,⟨Z2632,(R Z6488 u116 116),Z2632,Z2632⟩,⟨Z3786,(R (R Z7486 u80 80) u116 116),Z3786,Z3786⟩⟩,⟨⟨(R u7 Z710 7),(R Z5105 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,(R Z5789 u107 107),Z1788,Z1788⟩,⟨(R u57 Z2947 57),Z6724,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4144 u84 84),Z7822,(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4415,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1074 u117 117),Z5285,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2180,Z6104,Z2180,Z2180⟩,⟨Z3372,Z6897,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4671 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5411 u63 63) u90 90) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2431,Z6278,Z2431,Z2431⟩,⟨Z3596,(R Z7178 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u76 Z588 76),(R Z5032 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5646 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2670,(R Z6558 u28 28),Z2670,Z2670⟩,⟨Z3840,(R Z7616 u116 116),Z3840,Z3840⟩⟩,⟨⟨Z762,(R Z5149 u84 84),Z762,Z762⟩,⟨Z1827,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1827,Z1827⟩,⟨(R u121 Z2963 121),(R Z6762 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4487,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u82 82),(R Z5315 u90 90),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2243,(R (R Z6152 u40 40) u104 104),Z2243,Z2243⟩,⟨Z3424,(R Z6939 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u76 Z1426 76),(R Z5473 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z6334 u80 80),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3656,(R (R (R Z7285 u40 40) u104 104) u116 116),Z3656,Z3656⟩⟩,⟨⟨Z631,(R (R Z5057 u84 84) u90 90),Z631,Z631⟩,⟨(R u65 Z1695 65),Z5691,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2744,(R (R Z6636 u40 40) u104 104),Z2744,Z2744⟩,⟨Z3878,Z7698,Z3878,Z3878⟩⟩,⟨⟨(R u65 Z856 65),(R Z5172 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R (R Z5846 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u57 Z3034 57),Z6811,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4234⟩⟩,⟨⟨⟨Z194,Z4583,Z194,Z194⟩,⟨(R u71 Z1169 71),(R (R Z5354 u90 90) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2285,Z6200,Z2285,Z2285⟩,⟨Z3472,(R Z7032 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z450,(R (R (R Z4920 u63 63) u84 84) u127 127),Z450,Z450⟩,⟨Z1497,(R Z5547 u117 117),Z1497,Z1497⟩,⟨Z2563,Z6440,Z2563,Z2563⟩,⟨Z3738,(R Z7354 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1753,Z5766,Z1753,Z1753⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6678 u40 40) u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4095,(R (R (R Z7759 u28 28) u40 40) u104 104),Z4095,Z4095⟩⟩,⟨⟨Z938,(R Z5198 u90 90),Z938,Z938⟩,⟨(R u7 Z1990 7),Z5962,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6842 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4287 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4348,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R (R Z5246 u63 63) u127 127),Z989,Z989⟩,⟨(R u121 Z2128 121),(R Z6042 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,(R (R Z6874 u40 40) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z304 7),Z4632,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),(R (R Z5393 u90 90) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2380 126),Z6246,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3566,(R Z7105 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u76 Z520 76),Z4989,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1585,(R (R Z5621 u107 107) u117 117),Z1585,Z1585⟩,⟨Z2652,Z6512,Z2652,Z2652⟩,⟨Z3805,(R Z7578 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5111 u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1794,(R Z5794 u107 107),Z1794,Z1794⟩,⟨(R u121 Z2951 121),(R Z6733 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4160 u84 84),(R Z7830 u116 116),(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4420 u63 63) u127 127),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1079,Z5292,Z1079,Z1079⟩,⟨Z2187,(R Z6112 u80 80),Z2187,Z2187⟩,⟨Z3378,Z6919,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z331 71),Z4688,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1374,(R Z5422 u107 107),Z1374,Z1374⟩,⟨(R Z2451 u127 127),(R Z6298 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3613,Z7224,Z3613,Z3613⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5037,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1643,Z5665,Z1643,Z1643⟩,⟨Z2680,Z6580,Z2680,Z2680⟩,⟨Z3860,Z7627,Z3860,Z3860⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5153 u84 84) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1834,(R Z5824 u117 117),Z1834,Z1834⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6772,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4195⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4508,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5320 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2248,Z6170,Z2248,Z2248⟩,⟨Z3441,(R (R Z6966 u40 40) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4730 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5479 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2512 57),(R Z6348 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3707,(R Z7295 u80 80),Z3707,Z3707⟩⟩,⟨⟨Z641,(R Z5063 u84 84),Z641,Z641⟩,⟨(R u65 Z1703 65),(R (R Z5697 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2781 62),(R Z6646 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨(R Z3939 u107 107),(R Z7738 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨(R u18 Z878 18),(R (R Z5179 u84 84) u117 117),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z1888,(R (R Z5856 u63 63) u127 127),Z1888,Z1888⟩,⟨Z3071,Z6817,Z3071,Z3071⟩,(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4590 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5373 u90 90) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2289 u107 107),Z6210,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3498,Z7055,Z3498,Z3498⟩⟩,⟨⟨(R Z462 u12 12),(R Z4933 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1535 126),(R Z5568 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2572,(R Z6456 u28 28),Z2572,Z2572⟩,⟨Z3756,(R Z7393 u116 116),Z3756,Z3756⟩⟩,⟨⟨Z683,(R (R Z5083 u84 84) u90 90),Z683,Z683⟩,⟨(R Z1760 u102 102),(R Z5770 u117 117),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R Z6688 u40 40) u104 104),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨Z4115,Z7778,Z4115,Z4115⟩⟩,⟨⟨Z943,(R Z5202 u90 90),Z943,Z943⟩,⟨(R u7 Z1996 7),Z5980,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3181 62),Z6848,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4299 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z967 u84 84),Z5212,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2021 71),Z6004,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3204 126),(R (R Z6858 u40 40) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z247,(R Z4600 u107 107),Z247,Z247⟩,⟨(R Z1207 u56 56),(R Z5380 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2318 u46 46),Z6220,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3517,Z7062,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z479 76),(R Z4946 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1553,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1553,Z1553⟩,⟨(R (R Z2610 u82 82) u116 116),Z6468,(R (R Z2610 u82 82) u116 116),(R (R Z2610 u82 82) u116 116)⟩,⟨Z3763,(R (R (R (R Z7448 u28 28) u40 40) u80 80) u104 104),Z3763,Z3763⟩⟩,⟨⟨(R Z700 u80 80),(R Z5092 u84 84),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1765,Z5777,Z1765,Z1765⟩,⟨(R u57 Z2940 57),(R Z6712 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4123 u84 84),(R (R (R Z7789 u40 40) u104 104) u116 116),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4366 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,Z5271,Z1046,Z1046⟩,⟨(R Z2159 u46 46),Z6068,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3339,(R Z6881 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4648 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1280 121),(R (R Z5399 u90 90) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2396 u102 102),Z6258,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3575,(R (R Z7153 u40 40) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u76 Z575 76),(R Z5021 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1602 u127 127),(R Z5634 u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2661 u116 116),(R Z6538 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3823,(R Z7594 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1816 u107 107),(R Z5800 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2956 121),Z6752,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4170 u84 84),(R Z7849 u116 116),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4464,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,Z5301,Z1105,Z1105⟩,⟨Z2202,(R Z6130 u28 28),Z2202,Z2202⟩,⟨Z3388,Z6925,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z336 7),(R Z4696 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1384,Z5447,Z1384,Z1384⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z6312 u28 28) u80 80),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3619,(R Z7253 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z609,Z5045,Z609,Z609⟩,⟨Z1659,(R Z5673 u107 107),Z1659,Z1659⟩,⟨Z2726,(R Z6596 u116 116),Z2726,Z2726⟩,⟨Z3866,(R (R (R Z7647 u28 28) u40 40) u104 104),Z3866,Z3866⟩⟩,⟨⟨(R u18 (R u1 Z817 1) 18),(R (R Z5159 u84 84) u107 107),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨Z1853,(R (R Z5837 u63 63) u127 127),Z1853,Z1853⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6786 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4215⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4556 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1148 7),(R Z5333 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2259,Z6184,Z2259,Z2259⟩,⟨Z3452,(R Z6997 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z418 65),(R Z4906 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),(R Z5490 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2535 121),Z6416,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3715,Z7320,Z3715,Z3715⟩⟩,⟨⟨Z650,(R (R Z5069 u84 84) u117 117),Z650,Z650⟩,⟨(R u38 Z1724 38),(R Z5755 u107 107),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6660,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z4064,(R (R (R Z7743 u28 28) u40 40) u104 104),Z4064,Z4064⟩⟩,⟨⟨(R u18 Z885 18),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u18 Z885 18),(R u18 Z885 18)⟩,⟨(R u38 Z1930 38),(R (R Z5868 u63 63) u127 127),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z3107,Z6823,Z3107,Z3107⟩,(R Z4267 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4334 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u18 Z973 18),(R Z5218 u117 117),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2083,Z6020,Z2083,Z2083⟩,⟨(R u126 Z3208 126),(R (R Z6864 u40 40) u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4616 u107 107),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u120 Z1223 120),(R (R Z5384 u90 90) u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2330,(R Z6228 u116 116),Z2330,Z2330⟩,⟨Z3525,(R Z7070 u80 80),Z3525,Z3525⟩⟩,⟨⟨Z493,Z4959,Z493,Z493⟩,⟨Z1558,Z5596,Z1558,Z1558⟩,⟨Z2619,Z6480,Z2619,Z2619⟩,⟨Z3780,(R (R Z7472 u80 80) u116 116),Z3780,Z3780⟩⟩,⟨⟨(R Z704 u80 80),(R Z5097 u84 84),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1773,(R Z5784 u117 117),Z1773,Z1773⟩,⟨(R u57 Z2944 57),(R Z6716 u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4133 u84 84),(R (R Z7809 u40 40) u104 104),(R Z4133 u84 84),(R Z4133 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4397,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1054,(R Z5279 u107 107),Z1054,Z1054⟩,⟨Z2171,Z6086,Z2171,Z2171⟩,⟨Z3353,Z6892,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z324 71),Z4668,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1358,(R (R Z5404 u90 90) u117 117),Z1358,Z1358⟩,⟨Z2405,Z6268,Z2405,Z2405⟩,⟨Z3593,(R Z7168 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u76 Z582 76),(R Z5027 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1606,Z5641,Z1606,Z1606⟩,⟨Z2665,(R (R (R Z6550 u28 28) u40 40) u104 104),Z2665,Z2665⟩,⟨Z3833,(R (R Z7613 u40 40) u104 104),Z3833,Z3833⟩⟩,⟨⟨(R u71 Z749 71),(R Z5136 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1821,(R Z5805 u107 107),Z1821,Z1821⟩,⟨(R u121 Z2960 121),Z6758,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4478 u107 107),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1124 u82 82),(R Z5308 u117 117),(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨Z2212,Z6144,Z2212,Z2212⟩,⟨Z3415,(R Z6933 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4708 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1391,Z5468,Z1391,Z1391⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6328 u80 80),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3647,Z7262,Z3647,Z3647⟩⟩,⟨⟨Z621,(R Z5052 u117 117),Z621,Z621⟩,⟨(R u65 Z1689 65),(R (R Z5686 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2740,(R Z6622 u116 116),Z2740,Z2740⟩,⟨Z3875,(R Z7683 u116 116),Z3875,Z3875⟩⟩,⟨⟨(R u65 Z849 65),(R Z5165 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1868 u116 116),(R (R Z5842 u63 63) u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z3022 57),Z6806,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4227⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4570,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u71 Z1163 71),(R Z5350 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2282,(R Z6194 u28 28),Z2282,Z2282⟩,⟨Z3469,Z7024,Z3469,Z3469⟩⟩,⟨⟨Z436,(R Z4915 u84 84),Z436,Z436⟩,⟨Z1487,(R (R Z5502 u63 63) u127 127),Z1487,Z1487⟩,⟨(R u121 Z2548 121),(R (R Z6432 u40 40) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3733,Z7337,Z3733,Z3733⟩⟩,⟨⟨Z654,(R (R Z5074 u84 84) u90 90),Z654,Z654⟩,⟨Z1741,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1741,Z1741⟩,⟨(R (R Z2850 u56 56) u63 63),Z6672,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,⟨Z4084,(R (R (R Z7749 u28 28) u40 40) u104 104),Z4084,Z4084⟩⟩,⟨⟨Z924,(R Z5194 u90 90),Z924,Z924⟩,⟨(R (R u38 Z1949 38) u46 46),Z5930,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6837 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4342,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z982 18),Z5241,(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R u121 Z2115 121),Z6036,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,Z6868,Z3318,Z3318⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4620 u63 63) u107 107) u127 127),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1235,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1235,Z1235⟩,⟨Z2346,Z6242,Z2346,Z2346⟩,⟨Z3550,(R Z7076 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R Z517 u12 12),(R Z4975 u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1579 u63 63),Z5615,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2634,Z6490,Z2634,Z2634⟩,⟨Z3789,(R Z7568 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5106 u84 84) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1789,(R Z5790 u107 107),Z1789,Z1789⟩,⟨(R u57 Z2948 57),(R (R Z6726 u40 40) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4150 u84 84),(R (R Z7823 u40 40) u104 104),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4416,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1075 u117 117),(R Z5288 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2183,Z6106,Z2183,Z2183⟩,⟨Z3373,Z6900,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4672 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1365 u28 28),(R (R Z5413 u90 90) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6284,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3609,(R Z7195 u80 80),Z3609,Z3609⟩⟩,⟨⟨(R u76 Z592 76),Z5034,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2674,(R Z6560 u28 28),Z2674,Z2674⟩,⟨Z3854,(R Z7621 u116 116),Z3854,Z3854⟩⟩,⟨⟨Z768,(R Z5150 u84 84),Z768,Z768⟩,⟨Z1828,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1828,Z1828⟩,⟨(R u121 Z2964 121),(R Z6764 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4488,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u82 82),(R Z5317 u90 90),(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨Z2244,Z6158,Z2244,Z2244⟩,⟨Z3425,(R Z6940 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R (R Z4719 u63 63) u117 117) u127 127),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1427,(R Z5474 u107 107),Z1427,Z1427⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6336 u80 80),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3672,Z7287,Z3672,Z3672⟩⟩,⟨⟨Z632,(R Z5058 u84 84),Z632,Z632⟩,⟨(R u65 Z1698 65),(R (R Z5692 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2772,Z6638,Z2772,Z2772⟩,⟨Z3879,(R (R Z7713 u40 40) u104 104),Z3879,Z3879⟩⟩,⟨⟨(R u18 Z866 18),(R (R Z5174 u84 84) u117 117),(R u18 Z866 18),(R u18 Z866 18)⟩,⟨(R u38 Z1873 38),(R Z5848 u117 117),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u121 Z3046 121),Z6812,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4584,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5357 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2286 76),Z6202,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3489,(R Z7034 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z459,(R Z4921 u90 90),Z459,Z459⟩,⟨Z1498,(R (R Z5550 u63 63) u127 127),Z1498,Z1498⟩,⟨(R u18 Z2564 18),(R Z6444 u116 116),(R u18 Z2564 18),(R u18 Z2564 18)⟩,⟨Z3739,(R Z7359 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5080 u84 84) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1754,(R (R Z5767 u63 63) u127 127),Z1754,Z1754⟩,⟨(R u120 Z2908 120),(R (R Z6680 u40 40) u104 104),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z4100,(R (R (R (R Z7761 u28 28) u40 40) u104 104) u116 116),Z4100,Z4100⟩⟩,⟨⟨Z940,(R (R Z5199 u90 90) u107 107),Z940,Z940⟩,⟨(R u7 Z1992 7),Z5964,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R (R Z6843 u28 28) u40 40) u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4288 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4350,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z5249 u107 107),Z1023,Z1023⟩,⟨Z2136,(R Z6044 u80 80),Z2136,Z2136⟩,⟨Z3323,(R (R Z6875 u40 40) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z309 7),(R Z4636 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1274 121),(R Z5395 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2384 126),Z6248,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3569,(R (R (R Z7132 u28 28) u40 40) u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z522 76),Z4995,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1590,(R Z5623 u107 107),Z1590,Z1590⟩,⟨Z2655,(R (R Z6516 u40 40) u104 104),Z2655,Z2655⟩,⟨Z3806,(R Z7586 u116 116),Z3806,Z3806⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1797,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1797,Z1797⟩,⟨(R u121 Z2952 121),Z6740,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4162 u84 84),(R Z7838 u116 116),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4431,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z1082 18),(R Z5294 u117 117),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2188,Z6118,Z2188,Z2188⟩,⟨Z3382,Z6920,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4689 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1375,Z5423,Z1375,Z1375⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6300 u80 80),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3614,(R Z7225 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u76 Z596 76),(R Z5038 u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1654 u128 128),Z5667,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2681,(R (R Z6584 u40 40) u104 104),Z2681,Z2681⟩,⟨Z3861,(R Z7628 u116 116),Z3861,Z3861⟩⟩,⟨⟨(R Z780 u12 12),(R Z5155 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1838,(R (R Z5827 u63 63) u127 127),Z1838,Z1838⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6773,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4196⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4510 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5321 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2250,Z6172,Z2250,Z2250⟩,⟨Z3443,(R Z6969 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4731 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1447,Z1447⟩,⟨(R u57 Z2518 57),Z6404,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3708,(R Z7298 u80 80),Z3708,Z3708⟩⟩,⟨⟨Z644,(R (R Z5064 u84 84) u107 107),Z644,Z644⟩,⟨(R u65 Z1704 65),(R (R Z5701 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6648 u116 116),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨(R (R Z3971 u63 63) u127 127),(R (R Z7739 u28 28) u116 116),(R (R Z3971 u63 63) u127 127),(R (R Z3971 u63 63) u127 127)⟩⟩,⟨⟨(R u18 Z879 18),(R Z5181 u84 84),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5858 u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R Z3092 u64 64),Z6818,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4592 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R Z5374 u90 90),Z1182,Z1182⟩,⟨Z2295,Z6212,Z2295,Z2295⟩,⟨Z3500,Z7056,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z467 76),Z4935,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1536 126),(R (R Z5571 u63 63) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u18 Z2576 18),Z6460,(R u18 Z2576 18),(R u18 Z2576 18)⟩,⟨Z3758,(R Z7412 u80 80),Z3758,Z3758⟩⟩,⟨⟨Z685,(R (R Z5086 u84 84) u90 90),Z685,Z685⟩,⟨(R Z1761 u102 102),Z5772,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6694 u116 116),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,⟨Z4116,Z7779,Z4116,Z4116⟩⟩,⟨⟨Z958,(R (R Z5204 u90 90) u117 117),Z958,Z958⟩,⟨(R u7 Z1997 7),Z5984,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6849,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R (R Z4300 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4316,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u84 84),Z5214,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2022 71),Z6008,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3205 126),Z6860,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z261,(R Z4602 u107 107),Z261,Z261⟩,⟨(R u120 Z1212 120),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2319 u46 46),Z6222,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3519,Z7064,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4948 u90 90) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1554,(R (R Z5586 u63 63) u127 127),Z1554,Z1554⟩,⟨(R Z2611 u82 82),Z6472,(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3764,(R (R (R Z7456 u40 40) u80 80) u104 104),Z3764,Z3764⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5093 u84 84) u107 107),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1767,(R (R Z5778 u63 63) u127 127),Z1767,Z1767⟩,⟨(R u57 Z2941 57),Z6713,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4128 u84 84) u90 90),Z7791,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4368 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1047,(R Z5273 u117 117),Z1047,Z1047⟩,⟨(R Z2161 u46 46),Z6076,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3341,Z6888,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z320 71),Z4654,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5401 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2401,Z6260,Z2401,Z2401⟩,⟨Z3579,Z7155,Z3579,Z3579⟩⟩,⟨⟨(R u76 Z576 76),(R Z5022 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1603 u127 127),Z5636,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2662 u116 116),(R Z6539 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3824,(R (R Z7595 u28 28) u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u71 Z745 71),(R Z5128 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1817 u107 107),(R (R (R Z5801 u63 63) u107 107) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2957 121),Z6755,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4172 u84 84),(R Z7851 u116 116),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4466 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1116,(R (R Z5302 u63 63) u127 127),Z1116,Z1116⟩,⟨Z2207,Z6134,Z2207,Z2207⟩,⟨Z3390,Z6926,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z337 7),Z4704,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1388,(R (R Z5453 u63 63) u127 127),Z1388,Z1388⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6314 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3620,(R Z7254 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z615,(R (R Z5046 u63 63) u127 127),Z615,Z615⟩,⟨(R u1 Z1663 1),(R (R Z5676 u107 107) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2729,Z6600,Z2729,Z2729⟩,⟨Z3868,(R (R Z7650 u28 28) u116 116),Z3868,Z3868⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1859,Z5838,Z1859,Z1859⟩,⟨Z3018,(R (R (R Z6788 u40 40) u80 80) u104 104),Z3018,Z3018⟩,Z4216⟩⟩,⟨⟨⟨Z164,Z4560,Z164,Z164⟩,⟨(R u7 Z1149 7),(R (R Z5336 u90 90) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2279,Z6186,Z2279,Z2279⟩,⟨Z3454,(R Z7014 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z421 65),(R Z4911 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),Z5492,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2541 121),Z6420,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3716,(R Z7322 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z651,(R Z5071 u84 84),Z651,Z651⟩,⟨Z1726,(R Z5756 u107 107),Z1726,Z1726⟩,⟨(R u126 Z2816 126),Z6664,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4068,(R Z7744 u28 28),Z4068,Z4068⟩⟩,⟨⟨(R u18 Z887 18),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u38 Z1931 38),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z6824 u40 40) u104 104),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4336 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z974 18),(R (R Z5221 u63 63) u127 127),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u57 Z2086 57),Z6030,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3209 126),Z6865,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z268,(R (R (R Z4617 u63 63) u107 107) u127 127),Z268,Z268⟩,⟨(R u120 Z1224 120),(R (R Z5385 u90 90) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2342,Z6232,Z2342,Z2342⟩,⟨Z3545,(R (R Z7072 u28 28) u80 80),Z3545,Z3545⟩⟩,⟨⟨Z509,Z4964,Z509,Z509⟩,⟨Z1564,(R (R Z5597 u63 63) u127 127),Z1564,Z1564⟩,⟨Z2620,Z6484,Z2620,Z2620⟩,⟨Z3782,(R (R (R (R Z7481 u40 40) u80 80) u104 104) u116 116),Z3782,Z3782⟩⟩,⟨⟨Z705,(R (R Z5098 u84 84) u117 117),Z705,Z705⟩,⟨Z1779,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1779,Z1779⟩,⟨(R u57 Z2945 57),Z6719,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4139 u84 84),(R (R (R Z7810 u40 40) u104 104) u116 116),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨Z35,Z4400,Z35,Z35⟩,⟨(R Z1072 u117 117),(R (R Z5281 u107 107) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2173,Z6092,Z2173,Z2173⟩,⟨Z3355,Z6894,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4669 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1359,(R Z5406 u90 90),Z1359,Z1359⟩,⟨Z2423,Z6272,Z2423,Z2423⟩,⟨Z3594,(R Z7170 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1614,(R (R Z5642 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2668,(R (R (R Z6552 u28 28) u40 40) u104 104),Z2668,Z2668⟩,⟨Z3835,Z7614,Z3835,Z3835⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1822,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1822,Z1822⟩,⟨(R u121 Z2961 121),(R (R Z6759 u40 40) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4185 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z88,Z4484,Z88,Z88⟩,⟨(R Z1125 u82 82),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨Z2213,Z6148,Z2213,Z2213⟩,⟨Z3418,(R Z6934 u80 80),Z3418,Z3418⟩⟩,⟨⟨(R u71 Z361 71),(R Z4715 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1392,Z5471,Z1392,Z1392⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R (R Z6330 u40 40) u80 80) u104 104),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3649,(R (R Z7273 u40 40) u104 104),Z3649,Z3649⟩⟩,⟨⟨Z625,(R (R (R Z5053 u63 63) u117 117) u127 127),Z625,Z625⟩,⟨(R u65 Z1692 65),Z5688,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2741,Z6632,Z2741,Z2741⟩,⟨Z3876,(R (R (R Z7692 u28 28) u40 40) u104 104),Z3876,Z3876⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5168 u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5843 u117 117),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u57 Z3032 57),Z6807,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4228⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4572,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u71 Z1165 71),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2283 76),(R Z6196 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3470,(R (R Z7028 u40 40) u104 104),Z3470,Z3470⟩⟩,⟨⟨Z440,(R (R Z4917 u84 84) u117 117),Z440,Z440⟩,⟨Z1495,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1495,Z1495⟩,⟨Z2560,Z6434,Z2560,Z2560⟩,⟨Z3735,(R Z7341 u116 116),Z3735,Z3735⟩⟩,⟨⟨Z657,(R (R Z5075 u84 84) u90 90),Z657,Z657⟩,⟨Z1746,Z5761,Z1746,Z1746⟩,⟨(R u120 Z2857 120),(R (R Z6674 u40 40) u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R Z4088 u107 107),(R Z7751 u28 28),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩,⟨⟨Z926,(R Z5195 u90 90),Z926,Z926⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z5956,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨Z3124,(R Z6840 u28 28),Z3124,Z3124⟩,(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4343,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 Z983 18),(R Z5243 u117 117),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u121 Z2117 121),Z6038,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,(R (R Z6869 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z296 u102 102),Z4624,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u57 Z1239 57),(R Z5390 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2347,Z6244,Z2347,Z2347⟩,⟨Z3563,(R Z7078 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4978 u63 63) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1580,(R (R Z5616 u63 63) u127 127),Z1580,Z1580⟩,⟨Z2635,Z6492,Z2635,Z2635⟩,⟨Z3792,Z7572,Z3792,Z3792⟩⟩,⟨⟨(R u7 Z714 7),(R Z5108 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1790,(R Z5791 u107 107),Z1790,Z1790⟩,⟨(R u121 Z2949 121),Z6728,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4152 u84 84),(R (R (R Z7825 u40 40) u104 104) u116 116),(R Z4152 u84 84),(R Z4152 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4418 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z5290,Z1076,Z1076⟩,⟨Z2185,Z6108,Z2185,Z2185⟩,⟨Z3375,Z6901,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z329 71),(R Z4680 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1372,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1372,Z1372⟩,⟨(R Z2449 u107 107),(R Z6286 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3610,(R (R Z7200 u80 80) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5035 u63 63) u127 127),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1634,(R (R Z5652 u63 63) u127 127),Z1634,Z1634⟩,⟨Z2675,(R (R Z6562 u28 28) u116 116),Z2675,Z2675⟩,⟨Z3858,Z7622,Z3858,Z3858⟩⟩,⟨⟨Z774,(R Z5151 u84 84),Z774,Z774⟩,⟨Z1832,(R Z5819 u117 117),Z1832,Z1832⟩,⟨Z2965,Z6770,Z2965,Z2965⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4490,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5318 u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,Z6160,Z2245,Z2245⟩,⟨Z3427,(R Z6942 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z387,(R (R (R Z4720 u63 63) u117 117) u127 127),Z387,Z387⟩,⟨(R u76 Z1430 76),(R Z5475 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2507,(R Z6340 u80 80),Z2507,Z2507⟩,⟨Z3675,(R Z7290 u116 116),Z3675,Z3675⟩⟩,⟨⟨Z635,(R Z5059 u84 84),Z635,Z635⟩,⟨(R u65 Z1700 65),(R Z5694 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2777 62),Z6642,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3881,(R Z7734 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R u18 Z875 18),(R Z5176 u84 84),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R u38 Z1877 38),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u121 Z3048 121),(R (R Z6813 u40 40) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4247⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4586 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5358 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2287 76),Z6206,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3491,Z7037,Z3491,Z3491⟩⟩,⟨⟨Z460,(R Z4928 u107 107),Z460,Z460⟩,⟨Z1499,(R (R Z5555 u107 107) u117 117),Z1499,Z1499⟩,⟨(R u18 Z2567 18),Z6448,(R u18 Z2567 18),(R u18 Z2567 18)⟩,⟨Z3741,(R Z7375 u116 116),Z3741,Z3741⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5081 u84 84) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1758,Z5768,Z1758,Z1758⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R (R Z6682 u40 40) u104 104) u116 116),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,⟨Z4104,(R Z7763 u28 28),Z4104,Z4104⟩⟩,⟨⟨Z941,(R Z5200 u90 90),Z941,Z941⟩,⟨(R u7 Z1993 7),Z5968,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6844 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4352,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,Z5251,Z1032,Z1032⟩,⟨Z2145,Z6052,Z2145,Z2145⟩,⟨Z3326,(R (R (R Z6876 u40 40) u104 104) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z314 7),Z4644,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2386 126),Z6252,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3570,(R Z7134 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z525 76),Z5000,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1591,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1591,Z1591⟩,⟨Z2656,Z6520,Z2656,Z2656⟩,⟨Z3808,(R Z7588 u28 28),Z3808,Z3808⟩⟩,⟨⟨(R u7 Z722 7),(R Z5117 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1813 u107 107),(R Z5796 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2953 121),Z6741,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4166 u84 84),(R Z7842 u116 116),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4434 u107 107),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z1083 18),Z5296,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2194,Z6120,Z2194,Z2194⟩,⟨Z3384,Z6921,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4690 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1376,Z5424,Z1376,Z1376⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6302 u80 80),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3615,(R Z7228 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5041 u63 63) u127 127),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5668 u117 117),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2682,Z6586,Z2682,Z2682⟩,⟨Z3862,(R Z7630 u116 116),Z3862,Z3862⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5156 u63 63) u84 84) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1839 u40 40),(R (R Z5831 u63 63) u127 127),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6774 u40 40) u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4197⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4511 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5323 u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2253,(R Z6174 u80 80),Z2253,Z2253⟩,⟨Z3445,(R Z6972 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4732 u63 63) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1458,(R Z5484 u117 117),Z1458,Z1458⟩,⟨(R u57 Z2521 57),Z6408,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3710,(R Z7300 u80 80),Z3710,Z3710⟩⟩,⟨⟨Z646,(R Z5065 u84 84),Z646,Z646⟩,⟨Z1712,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1712,Z1712⟩,⟨(R u62 Z2790 62),Z6652,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R Z4052 u84 84),(R Z7740 u28 28),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨(R u18 Z881 18),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u18 Z881 18),(R u18 Z881 18)⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6820,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4594 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1193,(R Z5375 u90 90),Z1193,Z1193⟩,⟨Z2308,(R (R Z6214 u40 40) u104 104),Z2308,Z2308⟩,⟨Z3501,(R Z7058 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4936 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1541 126),(R Z5573 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2581,Z6462,Z2581,Z2581⟩,⟨Z3759,(R (R Z7421 u80 80) u116 116),Z3759,Z3759⟩⟩,⟨⟨Z686,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z686,Z686⟩,⟨Z1762,(R (R Z5773 u63 63) u127 127),Z1762,Z1762⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z6702 u116 116),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,⟨(R (R Z4118 u63 63) u127 127),(R Z7780 u116 116),(R (R Z4118 u63 63) u127 127),(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨Z961,(R Z5206 u90 90),Z961,Z961⟩,⟨(R u71 Z2016 71),Z5988,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3197 126),Z6850,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4307 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25846 ok25846)
