import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s21395 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116987273641639980) (lf 90117) (lf 90117)) (node (lf 1958065) (lf 138000521707546) (lf 1958065) (lf 1958065)) (node (lf 9224371956933029609626) (lf 8781415873493153955862) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227943)) (node (node (lf 95118293049477) (lf 112162668904506) (lf 95118293049477) (lf 95118293049477)) (node (lf 175926223028256) (lf 138001461411902) (lf 175926223028256) (lf 175926223028256)) (node (lf 9003074083391570215076) (lf 118759605190694) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473755)) (node (node (lf 102265051635858) (lf 1008926169741606996) (lf 102265051635858) (lf 102265051635858)) (node (lf 57729259987013) (lf 7674539163777948139528) (lf 57729259987013) (lf 57729259987013)) (lf 1007715) (lf 13690830855)) (node (node (lf 15235113123) (lf 1130525561388253192) (lf 15235113123) (lf 15235113123)) (node (lf 121509793800333) (lf 972858892767887372) (lf 121509793800333) (lf 121509793800333)) (lf 2105533) (lf 15033171992))) (node (node (node (lf 1409359877) (lf 1026926274868150324) (lf 1409359877) (lf 1409359877)) (node (lf 12550824099) (lf 134702523744288) (lf 12550824099) (lf 12550824099)) (node (lf 1835231) (lf 936849887898239002) (lf 1835231) (lf 1835231)) (lf 3359035)) (node (node (lf 1204243) (lf 112163071557696) (lf 1204243) (lf 1204243)) (node (lf 4765294659) (lf 138004682637422) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941383) (lf 118760410579012) (lf 135805726941383) (lf 135805726941383)) (lf 3457387)) (node (node (lf 121506840682651) (lf 125351439925334) (lf 121506840682651) (lf 121506840682651)) (node (lf 114912455614601) (lf 8781397851398063046664) (lf 114912455614601) (lf 114912455614601)) (lf 2056403) (lf 1026906483658555416)) (node (node (lf 125355869642884) (lf 1130514566540247052) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731143) (lf 891809492638416908) (lf 7449731143) (lf 7449731143)) (lf 3252619) (lf 85769020932124))) (node (node (node (lf 11074183301) (lf 5772050484) (lf 11074183301) (lf 11074183301)) (node (lf 1107989974287270038) (lf 1103489671851704356) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123709622460577) (lf 972886381901168672) (lf 123709622460577) (lf 123709622460577)) (lf 3195205)) (node (node (lf 29139004497941) (lf 1008916274136907848) (lf 29139004497941) (lf 29139004497941)) (node (lf 55530505183301) (lf 1130531062973005892) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258185) (lf 936859785516154954) (lf 7047258185) (lf 7047258185)) (lf 3506553)) (node (node (lf 2214846487) (lf 1035951066711900256) (lf 2214846487) (lf 2214846487)) (node (lf 8560262142083443769480) (lf 8560145008904202862600) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 2040055) (lf 426008)) (node (node (lf 10994736881380117200906) (lf 134702523645972) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5839167571) (lf 828753600833699860) (lf 5839167571) (lf 5839167571)) (lf 3211535) (lf 8412634117704157593628))) (node (node (node (lf 13422895236) (lf 125351439925300) (lf 13422895236) (lf 13422895236)) (node (lf 9224227823600260169882) (lf 1103509463195516966) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 972881984123027492) (lf 1876069) (lf 1876069)) (lf 3375437)) (node (node (lf 1237138) (lf 13690896460) (lf 1237138) (lf 1237138)) (node (lf 1026932878448541828) (lf 828739306377019400) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906480301) (lf 8191291225207982391364) (lf 15906480301) (lf 15906480301)) (lf 10469212171)) (node (node (lf 87046201075363972919820304) (lf 1130484879457419272) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535388921925) (lf 1071975467697684488) (lf 44535388921925) (lf 44535388921925)) (lf 9187586568371679461560) (lf 13690830872)) (node (node (lf 103915728511141) (lf 1130494776001740822) (lf 103915728511141) (lf 103915728511141)) (node (lf 12618104422856248672278) (lf 7674728321559367811092) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3522841) (lf 136349911810076)))) (node (node (node (node (lf 548883) (lf 123156845821996) (lf 548883) (lf 548883)) (node (lf 1564839) (lf 1130512368456482842) (lf 1564839) (lf 1564839)) (node (lf 14832853197) (lf 1044936278686892054) (lf 14832853197) (lf 14832853197)) (lf 3457321)) (node (node (lf 94568470126724) (lf 1008908577555529786) (lf 94568470126724) (lf 94568470126724)) (node (lf 106115691389089) (lf 138001998282822) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029942616103) (lf 7674728331454972461094) (lf 61029942616103) (lf 61029942616103)) (lf 3318163)) (node (node (lf 1286173) (lf 125351439925332) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 7674566185375712411656) (lf 57729259986953) (lf 57729259986953)) (lf 811059) (lf 14630469643)) (node (node (lf 55528894275619) (lf 1103463281961631756) (lf 55528894275619) (lf 55528894275619)) (node (lf 8707800064226900869260) (lf 7453160222693544607756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1941725) (lf 15435874328))) (node (node (node (lf 2483134469) (lf 918844280247222324) (lf 2483134469) (lf 2483134469)) (node (lf 1387172460461588500) (lf 1130517866417356832) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 193520556818464) (lf 792723705108398112) (lf 193520556818464) (lf 193520556818464)) (lf 3162431)) (node (node (lf 5570207763) (lf 8412724209487914467392) (lf 5570207763) (lf 5570207763)) (node (lf 13356277955) (lf 16443441336) (lf 13356277955) (lf 13356277955)) (node (lf 8781695141208057757862) (lf 130856380661870) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457393)) (node (node (lf 88521223348365) (lf 868438) (lf 88521223348365) (lf 88521223348365)) (node (lf 119311039013061) (lf 101166882029576) (lf 119311039013061) (lf 119311039013061)) (lf 1728691) (lf 10469212184)) (node (node (lf 1892519) (lf 1103464382010146836) (lf 1892519) (lf 1892519)) (node (lf 53331750395977) (lf 7674521155976508391444) (lf 53331750395977) (lf 53331750395977)) (lf 3514795) (lf 7527109337371195686940))) (node (node (node (lf 73735) (lf 7114227764) (lf 73735) (lf 73735)) (node (lf 16711688377) (lf 1130534359360454692) (lf 16711688377) (lf 16711688377)) (node (lf 9445746397716005191840) (lf 8781397866791225835556) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3211591)) (node (node (lf 46732801122309) (lf 13422461000) (lf 46732801122309) (lf 46732801122309)) (node (lf 97926090784102505085681668) (lf 1130525565549002822) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608659657) (lf 122060287705182) (lf 128108608659657) (lf 128108608659657)) (lf 3375485)) (node (node (lf 4228112411) (lf 1035953265735155812) (lf 4228112411) (lf 4228112411)) (node (lf 58829979607107) (lf 972885280778911752) (lf 58829979607107) (lf 58829979607107)) (lf 1693419988264583272) (lf 105558753935384)) (node (node (lf 102266125508770) (lf 1130507970007253012) (lf 102266125508770) (lf 102266125508770)) (node (lf 6107586627) (lf 101166882127892) (lf 6107586627) (lf 6107586627)) (lf 3326223) (lf 1035913683047972892))) (node (node (node (lf 221195) (lf 136347495776308) (lf 221195) (lf 221195)) (node (lf 12953559213) (lf 138001058709546) (lf 12953559213) (lf 12953559213)) (node (lf 107598678058756990325784612) (lf 8560226089090658467876) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3211601)) (node (node (lf 18143619751945) (lf 119860458373196) (lf 18143619751945) (lf 18143619751945)) (node (lf 56630687883331) (lf 5903624711100845686792) (lf 56630687883331) (lf 56630687883331)) (node (lf 1958118) (lf 972891882009526342) (lf 1958118) (lf 1958118)) (lf 94563637493771)) (node (node (lf 15033704604) (lf 1130496974085505032) (lf 15033704604) (lf 15033704604)) (node (lf 1495239061920104516) (lf 5682263784414951669772) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1007707) (lf 126450682986520)) (node (node (lf 130304007577741) (lf 134702523662358) (lf 130304007577741) (lf 130304007577741)) (node (lf 16644776136) (lf 8191291198819703324692) (lf 16644776136) (lf 16644776136)) (lf 3277083) (lf 1116987273641361452)))) (node (node (node (node (lf 1335429) (lf 1116987273641803820) (lf 1335429) (lf 1335429)) (node (lf 12886352044) (lf 1130525562596212762) (lf 12886352044) (lf 12886352044)) (node (lf 14832738461) (lf 6125039693076896153626) (lf 14832738461) (lf 14832738461)) (lf 3457325)) (node (node (lf 253969) (lf 125356808634426) (lf 253969) (lf 253969)) (node (lf 106115557105825) (lf 138002669371472) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029808136231) (lf 8781695105466144456742) (lf 61029808136231) (lf 61029808136231)) (lf 3375461)) (node (node (lf 18143888187405) (lf 136347495776340) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729796874249) (lf 828752500516749320) (lf 57729796874249) (lf 57729796874249)) (lf 2056437) (lf 868363)) (node (node (lf 55528894341157) (lf 1103472078054785036) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465227) (lf 7453178237092054122508) (lf 5436465227) (lf 5436465227)) (lf 17249018081) (lf 8412490002516081475612))) (node (node (node (lf 4630814725) (lf 109958276907060) (lf 4630814725) (lf 4630814725)) (node (lf 12819308711) (lf 1130534359092019232) (lf 12819308711) (lf 12819308711)) (node (lf 141302345490649) (lf 8781415878990712094752) (lf 141302345490649) (lf 141302345490649)) (lf 3350935)) (node (node (lf 12013707411) (lf 8486529200181396406336) (lf 12013707411) (lf 12013707411)) (node (lf 13624729795) (lf 134706147819630) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 118760410644548) (lf 1908841) (lf 1908841)) (lf 3359091)) (node (node (lf 103914386137229) (lf 125358956118106) (lf 103914386137229) (lf 103914386137229)) (node (lf 119310502109321) (lf 882806691161735176) (lf 119310502109321) (lf 119310502109321)) (lf 958549) (lf 11543085080)) (node (node (lf 7046733833) (lf 720657312494387220) (lf 7046733833) (lf 7046733833)) (node (lf 101553310987325458780586000) (lf 6125039689778361270292) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3260681) (lf 102265050841116))) (node (node (node (lf 1122313) (lf 125351037157428) (lf 1122313) (lf 1122313)) (node (lf 34638576050203) (lf 101166210785318) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 936845490522816548) (lf 7181475939) (lf 7181475939)) (lf 3342663)) (node (node (lf 85771907383428) (lf 119860189937736) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907840344261) (lf 1130525566220091472) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108541542600) (lf 1071984267011932264) (lf 128108541542600) (lf 128108541542600)) (lf 3473789)) (node (node (lf 6375858207) (lf 136354743648356) (lf 6375858207) (lf 6375858207)) (node (lf 99740291233317385788735498) (lf 972886380290555912) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 136905775456473) (lf 12885426200)) (node (node (lf 164929764409380) (lf 134704671129620) (lf 164929764409380) (lf 164929764409380)) (node (lf 119860928987282) (lf 882806691967041556) (lf 119860928987282) (lf 119860928987282)) (lf 3162391) (lf 8412724189696705167388))) (node (node (node (lf 42333143965709) (lf 7527172404258653405242) (lf 42333143965709) (lf 42333143965709)) (node (lf 1432179870104240158) (lf 1130514568553513002) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 125909316706469) (lf 936845490657034278) (lf 125909316706469) (lf 125909316706469)) (lf 3391829)) (node (node (lf 1269787) (lf 126457528238156) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768159698950) (lf 972858892499451912) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 202317522337872) (lf 1044953874765250640) (lf 202317522337872) (lf 202317522337872)) (lf 105557411659787)) (node (node (lf 1335331) (lf 138001058430984) (lf 1335331) (lf 1335331)) (node (lf 130306155323595) (lf 6272559594774731063308) (lf 130306155323595) (lf 130306155323595)) (lf 25502367860) (lf 123151745466392)) (node (node (lf 8707709976289488486564) (lf 138003206029334) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 50033349713947) (lf 6125039690877872898070) (lf 50033349713947) (lf 50033349713947)) (lf 3490077) (lf 9150422824656682041388)))) (node (node (node (node (lf 1597603) (lf 1008908577555300404) (lf 1597603) (lf 1597603)) (node (lf 3557187603) (lf 1130493677161185312) (lf 3557187603) (lf 3557187603)) (node (lf 12913148743045081579550) (lf 7674611231267590848538) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3424565)) (node (node (lf 5435957261) (lf 109964048269376) (lf 5435957261) (lf 5435957261)) (node (lf 9445602264933595545760) (lf 138003608895582) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407277777063) (lf 108864000622662) (lf 131407277777063) (lf 131407277777063)) (lf 3506533)) (node (node (lf 1279038238836817932) (lf 14630469718) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 128106595147973) (lf 792724803009429512) (lf 128106595147973) (lf 128106595147973)) (lf 2023651) (lf 864776894657298456)) (node (node (lf 125355869642914) (lf 138000521592844) (lf 125355869642914) (lf 125355869642914)) (node (lf 5302214727) (lf 828753600296828940) (lf 5302214727) (lf 5302214727)) (lf 3162371) (lf 981870486713958428))) (node (node (node (lf 13221568645) (lf 981896874993221684) (lf 13221568645) (lf 13221568645)) (node (lf 12819259543) (lf 134702523777060) (lf 12819259543) (lf 12819259543)) (node (lf 123709890961617) (lf 936849888300892192) (lf 123709890961617) (lf 123709890961617)) (lf 3506497)) (node (node (lf 14161207443) (lf 12885770304) (lf 14161207443) (lf 14161207443)) (node (lf 15235375299) (lf 1130517868430622782) (lf 15235375299) (lf 15235375299)) (node (lf 8121032805) (lf 118760544862278) (lf 8121032805) (lf 8121032805)) (lf 3408249)) (node (node (lf 8117414157133615939724) (lf 14630600794) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 128107132035209) (lf 118759604944904) (lf 128107132035209) (lf 128107132035209)) (lf 8121147495) (lf 125351036878872)) (node (node (lf 58826892337187) (lf 1130494775867523092) (lf 58826892337187) (lf 58826892337187)) (node (lf 14027423944) (lf 972865490374623252) (lf 14027423944) (lf 14027423944)) (lf 3244301) (lf 864776897476165660))) (node (node (node (lf 79791760533807327459983364) (lf 1117012562409111604) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816351084699) (lf 1130507971215212582) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369789635) (lf 891813892295540772) (lf 15369789635) (lf 15369789635)) (lf 3195211)) (node (node (lf 10470203524) (lf 13422641224) (lf 10470203524) (lf 10470203524)) (node (lf 1026932878649893058) (lf 1130534363252768862) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13355992209000575549514) (lf 7674755369545411149892) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 94560952975371)) (node (node (lf 53330676293661) (lf 138000118751274) (lf 53330676293661) (lf 53330676293661)) (node (lf 14631403723) (lf 8560199052099731406856) (lf 14631403723) (lf 14631403723)) (lf 136904835801273) (lf 13422362648)) (node (node (lf 97318390292621) (lf 1103469879702585366) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308434414017740820) (lf 118759605043220) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3293463) (lf 1026906484061798428))) (node (node (node (lf 81000833945388945089052676) (lf 900822187169611834) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1581247) (lf 1130534359763107882) (lf 1581247) (lf 1581247)) (node (lf 130307497435301) (lf 882806693175001126) (lf 130307497435301) (lf 130307497435301)) (lf 3539285)) (node (node (lf 85232590957989897410068490) (lf 123151745466452) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15436677319) (lf 7674521149379438624776) (lf 15436677319) (lf 15436677319)) (lf 1007735) (lf 12482723851)) (node (node (lf 11476967587) (lf 1130514566271811592) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323589) (lf 7231790286609372577804) (lf 130306155323589) (lf 130306155323589)) (lf 2056381) (lf 14630469656)) (node (node (lf 8707709976289488437388) (lf 1130491477735243802) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12765696388194831515674) (lf 828752501456273430) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244321) (lf 112161729380396))))) (node (node (node (node (node (lf 155653) (lf 8486484153190006341676) (lf 155653) (lf 155653)) (node (lf 1400999) (lf 138001058578458) (lf 1400999) (lf 1400999)) (node (lf 9224362949183415074970) (lf 882806692101259286) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260711)) (node (node (lf 112710479093893) (lf 1026922976333430842) (lf 112710479093893) (lf 112710479093893)) (node (lf 21475368992) (lf 134703329181764) (lf 21475368992) (lf 21475368992)) (node (lf 9003074085041038983332) (lf 999900283486847014) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490139)) (node (node (lf 119857237680274) (lf 14630469716) (lf 119857237680274) (lf 119857237680274)) (node (lf 40136939708425) (lf 8559982879317617229832) (lf 40136939708425) (lf 40136939708425)) (lf 1007699) (lf 13690830859)) (node (node (lf 8338730055520019054755) (lf 1103509461182251016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130305886822541) (lf 8559955859918876213260) (lf 130305886822541) (lf 130305886822541)) (lf 2007277) (lf 1035953265466703896))) (node (node (node (lf 2483101701) (lf 1035933474257109044) (lf 2483101701) (lf 2483101701)) (node (lf 12550824083) (lf 101165808181280) (lf 12550824083) (lf 12550824083)) (node (lf 1827034) (lf 7674728324857902694426) (lf 1827034) (lf 1827034)) (lf 3440955)) (node (node (lf 1543675923) (lf 12885590080) (lf 1543675923) (lf 1543675923)) (node (lf 5033730115) (lf 134703329247300) (lf 5033730115) (lf 5033730115)) (node (lf 131407143297191) (lf 1044942877501489220) (lf 131407143297191) (lf 131407143297191)) (lf 3285391)) (node (node (lf 86322065875085) (lf 1117018059967332438) (lf 86322065875085) (lf 86322065875085)) (node (lf 128107668906183) (lf 792727002032717832) (lf 128107668906183) (lf 128107668906183)) (lf 2056371) (lf 1035913683047514136)) (node (node (lf 1368103) (lf 1130517865075179532) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 936849886958714892) (lf 7449862223) (lf 7449862223)) (lf 3318163) (lf 1116978477548339228))) (node (node (node (lf 13221666949) (lf 119852807913524) (lf 13221666949) (lf 13221666949)) (node (lf 1107986675349635222) (lf 1103496268921569316) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 141302345441441) (lf 792724804888477732) (lf 141302345441441) (lf 141302345441441)) (lf 3227973)) (node (node (lf 46731190542357) (lf 1026930672914825288) (lf 46731190542357) (lf 46731190542357)) (node (lf 55531042054213) (lf 1130534361507938372) (lf 55531042054213) (lf 55531042054213)) (node (lf 991337) (lf 118761215950928) (lf 991337) (lf 991337)) (lf 3539321)) (node (node (lf 4228128799) (lf 126458870415456) (lf 4228128799) (lf 4228128799)) (node (lf 8560262142083443753096) (lf 7305793433487435923464) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2023655) (lf 102260219002904)) (node (node (lf 12550774955) (lf 101165002874900) (lf 12550774955) (lf 12550774955)) (node (lf 6107603027) (lf 7674593213570546450452) (lf 6107603027) (lf 6107603027)) (lf 3244303) (lf 112160655638556))) (node (node (node (lf 1638537) (lf 1117018059967332404) (lf 1638537) (lf 1638537)) (node (lf 12953559227) (lf 1130534359494672422) (lf 12953559227) (lf 12953559227)) (node (lf 57731139018789) (lf 7674728330355460833316) (lf 57731139018789) (lf 57731139018789)) (lf 3457357)) (node (node (lf 18143619768341) (lf 1026932871938097228) (lf 18143619768341) (lf 18143619768341)) (node (lf 1026932878649892996) (lf 7231754255613330292744) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 130307430383788) (lf 8560226106682844512324) (lf 130307430383788) (lf 130307430383788)) (lf 94561490010123)) (node (node (lf 87046201075363972919787536) (lf 1130488177992351752) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535388921869) (lf 8560289124092278980616) (lf 44535388921869) (lf 44535388921869)) (lf 9445854496202495295672) (lf 119852807913496)) (node (node (lf 97318390243469) (lf 1130496975025029142) (lf 97318390243469) (lf 97318390243469)) (node (lf 136904298930377) (lf 7674737328758622568468) (lf 136904298930377) (lf 136904298930377)) (lf 3162395) (lf 837764092583641132)))) (node (node (node (node (lf 548899) (lf 9150611975841031946284) (lf 548899) (lf 548899)) (node (lf 1958055) (lf 1130514567479771162) (lf 1958055) (lf 1958055)) (node (lf 14832853149) (lf 7453367393773962166294) (lf 14832853149) (lf 14832853149)) (lf 3195179)) (node (node (lf 112160656171140) (lf 8486484160886587736122) (lf 112160656171140) (lf 112160656171140)) (node (lf 106115691323553) (lf 134703731834954) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273252903) (lf 972885282792177702) (lf 57731273252903) (lf 57731273252903)) (lf 3375457)) (node (node (lf 18143888236565) (lf 1117018059967332436) (lf 18143888236565) (lf 18143888236565)) (node (lf 57729796874309) (lf 972865489569316872) (lf 57729796874309) (lf 57729796874309)) (lf 679987) (lf 15033171979)) (node (node (lf 3557138469) (lf 1130484879725854732) (lf 3557138469) (lf 3557138469)) (node (lf 8707854109071898132620) (lf 7674521151578461880332) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1941693) (lf 868376))) (node (node (node (lf 4630618117) (lf 109956800512052) (lf 4630618117) (lf 4630618117)) (node (lf 12819308723) (lf 134704671227936) (lf 12819308723) (lf 12819308723)) (node (lf 193520556703776) (lf 828752502127362080) (lf 193520556703776) (lf 193520556703776)) (lf 3244351)) (node (node (lf 1812127763) (lf 8486511185782886891584) (lf 1812127763) (lf 1812127763)) (node (lf 13624713411) (lf 14497022075) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 891820490707484740) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3482023)) (node (node (lf 121506840682645) (lf 16643981398) (lf 121506840682645) (lf 121506840682645)) (node (lf 128107132035269) (lf 936845488643768328) (lf 128107132035269) (lf 128107132035269)) (lf 9224480056518695862450) (lf 94561490010136)) (node (node (lf 2617548809) (lf 1130485979774369812) (lf 2617548809) (lf 2617548809)) (node (lf 5436448841) (lf 972859992816402452) (lf 5436448841) (lf 5436448841)) (lf 3178761) (lf 837755298235498524))) (node (node (node (lf 188423) (lf 136347495596084) (lf 188423) (lf 188423)) (node (lf 16644571321) (lf 1130496976098770982) (lf 16644571321) (lf 16644571321)) (node (lf 9445746397716005126304) (lf 792727003911766052) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3227975)) (node (node (lf 83417800140907063963435012) (lf 1026930672914841672) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97926681079912863791333380) (lf 1130534361642156102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915977) (lf 127557845844072) (lf 136904835915977) (lf 136904835915977)) (lf 3391869)) (node (node (lf 6375596059) (lf 9150621013826612281444) (lf 6375596059) (lf 6375596059)) (node (lf 99739700883462732043010058) (lf 8191237149027105013768) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 206716307161204) (lf 1026926274868150296)) (node (node (lf 1417261) (lf 1103489670777962516) (lf 1417261) (lf 1417261)) (node (lf 6107586579) (lf 936845489449074708) (lf 6107586579) (lf 6107586579)) (lf 3178773) (lf 85769021194268))) (node (node (node (lf 352267) (lf 868404) (lf 352267) (lf 352267)) (node (lf 12953559197) (lf 1130507971483648042) (lf 12953559197) (lf 12953559197)) (node (lf 13134604253569890156580) (lf 8781695104366632828964) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3244369)) (node (node (lf 1261025489527685140) (lf 123158993305676) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 98530627489893313900199942) (lf 792714907404632072) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449944145) (lf 8560226107782356140102) (lf 7449944145) (lf 7449944145)) (lf 1116987273641295879)) (node (node (lf 123158188531868) (lf 134701986676744) (lf 123158188531868) (lf 123158188531868)) (node (lf 1495239061920104460) (lf 5903624713299868942348) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1007675) (lf 7114227736)) (node (node (lf 103915460010125) (lf 1130507970141470742) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794139) (lf 8560226080294565445652) (lf 1794139) (lf 1794139)) (lf 3293467) (lf 11543150636)))) (node (node (node (node (lf 1597573) (lf 11543593004) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 1130531060154433562) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 828750302701420570) (lf 1826911) (lf 1826911)) (lf 3522861)) (node (node (lf 9961593097067841011718) (lf 126456320278586) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 106115288670369) (lf 16443441328) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608643271) (lf 891809494651682858) (lf 128108608643271) (lf 128108608643271)) (lf 3391845)) (node (node (lf 10477894764999764770828) (lf 868436) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12101532530700077006856) (lf 7674584199774221926408) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 2007267) (lf 16643981323)) (node (node (lf 125905692565667) (lf 1130494775330652172) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465223) (lf 8191048000041778364428) (lf 5436465223) (lf 5436465223)) (lf 17249018049) (lf 9150359765465805717532))) (node (node (node (lf 9463472261) (lf 13422362676) (lf 9463472261) (lf 9463472261)) (node (lf 12819308695) (lf 134701986906148) (lf 12819308695) (lf 12819308695)) (node (lf 123710025179297) (lf 101166882226208) (lf 123710025179297) (lf 123710025179297)) (lf 3408193)) (node (node (lf 14161191059) (lf 125357211287616) (lf 14161191059) (lf 14161191059)) (node (lf 14161600707) (lf 1130511271360757822) (lf 14161600707) (lf 14161600707)) (node (lf 7047274597) (lf 999906881764573252) (lf 7047274597) (lf 7047274597)) (lf 3424627)) (node (node (lf 6936696433977169445004) (lf 1035947768177016922) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 128106595131529) (lf 891813890416492552) (lf 128106595131529) (lf 128106595131529)) (lf 958517) (lf 5637570584)) (node (node (lf 162734700544036) (lf 1130491477332590612) (lf 162734700544036) (lf 162734700544036)) (node (lf 123709085556937) (lf 792721505279803412) (lf 123709085556937) (lf 123709085556937)) (lf 3326217) (lf 864776895999770652))) (node (node (node (lf 1677795333) (lf 136347495612468) (lf 1677795333) (lf 1677795333)) (node (lf 11585104751532957909018) (lf 134702523793446) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7181492323) (lf 118759068303396) (lf 7181492323) (lf 7181492323)) (lf 3408201)) (node (node (lf 10470203538) (lf 123158724870216) (lf 10470203538) (lf 10470203538)) (node (lf 112713432342661) (lf 1130534362313244752) (lf 112713432342661) (lf 112713432342661)) (node (lf 136355080093896) (lf 7674737355146901635140) (lf 136355080093896) (lf 136355080093896)) (lf 3506557)) (node (node (lf 1318945) (lf 15435907174) (lf 1318945) (lf 1318945)) (node (lf 120410282221763) (lf 8560181037701221892104) (lf 120410282221763) (lf 120410282221763)) (lf 141303956185305) (lf 918844280247222296)) (node (node (lf 164929764409356) (lf 118757188919316) (lf 164929764409356) (lf 164929764409356)) (node (lf 46734814781461) (lf 891813891221798932) (lf 46734814781461) (lf 46734814781461)) (lf 3211543) (lf 8486511165991677591580))) (node (node (node (lf 42333143932933) (lf 900822185693216826) (lf 42333143932933) (lf 42333143932933)) (node (lf 1432179870104240158) (lf 1130517867088445482) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 130307766132933) (lf 118759068319782) (lf 130307766132933) (lf 130307766132933)) (lf 3424597)) (node (node (lf 50031738724379) (lf 1117004865827848268) (lf 50031738724379) (lf 50031738724379)) (node (lf 13423403202) (lf 8559955857719852957704) (lf 13423403202) (lf 13423403202)) (node (lf 24696914000) (lf 8560289163674697580624) (lf 24696914000) (lf 24696914000)) (lf 425995)) (node (node (lf 3422855203) (lf 1130507969201946632) (lf 3422855203) (lf 3422855203)) (node (lf 114912724082829) (lf 792714907673067532) (lf 114912724082829) (lf 114912724082829)) (lf 2105595) (lf 125351037157400)) (node (node (lf 8707655931444491223180) (lf 1130525562327777302) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12765696389844703002698) (lf 828750302432985110) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3522845) (lf 8412580083304722071596)))) (node (node (node (node (lf 106663500726404) (lf 1035930175722176564) (lf 106663500726404) (lf 106663500726404)) (node (lf 1532083) (lf 1130494776672829472) (lf 1532083) (lf 1532083)) (node (lf 15034212570) (lf 936845489851727898) (lf 15034212570) (lf 15034212570)) (lf 3473717)) (node (node (lf 2214731785) (lf 8265060184905422045248) (lf 2214731785) (lf 2214731785)) (node (lf 9445602264933595480224) (lf 134705745100904) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135805324288199) (lf 114361558761552) (lf 135805324288199) (lf 135805324288199)) (lf 3539301)) (node (node (lf 88521223397525) (lf 1026943867054456918) (lf 88521223397525) (lf 88521223397525)) (node (lf 110514274869385) (lf 828753600028393480) (lf 110514274869385) (lf 110514274869385)) (lf 2023635) (lf 85767544340504)) (node (node (lf 1026915284114751620) (lf 134702523580428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 828755799320117260) (lf 6375989323) (lf 6375989323)) (lf 3187075) (lf 1008892084880834588))) (node (node (node (lf 10000375941) (lf 1026932871938015284) (lf 10000375941) (lf 10000375941)) (node (lf 16577454231) (lf 138001058660388) (lf 16577454231) (lf 16577454231)) (node (lf 123709890961569) (lf 118759605141536) (lf 123709890961569) (lf 123709890961569)) (lf 3522881)) (node (node (lf 12013756563) (lf 136352327729216) (lf 12013756563) (lf 12013756563)) (node (lf 1613893) (lf 1130525565012131902) (lf 1613893) (lf 1613893)) (node (lf 7047258185) (lf 999907981276201030) (lf 7047258185) (lf 7047258185)) (lf 3424633)) (node (node (lf 8117414155484147122316) (lf 136354072559706) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 128107668906121) (lf 999900281473581064) (lf 128107668906121) (lf 128107668906121)) (lf 8121147479) (lf 126450682724376)) (node (node (lf 58827831877675) (lf 1130496974890811412) (lf 58827831877675) (lf 58827831877675)) (node (lf 15034097868) (lf 792723704303091732) (lf 15034097868) (lf 15034097868)) (lf 3260685) (lf 105563585773596))) (node (node (node (lf 1122436) (lf 14630469684) (lf 1122436) (lf 1122436)) (node (lf 9224227824150620029098) (lf 1130514568285077542) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369789603) (lf 936849888569327652) (lf 15369789603) (lf 15369789603)) (lf 3244363)) (node (node (lf 10256524826167014998022) (lf 136352864600136) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 918844288368394372) (lf 1130534363923857512) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13355992207350703931434) (lf 972888583340376132) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 102258473893899)) (node (node (lf 53330676293657) (lf 16443113595) (lf 53330676293657) (lf 53330676293657)) (node (lf 119860459299010) (lf 972891877848776712) (lf 119860459299010) (lf 119860459299010)) (lf 9445854497302812360920) (lf 112155823800344)) (node (node (lf 95119232770189) (lf 1130491477466808342) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531287650685190164) (lf 999900282278887444) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3326231) (lf 9150611967044938924060))) (node (node (node (lf 81000834017446539126980612) (lf 109963645616186) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1564859) (lf 16443179184) (lf 1564859) (lf 1564859)) (node (lf 9003074085041039229124) (lf 891813892429758502) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3490135)) (node (node (lf 102814874558611) (lf 125351037157460) (lf 102814874558611) (lf 102814874558611)) (node (lf 15436669122) (lf 972859992011096072) (lf 15436669122) (lf 15436669122)) (lf 974947) (lf 105558753935371)) (node (node (lf 12013838499) (lf 1130517864806744072) (lf 12013838499) (lf 12013838499)) (node (lf 114912724033677) (lf 7305577262904345001996) (lf 114912724033677) (lf 114912724033677)) (lf 2105589) (lf 1026943867054456856)) (node (node (lf 1450155) (lf 1130493676758532122) (lf 1450155) (lf 1450155)) (node (lf 122610245001371) (lf 8560027923010472411158) (lf 122610245001371) (lf 122610245001371)) (lf 3277089) (lf 1116987273641623596))))) (node (node (node (node (node (lf 548869) (lf 9150566939844758159404) (lf 548869) (lf 548869)) (node (lf 1564843) (lf 1130507970409906202) (lf 1564843) (lf 1564843)) (node (lf 9224371956382669815962) (lf 936849887629803542) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3309863)) (node (node (lf 112711552835717) (lf 1116994970223018042) (lf 112711552835717) (lf 112711552835717)) (node (lf 106115691421857) (lf 138001864065092) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892455) (lf 1044936279760633894) (lf 1892455) (lf 1892455)) (lf 3539291)) (node (node (lf 119859250954395) (lf 1117015860944044116) (lf 119859250954395) (lf 119859250954395)) (node (lf 57729796874311) (lf 6051252706886319079432) (lf 57729796874311) (lf 57729796874311)) (lf 1007667) (lf 688139)) (node (node (lf 1351717) (lf 1130531058946473992) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132676) (lf 8781316788803793485836) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007261) (lf 125351439925272))) (node (node (node (lf 4630585349) (lf 1116998268757737524) (lf 4630585349) (lf 4630585349)) (node (lf 1387172460461703204) (lf 1130507970812559392) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1843297) (lf 8560172040397571784730) (lf 1843297) (lf 1843297)) (lf 3473723)) (node (node (lf 1812111379) (lf 12885606464) (lf 1812111379) (lf 1812111379)) (node (lf 5033746499) (lf 134704134553680) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394310) (lf 118761215885392) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408241)) (node (node (lf 103914386186389) (lf 15301640278) (lf 103914386186389) (lf 103914386186389)) (node (lf 119310502125705) (lf 972870987127537672) (lf 119310502125705) (lf 119310502125705)) (lf 1859795) (lf 85769020735512)) (node (node (lf 1324114368157466630) (lf 1130525561656688652) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1712209) (lf 8191264172823892541452) (lf 1712209) (lf 1712209)) (lf 3350935) (lf 10469408796))) (node (node (node (lf 13221798021) (lf 125351037141044) (lf 13221798021) (lf 13221798021)) (node (lf 1107989974287171734) (lf 134704671260708) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 141302345375905) (lf 828753601907441700) (lf 141302345375905) (lf 141302345375905)) (lf 3342661)) (node (node (lf 46732801155093) (lf 1035937872303784008) (lf 46732801155093) (lf 46732801155093)) (node (lf 46734143692805) (lf 1130514570432561222) (lf 46734143692805) (lf 46734143692805)) (node (lf 860233) (lf 999913478834339920) (lf 860233) (lf 860233)) (lf 3187075)) (node (node (lf 6375612447) (lf 15033253984) (lf 6375612447) (lf 6375612447)) (node (lf 1663051) (lf 7453367386077380771848) (lf 1663051) (lf 1663051)) (lf 2039929) (lf 1008908577555300376)) (node (node (lf 102815948431523) (lf 138001058529300) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107619411) (lf 8560036929110215540756) (lf 6107619411) (lf 6107619411)) (lf 3260687) (lf 981870486714220572))) (node (node (node (lf 13422895236) (lf 15301640244) (lf 13422895236) (lf 13422895236)) (node (lf 12685107373) (lf 134701986955306) (lf 12685107373) (lf 12685107373)) (node (lf 13134604255219359170628) (lf 8560199067492894195748) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3490125)) (node (node (lf 13745439023113) (lf 13690912844) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630279) (lf 7453115184498247565320) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 1071975471724216388) (lf 1957999) (lf 1957999)) (lf 837764092583575563)) (node (node (lf 123708011454621) (lf 1103472077786349576) (lf 123708011454621) (lf 123708011454621)) (node (lf 42336231399437) (lf 8781695088973470040072) (lf 42336231399437) (lf 42336231399437)) (lf 2056315) (lf 123151745450008)) (node (node (lf 130304007577765) (lf 134701986791446) (lf 130304007577765) (lf 130304007577765)) (node (lf 15034163400) (lf 7674755343157132083220) (lf 15034163400) (lf 15034163400)) (lf 3195163) (lf 864785690750517292)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125355869110316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1958079) (lf 1130517866014703642) (lf 1958079) (lf 1958079)) (node (lf 15101305037) (lf 7674728322658879438870) (lf 15101305037) (lf 15101305037)) (lf 3309867)) (node (node (lf 112161729912964) (lf 981886980462428218) (lf 112161729912964) (lf 112161729912964)) (node (lf 141300197744801) (lf 138002266718282) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029808365639) (lf 972891879862042662) (lf 61029808365639) (lf 61029808365639)) (lf 3490145)) (node (node (lf 18143888236557) (lf 15301640276) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120437257) (lf 8560009900915381501960) (lf 44535120437257) (lf 44535120437257)) (lf 111830139851395718072385586) (lf 15301640203)) (node (node (lf 6778363941) (lf 1130488178260787212) (lf 6778363941) (lf 6778363941)) (node (lf 8707854107422429315212) (lf 6272586616372495335436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1810621) (lf 16643981336))) (node (node (node (lf 2483200005) (lf 1026930672914726964) (lf 2483200005) (lf 2483200005)) (node (lf 12416606375) (lf 138003206111264) (lf 12416606375) (lf 12416606375)) (node (lf 123710025212121) (lf 8560027928508030550048) (lf 123710025212121) (lf 123710025212121)) (lf 3277119)) (node (node (lf 10134659219) (lf 1008911876761583680) (lf 10134659219) (lf 10134659219)) (node (lf 14161584323) (lf 122058139721822) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266164902) (lf 909834889216999492) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506545)) (node (node (lf 103914654638221) (lf 1008926170412744794) (lf 103914654638221) (lf 103914654638221)) (node (lf 114912455598217) (lf 118759068073992) (lf 114912455598217) (lf 114912455598217)) (lf 991349) (lf 864785690750451736)) (node (node (lf 7046750245) (lf 1130488178797658132) (lf 7046750245) (lf 7046750245)) (node (lf 6510223437) (lf 828747003763834900) (lf 6510223437) (lf 6510223437)) (lf 3211529) (lf 8043618171436002656284))) (node (node (node (lf 319495) (lf 688180) (lf 319495) (lf 319495)) (node (lf 1531963) (lf 134701986922534) (lf 1531963) (lf 1531963)) (node (lf 9445746396616225063072) (lf 101166882258980) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3260743)) (node (node (lf 83418980732527781374738436) (lf 13422477384) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 125907571876035) (lf 1130525565817438282) (lf 125907571876035) (lf 125907571876035)) (node (lf 136904835899593) (lf 130856380727406) (lf 136904835899593) (lf 136904835899593)) (lf 3416479)) (node (node (lf 4228112407) (lf 126459138850916) (lf 4228112407) (lf 4228112407)) (node (lf 99740291179273090748661770) (lf 8560172030501967134728) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 206716307144808) (lf 1035933474257109016)) (node (node (lf 24741897609229) (lf 1130514567077117972) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 118759068172308) (lf 14698569923) (lf 14698569923)) (lf 3195157) (lf 1116978477548601372))) (node (node (node (lf 614411) (lf 16643981364) (lf 614411) (lf 614411)) (node (lf 12684992669) (lf 1130511270018580522) (lf 12684992669) (lf 12684992669)) (node (lf 13134604255219358924836) (lf 828755801064947750) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3342673)) (node (node (lf 1261021641035644936) (lf 9150611993433217990732) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 98531217785703672605851654) (lf 828743704423596040) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 24696963176) (lf 8191291228506517274698) (lf 24696963176) (lf 24696963176)) (lf 11543085067)) (node (node (lf 15033958561) (lf 138000521560072) (lf 15033958561) (lf 15033958561)) (node (lf 1495237412451287052) (lf 6051198665889813790732) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2056411) (lf 136347495596056)) (node (node (lf 130303739076749) (lf 1130514567211335702) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232909905947) (lf 8781587009179482718228) (lf 52232909905947) (lf 52232909905947)) (lf 3326235) (lf 8043618180232095678508)))) (node (node (node (node (lf 1335443) (lf 136350985551916) (lf 1335443) (lf 1335443)) (node (lf 3959857203) (lf 1130534358689366042) (lf 3959857203) (lf 3959857203)) (node (lf 53332690034775) (lf 792723704705744922) (lf 53332690034775) (lf 53332690034775)) (lf 3375413)) (node (node (lf 1140957193) (lf 12483117114) (lf 1140957193) (lf 1140957193)) (node (lf 141300197695665) (lf 14496956539) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608643239) (lf 972885283060613162) (lf 128108608643239) (lf 128108608643239)) (lf 3424613)) (node (node (lf 1279039888305635348) (lf 16643981396) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 114912455614661) (lf 8560027915313891016712) (lf 114912455614661) (lf 114912455614661)) (lf 2007219) (lf 85765396856856)) (node (node (lf 125905692565637) (lf 1130496974353940492) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 828750301761896460) (lf 6376005711) (lf 6376005711)) (lf 17248821441) (lf 864776894657495068))) (node (node (node (lf 10000343173) (lf 112155823800372) (lf 10000343173) (lf 10000343173)) (node (lf 12416508055) (lf 96768030105636) (lf 12416508055) (lf 12416508055)) (node (lf 123710025113761) (lf 882806692772347936) (lf 123710025113761) (lf 123710025113761)) (lf 3440961)) (node (node (lf 10403111059) (lf 1035933474525855808) (lf 10403111059) (lf 10403111059)) (node (lf 15235342531) (lf 1130512370872401982) (lf 15235342531) (lf 15235342531)) (node (lf 7047274569) (lf 909835988728627270) (lf 7047274569) (lf 7047274569)) (lf 3506547)) (node (node (lf 8117288054694580748428) (lf 126458467762266) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 128107668971721) (lf 909828288926007304) (lf 128107668971721) (lf 128107668971721)) (lf 2040053) (lf 119852807651352)) (node (node (lf 162734700527624) (lf 1103472078591655956) (lf 162734700527624) (lf 162734700527624)) (node (lf 123159329734856) (lf 828750302298767380) (lf 123159329734856) (lf 123159329734856)) (lf 3178765) (lf 8412580074508629049372))) (node (node (node (lf 1677860873) (lf 704564) (lf 1677860873) (lf 1677860873)) (node (lf 11585104749883086422042) (lf 101166210834470) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6913024035) (lf 1044931881579905060) (lf 6913024035) (lf 6913024035)) (lf 3457353)) (node (node (lf 10000416900) (lf 9150611991234194735176) (lf 10000416900) (lf 10000416900)) (node (lf 125907571875973) (lf 130856380227694) (lf 125907571875973) (lf 125907571875973)) (node (lf 136355080077512) (lf 972886384317087812) (lf 136355080077512) (lf 136355080077512)) (lf 3539325)) (node (node (lf 35736342732825) (lf 136354877866086) (lf 35736342732825) (lf 35736342732825)) (node (lf 119860459299010) (lf 7674755336560062316552) (lf 119860459299010) (lf 119860459299010)) (lf 141303956185273) (lf 109956800512024)) (node (node (lf 164929764360204) (lf 1130534358286712852) (lf 164929764360204) (lf 164929764360204)) (node (lf 1531287650685304900) (lf 909828289731313684) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3227927) (lf 1008892085552283676))) (node (node (node (lf 42334217805837) (lf 8043681238323460374586) (lf 42334217805837) (lf 42334217805837)) (node (lf 174826577149982) (lf 138003206193194) (lf 174826577149982) (lf 174826577149982)) (node (lf 130307766132901) (lf 1044931881714122790) (lf 130307766132901) (lf 130307766132901)) (lf 3473749)) (node (node (lf 85231410240267290920763402) (lf 13691076684) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 126457260597442) (lf 828744803935240200) (lf 126457260597442) (lf 126457260597442)) (lf 958563) (lf 864793387331960843)) (node (node (lf 2886000675) (lf 1130511267736879112) (lf 2886000675) (lf 2886000675)) (node (lf 112713566560397) (lf 828743704692031500) (lf 112713566560397) (lf 112713566560397)) (lf 2056429) (lf 704536)) (node (node (lf 8707709976289488486540) (lf 1130531059885998102) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12765696389844703002650) (lf 7674566193072293806102) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3178785) (lf 109962706092076)))) (node (node (node (node (lf 1089541) (lf 1116994970222805044) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 1130496975696117792) (lf 1466531) (lf 1466531)) (node (lf 15034212570) (lf 882806692369694746) (lf 15034212570) (lf 15034212570)) (lf 3506485)) (node (node (lf 5435957257) (lf 8486421113790339317824) (lf 5435957257) (lf 5435957257)) (node (lf 9445602263833815416992) (lf 138004279984232) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108608413863) (lf 14497022128) (lf 128108608413863) (lf 128108608413863)) (lf 3359083)) (node (node (lf 88521223397517) (lf 123152416637014) (lf 88521223397517) (lf 88521223397517)) (node (lf 119311039013063) (lf 7674593206973476683784) (lf 119311039013063) (lf 119311039013063)) (lf 2023603) (lf 85767678558232)) (node (node (lf 125355399856260) (lf 1130507969470382092) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731147) (lf 7453250294686092181516) (lf 7449731147) (lf 7449731147)) (lf 3195139) (lf 1026906483658752028))) (node (node (node (lf 11074117765) (lf 1117004865827602484) (lf 11074117765) (lf 11074117765)) (node (lf 855785096216887446) (lf 1103486373316771876) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123709890896033) (lf 1044936279357980704) (lf 123709890896033) (lf 123709890896033)) (lf 3547567)) (node (node (lf 14161240211) (lf 918844280784126024) (lf 14161240211) (lf 14161240211)) (node (lf 46734143692867) (lf 1130531062570352702) (lf 46734143692867) (lf 46734143692867)) (node (lf 860261) (lf 1044943977549987910) (lf 860261) (lf 860261)) (lf 3449251)) (node (node (lf 8117414157133615890572) (lf 1026943867457142880) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7969930299079227113608) (lf 1044936277747367944) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7986798679) (lf 7113965592)) (node (node (lf 58827831861283) (lf 96766956363796) (lf 58827831861283) (lf 58827831861283)) (node (lf 15034097864) (lf 828752501322055700) (lf 15034097864) (lf 15034097864)) (lf 3326221) (lf 8486403079600620503068))) (node (node (node (lf 13422895236) (lf 1026943867054456884) (lf 13422895236) (lf 13422895236)) (node (lf 9224227824150620029082) (lf 1130517866820010022) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504007363) (lf 118759605174308) (lf 15504007363) (lf 15504007363)) (lf 3293515)) (node (node (lf 84023517438318590189256710) (lf 1008918473160163404) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8412634141899923931268) (lf 5460866824533992112136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676941) (lf 8560199085085080240196) (lf 15906676941) (lf 15906676941)) (lf 85765396856843)) (node (node (lf 87045020344130017658339344) (lf 16443179131) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14631395522) (lf 8191291192222633558024) (lf 14631395522) (lf 14631395522)) (lf 9445854497302812360888) (lf 1008918473160097816)) (node (node (lf 130303739125925) (lf 1103472078725873686) (lf 130303739125925) (lf 130303739125925)) (node (lf 65427317907527) (lf 1044936278552674324) (lf 65427317907527) (lf 65427317907527)) (lf 3408153) (lf 126454307012636))) (node (node (node (lf 81000834017453136398098442) (lf 8043699252721969889338) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1581121) (lf 16845832368) (lf 1581121) (lf 1581121)) (node (lf 9003074085041039229092) (lf 909828290939273254) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359067)) (node (node (lf 120407060603027) (lf 136347495612500) (lf 120407060603027) (lf 120407060603027)) (node (lf 1646665) (lf 828747002958528520) (lf 1646665) (lf 1646665)) (lf 974931) (lf 105558888153099)) (node (node (lf 15235063971) (lf 134704671031304) (lf 15235063971) (lf 15235063971)) (node (lf 121510062301325) (lf 7453151215494289850380) (lf 121510062301325) (lf 121510062301325)) (lf 2105581) (lf 1035951066443415576)) (node (node (lf 1450151) (lf 1130494776270176282) (lf 1450151) (lf 1450151)) (node (lf 9224371956933029675210) (lf 828753600967917590) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326241) (lf 11543412780))))) (node (node (node (node (node (lf 155655) (lf 8412724198492798189612) (lf 155655) (lf 155655)) (node (lf 1958059) (lf 1130511268944838682) (lf 1958059) (lf 1958059)) (node (lf 15101305051) (lf 118759605059606) (lf 15101305051) (lf 15101305051)) (lf 3408169)) (node (node (lf 112711552966797) (lf 12482936890) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115691389105) (lf 134703463399494) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616135) (lf 1071957877524906022) (lf 61029942616135) (lf 61029942616135)) (lf 3277151)) (node (node (lf 119859250946194) (lf 15033172052) (lf 119859250946194) (lf 119859250946194)) (node (lf 44535120453641) (lf 828750301493461000) (lf 44535120453641) (lf 44535120453641)) (lf 811091) (lf 704523)) (node (node (lf 29140078338083) (lf 1130534357481406472) (lf 29140078338083) (lf 29140078338083)) (node (lf 8117504253868195217548) (lf 7231799293808627335180) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007229) (lf 15301640216))) (node (node (node (lf 1409392645) (lf 12885426228) (lf 1409392645) (lf 1409392645)) (node (lf 1387172460461703188) (lf 1130511269347491872) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332689952801) (lf 8560226083593100328986) (lf 53332689952801) (lf 53332689952801)) (lf 3506491)) (node (node (lf 3422724115) (lf 119859653066816) (lf 3422724115) (lf 3422724115)) (node (lf 6644359235) (lf 138002669437008) (lf 6644359235) (lf 6644359235)) (node (lf 9076870068535266394278) (lf 1044949474571255888) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3441009)) (node (node (lf 103914386186381) (lf 15435874390) (lf 103914386186381) (lf 103914386186381)) (node (lf 128106595147913) (lf 8781415865796572561416) (lf 128106595147913) (lf 128106595147913)) (lf 1859763) (lf 1116978477548142616)) (node (node (lf 15503515811) (lf 1130534357749841932) (lf 15503515811) (lf 15503515811)) (node (lf 6510223439) (lf 828744804740546580) (lf 6510223439) (lf 6510223439)) (lf 3482023) (lf 7379535384781250838556))) (node (node (node (lf 7231862348606289805445) (lf 126450682986548) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1107989973884518550) (lf 1103509463061299236) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9445746397716005191888) (lf 7674593222366639472676) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3162439)) (node (node (lf 46732801187861) (lf 109958277005384) (lf 46732801187861) (lf 46732801187861)) (node (lf 55531042086981) (lf 1130517868967493702) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835916005) (lf 1044949475108126800) (lf 136904835916005) (lf 136904835916005)) (lf 3219847)) (node (node (lf 2080595991) (lf 136354475212896) (lf 2080595991) (lf 2080595991)) (node (lf 58829979623499) (lf 7674728314962298044424) (lf 58829979623499) (lf 58829979623499)) (lf 1693419988264583272) (lf 12482723864)) (node (node (lf 12550758563) (lf 1103486372243030036) (lf 12550758563) (lf 12550758563)) (node (lf 5839151123) (lf 972870987932844052) (lf 5839151123) (lf 5839151123)) (lf 3293455) (lf 1026906483659014172))) (node (node (node (lf 106507) (lf 15435874356) (lf 106507) (lf 106507)) (node (lf 12685107357) (lf 138000521838634) (lf 12685107357) (lf 12685107357)) (node (lf 13134604255219359170596) (lf 972891879727824932) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3178833)) (node (node (lf 18143619768329) (lf 9150566957436944203852) (lf 18143619768329) (lf 18143619768329)) (node (lf 56630687899719) (lf 7674476113383164837896) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449960551) (lf 8560289157077627813956) (lf 7449960551) (lf 7449960551)) (lf 864785690750451723)) (node (node (lf 12886220956) (lf 1130494775062216712) (lf 12886220956) (lf 12886220956)) (node (lf 44535388872717) (lf 5534689831825006821388) (lf 44535388872717) (lf 44535388872717)) (lf 1007723) (lf 125351037141016)) (node (node (lf 103915728511117) (lf 138000521674774) (lf 103915728511117) (lf 103915728511117)) (node (lf 16644833497) (lf 972891878654083092) (lf 16644833497) (lf 16644833497)) (lf 3244315) (lf 1008900880973856812)))) (node (node (node (node (lf 1204357) (lf 126455380754476) (lf 1204357) (lf 1204357)) (node (lf 12953460909) (lf 138003206062106) (lf 12953460909) (lf 12953460909)) (node (lf 15101304989) (lf 7674755344256643710998) (lf 15101304989) (lf 15101304989)) (lf 3391789)) (node (node (lf 918828892453707908) (lf 119859250413626) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 106115557171377) (lf 134704134488144) (lf 106115557171377) (lf 106115557171377)) (node (lf 65428391780423) (lf 8560226090190170095654) (lf 65428391780423) (lf 65428391780423)) (lf 3514795)) (node (node (lf 15944730714125) (lf 15435874388) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259970569) (lf 792723703497785352) (lf 57729259970569) (lf 57729259970569)) (lf 2023669) (lf 15435874315)) (node (node (lf 6778429477) (lf 1130491476795719692) (lf 6778429477) (lf 6778429477)) (node (lf 8707854109071898083468) (lf 828747003226963980) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9445858999802391134396) (lf 774704901304713244))) (node (node (node (lf 4630683653) (lf 1035937872303685684) (lf 4630683653) (lf 4630683653)) (node (lf 12416606359) (lf 1130531060557086752) (lf 12416606359) (lf 12416606359)) (node (lf 123710025179345) (lf 828753601639006240) (lf 123710025179345) (lf 123710025179345)) (lf 3309887)) (node (node (lf 10403094675) (lf 123158187999296) (lf 10403094675) (lf 10403094675)) (node (lf 15235326147) (lf 134705745166440) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 936856486981271620) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539313)) (node (node (lf 121506840682637) (lf 123159932829786) (lf 121506840682637) (lf 121506840682637)) (node (lf 128107668906181) (lf 1044931879700856840) (lf 128107668906181) (lf 128107668906181)) (lf 958565) (lf 1026915279751708696)) (node (node (lf 7046750217) (lf 1103469879568367636) (lf 7046750217) (lf 7046750217)) (node (lf 6510223433) (lf 6051252713483388846100) (lf 6510223433) (lf 6510223433)) (lf 3227913) (lf 9150422815860589019164))) (node (node (node (lf 581639) (lf 119852807929908) (lf 581639) (lf 581639)) (node (lf 34638576115739) (lf 138000521805862) (lf 34638576115739) (lf 34638576115739)) (node (lf 6913040483) (lf 891809494249029668) (lf 6913040483) (lf 6913040483)) (lf 3293511)) (node (node (lf 85771907383428) (lf 981894677043822664) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907840311491) (lf 1130534361910591562) (lf 125907840311491) (lf 125907840311491)) (node (lf 136355080093924) (lf 1044957171689521246) (lf 136355080093924) (lf 136355080093924)) (lf 3441021)) (node (node (lf 6375596055) (lf 15301689444) (lf 6375596055) (lf 6375596055)) (node (lf 99740291233317385855918090) (lf 7674737322161552801800) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 141303956300009) (lf 105560230330392)) (node (node (lf 1351104630041640972) (lf 1130517865612050452) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698569875) (lf 1044931880506163220) (lf 14698569875) (lf 14698569875)) (lf 3227925) (lf 10469670940))) (node (node (node (lf 1155085) (lf 8486367067296275890234) (lf 1155085) (lf 1155085)) (node (lf 1564735) (lf 1130512369530224682) (lf 1564735) (lf 1564735)) (node (lf 128108474425541) (lf 101166882275366) (lf 128108474425541) (lf 128108474425541)) (lf 3375445)) (node (node (lf 1261025489527668744) (lf 125358016593996) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 98531217821735768226848774) (lf 7674512142180183867400) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 24696963152) (lf 8560226109981379395658) (lf 24696963152) (lf 24696963152)) (lf 102258474123275)) (node (node (lf 123158188531868) (lf 134702523547656) (lf 123158188531868) (lf 123158188531868)) (node (lf 114912724082885) (lf 6124985642184786214924) (lf 114912724082885) (lf 114912724082885)) (lf 2056379) (lf 688152)) (node (node (lf 6936768500368374268044) (lf 134704671146006) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232909840411) (lf 6125012669280108625942) (lf 52232909840411) (lf 52232909840411)) (lf 3440925) (lf 8412553061706957799468)))) (node (node (node (node (lf 1597587) (lf 102260219002932) (lf 1597587) (lf 1597587)) (node (lf 3557187619) (lf 1103472079396962336) (lf 3557187619) (lf 3557187619)) (node (lf 12913153249393756454942) (lf 828753601236353050) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391797)) (node (node (lf 2214731789) (lf 136351925076026) (lf 2214731789) (lf 2214731789)) (node (lf 141300197630113) (lf 16846094512) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407277777095) (lf 107764488994884) (lf 131407277777095) (lf 131407277777095)) (lf 3457381)) (node (node (lf 1279039888305635340) (lf 1117012562409111638) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 119310502125765) (lf 8781388844198808289288) (lf 119310502125765) (lf 119310502125765)) (lf 2056439) (lf 837755296490422296)) (node (node (lf 94569074278532) (lf 134701986709516) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449747535) (lf 8560027917512914272268) (lf 7449747535) (lf 7449747535)) (lf 141303889002688) (lf 85767544537116))) (node (node (node (lf 11074084997) (lf 112155958018100) (lf 11074084997) (lf 11074084997)) (node (lf 16577405079) (lf 138000521789476) (lf 16577405079) (lf 16577405079)) (node (lf 141302345490593) (lf 891813892027105312) (lf 141302345490593) (lf 141302345490593)) (lf 3473729)) (node (node (lf 12013723795) (lf 126456722931776) (lf 12013723795) (lf 12013723795)) (node (lf 14161633475) (lf 1130514569895690302) (lf 14161633475) (lf 14161633475)) (node (lf 860263) (lf 936857586492899398) (lf 860263) (lf 860263)) (lf 3252619)) (node (node (lf 8117414157133615939732) (lf 1117012562409242714) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 119311039013001) (lf 936849886690279432) (lf 119311039013001) (lf 119311039013001)) (lf 2007269) (lf 123151745187864)) (node (node (lf 1400875) (lf 1130493676355878932) (lf 1400875) (lf 1400875)) (node (lf 123159329734856) (lf 7674566191972782178324) (lf 123159329734856) (lf 123159329734856)) (lf 3195149) (lf 8486367050803601473564))) (node (node (node (lf 4899151881) (lf 119853881704500) (lf 4899151881) (lf 4899151881)) (node (lf 105015911211163) (lf 138001058676774) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504023779) (lf 882806693040783396) (lf 15504023779) (lf 15504023779)) (lf 3162443)) (node (node (lf 85771907383428) (lf 126457259802696) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907840311429) (lf 138004682965102) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 8560181070686570725444) (lf 61030076604459) (lf 61030076604459)) (lf 3383707)) (node (node (lf 53328528777241) (lf 16643981418) (lf 53328528777241) (lf 53328528777241)) (node (lf 13691871426) (lf 972888579313844232) (lf 13691871426) (lf 13691871426)) (lf 141303956054201) (lf 1026930672914726936)) (node (node (lf 97318390292645) (lf 1130488178931875862) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531287650685304852) (lf 936849887495585812) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3277079) (lf 123155772080156))) (node (node (node (lf 80999653353768227677749252) (lf 8486403096093294919738) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953575611) (lf 1130525563669954602) (lf 12953575611) (lf 12953575611)) (node (lf 128108474179749) (lf 855785095410728998) (lf 128108474179749) (lf 128108474179749)) (lf 3490133)) (node (node (lf 85232590831888008332066826) (lf 136353133035596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 126457260597442) (lf 7305586267904576503816) (lf 126457260597442) (lf 126457260597442)) (lf 958547) (lf 102260219002891)) (node (node (lf 11208532131) (lf 1130512367248523272) (lf 11208532131) (lf 11208532131)) (node (lf 130305886871693) (lf 7010429357724455305228) (lf 130305886871693) (lf 130305886871693)) (lf 2056413) (lf 119853881704472)) (node (node (lf 8707709974640019669132) (lf 1130534358420930582) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12765696389844702937114) (lf 972865490508840982) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3211553) (lf 9150503889449974857772)))) (node (node (node (node (lf 872488965) (lf 12482723892) (lf 872488965) (lf 872488965)) (node (lf 1466515) (lf 138000521756704) (lf 1466515) (lf 1466515)) (node (lf 15034212570) (lf 891813891624452122) (lf 15034212570) (lf 15034212570)) (lf 3522869)) (node (node (lf 5436088337) (lf 9150503900445091135552) (lf 5436088337) (lf 5436088337)) (node (lf 1597507) (lf 134706147754094) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 127555698294888) (lf 131407143526599) (lf 131407143526599)) (lf 3441003)) (node (node (lf 103914654638235) (lf 15033172054) (lf 103914654638235) (lf 103914654638235)) (node (lf 128107132035271) (lf 972868788104249352) (lf 128107132035271) (lf 128107132035271)) (lf 2056419) (lf 981870486713761816)) (node (node (lf 1026915284114751620) (lf 1130512367516958732) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989319) (lf 972870987395973132) (lf 6375989319) (lf 6375989319)) (lf 3227907) (lf 1035913683047710748))) (node (node (node (lf 13221601413) (lf 13690830900) (lf 13221601413) (lf 13221601413)) (node (lf 1107989974287270054) (lf 1130507971080994852) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 141302345441489) (lf 1071957877122252832) (lf 141302345441489) (lf 141302345441489)) (lf 3178821)) (node (node (lf 1220629) (lf 112163608428616) (lf 1220629) (lf 1220629)) (node (lf 46734412161093) (lf 1130534361105285182) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121032805) (lf 1071965575314260038) (lf 8121032805) (lf 8121032805)) (lf 3473785)) (node (node (lf 2214846491) (lf 125359358771296) (lf 2214846491) (lf 2214846491)) (node (lf 8560226109437932765320) (lf 1071957875511640072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16712130791) (lf 136347495333912)) (node (node (lf 10994736873683535806474) (lf 138000521658388) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1728595) (lf 8560027921910960783380) (lf 1728595) (lf 1728595)) (lf 3162383) (lf 109961632350236))) (node (node (node (lf 13422895236) (lf 15033172020) (lf 13422895236) (lf 13422895236)) (node (lf 9224218816401005428890) (lf 1130525563401519142) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15504007331) (lf 1044936279626416164) (lf 15504007331) (lf 15504007331)) (lf 3342667)) (node (node (lf 10256777027746147745798) (lf 1117004865827668044) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1026930679425286276) (lf 792710509358055432) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676909) (lf 972891881875308612) (lf 15906676909) (lf 15906676909)) (lf 864776894657298443)) (node (node (lf 87046200935750735069642768) (lf 1103463281693196296) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1679437) (lf 8560226073697495678984) (lf 1679437) (lf 1679437)) (lf 9445854497302812229816) (lf 1026932871938015256)) (node (node (lf 130303739125901) (lf 1130493676490096662) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232641372183) (lf 7453367392674450538516) (lf 52232641372183) (lf 52232641372183)) (lf 3424537) (lf 10469851164))) (node (node (node (lf 81000834017453136196747268) (lf 8412634134196832010298) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 21475369022) (lf 134702926528574) (lf 21475369022) (lf 21475369022)) (node (lf 9003056068993060733092) (lf 936849888703545382) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440987)) (node (node (lf 120409073885339) (lf 704596) (lf 120409073885339) (lf 120409073885339)) (node (lf 44535120453701) (lf 7231817306008113594376) (lf 44535120453701) (lf 44535120453701)) (lf 974899) (lf 12885426187)) (node (node (lf 12013887651) (lf 138003205914632) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323533) (lf 7674512144379207122956) (lf 130306155323533) (lf 130306155323533)) (lf 2105565) (lf 123152416636952)) (node (node (lf 1564849) (lf 1130496975293464602) (lf 1564849) (lf 1564849)) (node (lf 9224371956933029675162) (lf 972870988067061782) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211559) (lf 1026915279752052780))))))
set_option maxRecDepth 524288 in
private def p21395 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x370c4df80e513ce06842db8a008f530d9c3d445b7814a09bc2b7824b04fa16dc4cc8dbb1b6609c406180c1102d16de0a480a500d209bc2b7810f04e236cc0bc81c90396081c03b8aa10b6e35d46dc4271829201a41384dc384de370a321c6b70c8537160fd8a4a9437286c0ff8a4e9437286c6e1ca0f1b51370614d824a9b7f094413a46518c6219426dec0ad01a9286e52b8545143509c613880f50bd718bc34485ea9b0b36140494a1b937203a450d8db5149d36ee01e81db02f2065a6dcc6c71b6f17040494d5b84a2024c6ad80f49b6b0a4c12545cd8042012404d810b00b217340654db394ce09445404db18ade075c0e449b381ca26ca6cec0411b39369e024809500ee01646c6c5af0b71284e1e2841507e926ae0d08d8c8f4307f412346bf897e1e8450989aa836706cc30486be942706842bc85230a2e15d46b08d5d1425280e69980af02791e8625f81a11406369c4ef89ab0ada15bc082811b0f4226da6d3c4bf1b4e36840cb4da78ada15bc00781069427091c10181fd03e9280e25f8185135635844fa886b0316204a4fac5790aea276e0fc89d783f607da365c6cd0d9615c24d9c0e913b526ae25f878b034215b42b789b301d2039c4eb89aa936706842b6856f13b603944d989d7815e041a434c0e71b6227d225fca01097e26b46b789631406369c50185230a2e284c4eb8241052621a44fc4a13897e26b4507c0ad01c1280e50781ff1b1a280c2918517047e27f40d78a131b6315641254a03846a280a6c6c1ff03fa36a269ec66d0c6216f2434c0e70f151f6615482f28f97010406a478583c6363225fc86b140612fc3c28962897f12fc125878b01ca275c50782350ab227f40d78a128f4303943c547858f961cf62e4805a897f280c12487a112c61e14434873d097e34f450947858f42258c50180bf0f0a030439e89fb031e1f645004d3d941e212619d80628fb315e42bb8293026e016c69e87d88e7b1e8439e89628f0b1e844b187850e7a27ea3c2c18f0f0a34f402d473d8e7a016a3d0ca030f1603a44fc829314011cf605f85790aee00f409d87cb0e7a212406187a08f9736c406080c50f9536c63b580c70e4915262a48daf8ae21ae436686ca9b5b186c304c6ab0c1127c64f88a2d01ce25fa2d4c5a90ced218618f83b8897f144428f8575096212fc23e88608d771af435d45c78b8e024a338c6cd0ce136ae2998215044d36a62918517048d369e1438a029b4b08541124da38ade07246d0c0151a6517362e686c70b59367e4ff84d7141526064c089629b3b05dc0cb4d9b9b3636744c5810b13193676088810d1359366e4d989f9021e263a6c8c533042a36426ccc56d14e2348c53746018d6e18026cbc0e501b536562fc85af8d6e16ba6c9c04b01b5297e2b683df0846297a6c8c2250d82094a310c6d70c412b1e220816c933f15b46918359133e0dcc5634d4b884629da562ca5b09222b1252ec6c70b6d264e52e8605132534062b689fd141612446918a088d6314342b88d010d611a46233850d1a961a426c7c4e71271363601e80889b1717fc6c4c6c70c15361e0b2829c9b0b16fc36285b49b0700cc0444d818ade224a02ec05d0b9315e42bb8033006a04ea2d2c651012616942e445a18b4235fe2e180929afb024c17685c31af71adc32546058ada18126bcc56d084535de6b08a1e9aeb15b41ce83a11ae72a346918a889ae3348c5644339806e0ce26b7c03500b535b635b85d49ad7175435b85c29ad301a403589fe9a8304a46a045d18d8a17426a1c0931a8616aa2f4c6a30bd1359e1188a7c9acb063c48d4d63828e036a6b0c11d1aa9357e36385e49abb07fc2bc8575040a07d2323c6c50c8d166e1c9804f0296024c2df85c30b361684333864b076210541754d5b8bca356636385c09aaf17d40af4d558ade15b40824d538ba21b142d54d518bee353e36385cc9a9b07fc5504d4b8dae1ac2302c37306b1168e2d186049a9300cc02d4d478c0a024c2d185c6834315bc2b68d448333066400881a09a8b02d40834d438d8a16fa6a0c03b011134fe2b6839f07362b2c6918ace8d5313b42d3c5a70d5134f62ba851f0a2200dc01c84809a77004c00c8196865b00e419646c98d9215c2699c56f0ada041a360cd330c4116a62d486c0822b03cc08a46178d9a185a69cc53107820f5a69bc5410a6a164c124855e9a6b05ec00d419b82f200f40cd4d338dae185230cc22702fb15c40be86188a9714b42a546738d7a19ca337c66f0cfb1b5c33e46b382ca113233fc50d0cfe1af43594d318bde34be35e86189a0f147c2898d069a5b09ac2c74d2b8a620f041ea4d29801e005c16d4d2784ba081412f4d2585620d52691c2b106b9348606780150339097e2b7825e8c531b143144d1f84d2163a68ec6a30bad126e249849b0a55346e297846d0ae21a540bec6bd0d9d05ee0bd817d0a55346619b805c9a2f14fc2b04d1586620172689c0ad01a13446206838e86730ce402f456387c6158a222c43507790cce199805e887b111421e858e930325e41f789809a1f0aa417a4d0d886a107a196c32d00b9342e2b8827f0d961b343194d09882209b42c74d0784d63416208858e9a0715c433e8d018dae1b22349c6cd0d2533fe2b48cfd83a233ee2b886110d561b4267cc40d0b1d33de2b4834707f133d62b48415078a0fca2a3c52d0a8d) (ReplayFast.packedGroup 6 0x35e41d2807d00d201242b682e911260bbc55d8a59156a052c6918ab704020fb404985c10d8e179432c82dd131d224e2b683950722277a177c2e900fa15b42b78201133a0bbc20cc88f04a23712177c56d00d20524024809300fa15bc17784191b36171435186870b821b1c32c814900fa01a4449441985fa0a7c17942ef8ada01f42b782ef1b3615b42e086c70cb201f403488d103f6366453a834b062e0d8453642ef8b821b1c2f285bf0d8a16ac0a4807d00d20124002800900b203e407b81ab04a204244d9841905dd26762b6851f0a2e2b2c2578d8f1269264e4db8a6a931f0d444acc1fb14d50b762b68d23156e01f403485770aea0a7c00482a301ee2acc0d781ab02122af451f831908ee01143c2838b05b9224e2db841707520d2c43ac1fb1b3116de0fd8a7688330a4c0b342ef874a15dc2b68573089616dc0ab892e85d301f42b6851f0a2e0b9410084af05d229643d383ec85d30804183839300fa01a4024856d0292024c2e185c50d6e1a8c325868705de0ba41ae801703f6038420c42e98b861adc32585c10d8e196428b82e50a3e12bc1c9807d00d20ba46dc8875158a12441a88dc490eb170c35b864b072601f428b82e50a3e12bc1748db90b821b1c32c830700d215b42b78acf14c6093c1a5848b04a22b5c1b08adb10ea0cbc56142e98ada0ba449a42ef85ca0bac177829f054a166c5628ace8f5312bc3d3c491126918b610683ec8b43024c6b580dc8b3715b41ae43498ada0d74155841f06b209441008a910c0a34341d985790aee03c409c856f150a266450f83030691159618683b0854f06bc4f5407d9af201f2127ca790406298c0d5898e80fb2b4403e8565054e093c2cd8aba849f1684034814904a2093a2d0c095013a2692127c56d1a462b6456483a1049d0a9e03e82a714ed1596568807d15b22b3454c81ff157607ec2b2459b83fe2a622b2cd5914ed0a9e0fd8a9880fb01f456882a71b921e9c0fe82a780fa370c56885650b36025404e899d03fe0a9a2cdcad11b8601f42b283ed0ada0d74155829f1a4618340a580690092024c2e186b70c96166c0ff8a890b421244527459b95a20fb40248d3f14b21ea455945658ada145c691851f095e18340a58069009215bc128862d0126025404e899f13e2224c2488992849f012450c407d80fa093c10281fb15010fb66a68abe849f01f453581ff14cd01f603e820303fa299a03ecdc30ada0d7400c856f049e07ec0e4807d013a0a9e6e08605152101f60e58ad10a2e15b46e18d230a3e12bc1ae82ab06b218340a5856f15420a9c30283ed00d2012404985bf0d8a16d42b6835906be03cc03e8998854f15dc2ba856f071e021c2b282a6849f370c2b6835d053e0d641af8ad1149229e42cd824f012a36d22b2c0f307db2254273889287bb007c03d42a78fbe139c3ee424f95a21834034814b0092024c2e186b70c9616fc36285b50a2e15b46e18d230a3e12bc1f685650ade29244ac8a4b0922224c079824f054e36d400f8a3b00f10a9e02483071b720bbc15383dc9b870fbc6e38ad107de370c5388dc984a218340a5806900923724049856f00aa1d1a6e4c2510c5b052c3164dc387de370a6e3cab703fe2a326e1c1fb15192b46568820115312b4e1c88049054a2b4a6dcc04915a70c1c1764ad195a208041f7814b00d215b45698d2306b218141b7835d053e3704274848515121686024839f0b4236e26e0c095133136e6024864b05da0c0c5424ad384022a32568c20107de15b45468d2306b20d741af829f15222a242cdc069013a0c1c2cd4ab988820ef24d2c9a50c0a2b424f8c9a70c0a2b4a4cecabb157226741f789f09b6b29dc4ca8a7307de1814538400b80160d426d8c5c50d461a1c2e086c70cb229bc6cc8a1d14ee0d2c1af8417084a109c5398a75063a0eda6cdc251111d35c62b68a1d14ee105c0ab87789ab309440e0c56f038134fe2b68ab51576348c1f78ab6949336641f78a76883315b42b7888f04a2278c53b83df083128ee1af8358945f039406e4a2d8092039c06e43dd87ba1ac2513c6bf144b367c50a435189ae0d4250dc5af0cd51e9e6b38a80869304343d341c189ae2252005c2510012002c07c834903812866049862d8b8a1a8c316827493f7348c56649f98b7e024a4f8c605156d27ae54e84971511277e6b88acc902f205c0d589fa939315b453883ef12691ea624887a8936f135c49c49b394d2205c51d49ad863a0ef2067c041019d263e53c8817149121a60248025061e01623d4c30305d918361d18d3e8b6f287440b8a18846708cc53e85230a2e15160ff823e851300340498d590b3909c6344860c8467286c2a285790ae60a241388a1f01ce279c1198dc084e315142618a1b051206ac13885b7147e286411987a88b6f16dc07487a9046626dc4e447a981ce01444f889eb050e21a22dbca25050e092a138c5450986286c14481ab00ae15e42bb85750ade09c405f80e9136628b45178a190342205c09b89f9143a1e14128898f1b361e9c1978335144e0e3c3d48a2884e3151412585b70a8a286c144827d102e09bc2bc85770a46145c12381a113be26dc4d6813704a21e140708d9b014209c24efca0f137526de0208dbc902f05e46d845b78a8a286c14481ab136e28640738a0f13bd0a260d5805300aa36d451b85b715020a2412545b78092)) (q (ReplayFast.packedGroup 6 0x2a3225fc20b00b9111e02e8203054e299a20cc1770339070612881c115410a9e0fe805d854e017450042a7854e017454043ed806e017a153c05d07da106415343f187e21ac220cc00b0ade25b41a48417002200cc4fa81c8882f002c02d896c854f15bc1538db311290fb6103805d151a01741f68417083209442b68d0d001615e42ba856f12da2a641f7834903e228dc3f681cd133200cc68c8a968833002c4b4873d02d2110453a44178ada108c20b40938b8a024a20bc05d064235242bc85770272299c128856d0ade287c4cc8a99021a0fbc3d643ed80ba0c846bc8d490aee15d41c58a6704a22664548856d0ade0d8c43e83ef15310d2601b805a8643002c4b6405d83f60172127cd8500f5017602e8201053e35e42db405d8a46145c123805d04020a7c07c824e853f289425f424f801615b42b7897312f2261c12884d7111a35e44c040f981c2003c02d405d9ad2002c2b6896914e2292c026820114f20e7407c805d0126093c005896913fe15dc2b98a77053e016c03185c906420c94223816880bb15b42e286a30d0e352c005896914e229e41ce89ff07de0a7c20b842502d229d4192805c849f34341278a72853f147c28b8a6f095e0d244e440f994e2080453c839d14960134005896913fe35a450e829f0126025c07c42dd8066017a14fc56d0846171435186870b821b1c2f28a79073a292c53b83ef1ae203dc16e80091b61019601c8064849f026407ccd491329002e005856d0ade0d3c14f400b80161afc12780f9040a0834153429f853e093e0ff80f9849e2a0412780f90ada15bc14f834f820e068600b835c81f303e40d08203049e002c35f82a7951a299c26b8aa08343093c1a8829e81f3082c1278a4f049e03e40d0856d0ade041c00b824f15120a9c17d41a18016263c4fe40f984160d3c07c824f07da081c0d08a8c81f3002c2b6842301f10fb604d8d771b810686152839900da15b42b78107015e02840d08049012617042e186c70d6e16742ea8a6707da27844dc8a5f145d0fb62b6856f020e02bc050804902ea003401089be869f093c14fc00b1401093e00586bf0ada15bc100824f140a0fb40838017053e135c1ae8ab6853f2564127c1fd001615b42b7824f053e348c1ae8a09002e041a14fc24f040215b4272842303f615b42b78107015e02840d0800b0d7e012407c829f069e366452d89ed139a05d407280db0bae1a8c30184e703490d3e2b6856f020e02bc05081a100161afc024806d073a135c4dd89e301ca036c2eb86a30b8a024c04d8095143a35844ca429f801603e42b6856f020e02bc05081a1009229e456c841900d618342eb86a30b8a0d3c049424f8ada108c28b82010a3e0b94257800b009215b407c85bf068a0d7400b829f055634cc5038a151a020c0c1d082ed0e1e192c35b85c3012602541278605131916fe28b82010a4616fc305434f813602541a7460b83f6002c51345bf8342091a272c00b0d7e28544fe88171b3d106602489f71b2e27521a8c1a11b510d3e5188d61134d0d2653c84911495093e005809b012a027451489a31ac22832119c6470b5503e60a6815113e60684508407d809201b42d28ad280ab1abc31e863b0505002e03e800b0ada01543bc400b849e002c1a880f90016093c1a8824f150210640058233069e0e6c2df4233801608cc1278399073e2a341a48a988833002c127889306a335d4550400b8466093c03e856d1522002c3d48aa11ace293c1a88a89069e081453384d7035e2a7418f88cf00ae1dda1a8cd67149e2a842bc856d0a3e145c2ba856f05ca1244257893311160d440db84d703762a34401860503e903e613784e50c59002e119824f152201f403480491502052407c8aa1012617042e286c70d46179430586590d0e21d4544834f0832080c0058a6688332a04550814900fa35e454c8417084a15b449c851f0a2e0ef4273831f094e24d2119c41904650d3e2b68d7284671e9c12787a90466359c6a68a8900d20124527834f0126052c2dfcd7915310d3e2e086c70cb20d3c1a8c20514cd0d3e2b68d23151a01f403484d706a20d3c15181af07562a1454e8319119d08ce12787a700fa15b45408a89111e348c1018a8d1af22a640a480690092024c2e286a30d0e170436386590b7e1b142d587a900fa105c1d783ad04660d2a4c7c2a709d11e9e127807d0ada147c28b82e50f5221d46b38d4d095e1e9c527487590ea080c03e824f111d21d612787a900fa0b9428b851f095e15b452787a715411ea610680f98ada1ea444980690092093c04985c10d8e17940db807d1b6603e405080ab10e9224e127820714cd223e2b6856f1b66223a43ac0e113cd093e0fe824e8f53108c2dbc14902962aea20cc3931af2224a127c1ff049e01f42b6820107da106455a8d23156e07ec4c9441987da296416ec56d0a3e145c17287a8849f01f42b6824f084615b4100860d15b20e841ce89fb1339093e6bc807d0ada15bc20c814900d2012416e82010126171435186870b821b1c32c85bf0d8a16ac03e856d0ade093c6cd82e50b6e21d40a4820100fa105c21281fb14e6263c17e83bc931f109403e806904660d2c1af83ba846715b446880490a3e145c14f800505f6016425384cb046624ea127c07d0ada147c28b84af133a1e9c03e856d0ade366c12742ef8c920ba6363865885bb) (q (ReplayFast.packedGroup 6 0x2a1254ec26d09c2021c0fa4a99859a0b5400d417d8a6605f254bcb1b18f20c0c63d4a9198da31f426b8c868d4f1a3c3534a8d8a7e2a262c9855c950b132423d4a8195022e2c1b08b8695030d8c1b28c0c94f328742144a778cee0f5253ac0d5027529ce208838a94df2ed45d6810d16e929b634b861a82fb05f43584a6b88a2119a533c4bd08cd298e1a383f294bf0f5c52dc22714b3187c33c4a4f8d521ad2525c6b50d2e1192524c6b50b4e13ba51fc2150c310f7600f80591b1a0f722d4c5a907ad26e64dc859e947727841ea4a379aa6364a0bfc17f030214aa518c08d04da022a449c2a9112528be036839b0cad28b664a81fb194128a6228834c8f5b01143d64a2786c60d845bc496992d20baa512c01f06c601e250fc3ef0695287634686ce817702ec08345a18096168250cc0450035117622e8a138a8614aa508c48109ba137c0474a0d8742121c1764a0784de06dc12d4a0583d20232500cd2f0c6927ee13b821b04b527e62088087027927de26184bd10c527ce25b84ec93e3113c2334691889e1a4206cc5930b1d034e06c800f01a527b629886b493d70ac417a42e38a661ad216cc2d900260b8a4f3c6b50b4e13ca4f1c03f06ea0aac16d49e18cee1b3a4efc0ff0275275635a869d09b12736292847d08f6011415682da8c47188c6978daa9393059414c49bf881603fc1ff49bb88b6006a4dcc67307ad26de0ad842a9367116c22c801a934f09942c749a5818e04624d1c69d0d69152e2b884f90a95267e36482150c4209524cec6630d01266610a8254932b01b4035898e932736bc2a5436b875a0daa08bc06900ce056408b498f88a213624c6c3c307f1261e0078196930b1024201498185520c5c179497f807e022a4bdc35906ba0aac6884979808206724bbca5d0c9101de013804b012e01dc06d89758ba216d203bc11100ed25ce29b819c92e3103c09e496d804a0c0c1768969846601624b3c0330115258e05a810092c313841c6433380720cca4acc0af0236040203dc09900560d9c03d41058202041405e83fc894300ec06a428b851605b224fc33700c5106e1f5841a846f127c250852a845f08bc11b82b5856a0acc295493380d6356a14bc44107690a4614b82910b1d07ce0f481f2919f0c9402f489386320bd2447c47709a91b3602086cd0ac50a3e147858e911b007c186836700b2222e6c6807890fb17446ab40f584a2052407a487585420baa40bc04505b5200e070801705e51fb60af807914ba17da3d6c2af05bd1ea62e785b88f4f005406a477786ce01e2368c019033907b623b86d083d707b40f5858e8e7b188436446d78cae355a36ac2a905f51b4e15082ec83e70dfc04641ef83e6162c0f746d185520c6416f467b85a21374683847a8a1b19ec28646cd802a035a35fc5d10d7d1b1e13881be855f0abc156852a8d8b00f40f68383011911d62c7847503da0662122c0e70d7d08f611e851d0489093e033824e80fb0e6403e4565813a15922e6c0a50b991af60338da68d6f010469046ab8ade349a06dc14101b51a8e0a08a2c8d430e4c6dc43dd80ce0f7234ac56b1b21158e020819689b714d42b140598092016226cc56709b511ae2b384d887ef15a41fb43f38ad20fca234c52f08d10d36297846a81eb01a407a407b80ce01ea03fc06700fd06fe03581be81ef01a407b42ed809e0bb203bc06700ed0bc6036834c85d7013c17541a5809e0bc2026c04d0349037602580dc81bf012c06f434b80da0d2a03cc06700f1089e2998226845314cc11443db8a620f6a1ecc53107b10f5e29883d6844b14cc11243f98ad20fe21fac56907e909562b5825484a715ac129454d8a5a15321eac53107a911b6297846c88cb14bc23244678a5e119a2efc6bd0bbd1a3e35e86948c1f1b34307400d8d6e00322e7c6b70b9d195e36289f88b331b142cc463d8d8a195a31dc63d0c75187e31e861e8c2718f430945f38c7a17ca2f0c63d0bc11a36347868c8d071a3c341467b8d1e19ea33bc68f0ced199634786648be31a3c2f8469d8d561a82331c6ab0cc5195635586548d2f1aac34b466d8dae1a72318c6310cd9191631886448bf71a8c2fd459d8d8e1672320c6c70c8115c636a85708d9f1b4c2b846b58da215c22cfc6cf0ae1143635a850c801b167c006459d8b3a00322ccc59900191afe055804b1ac5171609f85c48d6314cc6d246af8ad2284a344c5351a2d11f629b847c84bb15bc12e455b8a6a156a1ffc56d07fd10062b68400880715b420143fd8ada0ff223dc53708f5120e29b848288ff14dc23f44818a6e12022aec5350ab9158629a85608abf14d42af42618ade098212dc56f04b510162b68404854f0d14153468785620bca32fc0391a29196600589868c97002c4bf462f801625ea316c00b12f1184600589768c1b002c4ba460b801625a2302c00b12cd180e00589608bcb002c4b145e3801625ca2ebc00b1309175626e858e8b8b01a4052810b01e9163630d81358d561842099c1350b1a04ca2e1c4e103e1170627083848b7f11040b745b7825200ec06c44e5886605a225fc4330841111e344862e86a318c432f42a783fe01720e0c6c50bc501760e0805d0ada15bc083800f082d036e05180e301b507060fe81c0853f002c4b841c186a201760e0805d0406082c14f41c1838201740fe8a808383111c15384bf0382) (ReplayFast.packedGroup 6 0x36d26c8c3c1147533d6111801507a233d213bc22104b5060626e8e471b220b4416b82cf04c627ec07d820304ee150c11184d30301391e2cb8e389b2313746c88e469c93038411e4e479c72165c20884dd1c86020c4fd81c70445364600c801308b2364242bc5690ace215a6cfc52d1b3d3916110825c8447099c110801b01f61aaa110c2210446006a30cc5330c3124de0b681368d8715a42b389368a971b0c2a54e4386ba0e326a8c0cd1aa2057a720c6c90cfa33da71fc2ab06ad33d629b856f0442116c295427784ee086c67a4e3d8316089271dc2f3095537d626e8df49c7314dc26e8acc9c6f09bc7144e3582f6065a714c5410436099c714428184de054c1404e338ad224e2718c1d1026a18dc13f4e2f817e054c09b4e178ad2385a716c6cb1a4138ae258847e94eb102c6da8a749c53097412d80fb040633d2713c53b1c050fce1e283f28a9314b42a44e25843609ec12d4e238a6a15bc10d85410a5533d6070824691fb33d447e4e218d9e1a0c67a88fe9c3f0f1447e4abb957629de53b86989c3b14c43654e1b818a0f5a70cc2c714752b362b78acc9c2f0f0c51d4e1581861d024c7c1b7131d296e52d83da9c27086c4fd82770a820924101823e9377120c23e82d71375384653682289b6b099c20480ff1b6a0ffc294820504b9383e2a182428c6b061423e45df8c6a177c0774e0d87ca156a51dc5311475382e29886cf0cee2b6a703ca5b15b5369633c85e101dd1cde0ac81550e6d199616385310d9e167c6bb86650d1e0db40e68da49b6b102c1338db495970adc5654d739ae615c253ace071b86371413380ff14e9098e131821b1c1309dc12e4e07802e0d5a702c61d0c3e19dc2b8850307b1380e29989929c0327841ed445d8ade086c22e4dff85620d5a4d3c56f134d1dee0ac81550ef5373e6e787b48e4b056439240d984d203626fec0f1133137ee00b801301a937e629a85910b1d370629d892493ab092c51c42b985720d72340c56b0a6628fa27bc6770d3113d64ea84f509ee136434083f893ab1b244ea867d1b8137de681898c830306040bc847c9beb0b445424db9816a040a35cc6b90c2e19c46dc4df38d7615326f8c4b91b3d113e22784b3149537be52c83d69bdb031c1144295898e0a526f5c9e107b137a62288a669bcf34bc1144de5818e03143944de38786263433783d48e33031c06287189bc3016c19f468b8cfa1a2a6efc01303393776287858e81b314d406c46c193321b043584ddb89ce243a6ecc0c71a71375e25784a709960bca6eac3af11b12b0e5618d389ba70b5c0ca84809ba314b4298884a84ab142412a49d58ace27526e7c1570e9537361ed8a5994b208a26e5c52f1aed1c560ad87149b930c7c6e3c4af099d035e05780d69aef159c6bb4db987ae142c113499f8ad6267a6bbc45113a9356e29d89929a33159c4354bf389663462499c1491265091604d82448fdb025c3f64ad9813a2b6203ec09d00f928560748bf28eef02643bb488d813222322e6c0e90b991af600f86bc9417102c6dc479187221e42504c0271aed27fe2088d5a93fb02d407049f1896627c206dc04b01b5136e2c884da8e1f01a42b6806d1416348c504806b13fe080c4fe8207142a147c28b870e83bf0ddc0ef8dc5811a370e00983569b83141c1fc4db981fe10026dac0ff07fe14a412f4db380d201ac4cc470f892212bc3874995932a1bca4d1c5330ad61ad24cac9950e21112e0b2844a932b36cc4d189950dda137c38649a38ace14cc4d14db38ace14cc6d8c06700d633ec0e94a67831e299a6d7c015001e06726d4c5270955369e2948242809b05d40264da5858e28a246ac8d709ce236243ec4c5098623523cec33705b91e46151836106950bd624b82f4848b051c073887d0489107e1fd841e8f1f1e743c7818f0f211e760c5818d0f392afe0b48abf02cd367e6d7854c9b3704740454a1d87860f523f6c0270fd910ae50e842a9b330fec0814d97877a363e21c8d8e9b23065c2404d8f887e163a6c6c68d0c7136161b783b89af3053c1ef80dc9aef044404b80788bcf173c2f347ed82221fb23d4c027012e1ea214ac45708f50a3e14a828e9aeb099c0814d738c3e08a26b8c3ef175935ae536846c8c5b195418942a7854e18b2573cb5506ca2b9a6b4c0ff043609726b3c543095d12b622b847c895312b428c84a8982305046084d639806039c61a4d61860632ba3d4c1110f51356e2708087071d3566152834a9aaf185c1124d53831e1ac23d4c0790f5203326a6cd3f1665352e0128059059619042d64d3f860e0c346554a898a8209245444d2789be163a690c633050525b6150896c9a3f06ac5964d1993e2345e53682249a2b038c57a4d119a22039c0748ba69a232ed45f9c0e517e52be657c80e315dd341e0b6826b02d127e613689f89a0b039c0748ba89a03102c2c74c95818a2b6c606ca591b552e2e0d58c4c970f137c2414adb818a34e256cc5b10c9a0c1c175800500b12b4e132825c95a30dd4567c2ab06a92b361338d0495970ae42954ac987f63492562c04305c12b0e33986348d031a7434049fb84c627ea422c84515861c8406287c6958703040638766908b1ce43ce80c310892afe2ca8d1e957b00d40304abb88a2119255bc4fd09fe297a225c40f08952ad61068d4c9567141c1e9834c95431a942794a8588ae)))) (q (q (ReplayFast.packedGroup 6 0x244a13dc21b04f6199446f8267122a245c409853911be23dc41c883484f709ec4ab8281109e06042ca892b122a24ec1e0890111b60ecc22584130f1a098c43680f107ea2b6a140c957125624541e088151176237c2978181081e245c49d83690d9619dc341863307ae02fc14080f107f218d40c8886c922f099c07f86aa91e70ba4334466f8a7e23ca1fac66f07e9240616184bb157523ce2c883e311cf132c2ad484f84ce03fc704427b84f638a241ac9111c3223ca409c917106a239a332c2670302103c2b784e31bf10a06133825d050204da29cc3c31c3d0efe25984e7131d06060c083bf129e14e42b383bf030221946e08e02877f086c1df454b8ace39021dfc3bf0cca14e4297854b101119961df885e8973345c51443bf8a7214b41df8e331be10efe29c852d077e204c2a5886a877f14e425c826701fe097c0db840b0a5a159c2cf8d770ce60d142018a0b077e104c48044b984ce03fc12f81b70ffa244c4268191097114e6332853903022542332c539102a086c29c89570a7227c449a852f11be1b2433e85710c26099c436893b0322199447b8411109e03c431a898c909f097c0db884e926b14e449a8a1d102924d62948934943b14e446f826701fe097c0db852f10da064467e460f8c1e18ca4f8c5391229241669e83b0897312e448281d08a9706442a549bf8c7a16d24c7c52f149d254e2978df0926304d40db81d08a73384c29c8181126224f42b388a910ba14cc71b8d0a926314e449889448ccb159c33249319c2614e4714826f115e159c2978d0a914f1a3c4f845399c2614e242bc18f0fd5213e0c881d08ccb0d1c332442b875a10aa31ac3450a5e15c430981d500de074435a86971452135c15d8857149114e642781810c6a38cc29c80f1124a24c435786830d9e14cc432484f8a7214bc07886351c66213c71986cb0d9218cc33e828302b61de43578774909f229c42788a4920b241453546358c6a24d621089be925b159c51d49058c261a6a47ac4b102a60152474cd1714d5015602a84f28d4f1a9c2794857874a0e1a427cd030d5d1e9e00887a690730d1c1638a1d1bc619d4078869d131e097a41ac2c71b2110a620a842890630ad417d46c3826e128409c46ad818a37321d4c0c514b5060642b818086d3159c3674223875a26da0c0c1810446216a0c0c36907520b446da84dd030213344a944ed82b638b21d4c223109a14c471983a886d306041b484c70962088c276885e8d4b14c452744ed909a38cc29884ec86d3088c426836914f20aec1118e1710b50da61b48223106a0da411188390a6238cc11183a98d9219f410d8e5886d3088c42f885b109a0ea4418834707860da4419468d8d1a1ab231ac0ff09df099c46e43d1875a279a111c857109e0f4447a86350a66088c27744ff953211ea277ce330d9e1a0c36586a504ce1b0c078890511d224d41d684e709dd088e6da84dd11ea213c27f822305a2391a111ca79057636d426e8e330a6624b4481822314e924b670b892c94f336d426e8952925b243c46484b5125929d623d8e230576394a482c6af11ca393c47f48f5909e18d41e888f492030f5c7178a7887a313fc29f845704ce14dc2b7821b1c46241436180fb14ea24042be855d1c520f4411882b5095529d622b8e230a7e27342be8e0c9273080c118825a920b115c26e8db508f60b3c67a48f58a66241448988f51cc224e2482c4dd1b6a24141688953844611ea482ce330d961a9446c8953096a2412427c4ff109e131c26684b10c6a159c29984ed8d961a9427984ed075e2352496c5670d961a9448784e709d9213e133884f125924be15d8a3a925b18d427f84cd096214cc71986cb0d4a24166ea84f288ff0b5423f48f9818a381a46ec5290d5518d613386c301fe24b407885330c6a1b3c341894511f22372480c295059a0f4247cc8eb1c9e24ba46ec90111ba33dc1e288f88c6b03fc496853309fe241c4a286cb0ae21b3c35286130d0603fc6da841109ba03c4404892f044626341a2890509ce135c4a181d1098e18d2482c4dd09de13b41d284b1071611f4037818503a923f62748ca891bf159c4ab485784ce213e07f86c384361aaa35dc2bf1a5513fe0c0842101fe102c53a840089fb159c365418189fa37440c0885910ae356c42741818436060427e8dd1109a215c36786831cb113f60c084fd127613fc29986c30d9e1a0c72880f10a73086c72d44ff8d8614cc3678683120a244446f834711f913f671089030a6638cc27f84fd132513fe2998e330b3e1aec6978a3b0576397427f8539126a115c7154e5d9c66380a710c1811c42397c72e4e2b8a9a38ac1124e6388ae11fa72fce5f1cc3086c1e185690a661b3c3418e5b01e21abc67b89289cbf086c2b485330d9e1a0c72d80f10d5e239272ec21b0ad214cc3678683128a0f0c4758cf701e2396e13386aa9c43238448385690a66244c1a38e209caf056c14143a98786395c1b4c2bf07520f541b486630ce938ae0c28e2a9cb3099c72c80f10d5539664c6883f1caf0d1c4354e55811a04ea729c3bf147539464c688f7068e255a727c3c319ed3936008801905b524b62b485671259284e29b8457142538ce2b38e328a97152c30f82250a0a13fc4c94e4b8a0a0892111c45b08b2088a723c47b0906116c0cb4db588221374009808305ae390a0c0c1810842) (q (ReplayFast.packedGroup 6 0x3a545c18b690b8e2df44c48b7905423a145c283a113d639b456e804905da35ec0ff86c716ee2dac0fd809b1d1926261958d848d8f3a545b48b831cda2b744c58989035608445b681e503c210f473f45c796f62da47428b85074227ac7368add054a171c04d8b6b0d8e0bb43248d89042207ec0e58b7102ea29d2363c2fd077a11045c045c780da3a145c28b7b074239b456e804903fe08440fd81cb16ce2dc42e384d702ea1b1a5bac1ff16cd2da65bd8b7f072639b456e8e79009207f45b781fb16e208040ff8b8516ce3a22300c60100990a3e4c58989051e2dd24f5c1fd16de121474a8b8304022e142488b7b11262de45b484d113d63a5c5bf88611d1613741c64e979cda2b7418688d496d32da474ace6d15ba06bc749c1fd16dd3a4601c805a9d1f07ec5b946d387260bfc3694e8d96e2050c73942f585520bd2745c3b9081a0ef2517c145145d3a26248806b1a8f351c0264e8784022e125b4cb6917053a161008b7296d30c8c5c04b6796ee05345b3814916d1168e2d1804c9d070c943434e79813a39e2740c2ff10e939fe1de8e7d866a2e0273dc31d05f139e67368adc9cef0c743434e75866a2ae2737c39105460bc2736cb811cde2e0c24f8e6d16fd267e05b899e9ce701ac6bf4e71885e108250cc2af14312da64fe8b689cdf21245c04e6d96e608042758b849cd70c6c0324b8f87f6348a537c68716f9094e311825285eb0c6417a4a0184fe280471e4a4394862d241838cde94870bfc1818b5a94832e3c5374991948629041b389909cd32c643b74047871e011c20880d29ac7358c5984a27944e2f825f2ce6917ca0d945bf4e6986ce0d845be483b8ebe031441d4a0d8542283220cc537083138561f38aa887bb02541ee49d58a6a2752170c03f0a6e0aac1704de58a6a092c4e04c558a6a092c4b74b2385560b7a3e4c00905d51e7e3cf8c5f190a06ac59e479f8f3e06bc0d68b108f3f31140d88b1a8e471c8c3e480c50f3d15262a48c9e9633379470a87a4962f06b40d78b16961f315458c8b23161d2c6662a81b1035a2c620cfc2df0032067a733c01100320b7a6dec0431b79342669c853113c1310e2708d08964706bc0d88c4295bf2c8c56f81cd161d36a628e8da89ccb04340af49bb89ba26ea72fc4dd08f5355e29b8e5e8a13355c28484689c3b07f425340df8146037a42ece1d1a411f9e42e818d0fcd1b4602286d105bd201e0c7818b100d39860c78d1a9cbf078c0cc4e5d8a12089272dc5370a6a135268dc46d0d36187c7258d1a846708cc6ca4e598c8e18fa170c37505c1394e1bd897e8d4702743514e518f9a03143d1484f909e1e02720c24313e2038229cc53919bd11f626f847c98eb0eac27946a78d4e11b262acb2f18ea06ac62a4af78092012c0278af69aa316242c5813884ef0064008826704ed25e60bb89789827028c0a08d508fdf00cc04647e38fde063c3f147338a6214cc3994b8f9c82304c5c74e4789ba120a720c111171d24d628d89349c6f327c62681ad18dd2e3e5ca810b171d304e0878c129297130c4a54e35831606344314e2f806e38d24a5c4bd096e252a06ec02300b102ae05580dc82f705ec4bc4e2b815603da714c26b027138861fd8ace9c3f0fac5674e198282039c0ae4e0d87d6040a2f2cd550bc90c5618a87d89c13007c02c464583f627ea014c10d005201e22dec6450b79381e26f847a8fa71f4c391815b0f6d380e2c8844c9c03115c263847c9be300d406a4de385620bea6eacdd5115e1d440ab87ba9bab37543eb81550f0137560ad81590e51067e022819e9ba715042ae4da59b4a0f6a6e8c045161537361b983ba9b8316441f1855a9b7f070c0c0465d89c20842138c2710cb9366601080a50216026c68bc0f71a2e01626cac399054a0baa4bac0a5027e03da1f0c0b51b310a1614682850b1d036e504897501b50f1e05183c707c13646133825c84a70854129415d813605746ca80589aef149c28c82428b5316a42a34d6b87be000a56cc39315b125a607189688a77021c29d445b89c2374a225c40b08950e2626f845a870f0e242c4838692d3050455d46a3861a009402c400381ce2b641838d1d0d46002400189689a6b00dc69a4d5f8a6238026adcd29102534c60638daa980f010c16d4115822a34c46d54bd997b22ce40728c069a7b083c0fc4d179abe16b24b8c26b02ca25c268ac5430955116e22d819308f93446059813a9a0704f409c8cf5815e1f2a654c01b01f6391262ec1bb03a12fde6888b071a2a2bb25dcc56b0ace22525d5c58102792e2e2108400889703f42254a039406163a3bbc02b0eed261e00a89869407280c09c4b0b8556006a57dc35b08b20aac2404a7994f22ee457880e717552aee05180dc94f329e457d80e917ed29e607180e5161529d626b81be94b7166c02e4a4981c2090a2f5c5331ba103d605280f50bd636fa514c543131e14aa50ec02100b11b060c586c09417062c35849f18486267e05c852a931f087410f801a92a7320462e81ab167124ee0438a72926b14a411f49018a66267a427c779107310543ba483598de2e2c59448138086035231ac5410c691a0e2078df88ccb02c4059852a8c6b087c11f454998de06bc594453b8822258229cc559195d112e1e783fe87f335ac112427b8436245c13d8e3312a50fd62a184a686d314ec2a442818ace) (ReplayFast.packedGroup 6 0x39e605c82409cdf00f4020813c9a5b103c2ca8d2c9cdb02cc4094e658032399227fc4df09fd399600b80131a76137c7324e6983fa07c2732c4b1153226cc23d477d8fa605540ac877c9cbb0fb403284829cb310544a14e51854e0c82169c35b05a602147214e4d980a039c59b4d1183e230440fa4b7d8a8607fc1008b7c99cf069c68a4b238ace253a460c93b13fe011459148bd918222f2609c0e318253376206844c9313021c2088138839316540b2898882ff05fc0e44a4b8a5e292a573c03f14092b960ff829895c72b8c573836106ce2b92654c10702752dd61368b74926f27f449b4b6b8a4a14a45b547c587821f12612c1590505232e0aa82828ea70b1c3a948c3981a09ea416c8c309ee232c3ab8e0b1059036627080d894d713dc58c44678322119a309c61314d52dd6270808703ed184e309869a91830eb446049df99ce33741f78c2489ef159c46c446584ce277a15bc46509ee0f52156c1c50822021c5ba82ad056e25825bac2671952006c12b8d1087eb069c1fa499f933e0382571cb7515c5384665c8c81092233326c3c59504d6361a56ccd1d15b105f62b5817c9c130f8c69b4d6984ce35a2175c39305d538162a08dc0946304dc51881329bd71a4c30b8e5d14cd375e136808709c207e26e4c26d09be1a0a048c09100b1333e0a2815e889f14bc2274c4d989a15646294c9185a2397a604cc91044e14142858dea900f02f472a45ff999e32f41cf8cbd187a331c60485ff16791f9e40387e680ef01dc61c4dad92ce360c20685c099db160409b46138c26317243ec4bd10f90e761cb83a3073a33b216dc2df05b613742564b9186ce00ac17f82a10da63964165426187f609825b7c06700da2e42130cb6f04c2041a6d3c26504b5353626b8d4c91db12f44764d7d8542303e02783a11af92e262b6852b15030f3c1e6801a908f2a044238b8906ce303a608c03d03392fc62b58896837f05d40df4bef97de04fc0a38bf097df30445f748438a66031c6b94261908609826ccc203040a08fa4bbcd4712ee01ea6c4c4151199215e0c688569b0b084464d4d759b5a06d26b5cd33002e166a5c0c51d0a4e129a5b6c08709c2390a1fcc18f097a0fe25b5c73b095d2c6625e8b8089e70eb42794799899212b23bfc45715b907be10181fd03dd1db658c8e690f9e030442644ff871213fa3b1cb6d04122daa39fc77f103d07b602281ec8e6b1e643b180c70e6911260b384488e4f1c9c72880c30182212a393c76d0e4e031c39f4c0398122fe42318c0291d303043e2850b0c3122b629382428fab08540c788e88f57149c10f84fe8eff1dfc3d580c50e2d1dfe06380c10e851c9639288ad0faa05543bf4c65827e31925bcc13f16f100a604b802884f7118413d4d59873235626a6c3611cdd351e1c98e808337076c0cd4d3d812a38224bac10b12e9349e19b8abc99f7372426a44f58ad213d2654c267195127c610f89f099ab09a469e4c918a623812635c53f1bad03d60a480f4877f159c1df4c65812e3992055c14701552dae28d8da69487290c5b58cd48f73353465b47258e4a055c0ad87b88e4b1c943a74c498302138456646d588c2133a1a1c3430daa0d02616c4cb1519060e0d381828d67103c35947c58a621f122d4c0c30b51303627089a6981714dc6934b6b96d633a23dec4b70f792fee4aa84e712ad102620484dd06a60b3c1c64bab80ea33ec0ea4b9780860b7a5c2c18f1c22299a121c2410412090a5c1cc2f17fa039c58d49b98a6226e25c0c18f08cd2dfe27985a70c3516f601582c90b7a01e2233c5330d6a15c434b861f1cba119a2d2c04f0b492df650c84a681b72efc6168b9717f63194634836301b5000e1c9800296f705040af4b7981d236623d9c0c1018a1eca1fcc21507f12dde1688e4696eb2d1c1b18b44908f2a046054769808637ec16f473b856a0bca00ac015003239344dd82de8e471c8c3b480c3018e1cea3b4c7690182211a50fc39b143d2d9609c803b026d2c86020803d0275283601d808a88d3063c23482288b4b28341d085a4962f2c5c6488c6b03562d9258bcb17164206c46244465858e119223fc457099211fa5b9c26d026d11a65368468908735d412d44f989f2367a3e2c0c313711e663cc87c50182210a3ccc0c3018a1e625b8cc0517ae039459b4b6f843602ea5b6c51b0a5209024e4c59504d627225b5ca43061a2d425b4c4e107710f6e0638c0d07b52d9e0e7858d04492b7626f848087ab0f0416383d494df13840c0493b89c224ea50cc5270a3208fa4f5c39502a2195a4c5c0d317ed2626135829a919f00d446746c78afe2eaa300c03f161517fe04d8d6a8b8f0f7c5f443718866107a18fc17714310bbe21783bc851f2dcc749828f16fe2dcc17783971d0d0bbe1778e8f16e201ac7368add051e2dfc73c8b7313d601246a342ef96ea2dca147cb731d2a2e0c17781fd16de0a3c0fd8b7102ea0c7c7428b8513d608440e5804d0bfe362453a8a6e851f3a545c182ef063e3a145c281fb16e23a2c430835f13d60a3c1b8837916fa2de41ce84d705460bc4300865a85df27ac74a8b8316f62da47428b850b8e39f41dc8e8b0d8e0d7c1d08e6d15ba07ec5b8828f06e20de45be8b7909ae0c0c17882ef05d91b1e15282a116fa26245bc45c79d263a545c18b6916f639b456e85c716fa26245bc830316f6))) (q (ReplayFast.packedGroup 6 0x6426f8477017607d44b0838f0402348c19c86590c2207f42f2860b03fe181425785e3092209446c040bb80321e1428f845b082d02be19c8320803314dc13680870032292c00c89f904da2624057808701762dd474a84091c4a041a05dc1930ae600644fc826d131202bc0438537032a3a5416784090a762b2c12c80ba832b07ec6eb41938ae600644fc826d131202bc29b851b0a32116c0c987d115ba153c16882cf1452134a0c9c01913f209b44c480af010e3a5420481070386147400c89f904da2624057808716ea2a7474a840919f2041a00cc087082209b426f85370326065400c8017002610243cd843d0ade0e220cac193010e09b426f8537032a10f46ae8a5a832b021c26f8a73032609b426f853712f62acc21b844b1d2a276a0c9c19312761044043826d0a6e06542cb8c4918861c7c2cd8db5002e0e2606a8ca8832b24ec34687b5071206541ae468d899a0ef445487e487133a543f241958842112a0c9c087082209b41c48a5f032a064c23b853b041e2a740e18b7d02761a3400b80d48d1b09b4208808714be06540c9838908ee14ec540820f153a070c5be813b02ca006c34680b31d112df61a7840916f92a0652f826d13f233d44c44a5f84da021c6ef4389810e137c66a80870f6a376c7148195071224ec1ae8a8101fa390a49dc93b0a760b441de45038a06141452f4c098a6230225b7c67716dd3a660c5817c83a3062c0e84e6f81361b5a71ac537090215d42954e1b8ec20eb43c043b387f60d521a1c3e307660d0a524ca490fd133f60cc880b148d065e73781969017202c71a818f0fd1202e71a880a8abb14fc2ae4c5d8c2e19c4113850b1c35281e6858a0719f9282e0c5858d98ba16345054e97860e2cea74ac1950326006a749c541049537c63b689c29677358402c48ab809e01b41cc8d7e90430d9c36ac2ff0b72190c6bd82a10da60b2c24286d48fe712f43bd47e78da612cc16547d38fa604f239bc7e702b61cdc410818b0fe51f4e09c80af1be11df63e9877d02ae22aa4ebc5810afa275c1084b35898e11f257ecb3516760fbc57e4c75898a31d25fac53717e935ce2998d728973064410a84b891e72ffc479879097ff0e441b085648f931b4c3248a5d00f606345c8439f8ba2191c1ef839f0f9235e257cc1eb15f107960f28210978f2f1c59280e517fd369e5b48210997f003c65f4cf983fe369a5fac4dd19f12c265db8b0901ca2fd2746c5411d193a3e024804f16650e861d183a119753a163ec8cb89d031d643c482e70ee939e65888463166139260b686c69c87102c74446918a361a42720cc7b073e320a2aec4c70ab938ce13684e1010e10445014ddf89be276a6eec2030412096a6edc389003606543e84dcf899a2a226bbce790a55324e2a085910ab907360e68c929497104426e8a028bab10442ea468b96160e2a214c6af0d1610a2524c7fb018e1e4a51dca3b0a0e292a1a6c52f06990906524820901c2090224ac4951aed1cae0c6818f0e55367e507893686b72b2c1ad4d8b8afa162c14e4a778c6a392234bc9fd1d111a4629285291c810d3634b85010a0629dc1a642778a5e1a420e2c1c504ed357e2578323094d3416057881296d70cbc19a89fe956f145c6ee4917815a1b0a3d5c0191bbd1d5e297859e810b021416f47538ebe1d9c15f875685830b043a9418388be060a169c01305a5169618085a48efb09f43be4735843a1eaa38fc26d1b9d13e62618e8509f2130c10d8917156d16a639a871e89f3130c27c85a91b3d22f645e83ab11c12ade7198d9e830708740c146b98a86080c1038b6b02fd0cae197832a8a8f031c55b86b90a8d2db62648e62964320cc1d5883e8c1f101c1ff41bf9b1606fa0e7c60f039d2be65908e5495c712f44854a27807a3a02346c41116d913c634684f0914f229c2cf44f5868e13d2423cd0515f11d565138ae301ca211a3a9c7550ea61d5a195c32b089934060b3844c922324447218884956715b468046978d6a357c51d86971565244e6ed89129d1b16442af474d8efa1d32745c4e712993a2621083fe9a3f15ac4484be591aa13a458b4bdf835632325acc3ef16b1289e5f28a2717bd32fe00b82de8ebb0ebc1d5875c8917347c58d44899d1212242458cbe9d1331ec2438c869a3f31ec1838c7e98e731cc68f8c52833f11dc0cf48d3988a2e640e68c6c91a323446c488d29ac3008400f828e9a7f2c945b084d716ad1ee63dc8d3f1ac22cda743c4c7151939f62708abe9c8706ec3fd4d3f9a7e0bfc5984dcf8ada102c6054b7d81fa006a5b7c50707b126ee16e8b1a88470fec21148a988ee27fa3f2cdd703f62dd23d9c84517691c6638c87b30e911e6e4ff8b0b12751cde0c7818d0fc91c5639b87148ef71e6c3bd8dcf1151230e0fe8b7c8fbf104446140038136000a3e8c7b513751ace2ca86b287eb117c1fa4465881611923dac4591cf917260348b6e806b00d42e4412b8256034a01ac00f1aaa15e42bb856f0ada00cc01a8ca8802b14cc7164011802200523cdc7b50e42056c3e847158e2a1e6a3adc013010a010c72142c185860b043ad45a98a06159c14087df0b521e2a742cbb91b3d38a60b2840f12e202bc71448078b1215d42958665100d07c62be858103e13a060f1808c94c70f0c5314075868e06ec03a8b9c9cff09b46054e7d859e397a734c2031cd1) (q (ReplayFast.packedGroup 6 0x34740558784846700040ef831d18f60f7c2108c82821b2c6c05b8d3d0a921e7c3c28b9881af00040ef8329190102ae09180aa8003000464040b3813e02dc00f8d3d0b5a16c452e85fb00f22894632835f082d001604f80b70cd616bc69e80dd173231143c28c6e800732141728b1b016e35ec2d78059000a15242a786a0800331fc11b851701a602dc0008c7900a230bc084888d1732048c60b8069027e08ca000cc2f016600046de8bfc8003077c18b8c7b07260cc47478b1b013e0bf405b814100060f7c64180d70b620164000809281af10741f58141021217a47158d05182d02ce0ef831718f60e4c1988e8f1636010c617809f01a2035c05080b3015a305c5f78bfd00d2000c1ef8c83083a0fac04985e901ee04345cc897f06ea261211bcc7f03be0bf405b823718f2010c1988317163631ec13084e501a2344c64180a117fa0f7c56c8d7884c331fc58d809d016e0424094811b1732305c00f8d3d0b5616b40e08a5d00f228941af8c7d102636f40508bfd028e387c07b42378a2e034c05b8109025222345cc4233813e02dc58d80490d4616ac2d885fb02be0e9c32b41df87ca3202014c0b301620aa45298a57093500462dd809b009201a41af8c45002200a417a8b99190e0dec4f1839d0125066e05b841d109e320a055c0ab182d04861198d3c816f320405b8c7f071230bc2208169071230bc05b8c7f088204841de412f862a31ea090c0b718fe0ca463c831d18f60a8419a8c8505fa0e246178441025e2e640cd8b1b012a019c63781ff03be31dc60b8201023604846438bc10b4a03940a88bfd050a320a0efcc7b025e2e640cd8b1b012a019c0ff8c77040205246438489181d066e05b8c7f093e3202097c0b718fe077c1bf8389185e066c0978a5314ae3204563829118dd077e0ef80b718fe0ed411b8c81016e31fc19a8261144e1e7a130c0b718fe08dc64083350a9108de05b8c7f03d70b7419b8c8083bf0e2461780b7025a31fa0cdc0b718fe0e246178169025b110464040b7825a02dc1c48c2f02d210ec640412d816e0e246178167016e09841c48c2f14a6295c0cd8b1b025a35040448bc1001e039429d412d94ae294c1c48c2f04c202dc096819b0b2a07ac55f81e91069066e4b38e7d1b0504b61c48c2f02d202de05b8c7b0726013c13083a5071230bc5298a57021204a408e812f1782305c05282371636122c0728bfd1902077c0b6819b050a320c0968a7707cd04b60978285025a0e94145828d01c2112c468833f08ea20d2142c0e101721a5c20e419b963602745298a5705be0a141488c77126631b42a4883508ee066a0efc261071230bc11b8c81025a04bc5298a570886163c0ef8c7905bf00fc3628383140a20d20efc261071230bc08e8c17046e2c6c64084331906110c21281df18fa0fbc47941df94ae0e246178261025e294c096858f046e2c6c04e81291782047460b80a5021202dc63d8393009e0ddc0ef8af918da20d449981ff18ed08de6a48260816f09846a48261071230bc05b85b7178102de58d80e517fa038400b82fb163603945fe8c81016e200c1918c8514a6295c34882370a4109861308c6f03fe08f2130c26118f2294c52b84a91902165c1f480e1002e003c2a889f108de0b7a2cbcc6f190a0804290c4eb190d12a62908389185e31bc1308c7919020cbc64284c304021224254895509b60a2c53b452184c212b663c83e18fb20e5e18b8c8084c32e642568c6f03fe31dc1cb8b1b0092026403383e102121ddc2da863d03f6080432b89eb18da321c0a68149190635345fe8c1718fa02d413043e1871230bc0ff8c77072e2c6c02483670132019c29086690cce0ba40fd82010cae27ac6368c87029a05246418d4d17fa305c1f08c7c8a43159421281688937126c17b44ad9732016c01b8c450a42321423180631c6e165c25645bd864a32022cbc2e51722153e10084888a7703845fe452180c60cec640451d8bba03ba1cbc3970402321a1c4c389163614745fe80e31ade2f0228fc3670b7914761c480f91635146e6a48b988a2f35bc58d438980a2054c1c440b7816e038222dc45b190112be1b389050eed12b6640832518f5116e1988abc8473050c0a08c7704722ff221ec39118f9105e60b8e2118f910265078bfc87030e046db43db88ee1b421c6c1451ce2320a1c4cb8301d2283c5e04381827e05041aecc17067327f45fe42d78eca056438d42a784ce086c07f8d6904be09a613781b71c61096629b85d4831b063425e861283ef164c266867a83eb13a466841db827606dc6fe41d7840e129a041c08305ae0e320c9c53f0ab502ee00c876d0032034c26f84ad1cba02ec1348e6917ca13145df8af303562f1205dc01901a611f42938e4709be12b472e80af0a6e076c1328ddd17ea02ec0b581d70326080439284e7162d076e26f84ad1c8e006406982bb1cba076c5df8af303562f3c0fe8bc483b7131425b87bd118a21dc1ed882e83af034c0b78723032606563be874c83272ebc5d881ab15d102ee2c7838103f102be28f845b09be02bc3da847b05a2017c2b6835d1ca102be2bb84df0176064c0eb847703b602bc1c74193817615e4291851f0a2e148426f8e35059e0ccc0c981f90b360a9a0c9c1d9064102ee28f845b0af215b400c84df017607dc50885c315a20ccc15340bb8af215dc2b6851f0a2e) (ReplayFast.packedGroup 6 0x1a4092814b097e320a092c3931afd04361c98c8105be02dc0088c7901662c6c35185ab0ba216bc04e80491af2320c219841f182e01a40a38d7e8167146c025c011190200045e0804b182e043c003849f01660bf43438a968167000464080111782012c60b810f000e127c58d8c79005e02dc119835f0509012e033801118f232040008bc1016e27f45fe80a306e2320c0a7804b016631ec7208d7907be176c2d08651012a21d458d830110923212059ce771901012e64089fd17fa0dc4641814f00022f04051804b00ce004463c80b718fe001c04c810901660e5463d868705fa0c941918d43021902ce17f8393014335e41ef85db0ca221d2008cc8100022f0405b801117320a4463d80a118fe001c04c8111021e30bc60b865f1636122c59d85ab13fa2ff41cf8371190502866408329051900461ba8e3e801310d41dd400798de0524004812502922c6c00480b3008a00045e08011014a305c00380a118fe026401380b7046634f41af83630b5e31f41558b0b076605e46418c6d072a07fc63b81511ce5052600480b3008a0522059c009016600e601c814980be0cc464040b381662c6c00480b7024a1af2008c011190102ce037883503f6234a008c00918fe00045e08027016e09dc58d801118fa0d8c0928232802309dc58d800918fe02640008bc1004e01bc05b829118f6122c74b82330d7a16ac2d6835f039617440e08d4f019a02cc61783ad0022320c6bc8bfd01c227f405c81690c1e2b3a008c001016e0264037829118f63a5c2d9863107260aac2198011083e0522059cc7f00022f0400482bb051602cc6418425083e385c4ba8c1684ef197c004cc7f00de02dc63c800905fa0bfc63d8687070e00ec3ae400998fe31e43bb85b90b9e02dc4468b1b00022f040138a55190200241e982df019609dc63d832505cb00ec1f242778eee16e43218d7b0b6a0d9c033804f0542351c36982cb0b3214f40c484b3042e09da16fc0011782028c052835c80131ddc2dc85cf0132009c28f8009019905261f58149182d0a4618b8686851b0dbc0f68297185d0a2e0008bc10222109c059414980022f0408780a50b5607040a480f6850b00045e08c17021e2c6c05b8c79111a31fc640823788820eea0a4c14918ee07fc6374169800203846838169001e3954205819a83db07b458d8337077107b60008bc1013607b42d885fb046e04240888b9904c3370c0454237877602dc212842f02be051464141ed813600045e08021016e016417e83b8825b28245cc412187be0ce201dc3e1190231e42128c7f007610cc641839502422c6c091c32500c5048605b86a3003e16cc63e86310aca0d7c6ff403b990231e42128c7f016e30bc01d8b1b003e31f406ec6871bc60c8c06bc8c30a9100ee19286870076034607c8bfc807731e463f8c7d06c20e44036809f084a00045e080b7009605043f68b991b5a042436b402b864a200a00fc6a314362ffa008c35515a20d7c5cc8099076100060698001084a02dc084801f173200ec0948123185e305c09f801118f200ac63f809f02be17e42d786a300b62c6a015c01118f2007c5cc8129185e048c60b813f026200040848425016e294c52b80d11636009404d815f0bf216bc02c82fd19020ee41bf8d8e8023007c5cc813100760004015801081570cb458d402b94a6295c6378c8103e6363a008c01f173204a46178123182e04fc0848001084a02dc63f809f02be17e42fe85af0c62004422d8b1b091603740148c45144e31ba008c0111cd62c6a008c01f173204a46178123182e04fc0008425016e042463f809f02be17f431885f90b5e04c42078a5700a2004406e8c450d8a37e40148a270a920c64447402986be0dd421e83b080230144154801f173204a46178123182e04fc0008425016e042463f809f02be17ec01d82fd02420c446428c810862301c0f680290022006a00fc001021210940158c7901562c6c06b8c2f003e31fc059812585fa1f6424540b3812a02dc69e80b30b62320c2fd8cce803f007c60b8125015600ac63c800114a6295c64083291b1e0de416c847308f21e7a00fc0d7185e02ac58d801f012a00ac63c80010212109405b8c650bf217dc2d78a5d1a7a01e417e835f1ab50486207844d1302122a06bc0ab0212000408d8c17081204b40568c7f1636025405b85b50b56289469e8c7d05fa1a1c24540ad816e1afa055c02b08b631e2015c02b012a145a015c109000210946408a0f17fa00ac69388cf157a31fc63d82fd072612ba015c02b0576042421280b71636223463f8441185e2dec2fc85f70b5e297469e886900f22a5c642835f10c1000605b81df05fa000406b8c79015602b4084812106be0dcc5cc802b0466034458d42339a7a0254445412187760002056c0ab000202b41b98a0c815b02b458d800101a3349c64040ad83be2e6400080ad03be0bf405b800107760d7c1ee81cb0d9902b617e8b99016e0eec1af83dd11a607ec63740ab8002077c05580ad1ade320419a812101a201043cf412181ae31e46b78b1b004a31f40ef82fd016e04240908b991a7a02541b2888a8243320463e800103be0c7463d8399066a32146b78b1b01ae31e405b8129185e026c25b896c815700040ef80ab066a3202055cbfd18fa320400081df05fa02dc693831d163631ec11981211b2a2e6432685490f3e))))) (q (q (q (ReplayFast.packedGroup 6 0xbc0088145000a31f405b8121115635ec2d780a88097022c0258c81000a31f40328c79054600045e0802f00220e6c0a280b7014e2e640448c7b024222ac0528d7b0b5e0ba41a582bf015301646ca8093163502265298a570111029e1518365141226fc1a5408985e6004c00b80a707720df46cb8581024e04044d38088814f0dfc5b4808c814b001463e801107360514036804f024236da045c04b000a31f40328c79054600440008bc1182e0fbc4ba85ed06a2287c1b282bf17322de44dd404b80022f040328c79005e00440028c7d016e012c60b80a502160fbc05380cc809732040328c79002205140028c7d00022f0405b8a5314ae0ef421280ab1732012c04d8b1b18de00cc0f98d8f03ce02a2025c0b700022f040028c7d002205140328c79077a10940558b991902012c5fe879d011502ae1b287ec8117320421c842500022f040328c79005e001463e801107360514209806d016e2c6c0248e6f1afe04242d78db900b20ff454b83cd05e5012e64083bd087210fc21280011782019463c802f000a31f4008839b028a01b405b8a530146304c02585a102122e641ef8c7b05e6005c00981010116303404440a9824e360a053c5e712e9024e00883df01a10196008809317fa029c0008bc1014602a417e800518fa0e6c0a2806d016e168404d80651635029e1ef812e812702a417e80a7000a31f4008839b028a01b405b8a53065a2c6c024809b0126305c0558c8519020c5405a8c7b07d60a946dc8d451cde22ac21284151af6069424284d30aa631241da40b5862a31ec0028c7d01520cb458d809b00920bf405380110736051403680b71cde36dc21282e91ab20d7c1da40ab861204ba049cb1b013600045e08049000a31f4008839b028a01b41f789750bd2024a054c0ab000a31f40088001178202dc02480210136016451785aa814f00045e081090222394c5cc4029821200a44bf404b86ca1ea2008cc811906004402580a701520494086848a8153320c02582ee814f320c0258001178202dc07b81471636008404d80590b5a2974053842f076e0d7c1bd812c814f02dc0008bc11906051c58d8021013601642d585d1014e2ff405181411b25029e64180f7024a2e6401f804b119a004463d800518fa0e6415280b700022f040a38b1b0042026c02c85ab0c8e0bb429e804f00da294c5288a5514ae052409f82390286305c63b80b5041a08ec64382af091a006c0b88599014e02a428683c68293001463e8399009e01b432b414781ee012c032412580022f0408880068243025c04d89bb173103de07b804b02420ef207bc00518fa004463d8399054a012c63c812101ee013c0368c7f013e0e02090cc790096001463e801118f60e640008bc1016e10942178c7f013e0d8400f83b1163619a452e8a09021b0b745cc40f785d2001463e80dd18fe0edc1af841b0695037617480dc809703dc0258001178203dc63c802f05fa001463e801118f60a941cc80b7084a10bc63f809f06c2007c1d88b1b0cd60cec6bd86430fce321207bc2fd000a31f40088c7b054a0e640278001178202dc1948331065e31fc58d8c85013e008402c80030b56191c1768489041a31dc0a18e73040e31b2025c00518fa004463d8399009e01b405b8c7900960cdc19a8b1b190a026c43485ab071a195a025cc79000a31f405b8c7f00960cec58d86a30b5618f406ec41b0f21012e2cb8c7e8023001463e80b7130231e4151801118fe027c1b0804b05fa0c941918b1b190a02ce25e8d4a80970b94008c42f135900160008bc11902012c6178005173204440038e77000a2e640258c2f00022f040888007002231e40178c81016e07b41af849f16362a5c1194005809630bc0908c83028a02cc1b98c7f0242043408480b306e631fc0258c2f0242320c213839501ee31ec04f835f1902037434383b1064a001458d412181ee31ec0258c2f190200045e08687171e0bf41928c1716362de41f58d22821b012c617809f016e320c086842702bd03de0258c2f01660dcc63f835f00022f040088c79016e294452a80f7182e01a4052813f02160bfc1c982a1009e027c01786571afe0a242e5863f1af6032c16586d30312229a07bc42301660dcc63f801118f20bfc1c9804b185e027c1af8001178202dc641810d028a109c0af83b1021619ac60b8d7b0242351a059c125016631fc0258c2f190200045e080dd01ee31ec692868715920fac1928c1716f22c6a07bc1250096320400080f71636259c3f78147085a05245b9414781ee2c6c3f78967024a012c000841f16e6102c1ac40f7816631fc1c9801118f20a8402780dd024a104c0258c2f013e00045e0802f068a02dc5288a550d4625b42d586470382351c29e8147084a107c60b8069014a04fc08585cd01ee17142cc83f3078a085422a867e828f02dc0598c7f0726013c092804b185e00045e08147182e05261fd8358828f01a409f810b1cdd04960258c2f016631fc04f80b719060514213810d02be0424130410d802231e464080b70bf216bc3518b1b021a3a0c63d410d8bea037405b801118f217e42d786a31636320c1cf80d081bb004463c82fd05fe1a1c63d40b3809630bc0f68c80809732040258b9901660dcc11b40b3990231fc059810d01ba31ea086c0b7002231e40598b1b0d4616bc04e8049190204345fe89fd182e) (q (ReplayFast.packedGroup 6 0x1bda0d0c1a11a65077e6aa870e83b7265434141c787ca34da0e0c6231b6506f63898e130df21bcc034806b120106e63a08dab0e8d06961de89fe833f211c584419b986a30f42318c2a832f217c3a0871502ae1e520c9c1ab18c506262b886190c3e0854114818b0fe1061e4e089c50b1d05ce410807a82e305dc608416b896e12f43c14169864e018a085c10b00c502be06987cb130e36bc0578c4282bf1d040c7875e8293063c0a4415180c6192a0a7cdaf0f95052e3ee80c7121d05260c587fe8237046c069414785ae1d2209fc62d0ce904be16186ac825b0b1c68d412789962a22092c53f11cd0486398840d0a6a164460687590976049462184bb012604841fc8d53061a2dfa090c4bb0241049600580928247092414f41218e861c5c16180c7031e08a42348b6f0c3904662998a4e822b063c3a0403f898613dc01f41118d26063c284410d881e39fa085c4cd16ee0d2408540838822020a085c66f0685040e28c88ac81f339943d540f788be339a079c4571669037e2888d550aea15e42bb85731b42065c0f18a0281bb162c40340d1808a067a066c4c71cc501ce299859f0316379a038c34701e604541298dab0286186c30a861d0d3a19f431085f119ee0fdc4cc81190a0e0f241e581bd00e601c423583a30511032e0c8858c816f07ec71240b5831635d471e40b39032241c3a280ab111102b65c28501163102ae47c85051c1502a61e08dee814f2f5c2ac8be6814b139c52740a19652156459740998982015c049c18f036a37ac303409197c6171c5d4408b813212ba044ca5907b101fe08e816680cb1c643ca404f898e064a025c0c718110126063871c807f0da4466403b83c202bc605403988b21202017c1c71c4900b642b880d03162192008c72b002100ae261854c80531044136808703b62dd2013c6a91345007e0c78b190a0a2fca008c72f03161ce2004c4bd0fb5001e5fc8b1101ce30aa002c58b0afa2b946c5400384023872000cc8100060bf40038b1b0002001463e80b7063a0c8c18b8c7f190a31e404e8361054602ca001c00918fe000c6178ab9190100260028c7d001231e40038b1b016e0c34351801f0b5616b4212863d01ba1e446c48c828013077c004803b0001002618a8000800f32040918001990200240018c2f000e001463e8001178202dc07089fd0172139460b8c83080a0fbc2d44009800630bc003800518fa00045e080b70212002458d80211902038416f89fd0172305c00884330882320c63f848b02960fbc04e8d168023390c0cd400981f2001e63d8003185e2ff4008800907be320c64084e5021235245cc849f000d0026008800900022f045fe80a3000a31f463d82a50732013c0018c2f00da00a46ca802b0ba60ba452e8d5905e20fac0168c8307de305c0178109023a2e64013807f0b3a31bc0dc81fb18d900be17e802f020500b663d800518fa0a941cc8bfd00520694016848509d100b663d800518fa0a941cc8bfd001200a40d2802b0ba60ba417884531ab217642238d9505fa00440008bc10146013c0368a5114aa321c548848f07da3114016859d02e600e41f88c168073013c0028c7d00da00045e080a3054a00b42ce8003185e0ba46ac83eb05fa081463b814d007200fc0b58433190100fe0008bc1005a353c52e8003185e02dc084811d01962e640c3807e807309f4139824d020e00be007805e80572ff40008bc1016e037a014c001178202dc3268d1d01bd00465fe8c7b000a31f40008bc1016e2c6c0108011005200ac6ca4029963631ec0018c2f09160c246408e75190900460148b1b00122ff463d8003185e0f7c6418c8100220bf4222848a8023000c617843300022f04010800518fa31ec05b801118fe027402c85ab0c7a106c6ac401198f6000c617800518fa02dc686801107d60dec6ac8b990cb616bc69e402980022f045fe80a3000a31f463d8399000630bc05b8c79152e028464184bf190100460018c2f08660eea004c00117822ff4051800518fa31ec1cc8003185e02dc1af801118fe00a463c8365173207ac54b80a10012320a015c64d0ca234742d98091157500a65fe801118fe0d7c0018c2f19020ca414b401186be001463e8003185e0d8c1b08b9918f200fc6cd8c170022027401c8b1a80230e940008bc1016e320432f8b1b0916008402c80ad0b55000e01581251732000c008804913750046008802b18fe027c0028c7d073605140368d7f005e00a4256402f800600ac0928b9918f600bc16e848a805f001463e82a50b5e35ec0158c7f013e00045e080b705d6024c50e8b1a8053000c01581251732004463f8427000a31f405b801f1375000e008802b18fe109c0028c7d016e000c63d802918f2007c2de8b1a8053000c1cb8c7a80070bf40148c7900063202014c00518fa0a94008802b18fe109c04f839b016e0d8400f83b1163619ac0498d7b05d5000e17e802b024a2e640088c7f084e027c0a280b706620cbc00185f90cd600a40af402b802205140028c7d00022f0405b806518f200bc640802b05fa0cdc18e8b1b18f6026c02c85af115500ae640806518f200440a2800518fa00045e080b7009602245cc809706ca282405585b90b6a297420a8d6d145e02944b4804918f62ff40158b1a81133204032808918f6029c3ce8a968113022c0448c80814f00045e0806518f2) (ReplayFast.packedGroup 6 0x14dc2c3857b0b0626bc0c38de5046a09f401589a9031e008c70c85470ecd02f606985850b0e15ec2c180bd135e061c0738235135102f607280e9017a28820b1c0d300b60bf42c285870af614d42c1823b047e1094195876d135e061c4e5809b004a016412585b104fa0a1c2fd81630286271a11fc53501a60f9c3b689d08477034c29a823b07ce28ac07489d08477016c2c2857b0476113419182010a6e144c28785351b8d08ee02d85370a26143c29a820119f508ce2c2858713fa245a0d9ca210b0a161c2bd858312de06cc0748a0f030d07ae0b28e1480b707ac11981eb0a6a143c28a824b050e130c3d08537046a0384530800f1b5e016c52381ab130508ce2618aae83d708cc29a81fd041e092c0f541e183c203a450789b48473130c3c642378956252a004c5370a6a0022119c5370a26143c29a81e70006252a103c2c7069907b629b853511d9078629b80e901ce26a40a789dc836707844f4402b8f1a06cc01541eb8a1e14542a241e78a6e14d467e41e192de039c51041c389ce253a07ace8b129102f611a89d880eb103c05e403f81ea235c4668833038600fc3ac883300ea380414a81850576232406283c10111077e0ad81db834234820e9c8cb034218ca07ac833090a12dc29984f711aa293a05ec56f017901d64198075113216242c5857514d620b42be8c0b0fea137445f88d90a6613dc0c581d31756086c3df81db054e142c0de8cff0a9635cc07a8d0a83b7162c500822504de186c498825a83af12f43ea407583ae137c416803f09c22a242588e13119a1d640ed845103be37a43ea869910e601d443841df90520adc41541db90d621e464a88c683af00fc70981d391b220cc43d8a0b0fe900fe01f88da838729ac41641bf93f606dc0e841a7818e02b20c1c63309fa242207bc18f015101360df804c81bb13346e040d785021b2a05ec2671bf1023e5338a6d03a501c630c850b1371019e0338d7c801b019c006406d8352132422b807108f615d4703806d0a6e150c253820d126a230c717854880e3132422b81d901ae13242a1853708ae130c18b868900da0d2414f82cd05aa263c50981db15320fd418f820d047d01b606b84c30992115c29b854303862db43cc847f059a15d4514806d062e0c6c0ed8a99034e075c0c1406d80ce035c5b687990aea0b3429b845708fe28a44c7858b099211f40e184c31bea150c07b8d1515322e2410180bd0cca03741ad86ab011e01b40ef86eb0fee20443c98a49100a01c43f841df8e4e062c5de40d78992035c22b81d881af13240ef84a303c20c9406b41e18992332a0efc4c908ae150c25381fd193d076e05c866517b21e320ecc1a91a29074e58c818f1c95071626682d11cbe14642b041c38aba15f470041c196a215645a9411180ae130418981110ca504b60c7812c837b2464481885b01561de2050c0a1165906860628c5c8277056c48341178ad62c62014c0bf0051044e298857080eb19dc1ea406d90d620f43d18859103a01d43f4406b8b160e0c6a88d050279019e3888067098601ac6f9869e80d7159c033852d00da01ac26c84fb132501a6116893880cf019c09d81bd00ce076c2f786730de21bec6ec86fc80cf045c0d086e30342076c08b806900ce1b640aa80c10382044a0d0c1db00ce01ac0e981350c6e0a0c0aa81c303421d020e1c18b0e810686299806700d62d9c2828db0827704ec0de806900ce1b7c0e286f0822f045c09d806900da019c38486e10e0a263434285f303b1045e37981bd0dfe076c0d0870b022e17bc3828673018e34e438341a183421be413287130276077c0e141db82761b820d0c13b0ad6076c36e85330341076e03480670e0a078431385f103b3269437941cf8a5e15c20e2c9a50df5070e20389951bf107062f88639050506960e18e24827704ec38941a18e7a36ca09dc1bd034204ea0cec0c5120d04ee0ce813b030106760ce813b038201a403581a50dd9070609d80b30dca019c03587470dde056c0c581cf0505067609d86e70dea01a4035819c834b1b04379419d8d821bc209dc06d0276019c0ec81c1033a06945d2413b827607041a7819d03820764034806717260696383870b082a1c220cec1c1083904ee0ec81c103b609b40f3841114de01a4033806b033a2e3409d875b055a0ae4711419d83b614d462481d900ce01ac0ce82571736155c5cf419d838a03ec0ec81c103b6079c00c841114de36fc5ba8dd1033a0b4c0d241e780da019c03581c31739076e0ed81c183b207040f3846501fe17246fd835683cf29bc210840b04da03fc232844b07fe1f2c29481f903fe2b4a0e0c1c1003201b4035870d1b961c420e0c1c10e1507866d986f283b3021c0ec81db83b61c2a0ecc1e108161c2c0f3808703b20eb438141d980d201ac60c81d91835079e6e68b8a83c3078438580ff010e07060e0870283c31c2c04381db8e0601a403680670e121c1c1b5899d0d5d0706388806d00ce0dac330866d0c4201a403584d904aa1be20d0c1c1034209b40ed41a180da019c2b6870f03c206844d041e18ada021c0f0820506b201720f0c70f00da01ac0f041c180da01ac0e0870f1b4607866b58a7083831bcc0ed82670382099c0f041c183821b8c377856b0a6236c20e0c1e7018a070437c41e780ce01ac36c86db1b66189409a81d283c301a403586e90d82))) (q (ReplayFast.packedGroup 6 0x33141f78c208603184417a862e839b2b7c17481cc85ff12c4702894a85fb0bbc6634287850e105414442cb85fa0b2a164c2fd0591016617e8058807f0bfc01f42f5860a00fa178c303007d0bbe183803e85db0c3401f42eb862200fa174c309007d015e02b803e85cf0c2c01f42e5860200fa170c30f007d0b7e1d7803e85af0b9c01f42d5898a00fa083c3eb020d06f61ff81bc85a710040de42d1880606f2167c353037903fe07f81bc858b0f3c0de42c3881606f2041c4dd01050b060698df08497087c12542bf88c20b02088c4570a8604420e6cc4f039a2e8215ec4bb007d0ae641188b110de1f5445a4159986e156462040fd81fa06f200ac1590029022627c808880bb13e402e418989f2062215bc4f914910ad627c8910855f13e45f842ad89f21c9a155c4f917f50a9e27c88de854b13e441e42a389f2227a14bc4f910490a4e27c87fa852313e445d428d89f223da145c4f9112d0a2627c892a850f13e44a3428589f22452140c4f9110909fe27c87ae84ef13e43f0422789f2200210cc4f90f99085e27c89568053167c3648d2f0c4200a2107c0c50d0107e627c827b1c7201720c8c19102f9072627c8814838713e4436403989ba0b3c01c413f889606f207ac1c301e904462b7821b02e503ce4a7880d1122282c432408589c20e2c042838481db0ff40de40df857e00fa05ac0b50aea09ac10781f91a92083c19040b586920a7c190857704d60a4c0f180df027102264428681109501d6107827903910176491878d10c602ac48540218a463664534400d87c600fc01082bf057a0b14472876100ae031438088f90342325410c82170bba18cc4408e13001a03bc07688a10c56050413a827e80430f8c01f80210ec21dd435d86750b4e31d2010c05d018a142c10a83d9011219d432a80c507c600fc262805703160c4c6d28021075605544408e131141017603a83e3007e164442688e1098a015c1d580b5062604443fe8653121a185c26f8225044e06143b680f304da1a0c38f891315f62ad402e407587c60ea409f402187c600fc262805700420c4c1d588ef0ff21f0c44084df00e904fe01f883f10aa2c842628057027e1aea139ccb3195a0fbc60e4261842231ca12bcaff07de2d1212aca43067a00fa022c2d9008a32fc20684e10d1500a63588dab030a00a2129c66f124d02be2b3807080130024057424d801238ca125c0091aed08fe00487ac8477002435c4239801234b20bfc00902fd08de004899e846b00243ef423380123122117c009045d08c6004873a82f700240bd422d8012310a105c0091a6907b600489f083d7002433241e7801220c20f0c00908b906ce0048acc834700246c7418780120ad20bcc0090b1d05ce004852a82e308b46d4415d964e30c40738c00804b00940188b0482471ee401f4035824600d4030412f87c63a3204ec4bd00462a8204cc4b5007d024e2ac85d6811712f4049407d813200fa03dc18b0a66281a033c3ab007d016e161803e805713347024023831e37aa010c18f025d00260048349004613e400480210b0a14dc2c385350b0600ac19b8331067635240fc838f03ce202c4c881ec805713e400480210a6e161c29a8583148a202c6a481f88047018c004c067004214dc0048023005614d45478a65149a022c54d84d500f6016c541407b890a008403d8a870da6168c327407b804201f2033c0090056008429b853500ce06640bc8dbb039625cc00e8045151e25ac52689971506022c03d8367061a2a6c36a803f150e01f61918a9280cf0024010896b146606ac5264023804214dc29a80228013008429b85350012008e267894b1535002600484850056008454d8a8f12d6127424c809d150e2a7c1838023132e29ec118823514fe27940a6806700fa0574541402380422a6c5478023146614dc2c385350b0601bc0fc84f91015016e1978a928047008429b853500b610640b88199150600744cb81cb02e50026010896b00562a3c188803f096213ac54f84a306820024011415d85c22a2a004c5350a6e27dc010895b02ba092c1f384c30462072457188e90011057629a823880b7011420c402b8056016c29b853510fa0c740ae820b063a016c25885370a26143c29a84a51295057602d84b10a6e144c2878535046d016e0ae802b066a016a0aec0210a6e14d426a8a9a811700840d7896a80b7008454d402b80422a4a011ca7b0043016c72d85850b0e15ec2c180210046034c0b382930eda061a011c02100b600ac01181090a6a092c62a816d04022ac4045899b1aae2754072c1ab017b07f4000408b8a6a092c554842505fa0c8c19a832f08660e84552808b154500ae29a829303d5008e424802305262aa2011c53504962aa2010c5850b0e008c0108d490fa50086011805b017a042425882fd0a1e145429a80e5049609f414381b3142e259451e814303c200ac0ae81a30042091c11989b483c3078450b41b380b6008c29a853709f2202c0d9823b00b614d411f84b1031e212c429883d056e1144435423f8a6e14d44a8423b96d627e4515897d0466039c4f741b38a6a058e27c878c81cb14dc29a895d03661e343a08a39031e389c3b940bd8b0a161c6ab8d028047016c01180d30eda257c42489d08047034c02d84b105fa14dc29a8163034602f43a08023108a063c01540238e8214d43c681a30b0a) (q (ReplayFast.packedGroup 6 0xacc0808d7101d900d604482d28043009c709802702ca1504035815304d600142998593006a1d1c2b5842b0ec202d43c587310376032c01082590f0d00d60028035110e03140578894806b009c0b28a8900d6054c1358d370b26071c0ea8dcf109200d412c8057037d071e013856b151212c40028533038e083c00241d5800a083c486416580d605940028907016608543c088f9123d071e233842b0ffa02d447041bf837e01ac0b28153000a2cdc09d88bc837f009c69b81bf066a2a220dfc02700d605940e3418d9c26009a035c0270b2609ac14c81ff05390016002883f004e06340eb806a831b2134435818d058e0f04496418d804e2104002883700d606341638dcf10a10636013806b1c12217c0028837075a34dc5448027065e0cd429c414780ae06fa035c0270492009c03580d31a6e0f940198741024f015c061c06315d901ae01387411a6e0f94002826b02ca103c03181d51b0e051c6fc83b90186048c6ad806a81870bcc4018dfb17ed00160138d370186049c00283e4824f030c05a87eb004e030c0fb8865004e38242c980c3046621ac1df818d024e206a05ac0270b2602d411641d79b9e219203ac40d00e9030e3a080d3109a07543d280c313861f1442a41d58492009a06cc05b109901d601380d301b2018c03a41c980860b6a0e1c05705aa2d7a0cec19d10bd06fe16a8af280eb01d430141b78d0e0bcc0b180171c1906966348b1305c2318a0d1c2e105ca2d3a0aec15d05d60b9c17a8b4282bb05745a6803f16a5068667582f116bd06262eb860d05ce18ba0bec3010bad058e0b1817d0312068417081b71601068666c83ef1845062617582e704ad05f60be82eb05ce2d2a0becb5d05c233820b1c30713be0bb4110415d85da0bbc66b4089811209ca0a3c063053d025e12e8097197901ae09e806b15cd050e07f8d90827703140d0851c826b12dc09a813b10ce12dc45b815b050618cc0d0890e82770b5425e806d10ca12f4459815b050618cc0d0890c826b217c25b84bd05aa241c062813500da04de057893c826b241c06280af1281044e0f5881281fb20e43c040c99b4e068a04bc2eb196d0236451813b028d022657e82f104f5012e0138199009501be03389e680bb14cc16f89e6809734dc130403985f60952017c41b1989009e0e1805d004e00bc0468038804f009c0ae82a700de14cc4f0804a80df085c2b3806f0a66009c35a8135037d01be0e5805d005e14cc046818880bb00bc1568680809700bc14982b71a72089a017c02f050a03140b1402f805e069401cc089055e01c2017c027005e0afc13482a70066062c114861f02260a12017c1c91d320a2a014c5330ae2187c3588096804f009c1428029038614c410b85670ae2187c13b8d31051500a610b8567004e012c0e482390385009e0148291050a0a342988217054e342c13780270516099c10d825a804f0324025828b03861a0405f817d030a0a441368039055e044c31d85310d9219f44f686630506054c09e813700de02040788901042e393c07e81d700ba137c4d9847d090212c415d802709ae0db2014c5eb005e050c01481c2828700bc064c1c9042e282c0e1402f805e0a2a04bc1430d6a04d46b981d50192025c03c82750c5216d2014c56b005100be0fc802e8503015c578427f89be149416284ff139907c6688817703e1021616c8687062a0aa4042427b9976307c1f78cb484c7205c70082d884bf3964493425d84ba0ba417a8b3684bb0bf459e421984322cc41778caa843300fc1768b3283e707cc5e8415d9c26070c0d28533054e167c33982850512057469c404b80960a9c02e87570d1e085c2288a670385012e0e181a504ee0a9c10c88430096061415d877f170e0aac25881188433085c0d285330432228c27e86331196058a11cc2ad00e508866138cf307de33ba0e8caef17d60ba45f1410f974630840878bd6836f2d541f78b5c830332bc59b82f1196d03ee31d8e56811b09fc063828080730b0c2b485eb0d9219f401c808d050a298c10b408d88220a32041c0df1c2d00e62078287058500be133821b005e097c0db825d04de098c04682850a6215a41348d0b0ad21ad409a81d0805f03c40c0802f034a00e413d402f81f603c41428531011a15a413d8267044237dc1a28083005e006a0e8c1d1052d08860788181834a15bc0c08239042e023414283c30a6209a4133854b05460884152427b834a09ec02e41f98afa06940fc40399a7600e2134c1a50391096e12e825b01e203fc0db84f48443086c2b4807a8273097c134825c811b03fc13382c3011a2374168408d857e15bc13382c302f2069427781bd086e04e45b2830304be0884167808c8607099c6e282cf040a391215fc181034b099c0d242b580ae2d6a14dc303198109e615f875283e72bb41788bd282bb070c0638276806700cc3b640939d321d1a03ac2ad108a34dc14f82bd012500ce13c8032800b09ac0b2840f0b2a38240318249053e0012019c0bf12e227246a4824900ea05942ca826b053602fc2078137040207f40fd803313fa058c32283e903e6150c0ae41f384d60a6c0fd8163048e149c6af815d8556070c0ae80c5056900ce0b2826b0b2a09e414d89710d660594207826b026e26ac11c81f3006634dc0b189fd14f100160028178860f2d8c5ac8b02860b30140718c388607) (ReplayFast.packedGroup 6 0x2a1417d833e8083009c00e8559008201640fe8ca480b3009c00e85591919010600181ab004e133400e8559029e319a00dc97908e20b3401381770082006c2a081ea8007009c0538005000608445e54037800a1fca001c027006e024433780b917d6273c00e80c11796000c2108be900b22f9c2ab80c305860206136822d027a05e40408a048123009c04880371c0a1082048cbeb139e00740678bed1796000c04880eb17c6121c25e894c81d708bc17d4091804e2fac5e58003017200dc0488be707c60c94060819f02d5033e1008bca818700140b78dd5176d02e60028beb006e2f2c00180b9084a03045db88a502b612f43b940b9897a246c25b8253004d016620a84bd127d00de02c80268007009c01b84570a7e000a01bc03715de2fac0fe81af178500de00280b9139e084474884df1c0e120c2938519006e079c6f040b9800a02e472e84df042102e65f58aef03a20b846878be080cb00140b34055800a009c00e8e93081e1644451805500ca156c47a8e0280cb009c3b3801d0ab20f8c03181c280ab0014013840f003a00ac16a8055016a054c10880651c0502d60138591021a018c31740a3802a1f1a04dc0150e35025600288a480ef01dc64781b11ade2c7203bc1ad035635bc5af40658ab2329a01ec027007a007202cc2d5014e2faa01ecb5f0ab22d6a017c0150f2d007601380650136007462d802f099a1d040c780c2805f331c00e8c5b035a02f464d401d804e001405c809b003a19bc03680b513fa36bc0e58c050f962f5c64d81e302da01dc5d1401d817227f4013809b005e331c2668c05004e15043d58daf030a02e4078809b154e01943a082410a52086c4c7820b02f61d1c00e803d166e2f5c34a8ba3012a028c0a68a3700b100be01380b901362a9c03284b109b615046e980b513fa05ac017857d0206324413f873502e5032e2a08026818701943c340b98172326c01381ff03fa18d205cc09b018600bc002809b018602d40658c3901723752065c005013605b4061c12f004d02e613682c30d85026e66183e500ca026a017c06501fa00ba04bc813019e1da2032caa700ca2cdc06180b916e2330c06586870302204c3b48097019f009c2a8846f03d5032e0658c39017201945b88cc30256033c219811b05360b4a067c0c307ca330a05cc9fd01c202e466180270a822a9c10f8173019630e4061806507ca324c219843b037a0a6c343818108de32fa065c06501962cda061c065166e030c61c80cb81d239345078bd6818700140138cc307c605b2032c0c300ca0c146b78bd680cb00140658d49018630e450789fd17ae04cc087819d02b60192065c02701660f8c03140c3804e018c09780c1800a05b2059ce8d004d026e01380b501662f5c04d8e8c816b00146c240b3804e034c6fd8591154e04341168ac51ade32bc13c83e30cde00e204dc02707c6018c00280270e8218bc04d82d50422331c2a983e50eda1dbc116800c8137009c64d855905aa329a044c0f3057a2c5402b87410e621d1c25c878a80f300140cc802d042228d203ac005033200b41088c5280ab0b5402a405f80be01d4483885f0a6601e4475808900dd01e603c80898ace251203cc005115e0064404835f021214cc2b88d0b0c760a0c0c5802880eb241c42f893f00d7016c15e8e6080bf217c3eb8015018e02bc4a240138fb21a1c17980130566017c0db80ec802b001442688a301a601ac483816f011a01d406089b1002901d600285331146309431984fd0ed501ae035876e80df0b54037406b800a21344518155018200cc0138005109a030445181550056001429988a3050602b40c14049800a228c11189068067015c2ef82828047009c02b814715da15645784021800a228c42680231a410016013824900ea009c019802101a6001402483c100d6049c70483d7192a19e42f0807901d6384c05981570f6101e6013802101a601e45e9806b024e382401983df08422f6a03cc0271a6e0084069806b024e0c8c544406b804e00cc02483c107ae19e430f8e130371014e4498e7b17a20bb45eb40498ede009c54480270042034c09384cd000a02b4486403391fe00840028033018a0122019c775004e01ac01989270042034c02984cd096e2f72029c027000a00cc70480210582034c2998d3700f2072c54484b1066a0cec191832f17ae2bb45e98bd100a6351c4bb82a10c920a3c3208089177a063c6b283d10595022601080d30f0a2f2203cc02101a600140cc8149177900ce01380210582001469b83e5006601c2035c06b031a008439f856b00f101d6010876c80d7009c03a8c2d031a01ac74380210112026c6d786d1019e2f4417680c2813700840698bbc8113009c5468e870042316c35b80a680eb009c616818d00d63a1c01080050316063c68f8089013602d416f80cb00ce040403a887f11c632543af4101800a1cbc3ff8c950fc5032e09b8004816b009c546802101a6029a04dc0050a6628fc4414089804e00140c78e870042211203cc0271d0e00840028b19108901ae0358027157234da035c027004234dc1de8033085e10e4069849f17b601ac5e981f300f2258c4c58ba707be1dd203cc0270042034c0198d37093e2bb47298d61051e2ed404d842f17b60514212827d175a29041228161174e17dc52e807906be34a4070406b97b61a1c1798bd5002e)))) (q (q (ReplayFast.packedGroup 6 0x3b406580b30036001401b833b066a0c8c14f801d0002288c61a8b07185630dc0128115054228544c58bf7021207ac2508b9506ce1ddc2dc8d7b0c86351c68482c88003006c0598005019603b401380c1006e0cec14f8103000e2bd45fc8135022a2fdc0f584a103de06ac0004007803602cc00280ed004e030401b8335003a027c19d832308c2001c3a0818f18b2315c5888393009e25b2003c1410036032c01b8335003a027c19d832315ee0a7c08180e717ee358c0038b3303d600c409a83930942072c5708367049d00de23082151806066c02180e701c600fc0668d6f006d010e2308741031e05ac62f403f9cf22cf2013c421011a009c01f825f027e038201fc027000a1184556803e804f27f407980c109d20014059808d017e04cc0838215004e352461f8b3f01d2011a013c01b0646010c0138c33092202f2083c57f19d903ce07980c1141e2ed2079c00500871184021804f02b602540ab80ab02550236069814505821db45da808d00e2065a076c0b30036001415d832f042a15fc2c080ed1b7a0744160844f028a1c8c07940ed8ec602cc00d8331065e085418b8329000a030421085ff0286084c10e821f0436204c5fb87410e8e03b42b584b30e461862076c5810afe1b0c08386c70c0203b20a1c0cb048504d623082110e55001600d83e5026a00143c480fd0f16139c25b81f4800b04d407e81590286058c433886b09ce00140fa41638a6602ac0ab80d781ae18cc72b41598286217c3c080ab120d050e0a1877110be241c0ce80af1239050e04a877510aa056c0ed88fe826b04d43b988fb10a203140578920826b1e1c49f80c3121a02dc432413182c60b4a089c4d108de086207dc1bd0f6503ce0ca8bb481e336440a180f1085103ae4608198819b35246b781e6816f2b6c07d8678806f05145ee8037176902d602d8d1a81670f9400d407787da1eac1ed82f303e501665948c9905e2325a027c787008f007c3a0401b8166006a021c85f003e24fa00dcc9d003605e4087816701d60ef400e804307da0b740fc4043809e3a1402c401b80361084664403f90ce2c644a6401b807e006c555894310ce2c64060894d1876071421383bb003900fe1de82f9003a32e417a803f0086332c1998cb0803713a403b8cb91c22333400d8ccb008e02d42be80b6816b02d405bc0cb01d5011e07e82d7008d02d62c0820300ea07f40f840778036332c06580eb0afa160417c82fb00ee03f43d58e6900e901de17c82fb01fa0c9c3d58952803712c400d405999620bb459c404f85de2ce2023c4e71251010e59c82ed05de32c46878cb88037032c0794003803602d41f280028083044c06640038006007400d8abd0c5e07dc03b804102e6013c3b48255092607ac24e814f09620ad4021827900b22cac0c6804680ef006c00180b702622af403b41318006007400d81f7008202dc0b98abd0c5e035205bc0b500360f9205ac01d003607dc0018abd0c5e05b405b80f901a637ec05a82f7022603346ad87691cda2fd400480191c7204c4080817f194e040404c81cd101d044e0d181a0819b2d1c67182e919a502d600e801b016e03e4001816d016a37ec6ad8009039102d6001801b0f4e034c08980cd016a158a089c01d003602dc07c800301a62af40a781a502262d1c0d88ce28227070c13c89ff002102de00d8003016e007455e862f03ee2af4089807780ee0952089c16d02e603563b4846f022502de0b6804f157a1da412a8dfb05e5011e55e814f01aa1284021804704f101de6fd82f680b32f7c09a4043968e064c6444041803a05bc053800300362af43178dfb16b633c417482e119d2337c0218e6d172e263c50982f88073099405b401b80b2000c00d81590c5e010400e814f01a637ec589807702de2cac080822d158a007408780f9007105666b78002826b007463480f918cd01660018d6f00360162002c0050269032600280c8811b0014046402782b2009a110c263004d085e00282b8805700ac013400d801a009a10acdd3004d0846002873681bb03740134195800a0652050c0a1004d07060e08026838b0714013420f800a16fa027c04f004d042e0858026824b04940134197800a065a03fc00500fd04860908026819b033401341f9800a275a0fbc0051d25079600281e483cf001472441e39926009a0ebc55d004d07560028d9e83a3001449b41c7800a34020dfc0050e3106f6002877a8377313401341b99b92009a0dbc005089106be0028ac6835b00146ea419f9b82009a0c6c0050cb9061631a802683071a0c013418198d6009a0bdc295004d05e6344802682ef0f8c01341738ab6009a0b7c555004d05b62c8802682cf14fc0134165800a1eda0b0c0050f75055e00288a2829b001444d4149800a22720a2c00502dd04f6002874a826f00143a7412f800a1d42095c005104d046e2638026821f132c0134101800a084207ec4cd004d03e62ac802681e7158401340eb8abe009a067c0050e59030e00288b28173001445c40b1800a22da053c557004d0246002886e808301046b7805983fa2caa020c027099a010403b8d6f162501060538d6f1655006e00180410036016404880a7803a001450787cb1d2602c40ff8246812301dc62381af18d1016600d8c71008206bc653401b8082000c0fe8ca7001601440d88c5112f2367407c84df0036) (q (ReplayFast.packedGroup 6 0x14c468c800e8067032c0cf806300ae0b5459781ff1681000e01980cb00a600cc095800300ae0b54022803f157a0304586403f819605b40b98055008a01240698dfb157a07fc1368a5b05e601343b480c90009000e019815b10be05b40a98063007e2c841dc800280ab0154080804880ab00cc0658053833e04ac42f815b109a21545618282809b0b540a385d7009706e40694049808a011e55e8038808b018c011403d82aa04ea01cc05705aa0282019c039007a00cc4708043120e01246c68e56808723840658025033e01f403383b900a900ce299803301ae241a019c0cb02da067c03e8033121a054c085803e807b00e401e816d0196067c0b98033001a054c031803f85aa015c597814702020934069403d8156077c48f403982ae02bc05c40358a0601c2018c2df00ce0532000c1c1000100860b78000802703e40004011800200c400980f9021e046c00882d919420004009810f00c6004408d82d9007e00c407c8ce50042095424e8c8b090a040451681cb1bfe336c26b804c8063000400980f9021e018c010811b00220b6412a849d007e00c41768b2d163e2d8408081fb03962c946ff817516ae35341388a748063004c08d810f0022018c01084b1007a015c13c40118002004c087806301f2192c000801301f20044018840d02de00840e34031828a00460008013021e046c0088cbf02de08b4068806301f2059c06a803101c200d2018c10100610046000801301f2043c031802104aa05bc116811b0d0e03ac1c38129023a0004009810f01f2018c01082550202046c0b38039056608bc0c381e1006a08ac11d80110e8e3054625825118c100e6009810f05e50086009810f00420ee201bc02f013a028a010c0010026043c010803700c6046c07c81a9009500de0008013021e018c08d816f045a1f9472887ab0b3500860008013021e0ef4206844502de03e40db4013807206bc0094005867e0012009c0c1002600e40b38153033e10cc21d8063006e1a1c02280850b8204c44fe807f00862564010800d0e821d5441f40438072059c0cf843b006e018c0098045010a06240214045807200dc4c0803902ce067c01b868700c610ec2198013031204c403f8387008a041408f84e3030501160cf8043843608c201bc00102ce00e40cf80630026029c0028065008604040be8171047e059c0cf82bb161e00dc01680888087399c16c822d010e01144fa40138182000400984570072059c0a9819f0882018c021826700d2044468a82b31c75010e00080a702ce103c0cf80471772010c2998e2d02ae02540298057018a03bc2ee867115b5014e3a380cf141604da023c4571cfe137c703801902fa0aa411040439772213429886cf0ae219dc31d8043078234ac00b80df09ba20fa021c2830129004e22b803902ce0514107819f086610ec00981d8808300640a787e48073059c0b9816d018100d608d803500e900de000826700d100d6000810f02de00dc01a8064806f192c116876d050100d6060810f02360b6401f81cb006e06a401a8493007100fe087849700730ee400240359ace37fc01a403784da032c0fd82050406091c291818303ba31ca01ac10f00ae121401a40218042243201acbc71a7e013458f4031802206ea00ec01501a60074032803102aa26c414186330c7619c469c81cf03a62142018c1010e821a0401c8746803b005406989bd003a1d0442181150f0d007606989bd0069006e00080d303ee072c3b6801b003a00c408089bd007e00dc01ac035002900fe06e805700c62baa01bc1990f1e2eea01ac15510b900c63b680d3039604040a289bd176601cc0cb401d8e82072c3b680d3020226f4039401b8eda055c00d8741031602a404a401b82ae1db4095818b0452187433b8adb0129005e497817a801f13b40ce400789ce27ca002c00104aa03e40ae8040800300040f1801b1092003c00081e3003605dc00384d101c21254002801b000205dc0f1800709a206a46b3820d0479001600d800102ee078c00384d1053e032c24e8493092e06043d5883503fe0012003c001003605dc0b681d705f200040b6829f000e005c086876c802f00040b681d7003605dc080801700ae2ca200bc1010002006c0bb8e811931003e00380bf0002078c00d817702da003c00b8061053e00c40eb82f7006e040c089846f13fa00743b6842f157210e4099803506e628c201bc0cb03da08241254031803605dc00780611b5e00c441a81ff030900c600d817703c606a426840078002006c01880371bf605dc179801b000200c4003803701a605dc55e829f04da1da409180c900b100de00d817703c613442428077177a00dc16e81690cbe127c1478bd317a21f2400e4037977a2bb40728bc88063001c00081e3003605dc0b681d700c60a7c08680d315da049c0298e8117a5001e0038000804f08b416c4025802a1f3a003c1e3003605dc0808a7d17922af404b8dfb1652325c17882f319310006000808c800b08dc11e4001800e001414f8001019608f450c8236800306a40004007800202cc08782150b0215fc0ea820d03522e04707400580020014031810f019a0852002c001003602cc036810f0662051400281ad0692066a002c0d3028a03ea000c0cb000a118401380c100021eac6d782410f9614a4291821b04162fdc3a081170e8d000601381030182) (ReplayFast.packedGroup 5 0x43c0968148800f003c0ab8007002e003409e80c50069001e0008013000e005400c8005001e018c0a881b900620ed415a812e802b005400b800f0185005600a800d001e055c063800501a60114097401582c2003e0068017001e0054017890d127e02dc492402f801e003400b84851646009c17f80f502310056027800f8002004c0038005001e005402b802f00c6192c0dc80d30eda2bc2017c00d000e003c00a802b800a015c000801300be056c09d802505be006403183b50569005600d800100260014394876f0032054473f876101060b0a007c00d0a66042400a80c7000212c4069800f0056001403180230f1500ae0848015001a0076063801c8043015c01e4007802e003400081010026001c40687fd0e620014062801f808e2f32003c101000200340c58007033206ea003c00d0316001c006861b044a14141714007800a000425886090b4e06d402b80070f15006e0108000802f007c006c0170002003408d8866802f000400680fd002e0004009848509a223f400b8001002612dc00d885f0202080456a8ad703721a94017401b802e006c04c812b0e820b7c27889b6804f1344000401b800a00364328001001a11840098074802f139c435400d800200340878867096214bc435800f8ace0292006c0d90e82000401080130962118402b800d00c605440138b48801b2134069876d13a628ea004c10f0001001607e80008007004c000c0010e82000c002816d0ede003c065802b02e60b540068019081a02ec004876d00762f3a007c7310ede05b43a080cb02e6006c00684dd0366024a002c0030002001400784df0f021dbc39980330d6a38b42d381ad00321d8427984b70eea1e241e08016806700042b3878a801f1d04398801b1d32062c3a3821b04ce01ec09c856901fd0016000812e800700fc002800300660104007403f80021d043c3803980f22c62019c005000600043a0816d0f0e08d4019874703221cc2019c16d0822072c13684e102422adc0cf400580021d0400287871c360272002c0010196000c0cf82d505b209e45608ca302020ee4031826d000a338c0c182f905e60ac4401806703ca07a40088dfb02be036a007c0c113f1000e000809b0e82000c06380ad0f0d000e39480018002000c06281570a66003c06b819c801f000c00080c50eda032c021819f00fa2434085801900650006001876d109a04ac298800f0002217c42a826f02b600e440f856b1c5900e610d80f08067040401c400182da000c05f876d0196103c0cf805705aa000400880330072175c04081008067032c0cf806280030b5442a886705ae018c17c8000801f000c019884d0256))) (q (ReplayFast.packedGroup 4 0x3d45b04005800a003e00780010236001c3c48011001e000408d8007121d00460008013001a03140088101003d004600680c50022003c000801300c6192c02580228023017c00780010236001c058800f0002046c0038789001e00340158001002612c40068101152a0172007c00d001e14040478b22801f00640108027003a004400a8109001a003c299806f004a0664080802d101a30a40148d0a804b02fc4fc883a803300840138011002a0034299806f00e6203400c88ee80432c64006401d801a243403e876e8037006c09240198036093200bc01b0459005600a8017001a028c42280190f82037c60440198146003400780210f0d005e00b8019108a1c840698044803300340078017003a028a00bc0270036005c0008013001a004466e83a5006e063c00084b100b61a9a00bc001096200340c780b5120e0b7c04e4015804a01ac006400f8036000425880c3001e055c003801500b6043c00b8235042d005e00080c302ae005402d810f000e00340d38164802b006c00680c3031e0004258800f02ae001c1fc846d0d36187c00a810f012208d46f68164802b0034061800f000212c40c7846d0d36187c0138011002a063c11480bf13f206fa00ac0c300720032007c0c3000212c40ab800f00b63984006400f800212c40ab8007001a) (q (ReplayFast.packedGroup 1 0x3dc4934001800a003400a890f0006002c000801300ea063c00b820711e10056002894c80230014045894c8007000c006808b001e001400d8b2d0402) (ReplayFast.packedGroup 0 0x3c004800700020044006400180a2003c0048007001a005448780010296))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21395 : (runProg 6 (evenMask 217) (s21395,get4 s21395 0) p21395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h44 h46 h54 h56 h63 h64 h76 h84 h87 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s21395 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5283 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z6252 u24 24),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2345,Z7237,Z2345,Z2345⟩,Z3501⟩,⟨⟨Z290,(R (R Z5541 u63 63) u127 127),Z290,Z290⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z6500 u24 24),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨Z2611,(R (R Z7593 u28 28) u44 44),Z2611,Z2611⟩,Z3738⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5761 u106 106),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1821,Z6774,Z1821,Z1821⟩,(R u57 Z2942 57),(R (R Z4549 u63 63) u127 127)⟩,⟨⟨(R u65 Z856 65),Z6020,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1968,(R Z6897 u44 44),Z1968,Z1968⟩,(R u126 Z3203 126),(R (R (R Z4888 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5346 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1279 121),(R Z6310 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R Z7357 u28 28),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127)⟩,Z3589⟩,⟨⟨Z387,(R (R Z5607 u63 63) u127 127),Z387,Z387⟩,⟨(R u1 Z1663 1),(R Z6532 u24 24),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2656,(R (R Z7708 u24 24) u44 44),Z2656,Z2656⟩,Z3806⟩,⟨⟨Z682,(R (R Z5803 u107 107) u117 117),Z682,Z682⟩,⟨Z1851,Z6817,Z1851,Z1851⟩,(R u121 Z2959 121),(R Z4745 u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6080,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R Z6985 u24 24),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3322,(R (R Z4948 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1390 91),Z6370,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2498,(R Z7470 u44 44),Z2498,Z2498⟩,Z3633⟩,⟨⟨Z452,(R Z5665 u106 106),Z452,Z452⟩,⟨Z1724,Z6624,Z1724,Z1724⟩,⟨(R u20 Z2682 20),(R Z7754 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3863⟩,⟨⟨(R u7 Z710 7),(R Z5843 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1869,Z6854,Z1869,Z1869⟩,(R u121 (R u91 Z3048 91) 121),(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127)⟩,⟨⟨(R Z1049 u23 23),(R Z6130 u28 28),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u57 Z2086 57),(R Z7097 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3384,Z5006⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z5404 u90 90) u117 117),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1499,Z6442,Z1499,Z1499⟩,⟨Z2560,(R Z7535 u44 44),Z2560,Z2560⟩,Z3671⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R Z5716 u63 63) u106 106) u127 127),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R Z1763 u106 106),(R Z6721 u28 28),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u126 Z2818 126),Z7809,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z782,Z5960,Z782,Z782⟩,⟨Z1925,(R Z6880 u44 44),Z1925,Z1925⟩,Z3121,(R (R (R Z4858 u63 63) u76 76) u127 127)⟩,⟨⟨Z1113,Z6184,Z1113,Z1113⟩,⟨(R Z2212 u44 44),Z7147,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3439,(R (R Z5056 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5297 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z6268,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u126 Z2382 126),(R Z7255 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3512⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z5552 u107 107),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1638,(R Z6508 u24 24),Z1638,Z1638⟩,⟨Z2620,Z7607,Z2620,Z2620⟩,Z3756⟩,⟨⟨Z652,(R (R Z5775 u106 106) u117 117),Z652,Z652⟩,⟨Z1828,Z6788,Z1828,Z1828⟩,(R u57 Z2946 57),(R (R Z4647 u63 63) u127 127)⟩,⟨⟨Z873,Z6030,Z873,Z873⟩,⟨Z1973,Z6911,Z1973,Z1973⟩,(R u126 Z3207 126),(R (R (R Z4897 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5352 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6332,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7400 u24 24),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3606⟩,⟨⟨(R u1 Z396 1),Z5632,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u65 Z1689 65),(R (R Z6554 u28 28) u44 44),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2662,(R (R Z7729 u24 24) u44 44),Z2662,Z2662⟩,Z3829⟩,⟨⟨Z689,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z689,Z689⟩,⟨Z1855,(R (R Z6829 u24 24) u28 28),Z1855,Z1855⟩,(R u121 Z2963 121),(R (R (R Z4750 u63 63) u76 76) u127 127)⟩,⟨⟨(R u91 (R u87 Z961 87) 91),Z6102,(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨Z2041,Z7048,Z2041,Z2041⟩,Z3337,Z4968⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z1427 91),Z6400,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2503,Z7500,Z2503,Z2503⟩,Z3644⟩,⟨⟨Z460,(R (R (R Z5671 u63 63) u106 106) u127 127),Z460,Z460⟩,⟨Z1734,Z6644,Z1734,Z1734⟩,⟨Z2695,(R (R Z7763 u28 28) u44 44),Z2695,Z2695⟩,Z3873⟩,⟨⟨(R u7 Z719 7),(R Z5853 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1888,(R Z6859 u44 44),Z1888,Z1888⟩,(R (R Z3093 u28 28) u64 64),(R (R Z4828 u76 76) u106 106)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6136,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u57 Z2100 57),(R (R Z7118 u24 24) u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3390,(R Z5016 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5413 u90 90) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u126 Z1541 126),(R Z6456 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2584,Z7559,Z2584,Z2584⟩,Z3690⟩,⟨⟨Z557,(R (R Z5731 u63 63) u127 127),Z557,Z557⟩,⟨Z1779,Z6733,Z1779,Z1779⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z7823 u44 44),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,(R Z4215 u106 106)⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z5984,(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6885,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4863 u76 76) u106 106)⟩,⟨⟨Z1118,(R Z6194 u28 28),Z1118,Z1118⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z7164,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3446,(R Z5206 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5308 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z6284,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u126 Z2394 126),Z7294,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3531⟩,⟨⟨(R u7 Z304 7),(R (R Z5576 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1646,(R Z6516 u24 24),Z1646,Z1646⟩,⟨Z2632,Z7632,Z2632,Z2632⟩,Z3775⟩,⟨⟨Z663,(R (R Z5784 u106 106) u117 117),Z663,Z663⟩,⟨Z1837,(R Z6796 u28 28),Z1837,Z1837⟩,(R u121 Z2950 121),(R (R (R Z4719 u63 63) u117 117) u127 127)⟩,⟨⟨Z882,Z6046,Z882,Z882⟩,⟨(R u7 Z1981 7),Z6926,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3302 126),Z4931⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5359 u90 90) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1372 91),Z6348,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2486,Z7433,Z2486,Z2486⟩,Z3613⟩,⟨⟨(R u65 Z421 65),Z5638,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1698 65),(R Z6566 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,(R (R Z7744 u28 28) u44 44),Z2666,Z2666⟩,Z3833⟩,⟨⟨Z695,(R (R Z5827 u63 63) u127 127),Z695,Z695⟩,⟨Z1859,(R Z6840 u28 28),Z1859,Z1859⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4783 u63 63) u76 76) u127 127)⟩,⟨⟨(R u20 Z986 20),Z6111,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2052,Z7069,Z2052,Z2052⟩,Z3355,(R (R Z4978 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5384 u90 90) u107 107),Z141,Z141⟩,⟨Z1461,(R Z6409 u28 28),Z1461,Z1461⟩,⟨(R u57 Z2512 57),(R Z7517 u24 24),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3651⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z5686 u63 63) u127 127),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1750,Z6680,Z1750,Z1750⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7768 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3877⟩,⟨⟨(R u7 Z725 7),(R (R Z5862 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1897,(R Z6865 u44 44),Z1897,Z1897⟩,Z3105,(R (R (R Z4837 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z6154 u44 44),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7129 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3422,Z5036⟩⟩,⟨⟨⟨Z262,Z5521,Z262,Z262⟩,⟨(R (R Z1574 u23 23) u27 27),Z6472,(R (R Z1574 u23 23) u27 27),(R (R Z1574 u23 23) u27 27)⟩,⟨Z2596,(R Z7583 u24 24),Z2596,Z2596⟩,Z3708⟩,⟨⟨Z599,(R (R Z5746 u63 63) u127 127),Z599,Z599⟩,⟨Z1791,(R Z6744 u44 44),Z1791,Z1791⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),(R Z7844 u44 44),(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩,(R Z4263 u90 90)⟩,⟨⟨Z811,(R Z5992 u28 28),Z811,Z811⟩,⟨Z1953,Z6889,Z1953,Z1953⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R Z4869 u76 76) u107 107)⟩,⟨⟨Z1124,(R Z6220 u44 44),Z1124,Z1124⟩,⟨Z2313,Z7189,Z2313,Z2313⟩,Z3456,Z5233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5333 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1245 57),Z6296,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2427 u63 63),Z7338,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3566⟩,⟨⟨(R u7 Z338 7),(R (R Z5597 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1655,(R Z6524 u24 24),Z1655,Z1655⟩,⟨Z2646,(R (R Z7690 u24 24) u28 28),Z2646,Z2646⟩,Z3782⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5795 u63 63) u107 107) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1847,(R Z6807 u24 24),Z1847,Z1847⟩,(R u121 Z2955 121),(R Z4738 u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6060 u24 24),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z6961 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3317,(R Z4944 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5365 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1379 91),(R Z6362 u28 28),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2491,(R Z7448 u28 28),Z2491,Z2491⟩,Z3618⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1704 65),Z6584,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2677 56),(R (R Z7750 u28 28) u44 44),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3859⟩,⟨⟨Z702,(R (R (R Z5834 u63 63) u117 117) u127 127),Z702,Z702⟩,⟨Z1863,(R (R Z6844 u28 28) u44 44),Z1863,Z1863⟩,(R u57 Z3020 57),(R (R Z4793 u76 76) u90 90)⟩,⟨⟨Z1030,Z6120,Z1030,Z1030⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z7078 u44 44),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3375,(R Z4987 u117 117)⟩⟩,⟨⟨⟨Z163,(R Z5395 u90 90),Z163,Z163⟩,⟨Z1490,Z6416,Z1490,Z1490⟩,⟨(R u121 Z2541 121),(R Z7524 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3663⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z5704 u63 63) u117 117) u127 127),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1759 u106 106),Z6708,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2740 u54 54),Z7803,(R Z2740 u54 54),(R Z2740 u54 54)⟩,(R Z3983 u76 76)⟩,⟨⟨Z774,Z5906,Z774,Z774⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6872,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,Z3117,(R (R (R Z4848 u63 63) u76 76) u127 127)⟩,⟨⟨Z1105,Z6174,Z1105,Z1105⟩,⟨(R Z2161 u46 46),(R (R Z7133 u28 28) u44 44),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3428,(R Z5043 u117 117)⟩⟩,⟨⟨⟨Z269,(R Z5528 u117 117),Z269,Z269⟩,⟨(R u91 (R u87 Z1584 87) 91),Z6492,(R u91 (R u87 Z1584 87) 91),(R u91 (R u87 Z1584 87) 91)⟩,⟨Z2605,(R Z7589 u28 28),Z2605,Z2605⟩,Z3715⟩,⟨⟨Z625,(R (R Z5754 u106 106) u107 107),Z625,Z625⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z6759,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,(R u57 Z2938 57),(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R u65 Z843 65),Z6008,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1962,Z6893,Z1962,Z1962⟩,(R u126 Z3199 126),(R (R (R Z4882 u63 63) u76 76) u127 127)⟩,⟨⟨Z1128,Z6236,Z1128,Z1128⟩,⟨(R Z2320 u46 46),(R Z7205 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3471,(R (R Z5267 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5287,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z6256 u28 28),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2346,(R Z7249 u28 28),Z2346,Z2346⟩,Z3503⟩,⟨⟨Z291,(R Z5545 u106 106),Z291,Z291⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z6502 u24 24),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2612,(R Z7594 u28 28),Z2612,Z2612⟩,Z3739⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z5767 u63 63) u106 106) u127 127),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1822,Z6777,Z1822,Z1822⟩,(R u57 Z2943 57),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨Z859,Z6022,Z859,Z859⟩,⟨Z1969,Z6899,Z1969,Z1969⟩,(R u126 Z3204 126),(R Z4889 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5347 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1280 121),(R Z6311 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z7372,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127)⟩,Z3593⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5616 u63 63) u106 106) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1666 1),(R Z6538 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2658,(R Z7710 u24 24),Z2658,Z2658⟩,Z3823⟩,⟨⟨Z683,(R Z5805 u107 107),Z683,Z683⟩,⟨Z1852,(R Z6818 u24 24),Z1852,Z1852⟩,(R u121 Z2960 121),(R Z4746 u76 76)⟩,⟨⟨Z917,Z6084,Z917,Z917⟩,⟨(R u7 Z1997 7),(R Z6996 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3326,(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5374 u90 90) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z1391 91),Z6382,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2499,(R Z7490 u24 24),Z2499,Z2499⟩,Z3635⟩,⟨⟨Z453,(R Z5666 u106 106),Z453,Z453⟩,⟨Z1726,Z6628,Z1726,Z1726⟩,⟨(R u56 (R u20 Z2684 20) 56),(R (R Z7759 u28 28) u44 44),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3864⟩,⟨⟨(R u7 Z713 7),(R (R Z5846 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1870,Z6856,Z1870,Z1870⟩,(R u121 (R u91 Z3059 91) 121),(R (R Z4816 u76 76) u106 106)⟩,⟨⟨(R u87 Z1051 87),(R Z6131 u28 28),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u57 Z2089 57),Z7102,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3385,(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z5406 u90 90),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u126 Z1530 126),Z6448,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2576,Z7541,Z2576,Z2576⟩,Z3675⟩,⟨⟨Z547,(R Z5719 u107 107),Z547,Z547⟩,⟨(R Z1764 u106 106),Z6723,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2821 u117 117) u120 120),Z7810,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4191 u90 90)⟩,⟨⟨Z783,Z5968,Z783,Z783⟩,⟨Z1928,Z6881,Z1928,Z1928⟩,Z3123,(R (R Z4860 u76 76) u106 106)⟩,⟨⟨Z1114,Z6188,Z1114,Z1114⟩,⟨Z2285,Z7153,Z2285,Z2285⟩,Z3441,(R Z5194 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5301,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z6272,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u126 Z2384 126),Z7266,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3519⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z5561,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1640,(R Z6510 u24 24),Z1640,Z1640⟩,⟨Z2623,(R Z7608 u44 44),Z2623,Z2623⟩,Z3758⟩,⟨⟨Z653,(R Z5777 u106 106),Z653,Z653⟩,⟨Z1830,(R Z6789 u44 44),Z1830,Z1830⟩,(R u57 Z2947 57),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R u20 Z875 20),Z6032,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1974,Z6912,Z1974,Z1974⟩,(R u126 Z3208 126),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5353 u90 90) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1368 91),(R Z6334 u44 44),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7401 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3609⟩,⟨⟨(R u1 Z398 1),Z5633,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1692 65),(R (R Z6555 u28 28) u44 44),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,(R Z7741 u28 28),Z2663,Z2663⟩,Z3830⟩,⟨⟨Z691,(R (R (R Z5816 u63 63) u107 107) u127 127),Z691,Z691⟩,⟨Z1856,(R Z6834 u24 24),Z1856,Z1856⟩,(R u121 Z2964 121),(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R u20 Z973 20),Z6104,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u56 Z2042 56),(R Z7049 u44 44),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3351,(R Z4969 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5380 u90 90) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6404,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2504,(R Z7501 u24 24),Z2504,Z2504⟩,Z3645⟩,⟨⟨Z461,(R Z5674 u107 107),Z461,Z461⟩,⟨Z1735,Z6652,Z1735,Z1735⟩,⟨Z2700,(R (R Z7764 u28 28) u44 44),Z2700,Z2700⟩,Z3874⟩,⟨⟨(R u7 Z720 7),Z5855,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1893,Z6860,Z1893,Z1893⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4832 u76 76)⟩,⟨⟨Z1076,Z6138,Z1076,Z1076⟩,⟨(R u57 Z2102 57),(R Z7123 u24 24),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3412,(R (R Z5017 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u126 Z1542 126),Z6460,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2585 u54 54),Z7566,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3691⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5737 u63 63) u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1787,(R Z6737 u24 24),Z1787,Z1787⟩,⟨(R u56 Z2884 56),Z7825,(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z4245⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5986 u24 24),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6886,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u62 (R u57 Z3131 57) 62),(R (R (R Z4864 u76 76) u106 106) u117 117)⟩,⟨⟨Z1119,Z6200,Z1119,Z1119⟩,⟨Z2295,Z7165,Z2295,Z2295⟩,Z3447,(R (R (R Z5207 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1235,Z6288,Z1235,Z1235⟩,⟨Z2401,(R Z7297 u28 28),Z2401,Z2401⟩,Z3534⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5580 u63 63) u127 127),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1649,(R (R Z6518 u24 24) u44 44),Z1649,Z1649⟩,⟨Z2642,(R Z7636 u24 24),Z2642,Z2642⟩,Z3776⟩,⟨⟨(R Z673 u30 30),(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1844 u44 44),Z6801,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u121 Z2951 121),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨Z897,Z6052,Z897,Z897⟩,⟨(R u7 Z1984 7),Z6929,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3303 126),Z4935⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1373 91),(R Z6358 u24 24),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2487,(R (R Z7434 u24 24) u28 28),Z2487,Z2487⟩,Z3615⟩,⟨⟨(R u65 Z422 65),(R (R Z5642 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1700 65),Z6572,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2667 56),(R Z7745 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3837⟩,⟨⟨Z699,(R Z5828 u117 117),Z699,Z699⟩,⟨Z1860,(R Z6841 u28 28),Z1860,Z1860⟩,(R u62 (R u57 Z2972 57) 62),(R (R (R Z4789 u76 76) u90 90) u106 106)⟩,⟨⟨(R (R (R u20 Z992 20) u24 24) u28 28),Z6112,(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨Z2067,(R Z7071 u24 24),Z2067,Z2067⟩,Z3359,(R Z4981 u106 106)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z5388 u90 90) u107 107),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R Z1470 u30 30),(R Z6410 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2518 57),(R (R Z7518 u24 24) u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3653⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z5692 u63 63) u127 127),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1751,Z6688,Z1751,Z1751⟩,⟨(R (R Z2717 u84 84) u120 120),Z7798,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3878⟩,⟨⟨Z758,(R (R (R Z5865 u63 63) u117 117) u127 127),Z758,Z758⟩,⟨Z1902,Z6867,Z1902,Z1902⟩,Z3114,(R Z4838 u76 76)⟩,⟨⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z6155 u44 44),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z2145,(R Z7130 u28 28),Z2145,Z2145⟩,Z3424,Z5037⟩⟩,⟨⟨⟨Z265,(R Z5522 u106 106),Z265,Z265⟩,⟨(R (R Z1577 u23 23) u63 63),Z6476,(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨Z2598,(R (R Z7584 u24 24) u44 44),Z2598,Z2598⟩,Z3710⟩,⟨⟨Z609,(R Z5748 u117 117),Z609,Z609⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z6746,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),Z7846,(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩,⟨⟨(R u1 Z819 1),Z5996,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1954,(R Z6890 u24 24),Z1954,Z1954⟩,(R u126 Z3195 126),(R (R Z4870 u76 76) u107 107)⟩,⟨⟨Z1125,Z6224,Z1125,Z1125⟩,⟨(R Z2316 u46 46),(R Z7192 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3458,Z5241⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5335 u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6300,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),(R Z7348 u24 24),(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,Z3568⟩,⟨⟨(R u7 Z339 7),Z5601,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1656,(R Z6526 u24 24),Z1656,Z1656⟩,⟨Z2647,(R (R Z7692 u24 24) u28 28),Z2647,Z2647⟩,Z3783⟩,⟨⟨Z679,(R Z5796 u107 107),Z679,Z679⟩,⟨Z1848,(R Z6808 u28 28),Z1848,Z1848⟩,(R u121 Z2956 121),(R (R Z4741 u76 76) u106 106)⟩,⟨⟨(R Z913 u84 84),(R Z6062 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1992 7),(R Z6972 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3318,(R Z4945 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5367 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z1386 91),(R Z6364 u28 28),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2493,(R (R Z7449 u28 28) u44 44),Z2493,Z2493⟩,Z3619⟩,⟨⟨(R u65 Z430 65),(R (R Z5652 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1712,Z6592,Z1712,Z1712⟩,⟨(R u56 Z2678 56),(R Z7751 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3860⟩,⟨⟨Z703,(R (R Z5837 u63 63) u127 127),Z703,Z703⟩,⟨Z1864,(R Z6845 u28 28),Z1864,Z1864⟩,(R u57 Z3021 57),(R (R Z4794 u76 76) u90 90)⟩,⟨⟨Z1032,Z6124,Z1032,Z1032⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z7084 u24 24),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3376,(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R Z5396 u63 63) u90 90) u127 127),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1495,Z6428,Z1495,Z1495⟩,⟨(R u121 Z2542 121),(R Z7526 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3665⟩,⟨⟨(R Z514 u27 27),(R (R Z5707 u63 63) u127 127),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1760 u106 106),Z6712,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2744 u54 54),(R Z7804 u44 44),(R Z2744 u54 54),(R Z2744 u54 54)⟩,(R Z3995 u76 76)⟩,⟨⟨Z777,(R Z5911 u24 24),Z777,Z777⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6874 u44 44),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z3118,(R (R Z4849 u76 76) u106 106)⟩,⟨⟨Z1108,Z6176,Z1108,Z1108⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7134 u28 28),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3430,Z5045⟩⟩,⟨⟨⟨Z270,(R (R Z5531 u63 63) u127 127),Z270,Z270⟩,⟨(R u91 (R u87 Z1590 87) 91),(R (R Z6494 u24 24) u28 28),(R u91 (R u87 Z1590 87) 91),(R u91 (R u87 Z1590 87) 91)⟩,⟨Z2607,(R Z7590 u28 28),Z2607,Z2607⟩,Z3722⟩,⟨⟨Z631,(R (R Z5755 u106 106) u107 107),Z631,Z631⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z6760 u44 44),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u57 Z2939 57),(R Z4431 u106 106)⟩,⟨⟨(R u65 Z845 65),Z6012,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1963,Z6894,Z1963,Z1963⟩,(R u126 Z3200 126),(R Z4883 u76 76)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z6240,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2336,Z7213,Z2336,Z2336⟩,Z3472,(R Z5275 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5290,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z6260,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2347,(R Z7252 u28 28),Z2347,Z2347⟩,Z3505⟩,⟨⟨Z292,(R Z5549 u106 106),Z292,Z292⟩,⟨Z1635,(R Z6504 u24 24),Z1635,Z1635⟩,⟨Z2613,(R Z7595 u28 28),Z2613,Z2613⟩,Z3741⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5772 u106 106),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1824,Z6779,Z1824,Z1824⟩,(R u57 Z2944 57),(R (R (R Z4587 u63 63) u106 106) u127 127)⟩,⟨⟨Z864,Z6024,Z864,Z864⟩,⟨Z1971,Z6900,Z1971,Z1971⟩,(R u126 Z3205 126),(R (R Z4890 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5350 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6316,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2454,Z7375,Z2454,Z2454⟩,Z3594⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1672 1),(R Z6550 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2660,(R (R Z7723 u24 24) u44 44),Z2660,Z2660⟩,Z3827⟩,⟨⟨Z684,(R (R (R Z5806 u63 63) u107 107) u127 127),Z684,Z684⟩,⟨Z1853,(R Z6825 u44 44),Z1853,Z1853⟩,(R u121 Z2961 121),(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R (R Z943 u23 23) u27 27),Z6092,(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨Z2030,Z7024,Z2030,Z2030⟩,Z3328,(R (R (R Z4951 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5376 u90 90) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1392 91),(R Z6386 u44 44),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2500,(R Z7491 u28 28),Z2500,Z2500⟩,Z3641⟩,⟨⟨Z456,(R Z5667 u106 106),Z456,Z456⟩,⟨Z1727,Z6632,Z1727,Z1727⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7760 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3866⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1871,Z6857,Z1871,Z1871⟩,Z3071,(R Z4819 u76 76)⟩,⟨⟨Z1054,(R Z6132 u28 28),Z1054,Z1054⟩,⟨(R u57 Z2095 57),Z7105,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3386,(R Z5013 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z5407 u63 63) u90 90) u127 127),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u126 Z1535 126),(R Z6450 u24 24),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2581 u54 54),Z7555,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3677⟩,⟨⟨Z548,(R (R (R Z5724 u63 63) u107 107) u127 127),Z548,Z548⟩,⟨Z1765,Z6725,Z1765,Z1765⟩,⟨Z2825,(R Z7814 u44 44),Z2825,Z2825⟩,Z4199⟩,⟨⟨Z800,Z5974,Z800,Z800⟩,⟨Z1931,Z6883,Z1931,Z1931⟩,Z3124,(R (R Z4861 u76 76) u106 106)⟩,⟨⟨Z1115,(R Z6190 u24 24),Z1115,Z1115⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z7158,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3443,(R Z5195 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5302 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z6276,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u126 Z2388 126),Z7267,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3524⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z5562 u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1642,(R Z6512 u24 24),Z1642,Z1642⟩,⟨Z2625,(R Z7623 u44 44),Z2625,Z2625⟩,Z3762⟩,⟨⟨Z654,(R (R (R Z5778 u63 63) u106 106) u127 127),Z654,Z654⟩,⟨Z1831,Z6791,Z1831,Z1831⟩,(R u57 Z2948 57),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨(R u20 Z877 20),Z6040,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1975,Z6920,Z1975,Z1975⟩,(R u126 Z3209 126),(R (R (R Z4903 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5357 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z1369 91),(R Z6336 u44 44),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2481,Z7409,Z2481,Z2481⟩,Z3610⟩,⟨⟨(R u65 Z415 65),(R Z5634 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1694 65),(R Z6559 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2664,(R Z7742 u28 28),Z2664,Z2664⟩,Z3831⟩,⟨⟨Z692,(R Z5819 u117 117),Z692,Z692⟩,⟨Z1857,(R (R Z6835 u24 24) u44 44),Z1857,Z1857⟩,(R u62 (R u57 Z2966 57) 62),(R Z4771 u76 76)⟩,⟨⟨(R u20 Z974 20),Z6108,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u56 Z2044 56),(R Z7058 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3352,Z4971⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1447,(R Z6406 u24 24),Z1447,Z1447⟩,⟨Z2506,(R (R Z7512 u24 24) u28 28),Z2506,Z2506⟩,Z3647⟩,⟨⟨Z462,(R (R (R Z5679 u63 63) u107 107) u127 127),Z462,Z462⟩,⟨Z1741,Z6664,Z1741,Z1741⟩,⟨Z2706,(R (R Z7765 u28 28) u44 44),Z2706,Z2706⟩,Z3875⟩,⟨⟨(R u7 Z722 7),(R (R Z5856 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1894,Z6861,Z1894,Z1894⟩,(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z4833 u76 76)⟩,⟨⟨Z1082,Z6148,Z1082,Z1082⟩,⟨(R u121 Z2126 121),(R (R Z7124 u24 24) u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3413,(R Z5019 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u126 Z1546 126),Z6464,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2586 u54 54),(R Z7568 u28 28),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3696⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5741,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1788,(R Z6738 u28 28),Z1788,Z1788⟩,⟨(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),Z7834,(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64)⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R Z5988 u24 24),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6887,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4866 u76 76) u106 106)⟩,⟨⟨Z1121,Z6212,Z1121,Z1121⟩,⟨Z2308,Z7166,Z2308,Z2308⟩,Z3449,Z5227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5312 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1242 57),Z6292,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2402,(R Z7309 u24 24),Z2402,Z2402⟩,Z3563⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1650,(R (R Z6519 u24 24) u44 44),Z1650,Z1650⟩,⟨Z2643,(R Z7663 u44 44),Z2643,Z2643⟩,Z3778⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5788 u63 63) u106 106) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1845,Z6804,Z1845,Z1845⟩,(R u121 Z2953 121),(R (R Z4735 u76 76) u90 90)⟩,⟨⟨Z909,Z6056,Z909,Z909⟩,⟨(R u7 Z1986 7),(R Z6936 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3306 126),(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5363 u90 90) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z1375 91),(R Z6359 u24 24),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2489,(R Z7445 u28 28),Z2489,Z2489⟩,Z3616⟩,⟨⟨(R u65 Z424 65),(R Z5643 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1701 65),Z6576,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2672 56),(R Z7748 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3840⟩,⟨⟨Z700,(R (R Z5831 u63 63) u127 127),Z700,Z700⟩,⟨Z1861,(R Z6842 u28 28),Z1861,Z1861⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4791 u76 76) u90 90)⟩,⟨⟨(R (R (R u20 Z996 20) u24 24) u28 28),Z6114,(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7072 u28 28),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3372,Z4985⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1472 u30 30),(R Z6411 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2522 57),(R Z7520 u24 24),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3656⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z5696,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1754,(R Z6699 u44 44),Z1754,Z1754⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7799 u44 44),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3879⟩,⟨⟨Z770,(R (R Z5868 u63 63) u127 127),Z770,Z770⟩,⟨(R (R Z1919 u69 69) u103 103),Z6869,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z3115,(R (R Z4839 u76 76) u106 106)⟩,⟨⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z6168,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7131 u28 28),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3425,(R Z5038 u117 117)⟩⟩,⟨⟨⟨Z267,Z5524,Z267,Z267⟩,⟨(R (R (R Z1579 u23 23) u27 27) u63 63),(R Z6480 u44 44),(R (R (R Z1579 u23 23) u27 27) u63 63),(R (R (R Z1579 u23 23) u27 27) u63 63)⟩,⟨Z2599,(R Z7586 u24 24),Z2599,Z2599⟩,Z3712⟩,⟨⟨Z620,(R (R (R Z5749 u63 63) u117 117) u127 127),Z620,Z620⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6754 u28 28),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u57 Z2935 57),Z4371⟩,⟨⟨(R u1 Z823 1),Z6000,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1957,(R Z6891 u28 28),Z1957,Z1957⟩,(R u126 Z3197 126),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127)⟩,⟨⟨Z1126,Z6228,Z1126,Z1126⟩,⟨(R Z2318 u46 46),Z7197,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3469,(R (R Z5257 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5338 u90 90),Z35,Z35⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6304,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z7354 u28 28),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,Z3569⟩,⟨⟨(R u7 Z341 7),Z5603,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1658,(R Z6528 u24 24),Z1658,Z1658⟩,⟨Z2649,(R (R (R Z7693 u24 24) u28 28) u44 44),Z2649,Z2649⟩,Z3801⟩,⟨⟨Z680,(R (R Z5798 u107 107) u117 117),Z680,Z680⟩,⟨Z1849,Z6813,Z1849,Z1849⟩,(R u121 Z2957 121),(R (R Z4742 u76 76) u107 107)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6068,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z6976,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3319,(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5371 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1388 91),Z6366,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2495,(R Z7451 u28 28),Z2495,Z2495⟩,Z3620⟩,⟨⟨(R u65 Z431 65),(R Z5653 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1714,Z6596,Z1714,Z1714⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z7752 u28 28),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3861⟩,⟨⟨Z704,(R Z5839 u117 117),Z704,Z704⟩,⟨Z1866,(R Z6846 u28 28),Z1866,Z1866⟩,(R u57 Z3032 57),(R (R (R Z4795 u76 76) u90 90) u117 117)⟩,⟨⟨Z1041,(R Z6127 u24 24),Z1041,Z1041⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z7085 u28 28),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3380,Z4997⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z5397 u90 90),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1496,Z6432,Z1496,Z1496⟩,⟨(R u121 Z2547 121),(R (R Z7527 u28 28) u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3668⟩,⟨⟨Z515,(R Z5710 u106 106),Z515,Z515⟩,⟨Z1761,Z6713,Z1761,Z1761⟩,⟨(R u126 Z2815 126),Z7806,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4059 u90 90)⟩,⟨⟨Z779,(R Z5915 u28 28),Z779,Z779⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6875,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,Z3119,(R Z4852 u76 76)⟩,⟨⟨Z1109,Z6178,Z1109,Z1109⟩,⟨Z2206,(R Z7135 u28 28),Z2206,Z2206⟩,Z3433,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨Z271,Z5534,Z271,Z271⟩,⟨Z1606,(R (R Z6496 u24 24) u28 28),Z1606,Z1606⟩,⟨Z2608,(R Z7591 u28 28),Z2608,Z2608⟩,Z3733⟩,⟨⟨Z632,(R (R Z5759 u106 106) u107 107),Z632,Z632⟩,⟨Z1818,(R Z6769 u28 28),Z1818,Z1818⟩,(R u57 Z2940 57),(R Z4435 u107 107)⟩,⟨⟨(R u65 Z847 65),(R Z6014 u44 44),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1965,Z6895,Z1965,Z1965⟩,(R u126 Z3201 126),(R Z4884 u76 76)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z6244,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2342,(R Z7217 u28 28),Z2342,Z2342⟩,Z3475,(R (R (R Z5276 u63 63) u106 106) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5292,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z6264,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u126 Z2377 126),(R (R Z7253 u28 28) u44 44),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3509⟩,⟨⟨Z293,(R (R (R Z5550 u63 63) u106 106) u127 127),Z293,Z293⟩,⟨Z1637,(R Z6506 u24 24),Z1637,Z1637⟩,⟨Z2619,(R Z7596 u28 28),Z2619,Z2619⟩,Z3754⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R (R Z5773 u63 63) u106 106) u127 127),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1825,(R Z6783 u28 28),Z1825,Z1825⟩,(R u57 Z2945 57),(R (R (R Z4619 u63 63) u107 107) u127 127)⟩,⟨⟨Z869,Z6028,Z869,Z869⟩,⟨Z1972,Z6909,Z1972,Z1972⟩,(R u126 Z3206 126),(R (R (R Z4893 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6320,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2463,Z7390,Z2463,Z2463⟩,Z3595⟩,⟨⟨(R u1 Z395 1),(R (R Z5631 u63 63) u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u1 Z1675 1),(R Z6552 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2661,(R Z7725 u24 24),Z2661,Z2661⟩,Z3828⟩,⟨⟨Z686,(R (R (R Z5810 u63 63) u107 107) u127 127),Z686,Z686⟩,⟨Z1854,Z6828,Z1854,Z1854⟩,(R u121 Z2962 121),(R Z4749 u76 76)⟩,⟨⟨(R u91 Z958 91),Z6100,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u56 Z2038 56),(R Z7043 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3335,Z4967⟩⟩,⟨⟨⟨Z87,(R (R Z5377 u90 90) u106 106),Z87,Z87⟩,⟨(R u91 Z1393 91),Z6394,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2501,Z7496,Z2501,Z2501⟩,Z3642⟩,⟨⟨Z459,(R (R Z5668 u106 106) u117 117),Z459,Z459⟩,⟨Z1729,Z6636,Z1729,Z1729⟩,⟨Z2694,(R Z7761 u28 28),Z2694,Z2694⟩,Z3868⟩,⟨⟨(R u7 Z716 7),(R (R Z5852 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1879,Z6858,Z1879,Z1879⟩,(R (R Z3092 u44 44) u64 64),(R (R (R Z4825 u63 63) u76 76) u127 127)⟩,⟨⟨(R u87 Z1060 87),Z6134,(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R u57 Z2099 57),(R Z7114 u44 44),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3388,(R Z5015 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u126 Z1536 126),(R Z6452 u24 24),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2582 u54 54),(R Z7557 u44 44),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3689⟩,⟨⟨Z551,Z5730,Z551,Z551⟩,⟨Z1773,Z6726,Z1773,Z1773⟩,⟨(R u56 Z2826 56),Z7815,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4203⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),Z5980,(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨Z1937,Z6884,Z1937,Z1937⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4862 u76 76) u106 106)⟩,⟨⟨Z1116,(R Z6192 u24 24),Z1116,Z1116⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z7163 u44 44),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3445,(R Z5201 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5306 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1210 87),(R Z6280 u44 44),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u126 Z2390 126),Z7278,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3528⟩,⟨⟨(R Z298 u69 69),(R (R Z5565 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1643,(R Z6514 u24 24),Z1643,Z1643⟩,⟨Z2630,Z7625,Z2630,Z2630⟩,Z3763⟩,⟨⟨Z657,(R (R (R Z5782 u63 63) u106 106) u127 127),Z657,Z657⟩,⟨Z1834,(R Z6795 u24 24),Z1834,Z1834⟩,(R u121 Z2949 121),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u20 Z879 20),Z6044,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1976,(R Z6922 u28 28),Z1976,Z1976⟩,(R u126 Z3210 126),(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5358 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1370 91),Z6344,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2485,(R Z7413 u28 28),Z2485,Z2485⟩,Z3611⟩,⟨⟨(R u65 Z418 65),(R (R Z5637 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1695 65),(R Z6562 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,(R Z7743 u28 28),Z2665,Z2665⟩,Z3832⟩,⟨⟨Z693,(R (R Z5822 u63 63) u127 127),Z693,Z693⟩,⟨Z1858,(R Z6837 u24 24),Z1858,Z1858⟩,(R u62 (R u57 Z2970 57) 62),(R Z4778 u76 76)⟩,⟨⟨(R u20 Z980 20),Z6110,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u56 Z2047 56),Z7068,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3353,Z4977⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5382 u90 90) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1459,(R Z6408 u24 24),Z1459,Z1459⟩,⟨(R u57 Z2509 57),(R Z7515 u24 24),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3649⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5683 u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1744,Z6672,Z1744,Z1744⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7766 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3876⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1895,Z6864,Z1895,Z1895⟩,Z3102,(R (R Z4834 u76 76) u117 117)⟩,⟨⟨(R (R Z1097 u24 24) u30 30),Z6152,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u121 Z2128 121),(R Z7126 u24 24),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3415,(R (R (R Z5020 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨Z247,Z5516,Z247,Z247⟩,⟨Z1553,Z6468,Z1553,Z1553⟩,⟨Z2589,(R (R Z7578 u24 24) u28 28),Z2589,Z2589⟩,Z3707⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5742 u63 63) u127 127),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1790,Z6743,Z1790,Z1790⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),Z7835,(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,(R Z4259 u90 90)⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z5990 u28 28),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1951,Z6888,Z1951,Z1951⟩,(R u126 (R u121 Z3157 121) 126),(R (R (R (R Z4867 u63 63) u76 76) u106 106) u127 127)⟩,⟨⟨Z1123,(R Z6218 u44 44),Z1123,Z1123⟩,⟨Z2310,Z7175,Z2310,Z2310⟩,Z3454,Z5229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5330 u90 90) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1244 57),Z6294,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2425 u63 63),(R Z7322 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3564⟩,⟨⟨(R u7 Z336 7),(R (R Z5586 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1652,(R (R Z6520 u24 24) u44 44),Z1652,Z1652⟩,⟨Z2645,(R (R Z7689 u24 24) u28 28),Z2645,Z2645⟩,Z3780⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5794 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1846,Z6805,Z1846,Z1846⟩,(R u121 Z2954 121),(R Z4737 u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6058 u24 24),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z6957,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3315 u120 120) u127 127),(R (R Z4942 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5364 u90 90) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1377 91),(R Z6360 u24 24),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2490,(R Z7446 u28 28),Z2490,Z2490⟩,Z3617⟩,⟨⟨(R u65 Z427 65),(R (R Z5646 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1703 65),Z6580,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7749 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3854⟩,⟨⟨Z701,(R Z5833 u117 117),Z701,Z701⟩,⟨Z1862,(R Z6843 u28 28),Z1862,Z1862⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4792 u76 76) u90 90)⟩,⟨⟨Z1023,Z6116,Z1023,Z1023⟩,⟨(R (R Z2078 u72 72) u103 103),Z7077,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3373,Z4986⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5393 u90 90) u117 117),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1487,(R Z6412 u28 28),Z1487,Z1487⟩,⟨(R u121 Z2535 121),(R Z7523 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3661⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5701 u63 63) u127 127),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1757,(R Z6700 u44 44),Z1757,Z1757⟩,⟨Z2735,Z7801,Z2735,Z2735⟩,Z3881⟩,⟨⟨Z771,(R (R (R Z5871 u63 63) u117 117) u127 127),Z771,Z771⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z6870 u44 44),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,Z3116,(R Z4843 u76 76)⟩,⟨⟨Z1103,Z6172,Z1103,Z1103⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7132 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3427,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨Z268,Z5527,Z268,Z268⟩,⟨(R u91 Z1580 91),Z6484,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2602,(R Z7588 u28 28),Z2602,Z2602⟩,Z3713⟩,⟨⟨Z621,(R (R Z5752 u63 63) u127 127),Z621,Z621⟩,⟨(R (R Z1815 u67 67) u107 107),Z6757,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u57 Z2936 57),(R Z4383 u106 106)⟩,⟨⟨(R u65 Z840 65),Z6004,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1960,Z6892,Z1960,Z1960⟩,(R u126 Z3198 126),(R (R Z4879 u76 76) u117 117)⟩,⟨⟨Z1127,Z6232,Z1127,Z1127⟩,⟨(R Z2319 u46 46),(R Z7198 u44 44),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3470,Z5266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6308 u24 24),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z7355 u28 28),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3570⟩,⟨⟨(R u7 Z343 7),Z5606,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1659,(R Z6530 u24 24),Z1659,Z1659⟩,⟨Z2651,(R (R Z7695 u24 24) u28 28),Z2651,Z2651⟩,Z3805⟩,⟨⟨Z681,(R (R (R Z5801 u63 63) u107 107) u127 127),Z681,Z681⟩,⟨Z1850,(R Z6814 u44 44),Z1850,Z1850⟩,(R u121 Z2958 121),(R Z4743 u76 76)⟩,⟨⟨(R Z915 u90 90),Z6076,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1995 7),(R Z6978 u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3321,(R Z4947 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1389 91),Z6368,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2497,(R Z7452 u28 28),Z2497,Z2497⟩,Z3632⟩,⟨⟨Z440,(R (R Z5662 u63 63) u127 127),Z440,Z440⟩,⟨Z1723,Z6600,Z1723,Z1723⟩,⟨(R u20 Z2681 20),(R Z7753 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3862⟩,⟨⟨(R u7 Z707 7),(R (R Z5842 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1867,(R Z6847 u28 28),Z1867,Z1867⟩,(R u121 Z3046 121),(R (R Z4797 u76 76) u90 90)⟩,⟨⟨(R Z1046 u23 23),(R Z6128 u24 24),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2083,Z7093,Z2083,Z2083⟩,Z3382,(R (R Z5001 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z5402 u63 63) u90 90) u127 127),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1498,Z6440,Z1498,Z1498⟩,⟨(R u121 Z2548 121),(R Z7529 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3670⟩,⟨⟨(R Z517 u27 27),(R Z5715 u106 106),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1762 u106 106),(R Z6720 u24 24),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2816 126),(R Z7808 u44 44),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4071⟩,⟨⟨Z780,Z5958,Z780,Z780⟩,⟨Z1924,Z6876,Z1924,Z1924⟩,Z3120,(R Z4853 u76 76)⟩,⟨⟨Z1112,Z6180,Z1112,Z1112⟩,⟨Z2207,Z7146,Z2207,Z2207⟩,Z3434,(R (R (R Z5053 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨Z272,Z5536,Z272,Z272⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z6498 u24 24),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2610,(R Z7592 u28 28),Z2610,Z2610⟩,Z3737⟩,⟨⟨Z635,(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),Z635,Z635⟩,⟨Z1819,Z6771,Z1819,Z1819⟩,(R u57 Z2941 57),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z6016 u44 44),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1966,Z6896,Z1966,Z1966⟩,(R u126 Z3202 126),(R (R Z4885 u76 76) u117 117)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z6248,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2344,(R Z7234 u44 44),Z2344,Z2344⟩,Z3500,(R Z5279 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21395 ok21395)
