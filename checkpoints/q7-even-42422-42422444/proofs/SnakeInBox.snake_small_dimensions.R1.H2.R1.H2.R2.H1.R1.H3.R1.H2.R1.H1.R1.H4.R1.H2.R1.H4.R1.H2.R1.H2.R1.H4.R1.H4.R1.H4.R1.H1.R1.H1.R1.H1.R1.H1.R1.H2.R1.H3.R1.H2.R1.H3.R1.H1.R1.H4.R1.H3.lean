import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s19398 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119852807847976) (lf 90117) (lf 90117)) (node (lf 30239724216359) (lf 936857583540027404) (lf 30239724216359) (lf 30239724216359)) (lf 14027440272) (lf 3440955)) (node (node (lf 614411) (lf 864791189785149494) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 8191102054232423186464) (lf 7449600047) (lf 7449600047)) (lf 1859747) (lf 3391869)) (node (node (lf 12013756563) (lf 105558888251456) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 1044943977952362558) (lf 34638576050203) (lf 34638576050203)) (lf 16040911023) (lf 981886979388424199)) (node (node (lf 1302559) (lf 936833394015420424) (lf 1302559) (lf 1302559)) (lf 4765294659) (lf 3195149) (lf 7084387479601361141788))) (node (node (node (lf 1138823) (lf 126451891093544) (lf 1138823) (lf 1138823)) (node (lf 26940786663433) (lf 936836693355659284) (lf 26940786663433) (lf 26940786663433)) (lf 12618104422856248672326) (lf 3227975)) (node (node (lf 774704907479523466) (lf 1026920777310109750) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4362477609) (lf 127557308776480) (lf 4362477609) (lf 4362477609)) (lf 61029808136231) (lf 102263641554955)) (node (node (lf 10256777044239291965446) (lf 125351037075528) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 12953559197) (lf 1859763) (lf 9328836680)) (node (node (lf 14966579355) (lf 936853185225015304) (lf 14966579355) (lf 14966579355)) (lf 125357547602052) (lf 3227927) (lf 85769960620060))) (node (node (node (lf 1409392645) (lf 864785694508711980) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 7305631311597431685142) (lf 26941055131661) (lf 26941055131661)) (lf 6241869853) (lf 3490139)) (node (node (lf 1695879) (lf 8412580091001303466042) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 855785095410728998) (lf 3959873587) (lf 3959873587)) (lf 9076843046387410583718) (lf 102263909990440)) (node (node (lf 1269787) (lf 8053768268) (lf 1269787) (lf 1269787)) (lf 105015911309487) (lf 25233924214) (lf 119855827861590)) (node (node (lf 106113677893777) (lf 828743704692031500) (lf 106113677893777) (lf 106113677893777)) (lf 1663051) (lf 3195173) (lf 94562832187432))) (node (node (node (lf 319495) (lf 981879283209945132) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 936857584211116054) (lf 130303739076749) (lf 130303739076749)) (lf 122610177917086) (lf 3441009)) (node (node (lf 10805715081) (lf 981886979388653626) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091751) (lf 936857585955946544) (lf 105015777091751) (lf 105015777091751)) (lf 893029) (lf 981879282806915083)) (node (node (lf 18143888236565) (lf 1035947767908532314) (lf 18143888236565) (lf 18143888236565)) (lf 106115691421857) (lf 3187075) (lf 85768349745180)) (node (node (lf 6778298403) (lf 828750301761896460) (lf 6778298403) (lf 6778298403)) (lf 6375989319) (lf 3457325) (lf 102259413696552)))) (node (node (node (node (lf 155659) (lf 8053686312) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 127557308612620) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6107619411) (lf 3244351)) (node (node (lf 1663115) (lf 8486367065097252634678) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 7305703374689027883040) (lf 16040468655) (lf 16040468655)) (lf 1603336999258325028) (lf 3506557)) (node (node (lf 1946329107) (lf 105559559422016) (lf 1946329107) (lf 1946329107)) (node (lf 105016045559979) (lf 999913479773864006) (lf 105016045559979) (lf 105016045559979)) (lf 24696963120) (lf 1035930177937129530)) (node (node (lf 6375612447) (lf 828752500516749320) (lf 6375612447) (lf 6375612447)) (lf 14161584323) (lf 3211535) (lf 8043618171436002656284))) (node (node (node (lf 1204363) (lf 819749696624312364) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 8191102047635353419796) (lf 1400875) (lf 1400875)) (lf 12765570287955625001034) (lf 3424585)) (node (node (lf 647199) (lf 100063611895862) (lf 647199) (lf 647199)) (node (lf 106114751783085) (lf 1044926384021225508) (lf 106114751783085) (lf 106114751783085)) (lf 128108608643271) (lf 85770966990876)) (node (node (lf 1237141) (lf 125351037157448) (lf 1237141) (lf 1237141)) (lf 35738356244535) (lf 991351) (lf 125351037042699)) (node (node (lf 53328528793629) (lf 1044943974328483848) (lf 53328528793629) (lf 53328528793629)) (lf 56630687899719) (lf 3162395) (lf 1026906483658948636))) (node (node (node (lf 10000343173) (lf 94564443029548) (lf 10000343173) (lf 10000343173)) (node (lf 11068532857727317475340) (lf 7305658333195195957270) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1826911) (lf 3440993)) (node (node (lf 7600842271574581133446) (lf 102260353335354) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 936857585284857894) (lf 12550824099) (lf 12550824099)) (lf 1908966) (lf 9060401192)) (node (node (lf 102815008792731) (lf 125351037239372) (lf 102815008792731) (lf 102815008792731)) (lf 864796144299327646) (lf 25502253148) (lf 1035947767908483083)) (node (node (lf 2617548835) (lf 7453151215494289850380) (lf 2617548835) (lf 2617548835)) (lf 14698504387) (lf 3227943) (lf 94564442800168))) (node (node (node (lf 1368199) (lf 94566053838892) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 127557308694550) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 193520556818524) (lf 3359091)) (node (node (lf 14027071633) (lf 981886979791339578) (lf 14027071633) (lf 14027071633)) (node (lf 105015642742935) (lf 114361961480254) (lf 105015642742935) (lf 105015642742935)) (lf 7315693613) (lf 837769590141796363)) (node (node (lf 18143888187405) (lf 125352379449440) (lf 18143888187405) (lf 18143888187405)) (lf 141300197744817) (lf 3318163) (lf 774704902915325980)) (node (node (lf 6778363941) (lf 936838891842076684) (lf 6778363941) (lf 6778363941)) (lf 14027448519) (lf 3309873) (lf 1026922976333217832)))) (node (node (node (node (lf 548883) (lf 119853210615848) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 936831195797438484) (lf 127005875298467) (lf 127005875298467)) (lf 14698569923) (lf 3408193)) (node (node (lf 81000833945388945089052676) (lf 981884780365283382) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 7305766425083811184672) (lf 12819226791) (lf 12819226791)) (lf 128108474179749) (lf 3408255)) (node (node (lf 10537312403) (lf 8412697187890150195264) (lf 10537312403) (lf 10537312403)) (lf 855787295844221082) (lf 974899) (lf 105562176667712)) (node (node (lf 4228112407) (lf 8191102041038283653128) (lf 4228112407) (lf 4228112407)) (lf 15235342531) (lf 3326223) (lf 8043645193033766928412))) (node (node (node (lf 1597587) (lf 8043618180232095678508) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 127555698065428) (lf 11611234467) (lf 11611234467)) (lf 12765570287405265141786) (lf 3375437)) (node (node (lf 1302673) (lf 1026920777310273590) (lf 1302673) (lf 1302673)) (node (lf 97318457409680) (lf 1044931881579446308) (lf 97318457409680) (lf 97318457409680)) (lf 131407277777063) (lf 85766739034123)) (node (node (lf 1515671) (lf 1026940568519524424) (lf 1515671) (lf 1515671)) (lf 4228341815) (lf 974951) (lf 9329115208)) (node (node (lf 10625612834976808796176) (lf 8781650052977196253192) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 98531217821735768159698950) (lf 3293467) (lf 981870487116922908))) (node (node (node (lf 11074117765) (lf 981879282807177260) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 936845489583030294) (lf 97318390292621) (lf 97318390292621)) (lf 6510338135) (lf 3424613)) (node (node (lf 3288473613) (lf 1035930175722291258) (lf 3288473613) (lf 3288473613)) (node (lf 20669939732) (lf 127557308825638) (lf 20669939732) (lf 20669939732)) (lf 16040681643) (lf 9060679720)) (node (node (lf 120409073885339) (lf 1026940568519524438) (lf 120409073885339) (lf 120409073885339)) (lf 1581121) (lf 17181802684) (lf 8053850123)) (node (node (lf 11476967587) (lf 8781316788803793485836) (lf 11476967587) (lf 11476967587)) (lf 12249124496039062568972) (lf 3457321) (lf 864791188308672552))) (node (node (node (lf 9740205138888510980100) (lf 837769592020877366) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 7305631313796454940698) (lf 3288719399) (lf 3288719399)) (lf 6913040483) (lf 3424633)) (node (node (lf 1543675923) (lf 1035930175722487866) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 114362498351174) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15906676909) (lf 1035927978913873974)) (node (node (lf 10478164982626875817996) (lf 828739306377019400) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 106115288670369) (lf 3547567) (lf 6863008536317934354460)) (node (node (lf 125905692565637) (lf 1044926382410612748) (lf 125905692565637) (lf 125905692565637)) (lf 14966972619) (lf 3473717) (lf 105559559241768)))) (node (node (node (node (lf 1138821) (lf 125351037239336) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652230) (lf 936833394820726804) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 14094467220) (lf 3522881)) (node (node (lf 95118293049477) (lf 100063611781174) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416605737) (lf 936857584882204704) (lf 35737416605737) (lf 35737416605737)) (lf 1062975421309026468) (lf 3539327)) (node (node (lf 47832446984211) (lf 1035933474257371200) (lf 47832446984211) (lf 47832446984211)) (lf 12953559227) (lf 2023651) (lf 1026926274868150283)) (node (node (lf 12819112095) (lf 936845488643506184) (lf 12819112095) (lf 12819112095)) (lf 55530505183301) (lf 3277077) (lf 85767007830044))) (node (node (node (lf 872488965) (lf 864785691555921964) (lf 872488965) (lf 872488965)) (node (lf 12550758563) (lf 8191246162823429537812) (lf 12550758563) (lf 12550758563)) (lf 122060489179290) (lf 3359063)) (node (node (lf 1433739) (lf 864793387868880954) (lf 1433739) (lf 1433739)) (node (lf 450611) (lf 127557308809252) (lf 450611) (lf 450611)) (lf 135805726941383) (lf 85769960259595)) (node (node (lf 1319049) (lf 1035953265466703944) (lf 1319049) (lf 1319049)) (lf 106115691405495) (lf 7986798647) (lf 125351037075467)) (node (node (lf 106113677910173) (lf 6051198665889813790732) (lf 106113677910173) (lf 106113677910173)) (lf 1035941177349128326) (lf 3178785) (lf 1026906483659112476))) (node (node (node (lf 13221798021) (lf 94566053675052) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 114361558548502) (lf 97318390243469) (lf 97318390243469)) (lf 6376087583) (lf 3457383)) (node (node (lf 9731940489) (lf 102261024456762) (lf 9731940489) (lf 9731940489)) (node (lf 34638307581975) (lf 127555698294832) (lf 34638307581975) (lf 34638307581975)) (lf 130857723052202) (lf 864785690750451723)) (node (node (lf 8043618172539944263818) (lf 8053850198) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1441187619047604256) (lf 210014640521278) (lf 837755296490520604)) (node (node (lf 12013854883) (lf 828747003226963980) (lf 12013854883) (lf 12013854883)) (lf 1695823) (lf 3260715) (lf 100062001020968))) (node (node (node (lf 1138699) (lf 8486340043499488362550) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 7305649331493499338784) (lf 4228243499) (lf 4228243499)) (lf 15369789603) (lf 3539321)) (node (node (lf 10403094675) (lf 105559559307328) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 15570960568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 909359) (lf 102259413696523)) (node (node (lf 846764701413228692) (lf 5903633718300100444168) (lf 846764701413228692) (lf 846764701413228692)) (lf 7121298999747529801888) (lf 3227913) (lf 8043600157037493141532)) (node (node (lf 1026915284114751620) (lf 855785093665898508) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 16040845519) (lf 3424567) (lf 5771952168))))) (node (node (node (node (node (lf 155653) (lf 6443073576) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 1044943974596919308) (lf 56628540153895) (lf 56628540153895)) (lf 14027440272) (lf 3473723)) (node (node (lf 1155211) (lf 8043645207327418089526) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 7305676353091263610912) (lf 11879702699) (lf 11879702699)) (lf 1876069) (lf 3416479)) (node (node (lf 14161240211) (lf 1026926274868248640) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629418) (lf 127557309022270) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 131407076245678) (lf 981886982408585274)) (node (node (lf 2214846491) (lf 6125039683181291503624) (lf 2214846491) (lf 2214846491)) (lf 5033746499) (lf 3244301) (lf 837755297430192156))) (node (node (node (lf 1204359) (lf 819749695013699628) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 936838892378947604) (lf 26940786647049) (lf 26940786647049)) (lf 1794139) (lf 3260743)) (node (node (lf 774704907278172292) (lf 100063611813942) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288670225) (lf 1071971071261786144) (lf 3288670225) (lf 3288670225)) (lf 13208400242012121219142) (lf 105562176487435)) (node (node (lf 84023517546408279781031942) (lf 8053686344) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12684992669) (lf 1728691) (lf 119855827861576)) (node (node (lf 14966579351) (lf 936856483759947784) (lf 14966579351) (lf 14966579351)) (lf 47833655337027) (lf 3277079) (lf 85767678951452))) (node (node (node (lf 2483200005) (lf 94563100852268) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 936836693489877014) (lf 26941055082509) (lf 26941055082509)) (lf 6510321741) (lf 3539291)) (node (node (lf 1433759) (lf 8486367067296275890234) (lf 1433759) (lf 1433759)) (node (lf 12550856883) (lf 114361558679590) (lf 12550856883) (lf 12550856883)) (lf 9076870068535266164902) (lf 105557411561483)) (node (node (lf 50031738724379) (lf 119853210615884) (lf 50031738724379) (lf 50031738724379)) (lf 105015911309471) (lf 25233924214) (lf 8053768203)) (node (node (lf 12953329809) (lf 7010429357724455305228) (lf 12953329809) (lf 12953329809)) (lf 12175202411205714526218) (lf 3309861) (lf 94563100622888))) (node (node (node (lf 581639) (lf 8412697176895033917484) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 8191246163922941165590) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14966964382) (lf 3457393)) (node (node (lf 11879456905) (lf 102261024538682) (lf 11879456905) (lf 11879456905)) (node (lf 101717107859607) (lf 1044943977012838448) (lf 101717107859607) (lf 101717107859607)) (lf 893005) (lf 1026915279751708683)) (node (node (lf 18143888236557) (lf 119854821277786) (lf 18143888236557) (lf 18143888236557)) (lf 106115691389105) (lf 3195139) (lf 1026906483658653724)) (node (node (lf 3020234789) (lf 7010483400919983849484) (lf 3020234789) (lf 3020234789)) (lf 7449731143) (lf 3506477) (lf 102259682132008)))) (node (node (node (node (lf 286731) (lf 6443155496) (lf 286731) (lf 286731)) (node (lf 88859811084653856798556166) (lf 1071971069919608844) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1794259) (lf 3309887)) (node (node (lf 1155085) (lf 864791192066850870) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 891813892027105312) (lf 11745452199) (lf 11745452199)) (lf 1603340847750348836) (lf 3539325)) (node (node (lf 1243008891726479364) (lf 1026926274868330560) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 103916399583387) (lf 127557309087814) (lf 103916399583387) (lf 103916399583387)) (lf 24696946736) (lf 102262634921995)) (node (node (lf 2080595991) (lf 1044925282630533128) (lf 2080595991) (lf 2080595991)) (lf 15235326147) (lf 3244303) (lf 8486340029205837201436))) (node (node (node (lf 1335435) (lf 819749698234925100) (lf 1335435) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 7010555462912068419604) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 12765570287955625000986) (lf 3457353)) (node (node (lf 81605370723245044590002182) (lf 981884780768084022) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 828759099465662500) (lf 106114751766673) (lf 106114751766673)) (lf 128108608643239) (lf 774704906874748956)) (node (node (lf 1319063) (lf 126450683002952) (lf 1319063) (lf 1319063)) (lf 4362592315) (lf 8121147495) (lf 125353654517832)) (node (node (lf 53328528777233) (lf 936859782294880264) (lf 53328528777233) (lf 53328528777233)) (lf 47834057990211) (lf 3195163) (lf 1035913683047907356))) (node (node (node (lf 11074084997) (lf 1026915279751938092) (lf 11074084997) (lf 11074084997)) (node (lf 11068532859376786243596) (lf 936839992024809494) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 53332690034775) (lf 3490145)) (node (node (lf 1187857) (lf 981886979388538938) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 8191246172719034187814) (lf 12550824083) (lf 12550824083)) (lf 1908964) (lf 119855827861544)) (node (node (lf 120407194837147) (lf 8053850188) (lf 120407194837147) (lf 120407194837147)) (lf 864796144299262110) (lf 2105581) (lf 119854821228555)) (node (node (lf 2885984291) (lf 936830095748923404) (lf 2885984291) (lf 2885984291)) (lf 981897982089117834) (lf 3260711) (lf 1026915279751708712))) (node (node (node (lf 1630343) (lf 1026915281094344748) (lf 1630343) (lf 1630343)) (node (lf 8707709974640019669132) (lf 1071971070590697494) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1585320401457348640) (lf 3252619)) (node (node (lf 14027202705) (lf 8412697184591615311930) (lf 14027202705) (lf 14027202705)) (node (lf 135802505322663) (lf 999903583229689918) (lf 135802505322663) (lf 135802505322663)) (lf 7315497005) (lf 864791188308672523)) (node (node (lf 51129505521685) (lf 126451891093600) (lf 51129505521685) (lf 51129505521685)) (lf 141300197744801) (lf 3449251) (lf 8043555121041219354652)) (node (node (lf 6778298373) (lf 1044925282898968588) (lf 6778298373) (lf 6778298373)) (lf 14966989007) (lf 3375413) (lf 102262634922024)))) (node (node (node (node (lf 548899) (lf 1026940568519524392) (lf 548899) (lf 548899)) (node (lf 819750800901554310) (lf 828747003763834900) (lf 819750800901554310) (lf 819750800901554310)) (lf 14698569875) (lf 3440961)) (node (node (lf 81000834017446539126980612) (lf 100062001168438) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 936853186835628064) (lf 16040452263) (lf 16040452263)) (lf 130307497435301) (lf 3441023)) (node (node (lf 1286293) (lf 8486484164185122619456) (lf 1286293) (lf 1286293)) (lf 855787295844155546) (lf 811059) (lf 105558888153099)) (node (node (lf 6375596055) (lf 1044926382142177288) (lf 6375596055) (lf 6375596055)) (lf 8338874188302428700867) (lf 3178773) (lf 864776896805077020))) (node (node (node (lf 1597603) (lf 837764095133827116) (lf 1597603) (lf 1597603)) (node (lf 12550774955) (lf 936856484565254164) (lf 12550774955) (lf 12550774955)) (lf 122610245001371) (lf 3391821)) (node (node (lf 1433745) (lf 1035927976699232310) (lf 1433745) (lf 1433745)) (node (lf 105564995960976) (lf 114361558663204) (lf 105564995960976) (lf 105564995960976)) (lf 135805324288199) (lf 85770967367708)) (node (node (lf 1220745) (lf 119854821228616) (lf 1220745) (lf 1220745)) (lf 4228309039) (lf 974935) (lf 119852807847947)) (node (node (lf 10625756950164884652048) (lf 5534689831825006821388) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 113263053914246) (lf 3391773) (lf 8412697168098940895260))) (node (node (node (lf 13221601413) (lf 94564443062316) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577771) (lf 8781442895090918227990) (lf 130304007577771) (lf 130304007577771)) (lf 6510338127) (lf 3457381)) (node (node (lf 2214731785) (lf 102262635036730) (lf 2214731785) (lf 2214731785)) (node (lf 169328146415636) (lf 7305703380186586021930) (lf 169328146415636) (lf 169328146415636)) (lf 15235375275) (lf 8053391371)) (node (node (lf 120409073868947) (lf 119854821228630) (lf 120409073868947) (lf 120409073868947)) (lf 35738356162593) (lf 7449862207) (lf 125352379449355)) (node (node (lf 12013838499) (lf 828744804203675660) (lf 12013838499) (lf 12013838499)) (lf 12249124504285601153036) (lf 3162411) (lf 100060390408232))) (node (node (node (lf 79791760605864921497911300) (lf 8043618185729653817398) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228259887) (lf 936836693758312474) (lf 4228259887) (lf 4228259887)) (lf 15504023779) (lf 3449251)) (node (node (lf 1812111379) (lf 102262635233338) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 999907981276201030) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1957999) (lf 100063611633675)) (node (node (lf 10478164980977407000588) (lf 936825697433911304) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 141300197695665) (lf 3383707) (lf 7084369465202851627036)) (node (node (lf 94569074278532) (lf 1044928581433901068) (lf 94569074278532) (lf 94569074278532)) (lf 16040714443) (lf 3522869) (lf 1026926274868150312)))) (node (node (node (node (lf 1204357) (lf 126450683084840) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 828750302298767380) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 52232641470487) (lf 3547567)) (node (node (lf 6346382602072256233604) (lf 100061330112566) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288703017) (lf 8191246169420499304480) (lf 3288703017) (lf 3288703017)) (lf 1062977070777794724) (lf 85770966892555)) (node (node (lf 47832447049751) (lf 105561170116672) (lf 47832447049751) (lf 47832447049751)) (lf 12685107373) (lf 2023635) (lf 1035933476472012864)) (node (node (lf 14966595743) (lf 1044931879700398088) (lf 14966595743) (lf 14966595743)) (lf 42336097181701) (lf 3293461) (lf 85767678918684))) (node (node (node (lf 1409359877) (lf 8043645201829859950636) (lf 1409359877) (lf 1409359877)) (node (lf 6862972516324592599178) (lf 999913476418420756) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 120410617757850) (lf 3359067)) (node (node (lf 1695883) (lf 864793388808405050) (lf 1695883) (lf 1695883)) (node (lf 483379) (lf 828759099599880230) (lf 483379) (lf 483379)) (lf 9076870068535266394310) (lf 100059182333959)) (node (node (lf 1515681) (lf 125352379449416) (lf 1515681) (lf 1515681)) (lf 106115691405487) (lf 16577781943) (lf 126450682920971)) (node (node (lf 12953329823) (lf 6124985642184786214924) (lf 12953329823) (lf 12953329823)) (lf 40136939708425) (lf 3211553) (lf 85769960816668))) (node (node (node (lf 1105927) (lf 981879282807259180) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 999900282413105174) (lf 130304007577765) (lf 130304007577765)) (lf 14967062734) (lf 3285391)) (node (node (lf 10805715085) (lf 1026922976333365306) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578662) (lf 1071957878195994672) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 129757540335786) (lf 94562832187399)) (node (node (lf 8043618171440365453450) (lf 125352379449430) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 175926222913568) (lf 210014103650366) (lf 864776894657396764)) (node (node (lf 15235080355) (lf 7010456379322219577356) (lf 15235080355) (lf 15235080355)) (lf 5302214727) (lf 3309867) (lf 1026920777309929512))) (node (node (node (lf 106507) (lf 837769594302578742) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 936838893184253984) (lf 7449468971) (lf 7449468971)) (lf 1892579) (lf 3187075)) (node (node (lf 12013707411) (lf 1026926274868215872) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 130855843856494) (lf 12953526455) (lf 12953526455)) (lf 7449927759) (lf 102259682131979)) (node (node (lf 846764701413228684) (lf 6124994647185017716744) (lf 846764701413228684) (lf 846764701413228684)) (lf 9445602264933595545776) (lf 3260681) (lf 819740900531290140)) (node (node (lf 125355869642884) (lf 114361558466572) (lf 125355869642884) (lf 125355869642884)) (lf 1712334) (lf 3522871) (lf 119852807815208))))) (node (node (node (node (node (lf 286725) (lf 125351037075496) (lf 286725) (lf 286725)) (node (lf 30239724199971) (lf 1044946173620207628) (lf 30239724199971) (lf 30239724199971)) (lf 1712272) (lf 3522875)) (node (node (lf 1269899) (lf 864791190456238134) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 828759099197227040) (lf 11879702695) (lf 11879702695)) (lf 1603340847750594628) (lf 3441021)) (node (node (lf 7748434236364146507923) (lf 105561169952832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629402) (lf 999913479639646276) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 24696963180) (lf 102263910301754)) (node (node (lf 2214846487) (lf 7305631303900850290696) (lf 2214846487) (lf 2214846487)) (lf 13356277955) (lf 3293453) (lf 837755297698627612))) (node (node (node (lf 1335431) (lf 819749695282135084) (lf 1335431) (lf 1335431)) (node (lf 1333091880732508196) (lf 7231871355800711905300) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 52233044189211) (lf 3293511)) (node (node (lf 253963) (lf 100062001283126) (lf 253963) (lf 253963)) (node (lf 4362477585) (lf 828753601907441700) (lf 4362477585) (lf 4362477585)) (lf 13208400242012121219110) (lf 9060401163)) (node (node (lf 10671546515) (lf 119852807929928) (lf 10671546515) (lf 10671546515)) (lf 864795044787617948) (lf 135255098540210) (lf 119852807815179)) (node (node (lf 14966841503) (lf 936857583271591944) (lf 14966841503) (lf 14966841503)) (lf 56629748359235) (lf 3293463) (lf 981870486714155036))) (node (node (node (lf 4630683653) (lf 94563771940908) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786292772) (lf 1044923084546768918) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 6510321693) (lf 3318163)) (node (node (lf 1695903) (lf 864793391090106426) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 999900283486847014) (lf 12282388643) (lf 12282388643)) (lf 9076870067985174806694) (lf 9328721960)) (node (node (lf 85232590831888008332066826) (lf 1026940568519524428) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 7084410014100092207262) (lf 3080313) (lf 119856096346202)) (node (node (lf 864779649745649808) (lf 7231790286609372577804) (lf 864779649745649808) (lf 864779649745649808)) (lf 12175256455500754599946) (lf 3162407) (lf 94563771711528))) (node (node (node (lf 1122439) (lf 981879284820557868) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486564) (lf 1044943975268007958) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 122610177917086) (lf 3482023)) (node (node (lf 14026940553) (lf 1026922976333447226) (lf 14026940553) (lf 14026940553)) (node (lf 135802102669479) (lf 127557308907568) (lf 135802102669479) (lf 135802102669479)) (lf 892973) (lf 94566053412875)) (node (node (lf 15944730714125) (lf 8486529214475047567450) (lf 15944730714125) (lf 15944730714125)) (lf 106115691389089) (lf 3227907) (lf 85769960357916)) (node (node (lf 55528357437477) (lf 7305631306099873546252) (lf 55528357437477) (lf 55528357437477)) (lf 7449862223) (lf 3522861) (lf 981886979388424232)))) (node (node (node (node (lf 548875) (lf 125351037157416) (lf 548875) (lf 548875)) (node (lf 88859811120685952419553286) (lf 1071984264059142156) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1728707) (lf 3350935)) (node (node (lf 42334217805837) (lf 100060658991158) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226795) (lf 114361558630432) (lf 12819226795) (lf 12819226795)) (lf 125909316706469) (lf 3359103)) (node (node (lf 10537312403) (lf 105561170034752) (lf 10537312403) (lf 10537312403)) (node (lf 105015911211163) (lf 127558248693854) (lf 105015911211163) (lf 105015911211163)) (lf 974947) (lf 105562176553024)) (node (node (lf 4228112411) (lf 828753600028393480) (lf 4228112411) (lf 4228112411)) (lf 13624729795) (lf 3260687) (lf 837755300651417628))) (node (node (node (lf 1597579) (lf 837764093523214380) (lf 1597579) (lf 1597579)) (node (lf 10994466657705893576714) (lf 7231916391796985692180) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 12765570287955624935450) (lf 3195211)) (node (node (lf 1187979) (lf 8412697182392592056374) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 936845490522554404) (lf 864788446912544912) (lf 864788446912544912)) (lf 135805726957799) (lf 837755301658050588)) (node (node (lf 12416376969) (lf 8053768264) (lf 12416376969) (lf 12416376969)) (lf 4362592311) (lf 8121147479) (lf 126452897726536)) (node (node (lf 53330676293661) (lf 999913475613114376) (lf 53330676293661) (lf 53330676293661)) (lf 98531217785703672605851654) (lf 3244315) (lf 85769960652828))) (node (node (node (lf 13221568645) (lf 94566053642284) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 8191102048734865047574) (lf 97318390292645) (lf 97318390292645)) (lf 6510338139) (lf 3514795)) (node (node (lf 1140957193) (lf 102261024423994) (lf 1140957193) (lf 1140957193)) (node (lf 837769598262853778) (lf 1044943976341749798) (lf 837769598262853778) (lf 837769598262853778)) (lf 16040960227) (lf 9060483112)) (node (node (lf 102814874558611) (lf 125352379449420) (lf 102814874558611) (lf 102814874558611)) (lf 864796144030826654) (lf 2105533) (lf 125351037239307)) (node (node (lf 2886000675) (lf 8191020978444014092300) (lf 2886000675) (lf 2886000675)) (lf 12249124504285601153092) (lf 3309863) (lf 94566053412904))) (node (node (node (lf 1122313) (lf 837769591081353270) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488437388) (lf 828750302701420570) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 193520556802080) (lf 3375481)) (node (node (lf 7674638256168252833928) (lf 981886981401952314) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135801968320663) (lf 1071961177267748926) (lf 135801968320663) (lf 135801968320663)) (lf 1941733) (lf 100064618414134)) (node (node (lf 51129505521677) (lf 5460866824533992112136) (lf 51129505521677) (lf 51129505521677)) (lf 106115557171377) (lf 3482023) (lf 774704904257503260)) (node (node (lf 88255274378863047984037892) (lf 828753600296828940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 16040730831) (lf 3391797) (lf 105557948629032)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035947767908483112) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 7010456383720266088468) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1728709) (lf 3473729)) (node (node (lf 81000834017453136398098442) (lf 1026920777310076982) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040583343) (lf 7305793446681575456800) (lf 16040583343) (lf 16040583343)) (lf 1062977070778040516) (lf 3473791)) (node (node (lf 1220741) (lf 981890279936835648) (lf 1220741) (lf 1220741)) (lf 846779546229620890) (lf 679987) (lf 981890277923356683)) (node (node (lf 6375858207) (lf 936842190108573704) (lf 6375858207) (lf 6375858207)) (lf 1613893) (lf 3195157) (lf 8412580074508629049372))) (node (node (node (lf 7158066364012550996100) (lf 837764096744439852) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 1044942875622146068) (lf 11745452195) (lf 11745452195)) (lf 122060489244874) (lf 3457357)) (node (node (lf 1695889) (lf 100063611977782) (lf 1695889) (lf 1695889)) (node (lf 105564995944592) (lf 127555698196516) (lf 105564995944592) (lf 105564995944592)) (lf 128108608413863) (lf 981870490002604060)) (node (node (lf 1515669) (lf 125351037239368) (lf 1515669) (lf 1515669)) (lf 4228309023) (lf 974903) (lf 119856096297036)) (node (node (lf 10625756967207516225552) (lf 5682263784414951669772) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 126457193447558) (lf 3490077) (lf 8486484144393913319452))) (node (node (node (lf 11074183301) (lf 1026915279751970860) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 855785094336987158) (lf 95119232770189) (lf 95119232770189)) (lf 6510338079) (lf 3539301)) (node (node (lf 3288473609) (lf 102260353368122) (lf 3288473609) (lf 3288473609)) (node (lf 20669825044) (lf 936857585553293354) (lf 20669825044) (lf 20669825044)) (lf 130857723248842) (lf 819749693805658123)) (node (node (lf 6862900449933387776138) (lf 125351037239382) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 175926223028272) (lf 210014640652382) (lf 126451891093515)) (node (node (lf 15235063971) (lf 936831195260567564) (lf 15235063971) (lf 15235063971)) (lf 100344827939107644646129676) (lf 3195179) (lf 100060658843688))) (node (node (node (lf 9740205152083120300038) (lf 837769592691966006) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7449485359) (lf 114361558581274) (lf 7449485359) (lf 7449485359)) (lf 1876195) (lf 3473785)) (node (node (lf 5570207763) (lf 105558888218688) (lf 5570207763) (lf 5570207763)) (node (lf 9076626847213796245654) (lf 127556637884486) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 909415) (lf 864793387331960843)) (node (node (lf 88521223397517) (lf 936830095480487944) (lf 88521223397517) (lf 88521223397517)) (lf 141300197695649) (lf 3178761) (lf 819740898920677404)) (node (node (lf 125355869642914) (lf 828759097855049740) (lf 125355869642914) (lf 125355869642914)) (lf 14966972615) (lf 3359031) (lf 105561169854504)))) (node (node (node (node (lf 1335429) (lf 8053850152) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 7010483405318030360596) (lf 26940786663461) (lf 26940786663461)) (lf 47834326425623) (lf 3162439)) (node (node (lf 702640716170477700) (lf 981884780365316150) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4362477613) (lf 1044943975939096608) (lf 4362477613) (lf 4362477613)) (lf 1892455) (lf 9060024331)) (node (node (lf 10256632915856606773254) (lf 5771984968) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12685107357) (lf 2023603) (lf 105561169854475)) (node (node (lf 10671579287) (lf 855785093397463048) (lf 10671579287) (lf 10671579287)) (lf 15369543875) (lf 3162391) (lf 85768350007324))) (node (node (node (lf 2483101701) (lf 864785692898099244) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 127557308678164) (lf 1417261) (lf 1417261)) (lf 6510321755) (lf 3391835)) (node (node (lf 1302663) (lf 8043645209526441345082) (lf 1302663) (lf 1302663)) (node (lf 417827) (lf 936845490656772134) (lf 417827) (lf 417827)) (lf 9076870068535266394278) (lf 100059182333963)) (node (node (lf 1515657) (lf 125351037157452) (lf 1515657) (lf 1515657)) (lf 106115691405471) (lf 16577773750) (lf 8053686283)) (node (node (lf 10805813393) (lf 6272559594774731063308) (lf 10805813393) (lf 10805813393)) (lf 180324806475844) (lf 3244321) (lf 819749693805658152))) (node (node (node (lf 73735) (lf 94564443144236) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 127555698081814) (lf 130304007577741) (lf 130304007577741)) (lf 122610177917086) (lf 3375473)) (node (node (lf 11879456909) (lf 1035930175722324026) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 7305766433879904206896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 130857051963562) (lf 94563100622859)) (node (node (lf 8043618172539877081226) (lf 126451891093590) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 106115691421881) (lf 2105536) (lf 85767007567900)) (node (node (lf 8338730055520019054755) (lf 7305604284502109274124) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6375989323) (lf 3391789) (lf 100063611633704))) (node (node (node (lf 221195) (lf 864791188845625398) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 7305658338692754096160) (lf 4228243495) (lf 4228243495)) (lf 15504007331) (lf 3219847)) (node (node (lf 10403111059) (lf 1035933474257174592) (lf 10403111059) (lf 10403111059)) (node (lf 12886417590) (lf 127558248497246) (lf 12886417590) (lf 12886417590)) (lf 7449927727) (lf 102263641784378)) (node (node (lf 846763051944411276) (lf 7305586267904576503816) (lf 846763051944411276) (lf 846763051944411276)) (lf 9445602264933595545760) (lf 3293449) (lf 8412535038512355262492)) (node (node (lf 1368103) (lf 127555697999884) (lf 1368103) (lf 1368103)) (lf 14027440272) (lf 3359035) (lf 125351037042728))))) (node (node (node (node (node (lf 548869) (lf 126450682921000) (lf 548869) (lf 548869)) (node (lf 56628540203047) (lf 999913475881549836) (lf 56628540203047) (lf 56628540203047)) (lf 1728595) (lf 3162431)) (node (node (lf 1400971) (lf 8412580088802280210486) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 7010555469509138186272) (lf 12819243183) (lf 12819243183)) (lf 1603340847750594596) (lf 3473789)) (node (node (lf 1220629) (lf 981890277923536960) (lf 1220629) (lf 1220629)) (node (lf 1414162721943142426) (lf 127557309071428) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 202317522370608) (lf 1026922976333217803)) (node (node (lf 4228128799) (lf 936836692550352904) (lf 4228128799) (lf 4228128799)) (lf 13624713411) (lf 3162383) (lf 837755298369716252))) (node (node (node (lf 1597575) (lf 8043600165833586163756) (lf 1597575) (lf 1597575)) (node (lf 1333091880732491784) (lf 936839991890591764) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 52232909840411) (lf 3342663)) (node (node (lf 385055) (lf 1026920777310191670) (lf 385055) (lf 385055)) (node (lf 91880723694654925561987088) (lf 936839992964333604) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 131407277777123) (lf 9060679691)) (node (node (lf 819742003734659206) (lf 6443155528) (lf 819742003734659206) (lf 819742003734659206)) (lf 1564735) (lf 2023543) (lf 9060483144)) (node (node (lf 1318945) (lf 8191246156226359771144) (lf 1318945) (lf 1318945)) (lf 47834058006599) (lf 3326231) (lf 85768350040092))) (node (node (node (lf 9463472261) (lf 981879282807144492) (lf 9463472261) (lf 9463472261)) (node (lf 11068532859376786292748) (lf 936838892513165334) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 6241755165) (lf 3408225)) (node (node (lf 1695919) (lf 102259682246714) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 936856485773213734) (lf 12282388627) (lf 12282388627)) (lf 15638249700) (lf 9060319272)) (node (node (lf 85232590957989897410068490) (lf 119854821228620) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 864796144299327662) (lf 893021) (lf 1026940568519524363)) (node (node (lf 1335331) (lf 7305577262904345001996) (lf 1335331) (lf 1335331)) (lf 14698537163) (lf 3211559) (lf 981879282806915112))) (node (node (node (lf 1237127) (lf 1026915279752134700) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 999913476552638486) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 53332690051105) (lf 3539313)) (node (node (lf 11879587985) (lf 102262635151418) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841255) (lf 891817192172601406) (lf 105015642841255) (lf 105015642841255)) (lf 7315693645) (lf 94567329103916)) (node (node (lf 51129237069845) (lf 1026940569861783642) (lf 51129237069845) (lf 51129237069845)) (lf 141300197744825) (lf 3285391) (lf 7084324429206577840156)) (node (node (lf 6778331173) (lf 936836692818788364) (lf 6778331173) (lf 6778331173)) (lf 14027448523) (lf 3178801) (lf 102261024309288)))) (node (node (node (node (lf 286739) (lf 8053768232) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 7231799298206673846292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1728659) (lf 3375425)) (node (node (lf 80999653353768227677749252) (lf 100061330079798) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 127555698163744) (lf 16040452267) (lf 16040452267)) (lf 130307766132933) (lf 3383707)) (node (node (lf 1220755) (lf 981890278326222912) (lf 1220755) (lf 1220755)) (lf 855787295844221098) (lf 974931) (lf 105558217064459)) (node (node (lf 6375596059) (lf 936839991085285384) (lf 6375596059) (lf 6375596059)) (lf 14161600707) (lf 3293455) (lf 864776895194464284))) (node (node (node (lf 1335443) (lf 837764093791649836) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 114361558532116) (lf 102815948431523) (lf 102815948431523)) (lf 12765561280206010400794) (lf 3342667)) (node (node (lf 1187975) (lf 981884782378696758) (lf 1187975) (lf 1187975)) (node (lf 105564995961004) (lf 8191147092427720228900) (lf 105564995961004) (lf 105564995961004)) (lf 131407277777095) (lf 85770967253020)) (node (node (lf 1237129) (lf 119853210615880) (lf 1237129) (lf 1237129)) (lf 4362592287) (lf 8121147447) (lf 9060679752)) (node (node (lf 53330676293649) (lf 127557308579848) (lf 53330676293649) (lf 53330676293649)) (lf 98531217821735768226848774) (lf 3277083) (lf 981870486714236956))) (node (node (node (lf 10000375941) (lf 94563771973676) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511147) (lf 7010555464011580047382) (lf 103915728511147) (lf 103915728511147)) (lf 53332690001999) (lf 3391845)) (node (node (lf 2214731789) (lf 1026922976333332538) (lf 2214731789) (lf 2214731789)) (node (lf 20669939748) (lf 999913477626380326) (lf 20669939748) (lf 20669939748)) (lf 16040878251) (lf 9328918568)) (node (node (lf 120407060603027) (lf 126451891093580) (lf 120407060603027) (lf 120407060603027)) (lf 860289795624386718) (lf 1941693) (lf 126450683084811)) (node (node (lf 11208532131) (lf 1044916486805815308) (lf 11208532131) (lf 11208532131)) (lf 12249052438445024641036) (lf 3424553) (lf 837769590141796392))) (node (node (node (lf 9740061023700435124228) (lf 837769591349788726) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433647) (lf 7010483408616565243930) (lf 1433647) (lf 1433647)) (lf 1859683) (lf 3408249)) (node (node (lf 1204243) (lf 1026922976333529146) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 114362364133444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1941677) (lf 100060658843659)) (node (node (lf 51129237020685) (lf 5534653800828964536328) (lf 51129237020685) (lf 51129237020685)) (lf 106115557105825) (lf 3514795) (lf 774704905868115996)) (node (node (lf 125905692565667) (lf 936839991353720844) (lf 125905692565667) (lf 125905692565667)) (lf 13893198023) (lf 3424565) (lf 981890277923356712)))) (node (node (node (node (lf 1106053) (lf 119854821228584) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 7305604288900155785236) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1613973) (lf 3506497)) (node (node (lf 95118293082253) (lf 1035927976699035702) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 936856485370560544) (lf 1450033) (lf 1450033)) (lf 1062977070778040484) (lf 3506559)) (node (node (lf 10537312389) (lf 1026926274868412480) (lf 10537312389) (lf 10537312389)) (lf 855786745484361882) (lf 1666396739890462770) (lf 981890281211904064)) (node (node (lf 10805829787) (lf 828759097586614280) (lf 10805829787) (lf 10805829787)) (lf 42336097181763) (lf 3227925) (lf 864776898415689756))) (node (node (node (lf 1089541) (lf 864785691287486508) (lf 1089541) (lf 1089541)) (node (lf 12550791339) (lf 936857584076898324) (lf 12550791339) (lf 12550791339)) (lf 122060489244826) (lf 3490125)) (node (node (lf 1302667) (lf 8486529194683838267446) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 936857585150640164) (lf 1466419) (lf 1466419)) (lf 131407143526567) (lf 1035913683047514123)) (node (node (lf 12416458889) (lf 8053850184) (lf 12416458889) (lf 12416458889)) (lf 96111964126363120197550110) (lf 7986798679) (lf 9328918604)) (node (node (lf 10805829789) (lf 5903624713299868942348) (lf 10805829789) (lf 10805829789)) (lf 126457663250566) (lf 3522845) (lf 981870488727535644))) (node (node (node (lf 13221666949) (lf 1035922479140929580) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059277) (lf 882806692101259286) (lf 103915460059277) (lf 103915460059277)) (lf 6376087639) (lf 3424615)) (node (node (lf 3288604689) (lf 981886979388571706) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 114361558761520) (lf 1499191) (lf 1499191)) (lf 130857723248810) (lf 837764092583575563)) (node (node (lf 8043492070650799079562) (lf 126450683084886) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 175926223028256) (lf 210014640652350) (lf 819740897712603164)) (node (node (lf 11476983971) (lf 6272586616372495335436) (lf 11476983971) (lf 11476983971)) (lf 12249124504285601103884) (lf 3244331) (lf 981884780365135912))) (node (node (node (lf 79174032212100) (lf 8412553067204515938358) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 936857584479551514) (lf 3154468903) (lf 3154468903)) (lf 15369789635) (lf 3506553)) (node (node (lf 1812127763) (lf 981890277923422272) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 122059750834270) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 909391) (lf 102263641669690)) (node (node (lf 86322065875085) (lf 8191020976244990836744) (lf 86322065875085) (lf 86322065875085)) (lf 141300197630113) (lf 3211529) (lf 819740899189112860)) (node (node (lf 125355399856260) (lf 7010555458514021908492) (lf 125355399856260) (lf 125355399856260)) (lf 16040714439) (lf 3408183) (lf 5100863528)))) (node (node (node (node (lf 1597573) (lf 125352379449384) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 7305631310497920057364) (lf 22542605918217) (lf 22542605918217)) (lf 52232641372183) (lf 3211591)) (node (node (lf 774698310208405636) (lf 100062001201206) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288702993) (lf 999913477223727136) (lf 3288702993) (lf 3288702993)) (lf 61029808365639) (lf 100064618266635)) (node (node (lf 10256777031044682629126) (lf 6443073608) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12953559213) (lf 1859795) (lf 9060401224)) (node (node (lf 12819095707) (lf 114361558433800) (lf 12819095707) (lf 12819095707)) (lf 15369543813) (lf 3211543) (lf 1026906483658915868))) (node (node (node (lf 4630585349) (lf 8412580083304722071596) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 1071971070456479764) (lf 26941055131685) (lf 26941055131685)) (lf 6241869901) (lf 3440987)) (node (node (lf 1433735) (lf 864793389479493690) (lf 1433735) (lf 1433735)) (node (lf 417811) (lf 1044931881713664038) (lf 417811) (lf 417811)) (lf 8781695141208057757862) (lf 102258474024971)) (node (node (lf 828750302433935496) (lf 126450683002956) (lf 828750302433935496) (lf 828750302433935496)) (lf 106115691372703) (lf 25233924214) (lf 9329115212)) (node (node (lf 12953329821) (lf 6493920523659648335884) (lf 12953329821) (lf 12953329821)) (lf 180324806459400) (lf 3277089) (lf 864785690750451752))) (node (node (node (lf 188423) (lf 94566053756972) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 936856484699471894) (lf 103915460010125) (lf 103915460010125)) (lf 14967062686) (lf 3408241)) (node (node (lf 14026940557) (lf 102262635069498) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 936856486444302384) (lf 101717107957927) (lf 101717107957927)) (lf 1941613) (lf 981879285827190828)) (node (node (lf 1286173) (lf 1026940568519573594) (lf 1286173) (lf 1286173)) (lf 106115691421873) (lf 3162371) (lf 981870486713860124)) (node (node (lf 1351717) (lf 936833394283855884) (lf 1351717) (lf 1351717)) (lf 7449731147) (lf 3440941) (lf 864793387331960872))) (node (node (node (lf 352267) (lf 864791189114060854) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 936839992695898144) (lf 7449468967) (lf 7449468967)) (lf 1859779) (lf 3375485)) (node (node (lf 14161207443) (lf 105561169920064) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 936857586895470654) (lf 1531963) (lf 1531963)) (lf 16040911055) (lf 102260353220619)) (node (node (lf 846764701413179532) (lf 936831194992132104) (lf 846764701413179532) (lf 846764701413179532)) (lf 9445602264933327044768) (lf 3178765) (lf 819740902141902876)) (node (node (lf 30239321546787) (lf 936856484028383244) (lf 30239321546787) (lf 30239321546787)) (lf 14027440272) (lf 3391803) (lf 8053653544))))))
set_option maxRecDepth 524288 in
private def p19398 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18a633986288bf319cc2fc45cf8ce6173a326c6730ca118ce34186808c371a0c31945dd8d0617722d9c6830b65005633580148b2f19ac2cb45878cf6161a2afc67b0abd186630d86188c0b186c30245f38c3617ca2f2c61b0bc916de30d85b68c97193432546418c9a190231bc64d0c6d16d632685b48ca7199432c46358cca18d2315c6650c55191633286528a2f1a3c28b45c38c8a170a2dfc65b0b7d158e33e85628b8319f42e045498d161522342c6890a911a0634085488cd31a1c2a445658d0a152228bc6690a2d00562b280148ac7158c00a455f8abe00525cec0d300ba2e725fdc301031a09e419b4b7f81ee017c5bf4bb380d22eca5acc08716b12fe60748b3e879702241e540a38106028a04fc083013d084e0348212843701a410d421780d2085a10ac0690429086603482188477021c11d4b2d810e2cb2093c067024d0276041809c8137020c04d40a18106028258dc0851635055e042815682ab02140aa415b810a056a1dac06b07690ede03583b6968b0e345a24077809601da5fbc0e5171516562bb867d0b2a042a1c9c47707252e765ce806e97eb08f40f94bf388fe00d25f8c5f10bc319942f04b9581aa2e525dcc0b30a0518be24883a0877301ac1dc460b8336118a2d7cbb90b5d0dfe322860a86f30dfc2a683788c1b183431745a98cf616a25f7c0f102392fb604281a117a1163605880b508c902ae2c680aa97d703ac1f480c897a303ac3c0c3eb01911dc63b8832d0f01168614482b28b33196c2cc458b80ba02ac02e858b0cd616845e8811c97d30d4c0d84be78c3a15d25f2c5ab0c3d2f8e1c183c48ad315a40554bdf81d62f7a5f0c61f0c5b19f43164bdf810e0a0c0644b8381562e0c08f4bdd80d20a140644bdb816a031c1584bd985b2003a049c03901252f5e05a82b297ab15e42eb45918b2202aa5e9c05d023d2f4616b82128b0f161c05541fb83f6082a3e7c32b0f9d2de602e821f007a01ba2e6c0d3044209c4007c05d171a19142e68209001e00145bc4b8d80ba15f42d28b8c8ad315a41064bcf847a0ab25bdc01501562dec2b145db8c8a176a313c60d0c4d2f360288255179707440f945898b1202aa5cecb9d036108ae180822a979310f4204844b08552f1e03f822a978b2ebc5e1c2250ba219d25e0c29906b52efe1958354977b1a442ffc6830bfd2eee02e80d3030a06c408e8b850b792ee632d85d89703020c06e825917012ede3388612976b016420c4bb3850a084a5d8c5410a9219bc34186808ba319942e84baf8a5215025d6c6910c7b1a0c31e4bab85420d52338c6730ce1163e2c780aa96c70aec16845fd96c617f25d4c53308a215625d3c2bb059d2e96160833106091a36347868d16d52e8e15d83050bfa1a3c33685409743073c0f94b9985762e622e9c67b0ba52e7e0e684a1041d172633585c8973b16f42bcc66b0af12e56030822117292e6e02f80ab1706048a5ccc2cf03b60c125cbc68f0bf92da65b48540972b00ec03745818cfa1602597c5170a922cbc3344b918ae615625c0c0510135175603f8061039a2e4411685c70b8b19f42ea4569970217222b0c0611721001e2e285cd0ac215a42ba8625000d2e4e2c580aa800f001c03946218cd618825c8c1cd04152e3e1c1841f07612e36037800302392e2e0258b3a971302241f380c8970f2e0c05545678ace02aa5c2c66b0b412e0e2d08b818cd6162a2b3c5670b1917a62b485e8800f001c1d6459d8cf616725b7c06f01562dbc2ba45a38cb616ba2b3c5670b4604725bacb750b892dfe0c5811c96fb19ec2e245ab8cfa16aa30ec67b0c392dee33e858882b302140ac45cb8b46196c2e54b79823a01bc5bbc59d16eb19ec2ba4b738cfa16525b8c5690b9907ee2e680ab0ad2163a0fac1f5003a07ea2f3c2a70156179c5b7c67b0b0d2db60348291039e084a331c5070adb15b43314b1f963e14fa590c06b070a0ed233fc01f006607ca2fdc5570ae71a342b985eb8cfe15220aec08502b90d262948b20868f0d2406183468ae315c42fd41db8bd617f20ecc1d903b614925b5c5290ab12d765ae85fc96d319bc2f6c6830bd915ae338856b0c260d525b3c29706a9185e29b83a9084115be325856f0c2e0d5a5b2cb4700692d8e2b9860e96c314d42ac45f58d1e17d25afc1bd1693044c0bc45eb8d1e17aa2f7c549169217ba31dc68f0c752d76347866c8c731a3c31c4b5b8ce617ba5acc28d04752d5e2aa85050d1a1a3c32e4b558a7e101623486710ce619221fdc3fb016a10125a9c535065a0b6a5a8c1d303a20c5222fc38d08bd2d3e18d83148c0f19ec30343b380d60eca5a6c6230967196c2d144a9895212cc2924b4b8176030401a4b498ce61a125a3c1d303aa14925a2c06b07de0eca5a1c3f901912d0605780bd03892cfe1f58402967b0acc06181c480ef019407180769677019403b4b3981ce0dc41594b378512140a22fc08907de0f2a22dc45f018a116a59ac54906aa1a04341861096670c8c2a84b3186421542214c4290a9218ec597c68f0cfd2cb60eb823a965715042438b298cde193e341864e964f0914592c5490bc219943434b23887a10aa590c5410aae2c7e3368b1d8d1e1a3258dc10302ad150e2978542963310342078034962f139414e850a962b0b041948302962710f4225840908512c46271844307992c3e14e84e50489) (ReplayFast.packedGroup 6 0x343e18e8d0e9a3b10f45c84c1d8572307268dc2a106b534660348065131e2a9c1118abc99a7321c66982ce9a2f030405e84629a2b13d42aa4d138c321a62688c21d1335343e0a881789a1b02fc05782b29a1701a403289af15a2087c55c4aab8442087c5554d09802e00940fb4d07818202bc2014c49830e3122682c27103f5001e003820a81f7040407d81789a070724680c27f041533fe5a583b899fb0fdc1dc4cfb870e0f2a67cc31d0aa1109e213814699ef01fc03e8995061a2602091c18b01ee048a67ac277041d33ce0c8812281b3036459d4cf1873e015424c4c8986323222242c66f0c9e1212677c52b0a7d33b62738cec85a7144c1694ced87321212675c5110a8133a632f850a99cf05ec0bc804f013d3396334863507ad0bde22182f71621338e14b850699c3041c1694cdf8112021421c4cdd859a149250dcb1d0aad284e50d8a1302c6270266dc66f0bda2d8a66cc52f1761335e5b482d099ab020c043826904c613c44f14cd38c8a17c2668c2b905a1333e0418085022605f2666c3310691320664085489997078c664c5ef174d30a661484d8998f19bc2f68ba6872302240428390894f129c2924cc58cd233062b6850494df19a4322848493c7006401581f68cc7198c33449db93c6276a50ec52f1989278e6608a1d02ca278a4edc9db14dd331616e853f0ae219e24efc16902c2277a661c56d0cd1285633c854093b728540b489da998305840b189c2997f0a2c0eb8214997b2ddc08e4cbb850a2f8265cc053013d2f860e78214878b0f6c1c183b117c20f1265bc0610392157a65ac0f7170532ce0cf830d02a932c62988556995f0fdc1db4cad85060ac2655c283049a32a60e8823a990f1384643468d8d1a19b2594c48b16521502653c29d166932962838ca38ada19d2650cbad0855327e1e584dc81d303a406d89ca993b021c14680c899370a441094c9981e203dc4da4c978ac615da5c1c05f17052f565ea8bc68483090464ac1cd178d324e29d85249923126427880a2991f031c05a8215003a2cea646c19d01fa049a641c3ef19052e1e0c28b8702412d660cf830d051a0d1215ac30d16b10abe15a80b3055d322e5ad861299130ce4161830e990f11c42434c858c961a5a3aac28d06990f3e1e7875499070e341dc4c818b6e05ca63fc4f10aa131f61918c7b89de15423a7c6690ada142a3a4c2b90be60b3a218c45708611cee2058418879f0f3c3a746b789c615921e7cbaf0cde18f430d86b7010201ec63d874908320e541e7873a98f7110c39d4c6385720cb416e46b782261adc63184470e7531e61198b4e98c7318c63bc529176131d623a84d498e701f403f8c5a98e30c9c1884c6f8c8e11a2636c151086d10b6226842c8e9301f40408407081610bc3a44c6b89c60f4a62bc44518ad31a60a88c67881610da5dbcbb706ad319614e824698c7138c39d4c618466135a62fc3190aa13176119830e98b70aec1834c59810201ec1e94c5780fa01ec0b8c1ad02e131565e4863f18a719c429f462580c218943108b7118a32e4c005820a989f02041ef8586989b006c0f945bb836216ec0474be780a602721d6c3ad17ce01ca4fbc275050227da0cdc19b01d21e025a6c05f083e19ac5a681228aff010402f80cf1896196c2ce857e989705a40474c4984e60d4c19b4c4788f61352622c27306a6163c1bf83369887067407e81549883038c61fc04d167530f60c882d9023930962768c24987703ac1584bf389022fca61cc42308b930de1f584628723102c21d436f84ba0dba1c7c391071e14921b7c37706de1542200c0c708010da61f483b886bf0d7c1b485508367112c0d94c3585ae0d325bac1c916f22dd41044c3381d60aca1b6c36d0aa130b623a849486970d2c1a6831d185930c614482b0985f0d34616c2c306290cf619e80c898570a1c0d28bd0968706945a14c298a0611ec26d4c2789de09aa2ddc5810b75302e1fc8c0a96870a545a143f587ea0eda612c47509b5308e15d830298430b5c1a24c1f82ca042a60ec2cf0bda18441aa4c1b823e172c1074c1987d20ff260bc0db07fd098621d846484bf098412f8550982b12742644c1386ce15421c2c3850765304601983a0981f042c08f859d0b25303620f812296a32d440f94c0b852a140a604c68f17252e8e5d181b2980f00940f94c05847a027a601c2ff068930061fb8bff870a0ee25fec15f02152fbe5ca8beb807616525f1c4ef04c9099e30c854884c7099c2a7826297a713843194ba38d1e16f25cfc59500dd2e3e2778268967b160c347c59702151a2e2a4838b8c320d5a1c4c38b07121492344c05104c2027a343c29506991a0e34286818c9611a217bc6370d090bbe177851d05ed162e034858a83f701840fd456980c215a233ec52f1745001e0318006845701fc115467b81022f8a339c063173d19ae1ee8b8e8ccb039c59e465b830a2fba32cc06b17d5195e0c28bd28b9b06142e6409380f6024a2eac2770ba901ce02e807280df0174037407180ba01c203ac05d00e908260308208845b01fc116414580fa05120a3c07d028d0eb603183ac811f01ec04743c381020f0a1d8c06307610ebe03183ae841f0184107420b80c2082a106c0610419048e02f8122823f017c08f412180be048208ec05f0239024603d8090812b01ec04a43c581020f12328c6730cad)) (q (ReplayFast.packedGroup 6 0x541dd86c700760cdc09d8069074a034c053820115a22b1c2b0806f1a8629c468c420181a6016c1d18201072e15845bc85948ac300ec0788560872f0eec01d80f1160e342c1cb8ab88403016c1d180af04021a24572825914690e8e0c280d301e22e5411082710aea15e42ce8b7d0cae0ea41d38c508403061406983bb01e2016c5388d4315be2e5411082710aea15e434e8b930b3a0e9c32b40a78776029c10089ff14e22822100c3bb00d208045688a71158d08060b4807b01a600ec02d8017004a161403782010b3e16045fa808e84030614069803b01e2196c32b820103fe0e8c1d38b7a814f034c01d80f100d2016c2e1859b15a2029c55c45c381a6030405e806913de27a45bc85750b3a174c2318a068b37034c01d80f102d2166c5cf8d431a31166e069803b01e2016c0538585172a16566a18aac8b0b05a455b40a780f6029a1d2c3bb007603c4034805b152e29fc55083a513ce01ec0668a7114f6029e0e480a716f20e8c64b43a5874a29c453d43a580d229fc01d821f072f07241cb40a78392087c03d80cd16f215d42ce8b7d196e047c1d280a70415123e309836f8ce22eba19bc065066e341c4cf4337891e034c06a80cd06de2b5c4fa833715090dbe06080af07fe123c06689fb01a60dbc5464397815e009c00b83a1013e0e5c241823d0b36170c0f6436f817e02bc159836f0561123e0358069091e341c6928ac315f22de45388ab2891f0304057848f08062be2247c5750b3a15dc363806900ce16546038d0714b22b0c0788c3d15d21b1c0338a5901e22dcc01d80bd004e008c00b83a1072e123c4fd810b145a057c5a08a7506d616122e9c193083e047a2cac0150776341c577458598be055200ac06b002a341c57845618aee2dcc1cbc0af002e2ff404e43378182305a121c243011d005609d801484bb0a741ad4241832228f200ac9a50d8e01ac3668a8b04822a2400a80939a5a09741b9401580d6019c52080f100d229f401d89e5019a00540498583011e08f452b8a790b2a2de2049c01500d6019c52080f100761a3a00ac06b13ca03340338a4101e201a453e803b017e02f4057802302be27740aa82ff01262a440c8827d05b230f45ec85a5043e0dfc53c833706a20ab411e824d002a2a0a049c023017a055417f80bf015e01ac1b18cb315062f3c00ac06900d629f40e68277019a01ec02d8027002e2f1c2eb85db0af200542c28b79012629e41cb8a9d0c5e2a52120c6c700d6019c3668a4101e201a453e89a5017a008c5ca82710aea174c2ce8c3d152229840af856113ca2774659815515060bfc12045618d8e2694366806b14c2057c0338a4101e201a453e8b950aea167461e8a910afa17a45be8271044203540578017013608f41538351153a01a40358a7d14ee29e412a8a83182a158253bc0bf017a30d45ba4a6180d6019c52080f100d22fbc53e46cd9a0e29dc36689a50d8e01ac0348067159229845708ab717292b4e078810a8d9b29dc68389a50d8e01ac034806715e22b2453080f11a1a0d441b186cd17752ade0788bea94ef341c4d286c701a602f4057806b00d2019c011801702be05a40b08ac914c2280453b81850136055411e82ff15a62e041288ab715aa2de40e4827717a92b4e01180bd02aa0bfc033806b14c201a45648ae115a62e541108bd90aea2bfc2e98cb3192a2b52569c06b004609c413e827715ba32cc5694c078d8e041c0338065027d295e00b8c06946b02fc057836d0559269603580651a0e26922b1c07f039a158a516c041183d165e08585970b59289e1ca873a8123010406780909423147c20c46c7818202bc20186c700ca267c3638a10944b01944c34a2380ca26ba508c1351a65283e033806512fd1b1e68386c700d62bc409a8a3692eb0b642e646d18cea1512363c6d1018202bc0358d270d8e1b441dd897500d204d45128a351a8634d4516497580ce295c09a8a0e8da3030405784170da2009c00b84170742350436380c1015e019424883fd12ea01a40338a11144e288c20f8d389a8734a41b9cd0d06db0dcc1b64d4180d6341c20b8a369a7f13d41968cb09a7b17cc16a4d3b8a5a14fa69cc21f0d9134de06a822104e2161c5c18575000601ba69ac41f04421b22699c06512e934c60e681fa8d1b1a345d74d2f843a34125b4cb6919a134b605f80af056134460a882c3062128ce5b48b628d8f1b1c51980c1015e019468881350d8d28ce20b80c1015e01ac09a8d2692ef144416846cd85b22bfa363c06b0d8e341c51b46c7818202bc36889770d8e341c1dd8a330d9a29c451146cd80d2289c10f86cc92ef019468b89768d8f030405780650d8e34b420189749a5b1b1c06080af00ca04d4688c403133d264e68889929a57132c2648473093134a605f80af099613c415846c78d8e04d4694462d8c5a171a51ec27d17b11b1e06080af0d8e1b462018a3c898717b416a44bf8986146425f46c7818202bc03586c7080628da363c3bb1a0e28cc2658069144e1244511821f0da21b1c2a28443080934a606080af1a52100c5174d2980d6105c6838d249a4f100c692caf11a130eec5774a7189223422048c169012127764ee8a7102ca27924eec16902c22772691c5290aa934861958b6a996b062c65a4d1f8cde336e2f682ce967b336c2a24091967a0242352c6a517050eb600980050759) (q (ReplayFast.packedGroup 6 0x301e2a485f3059e14445d84c058ffe078c4264bfd853609125fac2b90a5e0b6a010c08500422f525f7cba1061d279621e89e497d7044c5afcb5f197205f24f2cbc9089627925ecc3f108c52f561888313010e2e825e7c085010e0c4a5d0c2c9059600d25cfc44308d12e56221843d11392e1e296852f11492d5e22186829627112c4f28b1294f3044c53c49a589ea2d5a203c4070a2a26925c0c2b7059d2dee22b8d2296f332945d74b7789ea1412260c4c1097a0fde1fb83b296eb114405349a5934a10625b9c8ab087e227a5b3cb4703e52d360f18a56968302341e94b2f83d22c262948b08965b09d42f34b09975e2cac337851319b52c165828b09077626b24a8c44d12a12c96221843d12892c7e0f481e70f912bfe57f843f087a252a57fc9630886251a577c11308312b8629d847d0a492b7e0f481e70f992b7622b844d12b105de0bb841895ab252421f895e959307a43e347938f2210f43c94ac7818a055a55bc521061d2ab60f188188f772ab43d684430f752ab6223844512952a5e06b80928f731ee422184450f512a5622387608f73252422387b89523102c546c05900aa1062545cb6b028231c2544c32d16692a1614c8b3495072d6c52b456b8ad61502202c4050a890c5e161831694ff0cb460e4a7d89d218ca53dc1e718391efe0f481e70f7d29e60df817e92ab115c4aa4a3582ae28d41894a77938e107c4e64a7588a21552251c3a90a7e19d432984a294e311c42958b2a94c30c9c5b34a5f83d228965128542814701440514a5785720b3a528cd3d0a910f5604683d48e931d242a44a4b86320b0c19c8310948f146c21b4a4380a20272520c2b914810d6614b826482e316dc30c81ad06362d3c1878141064e05c41ac808b052e09a2520c1df059d1a66273824287170e2c34c4a3582ae30ba516cb4f061e067c0ab4a258572347a511c1430f3d130e261853e941f14cc22b8b90941332142344a0788962d524a8c45112a127fe19486a68e5f0054397470d802a1c324fac32d0d4d126e695849a93d314b45d849e58c7a31ba4eac14118b526ae017815c934b041c16849a38a2a0b3a4d0c535065a155a4ccc1b701912656286853e931f26041b7c36f0d25261e179819d833a03f40ab49778c6615943378b5b12ee15024c0c5311a2925fe6438507043a1292261c4c30cdd25ce00f81f68d9b321c47846c7855609b20edcc5b03b62e9a353cbb70a851a960f884988d4713d4658469f80be2e1a34ec2fb05dd1a3e27085488d1311445aa41a38346049a102c0d7040919ee0c98b4c8aef13842bb433789de0cda213c18f084d19ce0758c188cd701046254431881210c2216c43d0859196e2718c58845709e4115465787b619ea317c27b0ce5184e031866a86e706841b945d7865a2d822e1c1a50d0d170602f865a81b313b463a4047808e03622ddc28b165916a621b85230629167e08384188b3707a41244593839e084a123cb25048d161659282488aef079c243456388ea13b424b45618a1612166518544875b2ddc03840df80962e82050c0df0141001e1d6800687fb073467a43a78a7611cc25d43a5839209f410440a78a52029a1d1c34f069a0c6418a4397895e33f21c0c49109950dce1f883678866118219bc23304c9097e142821484b317042e342438a5611c4242854082170ae459740458942340200ac045066e005406080af0806019c09d8a42802b011419b80150d8e090c069803b00ce03040578069004e005c1fe810b149629a41d084830922350c5238a51043e07245bc85770b02170410281ed180a2752121c065008a019c683897e840b05a412142018aea01ba085c067141e0eec52f40a7963e1552049c1c91a5d01163638015066e029c022813b01e201a4032805b012601ec0208d071356263c4c383db070606140b480cf02160e9c2c9859d0abe081432d40939a0e04ec032898712e608040498998840301944d583db010201a44c780f104e2026c20f8d1713590116053833702761b1c0788015020e0304057806900ca009c00b8d070796263c4c38185008a266412c827101ae25cc04f809d064605e421989ad07c2107c3524045802e011401383a109da080212cc041084603c44c3818502d2042c2c9859d0b52174c0a289ad08662602100c373066d026e0c280d7170501166838015014e019412c8999066e1b1c1d289730ac20804138813b144a035c0c280f1017a01940118045187a0b642d28b8506fe16f462481b105fe057c0b081551301011603289a3008a0e04511813b144a061410080f100b626841d182fb06ce132c2648473013606c41cb8065134201f43538cf70d3e19f4350409b815e005c0af809b04be32421d1c18501e2019402d86a3072e06c42c283a3132a158c2c44561814e00541d18065014e096400a8999066e1584363459585ae2d622b0c13b144a0d4c100827101ae0614078806500b6268c4d08381008a15842c48563132a0e9c2c2c0650046057c0b08cb313011586150869c874f03c460443a5802a029c100806504b2266413883370276289406b81850d8e03c402d807b008205a460483a380ca030405e83e108c626b21cbc5bd0b722e142c383a7023d0966053833702761b1c0328d07144a288c0c28d291a5a3434695823d06a209644b9804102d2033c2dd420180d201944c740a79a0e) (ReplayFast.packedGroup 6 0x14b406080bd08c601ac03382b908a22ea405384f300e6025416c84a114c50256035806900ce2b2c526849f083a145a039c06b00d201cc39640258e4e34ec3368b1d018202f423180250e4e030405e84631a7619b458e806b00d2019c2288ba9014e2bcc562832709e6359417786f100e711ec262402580d211440128ba880b711ec630402789c60bda012ca5b1589005e397869d004a005c39384510e21009600b87410e4e005c28d8449086e050401281ad0e4e1124293853f0cde17fc228851b012a35a403940258a36005c22484370e4e149c29f866f0b6617fc012869d00b6009a04ac51b065601ce3598c6d0df9016e39385270a7e19e430c835b0542016c22786c880b71c9c29f86790c320d6c15282a104ba110c222854706ae09cc0ca866f0bda0054035806900ce016c05585910b12163c25986270b022dc404a807319ae130c15c82bf074a114460e8cf3075e2922039c05b032a161c2ba858f16e202ac259859900d2019c032807300060014021803b14ae159c104897a80e70654035806900ce019403980af12f226144c182d901e23032057c727088a02f4057806700ca07140ba8ad312dd009e29387270a7e19dc325846c804b315c34d40178e4e1a7429380c1017a14fc3368b1d0dbe14ec231801713021c6a00bc5270a7e19dc3258d590a7619b458e8519017e02bc00b80250d1a029c19584f30d02009c36586ad0d52318437686aa8d97146c6368708804f02fc0578017004a1b2c381802718c21bb614c81e3055a07cc55746818d0214fa36fc0150dda1b7c293853f0cda2c742eb46df8e1a1a7634e86f70e5e1c9c29380150a7e1c8c340c677087a1a02357c0150e3d1a764d380c1017a118c37b872f0e4e1a740a08527002a14fc33786770bfe192c35786df0dd91abe28d8c6d0d5e1114234469d8d3a269a384c9810e111a7605e806700ca008c17d869d067205540df8113027d269e06080bd08c6291a34ec06900ce1a720a1c14317911a860358065134e12844d8469b8d3631cc63686a09ad30aec18246f78e4e005437b4d6789e6029a6b2c4a1014d296e03382d914b52c1e1dd8b068e831c9c228844d0e811bde228871e8dbf2e9437b40278182009c38186df0466327a6b1cca30a8131762f682bb080e145a4bfc2c106520b6a34ac31b18b9194623884e10d221a4c34a864f0ca215b44bf4a1189e2284424c4d6198c208cc55b4b79853613945bc4c6189de3182393c0150e4d081627a850880830104102433786360cda335c0cf0cd5196e221865a9aa313c46a8456780be159a622c1871889357e2348c850ab1357615582a90191356e21f8564976f2edc2a04d59835a11142354d57889a2d82363c0970d8d16ee26b85bb0989355669e82b08697146c28e810480430c740428087016e02e41a580209aa711dc1ce84949aa311e40f7849697ab00d40a68bd49a9f11443414d4185763502589c43d162535361ce840d0831352e6a488e9087e23626a4c43d0886235a11fc23f1845351e1148c229a8b02140438314935715340bf423b935608ea69ac0891a69350e0d283109a830cac1824b43829e2d0a69ec2830512135a696c475092e34b469cc059092934de2758c76992b14840e98c9482bb067c0ae4c4d805e313269ac38700690be6178813105f134ce148821498c714d46314cb5883e32d2697c32b06ad052e0a584369a530534082812b02f1208625088209a4714ec4cb85249557348c6944aa5865621b24c6c8f308a2239a3efc03b00e11f46275824a8f9f1f7c3e787d0931326344c48aab154908960f1822485eb078c5d340ff85ea03fc2924d2d88ea136c5e58496932f0b14696498d931a265a696c2c700691f7e19683310fbd01860308d369a57110c2364d29918a0cc44454d2788b606dc231498d844608744c641b7829606dc0bc46178812115c30b4d2582fe05f40db815c9577148c178487186560cb4438499795762aac4cb4d23865a0cac43d4cfd8a5233f24ccc13b02fd06f60de89989a3f0aec15c88749a33331c5d74d17870e34361f983ca9687104c21b45a989c62ec20bbc177067b13bc191855d0aa105de23a84ef0466135c26d80890b5208cc23a84ef09b6135c1f98d0b1a1a148c19180890796009c1c3833b0626052406482a902ee09a219dc33b067916a6685832302a216a41898d17168534560a483129a1b02241918b4f061e05240a8833b0192009c1e54d0b8646025c15582689a0f054421d4b49863a2d22680c32d06a9268e2f989a298e331c42f54cfd8a6614d44544ca18a66115c2048ca10aa933de19685730d4533d60a883109517115c337866d0c7a2c74545842a8da31b44243436f86de2ea250dc5dd0c211b4632286d08cbb286c32e4cb9900610fc4084ac983ce2b22541c1e9150532de0a081789963143c5914ca58c661296308825c848f0a741234203840612923feca5703c61ff264bc29b0a11325624a805903e531562968c5499270a8441b4c91853a0a6c3f74c878536141a63ac3951a55198e14e866298e318ec2154c5f88a2260262cc2a10f8d3146029817c98972f6421d4755862a1d541884c3d8a6224aa61ac29d0a0d1fc614e87f0985f062454b47f185361fc260fc6330d2215522adc6330d22156a60ecb77194633ba60bc293042530560bc817d01b6027a604c4731925)))) (q (q (ReplayFast.packedGroup 6 0x145c14980450196035412f80c9139626fc16c83eb07ce270c4e089cd13920d8c601897c808b172c4e383e3042e26ec25689b3031601f402f827f0b1e2dc417989bf043a298c022896d000a2dba179c4ad1366085c4dd8c1d13820b644e182930a2e0d32149c5cb138e0f8c10b89bb094212b44d9818b00fa09fc07782d70ace097e2e589c7095a26cc07780230052145c06580c913960fac1f389cd0cf6272210bc02f05e6085c06a825f137d085e0a082f3052600bc10b8c1a8527172c4e384ad004600a4017851707b20f8c1f089d1139a0a4c10d80c9058e0414209858c85e700bc179829105c2084a179c4ad02820d2c01785ad01aa272c4df8bb3050a284c61982c705e625b41b880d3136d16b64e189cf0962274425585ad183b172c4e383e3183712b44d9807d03163046077827f0acd16b62e589c713a20f8c25689b3031601f402f827f01de00c401782d70b5a26fc06a8213075e162406389bd0b560c040a38423193d0d361b1834c981b0a1c14689bf137a0354110820c97ff12b44d980230052145c61580eb13862f7416c89ba8b97172c1f489ca8b9700c41d945b18b960ff22d6c285005e2d7210bc2d7042d0a662d8837f0bb616b42e481cd05b208ac104829917f5298e06a84a10126298c4dc4bf781d226da5f2c3eb13952f7e01180290a2e032c0648b9d87da272a55fc51708c509fe5ce89d104fe2afc13f826f005e08525cec27f04de00bc109828113860b8413f4427884e2722556c46513990986130841308c909fe01189bb139609fc4e8851707da2ab2091c27f083e128409143df87c60f7c4e589c71392022432c427b830a03bc0018c99155e2e72126c2830499071e4de81c704f608b228bc51713950e5e1f089c707ca0f744e889c9071a0e5a126c24d187504de26889c881ab035c06a89b7026e25b25d1c55313a12e461d7807f13792d7616b8212969f2b2c4df4b2f96321492594c29313a2031c061855308c62732107c0090016306a091c20f0b96048a58fc3530b0e16e42c7837f05ae0b8c6248bfb13660bfc4da8567149a03bc5574af3830a061c569c9b305d2270a565c0eb13952b1660589d094db107c5364abf8962273a130c1a509a20982071c06501c6032255dc2ff155f057c0aa4aad84e209dc4df8bdf13790e2603485c100de26e401b81cf007e00d41c489c495532704552c2e313652a6e05980b50a052a060eb81cf0636309a536c127136502be1f080af139904de09b89c085c30b844e0420d80fe34c20c0c181031230dc4e64201841a15a45be80010401087610e8221137225b4531cbf71395284e09e89c0815f0f6c4e489cb011202ba256c1311381129e25684a690f30c8c04b817e8d531aa450946c98d920cb4195887894b7221419888be949b034c0d849d9863629320d9c07f13b1047e0c584b30b4616fc08f81b3028929365a7819f061d292664a81f4948f077c19b4a3986560cb443a446188c20e440644a29865a2a9250fc7bf0fe5285e275824893c314cc61e47458b2e051239bc54316ba2c52340c083010a1a0239ac7450e6e10f439a4745887e110c3a249dd8106021c2a5854d04d5276613c856693af0c646a249b189ca329a4d3c2b319a9264e1618d449323021c04282c3169d1ab64ee86ac93170cc45c84985817602dc231498386320c4a4bec61317ca109a261c43b098610d24bdc5470e051e4e3c984450882243a165c475006208cc1658c61184a2d3c1f98153079525e6043808918491a96278839f0d4925be119831b066e230e135809d81ba0272084c2bf02120b42444c4450c651e0614a84d68913193c66d851309111d062738b088e5f2c7c55688668e5b138459447238a260b3a38fc15114951c6e2708b088e2308cc644470d89de1c2623d84d68a73079c68c42038a72080a1acc329162a0d54114835883b3149426281d90e11007600e8c108e130a4417382128e07079c58446fd87f20fc462346f78342350a378c6f11326262a378c6f10442087c55846f19552088c55f46ed80ba017c031897c8dbf03c40c28ba28d570cc416083028d531b7c35486aa8dbf05a435546cb8a362aea364c8c306622222359c1cf05d2326a357c44d163a18ec65885548d5b271c50f8163142d1aae4f0816113b11aa60b28a6c8d43358c285469d89ca1d3a2e0c03d0b8108d6280823509ad1a6e2c680c88d030c840bd45c1844601ba2ccc599176116ce27284e110951666297852d111d145e05880c507fd114e00d8452860b0b0418244c38342055224fc07f00fa275a0fcc48d03f1114e01883a0889f012c0fb81f3083b13c424a43af83ae0a2c1094013801a004c0fd43ad85122f5c59b406789da019a1d2c4f708a6155210cc293043107e602c81f8867f139459741bb83760cfc1bc436b879210d21b0c5f3174d0bde17d81bf06f1065e02c8d3482eb15340898d26817f065c0aa40bd896a2ffa057c0e500ca06943c0409586d60d842a8407383263032035c0e5167d019e23a84d6804b14b45194017820e1cea00ac0170e5e1abc3938025002a114405384f300e5009604a80170e5e1abc01280c1017a118c3938135027611446b3801500d2019c0328451014e01ac5268a81132202bc514406b80d6019c25086a11536298c51c80af81a6170401d83ac812b005c39786af0e4e34ec3368b1d002a) (ReplayFast.packedGroup 6 0x13c426340af9382107c5528a6c80e72aa45364071815e055202fc4b5191e0eda01bc155136900a60c9819515a5008e4e08023137e0a1413c807f15e6034c16b80690a2e0b8c4d989cb00521a7c0d98c99010a2fb432c8a76805303ac142851707b20f7c5ee802913a1008e13c822900fe2bcc06982d700d201740068517052e008c11189c1139e26e458f81cf07b2017c01b807100e6271402c80bc806f0f64034800d006e00fc4e280bd9a6a02f44e483db138d017e1a9857500be181c057c2ff189101ce1dd8397138e273425a83f480bf003428b85750af6181c2df8bfb149a2abc4da402395e60b5c4df80d5001a145c17089c306a6017c01189c105c60b9416f89b3071209ec65e405f938626f404289b5062e0c04360402395e60b5c06a800d05fe0b0c624860906fe15e45c6838905da26ca003c07301ca25b402f89bf139e0fb405789bb044209c406a80ef093a12bc4e384cb0046001c1dd89c5092226e40e4820b16fa15d42e04023872e008c4e640ef80e60fb45dc40af816612c4281407387da100a02fc3ed01d60ffa022c2e90aa6270a015c023139a0f844e383dd13920e341ec83b2805300340158019005a02244e489cf07b6271c2578cfe80470f6455f400d8062172c4e38045136a00341ec83e107b6273408189c8801b02bc4dd800d139a172c4e385170046035403989cb137e031c5ff8289050611744e889bd09420ff43168122804712b44d9800d139a008c014805f030a26dc077819b139503be063860a80bf02bc4dd85cb138e04dc4e1805f050e0a3414a89bf137a274403f81cd09420874682405f828e12b44d980af137603bc4e082d7026e270c2e589c7001a273402289b500be09fc28b85890b8a083c0fd81ff074626fc1b18b59068a26f417f8bc7047a0aba0fdc0af137601144da84ad1366017c13f802f041a07ec4de81c9061a0ad45ac89b9195608f41a885e7137d083e24e84a1158904de25689b3015e26ec16c80ef826e12b44d9827f01de159c0a3c00d139a01144da80230052145c04089c907e210cc34d4137801a273402289b50a2e031c09b808106ce272209bc4ad182226ca057c00d139a02bc14589bd00fe09fc14289bf01aa12b44d9805f0522270c0c885910c1a048c063851708c9048e02289b50b96271c21184330cae2722081c433079502be00689cd00e601144da84ad136609fc0778023005200bc28b89cb03360fac4db80c9030a03944b6845d08662724040858a80e7008c014851701962f94064400d805e048c4dd80af05222d7409189bb015e0a4425689b30326172c4e3841f008a26d4081810104fe03bc01780730b4e189c09b8b9b00fe020400689bd13920ec424e821b09a60bac2924137805e051a057c123137600bc4e18137015e03544df8285028f097c24e8214815f270c2e589c701de12b44d981370326107c13f8b9b015e2e8a09bc12313760b5c0178b290425048e25689b302460b6410b89c28247048c4df85cb138e04dc4e884a1028e12b44d98193083e09fc077825f041e2e6a10bc123137e172c4e3813713a212840a3851705ae0d344e041478b96271c25689b301de0a0c14389bd13860b642d88072826f048c4df84ad1366064c2e589c7083e09fc077828917be04da091c4ad1366064c2e589c7083e09fc07780d50246274409bc0af1705048e06a84ad1366064c2e589c7083e09fc009c4a1043a004a057c07f010204dc4de40138c4a004c1d840458b96271c25689b304fe01f41a589bf01aa01144e683e11969011614989c300520d2c4df81230046145c17980c9008a274410b89bb095a05042e589c7136600c400d814707b602bc4e480e912da26dc2e682d706e1051e14989c300520d2c4df81230046145c06a82f3019212b44d9818b00fa017c13f80ef0b1216ac13082d7069e0bfc14c814684c301f410b89bb095a26cc0c5834b137e0354130849d04fe27042b483a3844204f44b64293869626fc10b89bb095a26cc16c8292869701144e880230052145c14482f315960322179c045173a2742130c04513a22e744df84ad1366085c4dd82f305b2270c16b8123028200c400d80230052145c1a584ad1366145c0a0804513a226fc09182f305ae085c4dd82d91386270413089cd01aa062c13f807d00be0e8c2c485ab01de145c1a784d105fe109a130c029004600c400d85c3069e0d745d0826106290e8e25689b3042e26ec17982d913860b5c4df8123008a27440a085cb138e00c400d80230052145c1ed89c906e313441a5c34f17420e8a179c9bf0246085c4dd85cb138e12b44d980230052145c14989c305e60f6405780c901d225b42e689b685e726fc14989c301aa01144e884ad1366062c03e85cb138e09fc0778b9b083e302c4e642938246035410b89bb0526306a14cc4230b190a4e25689b3004600a428b83d90192272c07280e912da25d44db412381aa01144e88217137612b44d9818b0b96271c13f80ef0a2e031c14a828f138626f416c83010532306c0a383e108462ab2022c217137612b44d9818b00fa172c4e3827f09420f8c0228123137e03545318c1d12da0b6460689c28247011406385cb138e085c4dd84ad1366062c077851705060a1c4de89c3039a0c0416c81230c5e27342e385ab1872051a022c5cb138e085c4dd84a1095a26cc07780230052)) (q (ReplayFast.packedGroup 6 0xc746a28a5f12be2bbc1cf80750222053460a40758e4e2bbc1cf839d006a08e4039c50500e313cc0334063863a102422b85450d1a029c33786750cda01a41938335066618f42b686390a8e10fc18884210282018c1f1843101020e0c1e1860d0b220a7c285403d80c2146c28e8025001a00f4430831d0a3a1514034843f10a500f628e803d004901a62048a8a807b0c7401e40618a3a009418e80130a4e14fc337866d0bda0184193830f046621745a6880a80c3004c15c852716d2289429385f505ba2c745b5819302be0182012c0130a4e00944718d1902be0cc4160868d143a28cc0c98061808603c46074025804a004c28d811300c201a42248b43086a052c28d8aef070e044c3828727078e01c447783a100a62a4419f8833064613bc0bf826d04d60a0c0de407191b20f0428d85450cea15b4315866f0c362bbc1ca88cd0e0a1c9c28c839f09da0fec69a84e3046a142c1df83d1019206f414b806d011603b2034c013004a044c28d80610a8a19b458e866f0c362bbc1ca8519014e175c27988bf064206fc0bf808b00a6236403480d90782138c1e8406991de0e8452f83c9106613bc26a40618a8a19b458e866f0c7a23a420484570bae22fc19081bf02f205046a5842a804b004c0af82c10662151450e868d0cde046c08c84570bda17fc0128d69174e05140218596808b17bc5a6403f854a3412006c31d0019008e3558ba5045a16bc0a240138a76004c4588023067e20a201ec05b046613cc1878327069100ae277870d04ca13cc671402389de2ccc2ae853b002622c42708baf0cea15b433785ff004500a6279850480272ebc33a856d0cde17fc29d801309e22ccc2ae889f09c6008e28284f3064614ec28c8c610e1a21d41148113037e27540bc40138a762ebc33a856d10521394285829b0fb1003e11183be801b31b468386f717b1002e27983c101b10026277823309b5001e290851905e1001628183f309b5000e06e825119590006509803f0002004c01489bf01da09d400340018056002c00289bb00020b840098a1312da2db44dc8223169d0006034800b000a26ec00084ad1366004c0658a1312da01745b78003007a159c4dc82d70089000625689b30026032c0598a1312da003428b807f00fa02940008009137a26d403781d7061a32cc2ba82b50b3a13bc08e8879012a3082002c023001612b44d980130196284c4b6805d005226fc0078351000a15d42bd857d00c216fc2f489b7054e061452681b509ca161c222807d1901001601180130196284c4b6806f00d20004002406186ca2702007c023001612b44d98013001e01840024069802612b44d98061830a2fda002c029137e008c25689b30026032c05a8a1312da01742c38b9316de01842ba85c9000a01d410583a9093a0edc4e3400f895a26cc00980cb142625b403f807d014a26f44da8595001d00a656580128047004c509802312d9002e0098b4f0052284c4b6800b0446088403489b9039e26ea005c0130196284c4b684ad1366270c0c8800b147a26ea005c029142625b4005803d137201160e78013006f02cc109400b895a26cc4e18191142625b402e801301962dbc01489c3095a26cc00980b300fe000400589bd006e26e40e88069008a15d45be80710b2626ea038c2d9041101a600980b3142625b411082131375011600980cb142601bc4b64037805212b44d989c3142625b4111803713760b6435e4037972200a64e18013169e00a403e89b500120b5c25689b30322004c509896d001a145c07489b706a604745dd85a502be0dfc038402985ae12b44d981910026032c509896d00ba161c5c985b9170a12b44d981910026032c509896d00ba003428b89cb01d203ac4db89bf16fe0d4c62289b515762932011c221169d004e4e580131832271a009c023015212b400940239396008c0c089b7025626cc0c98bf91399008e01489bb139600dc0118271142625b411080d5001a145c009812705ae080201bc4a1000d004e4e58013000f001c4e84013804600a44dd89b3139609c406a83e30026107c01b40298052272a01fc13b138100a620080690a2e272c5c489c9007e00a44e3403f939601a428b83e9019200b44e784b506d100a64e58029006f2cfc4e640299396008c00389d1005206240c989b7025626ca014c27507060f6c04080d5142625b402e800d0a2e2e4c31080290c2601cc1d8402984ea0354509896d00ba313c2ba849d17c217044dc4023939626fc33989cb0806031c01482b107b2031c509896d00ba003428b823d007e153c159825304b626f44dc807f0396087c4dd89c116720d8c4db817f1386034c0c3802304f2163c5d985db150208ac01b403f818e00fa014c9c70052272a01fc2b306da2702014c0bd07b2031c06080bb139e284c4b68517000e2f441f389d1056227344e48029007e00f44e28381137100a611e8029137601144dc824d0baa26f2022cd0304b203ba014c383015e0ec430f86230b8a12cc08182d70052011409089b282072ecc1d781c6815f003428b80ae81df08f40e481ed0906132a05ec0bd137603bc2d089d10942271c33989ca81df02f44dd849d139e03bc61882b113a20a0c25089c7098e320c61240ef817a26ec15489cb093a145c00389d10942271c1f48659005a0ee205ec49d139e0a1465d8cbf139630cc158831f04d6) (q (ReplayFast.packedGroup 6 0xb04182830305ba0b6c13b818b004703dc0e6868d060a138463b8425067e008a1e8cbaf0cde17fc1e8833f167a35a40d38823020e050404a43dd975e19b42fa8b1d07761be443688b909c20d242978b0917ea1a3435186a70ad613dc61743db8a721f4a1ecca2312610f4644c828910f90f0e27f850101910eee514887d14520cc445c436786ce311a1dcc445176100e6238852b00710ede270859887631dd41d1c44511250e5e3c1844511990e3e1c78447088a247a1c7c79d08861e621c6c93b144a22521c5c4e309c224821c0c14907010e260f487c086cb0cfc42440e1919e24ec47d83651129005600a80e0869700541a54345802a0d12107c015041d045600a8114832f00540cb4387802a348a1c2c01508c10e0e00a8bee870300546ae424d802a09320dec01503790cee00a833a86ff00544cb437d802a2e821bdc0151939032600a80c8806b005401a4371802a2c621b5c1ad1a350da618b8c6086cf2d142624365865214bc15d8cd70cfa15ac353810702820a740d3809510950d8e23d85ba8187030c05882b10059034618d80d086a708cc55b8008869f0e7c6788418869b0c740a88312866b069c6874333802a0cd41b58034862f00545f94071845201c2186c56f08d90c06186815885cf14fc65181ec8503139c6ad427589de135a0ecca1b161d064618e8d10830b108c1e5416589e22cca0b1c64f0bda1c8c2bb412d89c21412070c523066a037e11c831480af015c62840d1846631e41898521058606943438c60819726bc5838b0a816711e40e78496800300040b2816314410006000816113cd01964fd80d115ad017e4fe8169151d00de02581cf167602cc05a8be1006e017c1c28332806f019402581cf006e2cec05680b317c214ec06584b709620ccc0fb8493165e354c4cb40cb819604b40258b3b039e00dc16b80e501c2011c5008a99026628dc180857e819704f40258b3b008e03944fd804b167602cc5f08065015a073c01b831701c2032c07282d70a7612ac06f812d026601ec0c28a21154603c41f18567032606440ec8a9e830b01ec07081cf009600dc16b8b3b01ca032c023818507c60c0413a4185830a159c0788a2e83b30b9c1a2858c825b012c59d813d025e039452c40df81be012c59d81cf006e0b5c07280e1008e08f409681d904eb2a8c50581330afe28fa0ecc12d0096073c01b823d05ae01dc070804704ea012c59d80ad039e01940598be1006e0c5c255853b03b109d613a828113ee2a1c2bf8133145504b6096828104ea04bc0258b3b01662f8403280ad039e00dc18b84ab0a7601dc52781d996320762096c077069a294c0968ada869b09cc1a686b3025a2bb21a6c04b167603945354191830a0644549434b963210621a2c525066b104c20880348667012c0fb8473089d0c5e0e783a703ed0c463e6829d0fe90c0611e80de85e711d414281b285e300241f98c6085db0a5c52342eb88862a52174c3a90d5908b60e68277045907ee05a81fa85c713bc240823109ad0b8618d8233171d0416209810485b3331c29f42d386320c3a15ac1890326291201bc03716750ace1578ad6854f08cc033429f87161a8a145c3230f5a0c6c3c6831f0f2e0a2c271850b0cce18645df429989c617aa149c47119d90a461508a7a81c303845c5420d89ce0832147c32b05110a366128d0d00cd0a2e15087648513123c1ab428789c2138c46d413789c204da142c501188d0a0e3b8832b06621dca13fc329060909ee27a81ec84f31384402427182c234ba0adc10102b509ae1988ba884c30cc45b0425f887a281a08ac10f022a00d212dc4e5186908d62998a7483f30c8436341d588fa08d20ddc1d503f100b617d81ba803300b400c425989da30b2129c07b093d093618e8bd481ff0b1c07f423b888a2d02115c4e50cc5087629684a28437044c4cc402189d2166a00cc019004108662218c6a842f0b145704213924a1144497421181b62f9a107c05516c905760298387074103e618680b10166057411d80f910f1037628c852101b908362b28bb10c9a1434676420b973e191c324864f0ce22654676420988a2357a103c3050282319a101c4f519890806228898a83ff11346af419b89ea066a0fdc0b108c507b6271850483bb08440ee41d789ea19444c041cb8a660cac5df8d130ab107260838cb6838f14a42a086790243186468040cd88e2080a037c4e50ac901762728bfc8073090c1ca8cef0cde31743364011819a00e403785750b3a187403d805d03260f842e9841f16de00440908207076106d618e8151182906ce26d84d5051e140a0cdc65d0a09065611c81dc83030a8453f417d8892319a0a5c4ed0935051e1988834826f079c095c6690a9219142f98723090d049e0f387c482470cac63b85450d1a19e423386191a5d047638187e082370cac5d4411989620862081c15502b6068421a40ef82f6013c0bc40ed80aa01440be40e9863608cc1658177145903761c783b481ab21c444040c19a2e136a05ec4ef04660c6c13540af8c9e17b41698486815315041508bc2814b111c2a44095864605e203ac4470d6d018e2a5854f06f5018627184e1128900f618c837c804b13ac04684470b09004e28d851d0a4e004c0128061007a018c00680751a6e250a03ac5470a8a19d42b6851b0a3a149c009802500c200f4031823d001a) (ReplayFast.packedGroup 6 0x31dc33c83df0f260484233419585920652232c46507bd162e26485628b0b2c4400581ec87ab111c1ea44af895e117c06c418f812e02641e1818e8aff1f3c4ed87590eae2c543ad41958ac612c40ca457d89ce13a4412457b8a522ebc5d8866f0af629f427387c28af71f2c27588048ad31394271882e862315a41884579815a02e44d3408d8eca202404687cc86cf11ec1b34569854215a22b9c9d902ad15be27189488aa7154c65c45698536210213cc4e304f1159e11483c11849110622087b7087e1eb2220c4470882251a2acc4e509c21f2a2abc51f09a910862108bb108861da22a9c43d088620022a7c4e509c621622a6c4e509c61f0a23fc4d709b211fc1e54487890e235a027c403009e02f2120c9f913da274c120897088cb119458a8792831f128c0438317031e00d228cc3910a3114761fc81b285830b041948a1c8a3728e452d4519862e0b72269cc8318021352266c0991a4902fe0e2860b017e319c67d42e989021332142c47b050a32a426d4125824a310c21b40d585060eec06a82e90d91133618b84cd010e128a267c15108220f2421d44cd862e133c26680b909a5035606a833110e222ea28bc8c304c9141627184e11299140e4b5845112b91406222894289bb00c426e44f7818a06ca26ec3c90985066e298819a89a711fc2518b4b0a0510de6258436898f139427184e110a912de04687d0896b33ec0d944b3968a32bc06c44b1875e046403343f7968a0fdc26e4005800a135a256cb45095e0362073c0e71aa912ae2518b37000a11fc5a544a389ae13640448316893f2bc4684899e893b0e7c08b873a891f110c21f84470f61121e46a844b11b1119e2338447087e1daa233c76908822142232c465088e10fc3c4446591ae11043c24463888210fc3d342719a8209c45b143df87be1ddc21f877886970d2c5084461972a2dca22ec107144d0d2e0f8834a88b3077c512444f88862ec2219c329175510ae1c88734884f011c620826c884b079c52b4421888a31da1f8c44319b10c061f887a483af14c40eb419f833e0c021a9c31b06a5030606084d682e311140b8411f81ee047a209c4e11655100e277896e880313b4696423b89d608ea1c1cbcf07050ffe5928ad485cf13cc1734121853a04821fec11301290fd62a5854d04c90f760a8875487b70f7422383da87e310f43d343ed833e1a1a1c6c95107190fae1f58445088e227a175c2eb100611143ae43eb8eee110c3bd43e79206111c3ca43e3864634a2134c26904c90f7e223844111390f763d9843f0f510f6e220894487b323bc22188da87a314a42ab43b18f9e155a0bfc48d07610156028805502fd0b6e1ce82da876f110c2b98234821b13942718856820b0434082435d86ba304a16dc473073e0b6a10ac215000d0ec620a852484d3290c13441c5816a03140e2423f8a8a19e430c866f0bfe0cac68c823f177d0e8e1958a0e872f0c8453c438d92aa257a1c5c13f187e10621b2c32102fd0c0e228880c85bb102c29242db86e20e1a13bc341068603220d0c463034210ea109c529087a11345aa420785860ce44c38a4a807b0ce401e41eb974e322c5df41e189c6356a082c14f0209073623d83868333044401a4193887a27a2053c31b1ac1006600c85b3032631dc19f83650886210a01fc44d18d2211a00cc019175e19bc0c984e1071e18ca00cc02300320c640df81130d02343c0bc817f0316053404c803f014d064e44a802300322ebc33785ed03261ff44254193975e064c3cf8895126a11141c58cd883270e2c39584ef0466342c0c9893900b613fc280833b019205244c141938cea15b45bb403f89e60da200cc023039a006401f84e103261e3c66c844511f1064e5d786790c3219b42fa8b1d0cde17b419689a10bae34fc66c828906aa0f940c48a2519a22fd40b586b1152d00fe47d832d175e0d2433c84f309ea186449c8d0100b60a744254019840e057c0e68023175e0064337863d007e23dc19f883703320c9c18e823306a60c4c1e08141086223d201fcbaf0cda2c742eb89a107ca0cb42fa852f09c234fc51281eb18c615ac5fa870303c21c940c9803e8033054418e8baf00320cfc41b8199064e08cc1894199975e19b458e83490d4613cc02d88fc803319b458e815100320c742eb844918da148c67a8755033203bc00a41eb89c22ebc3368b1d065a355c2fa866f0bda14bc584856b19a2318c14481eb054a1b7a103c1cd004623ec1968207126231a4224868c840f073447d832d0e5214bc1c68baf06921a342b582890cda13dc27a8459152e17d45fa41cd912a13840e68775074631da0e6c8950046081c6348449014e0cfc0e68822840f13844488c77087e22320e6c4f309ea016c44b418f879213520c5c213089a115c493417d888a24da0b3c331163a2e5c5b08449040d008e01188d31276138444c8535125a24dc100811d8886248a070c44d1a39008e070811d02fa062c1988baf0cde17fc18285ed058213840118c7702ce0b420c5c11d02fa0ec41db417d912a0cc433e868d028205f41ec411d919e0e5c1db40e182be038408e818b07b6008e19882c10a5e2ebc666868d0cde19b427c85ff0bea1aac5d282dd05b6063c011418b86422254198867d167a050408381bf02f1047646784e1023903860af83bb01c22ebc337866d0bfe17d41ee83d10a5e))))) (q (q (q (ReplayFast.packedGroup 6 0x49209fc00905e20f2a092cc770e060baa01ec2fb00790426277835f06da0aa4171839704a2135c3868214812b08cc1a98983014e0fcc1c04069812a0424006833f027e01a43e188530a7220bc525871f0282056a034c00d067e01a409287c880d3003409f8321098e0cfc5d7866f0c9e25ec29c81e7015e122c083839507321cec20c8523108a20b40348846827f04fc0ac415b90a23154427413f898e1c0a091c4e70526056a04ac109001a14a45d7866f0bba17b404a84c7024502562638855012a219a091c13f03c60bd45d883d9191208a402e4109801a048c0848559067e1f243e183f10f7904260068123175e19bc2f6810882b7110c5cf8399089a11441e683c50779048e09f8baf0cde17b40ad812310a9056e5d7866f0bda14a40ad84eb089e1cbc52b88b082b7219c221815a82c30a6c285410982121c0a0adc4c718ed0566175857a827f20644028125888615ea091cb4d11410426212857c8197032c079c13d15f103561c8840b070d02fe27284e3107102c608a873a809b32245258cbf0099024600d81171a4901360ce82ee801f0b140ee400d8b1600340a58475073a25e41cf8415070d003600784ed001a052c026809116660e542ae8baf016219bc59e8107017e0354230863281ab13b40fc89790ac606fc06a84c8817f14a42a384e3113e2d54228889a816302c42a2409181220e5405f8baf01e60c84084823f024620a2084c87f013a2212079c66f0cea17b42ff856d16c6041c5af814118b608a403940bf90de025443a40b190de027443a4095888631da026c14b12f20c740bb80b1017d010e59e8ba718b6308c02180f3031a1d1200ac37d06e200d420b83e2801b14bc006800f0a82052c1ca8177009a0052006c00d02960e54276804d001e157467c8094801b0034026854d0183154c63b40bf873e0e7401a8417029a2d7a006c00f02960e54026800d012b14bc2a080158cde17fc04a87e7013a1f8a006c321029625e40a884cf00ae0df400a800c816311d40ca4095999a01c4355404d8a5e003c2b1814b09620e5426485410cde17b45a680b1095e04242b1814b099211d42a0866f0bfe0e7c1ce839512f213b4191817702ca109c02680c10aba02fc1b880350452105c07d80950a4a05040098c5b013a3524185410988ea042404e821310a10426009885305ce1312058c00f0ac6052c26484b112f213b4058832302ca109c2ae81f9017e044c06a40b18a5e150433785ed169a19dc32586750c5619b40a5800f07f6158c2648395096202c404e88430212151c5b4816708da041c19a85688163052c1cf839d002602c40b3883281ab0c8c1b28095036e053c0c783c305c502fe1bb83751311027633a856d0cde186c2c2409189ca138c412401189c6142a007c0bf09e2004418f849b073e145c1d7839507f602442a2866f0cea19dc2f6862b0c96003c06a83eb113e22343bb823310de2cf404e8ba681ab003c05f84f100220c7c24d839f0a2e0ebc06a809082130efc2b0822304422a9a06ac5450cde17fc278831f09360e7c28b822901aa08cc35588c681ab151433785ed14ae19d431584f109360e541fd83bf0446087c561836d1579027623683bf02d2088c10f89ef013a2af2007c5450cde186c05f84f100220c7c048800f07d60352007c4e3001e0e3c66c400f817e13c424d85450cde138c33a862b0bda0e54048852f14ae003c35040d589c6158414b826d04ca022c02383af07ae31d43784091817e035411e801106a2151404886750cee1f5435e87570d7615b432584e31a562e7c0f6850b035206ac1f28b2c812314bc2a086750ada02fc06a84f10022049414b82ab0a1614bc2a086770c9619bc2f683fb05d63344271875d0212052c236809117ce0db44fd41258a5e150405f80d505d613c4008831f04ca08a466c86770c9619bc2ff85ed05723344271875d066e11b43f18161060d035617587d9100614bc2d440c589c618ca05fc0bf0242151433785ed018a049406a8c76824b1db44148853088e336206ac3eb0a5e1082062c1e3169a0fac60340bf817e151c27184e5104a213c2978688817f138c272885280cb08cc060404d84620b8c61284ff07950046294853f0cee192c33a862b0ac612c417e80c502960e7423a804d0d4a014c4bc84c9095a02fc032840b082e0494008406587f60d1c1ca806d15d20efc1dd401187f60d1c09f81a7042219940e2898900ca182c12082eb01aa2bac5608ae70022295206ac46d0a3502fe02980350462056420584c3082e02fc06a4159808e310413140d5827e310c0d18c66802300444ce40c582960e7414685290296013402982290a7e19bc2ff8465176219b458e8417073a11d4352897904620dc41a384ed0ac615741fd8c7f04ae093c06a82fd0962056c06c83cb016a03140e28c3f02b226242bf415b868e13cc253815b064a04e4354828315d10c964c483b081ab119429484d3096a03140e2815901aa0c92029c40300a602f2192c4e318460c2e46c848716a902c623a897906fa06541a2404d8ac6162c0a584b105fa0abc0908989187e02c4026840b073e13b42ae84370aa20c94185858d00cd04862a682eb18ed01362c58563055e12c417e814b0242262461f804d016a33ec2ae80d909da163419285508b1b052c1ce856308ea25e41be819506e2129a090c54d175e) (ReplayFast.packedGroup 6 0x23cc2a2866f0bda23cc2a2867111e604a4239800d03be0a3429d82cf056e0b7447481e111b10a36479828d02510ac633785ed055104a647988d911de139c09442a994820032146c87504db1164006421184222832134c137102d095e15485471349094600180ca848334e424b42358a5a0b62117c4770931087e68c878a841f13ac2b242078186203c1d487fe83ff2b8c5668a65153a2c044ba89a883e70f0c02d41c388ea00240f781f105960f2401a41a3889208fa0c9c4e10d41049e0e181f30e361cbc1af812705420a740f984e103861f140d181931591068e14e82a109c21f0c22181a2824f07fc0f981c3067e049a0ffc1f309c2070c29686a083e708bc0e184c70ac107960b18ce883870c440fa819f051906860d0845a8383035c5f441b381e2174a0abc9e3041d02ce0598c1682531c0c3f340fd89de0c8c1368be301320942075c29d14fd039e69e826881c705440688c68819310f40ff40c392d6140c07c894e812b14d419880e080c7078c02e404d88a2282411a403d8846116a003c1c10191000e0018c8904721c44003802b152207ca003cc890472018c001803d08ea13b43888a4b00563134003815706ea13da003c319037e001a01ec0030e22084a003c05503e5000e64482370586275c388833906320bec061803d0aa206cc00182f706f201340e183c70191000e18c82c306720bec3888c89046e00f40318239060e001c177800301ce025409489aa812b322411b8711056203ac16189d717b6030c071803d06720c6411c8063060e0bec52581b306e6320c26882ef01fa013404a8a91043d00f617d8339007906ce19c8319191208e41618063060e0bec00386cb0e2209040d9843517b60bdc026406399120ce429d806305f6081c17b8003072d067e56f81e480c711ec29d819e807b152c03182b1038600f20f2c81f03c621aa0d2c4e304ad062e0d2837a825b1144014405382ee014c0a5402983ca04b44948029125624b44c78449071e21142648d5104b2158c02c823f03150e3e014892b175e19d42b684e516ed0796014879b13c224b449381e507710d9e1938262825b120c096433b843a04fa112c1e7067500a601481e589c62472014c92d090a00a449681e5108a089419f8928844b079442284ed00ce08a41c7853b06ce1fe40fe81e30536017411285cf0bbd0e3e0f28845111e0e3c33785ed169a1fe21c7c92d0a86223a0f2c92d0e1a016c11488c903ca223c2a1866f0bfe1aaa0f2c92d025a016c46482e303ca077c68c41e58e420b6c0a5412d925a1fe4494801909962ebc33a856d025a13cc27a892b08f614ec25e84bb03fa2d1462384ef108a0a6c0f28bc4845f08bc3f9829b107d0e0630c85f30c0a09c21bfc8ff0656234a1bbc31b046628d21bac67f189a2b1c1e5436f88a2072a0a3c1471055088657189a904422b321b2c3310085087e559899f15862bc457d821f10410d7e3df8a1f03c620fa1a2cc790a42002219dc2a103d501a6612806919510cd60ef8cc88667077c006432585421d9a185c0c717ad08be150829d0f95003e117800e80030004539800113be2862183ccbf1a660c3a180c4f108f207bc24c42f38a3e1a941b842eb88a203e2002c47500090b9e2058a9116cd0aae27284f51986321a154c4510551037606e8b2109290aa62348c851301063e20584ed08ea0b740c7834f06fd0a4e69e84aa851b0abc2658ab0828b111421e8144809b013429d82068507045c02b841884c70b0c34a41598a6e13d40ac425789ea0eda0acc451183d0426247815902121402128c231047d024604c8090849f17b42ff81c88483147426a423f96860252107c20f043b00cc4b942159a160cea065c02b03be1514337864f0906084c09284e10da2122c277846f072a044c1cb873b04aa0fec00c84cb0196117c26d41c996c607246b4420984120932109c1f5005508464f884a11405082611c8382840313cc02d41dd846605c20e2c1df0e3506de0d689f483570b0c0d441a3834611744bb41a98d2a298419b40cd89ea03320d1cbb10a1a29ba0cfc2c305b9065627a821c831f102c26e4159891e0c02034c4ed00d1003e23e800e821310f423140f989c62d5a057c5330401025666f833280d3031c17940438a66082201cc0f9033d00ae04a818d02be2ebc33a856d0cde186c2ff85ed0a5201a418f810909c2010c0c780af0a7200e45d88807087a00aa057c4ef1666277432787e303ce29c424580af02b223720c7c4ef16662774285844303da0a5c279826d05c6022c04c821907ae0dc41e0839509aa106408883168087025408484e100d206340af8baf0cea15b433785ff0bda19c418f818f032a14e401c81e1103600ae0158229008506562778b3313ba193c3f381e7091602bc3668159872a041c015873b083208c420784cd06e10426034818d012a2ebc3368529001a065446d894902b22ec45928167127a22841b78b75064e13cc08482f682b300342a38158832b14a40ca84430b51065604a8baf0cda14a400688ef032a10fc4af816711620bec265819d87f62be20cac56f176102560c68069010713bc19b80bd03f2020c04c809506760bc42908317029a31e20c7c8d90a72200a0c6c00d02b704943dc8c770ade1ee427181598a521a2449e404f8466100c029804f0036007c39d813f0a4215cc63c412589c2)) (q (ReplayFast.packedGroup 6 0x14433781450bda01e402981c303be2e0407441458bfe31cc2f6801705521ba208fc23301cd014600b80cb00a21b8c15886d480a319bc2ee84e500fe01ec12481df002e032c30d800d0e72196c3a6403f804619bc00185ff18e6186c37d865b0251008e01186d909ca01ec03f803f0cde17740c182488047008c00b803f0cda2c740288263064e0d24351814480a300fc33785ff02e500fe00b85410a5a1c4a011c6eb002e01ec03f803f0db2008c27287190712177c1998248807f1bac00b803f0e320e2430081730e1e07041bc8714807f005c375852f00fa020409285410e1e19bc2ff863d02e6038c38a843f085e1024389402380f601fc02840198bfa2efa00bc0190d72047c00b871d00321ae403d807f00461b941af85e30b6a065a011c023007d065e62b8750807f1d2c01f863b0e7a10fc14c414584020f3a01fc07d010210c43a140198ea200643a581450c86181401f8c730e1500fe3a880190e9610f401f86e5028a190434281770ea6139c39e414580fa2f243a14019802e00fc372801901c61c2a01fc751007e1d2c21e80170e3a01ec03f81ae807f01f403f803f0e16076c0f186d2807f005c38e803f0de61d440c8873d064e13ac2218a850da500fe3a8803f0dca051438580170e3a038c0cb874a828b005c38e807d06520c1439e8b97071d00fe00b871d00f601fc01f81450be106be2728246832f0cb403e8081085a2eb46ab416d887a05b20c1c1e30d8505ce63986f48293025c04c80e302920534119833703e60eec1748292828b17841af411f888e1cf207cc2f101ef13bc119821480a3008454185de802f005c3a8874b00fa0204216844d0c7e190c3208b5b0c0a1a5c639870b00061bcc29a8d570aaa0c9c27980a70dca00fe5a686d2803b0f3c00e807b00fe27cc2688210803b020403d8a04802f005c35c875100f2007426781510e7a110c32d863702da1b94119808318f2094c028837c803b1c2c00ccc730c0618d400e40178ea2111403e807b007e1b9407b85490d0a16dc31b81730032005a07bc4e50dc900fe3a88445004700743188635172e19a4639870b0e7a139c0e08752803b1d44040807b04321cf200cc39501020dcc39e40138906032c09280f700320c8c667809115de114c00e81970046047c24180cb003204941918ccf01222bbc00e8453032e03dc2738395048613bc5c381290a8219bc33c864f0bfe186424581df002624641ac88b2802703dc24180cb003204941918ccf01222bbc00e8453032e008c5c385410cde193c676846f0026337200cc0f709ce0cfc0658019107a20a429785410cea15b428582a101f1006607b833f090600fc1058018807f11240928483023e00fc011411f8886083207bc33f019604940af82e3104a214c29785410cde19b42ff85f501ee047c2248c6910a2112c427411f824a0cfc065815f05c62094429852f0a8219bc2ff866d0bea03dc18e8483023e10f4428840b099e054457782830741047e19f82e3104a214c2978b5481ef14bc41c882f0e6e25fc13f89ff058208b40c181af01ee17642d1811f028a2d520cbc35302ba065c05e4353846613bc1a9834507da1362048c51f081e102c20683bb027e024401a42e3824a032c19e423f8906049a07ecb1512fe10cc2ea405585c60c8c07e8055047d0f162b68b1681a3034439d4087810e022405c80bb18510f0e3d68905035a252a1ddc03309de12041dd43bd810e0ec21ddc23107610ee606980d713350ede54681f68763135c68684da85ff13940224257853612da0c7c2a10f29050e0d5829b192503e63f887c88087114407c83b104ea1cfc222815f05fe114412b804308d20cc432388a30c7a14ec0a1818f128d0ec613a844508a225345e98c6e84eb1114228840484af09d422284510a662d5412b80c284eb095c3d540e788ea09d40028a9b01cd0e3e2218298871314bc629437b854200421bcc1e1001a0dd65ad8a40854b2d6c3388ceb059d099659a8cc90a920a5c0ef86051a8e0992146c43d089a156a12dc6330d2218442b285f9065a2a241ab82a504b5095e299845104ad034618e840b18da05440688b5e838325e41464119830e0702059c11901650246191809086e713ac1ea416189c60582032c4ef00c90d7e2728c6485d311ec174434b86020d2a187ca910741092e0338229161d06ae3ff824b03be003416583890fee1ffc12581df001a0b2c273818d061e1fb45d7866d0cf219c458e861903561f846908bbf1ab6112414b80fd0ff506ae3ff824b03be0c3c1af8baf0cf218640d587ec86bf1ffc12581df001a0062125c7ff0fee092c19cc4e3180d0c6616181c301d1092e3ff87f7061e1fb43a082cb001a1b1421f87fb0a52346412587e103861f02187c7ff0056077c1878d190fc10c3e3ff802b03be000c51287d2860f23fc14e884c85ef138c49142ef863a0c3a16cc88d05de138c16c42ef8886224a16ccc7711310b2e01485331276150433b864b126a11445cf892084b70ae44d085d70e922d4c1f281890125092e2a0866f0cea17742b6816f961e01c412d40c7818e0f2a0b6c4e50d0905ae0b584e903d20a74125816d05aa05a40b78ca482db17cc2f685490c2205b412e416b83d213a42ef85e50bc22d6c30a82d504ba05ac2a4428d8386014a094c8d911e604a4478852b0a7e19d42b6827a8253) (q (ReplayFast.packedGroup 6 0x1b6c5d786790c3219d42e8866f0bda0b3c16a80a3057a0afc0018837055e050c0548bab1a36089c0fe827d065e01b406987df007615d40078029096603c406a84c907560882039c023004201cc5d7866d163a19bc2f68671001e162c0ef8ba703de25e418c88c711a2078403a89811196068c3c140839a7e024a011c2d904da008649180210596008c499843f035100e667b80168047008416580390f42008c47f8083109a0c1c0f481eb01d6234c44c831d02a20b0c0c88315064e08a40ec80ce810700e43d0802301c60084165802311fe234c11281aa804300e43d082f7004623fc010832309e2020c05288d306fe0992052c0390f4205dc01040838106248a010c92305ee008c47f884d0042069c12e86110c66020e2218936804302940838023060e213404180390f420bdc01188ff023a152466489b1164e17cc469832704520084167411d924600e43d0802311fe10fc4998d0f03d6234a052c023060e213449180390f420bdc6028a5105aa10fc2f885ed126617843088245019e0dfc11483270699020e0f181aa80c7138c0524039926e0bdc01188ff111218441b581aa8047018c4698039109a008c3d0892303560bd45f8807a80c7008c3d0817d0072213427286690bc2018c0d7889880c700e44268c890452018c0d54039807224da03cc4e3066a009a01cc0230f421114014812d0a66010c46982f702b201e460f402383620b2c08e88d3126e1cc400188991246110c01c8023109900e615c83210466020c2778d0b03be00e466980c28363047446989370006226403f8922823b06ac49b81b1023a2e9a0d8c1df03ce0b2c4918443004d047649b82f70be604742a441af808a06aa0d4c137035506265128189180d04e627684750b16132409c40df8592037a03fc4e300fd065e0c681df0bda18cc5d38286832b0c3c39d418989c622820c3cba70ad1060e3c282350f45035e5d38128812726842eb83e5065a0ae430c85f30ae20d541ab8a5716a6035c0c48092818b03144ab40158832353400a40c581862ebc337893f088603120bfcb4d19162f0202fc1e900bd04662728cca8157061c13981190b7e02aa0b9c39d045d02c61c880b082a710341c9413984822f2a097c31d02a203b40da412b80a2003e09584730a760b0c292812f1322003c179412f8a7604ac0018473001a15741618525081a077c16e8baf0cde17b427683b119f2119c1678c770a2202fc2a682c30aa20c2417c81fd0151003e0f7800e825704ac4bc800d03de077c5d7866f0bda0bcc239853b05b6045c292412b975e19bc2f68473001a077c29d84ed050a2d141b184d105aa041c6a682e70761045e29182b719c21062028c051001901ce0f8800c80a308f427281df00a2077c603807317962a442a9407383be0a94330807280a32de415284f30bbe014200bc01704b5024e00b80928137005c04d40f1802e157a055c0170155036e00b858881ab005c2c340cf86aa23fa028c05100cd028e68c882c813f138c2218cc48103110c272822b0cd2009c27985e103be092a03fc4430aca0dd4013407d8e12030a03dc1e304ad01e610080c280d70a6c34e4065889a115c452405f89d204aa02cc5410cde19d42f6856d174e22f43f2837b11ad015e013896280a308a403140499922316441d401d89ca06b400e40418082039457c4041802e011c4fe8b3b1716012455a8a3100b22bf40288af507c2015c2c185bd025e04e452e82b5151e017c078841f019e010433581b117062b6411e835104de0ab2028cb3b003e01441d9405980d62be202bcb85025e06cc52e405187d22be201fcd1f059d009e271814b072a009c0058cc4807308cc23d81f301f23452011ca83041d008615b82ee803b22242524017802e00743378172803b00740b98016803b00742ff8c73002e17b403c86fb00421b5c01182cf14ae144c15b86e90e821bfc01f8475001a1a940f7837118120f3c0ca86f8804717fc639801d002e077c006803f03ce1afa010c5ff0bba005c03d807f0042065c199803e803b18f42f685dd00fa020403d807f00ca007401181df05aa0b3c08385150e7600e40cb824903861cca01cc07d01021b740c186e08047007403280170ce218f42f685dd00f601fc006818d080e008c10580210dba0a043704023863a01e439d8151099e045c088837d01be00d200ec0650046005c33885dd06a201e403d807f072a0074006818d063a06bc01086dd09ce1a646ad83cf0dc211ec0a884cf18d2015c1be80d50dee0f7200ec3950bda177403c81df0376016416a82cf14ae041c15b848902a613b41ce81a9003a027c05180db063a06d45af820900720ec200ec491010201ec0288a0513fa2d141d3801d05ca05fa0d4c6ef032e1b520a9c6e3032e1ce2032c5ed0046005c3368b1d06a201e403280e3031a077c54882cf056e31e434a8153064e0da427983d080cb008c33c86190bda08340ef81a90a460adc29082d100ca167a106c5ed002e076c31e82cf0a2614542888413041701f4040873903061d1a0edc05303be0b3c15b80e9838203a20e1c547085d06be2ee802300f601fc1af86e2832f01ec03f8a16830710fc2174023802e008c0b9c5410a52005a028c08100f601fc50284d113e500fe63987068047008c01f866f002e032c30d808100f601443a682190e7105160ef818c80a3) (ReplayFast.packedGroup 6 0xfec6a6802f04b20d2c39d805507622f345e58397005100be0098053073e00bc24883fb12f2044c6a6803509da11d46268af9064604ec098821b01f6041412a83b0805f004c0298491073e044c6a683fb09da11d44bc802f03a2074c0f781cf0802019c1d883f70a320fcc57c82fd06da04f41ae813116621bb4581815f0a7a07540de8aa103fe05d41dc8b0d07c202ac5724055895a12ca029c00d002500a602582fd093d004e00980530052242c0298029110e14bc48b853f0cda026c089825f003603440b388c08053014c09380530052026c453809b0efa34ec3388075114100a6029800f06461514337866d0bda17fc58e863900aa229c014887701c6006c30b8b7b040222da02ac52906461504337866d0cf22c7430c832d176e069c02b8355052e01645b083490892115c27980550035016612788e480af2894176856a80a7014c0c681df01961ee40c440538056032c10e8113032a116c1c683fb09962c32028c4ed0166025a024c49f001d00c6195826480370144018805700361f5c3f7852f07121a4c69f80931429006e018804900ae014402988830a8619bc2f680510062006c5a6883b02ee00340ef806280a70a84018804900ae006c5d7866f0cea19e42ee856d0c322efc029887302ee209c0f1816e80a70a840e380308093015c02c801b00a2014c02483230af2324401880570a52150433786750cda19e42ff8653163a17d430c806911061fbc06680a300ba11ec2798349199a0c9c45e833b013101a615087d7134234fc27980fd00d5014e034805280d71f9402d881480d300c4294819280bb00c402887ef1226016c29c88bc80b322b401885430cf219b458e88ad00a2020c488405780a2017402b8031175e19e430c80591222204c1508355064e098c19588ea80b3006c02e817700b1018e0288ba711790166018800d03be2ebc33785ed00a20b3c288805880bb01440248031175e19d42b680a50a15015e0288483024e014419e801a80a3015c02884e1018200c202bc03100a2003c29482510056077c39683990a72235a028c05700a60144018405780a600c4006805703be01744188003144a209a030c47509da0ec465480c700d1017602980310666346202bc031003600340ef823d0a52057c0bb8baf0cde19d433686770c3615b458e864b00ae346438088d70252352c27181ed002202741d284f309f20a8c06c83c1001e0f4c5cf839b011e11542c080da80af00c468c87e480a700c45d7866f07fe018431940318062259c57f8268806300c400d817715fe23b44a3807912c500ee17e82b28063219440b8aff00d5007627984f500f9005e02e8016803700740188057003622f43c88043120d00c600d801d00761e243d7803106dd00ee0d6844500a600ec0394053817a23b201dc4e306560a244a3401d80ae006c094890f0f620e0403189428037007400d805700a600ec44183df115622bc1b581250c22099c45685ed09ca076c413403b80de015c01d406f80a6015c00e891512c606b41b5817f0c2221942f680cf03b6259a029c01d0036015c02989150076220a029c7d7102e06dc408403b84da026a00ec0570f22006c3bc87b10ebe0cb40c0803b0522077c3b580530f65006e00e87b10036098c3b5875f0077015c3c881e300e21ecc04087a480630a843af401b864e00743d880570f22006c3b5829d06aa183c58e8ba90f5d006e1a18341064e015c35a82c318f203a41bb8b1b0f66006c01884e1039a066c3da401d80ae00ec161801d00de1c5c3c9883b04c60c9c1a0834318f203a41bb8b1b1222006c0188bd3039a1a44351891280df00ec4b1803b003a0b0c03780e9035a1114054835b0c22029431940a980ae0122037c44500de218c09b87c680df264418d81ad088a0b0c02b826318f208cc277832706820d0c0b88a35053e2c6c347801b006207344b2401d80ae245400e896280772ebc338866f00ae00ec05480d300de1e4c233816b07b501be5e9806f10c5034e5d7866f007602a433c82c3021231dc26f805717a624440ee895e815304943d9403b80ae157401d831b18fd00ee01d88610ed609d442d403b975e19d42b6805700762c5c3c8403b80762ebc33784e5111100ee2418baf0cea15b448784e50076034a02bc05701522ebc33887b100ea250a069c9610256257a067c1e702c5015e02b80030152033c0a28d18819f02a43c480bd84ea2382054c963015223b43db804312a502a6054871100ad02a6220881710ca13942b28b5b00ae0bd400188ec80af02a402b8967088209a202bc0a9128e138c22088af057215945ad82cf03be015a054c1090a5206340ef8bb109c6289444e40a589ca138c42840a391060334489409b824a026c1f3818d1206138c0ef874881370cb4092852f0a8219e4338861906aa026c0c7876281370cb403a8bab1009026611984ef06360c4c05e81490319025e1d7870880e70cac345407189c20a840f2406d8636047a02ec5490be618cc34885f70a6211c408589a119a20cb463185d70d162a2407a84fd09f6106c04d403b89ea30d2010c0970132098c161827718f20bc40a68316801f00840078baf059619bc01d8bd280530a3c0d38028807725ec0d5402986560722007c021001e2ebc33a856d0cde177400681df0356008e64b807100b9003e0108333004201cc01185290356)))) (q (q (ReplayFast.packedGroup 6 0x155a039c31d046e0c5418985210f01004e017831d01be01cc077824d06fa00d418a801303f6062a039c55d000f06e4003402f81ae036c071401d80c601a403980810125005e00b80d9063a08cc1a28c7d0626022407080f70ab9005e073817700021384017831d09de08cc63c80870626007429082c3064e03e41468016805f00bc0388177028200bc00080e70152026c0eb8ca10402030a017c43d028205dc05e802f014e13cc076402f82ee02f40a08327005d03b635785ea8037036400d4017812e005c03440eb80ca0b42074c1e70001039e21e843f00f9017e02f809080970014025400f877e003a072c3a9001d006e21c801a81c710ec00d40e1878e006a06dc3c9003503660a8801a81af104400d40d5873a054a069c4ef010d0346038844300ad00ee059803a80f701ec01040cf808a015a032c2bb0572019200fc01f00b202bc0154033829e006a000c00100650076000801c819b00044c640cb80020f0a063c001040d031600081468187000406140c18002067a046c001011902fe000854e817b000428240b380020c42058c001051502ae0008aaa8153000456e40a580021eea051c0011151027600088e6813700044ac40998002231204bc0011235024e00088a28123000442c408f80022502041c001120901f6000894a80f300043b2407580021dba039c001111501c6000881c80df0004434406d80022102035c0010dcd01a600088b480cf000446f4065800221ea031c00110550186000879680bb00043c6405980021faa02bc00110110146000885e80570004407402380021f32010c0010fe9007e00087dc802b00043bf40139686006a002c40b00350006002802b002a13bc599855d07f61324000800d85f62be2002c005002a004c00f8065001a1274030401380ca00345e5806709e600340028baf0cde17b40ef8187198219d2002c015063a00ac00280130006264c01184ef01c608cc01082e1075a0c2c23f4023800a004c0018126800b005418e802b09da11d40bb805d02721324002806704820a541c14015805600540ad8023031a077c5d7866f0bda2e9c094818d03be2ebc33785ed174e19b458e867100a209d403a88d480a306340ef802b043e317c3c3402389de01b200ac18d03be005468c806500a22ebc33a856d0cde17743388023144a015c19c807508861db202bc82f00062092028c01500562ebc33a856d00a202fc08682a10409014600a802b175e19bc2ee81270cea15b42c581df004631dc233840b151a2f2c03384f30a0e0c941508447107100ae0158063002500ae031806500b20b1c16285230a76018c028802b02ae2ed40fb405180b20b0c0318baf0cde014419e819680a30164162852300c601443dc8057067a018c032405980c60164032c213024d0166031847b0a7614945d7866f00a20b742068059027e0ffc0cb40638256000202ec67f00190056032806300ba0704032805d00c6005400d844d1ace0a9a02ec065001a077c031812100ba154c2a68c0680bb054402e406580a201a43ed8065031a077c00a88050886295c13c85ee80d301a4001806280d3014429480650ec60054402844300c61fcc04d81ad0fb631dc5db83670ab10196031831d002a014440284430a8a19dc325806500360544181868d08d601a419381a70fe60c4c0bd8bcd005501a6032801b0a8a19b458e806300a21a342eb832703221f6a032c5450cee192c0288805002a11345cf406380a2018c3f48baf0cde17b45d381df0cda2c7400a802b101a046c3f94063801a077c00a8baf0cde17b45d387e308860ce200ac015175e19c403a8802802b00543b0405d863a03b45a84015802a1f240288819175e19bc2f6800d1006077c27580d705aa301c083812f0aa50056367805110322ebc33785ed001a077c0f781f101ae0b54083801480b3102c206851f09de0ef40484051838a06340288c7d0aba07140154057876e00aa029c73b003501462418213047d012e21a801a8083319c00d403f86a2049a019c94d12d20bac4ad402f887a113407085eb0a1e18ec59140198032350200ac2f3002900a648080290cee192c33a862b0cde186c327800f005e242c0918908805f243400080290cea15b4095827b018900a65d7890c8003014c0008029002625e409e804b06e201042488133083100a602981d1002611e401984ed00ce0ec4000805300962cec07281d3081603cc25384c88003004c0298057005e0fec02e80630922123424983950052077c0288baf15f219bc20b8415027617b429e8525168e00fc1668a49013a040418f80e704aa00040c140518026014c01783fb00ba12441ce849300a22be4032852700b2150425f8675027604c4279856d06ba2a8458189af0a122b444ba8a6880cb12441ce848d0981018e4bc8491073a124c1be80e917960b4c1ae819c80bb0fec0098053005e124417e8af880b30ecc25c83ef01b100be009805303be00bc23b85290a8219bc2f68059083a132423b841d081a0fec0078419026a127c08b84a880b300bc33f8052805f0fec029802f001e102c39d80b1168e04d40e9853d093e12a457c402f802614a42a0866f0bda0fec02981df001e116c017405780a6077c009800f073e2a441fd852908b6150433785ed005f00bc12c8055160900be00d8a5700c900a60298013001e25e423a84ed0226) (ReplayFast.packedGroup 5 0x19a00ac003001e02fc0028aef072a00240448ce501160e5a007c00f063e000c052842b002a13c463f801f03de07e400281bf02260ff4646838b06da08c41fa401f800a2bbc1ce839f006a06fc01983fc802b02940028aef00ae13bc00a815d072d00560028046801f0024001800f0027020400d84e3011e0d94049400f8012000c03280050a9215942f98629003e03ac167810708320e5400782230e9d0026009805708f6002402d84f301a6001c02780a5000633f400a8007014a307c2fd80a9064e001406d8695151a0df200ac08109c601340474013817e001c001800d814a021c0068023014a004c0128014804701bc03f8062801b029400086330cbe017c01181f501820032011c137004500360b0808d099627ac0508ab88007000c00684ed001a015c01580e7000a085c1db80d101d2009a015c4df00ee00ac6a7807080ef04dc000404780961bf40d0400d85f60fec00684cb15f1003602b847307f6003424d8173073e00dc17d802c806f00141c38085130a0102016c0a9007a2bda006c05707f611cc29d800d008e01dc5c58037072e0bec01681fb01fe2bdc0aa80a9008100361fd809f0922003204fc05708e6125417d83fb00ae12b4024401f803e01c2044c08f00fa024c057806680eb023c6a7807c80af01d402b807989e2030c26480dd07f62c2c072808f013613d404f407580ae13242b1867f076a030c26483fb1616031c0728051011e026c22182aa80af030c0008057014a13841014057800e030c000847100ae15dc07481d70caa0d840664057818600ac03881a500ad005603a801500f1021e04880cf012500860108098808b040c07140218232008200ac0a5008a005202cc13700b101566a980db00aa0352040c4e300f901ae18d855d18f500fe1a380ab15d1009e1fd84cb1571001e03584ed000d009633480270c6a077c11d8567004900be27180828037138c03340178052329c028401380d20bfc038400780d6001c0ef8173002e021c23a8499073e004c18e801b182a044401f401b80d6001c0ef808708ea12641cf81730112004a003c01b09ca020401780070282004c0548549134631c2044c14d007d02062ae8cf880d7005c039402f802e039c215802e807f00d411c84a309b60fcc0c2401b802e01ac017801700de006c18e803e80e7132c1fd80c103ea2ae201fc1bf022605e4028814113c900be18e80d9000a0a0c18e80d9005e037c0cc8c148037157467c801700da13b400b803e802703640094007802e0c7400380b5037e339a003c08700e6001c5a440138026022405680b7017202ec1c2801a80270c742a880730026038400d80e307f2)) (q (ReplayFast.packedGroup 4 0x112002c003000a020c0028003000e110c04b4007800a000c036800900c2000c00380208013000c27584470cd2178403d4005817e0024002800b014a000c000800d018611cc2768055069e00dc01c801c801b002c05f80a50405002e000800b0ac613240008009000a002c1fd847509da0d3c0b98003006e00ea005c0010012044c0298491000602cc15783fb15c9002605f800d0012002c1e28668801700040288091081210fc22b853300150036000800d001e0274299840908ae002e60f800b0851003e001832b0746005a006c43f012210fc033843f011e0a740064001800601cc19e8000801b072c00c844908ae05040204001800601cc03580a5000202f4006800f00b20e042a4400f800601ac05280b100ba13bc018400d800601ac01480610132010c04b4009800e0292001c0030012003400780150136028c21e801301290056007800d0152000c02b801500d20984348808101ce18ca00ac0a9087a0134589868309e60f0426f8c46801f00340548009000633f402b8129013a10f402680c9162611a427983c10c96311c0b684ef0189003600a800f000602fc00640158012000c0078015003e008c0a08025011e01f40498ba5177a09aa012c009003e000c221806900de0cc45cc81e301a1008e0028aef06422faa00fc1290886) (q (ReplayFast.packedGroup 3 0x5cc001841706020452001c3fb00061574002806b000213c40048395001605942a880a5016200340178081003606b4195830c801b0014001806b00ea19a431985eb0a9218d43088b970be60f341e0804b08921a0c04b82710251002e001855d000a000427880e7015200f451d81650aa202c4016813b153e032c0b484e319c900260a58000800f0fec001855d000a00040ef81ef05e601e40038009026204ec09e82fd05ae302416d82b705be014c16780a9007a17c453389ad153e2b3c2b685cd02ca000c00880ca8013000c002806b000200b401f82db00a5001e001800500d6044c20b810f026a04cc0168049168a) (ReplayFast.packedGroup 0 0x112f2000400284f1000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19398 : (runProg 6 (evenMask 217) (s19398,get4 s19398 0) p19398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h40 h52 h56 h63 h64 h76 h84 h90 h102 h106 h107 h108 h110 h117 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u100 := (R u108 (R u106 (R u76 Z2283 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s19398 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5140 u84 84) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z922,(R Z7017 u40 40),Z922,Z922⟩,(R (R (R Z2080 u102 102) u112 112) u120 120),Z3593⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5434 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),Z7420,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 (R u117 Z2551 117) 121),Z3874⟩,⟨⟨(R u65 Z430 65),(R (R Z5599 u102 102) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R Z7780 u52 52),Z1461,Z1461⟩,(R u117 Z2864 117),Z4389⟩,⟨⟨Z705,(R Z6774 u40 40),Z705,Z705⟩,(R u1 Z1663 1),Z3373,Z4966⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z5185 u84 84) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z976,(R Z7077 u40 40),Z976,Z976⟩,(R Z2210 u44 44),Z3645⟩,⟨⟨(R Z297 u102 102),(R Z5458 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u56 Z1200 56),(R (R Z7481 u40 40) u52 52),(R u56 Z1200 56),(R u56 Z1200 56)⟩,Z2632,Z3919⟩,⟨⟨(R Z518 u12 12),(R (R Z5657 u100 100) u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,(R u126 Z1542 126),(R u121 Z2962 121),(R (R Z4480 u100 100) u107 107)⟩,⟨⟨(R u71 Z746 71),(R Z6851 u40 40),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1761 u100 100) u102 102),Z3425,(R (R Z5000 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5245 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,Z7195,Z1079,Z1079⟩,(R u62 Z2358 62),Z3739⟩,⟨⟨(R u71 Z329 71),Z5515,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),(R Z7588 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2663,(R Z4136 u84 84)⟩,⟨⟨Z599,(R (R (R Z5723 u102 102) u107 107) u124 124),Z599,Z599⟩,Z1590,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4590 u107 107)⟩,⟨⟨Z798,(R Z6891 u28 28),Z798,Z798⟩,Z1871,Z3489,(R (R Z5061 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5285 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,(R Z7273 u40 40),Z1121,Z1121⟩,(R (R Z2451 u112 112) u127 127),Z3828⟩,⟨⟨(R u71 Z365 71),(R Z5551 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1372,(R Z7713 u40 40),Z1372,Z1372⟩,(R u62 (R u56 Z2783 56) 62),Z4223⟩,⟨⟨Z653,(R Z5818 u112 112),Z653,Z653⟩,Z1635,Z3318,(R (R Z4914 u84 84) u112 112)⟩,⟨⟨(R u26 Z873 26),(R Z6936 u28 28),(R u26 Z873 26),(R u26 Z873 26)⟩,(R u7 Z1995 7),Z3531,(R (R Z5103 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5146 u84 84) u102 102) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,(R (R Z7029 u40 40) u52 52),Z938,Z938⟩,(R u57 Z2095 57),Z3609⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5438,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),Z7437,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2584 u52 52) u58 58),Z3878⟩,⟨⟨(R u26 Z446 26),(R (R Z5618 u107 107) u112 112),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1475,(R Z7824 u40 40),Z1475,Z1475⟩,(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),Z4402⟩,⟨⟨(R u7 Z714 7),(R Z6796 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u65 Z1694 65),Z3384,Z4971⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5215 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z7104,Z1023,Z1023⟩,(R Z2316 u61 61),Z3654⟩,⟨⟨(R u7 Z315 7),(R (R Z5479 u107 107) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1210,(R Z7499 u52 52),Z1210,Z1210⟩,Z2642,(R Z4050 u84 84)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5674 u100 100) u107 107),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,Z1554,(R u63 (R u57 Z3019 57) 63),(R Z4491 u100 100)⟩,⟨⟨Z762,(R Z6867 u52 52),Z762,Z762⟩,Z1773,Z3441,(R Z5006 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5251 u100 100) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1101 u30 30),Z7220,(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2401,Z3760⟩,⟨⟨(R u71 Z333 71),(R (R Z5523 u100 100) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),(R Z7613 u40 40),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z628,(R (R Z5732 u102 102) u112 112),Z628,Z628⟩,(R Z1602 u127 127),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z4631⟩,⟨⟨(R u1 Z814 1),Z6895,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u117 Z1914 117),Z3501,(R (R Z5066 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5296 u112 112) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1126,(R (R Z7285 u40 40) u52 52),Z1126,Z1126⟩,(R (R (R Z2475 u40 40) u44 44) u64 64),Z3833⟩,⟨⟨(R u71 Z369 71),(R Z5559 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1384,(R (R Z7736 u28 28) u40 40),Z1384,Z1384⟩,(R u62 Z2790 62),Z4315⟩,⟨⟨Z663,(R (R Z5841 u112 112) u124 124),Z663,Z663⟩,Z1641,Z3326,(R Z4926 u102 102)⟩,⟨⟨(R u26 Z882 26),(R Z6954 u40 40),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u71 Z2010 71),Z3550,(R Z5109 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5165 u84 84) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z958,(R Z7048 u40 40),Z958,Z958⟩,(R u121 Z2126 121),Z3615⟩,⟨⟨Z269,(R Z5446 u100 100),Z269,Z269⟩,⟨(R u71 Z1172 71),Z7454,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2602,Z3882⟩,⟨⟨(R u106 Z473 106),Z5626,(R u106 Z473 106),(R u106 Z473 106)⟩,(R Z1496 u125 125),(R u57 Z2941 57),(R Z4434 u107 107)⟩,⟨⟨(R u7 Z722 7),Z6815,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u65 Z1701 65),Z3390,Z4983⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5227,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R (R Z7135 u28 28) u52 52),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2321 u61 61),Z3671⟩,⟨⟨(R u71 Z320 71),(R Z5488 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7520 u52 52),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2646,(R Z4075 u100 100)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5681 u100 100),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,(R u63 Z1566 63),(R u63 (R u57 Z3029 57) 63),(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R Z779 u12 12),Z6882,(R Z779 u12 12),(R Z779 u12 12)⟩,Z1791,Z3447,(R Z5029 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5260 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,(R Z7243 u40 40),Z1105,Z1105⟩,(R u63 Z2407 63),Z3778⟩,⟨⟨(R u7 Z337 7),(R Z5527 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z7625 u40 40) u52 52),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R u117 Z2761 117),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨Z635,(R Z5790 u107 107),Z635,Z635⟩,Z1606,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z4667 u112 112) u124 124)⟩,⟨⟨(R u65 Z843 65),Z6900,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1947 u40 40),Z3512,(R Z5089 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5422 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1135 7),Z7300,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2509 57),Z3860⟩,⟨⟨(R u1 Z389 1),(R Z5567 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,(R (R Z7749 u28 28) u40 40),Z1389,Z1389⟩,(R u126 Z2816 126),Z4350⟩,⟨⟨(R Z676 u30 30),(R Z6721 u28 28),(R Z676 u30 30),(R Z676 u30 30)⟩,Z1649,Z3339,Z4952⟩,⟨⟨Z909,(R Z6969 u52 52),Z909,Z909⟩,(R u71 Z2018 71),Z3568,(R (R Z5120 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5172 u84 84) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z968 u84 84),(R Z7063 u40 40),(R Z968 u84 84),(R Z968 u84 84)⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3619⟩,⟨⟨Z290,(R (R Z5452 u100 100) u124 124),Z290,Z290⟩,⟨Z1193,(R Z7469 u40 40),Z1193,Z1193⟩,(R Z2611 u122 122),Z3886⟩,⟨⟨Z509,(R Z5633 u112 112),Z509,Z509⟩,(R u126 Z1530 126),(R u121 Z2955 121),Z4447⟩,⟨⟨(R u71 Z739 71),(R Z6834 u40 40),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1724,Z3417,(R (R Z4991 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5236 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1067 117),Z7155,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R (R Z2345 u110 110) u125 125),Z3716⟩,⟨⟨(R u71 Z325 71),(R Z5509 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z7559 u40 40) u52 52),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2656,(R Z4115 u124 124)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5693 u100 100),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,Z1580,(R u57 Z3033 57),(R Z4531 u102 102)⟩,⟨⟨Z787,Z6887,Z787,Z787⟩,(R Z1817 u107 107),Z3469,(R Z5036 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5266 u102 102) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R (R Z7252 u28 28) u40 40),Z1114,Z1114⟩,(R u63 Z2417 63),Z3789⟩,⟨⟨(R u71 Z361 71),(R (R Z5535 u102 102) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1358,(R (R Z7695 u28 28) u52 52),Z1358,Z1358⟩,(R (R u117 Z2769 117) u125 125),Z4203⟩,⟨⟨Z649,(R (R (R Z5800 u107 107) u112 112) u124 124),Z649,Z649⟩,(R (R Z1630 u30 30) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4907 u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z6922 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1977,Z3522,(R (R Z5095 u84 84) u112 112)⟩⟩,⟨⟨⟨Z194,Z5426,Z194,Z194⟩,⟨(R u7 Z1143 7),Z7404,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2542 121),Z3864⟩,⟨⟨(R u65 Z418 65),(R (R Z5591 u100 100) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,(R (R (R Z7761 u28 28) u40 40) u52 52),Z1393,Z1393⟩,(R u63 (R u56 Z2834 56) 63),(R Z4375 u100 100)⟩,⟨⟨(R Z701 u110 110),Z6749,(R Z701 u110 110),(R Z701 u110 110)⟩,Z1653,Z3353,Z4958⟩,⟨⟨(R Z915 u90 90),(R Z6992 u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u71 Z2023 71),Z3575,(R (R (R Z5129 u84 84) u100 100) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5141 u84 84) u102 102) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,(R Z7020 u52 52),Z926,Z926⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3594⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5435,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),Z7427,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2560,Z3875⟩,⟨⟨(R u65 Z431 65),(R Z5602 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z7789 u40 40) u52 52),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2876 u120 120) u127 127),Z4390⟩,⟨⟨(R u7 Z707 7),Z6780,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u1 Z1672 1),Z3375,(R Z4967 u100 100)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5210 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,(R Z7090 u40 40),Z982,Z982⟩,Z2295,Z3647⟩,⟨⟨(R Z298 u102 102),(R (R Z5462 u102 102) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u56 Z1201 56),(R Z7482 u40 40),(R u56 Z1201 56),(R u56 Z1201 56)⟩,(R Z2634 u52 52),Z3923⟩,⟨⟨Z519,(R (R (R Z5661 u100 100) u102 102) u124 124),Z519,Z519⟩,(R u126 Z1546 126),(R u121 Z2963 121),(R Z4482 u100 100)⟩,⟨⟨(R u71 Z749 71),(R Z6858 u40 40),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1767,Z3427,(R (R Z5003 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5247 u100 100) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,(R Z7197 u40 40),Z1088,Z1088⟩,(R u62 Z2362 62),Z3741⟩,⟨⟨(R u71 Z330 71),Z5516,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1274 121),(R (R Z7592 u28 28) u40 40),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2664,(R Z4139 u84 84)⟩,⟨⟨Z609,(R (R Z5725 u102 102) u112 112),Z609,Z609⟩,Z1591,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4615 u107 107) u124 124)⟩,⟨⟨(R u76 Z801 76),Z6892,(R u76 Z801 76),(R u76 Z801 76)⟩,(R Z1894 u53 53),Z3495,(R (R Z5062 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5286,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1123,Z7275,Z1123,Z1123⟩,(R (R (R Z2452 u107 107) u112 112) u127 127),Z3829⟩,⟨⟨(R u71 Z366 71),(R (R Z5552 u107 107) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1375,(R Z7716 u52 52),Z1375,Z1375⟩,(R u62 (R u56 Z2786 56) 62),Z4231⟩,⟨⟨Z654,(R (R Z5821 u112 112) u124 124),Z654,Z654⟩,Z1637,Z3319,(R Z4915 u84 84)⟩,⟨⟨(R u26 Z875 26),Z6937,(R u26 Z875 26),(R u26 Z875 26)⟩,(R u7 Z1996 7),Z3533,(R (R Z5104 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5158 u84 84) u107 107) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z940,(R Z7030 u40 40),Z940,Z940⟩,(R u121 (R u106 Z2115 106) 121),Z3611⟩,⟨⟨Z247,(R Z5441 u124 124),Z247,Z247⟩,⟨(R u71 Z1167 71),(R Z7446 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2586 u52 52) u58 58),Z3879⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z5619 u107 107),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1481,(R (R Z7825 u40 40) u52 52),Z1481,Z1481⟩,(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),(R Z4415 u124 124)⟩,⟨⟨(R u7 Z716 7),(R Z6804 u52 52),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u65 Z1695 65),Z3385,Z4974⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5220 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1044,Z7119,Z1044,Z1044⟩,(R Z2318 u61 61),Z3656⟩,⟨⟨(R u7 Z317 7),(R Z5481 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,(R Z7512 u28 28),Z1222,Z1222⟩,Z2643,Z4054⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z5675 u100 100) u107 107),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,(R u63 Z1557 63),(R u57 Z3020 57),(R Z4492 u100 100)⟩,⟨⟨Z773,(R Z6869 u40 40),Z773,Z773⟩,Z1776,Z3443,(R Z5007 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5252 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1102 u30 30),(R Z7222 u40 40),(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2402,Z3762⟩,⟨⟨Z334,(R Z5524 u100 100),Z334,Z334⟩,⟨(R u121 Z1280 121),Z7615,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R Z4158 u84 84)⟩,⟨⟨Z629,(R (R (R Z5736 u102 102) u112 112) u124 124),Z629,Z629⟩,(R Z1603 u127 127),(R u126 Z3201 126),(R Z4643 u124 124)⟩,⟨⟨(R u1 Z817 1),(R Z6896 u40 40),(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1919 u102 102),Z3503,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5301 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1127,(R Z7286 u40 40),Z1127,Z1127⟩,(R (R Z2477 u44 44) u64 64),Z3854⟩,⟨⟨(R u71 Z370 71),Z5560,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1385,(R Z7738 u28 28),Z1385,Z1385⟩,(R u62 Z2792 62),Z4319⟩,⟨⟨Z665,(R (R Z5845 u112 112) u124 124),Z665,Z665⟩,Z1642,Z3333,Z4929⟩,⟨⟨(R u26 Z884 26),(R Z6957 u52 52),(R u26 Z884 26),(R u26 Z884 26)⟩,(R u71 Z2012 71),Z3563,(R (R Z5113 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5166 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z964 u84 84),(R Z7058 u28 28),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u121 Z2128 121),Z3616⟩,⟨⟨Z270,(R (R Z5447 u100 100) u112 112),Z270,Z270⟩,⟨(R u71 Z1174 71),(R Z7456 u40 40),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2605,Z3883⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z5627,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,(R Z1497 u125 125),(R u57 Z2946 57),(R Z4435 u107 107)⟩,⟨⟨(R u7 Z723 7),(R Z6816 u52 52),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1706,Z3412,(R Z4984 u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5228 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),(R Z7147 u40 40),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2336,Z3672⟩,⟨⟨(R u71 Z321 71),(R Z5489 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z7526 u28 28) u40 40),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2647,(R Z4086 u107 107)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z5685 u100 100) u124 124),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,(R u63 Z1571 63),(R u63 (R u57 Z3030 57) 63),(R Z4523 u102 102)⟩,⟨⟨(R Z780 u12 12),Z6884,(R Z780 u12 12),(R Z780 u12 12)⟩,(R (R Z1813 u100 100) u107 107),Z3452,Z5030⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5261 u102 102) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1106,Z7247,Z1106,Z1106⟩,(R u63 Z2409 63),Z3780⟩,⟨⟨(R u7 Z339 7),(R (R Z5530 u100 100) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z7636,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R u117 Z2764 117),(R (R Z4183 u84 84) u124 124)⟩,⟨⟨Z644,(R (R Z5794 u107 107) u124 124),Z644,Z644⟩,Z1614,(R u63 Z3231 63),(R Z4687 u124 124)⟩,⟨⟨(R u65 Z845 65),(R Z6907 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1948 u40 40),Z3517,(R (R Z5090 u84 84) u100 100)⟩⟩,⟨⟨⟨Z164,Z5423,Z164,Z164⟩,⟨(R u7 Z1137 7),(R Z7302 u40 40),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2535 121),Z3861⟩,⟨⟨(R u1 Z392 1),(R (R Z5570 u112 112) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,(R Z7751 u28 28),Z1390,Z1390⟩,Z2825,(R Z4363 u124 124)⟩,⟨⟨(R Z677 u30 30),(R Z6726 u40 40),(R Z677 u30 30),(R Z677 u30 30)⟩,Z1650,Z3341,Z4953⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6980 u52 52),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u71 Z2019 71),Z3570,(R Z5121 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5173 u84 84) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R Z7072 u28 28),Z969,Z969⟩,Z2202,Z3620⟩,⟨⟨Z294,(R (R Z5455 u102 102) u107 107),Z294,Z294⟩,⟨(R u56 Z1195 56),Z7471,(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R Z2612 u122 122),Z3899⟩,⟨⟨Z512,(R (R Z5636 u112 112) u124 124),Z512,Z512⟩,(R u126 Z1535 126),(R u121 Z2956 121),Z4450⟩,⟨⟨(R u71 Z740 71),(R Z6837 u52 52),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1725,Z3418,(R (R Z4993 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5239,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1070,(R Z7164 u40 40),Z1070,Z1070⟩,(R (R Z2346 u110 110) u125 125),Z3733⟩,⟨⟨(R u71 Z326 71),(R Z5512 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z7578 u28 28),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z2660,(R Z4129 u84 84)⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z5696 u100 100) u124 124),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,Z1581,(R u121 Z3059 121),(R Z4535 u102 102)⟩,⟨⟨(R u76 Z790 76),Z6888,(R u76 Z790 76),(R u76 Z790 76)⟩,Z1822,Z3470,(R (R Z5040 u112 112) u124 124)⟩⟩,⟨⟨⟨Z88,(R Z5277 u107 107),Z88,Z88⟩,⟨Z1115,(R Z7254 u28 28),Z1115,Z1115⟩,(R (R (R Z2448 u107 107) u112 112) u127 127),Z3823⟩,⟨⟨(R u71 Z362 71),(R Z5536 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1363 u28 28),(R Z7696 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R u117 Z2770 117) u125 125),(R Z4205 u100 100)⟩,⟨⟨Z650,(R (R Z5805 u107 107) u124 124),Z650,Z650⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4908 u84 84)⟩,⟨⟨(R u65 Z853 65),Z6923,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1990 7),Z3524,(R Z5096 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5429 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R Z7406 u40 40),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 (R u117 Z2544 117) 121),Z3866⟩,⟨⟨(R u65 Z421 65),(R Z5592 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u76 Z1426 76),(R (R Z7762 u28 28) u40 40),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u63 Z2842 63),(R Z4379 u102 102)⟩,⟨⟨(R Z702 u110 110),Z6751,(R Z702 u110 110),(R Z702 u110 110)⟩,Z1654,Z3355,(R Z4959 u112 112)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z6996 u28 28) u40 40),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),Z3579,(R (R Z5130 u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5142 u84 84) u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z928,(R Z7025 u52 52),Z928,Z928⟩,(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),Z3596⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5436 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R Z7434 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2581 u52 52) u58 58),Z3876⟩,⟨⟨Z436,(R (R Z5606 u102 102) u124 124),Z436,Z436⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7809 u40 40),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R Z4396 u112 112)⟩,⟨⟨(R u7 Z710 7),Z6786,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u65 Z1689 65),Z3378,(R Z4968 u102 102)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5211 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z7099,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,Z2299,Z3649⟩,⟨⟨(R u7 Z308 7),(R (R Z5474 u107 107) u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u56 Z1202 56),(R Z7491 u28 28),(R u56 Z1202 56),(R u56 Z1202 56)⟩,(R Z2635 u52 52),(R Z3939 u107 107)⟩,⟨⟨(R u76 Z520 76),(R (R Z5672 u100 100) u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,(R Z1547 u90 90),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4483 u100 100)⟩,⟨⟨(R u71 Z751 71),(R Z6864 u40 40),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1768,Z3428,(R Z5004 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5249 u100 100) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1098 u30 30),(R Z7200 u52 52),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u62 Z2364 62),Z3756⟩,⟨⟨(R u71 Z331 71),(R Z5519 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R Z7594 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2665,(R (R Z4144 u84 84) u100 100)⟩,⟨⟨Z621,(R Z5726 u102 102),Z621,Z621⟩,Z1600,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4624 u112 112)⟩,⟨⟨(R Z808 u112 112),Z6893,(R Z808 u112 112),(R Z808 u112 112)⟩,(R Z1897 u53 53),Z3498,(R (R Z5064 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5290 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1124,(R Z7276 u52 52),Z1124,Z1124⟩,(R (R Z2453 u107 107) u127 127),Z3830⟩,⟨⟨(R u71 Z367 71),(R Z5553 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1376,(R (R Z7725 u40 40) u52 52),Z1376,Z1376⟩,(R u62 (R u56 Z2787 56) 62),(R Z4247 u124 124)⟩,⟨⟨Z657,Z5823,Z657,Z657⟩,Z1638,Z3321,(R (R Z4919 u84 84) u124 124)⟩,⟨⟨Z877,Z6939,Z877,Z877⟩,(R u7 Z1997 7),Z3534,(R Z5107 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5159 u84 84) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z942,(R Z7036 u52 52),Z942,Z942⟩,(R u121 (R u106 Z2117 106) 121),Z3613⟩,⟨⟨Z267,(R (R Z5443 u100 100) u102 102),Z267,Z267⟩,⟨(R u71 Z1169 71),(R (R Z7448 u28 28) u40 40),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2596,Z3880⟩,⟨⟨(R u76 Z467 76),(R (R Z5623 u107 107) u124 124),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1487,(R (R Z7846 u40 40) u52 52),Z1487,Z1487⟩,(R u57 Z2939 57),(R Z4422 u100 100)⟩,⟨⟨(R u7 Z719 7),(R Z6808 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u65 Z1698 65),Z3386,(R Z4977 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5223 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1046 u53 53),Z7120,(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R Z2319 u61 61),Z3663⟩,⟨⟨(R u71 Z318 71),Z5482,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),(R Z7517 u40 40),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2644,Z4066⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u76 Z580 76),(R u76 Z580 76)⟩,(R u63 Z1560 63),(R u57 Z3021 57),(R Z4494 u100 100)⟩,⟨⟨Z774,(R Z6875 u40 40),Z774,Z774⟩,Z1788,Z3445,(R (R Z5010 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5256 u100 100) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,Z7224,Z1103,Z1103⟩,(R u63 Z2404 63),Z3763⟩,⟨⟨(R u7 Z335 7),(R (R Z5525 u100 100) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1282 u90 90),(R Z7616 u52 52),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u117 Z2746 117),(R (R Z4162 u84 84) u112 112)⟩,⟨⟨Z631,(R (R Z5741 u102 102) u124 124),Z631,Z631⟩,(R Z1604 u127 127),(R u126 Z3203 126),(R Z4651 u112 112)⟩,⟨⟨(R u1 Z823 1),Z6898,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1945 u40 40),Z3505,(R (R Z5071 u84 84) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5419 u100 100),Z141,Z141⟩,⟨Z1128,(R Z7297 u28 28),Z1128,Z1128⟩,(R (R (R Z2480 u40 40) u44 44) u64 64),Z3858⟩,⟨⟨Z386,(R Z5564 u124 124),Z386,Z386⟩,⟨Z1387,(R Z7740 u28 28),Z1387,Z1387⟩,(R u126 (R u117 Z2803 117) 126),(R Z4322 u100 100)⟩,⟨⟨Z667,Z6713,Z667,Z667⟩,Z1643,Z3335,(R Z4930 u112 112)⟩,⟨⟨Z887,(R Z6961 u28 28),Z887,Z887⟩,(R u71 Z2013 71),Z3564,(R (R Z5115 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5167 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),Z7059,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u108 (R u106 Z2164 106) 108),Z3617⟩,⟨⟨Z271,(R Z5448 u100 100),Z271,Z271⟩,⟨(R u71 Z1175 71),Z7461,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2607 u122 122),Z3884⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z5630 u124 124),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,(R Z1498 u125 125),(R u57 Z2947 57),Z4439⟩,⟨⟨(R u7 Z725 7),(R Z6824 u40 40),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1712,Z3413,Z4985⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5233 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),(R Z7150 u52 52),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R (R Z2342 u110 110) u125 125),Z3675⟩,⟨⟨(R u71 Z322 71),(R (R Z5492 u112 112) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z7529 u28 28) u52 52),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2649,Z4092⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z5687 u100 100) u112 112),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,(R u63 Z1572 63),(R u63 (R u57 Z3031 57) 63),(R Z4524 u102 102)⟩,⟨⟨(R Z783 u12 12),Z6885,(R Z783 u12 12),(R Z783 u12 12)⟩,(R (R Z1815 u100 100) u107 107),Z3456,Z5031⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5262 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R Z7248 u28 28),Z1108,Z1108⟩,(R u63 Z2411 63),Z3783⟩,⟨⟨(R u7 Z340 7),(R (R Z5533 u102 102) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7668 u40 40),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R (R u117 Z2766 117) u125 125),Z4195⟩,⟨⟨Z646,(R (R Z5796 u107 107) u112 112),Z646,Z646⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4703 u124 124)⟩,⟨⟨(R u65 Z847 65),(R Z6912 u40 40),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1949,Z3519,(R (R Z5091 u84 84) u102 102)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5424 u112 112),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1139 7),(R (R Z7357 u28 28) u40 40),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 (R u117 Z2538 117) 121),Z3862⟩,⟨⟨(R u1 Z396 1),(R (R Z5589 u100 100) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1391,(R (R Z7752 u28 28) u52 52),Z1391,Z1391⟩,(R u63 (R u56 Z2830 56) 63),Z4371⟩,⟨⟨Z680,(R Z6743 u40 40),Z680,Z680⟩,Z1651,Z3351,(R Z4954 u100 100)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6982 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u71 Z2021 71),Z3572,(R (R Z5125 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5176 u84 84) u112 112) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,Z7073,Z971,Z971⟩,Z2204,Z3642⟩,⟨⟨(R Z295 u102 102),(R Z5456 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u56 Z1197 56),(R Z7472 u52 52),(R u56 Z1197 56),(R u56 Z1197 56)⟩,Z2613,(R Z3903 u84 84)⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5654 u100 100) u102 102) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,(R u126 Z1536 126),(R u121 Z2957 121),(R Z4463 u124 124)⟩,⟨⟨(R u71 Z742 71),(R Z6839 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u106 Z1746 106),Z3422,(R (R Z4995 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5240 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R (R Z7165 u40 40) u52 52),Z1076,Z1076⟩,(R u62 Z2351 62),Z3735⟩,⟨⟨(R u71 Z327 71),Z5513,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z7583 u40 40),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,Z2661,(R Z4131 u84 84)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5719 u102 102) u107 107),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,Z1582,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R Z4547 u102 102) u124 124)⟩,⟨⟨(R u76 Z795 76),Z6889,(R u76 Z795 76),(R u76 Z795 76)⟩,(R (R (R Z1839 u40 40) u44 44) u52 52),Z3471,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5278 u107 107) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R (R Z7255 u28 28) u52 52),Z1118,Z1118⟩,(R (R Z2449 u107 107) u112 112),Z3826⟩,⟨⟨(R u71 Z363 71),(R Z5537 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),Z7698,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R u117 Z2771 117) u125 125),(R Z4211 u102 102)⟩,⟨⟨Z651,(R (R Z5809 u107 107) u124 124),Z651,Z651⟩,Z1633,(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R Z4910 u84 84) u102 102)⟩,⟨⟨Z859,Z6925,Z859,Z859⟩,(R u7 Z1992 7),Z3528,(R (R Z5100 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5431 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),Z7416,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2548 121),Z3868⟩,⟨⟨(R u65 Z424 65),(R Z5593 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z7766 u28 28) u52 52),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,(R u63 Z2843 63),(R Z4386 u107 107)⟩,⟨⟨(R Z703 u110 110),Z6757,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1655,Z3357,Z4960⟩,⟨⟨Z917,(R (R Z6999 u28 28) u52 52),Z917,Z917⟩,(R (R (R Z2078 u100 100) u102 102) u112 112),Z3589,(R (R Z5132 u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5143 u84 84) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,(R Z7028 u40 40),Z935,Z935⟩,Z2083,Z3606⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5437,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),Z7435,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2582 u52 52) u58 58),Z3877⟩,⟨⟨Z440,(R Z5617 u107 107),Z440,Z440⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z7810 u40 40) u52 52),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R u56 (R Z2900 u52 52) 56) u64 64),Z4399⟩,⟨⟨(R u7 Z713 7),(R Z6788 u40 40),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u65 Z1692 65),Z3382,(R Z4970 u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5214,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z7102 u40 40),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,Z2310,Z3651⟩,⟨⟨(R u7 Z314 7),(R Z5475 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1203,(R Z7496 u40 40),Z1203,Z1203⟩,Z2640,(R Z3967 u124 124)⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5673 u100 100) u107 107) u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,Z1553,Z3018,(R (R Z4486 u100 100) u112 112)⟩,⟨⟨Z758,Z6866,Z758,Z758⟩,Z1770,Z3430,(R (R Z5005 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5250 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1100 u30 30),(R Z7210 u40 40),(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u62 Z2368 62),Z3759⟩,⟨⟨(R u71 Z332 71),(R (R Z5521 u100 100) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R Z7607 u40 40),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z4146 u84 84) u102 102)⟩,⟨⟨Z625,(R (R Z5730 u102 102) u124 124),Z625,Z625⟩,(R Z1601 u127 127),(R u62 Z3191 62),Z4627⟩,⟨⟨Z811,Z6894,Z811,Z811⟩,(R u117 Z1911 117),Z3500,(R Z5065 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5292 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1125,(R Z7284 u40 40),Z1125,Z1125⟩,Z2458,Z3832⟩,⟨⟨(R u71 Z368 71),(R (R Z5557 u107 107) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1378,(R Z7734 u28 28),Z1378,Z1378⟩,(R u62 Z2789 62),(R Z4248 u124 124)⟩,⟨⟨Z659,(R Z5826 u124 124),Z659,Z659⟩,Z1639,Z3324,Z4924⟩,⟨⟨(R u26 Z879 26),(R Z6941 u40 40),(R u26 Z879 26),(R u26 Z879 26)⟩,(R u71 Z2007 71),Z3545,(R (R Z5108 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,Z7045,Z943,Z943⟩,(R u121 (R u106 Z2119 106) 121),Z3614⟩,⟨⟨Z268,(R (R Z5445 u100 100) u107 107),Z268,Z268⟩,⟨(R u71 Z1171 71),(R (R Z7451 u28 28) u52 52),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2598,Z3881⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z5625 u112 112),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,(R Z1495 u125 125),(R u57 Z2940 57),(R Z4427 u102 102)⟩,⟨⟨(R u7 Z720 7),(R Z6813 u40 40),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u65 Z1700 65),Z3388,(R Z4979 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5224 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,(R (R Z7132 u28 28) u40 40),Z1054,Z1054⟩,(R Z2320 u61 61),Z3670⟩,⟨⟨(R u71 Z319 71),(R Z5486 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z7519,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2645,(R Z4074 u100 100)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z5680 u100 100) u112 112),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,(R u63 Z1563 63),(R u57 Z3022 57),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨Z778,(R (R Z6876 u40 40) u52 52),Z778,Z778⟩,Z1790,Z3446,(R Z5021 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5259 u102 102) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1104,Z7239,Z1104,Z1104⟩,Z2406,Z3776⟩,⟨⟨(R u7 Z336 7),(R Z5526 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z7624 u40 40),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u117 Z2758 117),(R (R Z4164 u84 84) u112 112)⟩,⟨⟨Z632,(R (R Z5745 u102 102) u124 124),Z632,Z632⟩,(R Z1605 u127 127),(R u126 Z3208 126),(R Z4655 u112 112)⟩,⟨⟨(R u65 Z840 65),(R Z6899 u52 52),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1946 u40 40),Z3510,(R Z5088 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5420 u102 102),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1129,Z7298,Z1129,Z1129⟩,Z2507,Z3859⟩,⟨⟨Z387,(R Z5566 u112 112),Z387,Z387⟩,⟨Z1388,(R (R Z7743 u28 28) u40 40),Z1388,Z1388⟩,(R u126 (R u117 Z2807 117) 126),(R Z4327 u102 102)⟩,⟨⟨Z670,Z6714,Z670,Z670⟩,Z1646,Z3337,(R Z4935 u124 124)⟩,⟨⟨Z897,(R Z6966 u40 40),Z897,Z897⟩,(R u71 Z2016 71),Z3566,(R Z5119 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5170 u84 84) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z7061,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u108 (R u106 Z2177 106) 108),Z3618⟩,⟨⟨Z287,(R Z5449 u100 100),Z287,Z287⟩,⟨Z1182,(R Z7463 u40 40),Z1182,Z1182⟩,(R Z2608 u122 122),Z3885⟩,⟨⟨(R u106 Z484 106),(R Z5632 u112 112),(R u106 Z484 106),(R u106 Z484 106)⟩,(R Z1499 u125 125),(R (R (R u57 Z2948 57) u58 58) u61 61),Z4440⟩,⟨⟨(R u71 Z733 71),(R Z6829 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1713,Z3415,(R Z4989 u124 124)⟩⟩,⟨⟨⟨Z35,(R Z5235 u100 100),Z35,Z35⟩,⟨(R u117 Z1064 117),(R Z7153 u40 40),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R (R Z2344 u110 110) u125 125),Z3677⟩,⟨⟨(R u71 Z324 71),Z5494,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,(R Z7547 u40 40),Z1235,Z1235⟩,Z2652,Z4103⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u76 Z589 76),(R u76 Z589 76)⟩,Z1574,(R u57 Z3032 57),(R (R Z4528 u102 102) u112 112)⟩,⟨⟨(R u76 Z785 76),Z6886,(R u76 Z785 76),(R u76 Z785 76)⟩,(R (R Z1816 u100 100) u107 107),Z3458,(R Z5034 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5263 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1110,(R Z7249 u28 28),Z1110,Z1110⟩,(R u63 Z2413 63),Z3787⟩,⟨⟨(R u7 Z342 7),(R Z5534 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,(R (R Z7692 u28 28) u40 40),Z1341,Z1341⟩,(R (R u117 Z2767 117) u125 125),Z4199⟩,⟨⟨Z647,(R (R Z5797 u107 107) u112 112),Z647,Z647⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4906 u84 84)⟩,⟨⟨(R u65 Z849 65),Z6920,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1950 u40 40),Z3521,(R Z5094 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z5425,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1141 7),(R Z7378 u40 40),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2541 121),Z3863⟩,⟨⟨(R u1 Z398 1),(R Z5590 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,(R (R Z7760 u28 28) u40 40),Z1392,Z1392⟩,(R u63 (R u56 Z2833 56) 63),(R Z4374 u100 100)⟩,⟨⟨Z683,Z6745,Z683,Z683⟩,Z1652,Z3352,(R Z4955 u102 102)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6983,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u71 Z2022 71),Z3574,(R (R (R Z5127 u84 84) u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5181 u84 84) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,Z7075,Z973,Z973⟩,Z2207,Z3644⟩,⟨⟨(R Z296 u102 102),(R (R Z5457 u102 102) u112 112),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u56 Z1198 56),(R Z7480 u40 40),(R u56 Z1198 56),(R u56 Z1198 56)⟩,Z2625,Z3915⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5656 u100 100) u102 102) u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u126 Z1541 126),(R u121 Z2961 121),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u71 Z745 71),(R (R Z6843 u28 28) u40 40),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u106 Z1758 106),Z3424,(R Z4996 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5241,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R Z7166 u40 40),Z1077,Z1077⟩,(R u62 Z2356 62),Z3737⟩,⟨⟨(R u71 Z328 71),(R Z5514 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z7586 u52 52),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,Z2662,(R Z4135 u84 84)⟩,⟨⟨(R u76 Z593 76),(R (R Z5720 u102 102) u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1585,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z4548 u102 102) u124 124)⟩,⟨⟨(R u76 Z796 76),Z6890,(R u76 Z796 76),(R u76 Z796 76)⟩,(R (R (R Z1844 u40 40) u44 44) u52 52),Z3472,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5283 u107 107) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,(R Z7267 u40 40),Z1119,Z1119⟩,(R (R (R Z2450 u107 107) u112 112) u127 127),Z3827⟩,⟨⟨(R u71 Z364 71),(R (R Z5540 u102 102) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1369,(R Z7707 u40 40),Z1369,Z1369⟩,Z2772,Z4222⟩,⟨⟨Z652,(R Z5817 u112 112),Z652,Z652⟩,Z1634,Z3317,(R Z4913 u84 84)⟩,⟨⟨Z864,(R Z6927 u40 40),Z864,Z864⟩,(R u7 Z1993 7),Z3530,(R Z5102 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5432 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R Z7418 u40 40),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 (R u117 Z2550 117) 121),Z3873⟩,⟨⟨(R u65 Z428 65),(R (R Z5596 u100 100) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R Z7777 u40 40),Z1447,Z1447⟩,(R u117 Z2863 117),(R Z4387 u107 107)⟩,⟨⟨(R Z704 u110 110),(R Z6759 u40 40),(R Z704 u110 110),(R Z704 u110 110)⟩,Z1657,Z3372,(R Z4964 u124 124)⟩,⟨⟨Z919,(R Z7011 u40 40),Z919,Z919⟩,(R (R (R Z2079 u100 100) u102 102) u120 120),Z3591,(R (R (R Z5136 u84 84) u100 100) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19398 ok19398)
