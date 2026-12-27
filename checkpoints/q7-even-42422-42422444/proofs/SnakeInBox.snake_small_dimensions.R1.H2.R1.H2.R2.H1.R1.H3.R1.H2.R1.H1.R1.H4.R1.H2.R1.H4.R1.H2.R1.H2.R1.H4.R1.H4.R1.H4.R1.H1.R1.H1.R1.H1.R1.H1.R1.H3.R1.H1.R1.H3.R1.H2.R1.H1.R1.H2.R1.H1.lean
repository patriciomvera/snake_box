import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s16901 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 891813892429758502) (lf 155653) (lf 155653)) (lf 106115691372719) (lf 2056413) (lf 1130507970007253012)) (node (lf 1252030385236402194) (lf 6107553867) (lf 3359035) (lf 1130512369530224682)) (node (lf 15235113123) (lf 761885) (lf 1490998) (lf 891803990382395400)) (node (lf 11879702699) (lf 199018987208746) (lf 136353669906516) (lf 7305658332095684329492))) (node (node (node (lf 2483134469) (lf 972870984980430890) (lf 2483134469) (lf 2483134469)) (lf 106115691421881) (lf 3162371) (lf 137999044313114)) (node (lf 119857237680274) (lf 6107603027) (lf 3359067) (lf 16845832296)) (node (lf 10847144912193109418018) (lf 1810649) (lf 126458065109076) (lf 108858631045128)) (node (lf 12953460911) (lf 974947) (lf 9150566939844758159404) (lf 8781559987581718446100))) (node (node (node (lf 253969) (lf 122058139566174) (lf 253969) (lf 253969)) (lf 14161600707) (lf 3162383) (lf 138000520839200)) (node (lf 2214846487) (lf 9003002018649834406036) (lf 3457387) (lf 1130534361910591562)) (node (lf 11678343330) (lf 1603338648727093284) (lf 8486322014807327686684) (lf 891789696731185164)) (node (lf 105015777091751) (lf 9224480056518695862450) (lf 9372063008604333998182) (lf 909809595080851478))) (node (node (lf 10134659219) (lf 1884359) (lf 3277089) (lf 1130534359360454692)) (node (lf 10625612834976808796176) (lf 52232909840411) (lf 3375485) (lf 891794094777597960)) (node (lf 8707709976289488486564) (lf 131407143526567) (lf 119858310889516) (lf 8191246158425383026700)) (node (lf 21072691242) (lf 17114783975) (lf 1130485979237498892) (lf 972874282441244704)))) (node (node (node (node (lf 1204357) (lf 7969849215037097885734) (lf 1204357) (lf 1204357)) (lf 140200686117023) (lf 1126034063100707004) (lf 137998775877654)) (node (lf 1269787) (lf 14631395522) (lf 3440961) (lf 1130534359763107882)) (node (lf 125905692565667) (lf 1810645) (lf 1867876) (lf 104465953177608)) (node (lf 12819226795) (lf 1957999) (lf 136354072559706) (lf 891813891221798932))) (node (node (node (lf 11074183301) (lf 972874283515314224) (lf 11074183301) (lf 11074183301)) (lf 869299194305118384) (lf 3252619) (lf 1130500273828397082)) (node (lf 18143888236557) (lf 14295916691) (lf 3318163) (lf 1130514569895690302)) (node (lf 126456052375714) (lf 827491) (lf 136354072559706) (lf 122052770775048)) (node (lf 12282388627) (lf 2007267) (lf 9371810780636921724982) (lf 693636812966674454))) (node (node (node (lf 1433759) (lf 7969885260326791331908) (lf 1433759) (lf 1433759)) (lf 696389) (lf 3293455) (lf 138002265882656)) (node (lf 4228112411) (lf 5973270551) (lf 3359091) (lf 666609712007053320)) (node (lf 24741897609229) (lf 1099008066820260004) (lf 9371810766343270563868) (lf 7305649320498383061004)) (node (lf 105015642841255) (lf 2023543) (lf 16844587016) (lf 891797393312579610))) (node (node (lf 14161240211) (lf 4765294601) (lf 3260711) (lf 1130507971215212582)) (node (lf 1335331) (lf 122610379350171) (lf 3473789) (lf 909809593067159560)) (node (lf 8707709976289488437388) (lf 1108016365720846502) (lf 139649520484396) (lf 7305586274501646270484)) (node (lf 12953559213) (lf 1693419988264484952) (lf 1130500272888872972) (lf 909835981346619424)))) (node (node (node (node (lf 1597587) (lf 8781559997477323096102) (lf 1597587) (lf 1597587)) (lf 1144019871287656622) (lf 1720444884563640382) (lf 138001058545686)) (node (lf 6107127827) (lf 5302214727) (lf 3440973) (lf 1130514568956166192)) (node (lf 1026915284114751620) (lf 8523604059) (lf 116559775957036) (lf 12348882952)) (node (lf 16040583343) (lf 13503584176538181550126) (lf 139653412798566) (lf 7453340371076686266388))) (node (node (node (lf 145136608681988) (lf 999903583229689918) (lf 145136608681988) (lf 145136608681988)) (lf 106115490054320) (lf 3211529) (lf 1130512368456482842)) (node (lf 103914386186389) (lf 51132995625029) (lf 3457381) (lf 1130534361105285182)) (node (lf 3154485291) (lf 15369789603) (lf 100066027552796) (lf 675616912067182604)) (node (lf 20669825044) (lf 2023635) (lf 9372062982216054931510) (lf 7453250300183650320406))) (node (node (node (lf 3288473613) (lf 8781560015069509140550) (lf 3288473613) (lf 3288473613)) (lf 125908377182341) (lf 3277079) (lf 1130494776941264932)) (node (lf 6375858207) (lf 729173) (lf 3408249) (lf 909804095508938760)) (node (lf 103915460059301) (lf 1892455) (lf 8412697168098940895260) (lf 7969786150348663422988)) (node (lf 9076626847213796245654) (lf 8121147447) (lf 138000520839176) (lf 972878684917268506))) (node (node (lf 117108525670547) (lf 7047159877) (lf 3260721) (lf 1130522264866586662)) (node (lf 11208532131) (lf 9224371956933029609626) (lf 1277980) (lf 891797393312530440)) (node (lf 4228259887) (lf 9076870067985174806694) (lf 139650191573046) (lf 7305604288900155785236)) (node (lf 1564735) (lf 136905775325369) (lf 1130514566540247052) (lf 122052770775072)))) (node (node (node (node (lf 872488965) (lf 972878685991010346) (lf 872488965) (lf 872488965)) (lf 1581121) (lf 1148555360443678942) (lf 1130514567211335702)) (node (lf 120407060603027) (lf 7449731143) (lf 3473749) (lf 138001461477438)) (node (lf 1324087980348203042) (lf 17114587295) (lf 116561118134336) (lf 972885277557686280)) (node (lf 1369121227842879504) (lf 139654017630382) (lf 8043645201829859950636) (lf 8191246162823429537812))) (node (node (node (lf 94568470126724) (lf 972886383511928902) (lf 94568470126724) (lf 94568470126724)) (lf 13624713411) (lf 3178765) (lf 1130534358689366042)) (node (lf 990895282651873420) (lf 119311307530437) (lf 3309929) (lf 138001997692998)) (node (lf 95669055742114) (lf 57731139264549) (lf 126454307012636) (lf 828747003226963980)) (node (lf 1396180759832092710) (lf 2056371) (lf 9372062987713613070400) (lf 7969849206241004863510))) (node (node (node (lf 1204243) (lf 1071967769371410506) (lf 1204243) (lf 1204243)) (lf 647239) (lf 3244315) (lf 1130507971080994852)) (node (lf 12819095703) (lf 16711885013) (lf 3506553) (lf 81366008102920)) (node (lf 103915728511117) (lf 61029808365607) (lf 9371972895929856196636) (lf 1071957875780075532)) (node (lf 16644513974) (lf 974951) (lf 138002265882632) (lf 891802890870751264))) (node (node (lf 116558232961156) (lf 1477237858288304136) (lf 3473717) (lf 1130500274902138922)) (node (lf 11476983971) (lf 761947) (lf 126454307012636) (lf 111055640723464)) (node (lf 7449468971) (lf 8121032805) (lf 126456722931776) (lf 891794094777696276)) (node (lf 35738356211759) (lf 2089211) (lf 137998641659924) (lf 999889284209819684))))) (node (node (node (node (node (lf 286725) (lf 909828290939273254) (lf 286725) (lf 286725)) (lf 106115691372703) (lf 2056381) (lf 1130525562193559572)) (node (lf 100066162565266) (lf 14631395522) (lf 3391803) (lf 1130514568553513002)) (node (lf 1351717) (lf 1810651) (lf 1572928) (lf 1071947978161569800)) (node (lf 11879702695) (lf 1941733) (lf 139652204838996) (lf 7305676346494193844244))) (node (node (node (lf 10000375941) (lf 972878686393663536) (lf 10000375941) (lf 10000375941)) (lf 106115691421873) (lf 3187075) (lf 1130493676758532122)) (node (lf 119857371898002) (lf 745555) (lf 3473755) (lf 138004682702958)) (node (lf 127005875298467) (lf 14899970264) (lf 136353669906516) (lf 1071965570347876360)) (node (lf 12953460909) (lf 974931) (lf 9372062976718496792620) (lf 999880488116797460))) (node (node (node (lf 385055) (lf 130854232637544) (lf 385055) (lf 385055)) (lf 15235342531) (lf 3211535) (lf 16845832224)) (node (lf 4228128799) (lf 9003002017000365523092) (lf 3285391) (lf 138003608305758)) (node (lf 1417261) (lf 125909316706469) (lf 7822284264148849655836) (lf 909804095509102604)) (node (lf 105015777091735) (lf 2040053) (lf 137998104625160) (lf 972859989864153110))) (node (node (lf 10403094675) (lf 15436669122) (lf 3178789) (lf 1130496976098770982)) (node (lf 1297054836638056464) (lf 50033349713947) (lf 3391869) (lf 999880487445102600)) (node (lf 8707655931444491223180) (lf 135805726941351) (lf 125355869110316) (lf 891789699013197836)) (node (lf 21072691226) (lf 17114783927) (lf 137998104789004) (lf 108863999754272)))) (node (node (node (node (lf 1335429) (lf 7453376409769309945894) (lf 1335429) (lf 1335429)) (lf 140200551833775) (lf 2089087) (lf 1130494776001740822)) (node (lf 1946378259) (lf 6241738765) (lf 3522881) (lf 138001058758704)) (node (lf 125905692565637) (lf 1810589) (lf 1884262) (lf 108863999754248)) (node (lf 16040452267) (lf 8523735143) (lf 139652607492186) (lf 972878684514615316))) (node (node (node (lf 13221666949) (lf 891817192172601406) (lf 13221666949) (lf 13221666949)) (lf 106115624304824) (lf 3285391) (lf 138001058578458)) (node (lf 15944730714125) (lf 14698569923) (lf 3514795) (lf 1130522266477199422)) (node (lf 126456052433063) (lf 843875) (lf 139652607492186) (lf 828743704692031500)) (node (lf 100067571941522) (lf 2007219) (lf 8486457137089800208438) (lf 891795194289324054))) (node (node (node (lf 1425566) (lf 891820485338775620) (lf 1425566) (lf 1425566)) (lf 827461) (lf 3195157) (lf 138003608223776)) (node (lf 6375596059) (lf 6375923735) (lf 3391859) (lf 693631310173929480)) (node (lf 26941055082509) (lf 1099004218327990436) (lf 8043735265026314502172) (lf 7969732107153134878732)) (node (lf 105015642742935) (lf 8523817079) (lf 137999715434504) (lf 972862187813208090))) (node (node (lf 1220629) (lf 7047159879) (lf 3309863) (lf 1130511269750145062)) (node (lf 2617548835) (lf 122610245066907) (lf 3359103) (lf 82470351585288)) (node (lf 1433647) (lf 1071983720075411622) (lf 105565330604086) (lf 8191029990041315360788)) (node (lf 12953559197) (lf 206716307161192) (lf 138001058463756) (lf 999907975236206624)))) (node (node (node (node (lf 1597603) (lf 972868785957175334) (lf 1597603) (lf 1597603)) (lf 1144019871287656606) (lf 1720444884563509310) (lf 1130507970141470742)) (node (lf 10404368998033204142098) (lf 6375989323) (lf 3457357) (lf 1130525564072607792)) (node (lf 125355869642884) (lf 12913288357382577569822) (lf 125355869110316) (lf 972881979022753800)) (node (lf 8781505959783715651750) (lf 17114718439) (lf 139654620758136) (lf 855765300040679444))) (node (node (node (lf 1155085) (lf 104465953521726) (lf 1155085) (lf 1155085)) (lf 1597507) (lf 3227913) (lf 1130514567479771162)) (node (lf 846763051944411276) (lf 12544200349672429731908) (lf 3506533) (lf 1130525565414785092)) (node (lf 368683) (lf 15504007363) (lf 116558702215196) (lf 7305586270103599759372)) (node (lf 20669825044) (lf 2023603) (lf 9150566950839874437184) (lf 891813891356016662))) (node (node (node (lf 2214731785) (lf 972886378143219782) (lf 2214731785) (lf 2214731785)) (lf 116561454579844) (lf 3293463) (lf 1130496975964553252)) (node (lf 10671579287) (lf 8120901717) (lf 3424633) (lf 972854491231649800)) (node (lf 95119232770189) (lf 61029942616135) (lf 8486484144393913319452) (lf 891813890684928012)) (node (lf 9076653868811560468630) (lf 8523800679) (lf 16845832200) (lf 101165405372442))) (node (node (lf 117108525670533) (lf 5973254153) (lf 3375413) (lf 1130525563401519142)) (node (lf 11476967587) (lf 9224362949183415074970) (lf 94568469331996) (lf 972862187813158920)) (node (lf 7449485359) (lf 66527500755045) (lf 116561118134336) (lf 7969687075554907602964)) (node (lf 4362592311) (lf 136905708437720) (lf 1130525561656688652) (lf 7969759141945038684196)))) (node (node (node (node (lf 1409359877) (lf 101166479114282) (lf 1409359877) (lf 1409359877)) (lf 35738356162593) (lf 1148555360443678910) (lf 1130525562327777302)) (node (lf 86871888846994) (lf 7449862223) (lf 3490133) (lf 138001998348358)) (node (lf 1324114368627269666) (lf 139652943790238) (lf 125357211287616) (lf 107759119400968)) (node (lf 1369129474381430800) (lf 1958065) (lf 8486367059599694495788) (lf 891794097059708948))) (node (node (node (lf 10470137988) (lf 108864000032838) (lf 10470137988) (lf 10470137988)) (lf 14161584323) (lf 3195149) (lf 137999715434528)) (node (lf 990895282651824268) (lf 117112149942421) (lf 3359083) (lf 1130534361642156102)) (node (lf 95669055742114) (lf 1603338648727339076) (lf 139648446742556) (lf 7305604284502109274124)) (node (lf 105015777091763) (lf 1859795) (lf 9371981933915436531796) (lf 7453376400973216923670))) (node (node (lf 1543675923) (lf 843847) (lf 3178785) (lf 1130512369127571492)) (node (lf 14966579351) (lf 16644776148) (lf 3539321) (lf 747678904554258440)) (node (lf 103915460010125) (lf 65428391780391) (lf 9371981903129110954012) (lf 7305766414088694906892)) (node (lf 136352328261814) (lf 17114800375) (lf 138003608223752) (lf 972867685371379744))) (node (node (lf 116558702747780) (lf 1663051) (lf 3506485) (lf 138001058709546)) (node (lf 12013854883) (lf 6241869853) (lf 136349911810076) (lf 765702099425329160)) (node (lf 4228243495) (lf 1621361843598311524) (lf 136352327729216) (lf 972858889278324756)) (node (lf 69823350956087) (lf 2056411) (lf 1130493676355878932) (lf 7453250308979743342630))))) (node (node (node (node (node (lf 286739) (lf 101166210678822) (lf 286739) (lf 286739)) (lf 140200686117047) (lf 1941693) (lf 1130534358286712852)) (node (lf 10604437650) (lf 1663170) (lf 3506491) (lf 1130525563669954602)) (node (lf 6778363941) (lf 14832853205) (lf 1736788) (lf 891806189405683720)) (node (lf 12819243183) (lf 1941677) (lf 125358956118106) (lf 765693307493105684))) (node (node (node (lf 11074117765) (lf 7969849220534656024624) (lf 11074117765) (lf 11074117765)) (lf 106115691389105) (lf 3195139) (lf 1130494776270176282)) (node (lf 1286173) (lf 14698586323) (lf 3490139) (lf 1130511271360757822)) (node (lf 100067236438178) (lf 1859683) (lf 139652204838996) (lf 999910174259494920)) (node (lf 105564995961004) (lf 203417570787410) (lf 8043645207327418089526) (lf 7305604289999667413014))) (node (node (node (lf 647215) (lf 891817186803892286) (lf 647215) (lf 647215)) (lf 15235375299) (lf 3244303) (lf 138001460477984)) (node (lf 6375612447) (lf 9003002018649834291348) (lf 3309935) (lf 1130534363252768862)) (node (lf 26941055131685) (lf 130307497435301) (lf 8043645193033766928412) (lf 972854491231813644)) (node (lf 101717107859607) (lf 2007269) (lf 137998775795720) (lf 999881587628425238))) (node (node (lf 10403111059) (lf 5973270597) (lf 3162407) (lf 1130500274633703462)) (node (lf 10625612834976808796176) (lf 12765570287955625001034) (lf 3416479) (lf 693636807732150280)) (node (lf 8707709976289488486540) (lf 131407143297191) (lf 126455380754476) (lf 909804097522712588)) (node (lf 172627486654490) (lf 16577781943) (lf 1130494775330652172) (lf 12348882976)))) (node (node (node (node (lf 1597573) (lf 891803992664358950) (lf 1597573) (lf 1597573)) (lf 140200551833759) (lf 69826438225983) (lf 1130496975025029142)) (node (lf 50029725442067) (lf 182525104832580) (lf 3547567) (lf 1130507971886301232)) (node (lf 94569074278532) (lf 14832803997) (lf 2031736) (lf 111063023042568)) (node (lf 12819226791) (lf 7449927759) (lf 139653278580836) (lf 101165002719252))) (node (node (node (lf 13221798021) (lf 909831590682116158) (lf 13221798021) (lf 13221798021)) (lf 106115624304816) (lf 3318163) (lf 1130507970409906202)) (node (lf 18143888187405) (lf 14698569875) (lf 3391845) (lf 1130525565012131902)) (node (lf 1035927981531652258) (lf 15504023779) (lf 136354877866086) (lf 7305577262904345001996)) (node (lf 2523172) (lf 2056439) (lf 9371927874227233570870) (lf 82470351667222))) (node (node (node (lf 1140957193) (lf 972885278631592004) (lf 1140957193) (lf 1140957193)) (lf 6778691653) (lf 3162391) (lf 16845176864)) (node (lf 4228112407) (lf 12618104422856315781190) (lf 3252619) (lf 76967961526280)) (node (lf 97318390292645) (lf 9003074083391570215076) (lf 8412670146501176623132) (lf 7969741114352389636108)) (node (lf 9076653869361651925158) (lf 8121147495) (lf 137999849668616) (lf 7969786158045244817434))) (node (node (lf 5704491029) (lf 5973270537) (lf 3178801) (lf 1130512369261789222)) (node (lf 2885984291) (lf 9224371956933029675210) (lf 3383707) (lf 84664543035400)) (node (lf 3288719403) (lf 1108012517094375590) (lf 116560447045686) (lf 675621314945531924)) (node (lf 12684992669) (lf 206716307161176) (lf 1130507969470382092) (lf 108858631045152)))) (node (node (node (node (lf 106663500726404) (lf 7969786166841337839658) (lf 106663500726404) (lf 106663500726404)) (lf 1144019871287591070) (lf 1720444884026638398) (lf 1130511268676403222)) (node (lf 87421711769747) (lf 7449731147) (lf 3375445) (lf 138000521297968)) (node (lf 1368103) (lf 17114587355) (lf 136350985551916) (lf 891820483057057800)) (node (lf 1450033) (lf 16040911023) (lf 9371765739143089799212) (lf 7453376399873705295892))) (node (node (node (lf 3020136461) (lf 909834889216999492) (lf 3020136461) (lf 3020136461)) (lf 5033746499) (lf 3260681) (lf 1130525562596212762)) (node (lf 990878240020267148) (lf 12544200349672429731860) (lf 3539301) (lf 1130514570432561222)) (node (lf 385067) (lf 15504007331) (lf 119857237147676) (lf 7969669056758351577100)) (node (lf 1499191) (lf 2056419) (lf 9371927879724791709760) (lf 909828289865531414))) (node (node (node (lf 3288473609) (lf 999907975907491910) (lf 3288473609) (lf 3288473609)) (lf 125357547602052) (lf 3162395) (lf 1130500274499485732)) (node (lf 12819095707) (lf 991321) (lf 3449251) (lf 675621309442588680)) (node (lf 103915728511141) (lf 61029942616103) (lf 9150566931048665137180) (lf 972878683977744396)) (node (lf 12886417590) (lf 1040503) (lf 138001460477960) (lf 7969849208440028119066))) (node (node (lf 85771907383428) (lf 7046995977) (lf 3391797) (lf 137999850209318)) (node (lf 12013838499) (lf 1810525) (lf 116558702215196) (lf 84669374873608)) (node (lf 3154468903) (lf 7047274597) (lf 119859653066816) (lf 693635713455046676)) (node (lf 4362592303) (lf 136905708437688) (lf 1130534357749841932) (lf 7969786163542802956324)))) (node (node (node (node (lf 2483101701) (lf 7453340383171314171946) (lf 2483101701) (lf 2483101701)) (lf 175926223028272) (lf 1148555360443547838) (lf 137998776467478)) (node (lf 981871590655615122) (lf 1728595) (lf 3539285) (lf 138002266783818)) (node (lf 1324114369164140578) (lf 1827037) (lf 119860995244116) (lf 909835981346619400)) (node (lf 106114751783085) (lf 1941681) (lf 9150539918246993887276) (lf 7969903248337021779988))) (node (node (node (lf 11543879812) (lf 1071965575314260038) (lf 11543879812) (lf 11543879812)) (lf 15235326147) (lf 3260685) (lf 137999849668640)) (node (lf 1302559) (lf 119311307415701) (lf 3391851) (lf 1130525565817438282)) (node (lf 11678351531) (lf 1603338648727339044) (lf 8043555121041219354652) (lf 7969687071156861091852)) (node (lf 101717107957927) (lf 1859763) (lf 9371972930014716657754) (lf 8191246163922941165590))) (node (node (lf 1812111379) (lf 1630402) (lf 3211553) (lf 1130514568150859812)) (node (lf 14966841503) (lf 52233044189259) (lf 3187075) (lf 792714901499052040)) (node (lf 130303739076749) (lf 61029808136231) (lf 9372062967922403770396) (lf 7969849200743446724620)) (node (lf 16644571321) (lf 16712130791) (lf 16845176840) (lf 891803990382395424))) (node (node (lf 1237015) (lf 6107521091) (lf 3522869) (lf 1130507971483648042)) (node (lf 15235080355) (lf 761941) (lf 139648446742556) (lf 891802890870751240)) (node (lf 7449468967) (lf 7449698347) (lf 125358553464916) (lf 7305649324896429572116)) (node (lf 4228309039) (lf 3113052) (lf 1130494775867523092) (lf 855785095410728998))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1071957877524906022) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 140200686117039) (lf 1810621) (lf 1130488178931875862)) (node (lf 12215050386) (lf 1786059) (lf 3408193) (lf 138000118644778)) (node (lf 10773348923200854310916) (lf 14832853149) (lf 1785946) (lf 891809487940616200)) (node (lf 11745452199) (lf 15906676909) (lf 126458467762266) (lf 792714905257377812))) (node (node (node (lf 13221601413) (lf 891809490222497840) (lf 13221601413) (lf 13221601413)) (lf 106115557171377) (lf 3219847) (lf 1130496975293464602)) (node (lf 18143888236565) (lf 14295916739) (lf 3277151) (lf 1130512370872401982)) (node (lf 126455515504802) (lf 6913040483) (lf 126458467762266) (lf 118754235842568)) (node (lf 12282388643) (lf 2056437) (lf 9150449851752004452406) (lf 7969687076654419230742))) (node (node (node (lf 1216014783430770704) (lf 972881980096708670) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1613893) (lf 3260687) (lf 138001997414432)) (node (lf 2080595991) (lf 6376071191) (lf 3482023) (lf 138004682096744)) (node (lf 26941055131661) (lf 1099008066820260036) (lf 8486367050803601473564) (lf 999876089398689804)) (node (lf 135802102669479) (lf 2007253) (lf 137999044263944) (lf 101165404782618))) (node (node (lf 14161207443) (lf 7047012421) (lf 3227943) (lf 138001058676774)) (node (lf 1297071879269629968) (lf 12765561280206010400794) (lf 3441021) (lf 891795194289242120)) (node (lf 8707709974640019669132) (lf 1108016365720846534) (lf 136350985551916) (lf 999876090070286348)) (node (lf 21072527386) (lf 2039929) (lf 1130496974353940492) (lf 972881979022753824)))) (node (node (node (node (lf 1335443) (lf 909818391173873702) (lf 1335443) (lf 1335443)) (lf 864796144030826654) (lf 1720444884563640414) (lf 1130500273559961622)) (node (lf 6107144219) (lf 182525104783372) (lf 3457353) (lf 1130512369932877872)) (node (lf 125355869642914) (lf 1826911) (lf 2080894) (lf 118759604551688)) (node (lf 16040452263) (lf 8523735119) (lf 136354877866086) (lf 7305766418486741418004))) (node (node (node (lf 882795696851353733) (lf 972881985465417790) (lf 882795696851353733) (lf 882795696851353733)) (lf 106115624272048) (lf 3178761) (lf 1130511268944838682)) (node (lf 86322065875085) (lf 1744981) (lf 3424613) (lf 138001460822078)) (node (lf 1400875) (lf 15369789635) (lf 139654620758136) (lf 7969660049559096819724)) (node (lf 2523156) (lf 2023651) (lf 9371981917422762115126) (lf 738672809240461334))) (node (node (node (lf 2214731789) (lf 909835983359918150) (lf 2214731789) (lf 2214731789)) (lf 125908377182403) (lf 3227927) (lf 138004682096672)) (node (lf 6375596055) (lf 1777753) (lf 3375481) (lf 891789696731021320)) (node (lf 97318390292621) (lf 1099008066820014244) (lf 9371900838335818137628) (lf 7969759128750899150860)) (node (lf 9076653869361651925142) (lf 991351) (lf 138000118136840) (lf 891813891624452122))) (node (node (lf 10182981046450943836164) (lf 7047012361) (lf 3244337) (lf 1130514568285077542)) (node (lf 2886000675) (lf 9224371956933029675162) (lf 3408255) (lf 101165404733448)) (node (lf 3288719399) (lf 1108016365720617126) (lf 125356540198966) (lf 828747003763834900)) (node (lf 105565801250972) (lf 206716307046488) (lf 1130512367516958732) (lf 118754235842592)))) (node (node (node (node (lf 1089541) (lf 909828291207708714) (lf 1089541) (lf 1089541)) (lf 1144019320927797406) (lf 140203773386943) (lf 1130512368188047382)) (node (lf 120407194837147) (lf 6375989319) (lf 3391829) (lf 1130534360165761072)) (node (lf 56628540203047) (lf 14967070879) (lf 139650191573046) (lf 909834881834975240)) (node (lf 11215908654132681342992) (lf 17114718383) (lf 7822284272944942678060) (lf 7969885233938512265236))) (node (node (node (lf 9887652997286160605188) (lf 909835988728627270) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 13356277955) (lf 3293449) (lf 137999044902938)) (node (lf 990895282651873428) (lf 12544200349672429617172) (lf 3457383) (lf 1130525565549002822)) (node (lf 352291) (lf 1876069) (lf 125354795368476) (lf 675616916899020812)) (node (lf 34638307581975) (lf 2056403) (lf 9150620994035402981440) (lf 101165136936982))) (node (node (node (lf 3288604689) (lf 999910174930747466) (lf 3288604689) (lf 3288604689)) (lf 1630279) (lf 3195163) (lf 138001058660388)) (node (lf 14966579355) (lf 8120901717) (lf 3473785) (lf 693635708220506120)) (node (lf 97318390243469) (lf 57731273252903) (lf 9371927859933582409756) (lf 101164465848332)) (node (lf 136352328261814) (lf 8523800631) (lf 138001997414408) (lf 972862188887408666))) (node (node (lf 116558702747794) (lf 7047159817) (lf 3424565) (lf 1130534359494672422)) (node (lf 15235063971) (lf 6241869909) (lf 125354795368476) (lf 108856349032456)) (node (lf 4228243499) (lf 8121032807) (lf 125357211287616) (lf 101165002129428)) (node (lf 8523358271) (lf 136905573990584) (lf 1130485979774369812) (lf 891802893152731172)))) (node (node (node (node (lf 1409392645) (lf 891806191687614506) (lf 1409392645) (lf 1409392645)) (lf 175926223028256) (lf 1148555359906676926) (lf 1130534358420930582)) (node (lf 119857371906203) (lf 696403) (lf 3424599) (lf 138003608961118)) (node (lf 1324114369164197927) (lf 1827033) (lf 125358553464916) (lf 972886377069330440)) (node (lf 11879702701) (lf 15973843120) (lf 8486484153190006341676) (lf 8191264177221939052564))) (node (node (node (lf 11544002701) (lf 111063023288394) (lf 11544002701) (lf 11544002701)) (lf 13624729795) (lf 3293453) (lf 138000118136864)) (node (lf 2214846491) (lf 9003002018649834406084) (lf 3441003) (lf 138002266128458)) (node (lf 11544125602) (lf 1603336999258325028) (lf 8043600157037493141532) (lf 101164465258508)) (node (lf 101717107957911) (lf 1728691) (lf 9372063002007264231514) (lf 891795196571336726))) (node (node (lf 1812127763) (lf 15436669122) (lf 3244321) (lf 1130525563267301412)) (node (lf 999903581552459926) (lf 51133398212635) (lf 3219847) (lf 855765297221763080)) (node (lf 6936768500368374268044) (lf 108203214782563847118798918) (lf 116559775957036) (lf 7453376395475658784780)) (node (lf 4228210715) (lf 16712130743) (lf 138004682096648) (lf 972868784883023904))) (node (node (lf 3691175955) (lf 745547) (lf 3359031) (lf 1130511270018580522)) (node (lf 12013887651) (lf 6241820701) (lf 1409068) (lf 101166210138120)) (node (lf 7449600047) (lf 199018987405386) (lf 126458065109076) (lf 6272640663966070390804)) (node (lf 8523341879) (lf 2056429) (lf 1130496974890811412) (lf 882806693175001126))))))
set_option maxRecDepth 524288 in
private def p16901 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x84410a81b5039602f406e80d511a517ee318823f0c6514f601880010101084e09a83a70d16070646888b5031a100c20083fb07f207041088217024a086405e80dd01aa004c07880b90512084c32086290bd2195433c86930d2202a417081490a79084e2fd837d042517ee201840101720fec2f386530c4e18fc3418685029602a4170853c874f06342fd80f111aa04d420183f9074e02f406e80d901aa08c410881b511b5236646c804690eb21d402348df899a113a46dc8d30d15236622784cd0889234e30885d302e6015431588db00be21d6223887501010e9e0c6840307f20e9a2fdc18d08060fe42fd8215042e070411848c38c4e031c30646a389ba11322fdc6a308060ffc0c688c302c204d405e80dd01aa234c0bc88d90caa188c31d865f00ae0a6c46380a5014e00e401185fa91b304d40c688c30d46234c0bc80dd017a236432086930536174446ec01d00a6229e0188047114e10ba46cc135031a230c35188d301ba02f40a288d511b20fec02b837d050e192246cc17911b211b4211844111b71a7c14d804691b305e40cc48d7831a23560e0812491a7063409281c10cf5232e1be86188d47100c1ff818d11860584005803c842705e4348865d0c921af40a28057053622aa09ac40307fe04d41098113031a1a8c0b088c381f20502351c113117a1a8a460c21901c122f61fc8225026f07041084113822604da2fac1b50432230209bc677117a1a5c0c288c3009604d42fa814f0d1205d41fc80dd0d8a227c02384450852119c45881b5026d230e32780530bbd04de09b8210917b084c330867701d604d40a1840307fe06540b088c3117a22ca461c189113e012c06e86c4916705bc1fc80471156111410c84290422119c0da81188a2708640da8210842717d410980a50857009401d42138c9e177c2fa813502a61a24459818d0cee055c34b816d07f2084c2158210842717d409a81570d2e054c34480ef02da06d428982129183065c43c8118916717d409a81570d2e054c46086888beb17d409a88d10c9e013c0c288d30d12232c46a80dd01b20354362861f0c7202a402f889f1166231402381750cee04940da80811186113246ac13511a206141fc88d4919704d4468818507f2232c46ac1370429232e2fa81350c9e003c45f86390152234c344840307fe059c078867702ea004c02788b307f6037406c82890d8a187c360889f00be0b8446548d38bea04d4468864f009e22cc0c2814307f60fe40a681410cc2003c0098021117e18e405480370872108c22a88d3042a037406c82890d8a187c360805f05c2024a469c135026e234620183ff119f05940b48189119b03cc0a048cb8126011c22b84df088504d609a86a29193229c22d48bb87f6027a09ac8bb026a1a5c11281a4826b22d43448135028a19840a385f5004a22ec32788c1014a00e2460c057116605b446080dd0d8a227c463c047118b1104461c42308b6038a460c16d07f20854215c219085522fe06a8898917704d445a868907f205ac0c28697028a051c33085f5004a00e405288bb04220864327842b80ae22cc0708461085611c40cd48bb916a1a2409a81850d2e051433081470bea063433b80ef02d601240da81c31176187a289c11908ca108c21780551166144c000803091770094086800f113218e4063805f0a27020408c844b88a2130c2344415810200c422684dd085d0da622e84df089504de11286a2826b0fec1fc85690ac204d406e83110d8904d645a8689026a04dc1b4851306520fec2b083f90ad2044c0f888bb042208540da818d030a19dc34b811908ce10a42228415008e22f602a85de882b227c140841506fe12f627784e5097922ee3518219116a1a2409a83fb0ac2044c112864f0d2e015c4558281050e1b0245cc1c3010510b62358047085a112245bc3fb115922d60c4813c822722cc327410f821e002c08948b3817a0fec05f80c10c7222b430f48b181de0462457c31b0d89084e109861e915b019405148ab832e22a6023846d114f137422048a5816e008c01e48a3804600e244fc3fb052e0a4c35d823f0d810da61ff8369030a0e7a1b4c36907f2085c06e889f0d89228644b8660913f0fec1fc85690622158244bc0f102490e9e118821486d30ffc1da83a7068e177c36383b5075a09bc35d886f112e0da244ec00d1137004c08644e189c20ff244cc3fb0145225e0e086a28427070c351421184260124108489587f2224e0c8839888e70e4c20d40fd88e6120207dc0fb01fa0f02448c3cb0825222e4458480911f06bc446c4d108eb139423a447f89a20fb207ac0f5002911de276847e88e713b423940f7835e0ff407b8476894b0fe41ed841a890b12942558484894313b4250488b89da133a444c40504590fce1e183f2910f135423b48858342012a441c1eb081104e60c4813891030ebc1d482d907e521fe168829f056521f6004801104a508fe11f828890f7066443cc46509ba11b243bc1e9081121d62618450895f0ff425780f789aa139a07ac0f501ee0f021fbc3c307ed21ce18e840890e3176417085da850708e4141486f846e097a243c3fd043a138c272848690db0be413f82e507fa1284435c4ed09c121a60c5813c90cf1344256c4e5095921962088863899e218627684ea90bf01a404e485d87a20fb2154c2a70552005242dc1f303c1) (q (ReplayFast.packedGroup 6 0x18f433689871316198c48f81410286003c05080a508ba137c21d80370bca053c332821b02e222aa22ec44308ba011c0fc80e0931704544c3866d01aa19a44ac80bd02ee229a4c4c39b0cc9261e00c801b0bca02bc2fe466d87f619b232dc04907f60fe432d898585260a6c14b889f07320d9414386b49307014c018498182fe1a224b6c37d12f122864a083ff073e0d94340868f0c8e1a9c0bb80550cbb086c0cd465b836a10c402488a112da225c1fd865d047e0b2c32d496d914225040da80d5017a01241fd812500260a2432486a912da1a0a450c941036a035405e88a106fa19f431f817f12fe194e46e865292ff012444b48a1836a10c4024897f13020b2c4508365112e196a450c1b5009222824c0c04907f204b41cc80f10cc125fe4a0843101aa02f402483f912fe0e644a082cb06ca1a9c323896d0d0125fe358864f0d1225b60bb88dc886322dc06b861b12ce035430981150c16250430681770c12014c05e8047089212a4262804907f6187430f837d0c320a24009843106a2049a30ec04907f20e641b2861704de1872218c40d0721045606b80d5116e02f421881150c12184c30d805302f6259c0238445099a119c474c04911620464474860c822b04544b6897d80a623f4320496d886202f44b6853d82f60012225c0491162046420ac8e90c7d001622984a908d6046400280030829045621880d7017a01244b6817b0896045422984a908d622c408c88e90d09114e21b84530a79112e4b6817b086202f40248053009a178c057814f0bf218fc02d88b10896020208ac96d02f610c405e804907f20454261844708d2047c1a88047073225ee14d889e822b25b421888b701aa0ee41d6811503a60fe44b98571081a25e61cd864e92db10c406a80bd07f624743228053006210bc21984dd099a113422f896c92ef0fec1fc81f70b5925d6324823f0c8d25ce2308451017a0fec4b6c08100b2028405280e292d302f41fd808101c201644b44431886225b2464c0471192039a4b8c04708821374236819a92df0e6c30f496d916e25b42f0801901ae186c4b380d50c2605ec3048053017a229a4b6c8b701ae186c4b380d50c2605ec3048053017a011c22084dd085e02bc47b85f692d7053c2f0496787f60a4c14b8619047e185a218c0d500920fec0db891d0c8a014c018842f0862137426f84410876259c0b781750d1a19f448f814f0282050c2f6800f006e25a605280a092cf0354322805301ae1ab405e83fb05961a9c11f86a90526011a4b2c29312c7239435448c18d1a06dc307463b817a012420183ff02ce18ec46081a4924305d407783f9088e11a4023812106a20e341cc889f0d8923361fc81851241195632a88cd0cf1070e0e1893092c301844af414d81e605324afc0db0109257603088b8829f053c09e488d911a06b24adc0f302192566029863c80bb017402d8625116e182a4abc67903be1a3209bc3f9026d17ae05280a9128617aa0a6c14d027d235e07888d692ab0f9c0ec495380be02024a8c3f901aa061410a494f9132018c05d4939880610041fd80090052009449c494d83ee08724a5c44d09ba116c073494989de120e272848291bf014c06080e10102237c22f4947911e24ba4a2c23704b9250e0ab88f08913134c244494181f2061c0a0493f82ae00f249ec3eb12770ff426884e509c524e605d80a0926f130c2234935873608b2499c183112d24c61fc8225042124be1e583ea89a71354269492d8c5a22dc309492b916e18aa24bc4e5092d24a614486a8924f050433e4925844a18aa491c6a9052a1ac2490c0d5042d247e09f813d001e012444c48b781a622da057c3fb015d24761fd8019003617b430080af80c602bc05044eb89da13ac448491b8c4e0df4319487190e2171a48cc3110b41245e0b6816f0cc524562e789138d0e09bc340466d852e0a4c336491187f203640e18216921f018c45f48b981b222e2486c64901821862063c0c70c0e02fc304490b817a18fc05f80c10c4e22dc306490586e208fc476442987f61a0c11f8680884705cc02384450852119c220842308da2412459c189027a05040a180e9116524161fc89051161242622f8907899a10ca47fc13503820fe447f80d90386085c0c4866301060fec008828906fa19ba072c42308b6039247fc1c1120e182c47f80c10c79241e02a85cc91ff07043058135120605cc0238441088a108c214845b089e18f447f83f9010206d4108821901cd24160da82110432066a481c3fb052a0a64336c66f047e19b247fc05900be23fa480c3fb07f20b2c18d8672890313b424048ff917e189247ec05700aa172247dc1ad111a0faa063c0c1018e188247cc3ff073d23de00d803091eb19bc1ae86b4915322a40cc48f3836a22c2435c3a507fa21ac26448f1804a00e2477c8ef01b2238434283f9019623c402388ab088a0864214821108ce06d408f48f181b2238434282e10196109c02388ef80aa173a213c14308861114213842908ae119c08d80050126029401a803f0bcd23b633785d911ce015443d48eb852a0a6435a48e981d20502473c0ef023523961fd828691c7100c1fc83b9075a0744118821091c30fec1fc831a91b7003c0a048d583120502469c3fb052a0a64345c691047e1a3a1d3c23f0d6d084e2278080838304d41d381c1031a100c1fc82130462) (ReplayFast.packedGroup 6 0x132a0fec04901d203bc0a0860c8263000c06d80dd0c260004303860b0c12014c098817b08ca137423681fd033623020fec0db0006000430380dd0c2611ac254843f032f065c0ef860c832f000406d86070c12014c024813d029e050c08e85e0826305ec05e804907f623a4235846509521374224846d008e077c3068141027a004c0a18289032e1864307829512dd000e0018131089a07f22f5c5e3029e077c31f453d836e14f22f4c1430279179602483f907320d4420a811e83fb07f40018644899705f402a897088bb05bc02483f907320d4408d841590f2066a0fec00308e2192c22e8131000218840fe841502de05d4320863f034622d220ac0bd00920fe432182250c820154265864f07320d440cd846f099a119c08d88e7082916960a0863e8997190414d88b3084618fa22ec00300021174310447181ba191222ec00308ba08640fe864488d3139426583a483fb04c400183f9042206d40fe816f02fa25e4320445d8262000c226c0010c4206dc0bd81fd817a254c22884c308d2112a098c0030c7901f60f9897680bb0fec1fc85a503fe16d2001c05d0262000c03e81fd036a24c433341fd80ba04c400180010c4a014c05e894b12a501f6098805d0006014c03e80bd00920ed41d683f90cca238c47f83990cea0db4226803104ea09dc00b801b0cd619c42fe8237057a094a001c0dd000607f422e845f08c21334261846708e201242f286550d2605d447382cb06a2098434745e580a605bc0cd445d817a116602980e683fb014c05e84588007000c0da80dd00a602f4498869f03fa195c22cc213089b10cc266845f01cd07f6000862b00a602f40a685eb0cf623140ba80470526239434e4131884202f40fe813100a614f221dc1a3045904c60fe800100ba014c02486250cd2017c09888df089a17920fec00100ba014c024843b0c4a19a409885e503fa113605280a70bfa228c22681df0cc511360a1814f02a619943288171003a065c018890708dd07f609885e50002189402e8053017a0124070846103fa077c261866308e204f40a78143032e1992098c0010c4a017402980bd009202a4070846103be130c331843d027a050c00c803680bb0fe410c805d036a0844098843b836e1082218c04901d203bc493442180fa000406f831f0d560b2413986a7128a1a92098c21907f201740da821103e619a2057c02300750176029807d000202f402e80030c4a254c226845109ba130c2178447015e011c098865104270074018413180a600c400b80190bca250c01c866502a6245a08ec019026102be02483fb07720ed41d683f9120619b433b8673073203740e9866912ee0a04337823f06d9000e0298001017a04540018629015e188c0a6862702ea0012057c053000202f402483f901d60014229817d095218e4235811c800702f408a80af00a6254c22684dd085e000c2f481f5803200c208ac05302de0012001c0bd12a611442618469089a1374217805300920fe408a8005006205f4001801d0242047608e8351073104c6054803682431a240a68660822b02f44a98451098611a4223805300920fe40778175008e04841a8839912420e340ef80dd0d61017602e84030802000405c80af817a02bc4a9844d09ba10bc22884c308d2014c05e804907f20014018816f02ea05f4001801d0caa04740a7835107321a22057c053000202f4024800502de05d4314814f0c4d01fe261846101c5017600080a500a602f41fd862500be254c228844f09861334223845901260174143866e80bb02f4170867301ba19a40fa8281008d000605e804907f6035406b8115086201fc00089590cd219cc31e89871316198c48f81410286003c05080a500ba086c3328973029e130c2f2843d006d01764c3895901c2237c230805d098617f421e80af006e1792000c04907f60fe42108985128201fc21880d5017a04c433e863f00a61174023844508761334000821288bb25040bf81710d120e6c33c443b8862250431f805301aa19f403f80bd00920fec220844509ba133421c845b089e02044b480590432086c0508679014a06942fc8143006d04c621d807f0862035405e813100022474040817711b104c621d842100fe10c406a80bd00920fec09880a1001e016404084510986111c023817702f2049c358836505961a9a21dc05311fa11743204131826225f406a81310c06029405e8047088217e426e843b08b6051c07186408c0705dc0b6868c8263029406a80bd026211742fc804702ee05e41cd86b08bf301fc21880bd0882111426e84cd08b6113c040805b01c6178c05785f888bb014c472896d0c9104c60528941017a00cc026843b028604c40a480470882137422d863b01e224e4086443b809a108421880d5017a00dc21d84df0886011c165817702f21a9c358836504c110864a0807f0862035c06a80bd00920fec356864b0d0a014c0bb8421008e110422284dd099a10e422d844f12d2020410c821b00b2000402d86930142180c0d280a5015e050c01b85f28843035c1fd898d0d7a08fc14486b7047209a4359407f8862045406b80d5017a0fec0da845d0ce61ab4325894100a61a140bb897f0cbe007407688dd006210bc26e8421131a1af4144823300fe001a4c6c04907f20a4414a86b70d8a196e1b2839888bb045406a80bd00920fec32d89590cd2))) (q (q (ReplayFast.packedGroup 6 0x137c32c842501d917ae1ff800107f6179c2fe8288815f000c4a0844d017a0ffc2318047088e130c2538445099a113c22084dd08b623942f385ef0d121a0c31f84cb015e11bc2f58684815f000c4a080a5014e02bc2ff45ef87fe23940ef85e78006250400085a5923618e2237c0010006250431380bd08dd132e00189410c7e000431380bd080610042f380b901521194342846f81b618344a981f301c111961fd83f9081a0b842ab446382ee2602092c1b5024911361ff80031282000414c86390d1204d4218c1df0d610ffe1cd810686cb22f430841078006012408383650d1a0704119869504de1a3a1b2c0031282041c33c800103be18a2119c3f90cb5041e119800300920fe41cc8365020e1934137864684670004001810703822504322863f03be18820b6c23f0d7903b600189410cfa0fec00e80ed000e08cc098c37d1251041e1ff8107073d046e47586bb05221b02083c11b000602f402483f907320d942188143026205b40a3810701ba1b0c22688e5085e1af426e898d08bb11040234107886204c40a38143000601241fc839906ca02f422e844d0d72041c14888e50d7d1176098816d000601241fc8399017a10bc21984dd099a11042378047114219741488962889b00c41378017007a17ba098c00300920fe41cc8365026110c6001804907f20e641b2811b128202f447284310d0a1a0434180dd0522065c45444318006239402483f907320d9408d8001017a05b422e80dd0862113410d86310c660a44455445d800601241fc839906ca02f435b86bd052222a2226c1df0863000c02483f907320d9409bc6af04de1a9a08dc00300920fec1fc898507fe0e7c18780010006250405e811b01be065c023813708821374236865d0d3207144bf41978c0605c433e4137808e22a422084dd08da197433e81450cb1046e001804907f20e641b280bd023604dc10c819702da25c20cbc0030263250448a411b80060fe406c8941080608c410881b5023605b433d411b8002000c05e8047088a1334227861d12a618aa083c9410d0e05b4023844109ba11b432e819b0d5e086409b86a0800702f4098800301b2065c08d863d0cd219cc3368053008e110426e846d020e197433241078736041a08dc049020e04c4218811b0c96014c1cd86930436117407480ef02821a1208dc19700920fe4083839906a2000405e811b0c42014c08f844d028203a4216444d8c4e112e077842c823f0fec14982970bf5046e0cb804907f2041c1cc8351017a0fec08d811f087e10b4149829712e910fe02a839b0c81047e02480e901de169208dc431032e01241fc810707320d4405e83fb076a0eb4029836d04ae08fc08d80e901de0504214829305c2011c2228447099a130c23384a7023e07fc189411b885a046c149846509ba0e6c236865d0d2110c60cb804907f2041c1cc83510006036409880bd0c8a10c4356805312ca10b20cbc107000603640cb817b02de0e6c3464197820e000c06c866902e22622083c00301b2041c08ec11d02fa05fc334411d8cee05ec3584107832e000c06c8131017a012408e86770d621b1444f804708821374231843f0d12050409e80e901e6050c330801d085a041c1ba86c6887f00040ef8638823b065c00180d90262000408e86730d5a18d421f81df0d090e9e1d386bc887f02f402483fb0282004c07482890d7a0a54216835106ba097c35b411d832e000c06c840307f60fe408e822d087e112c22684cb0c7a19a43378665081a188a265c4cb08060364116804907f60fe407480eb0862050432a840d0c7e1a0c311c21b05c216d2265c29b017a011c22284cd08ce100c06c822d085a04641ae81b50c76103431184cb0c920b8403e463b86a20124353867d0282004c1314623881a132c10d862300f9132e14d83fb07f216d4265862385c21a42225c00301b20a6c00080bd089510fe00180d9023a0a6c00080bd087e112e312862d0c4218a410d84ca823b0a6c0cb800107f60474312844b123608fc14486310bfb08e42fcc2690c5d112e00080bd0092050400980e9085a0d441ae825f0c61047614d8197000602f40248047088a1334233843f023a18f431f8141001e112c0da8086823b0a6c0cb80bd008e10fc22684470986129c22084dd0872000c06c80490bfa10342fc82e10d0604f40a78143023a17c22fec0490cfa04f40a78143023a17b22fcc0bd062517ae20682e10625113602483fb04f60a240098239028219fc1348428887f000c06c83fb050e077c0fec37d0d51065e00180d9000201240298055009a188432285eb0c81000e0988003017a0124305861b03fa259c0cb860d0282004c21f861f02fa11342168055009a25ac307444d86a20d741318616887f000c098861b0092182c4b381fd017a0fe41cc8351089a10b40b7843e885b10b408d4197800604c430d89670c1607f405e804907f205d40cb861f07320d4408d846b09521124023844d80aa10fe1cd860e832f000c47288ca8263000c06d860b01ba184c30483b9075a074c098807d03fa05ec02980bd032e11ac2548449008e0a044728618832f05ec0f981188263000c06d860b03fa000430380dd0c2605ec3048053017a01241fd83f90262046c1a8843f0732183c30f835d0c2e08fc30c8295008e110426e8439032d10fe0fe860900a602f422e861f071a) (ReplayFast.packedGroup 6 0xd5c0cd807d0d5d037e12b80df04de1a1a22bc083011a000423784710d2e131422b84cb06fa19e2265c189009513160e086650d2e0fec1da83ad04ae0d741b8858688e305f4237c08311f2020c232c00106ca255a22bc3fb0d1511264708692887f00041b241738d260b2c3074113823a05cc08943ff922e05d433240838106060c057408381060614057439180020fe40c28215044a190a0b6c31b0d59020e041808d00020fec1cd80ed02da1a9c11f86a9009606041be867c82db03b433483fb076a0eb412b835d06e2012c0c0867d033e04cc2cf408380020fec1fc808306360fec1cd897b0d8a0a6414a816d0721020e06580c90736047402384470986129c04181df00020ffc064808d0bd910c6054846481070324041804687ff0d6c342408383be020a1c8c1df0d020d6e0c0804a86b303b40bec191015d0236065808c82e705cc0be866485bf060c025427d8c7e02442f14233831e08ca090c3510859020e22284cd08ce1a244a0867703e204740008121030203ac0a08119001e06d40db80830c3d00160db800484bf095c14880df0d05053e0b8817b0cc9032e1fd83f900020c6a046c8e501960234029864a812306040a7408d8122032c36286bd052a0234356825f00020fe44a081890ce6050410b817d01d206d408c846b095211241ff8046811b024406586c5011a250412f408d8122032c362808d04bf0df4342408d819619cc04886c5052a03240bf804705be0b8c046869302fe22a40a1813f01d210b41ad835910d5023622184df084a110426e8439019606040a7813d028217cc0a180e9003200dc13e808d000d03b609a86b081972394170809112f6032c36080ed04be1a0c1c886a9031a061422b843e87230b84237825f812225ec06580ed02d60b840c0869100aa250433786c103121aa4206817906aa1afa0bcc047089212a4262839081db024417086c112f6032c00083f904be1a0c0bc846f0d52085c0da8457008e1114266844f08ce03b4218446f83be1a0a22bc0530c91097e04882e10d8225ec065825f00aa0134348814f0be110fe33784230d2110c60bc800107f219bc0ef86a9082b23cc10b425f92820504337801301d205f4216835104be23d21ffc0bf0c95072e20a88b081db072c4a98512815f00040254091811e024407680af086206441ff86ac8863186c00083f907fe1ab410b8215036a086446f864a815f0fec14380ae8843051427f40af815e0b840768091011e00041fc85130d52064410b8215036a086446f864881db03b41ff86ad0322244434f43ff8002077c1b2868481db0b8405783fb050e1aa40c889110d3902be00081df01da02bc1b2c18b0095041e1fd828881db077c17083fb04ae037c143868281bf0ed41d683f91282062c045c36d0731000e36282cb0c3d0006000805311ca192400189410c7e022c1be864e81170004029843e8003000c000804907f6022c06f8631047e08cc2f340df81be022c00180bd00920fec08380dd01b617ac1ff80ed099608fc1b2842108ae137c22185fb008d1086049805f03be184a1b2c0490006022c06e85eb128202f4226846f008d03b605280ed07fe022c08380dd01b60fec2188471047e232c0ef842081db0ffc02480030116041c06e85eb128211340764107800625041b283ff0092022c2f5813502f2041c45e867a86cb0ffc001810701160d9406f8941017a011c2fe88bd026a185430883fb047e0df434e461581161a6a308c003128219ea2fec0bd07f617f40ef86a70d6208fc0fe45fd888e130c253867d0d0a1a242f6c40d0625144e30d82e10c31037e045800300920fec06f80dd0bd6144c2f684cb047e08cc2fdc1df1245132e06e808b0006250426545ed92821a04119844c8bd717ac0bb81790d4e08cc35845eb928219f4340823308c5144e05e804701be023c237844109ba116c06e80bd03be038c322446f888a1334227844109ba116c06e8003128219f4237863e89971a04238c1df0d4d113621482950d1103b60018941017a011c22284cd089e110426e845b0116041c33e84290c7e1a2426589430ca5037e04581070002000c4a080bd07f202bc1b280ed01be113409a8179008e110422284dd099a116c227808f08e2186c289864a88e3023c0018941011602bc00080ed01be113409a8179020e0d9405e83fb05c211c411f88c70c9111c604580bd118e191a226c1070006000406f88bd01160124119869a81db000c0458941015e03640ef80ec86cb0fec1cd897b0d6e26340b640ed87f61a9c356823f05c21aa2057c42905c21a12045c5eb011603b4057844d07fe00040018941017a11c41b280470bfa17b21b2c0ed015e041c00180bd0886137c22b809300be0d943094471811603b4057844d07fe000c4a080bd08e2011c2fd85fd81ba19f40bc86b08bf7000c4a080010bdb037c2fd813488e302bc05e844109ba116c2f680e308e117b622284cd089e110426e845b01da041c0018001017a0fe406f88bd0c8617b4289c0e10a26254a2f6c0ed07f6186c1708619051209a411c861481db02bc1ff80031282036433e86b103fa02bc1fd828904d208e4352408b811603b406e85ec8bf705e430685ef85961a122f6c0ed01b2041c00188bd0c220b2c34f40ed814a02bc22683ff020e000c4a080bd0cfa1ac432281790152011c2f684431286)) (q (ReplayFast.packedGroup 6 0x1f445b897d01072544466822503a101f602980450c410156001800107f60ee41d683f900aa05ac10a8217043206d403e88b71176028c0e880a5001e0164112814107fe02fa03ec00300020fe40b58215008a18940b789250c510156001800107f60154051800f11aa020c0038003019604d403e8299052a0e34214813311d9032e0008003015f06440254083800e000c02a80830312064403e8135008e110426e842f07220df4211866e81070fec00080a300b222ec05288b700060fe410a8217043206d40238441088a1374266845b089e0384040860880ab001c00181f1008a18a4319862500aa0a541ac4055808a000c00083f9008e22cc222827d0c4e13340c884670829001e001804500020ee41d683f9030a085410b822512560742001c04500020fec001862d014600444948045000624b431683fb0002028c02c800f010625f40038669128219f4098837d01da063c0658055015e011a065c29104661a9a057c445099a113c0928080800f0114001892d000e01560608644800f020c001868d008a18b41fd80010146018c300897d11ee10bc26e844102de0fe4023829302d9000e4728002800b0fec11f80450002041c0088239113218bc134863080070014003894104fa22dc0e08005000e250413e83fb0002028c008800300aa097435a408d86361af202ac005000e250413e83fb0002028c0318011010625f4231800307f201540238293052a22ba02ac94100aa0df412e868080ab110426e842f11ee1812003c04500020fec1fc82350106001408e800712fa22dc2288005023a020c0038055011a04dc14a828104bd023648f83fb0002028c02c897d116e011c22284cd089e037c30781130cc9015621f80cb03f9001e02280010c7209f431486330c4a0a542128055008a011c220844509ba13342368467000e181c0db819b0231001e02a8007001e04fc0a18198800f00040424003800a001c4a080cb04fa22dc22b808b0bde0df4001408b82fa187a03ec6910cf20df434b400788860fec00083f90636001403e88b700020e9c0028083023a01f445b83b9075a074c4be82570236001c0b980df123d001e03e88b712fa095c08d8007011a07f407788f5085901f612b83ad076a0dc402286390c4a0d7402283f9019618d42068590800b00040cb844300020fec1fc831b010601f44be814f000a261c339866d114d0016041808b00fa22dc000897d07f6028c057818b0022053c1b2800504c604842264005800a185a090c0ef06a20484473829308d6186c25481b708a50d96002860c80fb053c00083fb07f20c6c022800106ca189c314805500fa18d408f81331151022e000808b032f063c025408b832e22dc221808312fa053c045818b000e1146337844d800a1862221c045000210961fd83f9046b0c6c03e4007846a0a440a78001116e011c2208443088a137426f84cd085e10942338391000e0e9e480860a800f0fec00080a300c6016445b80ef000e006c2fb81b711610e461fd80010146018c47b85fe832f011413786368117095c1da83ad07f2022a098c603032e19e2041c04500020fec1cd83910c5a03b4051801102620e4404181810cf90e4600082df008a00041fd844d072208fc14486310022028a1c8c44d0736047400083fb07720eb41fc8391116e012c0e9831b030222dc02283f900fa07f421f8429074e19bc30c840d036e04cc0cf8594887f0fec00080a300b222dc14a837d0cc618340db808108a2130c223804700a618fa0fec04500fa0fec00080a300b222dc36281fd12f611442618447087e011a226c00107f60fe418d804500020fec2268289002208e444c85f8889b0eb41cd800107720e4445b804b03a60604046844d06fa115e35e82cb0c31113645b8002887f014c327439180020d6c13ec0450b4902fe30688df0c7d02361d683b504ae0dc434280bf011907f630f81130ced0706066861f0c3205f61be860c822706dc04040bf8d120d74331408d87f21a24331860d081a06dc2d74083808a00041fd862d0cfa236c051407d819a034430d88b70c690116022805300aa190403e804500a60e4203ec08300fa023407688e503f902360ef8083808a01540298641008a0134029827c80fb0e6c022805508c901160468001010602fc022807d022604d40e081370532132c21f844c822705f403ec0bf00020fec1fc807d12ca05b203ec1df0225017603e805c822702fc041808d0002044c4bd813704be0a6414a88e1074d109e10d805c874f0fec1d3425f88060fec076822d0c9e086c2ba413791a61a5a089c0bf00020d9408984290526032c342411391ca097a05fc083011a115c05f8137026a07040898427087f0fec1da83ad07f2162c1c5813306fa24142c34427810602fc09b81c1022604d422b808d011200041fd83b5075a0fe426586630b160e2c2c3837104ae10a447788c3008e109c45441cb8322085c0da82150432072a09bc17d017f10fc05f846f03be08cc09b446f928208cc48940bf817e10fe04188f8833703a409f80df828622a205fc0bf0106037c0cd860303be1a9c33480ef024221bc35282750d5d066e000819b06ca19f20cdc0bf08ae05c4023844109ba11b421f865d0c7d02fe06480bf0c89037e06f80830c06115c04680470336077c334419b888a1334233844109ba11b445888e7036a) (ReplayFast.packedGroup 6 0x8c2231c3870811045e109842f022e097a230c43903591176204830d04a50db6196836c88af034c0424455860e02ea09bc3e3026d0bae17580a288a708cc251445189a212b419d444f87b60fca1f0c39307c204d2226c3cd07d110a6194833a87470e8c214444987c60814098444784960de419d428f87960fa210bc32d0225066601a8199042e0a3a222c0270071110e0f8817387c205ca220c3dd019910fe11a82b2887b1ddc3b780a90e5510e60fe847888670ca419e443184fe0b92216c13304fe20743d881b70ff510a615a8427835e109611f849c884706640fe833a830f02ac3a240f9830e03e4093441f8266138424081e081ff03fc08083c0807b00f40f6803a87a70f4c208441d89d6133a20dc86707d50cfe194833e830b06140d24419866610561f283c0880307fc42e886308250ffe184840887fb0c2407043f587be033203dc063013501de03d800900ed0f0e1c18408875b0f0c1d3c1ed070a10221d2c0270472094a1c8c3f3075e05b21c7c305054a04921c0c2a501bd072e27081cb070108ee1dd816d022600b411d8252871b0f2c1f6437186620cbc00a4365854a046a0cfc19f00950d6e1cb804a843f122410f435992760fa21a7c21709450d3649d83ec869700240864349804e00ea1a3c30b01750c4e18986f9009a1d0a189c053009e1b42179c2eb10bd0bc604d809f00d2046a177c02700790bb618684088483090c12083c08043008441642e3847a094a162c22708110b0e1ce840885830c9c19f42bf804a24fa14cc18501ba012a057c0dd015d083e016825282bb085c146415b82ba056c2044191846e094a0b1c01304a9057e1078191026901fe0b1840502bd00de01b807f08790a560238030847b08f411d83c085230be40cb888703590a2e06088dc822b030408a4001800221c213ec029021909ee26a849e833713940cd425f89ba117212bc48d091508fe246847c846b12ac24d4233898e130210dc4c7096d085e2638492842b131c24741fd898e12c20bec4ed02f9072e27684ba838712a425c41c1898611820cdc4e307f9066627483fc832f139c1fe417d89920e920b9c3f908e505b61e28348829f0fe420f413787f2106a09ac3f9083104c61fc841c824b0f1c160412187f60bba08fc3fb05e104761fd82f282370fec1764113878a0d1a077c3c5069d03b61e2834a81d30f141a640e5878e0b12070c3c7057d037e1e382c2819b0f0c1fa400784f6001a065c3dd07e5032600085da818f00042eb40b580021742059c0010b95024e00085c4812300042e1408b80021772041c1e902c1017e05a84070165011e21984cd08be038a010c803036e1ed2003c00507720eb400388b70105001e0468007000a06141fc8225042a03740e180c7008e053404888b5028600042e385c910e2172c2e1805f004202a40278037012610e426e8454808f00040644007800a070c0038005038606141fc8225042a037430385130c1206540f8840308020fec04880b90bc202a42a2828b090d001e1cd808a800b023400085d50002176400380cb128204c400288b70002174447e85c50b92033410d804701ae176c14988c8808f00041fd83f91176029407084610986111c02382930636176a065c005116e0ee41d681d30806001c11681d4800f001c4a080010bb203262e7839b06fa177a046c0010ba5001e0468005116e0ee41d681d3116e00041fd83f90b9a17642e281b70736177c1be85cf03020504007889904fe035c2d6840d0bb50016021808d000a2504003405d8002177c1be85ce800b017431980050c5a053c3148403045a188406180570196037c31c82950191037e02b862d0436189406f8281084e06d42f288e081bf015c06180c88197001402e862d029e18a43108057018618d408f80c9808e110426e846d0cb9017602e808d8002175203ec0490635017603e8005029e032420183b9075a0fe4116808d0092017433786910d82192410d805701ca1af406d81d30c3206dc2d481df071e1a0c2f488aa80bb02342018005045a032c18780db07720eb40e9805d05c621b2065c00500fa03a434b80cb0d2502362018005045a01f40a783fb07f2037c34886490436015c04680e58c921b0406483fb07f225ec20680470b6a110404780e481bf001403e80df11c203a62018005045a01f400083fb07f2177c2e488710bb6086c20685b481bf1a5c22480cb87f60fe4170840d0a5502fe1898047126e129a03ec007031605041fc839900260ed41d6805584ba0db2022c447008d001600280438002171a002c0010baa0014020c0010bb10016201840107720eb400281d3000e024405c800107f617342e285c90b8606dc054827f0a7d00161cd800501b6000420184010bbe176c2e481df0b9e024405c84310b85001e00081df0b9d00161ad80030736169400081df0ba9000e2e7800180060014000807c800b2394001800107f6001c051800f11aa001c45b8003008204d4002890b06fa2432020c00300020fec1fc8191042a085c10c81b506360fec00080a300b222ec05288b7000a010446f80cf0c95010630480c50c35001e00380050082010c001804500020fe4312862900aa22d40c481410286085410b80e90be9015602280050082010c001800107f209f40e58626800b001402a8001000601f60c6804a80ab000c1dc83ad00aa)))) (q (q (q (ReplayFast.packedGroup 6 0x872124c2490b2d06a61e2838301761172012c30b0176008c01284eb05fa115a012c245051e0f2c1f684db04ae134423a802507960fb42688497090606a42e1830f023e022423f428f87960fb426d825709a211d42cc8025804a0a3a2ccc3cb07da134424b84830b3217064a385c108fd171622882fd0b0512a618784a88b3b09242ce45998b2e0bdc2cc402583ee00940d6428f851e15ce17e85728b87165c17e887e8b230d341e68590828b07dc10e81ad028a078220fc1f7083d1706044806b00bd16fe40c8823028e1d522bcc579102a1d440a487f48af315e40a2814b0e9d15e63a581470fe511fe0fb81e282af11fc2bc40b3816a00140ab80b28303060409e45b18812253c05c42398706122c2a1847c834b01240d24107870605b205dc02307060f140f5830b0a3202e405d8107121e10ea001c8b509fe051c0014107878a07ac20483b50472041c074427d81e604fa083c1eb017202ec083827c8b0f035405144c78a2a04cc263434b801e0d2a1d2c02d022508e605c80bb020e018c487802b000a08e400a428985120cbc11c80e8855b07642324213850e00120b0c16111aa08b20abc8b50425041e009800f117e03f6083800480bb03f42d04025843a0514266402380ba008c1c18157004a04341988112822b1fbc39388290f860454409415383e616c205bc809104a1c4c3f381150f710176011848b07060f140f680b7061614641da83fb01d20a240a9858700ba01020adc2670e3d055e01184ec81330c1c156809908c102de1c1832f0046044a04ac0970241008e0138383016e11f418582ef03da04240ab8023073e093c1ca8015009601c404a4023874a0f140f6815b10fa001445f802281fb04cc07e45b587ca069c1e0441383ee104a010c5b10b7e09fc010456b83fe07dc2b545af854a166a033c1d100ce0f022d3c58305ee162a20ec41d0acd02de05b82ee883b0ddc2b241a9883a103a0d3c1a70351161e2d38408883b10742c345a985aa168a05bc4dd016d06a60d48014816f02dc0ab81ed07060f142d445ad8dd60b2c39045ab831e049a2d4c519073e169e44a80048ac30f2c2b0440f8796103a22ec51903ba0232209c1ff0b4d02de013845c812b025405b41e583ee104c4a481e488bb07b41c183c502da0ed4197845c8b4b0c34154801500e2049211ec1f7082106ae0d5823c8b3f00ac03c459b860e046a07ec1ad03ee03f228cc30b0811145e272851689cf0b4c28c42ab85560a12168c2d10a45111e194844688d304142734461850a04721bfc32906fd0f860ea80cc826b0d6c09a433d910a08c219ac46106790cce199833487270e4c1f08299073d0d3e1e88468851b0d3c1464595820a15a22c3c38b0b3510ce08284610865114e229837e8aff09fc14642418482098a011c0b70172008c03c456190ca0fb22a2c389061e0f6a2a1c02d0a7f226c129453d849221fa289c38308f913d612384ed870603ba005c00b0026094a20ac3c5065a1052275c3770afd113611a844c89d30f441e685aa87af09741b5436987960f441e685ae80df01bc1b480e2853b0a741eb80de89cf223449744c1870612fa25ec183073d12ce08285608963219c1f4447f86ee12c42604245870609121e9c38b098212f41e9441b883610a221fc429087e12ca234c46908fd109e21382b686bf0cac1c5835e89cb223442e43db87b604d2122c245050913661e684d889c704140d642458026003412244c186560e2c1bf44a3827606042604245848a08e425144e18602150a26fc389032a0e7a243c487096912fe25f828489bb08e414244d986e60faa26ac3e3026112160f9821e83cf12140f343d780d606ba0fdc3d703f6104207ec0fd03c113360fb892f0997222c0f044bf848a08e40894101820203cc0b644b1879612c425f4367865a0f741b344c980da13f2263c1e701fa06b21afc25b06bd131611f81ae843f087c42e44c383361344497428f8336134414744c183160e7a25dc3db0261115e1e5834c88a324ec1f7429580a60a520ccc301033110061eb8400806f013c01b427386e61142134c26904e50196032845689730fec0508011013e0a2406a800480d3035c03442f381ae0bca25bc287050a0a9411c80de8963134c1f543fd854a0ff2255c205026d04a60788128889b1364226449f818214f21bec83f10860df440d433f849a0cfa0c3c49f030e1f2a1ecc30902490bee1ec83cf07aa1702175c2fd0a3a0bec27a411987ca0cb41b3406980d20baa075c0eb02f60462254c303054a048203dc0d700f50cd619a8014874f0c2c1d34451879a0c9c22883ea85ef0bdc15082b2881f103c43183ec894f0c8420444a3821a03a224fc0ad014e1cf224dc08d0811124e0678080855f0abc129441d83ee1072247c3bb01bd12360db811489170e0c10b44898266216a243c23f036509c613582710e291206187832284e709cc4248277109509ce139827510a509a6134826f04da213220ec41d125d099639082650e3510860a3814b0df5084e2108002800f001c0204047808e084a23ec32d02d90dbe23a81b286d70dbc1d7836a88e711cc3e480ab0e8111ce05680a70e750f0e1e283c288e30f2c207446f83ee2242236c475035911ae23586d90d9202a436b446b88d61b3405586ec88d702b405386ca868304141a044678706044a232c1e90346) (ReplayFast.packedGroup 6 0xe6c08c408188e6020212ac31f089d08661c1839e83eb0f7418f83f283370c040cd41c78852131425a418b896210a20bbc395073d04ae1c1812b073d05c61e381ed05d9019e0e681d101b2019c0424163820a0cd20a5c38702d904e61e383fb060a1022095c3db05321292037c05b018201ba088c1ff03c101c6151843080270444009807080a3052c028887a822302b403840e790560d5c3fe40c38316050205ec24b067502ee16c83f2815702ac407884f06ba2162055c0ab10160d4c40840ab86ae0d54428408181021cb2054c72f0ee602a43bd40818ef202a43b840718e7e029c39c401381561f1a007c00f002613c2019c12b024e071c07d40138612020415e8323006602e41e381eb01ae16c41c2830901020af40f583c700660c8c05c80d70b6201c40158013068a058c08840138612020415e832300e200cc05c83c703d6035c44c82c30b6222244a280bb005607c401988b50706095400984ff0af200cc05e8139059209b437540bd84d609dc210870681770c2404082bd12c20c8a05cc1eb017102060078033017613c202cc6d505961b8a027c0bd0ed9010e0608294801f029405480ad00862514007804f00b21dcc1368770809f003c0218945015202b418f8081015a019402780c501821daa027c019009e086414b40bd8f460b2c3cd400f8086003c05280a9015a0c2436b8059063e029406a84dd05e101661848058808b09dc13687be80870c2405280a9001e0af4191807b008608844a286ef01520dbc13687ce80870c2415e8323014a01ec1e3804f0152010c0078045043208c44ae80bd0182039c22f8907128a07d421686f0817b1e9c37282770f51011611182c2801f0c24022800f057a0c8c052807b057a02a44a2842d0f9d003e05680a9128a003c36b80818ee209bc3ba400f814a0c24007805986460bcc092400f814a0c2415c831f001e0f4c05084dd0235003e18480a5008a08bc11581e905720c7c0c0804f00ca2514056821909ba046c17880a1009202f4007805901ce116c22b834b0a26049c040825904be05ec0bb877e81031da41c98080808b0294054804306120f1c20f8309008a0c8c02782bd128a02b410c8457018605c43708019052f039c484803082e3013c22e86e30dba0a5c0b8843a88bb030c027826f0f461e1c14b81711191115e36f878f04de1e4a21dc0c31191011605680a9014a0c2418f8045024a251417987710dae09b43b94045814a01ec05283c7061202a4021841f045a00ac0f48405063e086421d8075069605b4022832d10dd01160308044887700ac12a801100e910b6216826d04d61bd2216c6f304de1f5a022c04f085a0304073845f0382241c21d82c904b21f543e68171008910ee0fa86f0885b1b943d3826d0f49107e11382c2808712e4021436f814a0dba20ec15b0459103e01a851487a700241e94111805a0054127811087a7004412a41ab802600440d540818182252c0404393900206dc4154083870a020a090c303062a04821b7c0ad01521e2c03d87d0866b23ec1d08334822300b40884363865a144c245889d028f00b402a8123021904e642288270ec604e40a3881e868f080c11742dd83d210ea15bc30108a10a461ae835510750a3e186888284fb0bfc15b424988ea05f40cd82f5053908f61c281a3073d087624780e881ff03fc0a0420787f20f0a05ac3870169011e0298046832f0be40cb41f790fa167a0f2c32306120c2c03b412f825e01fa0e5c38302e70e4c0b941a980da06ba0cec2fd0a79059e015825282b70824103804a82af05a40b3819d0281054e013802b00bd0516134871902b61c9a084c32f049e044a080c3bd075e073a078c363078102ee0f58346816b0cc4084816c816304040a0405d872a0502010c0bb03ba00840f68383078a0c2c24d402582a616e2011c331020d008602e848b028a093c1c1847d005a040c1968023059e0c2c05d83c5069604344ad80f109ba117402a83b107ca0f640eb821100d602c4043811d0646097418783d7071202d401080250af502d6108836f09de11c42d4852b085a15c202ec3c5070602ec1858023059e051422e805d048a164c2b380b502ad051602e82d1004502d6152838f0162047203ec39f00fa0e6202ec2d50045009610881f7105609b438440238706009423e8103091600b4196830b048a150c086824f01e201541d883e50046166c08e830f01120f5c1c484c7081e145a011c0bb004a0cb4245838308fa150c127802d021a03c4011805507ca0f24122827d02060f5c1c4839b00ba02442c9405d83ae084405a81a9028a16fc02e823d03ee0c7c277882d10620b740cd41458b6604cc0a241a98522168205ac3cb012322341f64025804a164c04881cb05fa1642048c0250b26024412281a9061602d20e5c4eb0b8902462c882f90b15009605d8245004a0c2c048856702ae0a942d7811d061e0bec044857b026607920abc15703ee163c2c4827f07a5055e2db85b302660e2c0a2c27f05f2072a048c0bb048a06a401283830616024405ac2a50b5e0474058831f071d02461c684db04ae08740ab827f0ae9009605d8023004a02d4048859c816b0e342688483016a09241c684db04ae13442418475028909262b98456816b10742e08248804b02ec0128567012315ec2c082fd083d000e05a8003012108760fb856109be)) (q (ReplayFast.packedGroup 6 0x29c1f3800103b6061c08e8502830f0f1435083a6823b061c27f40a78002140c08e81ff07a20fa42688475035e120c05384f683ff081c08e83d103fe0d32103c503023a000410383d107d2134424184890ac5081e1f381db043d04760008207023a141210fc1ed070a087a103c00104060bd4103421f811a074208ec85d099e0f4408e834c84230fe40b8416f87aa09f204cc011013101460b7805084170be4135420787de134423a84ad06520a542144203800211420ffc2fd0a3d07861808548823b0ca420d82b102f903e6180811c80570e3c07c80630055065e0f4838506e2020a0bbc2fd02ed064e20b822c82ef0c042a6415f83b208a2092c30105fa153a090c2fd09c1034614d80d081f70bf407d4111860214da000c0010539028e103802080af0f9c156400782ee0e3a000c20300ba0f9c0518121070a0c24000848b0a2602d4014810305520764232821f011a0e240e88125057a0b54108882f0ad6145a000c0a302420de41a8800106f2082c0cb819305aa015a000c20306120e1409083c7051a08f443b82870222001405780d50646000416780070b7904962038125059e08d2051c0a305aa144c081815e834f0be4155415f80ba1394280411d85f2154207cc309054a03e408e40a385aa069c1e883ed09a2120c1bc856303fe04cc0cb844303c1025e0518097062a057a101c2030a26040c11082d500ba08e2110c2d700ba088410185130206122c0e58383043e0e2402e8235879e0fb42678861046a145a11cc4e50ad908d62b584108443088411a423786060b3211ac239040506a60d4806d046a11ea110c46500ba25520c3c133030d082e02e856e83ff0de40d3856303fe04cc265838c834f01741bc856e80ab0cb41b6823700a9017602e8199841a051e025813784160e5c09b41198616220a07dc3010a6501861d783bd076a0eec1e280fb00c2021402480d906fd03f6110840880bb080c02e814707060c2401483e7004200ec14e8383061200a405a82a90212069c20a80fd11a20e6c12e8118805300241288029069d051e1f3820300420e0c02e8309028e066412384ed069600a608483c502260eec1da83af0051051e1c1810907ca122c289832d028d083e0df82e2818702d406180ee80bb0f641f3820300420a741018383047602d41f383e509160cb4107823706da046402e8259069205942018415037a03d416d870f04de20e212cc203091608dc12c419986ee15940cc853887b3080c1f3802104720f6416a83b287b30ddc1808538876709cc1a643a9824e16ac25e437f8662049c0e6420f8706119c107816c86e310ac0b2434f81de05b41288370853b0ddc2854183830600ca106c3e3041a0a721a2c30308110c9e1428177854a0c1416680630239044644281770095001e11e838902221582001c00700050bde1e382a90b690b9e202839e84070de4284419786f2163206fc19b032e152a014c02901bd07ee169852483e30c4423741b98406012a088c1f105b902e645280b880af07fc1e581fb10ba121426884cf09b61004062848308ee095c14d81110372253402b8344803b007402140f981f20a12155c133011d0a3e10282dc83cf0f1c147408f84fe0a8c04781e705cd063619383cd0319028e2c380a3053b0c6409840e5848e039214ac247053a0d3a116c319110a08b20b9c3cf127904861c28172823f0c5409082ab023d08d611a829485e30f8c098820d02690b96178811e85430a7c21f423384fe0be412682a1089e0b3c17b8499092a08cc250837f0a8a0b921cac23b023508c60f5823087030c141c0439381760b641d883d881c7031407140ff831203fa1bac3bb01c1039618680e486df1d5c05687e48363073c03681b086d71574188855486cf16b43944365911a0fa20fdc85d10c607ea18bc95f03a50a4606280cf0f59034e42182911009017e069805e852f006c4c140d388aa034a03dc053009a1d02034c06900f60a5c09240f9801a12da061c349018501fe09380f9030601fa0c9c3790aed04a6094819285f701b428e42d18a4601b427d41b1884a06c207fc3b307560ee41df80fe859b0c5c08e427d85460c4416641f3861207ca120c3a90481000e46880028107068c041427387ce0bea0bcc30506c9034e06988ac82af07a40ab40f585aa0b42014c02901e900ae03a807700560ff2068c0d1081a05e2120c3af077a0ed41204171870a05c210fc39f126625141b5418f87ba0d9c1b6847d031e225a0f9c2d90249078e1e28462814f07cc0f180a7043d092649a814e817b0dd419384af017907461e383fe839f01b413e418d84e6091c26c84d10492133a061c0c300fd01e601582bd10fa01e207dc1cf03a2063407d4361820a11b21aec88505d90c5e04d80a101ae046a179c4f900da14820afc15f02610a360f482f2812b0c5c04a400d8022003403a407185f209fc1468070868b05d4225418b854a0f2c1c780df059e091c0c542ff85fe01b4213433b870e03a20dbc813036e1f0a159c29f049a0bf415942f3870a04e20e6c3bd075e0732176c1eb045903ee07d812681e30d840784013802610f2012c41300490ba626485248593144403684f2812b0c1c04a42b58a0a01b4278429781ae0ba404f41d583aa0fda14ac29f05a60ad20c3c85d1116216a054c187015109ae13f845305c9097e1ab872284b3) (ReplayFast.packedGroup 6 0x172036c9451001019e43481808007001400188d70119015e109840880a320bc40c81df0fa100be02d8492801b0ebc1de800d020100561b2850c8013000402883e50012022c0b8400980120cd401782f909660a9402b8095002a1652017c06d005e1142004c009048e01ac0e3400980a20c3419b83e701be03841db8067001205c40874067861a038415383b700e60f1c0ee80670246169206fc2cf00d6223c1f7405180a2029a064c1050581024e06482cb0125019e1d8806681a320cc40d81df0fa5030e0d2831a81730f941b140b782661452054c505036213c204dc24d0a09023e08284fe80cf0eec1df806681130ee41d58518810701241cc405187ce020c0d1805100b9020e19b810f00110176000805d02060cd202ec0a9000e02dc041805d011e05dc07c830101361564044892e816f001c00480a90a350226267886109a2120c23f81f108de0224254855081670c4401c408f811e020a054c08300ba092c1e7841a811f01740b940838012029a036c93d0742108a034c2e7083901861c380c280bf05fc0684057860a062a020c1a3032d00360c181d280130034000800900820814106835c80830034000800907ce01040f5819300ad0106020820903d6076419e405783d608e2004c009001a0a3c02b8009801210cc27f4041829e0c6444282e702bd00e6151820a8013001c2b181110a6e04cc01c808f0012161201cc537035215f2006c001001900be16780e4801b143c01780390081002618482a5001a03ac0044041805e0e1449784d103d2017c0e8828d050e01040cd827f0a69017e07d84c280a3076411840398106068c02b82ed031206e2017c02f0072014402e81630ad1014601c802f00ba24bc26884ad088d00e60038508805f0004003802f00a20f9c0ec805f007100be03085830ad21634126802f08720d02030c92f09a20184234819d0abd01862be82fd0985017e118808d073a079a028c56902c6163201cc92f09a200e41b084fe80730444261402f8ad2138c2c6402383da0782003c513039e06640034015862a04d2003c039039e066416a800700020adc27e400780a20ed400a8383000e073c1f3802303a207740174051870603a4011c015049e001c000827307d2135c10d84c303b60c2413983e909ae086c2688483023a0224139847f023d00560e78015004600040b9402381360baa00ac273000e000401183eb099e218400a82cf060607ec273848108dd008e276827300020fa426d8257000e0ecc0908125004625340ca8349025e0004266402387ce03d41c18007078a080c17581ef0439005600a83cb079a04942ad806d0b7500561f580df1279001e16a83e7002a07ac13480070346073c00a805107c608140f583830a26008c1d484ed020e0bbc0fb83bd00be074a028c01500730f9c0104033861607ac05c40158a26001c0d180070066005401f8001040d00561128227002900ce27680390016001c0e781a1024e00cc11181cd020d00ce1c18247039e00041e2822b043a08141178125006500e643e800b048e001c1128227039e00041e28383043a0a1c0d08005024e08bc1e182f5006609941de810680670004124844d0b4d001e2898006801300341c0400787ce00241388009000e0e1c0f48169078a08b41da83490675001e0e78007016d00be0768061030d001e0e781990706002418483c5048a02cc07e8007000209cc1f484d7043600bc122831f02f100be13981db1279001e0e7803f0012005420183c5061206d41918069048a001c18d804901b604f42bc802f00660dd4076403380a20aec019402f815213ca00ac38303a204e414480048013055c1c1813b01d20cc400481e902c1002609d81cf01d20cc409f8015001200e40cc8200802b04ec03b80e9065e0cc401f802f002904ee09d815783d6078a09dc3830016055c00581cf00020f9c1288137040a0f8c04d809f02760b6c0db4251888a002c09f820187ce0b6c100424985e609ac2dd422f87960942100c0010af20b244a38568816f0d1c11782010095014612480b7001e1f7c3ed80510fc109c60f58268839f073c0f181eb014d09a618680a283c70e0c1e28519076a041a0e7c2d50a26078c0e784e90a660c041a641cf85a609a4289800109ea073a135c3a3111e0fa20e7c1cf09a20fa41e682ff0a81073e24b81cf0a6109a616b800107a20fa4268819d892e0672036c06d01ed078e18480a704d207a41c381e3076a05b2134c03f014e00041f381d9040f13b41038756801b003419341578692055a132c3e3062e135212fc30105f21552075c4b707a608da028c05101d50966040826f08d5027e04f80d501ae04c2128c35907d2037e17e84d109a6037a124c7450ea21b4c3a68735091a1d7211ec20d06b506060c082e6843b0fec1a24145828a09a4138821c836f1f5c41081df108d045642381b7022908e60ad8248846b24642d1422d861221da114c22906aa0d5c41e422990020d4c403422184421c041a9870284430d5412f421f809a014c39f421d84d20992103c00f0fc907fe13f858883c30fec18381e283b70f3c17c83010aae0d7c2a9411f83c20c041af854681370834181831505ca0a1408f8011013506be20c83330b69025e122811f0b360ec404b4187880e101410e411d854a1182053c2d50a02029c00083d107d213440cd84f0814f))) (q (q (ReplayFast.packedGroup 6 0xd5c137846b0a71004e00982f304de1b6a009c26f0441003e003800111020f141da83bd075e0b8c013887d065e059c19682410686000c009800f00320076137805880331b843bc87690efa0074052801781420962007c38300060004198832d000e0d0c12083af065e22040b383c5076a0ef41718017004e003c009887d07ce0cdc00c801f04b609fc293401f8d9e1bdc37386fd015a030401b81430292128c38240198032007c13780250062007405682fb0ec20a0401440318e9200be0568042805303041378297003a0a2c2178435014a096405686a30382027406a875b005e07e422c40258e6602b414b89070f7a117c071401f8032009400f826f0f55009613787ea803f0a4c16580cf0fb2229c018816b085e10dc35181c3005e0dec0da8117025a1f7200cc07b00a601343a382cb0e61004e1b3804f00261fc43b387c500321fe2009c29100260b2c3b187ed0fee0066056801c80271cdc3d687af015a011a007c001075e03340038881078a0ed41de82e3004e005c43e832f02ce0cb412082830006004c0078857109e005616587c08027009c189808500ca22e404381530976071404180ab05e61e7c3c8805f0f41003e007801304de1fa43ca80ad0ebd004e13787e900861eea007c7250e3a0b2c374400d8a7602cc29a400787060f1400080ef0916044c1d780cd07e60ed42538007073e0e2419083250006003c07e84bb0019003e1c183c5000203bc2458113075e03341f983b5094e001c1cf8389064a0f8411e800d8a1e02cc2834007875e0ed41dd8155044e0d2c0d2818507c20214006400180020e0c25f80070616028c0f581ed00ce07740ff80b7102d001e00081ff070612fc000800705a203d400c4007870612fc00986f90e1a001c18481090052097401d871d0da2099c38b800f03b9004e00080070026005200cc07705b61e7200ac25f0a5214bc13a826f04ee15fc248827b02dd004e0038383097e072c009827504de20d443788368027000c00f81dc800f000c0038019003e00640038383097e0054009800310ae000401280b505ba23540204025807e00943b2401983ba001a00ac00103fd004e0458383078a04640ee4007870612fc00081ff107d00060018383078a001c000808b0026050c1d3810b006a077438887e51082031400a842b00321e3403b807503a2018c0a880d080331d5c00c87e506de00da00ac00700260e0c1e2800101160e9c01a81dd097e00540a6839b06f9005600383c50002022c00983a708560e0c01a80a7002a042c001839f1126122c1f28039080e0c8c02a82db05720724078403987060f140e8816501fe0b8a01ac1e905ba068c21588ce802b004c05a83c50002022c1d380030706072c1d484bf002a119400fc44903b1005620580010706029c0ee83e3026e1c443f2884100da20fc04f80b1018a014c14987d310360b840ba80be8027000c009801505e2029a00ac0070002004c001810302b604c41e48239080e0c8c1678364802700540098369000e040c16a809080270054003802111e20e0c000810300060cb42458033048e00d4184810906460f3c167807907d2134426b8475042a09e40d9834b03b2021c05087e50eae004c10f801f0f6d00d61c1832d0066122c29f8006802b02e416a8273000e040c000801480670e940b6402586d600d411a400380660e0c001831b033e0d6c1cf400380960a1c06e800500660b7401c839b00060092025c3c500660a1c06e8005074e0b7418c80d7016a00e41c1839f01060c7c0308873065a042c0a881dd00a203d4072810905ed00e60198255063600e406e82dc807300cc1438383063603740028039010603e41cf403987060f14289848b01960f74220806f0216015416c81bd05c500ce01c81f500660e0c01c8255018601f201cc30f00fe012c02b81cb0a5a0cac01c858880af00cc061802107060f141cf80af063a015a019c08f00d2012c03f828707060f1418e839f06360a6406b831f000a00cc01f82c507ee034c3ac408f80d20c6c06b80830a26122c12381030066012c18f80cb04be06b423c81ff02b901a618c80eb06b601a2025c31d000e0e0c04a804b0636012406e80db063e023c0418003073d023e003889d000202e444b83d707360b5408a404b8706023c0e5831901d6012a04ac0a701ce0e0c1f383c501860e7c01080af00af07bc02b404b86b6056c02584ab025101fe1c480e9000603b407980f90532009416f831b0396039c296826103ae0252012c31d078a0b0c1c180db063206940aa8159029602d428980e10776003403f802481f30e0c1e2812b063a0c7c161831b072205540d240f381d203b41c183c501e60c7418f82c507ed03ce07483c507060e2400180ed0232068c28a84fb034e14a2076c28705320012001c287000e03b415f800281db001c1c183c501da055443940ed81da029c1f383c5063a0b0c073802103dd03b6003814d00020a1c1c183c5063a0b141be40eb86322212074c3890431039e18c814681cb029c286404586ce011413682c710a90386131886f048603a206fc4bf0729034e20784fa812b08a4069408f81e6128a046c08f0a1101be1968113128a063a016c21708fa063c0168190804b075c296802501ce20ca036c06d011a1ffa036c6ff100a09bc036401f803e0abc037408d8dfe09d440240738012) (ReplayFast.packedGroup 5 0x26c150400b800e03dc03580010a12002c28783f90726141415a82b30466126428381fd060e0cfc1d6808c80170f5400380f700d6000428483930a0a0acc14f8495093a05f411f83390359001e101850c800b032c05e850a80070cdc17a82fd06020be428284f10a0e0a9416c81f307fa0fec0358247075a13fc0468487019100060008383000a13041818003000e0044166400780020c0c1c180050982046c12e8003063e08dc015887d0289000e1c180010606000c003802107be0fcc05d831f01bd001e1e283830006000410e81eb0046008412280050b360c7c0ea4005854a08ea001c383000202641e2821d03d6008c181831505e2025a000c0030002001418482d9064500161c18001001e001c00583c5050600cc0028015001a000c00f801c80170f14000800705060e0c00780330016001643e8085002e0364002400b801a000c049800d04b600040038383001e00cc009800b020e0bcc18583ad021900560068383001e00cc0038283048e00041e2808b0026007c1c9801704b6149c038827f0029005e43e808707ea0f7c107400d8706003c01980070002000c006808b0026098400f839310fa005c1f9885307be021c0224017800e0a0c00680010706003c019808b0026098442787ed003e1e6c390839304a6014c0018855018a0a4c41d83c507e20b8c0d581b5037e06ec0de87bf108a203402d817b10e9004e1c183c50882032c1ee82d900aa0b8c0de802c801b0e0c00780330002041c0038283078a003422080cb07ba0b6402a823b005a21f446b81bd000a06ba006c001000e000c130801f0726004c43e800d0646113c1858349002e0bcc1958018801b00041c18261018e007c0098007072621f400d823b001e041c0818247078a0b3c1f883c1001a0224054400d801e0f141c1800104c2031c00f83930476004c003887d00360fc41e0800b0066041c001803d004a06ec08684bb074e0ba405082f3071611cc195800c804b0e0c0078033078a000413080c7003e0e4c009800710fa006c1f881ab04a5006e0638383001e00cc00083c507ee0fd43f1870b010e006c3d984a7007a00bc3a9401f800e000c03c81e4802700041c18261018e003c019800700060f141c986e10f321e2411d887d0016094c00980870ed20b1c3cb83f10355004e3bc805307060f141ef83a907821e040df81bb0ed2127c3c7400f800e000400183c5064a0ed41de83af065e0cc4196888104820b8c066816710fa009c007808500ca22e4043804902a6050425d81c50106004c04080190ee21e3c0ef878280330bcc174838b0019004e009801904b60bca00cc7750f26077c3c240138026)) (q (ReplayFast.packedGroup 2 0x12003c005000e002617e8504800f0004284850d000e063428540078a1a0004284800700e61412003c2fd000b001c0048505000a0b4c286400980021424002850d0016002428583730986143c108808d0669002e286800100ba1422002c0010a12001c1678004800f002c00380f700d6000428483930a0a) (ReplayFast.packedGroup 0 0x38009000a000428482d90196000c28540098012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16901 : (runProg 6 (evenMask 217) (s16901,get4 s16901 0) p16901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h30 h64 h76 h80 h84 h90 h93 h102 h104 h107 h112 h116 h117 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z3977 u12 12) u20 20) u76 76) u84 84)
  have u67 := (R (R (R (R Z3978 u12 12) u20 20) u76 76) u84 84)
  have u5 := (R (R (R (R Z3979 u12 12) u20 20) u76 76) u84 84)
  have u69 := (R (R (R (R Z3980 u12 12) u20 20) u76 76) u84 84)
  have u29 := (R (R (R (R (R Z4754 u12 12) u20 20) u76 76) u84 84) u93 93)
  have u36 := (R (R (R (R (R Z4756 u12 12) u20 20) u76 76) u84 84) u100 100)
  have u38 := (R (R (R (R (R Z4757 u12 12) u20 20) u76 76) u84 84) u102 102)
  have u43 := (R (R (R (R (R Z4759 u12 12) u20 20) u76 76) u84 84) u107 107)
  have u53 := (R (R (R (R (R Z4764 u12 12) u20 20) u76 76) u84 84) u117 117)
  have u68 := (R (R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84) u100 100)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u54 := (R u62 (R u53 (R u38 Z2780 38) 53) 62)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s16901 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7590 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1584,(R u126 Z3198 126),Z6136⟩,⟨(R (R Z514 u3 3) u12 12),(R u53 Z1885 53),Z3589,Z6468⟩,⟨(R u65 Z856 65),(R u62 (R u38 Z2368 38) 62),(R (R (R (R Z4753 u12 12) u20 20) u76 76) u84 84),(R Z6811 u68 68)⟩,⟨(R u71 Z1158 71),(R (R (R u53 Z2743 53) u54 54) u61 61),(R (R Z5155 u20 20) u84 84),Z7100⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7683 u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1633,Z3317,(R Z6236 u80 80)⟩,⟨(R (R Z650 u69 69) u93 93),(R u57 Z2089 57),Z3733,(R (R Z6564 u28 28) u116 116)⟩,⟨(R Z943 u3 3),(R u112 (R u104 Z2491 104) 112),(R (R Z4863 u12 12) u76 76),(R (R Z6867 u68 68) u116 116)⟩,⟨(R u120 Z1217 120),(R u57 Z2939 57),Z5290,Z7162⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z7766 u28 28) u116 116),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u65 Z1700 65),Z3382,(R Z6308 u80 80)⟩,⟨(R u7 Z710 7),Z2185,Z3806,Z6672⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R Z2586 u54 54) u58 58),Z4961,(R Z6939 u80 80)⟩,⟨Z1372,(R u121 Z2964 121),Z5868,(R Z7281 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),Z3472,Z6400⟩,⟨(R Z779 u12 12),Z2310,Z3873,(R Z6741 u68 68)⟩,⟨Z1124,Z2652,(R (R Z5065 u20 20) u84 84),Z7019⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R u121 Z3055 121),Z6036,(R Z7440 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7601,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1589,(R (R u126 Z3210 126) u128 128),(R Z6176 u80 80)⟩,⟨Z599,(R (R (R Z1923 u69 69) u103 103) u117 117),Z3616,Z6492⟩,⟨Z897,(R u126 (R u112 Z2386 112) 126),(R (R (R (R Z4762 u12 12) u20 20) u76 76) u84 84),(R (R Z6839 u28 28) u68 68)⟩,⟨(R u71 Z1169 71),Z2825,(R (R Z5170 u20 20) u84 84),(R Z7130 u28 28)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7728 u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1654 u128 128),Z3322,Z6252⟩,⟨Z654,(R u121 Z2119 121),Z3756,Z6580⟩,⟨(R (R Z967 u67 67) u84 84),(R u57 (R u53 Z2512 53) 57),(R (R Z4881 u12 12) u76 76),(R (R Z6881 u68 68) u116 116)⟩,⟨(R u121 Z1277 121),(R u121 Z2951 121),Z5442,(R Z7186 u116 116)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z7799,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u38 (R u36 Z1723 36) 38),Z3388,(R Z6328 u80 80)⟩,⟨(R u7 Z719 7),(R u43 Z2198 43),Z3833,(R Z6713 u68 68)⟩,⟨Z1082,(R Z2608 u116 116),Z4990,Z6952⟩,⟨Z1378,Z3018,(R (R Z5972 u68 68) u80 80),(R Z7300 u80 80)⟩⟩,⟨⟨(R u65 Z431 65),(R u36 Z1822 36),Z3503,Z6416⟩,⟨Z811,Z2325,Z3877,(R Z6758 u68 68)⟩,⟨Z1128,(R Z2661 u116 116),(R (R Z5072 u20 20) u84 84),Z7046⟩,⟨(R u126 Z1541 126),(R (R Z3092 u58 58) u64 64),Z6060,(R Z7468 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7622,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1601 u93 93),(R (R Z3233 u61 61) u64 64),(R Z6196 u28 28)⟩,⟨(R u29 Z618 29),(R u7 Z1990 7),Z3674,Z6512⟩,⟨(R Z915 u90 90),(R u43 Z2413 43),(R (R Z4774 u12 12) u76 76),(R (R (R Z6846 u28 28) u68 68) u116 116)⟩,⟨(R u71 Z1175 71),(R Z2850 u56 56),(R (R Z5186 u20 20) u84 84),Z7139⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R Z7738 u28 28),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,(R (R Z1658 u80 80) u128 128),Z3352,Z6268⟩,⟨Z684,Z2141,Z3780,Z6600⟩,⟨(R u53 Z1027 53),(R u121 Z2542 121),(R (R Z4906 u20 20) u84 84),(R Z6902 u80 80)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u121 Z2956 121),Z5508,Z7232⟩⟩,⟨⟨⟨(R u7 Z337 7),Z7822,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1758,Z3427,Z6352⟩,⟨(R u7 Z725 7),(R u43 (R u36 Z2244 36) 43),Z3859,(R Z6725 u68 68)⟩,⟨Z1107,Z2613,Z5030,Z6988⟩,⟨Z1391,(R u57 Z3022 57),(R Z5988 u68 68),(R Z7358 u28 28)⟩⟩,⟨⟨Z473,(R u36 Z1832 36),Z3548,Z6436⟩,⟨(R u65 Z840 65),Z2345,(R (R (R (R Z4733 u12 12) u20 20) u76 76) u84 84),(R Z6772 u68 68)⟩,⟨(R u7 Z1137 7),Z2665,(R (R Z5101 u20 20) u84 84),Z7061⟩,⟨Z1553,Z3107,Z6080,(R (R Z7486 u80 80) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7648 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1606,(R Z3258 u128 128),Z6212⟩,⟨Z632,(R u7 Z1996 7),Z3712,(R Z6536 u28 28)⟩,⟨(R (R Z938 u3 3) u20 20),(R u112 Z2437 112),(R (R Z4828 u12 12) u76 76),(R Z6859 u68 68)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z2877 u103 103) u117 117),Z5239,Z7155⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z7750 u28 28),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R u65 Z1692 65),Z3372,Z6292⟩,⟨(R Z702 u80 80),Z2164,Z3799,(R Z6648 u116 116)⟩,⟨(R (R Z1070 u69 69) u93 93),Z2564,(R (R Z4916 u20 20) u84 84),(R Z6922 u28 28)⟩,⟨(R (R Z1363 u25 25) u28 28),(R u121 Z2960 121),Z5652,Z7261⟩⟩,⟨⟨⟨Z387,(R Z7842 u116 116),Z387,Z387⟩,(R u43 (R u36 Z1770 36) 43),Z3445,Z6368⟩,⟨(R u71 Z748 71),(R u112 Z2280 112),Z3863,(R (R Z6733 u68 68) u80 80)⟩,⟨Z1116,Z2626,Z5046,(R Z7000 u28 28)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R u57 (R u43 Z3032 43) 57),(R Z6008 u68 68),(R Z7404 u80 80)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R u36 Z1844 36) u40 40),Z3568,Z6452⟩,⟨(R u65 Z849 65),(R u62 (R u38 Z2356 38) 62),(R (R Z4746 u12 12) u76 76),(R (R Z6787 u68 68) u80 80)⟩,⟨(R u7 Z1145 7),(R u36 Z2680 36),(R (R Z5122 u20 20) u84 84),(R Z7075 u80 80)⟩,⟨Z1558,(R u126 (R u121 Z3151 121) 126),(R Z6112 u80 80),(R Z7564 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7591 u28 28),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1585,(R u126 Z3199 126),Z6160⟩,⟨(R (R Z540 u67 67) u76 76),(R (R (R Z1919 u69 69) u102 102) u103 103),Z3591,Z6472⟩,⟨Z864,(R u126 (R u112 Z2377 112) 126),(R (R (R (R Z4755 u12 12) u20 20) u76 76) u84 84),(R Z6817 u68 68)⟩,⟨(R u71 Z1161 71),(R u126 (R u120 Z2809 120) 126),(R (R Z5156 u20 20) u84 84),Z7111⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7693 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1634,Z3318,Z6240⟩,⟨(R (R Z651 u69 69) u93 93),(R u57 (R u43 Z2095 43) 57),Z3738,(R Z6568 u28 28)⟩,⟨Z958,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R Z4866 u12 12) u76 76),(R Z6868 u68 68)⟩,⟨(R u120 Z1223 120),(R u57 Z2940 57),Z5312,(R Z7170 u116 116)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z7768 u28 28) u116 116),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u65 Z1701 65),Z3384,(R (R Z6312 u28 28) u80 80)⟩,⟨(R u7 Z713 7),Z2187,Z3823,(R Z6704 u116 116)⟩,⟨Z1076,Z2596,Z4981,(R Z6940 u80 80)⟩,⟨Z1373,(R u126 (R u121 Z2992 121) 126),(R Z5956 u68 68),(R Z7288 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z1817 u67 67) u103 103) u107 107),Z3488,Z6404⟩,⟨(R (R Z780 u12 12) u48 48),Z2313,Z3874,(R Z6745 u68 68)⟩,⟨Z1125,Z2657,(R (R Z5067 u20 20) u84 84),(R Z7020 u116 116)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R u121 Z3057 121),(R Z6044 u80 80),(R (R Z7446 u28 28) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7612,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1597,Z3211,Z6184⟩,⟨(R u29 Z605 29),(R u38 Z1933 38),Z3619,(R Z6496 u28 28)⟩,⟨Z909,(R u126 (R u112 Z2390 112) 126),(R (R (R (R Z4763 u12 12) u20 20) u76 76) u84 84),(R (R Z6841 u28 28) u68 68)⟩,⟨(R u71 Z1171 71),(R u53 Z2836 53),(R (R Z5171 u20 20) u84 84),(R Z7133 u28 28)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7734 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1655 u80 80) u128 128),Z3324,(R Z6256 u28 28)⟩,⟨Z657,(R u121 Z2126 121),Z3763,Z6588⟩,⟨(R (R Z968 u67 67) u84 84),(R u57 (R u53 Z2518 53) 57),(R (R Z4882 u12 12) u76 76),(R Z6891 u28 28)⟩,⟨(R (R Z1282 u90 90) u93 93),(R u121 Z2953 121),Z5468,(R Z7195 u80 80)⟩⟩,⟨⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u103 103),(R Z7801 u116 116),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u103 103),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u103 103)⟩,(R u38 (R u36 Z1724 36) 38),Z3413,(R Z6340 u80 80)⟩,⟨(R u7 Z720 7),(R u43 Z2207 43),Z3835,(R Z6715 u68 68)⟩,⟨Z1088,(R Z2610 u116 116),Z5013,Z6955⟩,⟨Z1384,(R u57 Z3019 57),(R Z5976 u68 68),(R Z7303 u80 80)⟩⟩,⟨⟨Z440,(R u36 Z1826 36),Z3505,Z6420⟩,⟨(R u1 Z814 1),Z2334,Z3880,(R (R Z6762 u68 68) u116 116)⟩,⟨Z1129,(R Z2662 u116 116),(R (R Z5089 u20 20) u84 84),Z7050⟩,⟨(R u126 Z1542 126),(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6064 u28 28),(R Z7471 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7628 u116 116),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1602 u93 93),(R (R Z3234 u61 61) u64 64),Z6200⟩,⟨(R Z621 u5 5),(R u7 Z1992 7),Z3675,Z6524⟩,⟨(R (R Z916 u84 84) u90 90),(R Z2425 u48 48),(R (R Z4778 u12 12) u76 76),(R Z6852 u68 68)⟩,⟨Z1177,(R u120 Z2856 120),(R (R Z5192 u20 20) u84 84),(R Z7143 u116 116)⟩⟩,⟨⟨⟨Z247,(R (R Z7739 u28 28) u116 116),Z247,Z247⟩,Z1659,Z3353,Z6272⟩,⟨(R Z699 u80 80),(R Z2157 u58 58),Z3782,Z6620⟩,⟨(R u53 (R u29 Z1032 29) 53),(R u121 Z2547 121),(R (R Z4911 u20 20) u84 84),Z6910⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u121 Z2957 121),Z5630,(R Z7250 u28 28)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z7828 u116 116),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1760 u100 100) u102 102),Z3428,Z6356⟩,⟨(R u71 Z742 71),(R u43 Z2245 43),Z3860,(R Z6727 u68 68)⟩,⟨Z1108,Z2619,Z5031,(R Z6994 u28 28)⟩,⟨Z1393,(R u57 Z3029 57),(R (R Z5992 u28 28) u68 68),(R (R Z7360 u28 28) u116 116)⟩⟩,⟨⟨Z484,(R u36 Z1833 36),Z3563,Z6440⟩,⟨(R u65 Z843 65),Z2346,(R (R Z4734 u12 12) u76 76),(R Z6775 u68 68)⟩,⟨(R u7 Z1139 7),Z2668,(R (R Z5117 u20 20) u84 84),Z7064⟩,⟨(R u29 Z1554 29),(R (R Z3118 u116 116) u128 128),Z6092,Z7508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7650 u28 28) u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1614,(R Z3259 u128 128),Z6224⟩,⟨(R (R Z646 u69 69) u93 93),(R u7 Z1997 7),Z3713,(R Z6544 u28 28)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R Z2453 u103 103) u107 107),(R (R Z4832 u12 12) u76 76),(R (R Z6861 u68 68) u116 116)⟩,⟨(R (R Z1207 u20 20) u56 56),(R u120 (R u104 Z2914 104) 120),Z5242,(R Z7156 u116 116)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z7752 u28 28) u116 116),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,(R u65 Z1694 65),Z3373,(R Z6296 u80 80)⟩,⟨(R Z704 u80 80),Z2171,Z3801,Z6652⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z2581 u54 54) u58 58),(R (R Z4920 u20 20) u84 84),Z6925⟩,⟨Z1368,(R u121 Z2961 121),Z5782,Z7272⟩⟩,⟨⟨(R u1 Z389 1),(R u43 (R u36 Z1773 36) 43),Z3469,Z6376⟩,⟨(R u71 Z749 71),(R (R (R Z2292 u76 76) u100 100) u107 107),Z3864,(R Z6735 u68 68)⟩,⟨Z1119,Z2631,Z5050,Z7002⟩,⟨(R (R Z1445 u76 76) u84 84),(R u121 Z3045 121),(R Z6020 u68 68),(R Z7407 u80 80)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z1871,Z3569,(R Z6456 u28 28)⟩,⟨(R u65 Z851 65),(R u62 Z2358 62),(R (R Z4749 u12 12) u76 76),(R Z6794 u68 68)⟩,⟨(R u7 Z1146 7),(R (R Z2688 u20 20) u56 56),(R (R Z5125 u20 20) u84 84),(R Z7078 u80 80)⟩,⟨Z1560,(R u126 (R u121 Z3156 121) 126),Z6116,Z7572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7595 u28 28) u116 116),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1586,(R u126 Z3208 126),Z6168⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z3595,Z6484⟩,⟨(R u26 Z882 26),(R u126 Z2380 126),(R (R (R (R Z4758 u12 12) u20 20) u76 76) u84 84),(R Z6822 u68 68)⟩,⟨(R u71 Z1163 71),(R u126 (R u120 Z2813 120) 126),(R (R Z5166 u20 20) u84 84),(R Z7116 u116 116)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7701,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1637,Z3319,Z6244⟩,⟨Z652,(R u121 Z2115 121),Z3739,Z6572⟩,⟨(R (R Z964 u67 67) u84 84),Z2507,(R (R Z4867 u12 12) u76 76),(R Z6871 u68 68)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z5435,Z7181⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z7780 u116 116),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u65 Z1704 65),Z3385,(R Z6316 u80 80)⟩,⟨(R u7 Z714 7),Z2188,Z3824,Z6708⟩,⟨Z1077,Z2605,Z4983,(R Z6942 u80 80)⟩,⟨Z1375,(R u126 (R u121 Z2996 121) 126),(R Z5964 u68 68),(R Z7290 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),(R u36 Z1820 36),Z3498,Z6408⟩,⟨(R Z782 u48 48),(R Z2316 u61 61),Z3875,(R Z6748 u68 68)⟩,⟨Z1126,Z2658,(R (R Z5068 u20 20) u84 84),(R Z7025 u116 116)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R u121 Z3059 121),Z6052,(R (R (R Z7451 u28 28) u80 80) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7616 u116 116),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1598,Z3231,Z6188⟩,⟨Z606,(R (R (R u38 Z1945 38) u40 40) u54 54),Z3620,Z6500⟩,⟨(R (R Z911 u84 84) u90 90),(R u126 Z2393 126),(R (R (R (R Z4766 u12 12) u20 20) u76 76) u84 84),(R (R Z6842 u28 28) u68 68)⟩,⟨(R u71 Z1172 71),(R u53 Z2837 53),(R (R Z5182 u20 20) u84 84),(R (R Z7135 u28 28) u116 116)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7735 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1656 u80 80) u128 128),Z3326,Z6260⟩,⟨Z663,(R u121 Z2128 121),Z3776,Z6592⟩,⟨(R Z969 u67 67),(R u121 Z2535 121),(R (R Z4896 u12 12) u76 76),Z6894⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R u121 Z2954 121),Z5487,(R (R Z7200 u80 80) u116 116)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z7813 u116 116),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u38 Z1729 38),Z3422,(R (R Z6344 u80 80) u116 116)⟩,⟨(R u7 Z722 7),(R u43 Z2210 43),Z3854,(R (R Z6716 u68 68) u80 80)⟩,⟨Z1103,Z2611,Z5015,Z6967⟩,⟨Z1389,(R u57 Z3020 57),(R Z5980 u68 68),Z7349⟩⟩,⟨⟨(R u26 Z459 26),(R u36 Z1827 36),Z3545,Z6424⟩,⟨(R u1 Z817 1),Z2342,Z3881,(R (R Z6764 u68 68) u80 80)⟩,⟨(R u7 Z1132 7),(R Z2663 u116 116),(R (R Z5092 u20 20) u84 84),(R Z7051 u116 116)⟩,⟨(R u126 Z1546 126),(R (R (R Z3094 u28 28) u58 58) u64 64),Z6068,(R (R Z7472 u80 80) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z7639,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R Z1603 u93 93),(R (R Z3235 u61 61) u64 64),Z6204⟩,⟨Z626,(R u7 Z1993 7),Z3707,(R Z6528 u116 116)⟩,⟨Z917,(R u112 Z2430 112),(R (R Z4782 u12 12) u76 76),(R Z6856 u68 68)⟩,⟨Z1182,(R u120 Z2858 120),Z5221,Z7152⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z7742 u28 28),(R u38 Z267 38),(R u38 Z267 38)⟩,(R u1 Z1672 1),Z3355,Z6284⟩,⟨(R Z700 u80 80),(R Z2159 u58 58),Z3783,Z6632⟩,⟨(R u53 (R u29 Z1038 29) 53),(R u121 Z2548 121),(R (R Z4913 u20 20) u84 84),Z6913⟩,⟨Z1341,(R u121 Z2958 121),Z5631,(R Z7251 u28 28)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z7830 u116 116),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1761 u100 100) u102 102),Z3441,Z6360⟩,⟨(R u71 Z745 71),(R u43 (R u36 Z2250 36) 43),Z3861,(R Z6731 u68 68)⟩,⟨Z1113,Z2620,Z5034,(R Z6997 u28 28)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R u57 (R u43 Z3030 43) 57),(R Z5996 u68 68),Z7366⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R u36 Z1834 36),Z3564,(R Z6444 u116 116)⟩,⟨(R u65 Z845 65),Z2348,(R (R Z4741 u12 12) u76 76),(R (R Z6777 u68 68) u116 116)⟩,⟨(R u7 Z1141 7),(R u36 Z2669 36),(R (R Z5119 u20 20) u84 84),(R Z7066 u116 116)⟩,⟨(R u29 Z1555 29),(R (R Z3119 u116 116) u128 128),Z6100,Z7518⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z7654,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z3260 u128 128),(R Z6228 u116 116)⟩,⟨(R Z647 u69 69),Z2083,Z3715,(R Z6548 u28 28)⟩,⟨(R (R Z941 u3 3) u20 20),(R u112 (R u104 Z2482 104) 112),(R (R Z4860 u12 12) u76 76),(R Z6863 u68 68)⟩,⟨Z1210,(R u120 (R u104 Z2920 104) 120),Z5275,Z7159⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z7753 u28 28),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,(R u65 Z1695 65),Z3376,(R Z6300 u80 80)⟩,⟨Z705,Z2177,Z3803,Z6664⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z2582 u54 54) u58 58),Z4929,Z6928⟩,⟨Z1369,(R u121 Z2962 121),Z5827,Z7275⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),Z3470,Z6380⟩,⟨(R u71 Z751 71),Z2297,Z3866,(R Z6737 u68 68)⟩,⟨Z1121,Z2632,Z5056,Z7005⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R u121 Z3046 121),(R (R Z6024 u68 68) u116 116),(R Z7416 u80 80)⟩⟩,⟨⟨Z493,(R u38 Z1876 38),Z3570,Z6460⟩,⟨(R u65 Z853 65),(R u62 (R u38 Z2365 38) 62),(R (R Z4750 u12 12) u76 76),(R Z6799 u68 68)⟩,⟨(R u7 Z1148 7),(R u53 Z2735 53),(R (R Z5151 u20 20) u84 84),Z7088⟩,⟨(R u29 Z1564 29),(R (R u62 (R (R (R (R Z3194 u30 30) u54 54) u58 58) u61 61) 62) u64 64),Z6120,(R Z7588 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z7596 u28 28),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1588,(R u126 Z3209 126),Z6172⟩,⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z3615,(R Z6488 u116 116)⟩,⟨(R Z887 u20 20),(R u126 Z2384 126),(R (R (R (R Z4760 u12 12) u20 20) u76 76) u84 84),(R Z6832 u68 68)⟩,⟨(R u71 Z1167 71),(R u126 Z2816 126),(R (R Z5167 u20 20) u84 84),(R Z7126 u116 116)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7716 u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1643,Z3320,Z6248⟩,⟨Z653,(R u121 Z2117 121),Z3754,Z6576⟩,⟨(R (R Z966 u67 67) u84 84),(R u57 Z2509 57),(R (R Z4878 u12 12) u76 76),(R (R Z6879 u68 68) u116 116)⟩,⟨(R u121 Z1276 121),(R u121 Z2950 121),Z5441,Z7184⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z7792 u116 116),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1712,Z3386,(R Z6324 u80 80)⟩,⟨(R u7 Z716 7),(R u43 Z2196 43),Z3830,(R Z6712 u116 116)⟩,⟨Z1079,(R Z2607 u116 116),Z4986,(R Z6943 u80 80)⟩,⟨Z1376,(R u126 (R u121 Z2997 121) 126),(R Z5968 u68 68),(R (R Z7297 u28 28) u80 80)⟩⟩,⟨⟨(R u65 Z428 65),(R u36 Z1821 36),Z3501,(R Z6412 u28 28)⟩,⟨(R (R Z783 u12 12) u48 48),(R Z2320 u61 61),Z3876,(R Z6757 u68 68)⟩,⟨Z1127,(R Z2660 u116 116),(R (R Z5071 u20 20) u84 84),(R Z7034 u116 116)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z3071,Z6056,(R Z7457 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7621 u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1600 u93 93),(R (R Z3232 u61 61) u64 64),Z6192⟩,⟨(R u29 Z609 29),(R (R (R u38 Z1950 38) u40 40) u54 54),Z3656,Z6508⟩,⟨(R (R Z912 u84 84) u90 90),Z2401,(R (R (R (R Z4767 u12 12) u20 20) u76 76) u84 84),(R (R Z6844 u28 28) u68 68)⟩,⟨(R u71 Z1174 71),(R u53 Z2839 53),(R (R Z5185 u20 20) u84 84),Z7138⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z7737 u28 28),(R Z87 u68 68),(R Z87 u68 68)⟩,(R (R Z1657 u80 80) u128 128),Z3351,Z6264⟩,⟨Z683,Z2136,Z3778,(R Z6596 u116 116)⟩,⟨Z1023,(R u121 Z2541 121),(R (R Z4903 u12 12) u76 76),Z6897⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R u121 Z2955 121),Z5502,(R Z7213 u116 116)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z7821 u116 116),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1746,Z3425,(R Z6348 u80 80)⟩,⟨(R u7 Z723 7),Z2242,Z3858,(R Z6724 u68 68)⟩,⟨Z1105,(R Z2612 u116 116),Z5020,Z6978⟩,⟨Z1390,(R u57 (R u43 Z3021 43) 57),(R Z5984 u68 68),(R Z7355 u28 28)⟩⟩,⟨⟨(R Z462 u12 12),(R u36 Z1828 36),Z3547,Z6428⟩,⟨(R u1 Z823 1),Z2344,Z3882,(R (R Z6769 u28 28) u68 68)⟩,⟨(R u7 Z1135 7),(R Z2664 u116 116),(R (R Z5096 u20 20) u84 84),(R Z7058 u28 28)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R (R Z3097 u28 28) u58 58) u64 64),Z6076,(R (R Z7484 u80 80) u116 116)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7646 u28 28),Z35,Z35⟩,(R Z1605 u93 93),Z3257,Z6208⟩,⟨Z629,(R u7 Z1995 7),Z3708,Z6532⟩,⟨Z935,(R u112 Z2431 112),(R (R Z4812 u12 12) u76 76),(R Z6857 u68 68)⟩,⟨(R Z1203 u20 20),(R u120 Z2860 120),Z5237,Z7154⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z7748 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u65 Z1689 65),Z3357,(R Z6288 u116 116)⟩,⟨(R Z701 u80 80),(R Z2162 u58 58),Z3789,Z6644⟩,⟨(R u53 (R u29 Z1041 29) 53),Z2560,(R (R Z4915 u20 20) u84 84),(R Z6915 u116 116)⟩,⟨Z1358,(R u121 Z2959 121),Z5645,(R (R Z7255 u28 28) u116 116)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z7840 u116 116),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1765,Z3443,(R Z6364 u28 28)⟩,⟨(R u71 Z746 71),(R u36 Z2256 36),Z3862,(R Z6732 u68 68)⟩,⟨Z1114,Z2623,Z5035,(R (R Z6999 u28 28) u116 116)⟩,⟨(R (R Z1442 u84 84) u90 90),(R u57 Z3031 57),(R Z6004 u68 68),(R Z7393 u116 116)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R u36 Z1838 36),Z3566,Z6448⟩,⟨(R u65 Z847 65),(R u62 Z2354 62),(R (R Z4745 u12 12) u76 76),(R (R Z6786 u68 68) u80 80)⟩,⟨(R u7 Z1143 7),(R u36 Z2674 36),(R (R Z5121 u20 20) u84 84),(R (R Z7072 u28 28) u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z3123 u116 116) u128 128),Z6104,(R Z7550 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7671 u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z3261 u128 128),Z6232⟩,⟨(R (R Z649 u69 69) u93 93),(R u57 (R u43 Z2086 43) 57),Z3719,(R Z6560 u28 28)⟩,⟨(R (R Z942 u3 3) u20 20),(R u112 (R u104 Z2485 104) 112),(R (R Z4862 u12 12) u76 76),(R Z6865 u68 68)⟩,⟨(R u120 Z1212 120),(R (R u120 (R Z2926 u116 116) 120) u128 128),Z5287,Z7160⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z7757 u28 28) u116 116),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,(R u65 Z1698 65),Z3378,(R Z6304 u80 80)⟩,⟨(R u7 Z707 7),Z2183,Z3805,(R Z6668 u116 116)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z2585 u54 54) u58 58),Z4958,(R (R Z6936 u28 28) u80 80)⟩,⟨Z1370,(R u121 Z2963 121),Z5837,(R Z7276 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z1814 u67 67) u100 100) u103 103),Z3471,Z6392⟩,⟨(R Z754 u80 80),Z2304,Z3868,(R Z6739 u68 68)⟩,⟨Z1123,Z2634,(R (R Z5063 u20 20) u84 84),Z7016⟩,⟨(R u29 Z1461 29),(R u121 Z3048 121),(R Z6028 u68 68),(R Z7419 u80 80)⟩⟩,⟨⟨(R u43 Z509 43),(R u53 (R u38 Z1879 38) 53),Z3572,Z6464⟩,⟨(R u65 Z854 65),(R u62 Z2367 62),(R (R (R (R Z4751 u12 12) u20 20) u76 76) u84 84),(R (R Z6808 u28 28) u68 68)⟩,⟨(R u7 Z1149 7),(R (R (R u53 Z2740 53) u54 54) u61 61),(R (R Z5152 u20 20) u84 84),Z7095⟩,⟨(R u29 Z1566 29),(R u126 Z3197 126),Z6124,(R Z7589 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16901 ok16901)
