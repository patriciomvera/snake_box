import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s19959 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17046683720) (lf 155653) (lf 155653)) (node (lf 106114751766673) (lf 8781343810401557757964) (lf 106114751766673) (lf 106114751766673)) (lf 13134568226422340206660) (lf 1105944)) (node (node (lf 112710479093893) (lf 1130517865612050452) (lf 112710479093893) (lf 112710479093893)) (node (lf 869299194305118384) (lf 127555160834096) (lf 869299194305118384) (lf 869299194305118384)) (lf 110621361574202983892762670) (lf 139647037456490)) (node (node (lf 50029725442067) (lf 1130511270018580522) (lf 50029725442067) (lf 50029725442067)) (node (lf 981897982089117834) (lf 1044949475108126800) (lf 981897982089117834) (lf 981897982089117834)) (lf 3178765) (lf 774704900767809564)) (node (node (lf 88858040197222780681601030) (lf 1044919782924828680) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1531274456545771588) (lf 3195211) (lf 786472))) (node (node (node (lf 1335431) (lf 868436) (lf 1335431) (lf 1335431)) (node (lf 1396180759362191382) (lf 82473304375316) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 61029942616103) (lf 9328820264)) (node (node (lf 1302663) (lf 1130493676758532122) (lf 1302663) (lf 1302663)) (node (lf 14161600707) (lf 7010555471708161441828) (lf 14161600707) (lf 14161600707)) (lf 137454121795762) (lf 119852807553048)) (node (node (lf 86322065875085) (lf 138001998348358) (lf 86322065875085) (lf 86322065875085)) (lf 114912724033677) (lf 3522841) (lf 85767544700956)) (node (node (lf 57727649128485) (lf 765703198936973320) (lf 57727649128485) (lf 57727649128485)) (lf 12765570287955625000986) (lf 3318163) (lf 119858310889516))) (node (node (node (lf 11074183301) (lf 139653412798566) (lf 11074183301) (lf 11074183301)) (node (lf 12886417590) (lf 7231862348601457147924) (lf 12886417590) (lf 12886417590)) (lf 1071984270166999238) (lf 100064618414134)) (node (node (lf 1812127763) (lf 2056376) (lf 1812127763) (lf 1812127763)) (node (lf 1026932878448541828) (lf 909828290939273254) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2105581) (lf 1026926274868150296)) (node (node (lf 10671579287) (lf 1130517869235929162) (lf 10671579287) (lf 10671579287)) (lf 6375989323) (lf 3457325) (lf 10469769244)) (node (node (lf 11068532859376786292772) (lf 891809487940616200) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 6241820749) (lf 3285391) (lf 12214501430))) (node (node (node (lf 106507) (lf 1130494775330652172) (lf 106507) (lf 106507)) (node (lf 8523341855) (lf 93468823470106) (lf 8523341855) (lf 8523341855)) (lf 1941613) (lf 139646433132555)) (node (node (lf 85771907383428) (lf 1130517866685792292) (lf 85771907383428) (lf 85771907383428)) (node (lf 44535120437257) (lf 891813893100847152) (lf 44535120437257) (lf 44535120437257)) (lf 1153061709118423230) (lf 126450682986520)) (node (node (lf 12013887651) (lf 738671705165299720) (lf 12013887651) (lf 12013887651)) (lf 1712209) (lf 3277119) (lf 12885426216)) (node (node (lf 8707709976289488437388) (lf 1044943972181000200) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 17114587295) (lf 3359103) (lf 125357211287616)))) (node (node (node (node (lf 286731) (lf 9371927886321861476428) (lf 286731) (lf 286731)) (node (lf 12886352016) (lf 108861046964236) (lf 12886352016) (lf 12886352016)) (lf 13134568226422339960868) (lf 819740903416971292)) (node (node (lf 7527046286980976582794) (lf 1130493676490096662) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1153027620096901296) (lf 13960151120) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 16040902862) (lf 774704900767711256)) (node (node (lf 120407194837147) (lf 1130525563669954602) (lf 120407194837147) (lf 120407194837147)) (node (lf 44535388921869) (lf 8560199086184591867974) (lf 44535388921869) (lf 44535388921869)) (lf 3162383) (lf 85769020833820)) (node (node (lf 127005875298467) (lf 1507336) (lf 127005875298467) (lf 127005875298467)) (lf 1531274456545656852) (lf 3490125) (lf 17046683688))) (node (node (node (lf 1597579) (lf 1035947768177016922) (lf 1597579) (lf 1597579)) (node (lf 105015777091735) (lf 91269397528596) (lf 105015777091735) (lf 105015777091735)) (lf 61029808136231) (lf 126453166161960)) (node (node (lf 1187857) (lf 138001058578458) (lf 1187857) (lf 1187857)) (node (lf 46734412161093) (lf 882806693040783396) (lf 46734412161093) (lf 46734412161093)) (lf 2105577) (lf 327704)) (node (node (lf 990878240020267148) (lf 1130511271360757822) (lf 990878240020267148) (lf 990878240020267148)) (lf 8707854109071898132676) (lf 3391773) (lf 112160655638556)) (node (node (lf 1400875) (lf 882796790993436680) (lf 1400875) (lf 1400875)) (lf 9224371956933029675210) (lf 3514795) (lf 11543593004))) (node (node (node (lf 188423) (lf 2056200) (lf 188423) (lf 188423)) (node (lf 172627486654490) (lf 828755799856988180) (lf 172627486654490) (lf 172627486654490)) (lf 1071983720075411622) (lf 12214951990)) (node (node (lf 10403111059) (lf 16846028880) (lf 10403111059) (lf 10403111059)) (node (lf 98531217785703672605851654) (lf 7453376409769309945894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1941693) (lf 112155286896664)) (node (node (lf 14966579351) (lf 1130534362313244752) (lf 14966579351) (lf 14966579351)) (lf 7449862223) (lf 3424565) (lf 126454307012636)) (node (node (lf 95119232770189) (lf 108863999754248) (lf 95119232770189) (lf 95119232770189)) (lf 14832853149) (lf 3473779) (lf 100062672453686))) (node (node (node (lf 1155211) (lf 1130512367516958732) (lf 1155211) (lf 1155211)) (node (lf 140200551833759) (lf 6493992588950267789338) (lf 140200551833759) (lf 140200551833759)) (lf 7315693645) (lf 1144034160575987723)) (node (node (lf 85771907383428) (lf 1130500274633703462) (lf 85771907383428) (lf 85771907383428)) (node (lf 50033081294923) (lf 8560226095687728234544) (lf 50033081294923) (lf 50033081294923)) (lf 3187075) (lf 1026940568519524376)) (node (node (lf 6778331173) (lf 1044916484389896200) (lf 6778331173) (lf 6778331173)) (lf 14027440332) (lf 3440961) (lf 589864)) (node (node (lf 7449485359) (lf 999913472794427400) (lf 7449485359) (lf 7449485359)) (lf 1859683) (lf 3539327) (lf 13690830920)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144026463994724428) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2523172) (lf 7305658327697637818380) (lf 2523172) (lf 2523172)) (lf 128108474179749) (lf 85771235885084)) (node (node (lf 647199) (lf 138001058545686) (lf 647199) (lf 647199)) (node (lf 5033746499) (lf 127556637229126) (lf 5033746499) (lf 5033746499)) (lf 811091) (lf 1026906483658555416)) (node (node (lf 981870491076804746) (lf 1130507971886301232) (lf 981870491076804746) (lf 981870491076804746)) (lf 114912724082885) (lf 3293455) (lf 8412490002516081475612)) (node (node (lf 126456052375686) (lf 15570108424) (lf 126456052375686) (lf 126456052375686)) (lf 1827015) (lf 3424597) (lf 105564659515436))) (node (node (node (lf 7158066364012550996100) (lf 1144034160576118874) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617327796375) (lf 104463537258516) (lf 100617327796375) (lf 100617327796375)) (lf 128108608643239) (lf 139646432772107)) (node (node (lf 5435957257) (lf 1130514567479771162) (lf 5435957257) (lf 5435957257)) (node (lf 97926090784102505085681668) (lf 8781505953182282924068) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2089211) (lf 1026915279751708696)) (node (node (lf 990895282651824268) (lf 1130525565012131902) (lf 990895282651824268) (lf 990895282651824268)) (lf 8707854107422429315212) (lf 3178789) (lf 1035913683047972892)) (node (node (lf 11544125578) (lf 999890383049900040) (lf 11544125578) (lf 11544125578)) (lf 9224371956382669815962) (lf 3457381) (lf 864791190456238134))) (node (node (node (lf 1368199) (lf 16845832200) (lf 1368199) (lf 1368199)) (node (lf 12684992669) (lf 891813891221798932) (lf 12684992669) (lf 12684992669)) (lf 57731139051561) (lf 9060384840)) (node (node (lf 7748434236364146507923) (lf 1130494776941264932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1035941177349128326) (lf 8781559997477323096102) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 69826975227999) (lf 7114129432)) (node (node (lf 2886000675) (lf 9395339272) (lf 2886000675) (lf 2886000675)) (lf 16040730831) (lf 3359031) (lf 94563637493800)) (node (node (lf 103915728511117) (lf 127555697704968) (lf 103915728511117) (lf 103915728511117)) (lf 105785658228184424664121374) (lf 3219847) (lf 12885491776))) (node (node (node (lf 1155085) (lf 16845537300) (lf 1155085) (lf 1155085)) (node (lf 139650796011678) (lf 936849887898239002) (lf 139650796011678) (lf 139650796011678)) (lf 15906676909) (lf 15301640203)) (node (node (lf 10256524826167014998022) (lf 1130512369261789222) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 99740291233317385855918090) (lf 999906881764573252) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3318163) (lf 1144034160575987736)) (node (node (lf 125905692565637) (lf 909809593067159560) (lf 125905692565637) (lf 125905692565637)) (lf 1728595) (lf 3178821) (lf 125351037141032)) (node (node (lf 4228243495) (lf 6051198665889813790732) (lf 4228243495) (lf 4228243495)) (lf 6913024035) (lf 9328459800) (lf 119853881704520)))) (node (node (node (node (lf 1335429) (lf 786516) (lf 1335429) (lf 1335429)) (node (lf 1499191) (lf 828759097855049740) (lf 1499191) (lf 1499191)) (lf 1062975421309026468) (lf 105562444922920)) (node (node (lf 1302673) (lf 1130517865746268182) (lf 1302673) (lf 1302673)) (node (lf 13624713411) (lf 8560036937906308562980) (lf 13624713411) (lf 13624713411)) (lf 2056371) (lf 1144000075715018776)) (node (node (lf 1279072873654468628) (lf 1130517867491098672) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 130305886871749) (lf 3277079) (lf 9371765730346996776988)) (node (node (lf 26940786663433) (lf 101166075904008) (lf 26940786663433) (lf 26940786663433)) (lf 122059885166742) (lf 3539291) (lf 1026915279752036396))) (node (node (node (lf 4630585349) (lf 868448) (lf 4630585349) (lf 4630585349)) (node (lf 828762948696850582) (lf 130851816718356) (lf 828762948696850582) (lf 828762948696850582)) (lf 131407143526599) (lf 1035922481624170540)) (node (node (lf 14027202705) (lf 16845668388) (lf 14027202705) (lf 14027202705)) (node (lf 125358017388738) (lf 828759099599880230) (lf 125358017388738) (lf 125358017388738)) (lf 2105595) (lf 12214255640)) (node (node (lf 6375596059) (lf 1130514570432561222) (lf 6375596059) (lf 6375596059)) (lf 5436465223) (lf 3309863) (lf 981870487116922908)) (node (node (lf 26941055131685) (lf 855777391849848840) (lf 26941055131685) (lf 26941055131685)) (lf 6241869853) (lf 3359083) (lf 105565330604086))) (node (node (node (lf 79790579942186610048679940) (lf 138003608223752) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8523358271) (lf 12349259798) (lf 8523358271) (lf 8523358271)) (lf 61030076604459) (lf 13691347020)) (node (node (lf 46731190542357) (lf 1130507971080994852) (lf 46731190542357) (lf 46731190542357)) (node (lf 57729796874311) (lf 1071957877793341482) (lf 57729796874311) (lf 57729796874311)) (lf 1720444884563509310) (lf 13690830872)) (node (node (lf 15235063971) (lf 792710503452475400) (lf 15235063971) (lf 15235063971)) (lf 14966972615) (lf 3440955) (lf 1144008871808172072)) (node (node (lf 8707709976289488486564) (lf 1044942872669356040) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14967070879) (lf 3441021) (lf 1144019866924777536))) (node (node (node (lf 81000834017453136398098442) (lf 138001058529300) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 21475369008) (lf 96768163708966) (lf 21475369008) (lf 21475369008)) (lf 61030076833871) (lf 1144040757645852683)) (node (node (lf 819742003734659206) (lf 1130534359494672422) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8043708269824413548682) (lf 999907981276201030) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3514795) (lf 15435874328)) (node (node (lf 1026915284114751620) (lf 747682203089190920) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1728707) (lf 3260743) (lf 119853881704488)) (node (node (lf 35737416605737) (lf 6272586616372495335436) (lf 35737416605737) (lf 35737416605737)) (lf 15504007363) (lf 9328721944) (lf 15301640264))))) (node (node (node (node (node (lf 286725) (lf 112156629172300) (lf 286725) (lf 286725)) (node (lf 105564995944592) (lf 93467883945996) (lf 105564995944592) (lf 105564995944592)) (lf 13134568226422340206628) (lf 139647305891864)) (node (node (lf 112711552966797) (lf 1130534358286712852) (lf 112711552966797) (lf 112711552966797)) (node (lf 1153027620231151800) (lf 12752191550) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 140203773452495) (lf 139646433312779)) (node (node (lf 6107144219) (lf 1130512369530224682) (lf 6107144219) (lf 6107144219)) (node (lf 1679437) (lf 7674737355146901635140) (lf 1679437) (lf 1679437)) (lf 3244301) (lf 864776894657396764)) (node (node (lf 88859811084653856798556166) (lf 11006148616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1531274456545771540) (lf 3244363) (lf 15435874344))) (node (node (node (lf 1597575) (lf 17046683732) (lf 1597575) (lf 1597575)) (node (lf 105015777091763) (lf 84672327663636) (lf 105015777091763) (lf 105015777091763)) (lf 57731273252903) (lf 119856096297000)) (node (node (lf 1695879) (lf 1130494776270176282) (lf 1695879) (lf 1695879)) (node (lf 15235342531) (lf 7305703376888051138596) (lf 15235342531) (lf 15235342531)) (lf 8523800679) (lf 6442778648)) (node (node (lf 103914386186381) (lf 138002266783818) (lf 103914386186381) (lf 103914386186381)) (lf 121510062301325) (lf 3195163) (lf 10469572636)) (node (node (lf 57727112224777) (lf 792724797103849480) (lf 57727112224777) (lf 57727112224777)) (lf 12765561280206010400794) (lf 3408225) (lf 11543511084))) (node (node (node (lf 13221666949) (lf 17046683754) (lf 13221666949) (lf 13221666949)) (node (lf 4228210715) (lf 8560027921910960783380) (lf 4228210715) (lf 4228210715)) (lf 1071984270166999206) (lf 100064886947894)) (node (node (lf 10403094675) (lf 16845881406) (lf 10403094675) (lf 10403094675)) (node (lf 125358017388676) (lf 936849888703545382) (lf 125358017388676) (lf 125358017388676)) (lf 2105565) (lf 105560230330392)) (node (node (lf 12819095707) (lf 1130525565817438282) (lf 12819095707) (lf 12819095707)) (lf 7449731147) (lf 3178801) (lf 1144000075715575836)) (node (node (lf 11068532857727317475340) (lf 1044931877552914440) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 6241820701) (lf 3309935) (lf 1144014369366638646))) (node (node (node (lf 221195) (lf 1130496974353940492) (lf 221195) (lf 221195)) (node (lf 96114251527134608588390430) (lf 12349292570) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 7315742821) (lf 119856096428122)) (node (node (lf 85771907383428) (lf 1130525563267301412) (lf 85771907383428) (lf 85771907383428)) (node (lf 57729259970569) (lf 1044936280431722544) (lf 57729259970569) (lf 57729259970569)) (lf 2105599) (lf 7114227736)) (node (node (lf 15235113123) (lf 747678904554258440) (lf 15235113123) (lf 15235113123)) (lf 53331750395977) (lf 3309887) (lf 112155286896680)) (node (node (lf 3288719403) (lf 1071965570347876360) (lf 3288719403) (lf 3288719403)) (lf 1144036915530023070) (lf 3383707) (lf 126456722931776)))) (node (node (node (node (lf 286739) (lf 13690994764) (lf 286739) (lf 286739)) (node (lf 12282388643) (lf 111060070252556) (lf 12282388643) (lf 12282388643)) (lf 128108474425541) (lf 85771235688476)) (node (node (lf 253969) (lf 1130494776001740822) (lf 253969) (lf 253969)) (node (lf 1597507) (lf 108864805060676) (lf 1597507) (lf 1597507)) (lf 17047609550) (lf 864776894657298456)) (node (node (lf 120407060603027) (lf 1130531061228175402) (lf 120407060603027) (lf 120407060603027)) (node (lf 42336231399437) (lf 8781560015069509140550) (lf 42336231399437) (lf 42336231399437)) (lf 3211535) (lf 10469310492)) (node (node (lf 100066766635142) (lf 13153894408) (lf 100066766635142) (lf 100066766635142)) (lf 1827027) (lf 3178833) (lf 7084369473998944649260))) (node (node (node (lf 1335443) (lf 126458467762266) (lf 1335443) (lf 1335443)) (node (lf 101717107859607) (lf 93468420816916) (lf 101717107859607) (lf 101717107859607)) (lf 108203214782563847118798886) (lf 1105960)) (node (node (lf 1140957193) (lf 1130507970409906202) (lf 1140957193) (lf 1140957193)) (node (lf 55530505183301) (lf 891813892295540772) (lf 55530505183301) (lf 55530505183301)) (lf 2105529) (lf 139646432772120)) (node (node (lf 990895282651873428) (lf 1130512370872401982) (lf 990895282651873428) (lf 990895282651873428)) (lf 8117504253868195217548) (lf 3440925) (lf 981870486714220572)) (node (node (lf 7181017131) (lf 891803990382395400) (lf 7181017131) (lf 7181017131)) (lf 9224371956933029675162) (lf 3539297) (lf 1144008871808679980))) (node (node (node (lf 319495) (lf 137999715434504) (lf 319495) (lf 319495)) (node (lf 21072527386) (lf 8560054943508725055508) (lf 21072527386) (lf 21072527386)) (lf 1908841) (lf 1026926277485690944)) (node (node (lf 14161207443) (lf 16846143582) (lf 14161207443) (lf 14161207443)) (node (lf 12027736546106405347334) (lf 7674737338654227218470) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1810621) (lf 5637734424)) (node (node (lf 14966841503) (lf 1130534363252768862) (lf 14966841503) (lf 14966841503)) (lf 14027448523) (lf 3473717) (lf 10469851164)) (node (node (lf 103915460059277) (lf 111063023042568) (lf 103915460059277) (lf 103915460059277)) (lf 14832738461) (lf 3252619) (lf 12214599734))) (node (node (node (lf 1269899) (lf 1130517865075179532) (lf 1269899) (lf 1269899)) (node (lf 105565935550622) (lf 7305658335394219212826) (lf 105565935550622) (lf 105565935550622)) (lf 7315693613) (lf 1144034161448697946)) (node (node (lf 10470203524) (lf 138001058676774) (lf 10470203524) (lf 10470203524)) (node (lf 50032947060803) (lf 891820490707484740) (lf 50032947060803) (lf 50032947060803)) (lf 3195139) (lf 1035947767908483096)) (node (node (lf 6778363941) (lf 693636807732150280) (lf 6778363941) (lf 6778363941)) (lf 114912791199888) (lf 3506497) (lf 112155823800360)) (node (node (lf 3154468903) (lf 1044949469739221000) (lf 3154468903) (lf 3154468903)) (lf 7181475939) (lf 85763786211339) (lf 119852807913544)))) (node (node (node (node (lf 1106053) (lf 139651667968076) (lf 1106053) (lf 1106053)) (node (lf 2523156) (lf 828755799320117260) (lf 2523156) (lf 2523156)) (lf 130307497435301) (lf 10469212171)) (node (node (lf 81605370723245044590002182) (lf 1130507970141470742) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 5570650179) (lf 127557308317776) (lf 5570650179) (lf 5570650179)) (lf 203417570787410) (lf 1035913683047514136)) (node (node (lf 981871590588432522) (lf 1130511270421233712) (lf 981871590588432522) (lf 981871590588432522)) (lf 121510062301387) (lf 3326223) (lf 94568469331996)) (node (node (lf 26940786663461) (lf 747687700647411720) (lf 26940786663461) (lf 26940786663461)) (lf 1826967) (lf 3490133) (lf 9371810775139363586092))) (node (node (node (lf 872488965) (lf 139652607492186) (lf 872488965) (lf 872488965)) (node (lf 105015642742935) (lf 108861583835156) (lf 105015642742935) (lf 105015642742935)) (lf 131407277777095) (lf 139647305891880)) (node (node (lf 5436219409) (lf 1130517866014703642) (lf 5436219409) (lf 5436219409)) (node (lf 97926681079912863791333380) (lf 828755801064947750) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2056411) (lf 11543085080)) (node (node (lf 1302559) (lf 1130531062570352702) (lf 1302559) (lf 1302559)) (lf 8707854109071898083468) (lf 3162407) (lf 85769021194268)) (node (node (lf 94569476931722) (lf 1044926379994693640) (lf 94569476931722) (lf 94569476931722)) (lf 1810525) (lf 3539301) (lf 8412580088802280210486))) (node (node (node (lf 1630343) (lf 138001997414408) (lf 1630343) (lf 1630343)) (node (lf 105565801250972) (lf 936849887495585812) (lf 105565801250972) (lf 105565801250972)) (lf 15638257893) (lf 119856096297032)) (node (node (lf 1220629) (lf 1130496975964553252) (lf 1220629) (lf 1220629)) (node (lf 44535120453701) (lf 8560226090190170095654) (lf 44535120453701) (lf 44535120453701)) (lf 69826438225983) (lf 589848)) (node (node (lf 11208532131) (lf 738667307118723080) (lf 11208532131) (lf 11208532131)) (lf 13893198023) (lf 3408183) (lf 1035922479140667432)) (node (node (lf 103915460010125) (lf 891817184522125320) (lf 103915460010125) (lf 103915460010125)) (lf 12913288357382577569822) (lf 3375485) (lf 112163071557696))) (node (node (node (lf 80999653353768227677749252) (lf 1130494775867523092) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1581121) (lf 8560181047596826542106) (lf 1581121) (lf 1581121)) (lf 15906480301) (lf 1144039659006836836)) (node (node (lf 10256632915856673923078) (lf 1130514568285077542) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 99740291233317385788735498) (lf 1071964475802632260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3350935) (lf 786456)) (node (node (lf 94569074278532) (lf 999881586956746760) (lf 94569074278532) (lf 94569074278532)) (lf 6107603027) (lf 3162439) (lf 7114227752)) (node (node (lf 7449468967) (lf 6272559594774731063308) (lf 7449468967) (lf 7449468967)) (lf 15504023779) (lf 94567328481304) (lf 14630469704)))) (node (node (node (node (lf 1597573) (lf 139646433230932) (lf 1597573) (lf 1597573)) (node (lf 34638307581975) (lf 891813890684928012) (lf 34638307581975) (lf 34638307581975)) (lf 1062977070777794724) (lf 9060286504)) (node (node (lf 1695889) (lf 1130525562327777302) (lf 1695889) (lf 1695889)) (node (lf 14161584323) (lf 6494019616045590200356) (lf 14161584323) (lf 14161584323)) (lf 1859795) (lf 94560953106456)) (node (node (lf 1279072873654468620) (lf 1130525564072607792) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 112713566560397) (lf 3293463) (lf 864776895999770652)) (node (node (lf 57727649128487) (lf 855774093314916360) (lf 57727649128487) (lf 57727649128487)) (lf 1794139) (lf 3211615) (lf 11543412780))) (node (node (node (lf 10000375941) (lf 17046683744) (lf 10000375941) (lf 10000375941)) (node (lf 855785096552431766) (lf 6125057704176870785044) (lf 855785096552431766) (lf 855785096552431766)) (lf 131407143526567) (lf 11543085067)) (node (node (lf 114361021636748) (lf 16845684774) (lf 114361021636748) (lf 114361021636748)) (node (lf 112163408068740) (lf 7305703377987562766374) (lf 112163408068740) (lf 112163408068740)) (lf 2056429) (lf 1144014369366392856)) (node (node (lf 4228112407) (lf 1130517868967493702) (lf 4228112407) (lf 4228112407)) (lf 6376005711) (lf 3457321) (lf 119857237147676)) (node (node (lf 26941055131661) (lf 891806189405683720) (lf 26941055131661) (lf 26941055131661)) (lf 6510321749) (lf 3391851) (lf 12214403126))) (node (node (node (lf 79791760533807327459983364) (lf 1130488178260787212) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 69823350956087) (lf 6493992586751244533782) (lf 69823350956087) (lf 69823350956087)) (lf 13355938164705535475786) (lf 119852807913483)) (node (node (lf 5704458261) (lf 1130511269615927332) (lf 5704458261) (lf 5704458261)) (node (lf 44535120453641) (lf 8781541985277836836906) (lf 44535120453641) (lf 44535120453641)) (lf 140203773386943) (lf 119852807913496)) (node (node (lf 11476983971) (lf 855760899175186440) (lf 11476983971) (lf 11476983971)) (lf 16040714439) (lf 3506491) (lf 100062672109608)) (node (node (lf 8707655931444491223180) (lf 909835981346619400) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 140202699612367) (lf 3473789) (lf 119859653066816))) (node (node (node (lf 112710479126669) (lf 1130507970007253012) (lf 112710479126669) (lf 112710479126669)) (node (lf 106115691389105) (lf 12349390886) (lf 106115691389105) (lf 106115691389105)) (lf 69826438324303) (lf 1144040758518464614)) (node (node (lf 13745439023113) (lf 1130500274902138922) (lf 13745439023113) (lf 13745439023113)) (node (lf 927853687049044106) (lf 1044943977549987910) (lf 927853687049044106) (lf 927853687049044106)) (lf 3178761) (lf 868376)) (node (node (lf 125355869642884) (lf 101165404733448) (lf 125355869642884) (lf 125355869642884)) (lf 1728659) (lf 3293511) (lf 14630469672)) (node (node (lf 91880723694654925561987088) (lf 7010456379322219577356) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15504007331) (lf 9328820248) (lf 15435874376))))) (node (node (node (node (node (lf 548869) (lf 13690896460) (lf 548869) (lf 548869)) (node (lf 12886352044) (lf 12349177868) (lf 12886352044) (lf 12886352044)) (lf 13134550210374361710628) (lf 85771235426332)) (node (node (lf 6346382602072256233604) (lf 1130488178931875862) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1153027620231151792) (lf 13154844740) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 139654017630414) (lf 139647305891946)) (node (node (lf 6107160603) (lf 1130514568553513002) (lf 6107160603) (lf 6107160603)) (node (lf 51132727140427) (lf 8560181070686570725444) (lf 51132727140427) (lf 51132727140427)) (lf 3293453) (lf 85767544438812)) (node (node (lf 88859811120685952419553286) (lf 11140382728) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1531270608053633044) (lf 3260747) (lf 868392))) (node (node (node (lf 1204363) (lf 14630518874) (lf 1204363) (lf 1204363)) (node (lf 101717107957927) (lf 6125012668180596998164) (lf 101717107957927) (lf 101717107957927)) (lf 61029808365639) (lf 125353654517800)) (node (node (lf 1695903) (lf 1130496975293464602) (lf 1695903) (lf 1695903)) (node (lf 15235375299) (lf 7453277329477995986980) (lf 15235375299) (lf 15235375299)) (lf 8523800631) (lf 125351036780568)) (node (node (lf 121506572230797) (lf 138002669437008) (lf 121506572230797) (lf 121506572230797)) (lf 130306155323533) (lf 3277083) (lf 918820091528314908)) (node (node (lf 57727649128457) (lf 101166210138120) (lf 57727649128457) (lf 57727649128457)) (lf 122610245001371) (lf 3440993) (lf 125355869110316))) (node (node (node (lf 13221798021) (lf 137998104625160) (lf 13221798021) (lf 13221798021)) (node (lf 21072691242) (lf 6494001592850987663380) (lf 21072691242) (lf 21072691242)) (lf 1044962122311188646) (lf 981884783653765174)) (node (node (lf 12013707411) (lf 16845946950) (lf 12013707411) (lf 12013707411)) (node (lf 1630279) (lf 1044936279760633894) (lf 1630279) (lf 1630279)) (lf 2105533) (lf 12885426200)) (node (node (lf 14966579355) (lf 1130534361910591562) (lf 14966579355) (lf 14966579355)) (lf 6375989319) (lf 3375413) (lf 125354795368476)) (node (node (lf 97318390292645) (lf 104465953177608) (lf 97318390292645) (lf 97318390292645)) (lf 6241755165) (lf 3482023) (lf 981884781439172662))) (node (node (node (lf 352267) (lf 1130500272888872972) (lf 352267) (lf 352267)) (node (lf 140200686117047) (lf 104463939911706) (lf 140200686117047) (lf 140200686117047)) (lf 7315742797) (lf 14630871130)) (node (node (lf 10470203538) (lf 1130534359360454692) (lf 10470203538) (lf 10470203538)) (node (lf 57729796874249) (lf 1071957878195994672) (lf 57729796874249) (lf 57729796874249)) (lf 17249067201) (lf 688152)) (node (node (lf 1351717) (lf 101165002031112) (lf 1351717) (lf 1351717)) (lf 12396576851988690042896) (lf 3350935) (lf 5637734440)) (node (node (lf 3288719399) (lf 936859778536783880) (lf 3288719399) (lf 3288719399)) (lf 193520556818524) (lf 3408255) (lf 9371981922920320254016)))) (node (node (node (node (lf 548883) (lf 125358016593996) (lf 548883) (lf 548883)) (node (lf 12282388627) (lf 6493992581253686394892) (lf 12282388627) (lf 12282388627)) (lf 125909316706469) (lf 85767544340491)) (node (node (lf 253959) (lf 1130496975025029142) (lf 253959) (lf 253959)) (node (lf 4765294659) (lf 127556503011396) (lf 4765294659) (lf 4765294659)) (lf 139654017630414) (lf 85766739034136)) (node (node (lf 711654513434574986) (lf 1130534359763107882) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 59928551661581) (lf 8560226107782356140102) (lf 59928551661581) (lf 59928551661581)) (lf 3244303) (lf 1144000075715117084)) (node (node (lf 126455045701766) (lf 13288128520) (lf 126455045701766) (lf 126455045701766)) (lf 1728711) (lf 3375445) (lf 819749697295401004))) (node (node (node (lf 1597587) (lf 9371981937213971415130) (lf 1597587) (lf 1597587)) (node (lf 105015642841255) (lf 96766955749396) (lf 105015642841255) (lf 105015642841255)) (lf 131407277777123) (lf 327691)) (node (node (lf 5435957261) (lf 1130511268944838682) (lf 5435957261) (lf 5435957261)) (node (lf 55531042054213) (lf 936849888569327652) (lf 55531042054213) (lf 55531042054213)) (lf 1908921) (lf 864785690750451736)) (node (node (lf 990895282651873420) (lf 1130514569895690302) (lf 990895282651873420) (lf 990895282651873420)) (lf 8707800064226900869260) (lf 3490077) (lf 85768350105628)) (node (node (lf 7181033515) (lf 909818389160312840) (lf 7181033515) (lf 7181033515)) (lf 9224371956933029609626) (lf 3375461) (lf 864791189650931766))) (node (node (node (lf 581639) (lf 137999849668616) (lf 581639) (lf 581639)) (node (lf 12953559213) (lf 828759098391920660) (lf 12953559213) (lf 12953559213)) (lf 57731273498665) (lf 1035933476740448320)) (node (node (lf 12013756563) (lf 16846225512) (lf 12013756563) (lf 12013756563)) (node (lf 12027736546106338197510) (lf 8560181054193896308774) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1153058959399813308) (lf 119852807815192)) (node (node (lf 1335331) (lf 1130534363923857512) (lf 1335331) (lf 1335331)) (lf 14027448519) (lf 3506485) (lf 1144000075715657756)) (node (node (lf 103915728511141) (lf 114361557975048) (lf 103915728511141) (lf 103915728511141)) (lf 1826911) (lf 3449251) (lf 9371981917422762115126))) (node (node (node (lf 1400971) (lf 1130525561656688652) (lf 1400971) (lf 1400971)) (node (lf 139650863194294) (lf 882806692369694746) (lf 139650863194294) (lf 139650863194294)) (lf 7315497005) (lf 786443)) (node (node (lf 1237015) (lf 1130507971215212582) (lf 1237015) (lf 1237015)) (node (lf 99739700883462732043010058) (lf 909834889216999492) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3252619) (lf 119853881704472)) (node (node (lf 88255274378863047984037892) (lf 747680004065902600) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14027440272) (lf 3522881) (lf 1026932871938015272)) (node (node (lf 4228243499) (lf 1044957166320730120) (lf 4228243499) (lf 4228243499)) (lf 7181492323) (lf 85771235328024) (lf 688200)))) (node (node (node (node (lf 1138821) (lf 119853210615892) (lf 1138821) (lf 1138821)) (node (lf 20669825044) (lf 7010528436916257636364) (lf 20669825044) (lf 20669825044)) (lf 1062977070778040516) (lf 94567328481320)) (node (node (lf 1187979) (lf 1130512368188047382) (lf 1187979) (lf 1187979)) (node (lf 6644392003) (lf 6494001601647080685604) (lf 6644392003) (lf 6644392003)) (lf 2056419) (lf 85769020735512)) (node (node (lf 1286173) (lf 1130512369932877872) (lf 1286173) (lf 1286173)) (lf 130306155323595) (lf 3162391) (lf 7084369465202851627036)) (node (node (lf 22542605918217) (lf 765702099425329160) (lf 22542605918217) (lf 22542605918217)) (lf 1630359) (lf 3539285) (lf 11543314476))) (node (node (node (lf 1409359877) (lf 15301640288) (lf 1409359877) (lf 1409359877)) (node (lf 855785096552530086) (lf 111060607123476) (lf 855785096552530086) (lf 855785096552530086)) (lf 131407277777063) (lf 864785690750451723)) (node (node (lf 11879456909) (lf 1130525562596212762) (lf 11879456909) (lf 11879456909)) (node (lf 125907840311491) (lf 7305676356389798494246) (lf 125907840311491) (lf 125907840311491)) (lf 893021) (lf 864791188308672536)) (node (node (lf 2080595991) (lf 1130534361105285182) (lf 2080595991) (lf 2080595991)) (lf 1695823) (lf 3227943) (lf 10469670940)) (node (node (lf 11476942986) (lf 1071947978161569800) (lf 11476942986) (lf 11476942986)) (lf 6510321755) (lf 3424615) (lf 8486367065097252634678))) (node (node (node (lf 40134926016521) (lf 138002265882632) (lf 40134926016521) (lf 40134926016521)) (node (lf 1564735) (lf 8560181044298291658772) (lf 1564735) (lf 1564735)) (lf 15638249700) (lf 126453166161992)) (node (node (lf 5704425491) (lf 1130500274499485732) (lf 5704425491) (lf 5704425491)) (node (lf 57729259987013) (lf 828759099868315690) (lf 57729259987013) (lf 57729259987013)) (lf 1720444884563640414) (lf 112155823800344)) (node (node (lf 11476967587) (lf 747674506507681800) (lf 11476967587) (lf 11476967587)) (lf 14966972619) (lf 3359035) (lf 94565113888808)) (node (node (lf 130303739076749) (lf 891820483057057800) (lf 130303739076749) (lf 130303739076749)) (lf 14967070927) (lf 3391869) (lf 105559559405632))) (node (node (node (lf 81000833945388945089052676) (lf 1130496974890811412) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 175926223028272) (lf 91270471270436) (lf 175926223028272) (lf 175926223028272)) (lf 1957999) (lf 15436144742)) (node (node (lf 10256632915856606773254) (lf 1130517866820010022) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 120410416455883) (lf 909835988728627270) (lf 120410416455883) (lf 120410416455883)) (lf 3416479) (lf 125351439925272)) (node (node (lf 125355869642914) (lf 10334978056) (lf 125355869642914) (lf 125355869642914)) (lf 5704933395) (lf 3211591) (lf 688168)) (node (node (lf 7449600047) (lf 6493920523659648335884) (lf 7449600047) (lf 7449600047)) (lf 15369789635) (lf 100064886702104) (lf 1144034160575987784)))) (node (node (node (node (lf 1138823) (lf 15301640276) (lf 1138823) (lf 1138823)) (node (lf 65425170161703) (lf 1071957875780075532) (lf 65425170161703) (lf 65425170161703)) (lf 1892455) (lf 112159514787880)) (node (node (lf 1302667) (lf 1130534358420930582) (lf 1302667) (lf 1302667)) (node (lf 15235326147) (lf 828755800930730020) (lf 15235326147) (lf 15235326147)) (lf 1859763) (lf 4832165912)) (node (node (lf 10478164980977407000588) (lf 1130534360165761072) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 121510062301381) (lf 3408153) (lf 864776896805077020)) (node (node (lf 57727112241161) (lf 891802890870751240) (lf 57727112241161) (lf 57727112241161)) (lf 52232909905947) (lf 3244383) (lf 8486484153190006341676))) (node (node (node (lf 11074117765) (lf 15301689444) (lf 11074117765) (lf 11074117765)) (node (lf 855784546461073558) (lf 6493992585651732906004) (lf 855784546461073558) (lf 855784546461073558)) (lf 127008828350631) (lf 11543863340)) (node (node (lf 1204243) (lf 16845717546) (lf 1204243) (lf 1204243)) (node (lf 1026932878448541828) (lf 8560081975002093977638) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2056413) (lf 105557948629016)) (node (node (lf 6375596055) (lf 1130525565549002822) (lf 6375596055) (lf 6375596055)) (lf 7449747535) (lf 3195179) (lf 1035913683048071196)) (node (node (lf 24741897609229) (lf 101166881308680) (lf 24741897609229) (lf 24741897609229)) (lf 6510321741) (lf 3457387) (lf 112162400469046))) (node (node (node (lf 79791760605864921497911300) (lf 16845471756) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228309039) (lf 828752501456273430) (lf 4228309039) (lf 4228309039)) (lf 13355938164705535475754) (lf 688139)) (node (node (lf 5704491029) (lf 1130512369127571492) (lf 5704491029) (lf 5704491029)) (node (lf 57729259986953) (lf 855785096081817648) (lf 57729259986953) (lf 57729259986953)) (lf 1153061709118554334) (lf 6443139096)) (node (node (lf 12013854883) (lf 891789696731021320) (lf 12013854883) (lf 12013854883)) (lf 16040845519) (lf 3522875) (lf 1144014369366392872)) (node (node (lf 8707709976289488486540) (lf 936857579513495560) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 140202699612319) (lf 3506557) (lf 9371927879724791709760))) (node (node (node (lf 112711552868493) (lf 1130512368053829652) (lf 112711552868493) (lf 112711552868493)) (node (lf 106115557171377) (lf 114360350015526) (lf 106115557171377) (lf 106115557171377)) (lf 69826438291535) (lf 868363)) (node (node (lf 153933305774088) (lf 138001058709546) (lf 153933305774088) (lf 153933305774088)) (node (lf 981897982156300426) (lf 936859785516154954) (lf 981897982156300426) (lf 981897982156300426)) (lf 3227913) (lf 139646433312792)) (node (node (lf 1368103) (lf 891797393312530440) (lf 1368103) (lf 1368103)) (lf 14698569923) (lf 3342663) (lf 1144034160575987752)) (node (node (lf 11215841098488869093392) (lf 7453178237092054122508) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1035953273856082082) (lf 119852807421963) (lf 868424))))) (node (node (node (node (node (lf 548871) (lf 119860458373196) (lf 548871) (lf 548871)) (node (lf 11879678096) (lf 104463000387596) (lf 11879678096) (lf 11879678096)) (lf 13134568224772871192612) (lf 774704907143184412)) (node (node (lf 7527046280383705464964) (lf 16845553686) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1153027620231119024) (lf 13289062470) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 17047609574) (lf 17046683659)) (node (node (lf 85232590831888008332066826) (lf 1130517867088445482) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 59928820162635) (lf 8560226106682844512324) (lf 59928820162635) (lf 59928820162635)) (lf 3326221) (lf 1026906483658653724)) (node (node (lf 88859811120685952352403462) (lf 11811553288) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12544200348022960848916) (lf 3293515) (lf 139646433312808))) (node (node (node (lf 1335435) (lf 125358956118106) (lf 1335435) (lf 1335435)) (node (lf 105015777091751) (lf 90169885884436) (lf 105015777091751) (lf 105015777091751)) (lf 65428391780423) (lf 126450682626059)) (node (node (lf 927828394321723526) (lf 1130500273828397082) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1613893) (lf 8560081973902582349860) (lf 1613893) (lf 1613893)) (lf 7986798647) (lf 7113867288)) (node (node (lf 846763051944411276) (lf 138003608961118) (lf 846763051944411276) (lf 846763051944411276)) (lf 121509793800333) (lf 3375389) (lf 918820092333621276)) (node (node (lf 10920940892388331913224) (lf 855775192826560520) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 120410684874907) (lf 3490145) (lf 126455380754476))) (node (node (node (lf 73735) (lf 137998641561608) (lf 73735) (lf 73735)) (node (lf 21072691226) (lf 8560036929110215540756) (lf 21072691226) (lf 21072691226)) (lf 1071984270166769830) (lf 100064618692662)) (node (node (lf 14161191059) (lf 16845979722) (lf 14161191059) (lf 14161191059)) (node (lf 12027628456416746422278) (lf 1071957877524906022) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1941725) (lf 1144019866924613656)) (node (node (lf 12819095703) (lf 1130525566220091472) (lf 12819095703) (lf 12819095703)) (lf 7449731143) (lf 3391797) (lf 9371972895929856196636)) (node (node (lf 97318390292621) (lf 107764488110088) (lf 97318390292621) (lf 97318390292621)) (lf 14832853197) (lf 3359091) (lf 9371927874227233570870))) (node (node (node (lf 614411) (lf 1130507969470382092) (lf 614411) (lf 614411)) (node (lf 140200686117023) (lf 108861986488346) (lf 140200686117023) (lf 140200686117023)) (lf 7315742765) (lf 1144034161180262490)) (node (node (lf 10000416900) (lf 1130496976098770982) (lf 10000416900) (lf 10000416900)) (node (lf 1663051) (lf 7674737344151785357360) (lf 1663051) (lf 1663051)) (lf 2105537) (lf 139646433132568)) (node (node (lf 3020234789) (lf 891794094777597960) (lf 3020234789) (lf 3020234789)) (lf 12396644407632502292496) (lf 3408193) (lf 125351037042728)) (node (node (lf 4228259887) (lf 1044946171204288520) (lf 4228259887) (lf 4228259887)) (lf 193520556802128) (lf 3441023) (lf 12885770304)))) (node (node (node (node (lf 548899) (lf 126457528238156) (lf 548899) (lf 548899)) (node (lf 100067571941522) (lf 828752500785184780) (lf 100067571941522) (lf 100067571941522)) (lf 130307766132933) (lf 85771235786780)) (node (node (lf 385055) (lf 1130500273559961622) (lf 385055) (lf 385055)) (node (lf 5033730115) (lf 114362497499206) (lf 5033730115) (lf 5033730115)) (lf 139654017630414) (lf 85768349646872)) (node (node (lf 981871590655615114) (lf 138001058758704) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 100344827939109294114947084) (lf 8560289158177139441734) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3260687) (lf 774704903452196892)) (node (node (lf 1035927981061849222) (lf 13959299080) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1728663) (lf 3391829) (lf 9371765739143089799212))) (node (node (node (lf 1597603) (lf 14630600794) (lf 1597603) (lf 1597603)) (node (lf 105015642841239) (lf 12349243412) (lf 105015642841239) (lf 105015642841239)) (lf 128108608643271) (lf 1138728)) (node (node (lf 3288473609) (lf 1130512368456482842) (lf 3288473609) (lf 3288473609)) (node (lf 55531042086981) (lf 1044936279626416164) (lf 55531042086981) (lf 55531042086981)) (lf 17181769912) (lf 94563637493784)) (node (node (lf 8117414155484147122316) (lf 1130517868430622782) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8707854109071898132620) (lf 3522845) (lf 1026906483659014172)) (node (node (lf 90068884478223274941366282) (lf 936839987327189000) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 9224362949183415074970) (lf 3424613) (lf 8043645207327418089526))) (node (node (node (lf 1237127) (lf 138000118136840) (lf 1237127) (lf 1237127)) (node (lf 12953559197) (lf 882806691967041556) (lf 12953559197) (lf 12953559197)) (lf 57731273269289) (lf 12885426187)) (node (node (lf 14161240211) (lf 16846274670) (lf 14161240211) (lf 14161240211)) (node (lf 15503777987) (lf 8781541983078813581350) (lf 15503777987) (lf 15503777987)) (lf 2089087) (lf 125351037042712)) (node (node (lf 2617548835) (lf 675616911396012040) (lf 2617548835) (lf 2617548835)) (lf 14966989007) (lf 3522869) (lf 139648446742556)) (node (node (lf 97318390243469) (lf 122058139484168) (lf 97318390243469) (lf 97318390243469)) (lf 69825498701915) (lf 3187075) (lf 1144014369366818870))) (node (node (node (lf 1663115) (lf 1130534357749841932) (lf 1663115) (lf 1663115)) (node (lf 139650863194270) (lf 891813891624452122) (lf 139650863194270) (lf 139650863194270)) (lf 15906676941) (lf 1035953267949748324)) (node (node (lf 84022336846697872777953286) (lf 1130511269750145062) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 99740291179273090748661770) (lf 936856486981271620) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3260675) (lf 14630469656)) (node (node (lf 125905692565667) (lf 882787994900283400) (lf 125905692565667) (lf 125905692565667)) (lf 14027423888) (lf 3547567) (lf 13690830888)) (node (node (lf 7449468971) (lf 81373255860236) (lf 7449468971) (lf 7449468971)) (lf 6913024067) (lf 9060024344) (lf 1026940568519524424)))) (node (node (node (node (lf 1204357) (lf 14630469716) (lf 1204357) (lf 1204357)) (node (lf 20669825044) (lf 7453250294686092181516) (lf 20669825044) (lf 20669825044)) (lf 1062977070778040484) (lf 105557411561483)) (node (node (lf 1187975) (lf 1130514567211335702) (lf 1187975) (lf 1187975)) (node (lf 13356277955) (lf 828753601907441700) (lf 13356277955) (lf 13356277955)) (lf 2056403) (lf 10469212184)) (node (node (lf 15944730714125) (lf 1130514568956166192) (lf 15944730714125) (lf 15944730714125)) (lf 114912724082829) (lf 3227927) (lf 819740900531290140)) (node (node (lf 57727112241189) (lf 792723697592205320) (lf 57727112241189) (lf 57727112241189)) (lf 14966907031) (lf 3359067) (lf 112161729380396))) (node (node (node (lf 2483101701) (lf 15435874400) (lf 2483101701) (lf 2483101701)) (node (lf 855785096552530070) (lf 127553281785876) (lf 855785096552530070) (lf 855785096552530070)) (lf 128108608413863) (lf 94567328710700)) (node (node (lf 14026940557) (lf 1130534358689366042) (lf 14026940557) (lf 14026940557)) (node (lf 125907840311429) (lf 8781415882289246978086) (lf 125907840311429) (lf 125907840311429)) (lf 25502253148) (lf 100062672109592)) (node (node (lf 4228112411) (lf 1130534361507938372) (lf 4228112411) (lf 4228112411)) (lf 5436465227) (lf 3260711) (lf 1144000075715477532)) (node (node (lf 1417261) (lf 792726996127137800) (lf 1417261) (lf 1417261)) (lf 6241869909) (lf 3457383) (lf 864791191127326774))) (node (node (node (lf 40134926082057) (lf 138002668584968) (lf 40134926082057) (lf 40134926082057)) (node (lf 4362592311) (lf 8560226080294565445652) (lf 4362592311) (lf 4362592311)) (lf 61030211084331) (lf 13690830859)) (node (node (lf 1946361877) (lf 138001058660388) (lf 1946361877) (lf 1946361877)) (node (lf 40136939708425) (lf 891813892698193962) (lf 40136939708425) (lf 40136939708425)) (lf 1720444884563640382) (lf 1026932871938015256)) (node (node (lf 12013838499) (lf 765688905285599240) (lf 12013838499) (lf 12013838499)) (lf 16040714443) (lf 3391803) (lf 11543085096)) (node (node (lf 6936768500368374268044) (lf 936856480001851400) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 17114587355) (lf 3416479) (lf 12885590080))) (node (node (node (lf 81000834017446539126980612) (lf 1130500273425743892) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 21475369022) (lf 127554355527716) (lf 21475369022) (lf 21475369022)) (lf 69826438324327) (lf 15436177510)) (node (node (lf 12282159251) (lf 1130525563401519142) (lf 12282159251) (lf 12282159251)) (node (lf 120410282221763) (lf 936857586492899398) (lf 120410282221763) (lf 120410282221763)) (lf 3449251) (lf 15301640216)) (node (node (lf 125355399856260) (lf 738675003700232200) (lf 125355399856260) (lf 125355399856260)) (lf 1794259) (lf 3227975) (lf 1035947767908483112)) (node (node (lf 1450033) (lf 84671790792716) (lf 1450033) (lf 1450033)) (lf 15369789603) (lf 9060286488) (lf 786504)))) (node (node (node (node (lf 1204359) (lf 15435874388) (lf 1204359) (lf 1204359)) (node (lf 1396180759832092710) (lf 5682272796012252938260) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 61029942616135) (lf 9060384808)) (node (node (lf 1695883) (lf 16845586458) (lf 1695883) (lf 1695883)) (node (lf 13624729795) (lf 828759099465662500) (lf 13624729795) (lf 13624729795)) (lf 1728691) (lf 5637472280)) (node (node (lf 1279072873654419468) (lf 138001461477438) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 130306155323589) (lf 3490073) (lf 105563585773596)) (node (node (lf 26940786647049) (lf 1044925280483049480) (lf 26940786647049) (lf 26940786647049)) (lf 52232909840411) (lf 3277151) (lf 981879283881033772))) (node (node (node (lf 13221601413) (lf 139653278580836) (lf 13221601413) (lf 13221601413)) (node (lf 12953526455) (lf 828752501322055700) (lf 12953526455) (lf 12953526455)) (lf 131407143297191) (lf 1144008871808172043)) (node (node (lf 1812111379) (lf 16845766704) (lf 1812111379) (lf 1812111379)) (node (lf 125357547602052) (lf 891813892429758502) (lf 125357547602052) (lf 125357547602052)) (lf 2056381) (lf 105558753935384)) (node (node (lf 6375858207) (lf 1130534361642156102) (lf 6375858207) (lf 6375858207)) (lf 5302214727) (lf 3309867) (lf 85769021292572)) (node (node (lf 26941055082509) (lf 855780690384781320) (lf 26941055082509) (lf 26941055082509)) (lf 6510321693) (lf 3211631) (lf 100062001266742))) (node (node (node (lf 1138699) (lf 1130493675819008012) (lf 1138699) (lf 1138699)) (node (lf 8523341879) (lf 8560181045397803286550) (lf 8523341879) (lf 8523341879)) (lf 13355929156955920744490) (lf 1138772)) (node (node (lf 5704425477) (lf 1130514568150859812) (lf 5704425477) (lf 5704425477)) (node (lf 57729796874309) (lf 882806693846089776) (lf 57729796874309) (lf 57729796874309)) (lf 1153061709118554302) (lf 125351037141016)) (node (node (lf 15235080355) (lf 9932275720) (lf 15235080355) (lf 15235080355)) (lf 8781650092566125297862) (lf 3244351) (lf 105558753935400)) (node (node (lf 8707709974640019669132) (lf 999907975236206600) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 17114587343) (lf 3539325) (lf 12885688384))) (node (node (node (lf 95118293049477) (lf 1130514567077117972) (lf 95118293049477) (lf 95118293049477)) (node (lf 141300197695665) (lf 127554489745446) (lf 141300197695665) (lf 141300197695665)) (lf 13503584176538181550126) (lf 1138794)) (node (node (lf 1269787) (lf 1130507971483648042) (lf 1269787) (lf 1269787)) (node (lf 981896882577490058) (lf 999913478834339920) (lf 981896882577490058) (lf 981896882577490058)) (lf 3293449) (lf 17046683672)) (node (node (lf 56628540153895) (lf 936833390257324040) (lf 56628540153895) (lf 56628540153895)) (lf 14698569875) (lf 3162443) (lf 7114326056)) (node (node (lf 11215908654132681310224) (lf 8191048000041778364428) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 1876069) (lf 119856096296984) (lf 139646433312840))))))
set_option maxRecDepth 524288 in
private def p19959 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12cc019803510ce21ec090c0c3024204425e8c0fb10e12f3e2588bcd86a2122a5e5c8a508b222c25e4c4b1178f0d742454bc586a2029a5e1c1e303ca239a252c0491212129409e80f4978310fc1cc4bbf833e23425dec4b109152eee0618b689773054c0b94b5f809e051c5af4bb78962121a5cecb9d110d22262248b2f10a911f6444804b0a1e14dc049847d030d13b62598905165e240a274c04b03d2024c28684ed0a6a14242748543176d2dde03681b1036a06dc0a68b76976f12c45ac821904da09cc0ff4ba189660bf45d08303006601d25dac1510852061a0c2c04b16b20614214890291af235c5ac4bb38182215a5d8c88d10ea213c5d7c0fb01dd2eb62588bac89fb172c27e4bad828e08a41384bab810e22ea5d4c04901e12e9e22c88f2974b12cc1a1834711e62cbc47848578092215a5d1c21102be091a2aac5e30aa92e86259806f165e0bf4434831712752e7e0578848973b04d444f4b9b91e610a449c4b5396a607f25ccc21916b12d9625988a3116210a459788ae9627124c25b8b130b8d16b6201849316ca16b2042c03d01092e5e0a38397121204e4033804b165a024c057884e965b012c258850d09da14d40c2821904e1235e46b853490ab23cc42a8b89015e2cb25cac5090b9e14025c9c4b31056040c3a44b61806613c402e818309f6003c274857305911e1e1a58b608a270d0c1a3893889e715f404984f30a2513c6299853909d213c427d857b0f0d2e46276850d01251d563aa81e909661d6c4528903109e0d1c4158105171f024c284850d09d213b427d85770f0f1e1c02e4b8d8b9615da5c5c14d03692e260a88182970f10a45c24b6180d212cc5b04b8585220b325c1c02b03692e06025818116b205340da88fa96ff245c597891482f701ac0bd4b51965e24f2595c51701dd129605e80c116d22292043c8cf010e1294460475980b2000407744a596e62d8c02884b30962089c138818b013a02940a58143005e054c18088bf117a231c3ac81b90376217a043c051010e054c25288c0921f236c04948919122024a46dc51711af172c28648918a1e222659380ee90af024c28684ed0a2e03d23cfc1350272226a3c3c00505911d6e031806511491d5605980af10ad021e25f84b90962021c5954553914e04d4447421f914a04d44464087810e014445c821f0316089c2a9421f843e22fa292cb5109f5087e467806916fa021c10f8143028e052c09980a5097e12ec0ec8051037212942928069096602cc3ac88c916c2231a292c1ef00ca14942a184e90a12224449380490692024a292c1ef03f91296113818a843f01440c5822711f9021e25f84bb00d22df40ec88cf09660064017821f0eaa026405281330296021c04283010606045445e802b16d212fc25d8b7d03b2019425288b90eb6229c48d891701820d241cf845905e21494083475b833e06e442a8759896611643cf889f073e232a3aac4b104e2089c46b8553921e067c42844a5897e12ec5be81d909621294138822704662242252c02b16d200bc25980a50296051c180888f1112221444b889b037211641cf879e843f12fc25d806916fa0764467821f044e06242528785035623f227ac8db10960b5c46e44a589621d543ac84770ea5087e017806916fa05f425984b104aa09c4052814b060212fc25d81d9117a231c22c875b096612c422c87550ef21e1c252821f0aa613d42ab8247073e238c0dc891a96fb056c0da4b7b896209ec113826c96f3086413981fa96ef079402584b101262d54286827309da09b429a821903012cae138826f044e0a220fdc1fb165606025bac5cf0a652dce25f84bb03ba078449bc06d02aa06d2146c4b309622cbc18d8317127e24dc4a4828d05a62dcc4a5835507c52dce19c804d02721616049850d09da15dc16345258a4a17042c24b7189662dbe035810e96971264027805104722d2a5b6c09316d71434276851701e12da60a18b408a2b03bc02c85150b9e13ea5b3c22704e12d962f185c696c701b40d84b61862e0bf22f2cb2f073116ee2f285d70b752d7e11480f896bb02d41034b578a72024c278851082f712cc5ab417582ea00640bd4b5b80d62d5a046c08f011a2d660a8818096af03240894b5583f62d4e049854316a3173c2844b4f89660d141a08b4d927e2cbc4a24b4b896202841384b4980a22d1e0a9818a968b01440a9818c9687006c01781728ba7174c25b4b4189662cfe035811296770294137415f967615520aec15d02be12821b7c24f07960dba59ec1030231151e2eb854689b3129426c45518bc615422a4c58f0bae168a27bc54904ee13dc2b44b3b8bc6151259cc21302b312dc0ac85488b2305fc10f452b8a5617342c844df8962137a28fc0fd09f313e428f45978bc6165a1fec3fd09412cde2958b358b9a15221fec02b005a0ff21b7c07b02590da61b4809b06dd2cce27184ae9663005c01682ba963f0a7c58f4b2f80de0d4c14f8300965b07f4595c5330b9e150a594c4b109ca09342664b278b821462592c05306a610be168842f09412c8e04f80a30061176620485af896e16bc0acc5cd0bb1055e0ab815909412c861a7836c963f01bc1a982f8963301bc14c8b18963b0d3458dc053052e0b4258cc31106960be258bc4b704ea17542eb8566962b0f2c12884cc9627178c2e945e18bc61782588c4670f09) (ReplayFast.packedGroup 6 0x714017814d10b6228403081950a2a107421482d1115d213e1a487af01ea051c099804700c6024c286850f0b9617042bb859f10221ffc46188c709a60e7c1e9484b896612c447f890509a60e7c41647ff814a027402384b305ce0c04017828b053206d448088e70ffe13b2408c0f5028e1f1a3ffc4290ac11f1e12188c28f5f03d40a38001015e02ac44f88c30f1b22fc42e81c70deb090c45e451596ae060a07ac0f5110d052607a8149110d03d645d80f50a29098e2598343068e098a07ac1f104361bd407a875d8002227a37ac001113e06540cc88bf0da3090c42545158a2a230a341c45911fd146e0f98047015e024c28485cf0a8607fa28ac51b119622ec000889f0d061454000889f00c604cc05284b1118209ec45f80af102222fc1a48b7709d222f2341c099033223043c688be8a37052c461451591760294258826d043203d40f9881081eb011c06081330a2a14e42d0851b01e9120612b84808bcb12cc25887af04be1f720e7c047032a00dc02c4153814a2ef2090c391125503ce48681c511c900060e788bb028a05ec05284b10dfa213c07987ff000103ce259849700ca019c2f2890480031bf445e814302f604cc04e804709661b4400086f51186048443881ed0066030c04981110a1204542e7850102a601ca000c6d10eba1a0c0a18133008e03cc0008bd301de07b448740f38da21d74341814302660294050809d008e12cc0798111005600b405e830101de14642e0850f0af2024c0f681ef031a24b449a841d087e2e1449546d181561f1a12ec1ed03c62442079c145028605ec09980a5008e12c424b86d10f8e03cc04981ed03de097449a40f38eba1a0c099804701e61432090c85d024221c23e3c0ff021e029425880b1119221743c387c7118d1b4608a885902a706dc0de88b902a61b440b9485981561d743418133008e01cc28180f38b96145c079484f828a232a426c43f091d1d760e7875d11752116019803510c2048443947ff8692122c5a7475d8dfa1d7445e47cf83ea24323aec0ff021e0294258875d0f8f1164408475d84320294050809d0966062c0178301118d1d6622c88bc8ac30b5c1644505883a06320e7c17b110e073c282855f973e22fa282c1cf0a0a066445f45058f9e05140bd8133014a027402384b30ffe07c400586f510e2232c09080c310ba044403081150a2a14e42d085048a2b02745ac818109ff2e2c45e400b808e13fc2d085390302002c0018514839f05140e788ca89ff011c27f851b0eb114de1a48b4e839f073c3ff87cf02f6050c24c817d047a12c43ae80a5096221120e7c099039e0822240c4b3096209643e34263918e2cbc46241cf832a12043e781450266029404e8047096209cc3ff81f10a6e073c46988e3038e06d442f814d091601842af88e509a6098a0e7c145038a24240e28133014a026425882070916073c48688630692134c030809304c6143c2e08560909722f40e288b88903026405588b90902217229bc1f10f9e03fc08781450266029402384b10a6e17042b082631196211626988118916233a3ffc14311851f3e34181430436230a29bc1eb02a20194258850f0a6e024c0c3841d08f2123c5a7894a8f9312c45eb453f8b4214fa2b1c8d5126e23ea2afc4b10abe158c2e585a10a6a14440c38093083a0d242468b4e838b05540e247c5848624323d5c15503b91e3613d8208838f01a40e381b08dfb01b45be41c580da07140d946f581f6221a371c4b10c8d1b4603584bf097a12cc00b8041007a04c4088456584b209d2282c5110a0a024c19d8341068a2e84463425d9782123a087c25d0aca08fc08745578bae155a341c17b110d13d65a080c302f61a0a087c565113e05ec035825d097e12f4259849909720a2411b8bbb0286043c5f0813109ea1a0e5e8888689eb02d424c889f02f6097411b8b4b04721e145b4802b031a00b400b806b0966050c08784b9095e114c21b86d10dea081c0b48083057a13d22b2c89f02f6097424c84b10aca08dc323c14304dd159644f87850aca191c36186b704ea067c34146b78ace175c2ab82468acb15940bd806b096622fc44380fb10e2030c0898685813208222b2c1a5095a2332283c5650a0d191e2588646810b01a405a81cf01091a0e25886fd0d861a0612c8ba28c8f1bf412c86c28b7f16fc06b80db0e6516fe37180dd0d2914ee16b88ac8903073c10342e98a96171429d425d8d022f8c3238785097e12f425984b10d6e097412f88310d0a1a0c44f817b110e086c45d819116fa2d1c0c5841d117a22e4015802f029a059c08881130f5606bc09880a5010614f4180848b1022174446388cf05d216fc24045258126149402d46b78d02227c438817b110e212407d86b68d032f8c3238785096612c444f806b02f604840618b41028a2f94443878d00ae232c34084b104be1ffa3c6c4bf097621143e2821b109a2d1c5be884b109e077c0de878c8f8b216425984b10d031f3c3e283cf0f91191e258868104be191a5f2c4b10d6e097c37e4be38962230c13888c30286227a5f0c06b0966044c08784bf097a00ac00b80c302e6073c0984bdf915605ec4494bdd82f622a22c7c5d70b1d1e36258878c97b709ec454478d8f56097c3c64485971210742424bd980d606c25ebc14304e12f560a681b282f705040bd412180d612cc0904bd380d6)) (q (ReplayFast.packedGroup 6 0x2ac058875d094a021a282c07917422e7c1b38243119e07bc03785370272018c02384b30126142428685cf0b9614042c5857711ca021c4888b8505fe24bc282875c89d306ec27448e5974214dc031813900f22e7c1b38243119e07bc02380930a1a172c2bb85090b9e162c00080f511ca12cc59788c505ff01bc02382fe91cb24bc5bd892490cb024c28485cf0b1614342e5857700de0bfe25982db06ca0c0c163828b05fd14160dd834b09d32d445f14367973e00041b3839d815e02c41ce84a581ea23221b3c0791742129446781ef09662e7c597806f0a6e04e40318047012614342e5853506ce13a4432850516320d2c180828b0b9223ba432c53700c604e446781ef008e024c28685cb0aee21942148bba90cb2eac47644e9919e24ac47884e912290d9e5d0853700c604e403c84a5119e07bc02380930a1a172c29a84b3173e2cbc00080f506ce21922e4c42911750d9e031813903de011c04985c906cd21be495826f04f62482432c505127517262e488c486cf000425888ed06ce09ba2e4c50d0b9615dc2148bb281eb01bc25980f48a0b07bc0008047096223d44978151085209c410c8186894b090c03c4427853202d419940f5869602e45d1830080f312cc5cf8b2f000212c424b807901ea1bf447f828d84e208cc1cc40f5884e2e844678b9f000212c407a828d069207a40f9826f11d20d9e13d88ea851b12cc03781b5005e0bfc1818301069605540d881b7165e125422485370272018c02380930a12173c280858b17c6239418d8083051a0f3c5c9836711ea10a449d442780f22e7c5d085370272018c023890d11ce23fc0f980f51722109628b8001096209c410c84a5111a2eb447e439d90ca1e1c48c428d897a12ec1998083020612c43a74079973e01bc5d085370272018c02384b301ea01e402886fd16d21f3c049828d16320d2c480850506010a361ce839f0dfa241c16d853700c604e402387cf012614342e585770a12173c2c5890d09a612c45d98425084e124c2e485c50b7a210c1b2846508bd03d60378001015202bc05580b101ea06d401080a7069624640e3886a80f32e8412a834909662e7c597806f0a6e04e40318047012614242e78501051a134c43781b1036a00bc0aa830105fe0d2c081807897c700cc03b4079860606dc02380930a12173c28084b100f22394041874e91cb21ac430886910be0b6c214819510e121be5d0853700c604e412a8349008e024c28685cb0aee14242e7850109662e7c0378b6911ce10a40818bb3120e03d41a5803316a201d2146c06f00c60004259890d036206d40db802f02aa0bfc4728303051a00dc03b886e97c3026c10444e9833213a2491c04716b20664491827b122d2f4619b804705222f425ebc04717a30b6c1644bc196b2244c278492784f6249a489c41d090d219605780ab10c923be02385770a6a0b2416b88ef122605440cc81828143028404947c780da06d401084bf097601b40d881b5014e05543e34bbb86762ece02382db05952e865d088ca9747008c0534ba196562e7e1cf88c696570d5c5de47c7816e078227ec06d036a00bc25983570601028628684fd00b9000625880a50002028405580b10f8e216c459878709162caa3aec931125e219c1cf875c81eb24244318907073e1e1c48240a181ea000405284b301421f1c4578b2f109a2caa427cb7b11f91f1e07a884f0dfa054c3e388bc926b2e7c0f681ef1256213449a4b9f8dfa23fc481884d0f9d2e3e48182431255098e13188ce96af1f3c5ab4b4d89662d325c2c4b3125624c4597839f12592da6276839f12112d5e47f81ef12692d3e46781ef1179234e1808505053224a2050c0a1109e03d40a9cb7b1181028605088c28267134c1e940a181ea054c00086fd0eb6234c09980470f9e024c5a788d302a603d400080a5014202742598b2b0602141414c88ac96a30c0c17e46f58dfa1bd25a7c24301ea1bf445e4b4781f603c2595c0f50dfa000449bc10f179622da179c45905e51f3e0f687ce921f0f34471c2c5092e0e62282c50d0b9615dc145802f008e0b5c28282c891ab08640c548d382a60d1c46748cd96f6249a426c4b11099213e05284b10916213a45cc1a505ba21c60238b8e90b313cc165484f800203d404386fd109e230a29dc28b053214ec163484f8dea227a408cbb311191ffe59789428fbb172c59545138a2624fc19f89448f5f1424049475d8f0e24b227fc25d03ce23fa07ac0a50962122c07a41498eb622940a8851481eb03d40a3814906930d240f981f511d90d2647c81f11269052646787af01ea051c0a48001069223dc49888b509fe158612189088a372d444a144ff800222d40318133014a028404e8047096606d4017814d02aa0c044718943032a0d0c28a841d08520b4449e43498f5e03d4099804706921584408875d00c6024c28685cb0aee1ffc45d84ff0a3606640ca856289ff027427f451b869204cc0238063012614342e585350a12173c2a184b9097e051c142818104321f74269851b118e0e7c24047dd813a23fc48881b1036e07f228dc063069212cc25887dd0a360e7c48b48118002204444f456186921ebc0008133014a027402384b3109e043c45188590eb622945e5809308b22cbc180850d16ca22bc14582990b9622b42bb856090b3000409980a50142027402381b5038e) (ReplayFast.packedGroup 6 0x2cbc4968bbd0692233c04985090a1614342e785d10b9613ec29185810a2e2024145800d001e0214168841d072a1454449805701e10cee259833b066e146a1e8c85d0a0e01e45de834917c622ec2598b2f00c604dc02380930da21bc4121850f0b82167c28585d10b0204dc03c806307a203ca378c05300c604dc02380930a1a172c29a8079096612c4145800f05a210740c3851504be015c37846d18da2090c2598b2f0a1617442c0807900c612c40798bc910d91b4628485cf09f6011c002805d032a1b425f1c4b3096224f449f8bc989a620ca5ddc047012614242e784fb00ba000c28a485d8a0e01e40318047096612c404f833510ba24c44958139165e0d6c4968349119e024c284850b0b9e1744280853d0b022024002800f05260a545dd88ff08b220c40d782f109a211b41828b129777071c0d88867036e0c2403b480985e60bb447f8309038e219a042c4b3165e24b403c8063008e12f425d828b000a0034147805d020e24a40ce8195022a24cc46c8411008a021419782bc87a30d8425e84b3096212ec43684d307a20d8c176880909da071c197486d9286242417681c7061221b242ec507008e01e442e833500c604dc1a4809311ba21a428785c10b3e2eec09b83350eba04cc1ca889a977704dc19a8b9b91ee04cc47c48dd848603ca434c079096612c449e88f1127e134c1218903038a23740ca877c90bb04dc19a809f00c60d5c1ad893911e207c404985090a16173c2e885010b021e3417680050486216648181c7036221a40db80768f1b0c2443481c70486240a3aac047000a090c02e8903032a071446e450780c6011c19c82db0a0e2ef41a4878d126204e43aa478d8a0e2ef41a482db0672018c02381370eab024c28685cb0aee15f616282c705960a2c148885f17362512283c2db0672018c0238507126223b409c857d119e0d2421488588afb0ce403c8063008e12c41ab892d052215f42e4c91317a115f62ba85770ba2172c2c0850d05da024c18481eb10ce071c47f45078672018c02381370a0e0d24049850d0b9615dc16d8339008e0b2c12185c901e5141e1ab8137013e0b6c19c8063008e040404981ed03e2231c4738291038e06c41638861036e15f4184850717c50406023850d0b9615dc16380a98522231a03cc001096201e43c68101015202bc05580b1118622fc42e826f00d2232413d834f0ea92d2e5de88ce8f07125425888f10f062452080c079096612c4000810107c5249607f84b1173a230c477c23304e121be258800107c5217e259884f80de0c023aacb4b014d04063c68079092a12c41ac835d119e04044958755122a021c4788783889206643c1878508ee1e223aac00109621e3403c835910de04063c6807906ba233c1ac834f092a040449787551232021c47a8449085206643c14755800212c43c68079069e0404497826f04f624921b3c2db008e0d9a080c07906aa231c19a806300f20d74467810103de011c0828503812614342e5857705b60d9e14882c6820301e41ae878d02020d9c37e808711fd0d9e03c835d069e040416d88cf06aa0d6419a809f01fe12542248503036206dc08281f300c6011c1b3891711e606645a941f383d207cc4744503808e23ec473819908521d52080c78d02021bf442788fe82031e3419a8063000212c4082810310be140c08081c711fe09bc13d88fc820301e41ae88cf06aa0cd4431810110c1217e03c835d119e0d5419a890511e604060f981008a0700cc148830900ea140c2e5857711dd1e3642f80af01561e325d6c34f06b224ea5d1c051014d2e8645e81c710b921ae43581c7120d2e7e3ae839311291d7609b80630eb92e4e1ac835d127d217e121885e9723026c1034927869e0d744a448ef808e249a42fc07910be0d545c2485f80f22f2442f83910a25217e47781f5026e01e40318047012614342e5857710be1bf44828b69170f0e444814b698dfa011c1488b69170b00045bdc4b309620f8a5b4c34f120e249e16d82c690bf23bc0fa813700f22394080885f00f204dc031892716330e44478492783ea011c049806d036206dc1c885090b9e150c0fa891503fb06640fe485f83ea018c09b8047012614342e585350aee0b141b388f31736245c0cc8183001e0b321b3c063008e024c14882eb017f01b428585d109d6018c02381b5003200ac0a6815511a200dc00880bf01ce21ca175c291008e024c28685cb0aee0d9a080c06d00c6011c0498079038a071c0d881b5036e053408083911272142c2e884eb0a12173c2808063008e2374434803705d5040603180470126142c2e884eb0a12173c280885f006e2404479886105220402480c0470852065428a485f8a16174427585090b9e1404031804711be217c14880330203040403948e583ea018c09b8047012614342e58577120a239c4808903072e2392480c047170d23be03c8bc9119d03ce28685cb0a6a24340368b7d11f209541a48001008e03cc0ca814f036a0604010802b0432086c07c889c91d7079c0f888e891cb1d7444648cd808e23c4481891500da06d40cc814d03051d7606085058436215a252c94b0a0a07bc1a38063008e054425284290a2a066448d450591ee2334043407980f2232a252c0010962249c137436788520b32175cbe300e60bac080c101002101e65d08001173e01e41b382430a0a))) (q (q (ReplayFast.packedGroup 6 0x248c479412180c6011c28140f3896202841ab809f05b600cc031804701e606d40aa81210672079447988d1006e067c02e84fb0b9e15cc2e443398066011c47489170ac60a4401b819500ba054e27d85cf0ae60b1a090c09f05b60004258826f04e603cc0d881b706ae011c049850d0b9615dc29a8121176e2d5420e819917a223ca090c001096209c410c809f11d2158c0ca8b8081e712c447d88e703ca06644898bba81430d5c04f82db0066018c0238153024206d40aa80f311da244446c81e5033200dc05040f385b600cc031804711d603ca0a9c3570066018c02380a989620974054809282430d5c080c03300c6011c47d88ff03ce03ce0808092806701e400084b3096200cc02880f3066a04845de8537119e054c05c80a70cd611ec3314153896612c41f1894682430cd425984b106720f8c19d40f3806600040a9812100661bf40288079000212cc0798583177a233c45e88c9017203d405386630de31164463458391920d344624307925e0d344954293852625241a6893e860b241c1a6890285270d441ad893a81e700cc37e8001096203cc138823305262ef44878b7b060d0a4e0798033000212c4138823302421bf403c8063008e0a4c467890f060e0d3c1aa8907128207bc04984a5067a142a149c2c5092e0c12079c12100661bf403c80630002011c1498bbd16ae024c28585d10b02160c37a8063008e00cc37e8293177a2d5c0794293824200cc37e8063008e0a4c3338b5701261bc4497834f12611bc628585d10b02048401986fd00f2018c3ff8561069e0d5449384a51281199e1ae8351128d0a4e09080330dfa01e40318001008e0a4c5ab80930a1617442c087550b0723fc49788cf01ea1294496429386a224bc1218906824300cc000812102a704dc49241218242054c019412180661bc41498583024224c22c1c6fd052b15841218b868527018c023829500661bc449a80930a1617442c086fd00f212cc25885830cce23fc467892b165e0a4c49646f580661bf400084b309620f8c2b046f1852a00cc37e805100f2018c02384b30b062d5c049850b0ba2160433388ff119e1294496806f11a5199e37a80328b072ef414ac03302a60a52268c35b1241129614882f2860f1294484430586ba0e6214ac583052a04dc341835912550a562c180330dfa199c5ab807900c6011c25984b10126142c2e885810de223fc49588cf165e0d64496893105271164404883105e20a4c14a84d1060a0c1c58946f180661bf43338b5700c6011c049850f0b82167c2c1807911ba04cc121890906b2240a2c1c667006601e4031804705b61e3409b81350d06233c4498355125a0a4440485830b9615dc378478d80661bf43338b5700f2018c02380930f1a142c2e8858110b224c44678355125a0a44404485980661bf43338b5700c6011c049878d04861ffe37e890906aa14342e585770dfa2da4482478d85b6199c0198063008e024c28685cb0aee1d5448786f18de2247a3aac063008e03ce04982430a1e17042cf8079026603ca378c0510456064420e82ca8ccf00cc37e835d06b61a0c3338b8e8d0704dc09c89308ccf0d5c01986fd00c6011c3338093118607b445e4667896202a6489850d0b9615dc0548bd6839f000425881ce806700042588033039f09bc13d88c0830f04e4465408583d62d62019c085006624bc05c8079000212cc0c38bbd119e073c4958053165e24b4053857d896601b43418662839f233c47684b3092a0b140e74187810a00cc49788ed00f212cc24a834d06a224ac2248186806701e4019857d09660cd4437457d8966141c29b894b068e0d0c3ff8be28a0f0cd45de4033806602145c28079096612541a7835906ba249c5d688f5039f11240784033810a01e400084b3096200cc5de81cf11ee23d447c84d30172199c33580a6839f04dc0318047010a00cc5de83490126143c2e0859f039e15f4121805300021bc44a389090172141a378c1370da301e409941cf80f212cc24a844917c6061e46780f1885220aa019c137010a018c023809f01e20d2404985090b9e140427d818710d20d3447a8243120e21ac0e281b5036200cc4708019005606dc0e7807301ae04540708880830f04dc03180470126143c2e0859f00f212541628449173604dc0318047012614342e58535013e01e425984b10afa10a4416824304be134c4848b8b030d15f609b8063008e237404940f1826e0214031804706ae0d441ad894111ea24ec14881f1012614342e58577059a12c44894085866e03c44768085000212cc25883e300f2018c1ac835d06aa24ac467892d08520a445e8880906cf15d419ec5d10b0103c60788337866a0ce419e8337177a2d32078c08501e22ef41a4839106cd141e03680a686cf2ef40318137008e024c28685cb0aee0d9c5cf88f087a301bc17e4367808e0b6c2be40f1826e0214031804706b20d741aa8349012614342e5857701e223c41b388f281e3018c09b80470126142c2e885810a12173c280835506b2027c03c80f105b62e4c49c878d05e20bb422c800510b103c60318137008e024c28585d10b0214242e784fb06ba0d641aa807901e224e43c6875505d903c61218063026e011c049850d0b9615dc07988e5085207144388bd1032a237a042c36100f2018c02384b30a0e217419d83d1126223b4495813900a6) (ReplayFast.packedGroup 6 0x14342e58425018202fc47840c1808e0664079408989620034050800104e2040404481e301e22f3410c806311ea08cc44c80c1026a215a078c1010112078c00084b1001a09c410c80a100c6011c0cc8b590a72168428880930272199c2454089820202840068bcf001f00042588271043209bc1398047120e01b45be8b63036a23d40db814d033207940fd400d82020284019807900c6011c259813701e21bf427f80930a161744291853d0b0204cc0f981ff048624bc467892b165e24b42be845905e60bc4006800f0606041c0d78115036e06ec43380b7011107fe0f98133014204dc0318047020200cc07886fd09fe024c28585d10b0214242e7850100f212cc0ff892f119e1294496806f0f0e0d2c274886683ff090c0f9c0f10dfa23f407886fd11fe04dc080803309fe01e425f84b903e6120414285e483e71bf4031821904562042099c0a1026e018c080803301e21bf427f84b10266090c4978351091e213420e8435125622e449941338dfa12c44838351091e213420e8435120622e448540f1814204dc080807900c6011c25981f30692024c285850d0ba2172c2c0853501e204cc121892f125623b44678b2f033224b45c482f3083a0a3c58e892883d72e9c47c413381e202840198001026624bc18387c711fd04ce078813700c6011c0f983490126143c2e0859f00f207ac47c8b19026507ae09b8063008e07cc1a480930a12173c2a1810100f212cc25881990efa09640ff40f1826e018c02381f30692024c28685cb0a6a0404078824311da233c0cc8429171103c60f98349026e0404031804701e223b447f88cf033201b42148514830b05340d981b716a503c603c80a103e603c409b8063008e0d24049850f0b82167c0c288f911ce02fc5c28133826623da05fc34b017e0a44479418580f200cc05081f301e212541628449026e018c0238349012614342e58535020200040cc81eb0f8e0b1425984b1121a0614214825f105907ae03c80a103e603c424a82c5089204dc1a48101013e0d3c1a58295036a07ac0d84295921a1584214884a81e312541628449096623d4078894883e707cc09bc137118507ce0f98295006609740808063008e024c165824311d90b2e28685cb0a6a0d4402384b10332121214ac0a1048624ba0f9c4b1179a040405088f5120e24bc0f8806d036a06c409b81eb829a06dc2684101814200cc03c80010966246408081f3123a07ac48a80a9069a1f1c47d84590ef21fc402b86ec83d7021c474891d097e12cc24a84bb058a10a422488290eee06542b181a908b206ac48b879d0f0e0772080c03300c6011c488813703e624740fa80930a1e17042cf8101122a244448e813700f20e44099891a820300cc0f980a100f2040437e81eb11f5040648c8101069e2e120f9c03301422f3c48c40a1866e0282054c4b316fd02860198079096602a40f980a10ef60a360cc8baa8143028401980a903e6021c467878302aa018c07f804711d20a3404981390aa60e5c48d428d8002011c258850d0b9614d414688fb00da06d41388563029a08640ca8180851b12cc597891700f20a320f9c0a9014201e40f986fd05960ce423d8294867302a40f986fd00f202843e282ca83e702a40508079067607cc09b813506ca1a0a0f9c0a906920ce4050807900c6011c2c188cf11da0b2c0f9819900da107428acb530a2a06dc5ea458381520d240318047012614242e785430672028403c84b30962160c23d883304b207fc0cc8b1911ed160e054834900f2028419d88f9072a1d7444e42cb8966233c49588ff165e0b2a268c063008e024c28685cb0a6a01e40cc8b5503020864240447b896612c45e4433b892a0cec49f4339806602a40508911122a24741c8891b026e018c02381f50126143c2e0859f0da102a6050800109620ce413880a9177a089c26840a9806602a45de8001096209c410c8063008e0d741ad88f1127a06640f2813916ee024c46b89028673028419c86fd177a0d6c5c74365872e224a19cc4b101420ce4245803300c6011c258835d06b61a0c478892b03e20664049850d0b9614d448988f1008e2e244664339806602a648a835b177902860198079092a0b1405480a1010e0ce219dc44903e502860508001096612c419d83e30d050cee054833b0dfa2d5c03c80a105b6018c02384b30126142428585cf0ba2162c2c0847b119e23fc252866506ca2d44496447b81520cec37e80790142000412184b30962243441984d307c6242219dc0a9058a01e424a833882030b1424a8449096612c448888e9123a246c2698429105902a65de80a1806601e425980a10dfa02a40438101026e1a0c46788ff06aa0b2e496828d88b220ba080c0790066028437e80a9010e2d5c16d8063008e12cc25880930a1a172c2bb88cf106620bc23b82ca8153028400084b106ba02a434188ef0f3d02a61ae80a1058a00042588497051a0d5c0198063008e02a41ab80a10dfa0b6c08040a1858a01e424a80a10673112446781f3896612c4419882f08ee20aa0f5c243122105560f988ce81430b6c0198001008e12c41ae80a1011e04e434188f7123609bc138819904e608640798bc1121103ce04f81b5036205340db81fa814300cc07981a9014204865e181eb11d10286079800109620284138821904de0d5c0318047012614342e585350242)) (q (ReplayFast.packedGroup 6 0x1541a4800f001a000402384b301e20b9c03782fd06020c0c017802d05160a645a088ad116e228c5b2803905ae0d1c16685730aea15ec2e785d10b4215c4275853905660ac40da800d021e118c1f580470eb622940a88b89176a00440ce8195043a0dd42d640f1801e000402a834900b60b14289800d008e22dc45188b1006610a414881c5059a22842bd814f032a168429c818280b712fc25e84b3027d00ce0068936801f0154006800f00b6022401986fd0f9e028c02a86fd00f205ec259809f0002044c01580bd066a062c10c80b101ea04e444c890700ca215a058c00d021e02c445e4079801a043c00088b3116e03d45e54033801a003c02d8089013e0154087800109660d24019829300f205ec089802b017a030c0da830508b203c459780f5127503c605f8139069a24e203cc8b3069a22ba02dc09f001a043c00084b3069e249c1aa88b31282044c22c802b036a241a019c2c5001e00340008497006603d403c4033801a022402a8349013e043c00084b3093200cc0bd8113047a00ac0da805b01631bc4467405b892a0b142248909026e04ca019c335013e003408788b7114622c45e58067038a071c0da88a110b605340558900801f0cd4051809f00aa00340008047096602c400780f10112054c37e87cf020e05ec089802b017a030c0c6803305ce2cbc276889510fa019407d8093006b062c28682190fb900ce20e86fd0f9e003404480b106c20cd4087804706be10dc0d880650126142428885cf0b4213ec2e1803508b200cc269847e806b02c4023889d1106253401a80fb05ca016a0d8c4b1121a242448584d305ca20020a9c00d001e03c404480550692054a078c09f001a043c5c9839106aa03c422c893882a702c419a809f0002011c259810702f6044c01580bd018606d405f82e7165e13b4478889510fa019410d80fb112102fe19a800d021e011c05f8065012614342e5851702a611644798897039e21fa0a9c047113a220c0e788f8817f0cd404f8047017e239c44680670436024c46d8bb0820f02c419a809f001a043c02384b3115e22dc5978bcb116207140e381b100ce228442d81b7012600dc1848b9500ed003e051809f00aa003408780010966041c0bd81130056030c0da87cf02a6063420e81f106aa07ac16d80b1066a027c023800f017e225c43f8065006a03ec29241f180aa061c0834153813e12cc0008113005606d406180bd02f600340878499047a061c1aa815303d704ec44e889703c7116444641538f9e02c419a800d021e011c0a9813700ca024c28685cb0a2e07ac0238429113a220c0e7c21b175d054e1628495089202c419a809f008e12c4007894511e602fc44b887f02a201940a9418782f6238a0a9c21b01f611f43e64137921a10a4473413389622434473888d09a6086c3e6410781620cd4006810f008e22dc0fa81070dfa1d6c5e5835501122192083c00d116e07d416d80b1066a043c4518429020e2f2c1aa8100820f003402381c5038e228442d819516c1040600688b7114610a41628495089207d40588335008e12c404488b509a619e4049850d0b9615dc5d94055801a000425f84bd09662f3c09c8055115624bc0358b710226007c0618107001a2f7c45584b300d6000408980c310f603ec5e98047066a0d5c1ad892d12560a4408040558962122c5e7800d092e0d741ad813300aa01e603c88b2826700341ae808906b60cd4051809f179e04e40008047096603c4457806503da05ec0898093112a02f4061850d10fa172c07d851701de04dc10d88f080ab00341ae835b06ae125c02a88b100f305ec1cc405580aa1bf4006835d01120cd4051809f179e04e40008047096601e40bd8113005602f4061818d083a2f44007857903da170444688750a322d1a03cc0550dfa00341ae8089066a2f3c09c88a503da01e202ac00d06ba02241ab8335013e2f3c09c80010966015447980bf116207c4032813280ab00341ae8089066a027c00084b300aa044c01581b502a607b40f888e682a70a4403382db179e04e4023858480ab00341ae8089066a2f3c09c84b1114607c402a413f80d62dc4089801f0186041e08380a6827302c44644137801a000402384b3115e05ec0898895005602f4061887d01f62354077413382f6044c44b80bd0a09041e05a813082030b6c0a9805a81e7003400084b3115623fc050c06b014103c60068001096622bc0508902817f003400084b311622414050cb830225022609d813f113605ec45a407989620156489800f808e019c2798bd0801b003405788bf039e028403c800d015e02ac0588089001e12cc05f8867119e1e1c49684590ef2028404488cf00f2003405780ab0162003c4338787125a116425980550fe102fe12180a1801a02bc45f800d01562e82044cbcf001a02c405580af001f2464497824310d50036006800f04c500ce259851a801f141c006c03300f204040068089119e021c0aa800f051a011c259849509621df43bc8477035611644448776801f00cc0068089010e05544678101014201e403180ff0002011c25984950962003c05f87c711ce06643be877908ee1ddc22482c509da2e5c10f8b2d012502fe0508101001a003c0198089010e05540318047069e02fc0c38092817f0004258800d04e20864137827301420404007834d069e00cc044808702aa) (q (ReplayFast.packedGroup 6 0x9c411986fd00e5003600084b3006601bc0068113005a0c041aa8034801b00cc037800f0016022c0478009001a000425984b11146229c01c88a504de09c40da8273043200bc06083008073003c00688a7114606642598033165e22bc173800b0122022c047810f008e125459588cf08922d940d5875317122dcc278878705b622ca019c001096600cc0358113005606d4019803901610156006810f0de222f201cc4b1178e00d60bd800b110e04f44654033801e002c045808f0012003400080470962228c4538199006601b45b181b5036e09bc138814d16f100ce0cc800d1162002c0048001096200cc45282710432023429c848b090e16841a8835b083a15ec4598bd1115d002e004803500aa00e400580599656021a005c03500aa00e400086fd00b2002c02d8357169d016600080350012015402c803880ab00041ce4039806a01bc00084b3001e00e4089802d06020cd41ab815500a900e601a800f09662cbc004800d008e125445188af114e06640f28039119e11241a384290292189c5bb4035801a043c01a86fd00ba04e44638bcf117a1164467405d806a1bf402e800d021e06b445e4073896200cc245849706ba01e202ec009006a00042588271044e09bc25f84b900ba0a24005c4b300d6000408980bd00560024258827104661bf4028804700b613d445e833500ca024c005888680bb002401a800100b312c41388227001a22a201ac009093200d402c817b0abe1b8c3e4827b04710166006889e806b002400084b3093212c401a826f04e20164035817b022608e4015827b036a048445e405980120004258826f001a228c0f28bdb114d00d600084b3006a01ac089802b036a0164007800d021e011c02e88cf02660d1c1a18ba508f213b40cc81ab10a901762838059806a0156259806b0002044c05e802b02f6002402384b104e206d410c84f5117a0194049850d0b96145c0778886806b003c00688a71162228c01a833506862d2a01ac199001a22c403380090002011c258809316ee143445285cb0a6a2e64138400f801200340008499096209bc138827b17ba08e2005c04700690026461800f001a015400486fd01e22cac00584b3165e01bc0068001092e016402e88ae80b312cc597806f0002125c0448059001a011c0394089801a011c0bd8073914e1d6c45b80af068e024c284850d0b9e172c2c5857700e614ec42f4073801a22dc1a388a7015e0d2c17f88b280130034004800b81120e4c0794009801e23ac2598055165e01bc173800d0002002405488af11e202bc0bd81130332030c0054009801e01542598b2f00de000424b800900bb05ec02cc113005a0c041aa8398801323ac01c82e7001a011c45b88a711462d941a380af0332016442f8299115a0b5c5dd84f10012060a02cc00d06960d5408088b2807312cc597800d0002011c258835709fa217c0168299168222b445388af1146229401c82d7015e066402e84fb0b9e14cc2424055801a043c02a80590dfa00cc0bd81eb00aa016437e8033096601ac0008113018602f4007855f02f61f3c05f804700e624e444b887f120a03ec03280f5012614dc1c8894281eb011c5b5407380aa016437e8033096601ac0008113018602f4007855f02f61f3c023806700e6024c289834106860e444a54073801a043c37e813f008e14342e5851700e611640a840738a1a172c28b8047030d016605f8055001e00341a4813702f6016409d80890722225202cc00f00aa02fc1a48137096601ac00081130186157c0bd805901ea02a202cc0550692003c05f8137020e01641a188ce80b32f640db8067096601ac0008113018602f45b881150abe05ec02380930a1214342e785cb0a0213ec28b815303022114445887300e603ec430805903922efa0c0c067008e024c28485cf0a8606dc0fe4153808e223c43b81cf11d1041e08388ce826f003445b8033114e22c445788a300ce0d0c09b813b01120e5c4424137833202bc036800d008e024c28685cb0a6a0e54442821b030a060205fc055001e003408780bf0dfa00cc0bd855f03d61f3c01984b300d6000408980c3017a05ec1628513001a043c023813700ce024c28685cb0a2e04fc0a98459030f2d1c4414153808e05465a38874827f078c44e4137808e241444b887f00ca03ec5b64133922e23ec22c891c817f01540078349026605ec079800f00aa0d2409984b300d6000408980c3017a00ac0bd855f096202fc1f18055001e0d240c38132817f06d405f4133858a12542248513001a12c445b88b1114610a40998261108104ce033800d114e02bc175400b912a002c43e40f591e6225c43f81990017086c07d800a81e704ec443405580aa2ef2078c25d09fe23ea02ac00f06ba01540bd849700f30d6c1cc4055801a0d74044835102720d6c19a8047114e22c445988af03ce019c281400f801a043c00080470966015400788ab17be233c035811317a600b4061887b01f601e403281ef08b224b4597830112560cd41a58355027224bc49882db027a149203cc0f3001f015400084bd096612ec00780f10dfa016c03c803306c201bc17e8301084e2e8a078c00f001a000425980f101ea01bc5978301115e00b408940f581e20154007800100b603d2083c00d0eb2043a07ac00d096222bc45b88a3006607141c888a1116a0654269878881e3) (ReplayFast.packedGroup 6 0x13be1dd83e48973036c25c44dd80a60b9416d8a90890b014c4c882d913190086300801f0026008425680e709dd086e16d82e115d50086010804f847e0ea2010c4e70146086c257802105b60b644c8402180a601440098021009e26ac4f084dd089e065c4ce8177090a19d226ec053003e004c073861f01b6259a027c053009e0b9402b84dd14bd086e10d864089fb11c4266421b80a2013c00f80130752194430d80e701b6086a27dc0db071113d619d821089e3122c22340a38c02028c276c4ed09df013c25bc989145e03ec52c40a38146025c1b684ad096e263a276c01f0026039a25bc05315262a3c25b82dd0c3513ae0a685e889d3064c4e142b984a20ae2270c213166a169226ec5ef095a007c00980fb01ce28da26bc9850336261a268c19d034a29e225ec3c9099912e60288a37145206744af44b780a2263c53e819d152512964cc81931379124e0cc8195153d1216029805109030fcc222447f80a627240cc8ae088fb2c8c048447b86b6024223cca81033229fa22fc15d01e90a961bc82a5094107c61e382f503e104460888544885f03fc1234427884e1a4406d872e884f035c06e86de870b0ab421283850922101c19d8212884b1654201c13f04290f561f5840085ff099417f43b186ee024c1588398852b105c20a804505290ebe1288473010607721d6c25b04ed0eae01380f50596027c037806d0912192431786770cfe05fc5598ac108b22b1a1d4c4e7095d0e8e12a84de82c70eec12f8162873b06fc5094397804e03d21bac09f012a01bc034846f05d50d961388282869304341f2434787960cba1a0c54704250bce034806d03ba06c423882f28677044c2a5433981ae084a150c2a1021d0cde0ac8210866b059c0b5862485e30fac20142cb8602009400a80e105a20b2c2fa86090c86084c1e1854d09f204cc1c183c3004e03d4037806b06e20dcc32281f506690b4616880d701ba17ea168c5ed01b6183a165c2cb05a20f0c1dd86108597009400a80e1004e03d4165821b0c410b46012801501c2009c07a82cb05a2181410dca2912be288410d8199146209ec51642ef86e60e0a168c025002a038401380f5059601ac16882ef05e2040c51142f18c46194c02b895e85df01ac2ff82130206151450f8a250aaa086c12342d185a2009400a80e1078e009c07a809d0426153427c8133066a0bc4138860304be0bba19ac06f00d203f41c48a2913de28d4256830b146e067430e430784260c1609f8594860301a4012801500d6039c02a42ff89ca02d217ec20903610bee04a820885f30fcc25042f3802a009c0bb42f180de01ac1bb83d701110bbe034806b05db29945188117140d0bae1b6832e85a301bc03582cd86ee02a2165c025013a023a164c29307010b1e265828882b7056c07741ef8ee21dac155876482c7119c0d585d30aaa09120b0c16102c612820a9c4a309ad04161ad80bc815b0e4415180bd0872024203ac04101cd001e1a1845903de02b418480750a0205440c58181000e04140a9410d826e0432162c04500610ac61a982b085872cd42b442b98796020c09840eb89ce1332072c0eb002e03920aac1550b450ace05b836a85630a7c04842a1827a047214ec2b900360b0a14ac29905750a4e099810c851f0f3c1da83e484930964124428d8202048422f428b8ab22cd4109428787ee00c2142c3f707ea00c208dc3bf02350a061bb80b0843b0edc10e427d81ba047213ac1210201098e2aa852684c3174c2aa824a84bb019c032821e8237018c030811a843f0fac22f421d86e60e8a0a9c0670686054a0ffc01702e507f6034812c83f71324265832883eb0f1c05441f3808205da0f8c3d503d70ddc04941e78282032404641e588e60cc20f1c08d16de033c04941db8172081a0ebc2a3054212820eac34d0121073e05c8208829709f4266400b8296002a0e4c22f0941071e0178176838b159c13a401197522c9c00841b583aa074c26641b3852e0aea0d8c1db0992075a0d7c297057d06b614e829b09410646029842e831f0a7c592407780c201da0c6c065035d013602682c88317019c1774187809a0b1a0c2c04d0599060e03382ec8303019c178407580c201d20bdc5cd0b69041e2eb810682ab175c29441538b9e1eba0a8c5cf0afd05362b7856c829315bc2ae413f8ade153a09ec56f0a5d04e62b78520826f16a42d341338b52164a094c5a90b11049e2d4852c824317142de41158b8a16da089c5c50b6102162f180848223178c2dc410f8bbe12da086c5dd096d041e2ea84b68203176c25b40858b8e124a008c4ef0021012e025808481f301bc17c40f580a2062a079c06f05f503c6028818e81df01440c640c180a2064205fc06d036502f625884dc816b12c427040b189660eaa057c4b3075902a625983ae812712cc1d4409180a60b42047c04f01f10236035810c811701ac088408989660ec2043c06d036901e6000885280e70004423405d88de133202dc54b00b317142a040558252132c093403987c60ddc1d74035850e1314140403383be003e05a8208801b0004428400b81720d3c05340099092000625880010012002c00682710466003c0198b9d006a0d5402d4033801e003402c8008801f00240068001096209c4113826f097e12e4144800f001a000437e805b00aa00d41ae88ce801f002400680010962))))) (q (q (q (ReplayFast.packedGroup 6 0x12221d6c4eb075914fe29f8ac9083e2b4229fc42308422c2a08bc11714c514061cb80a683e7055c0f943f993be0e7c4ed4349882205e21a1c23b041d0c5e0a2808c8613019403189f8856711c420a427587e6114c20b41e98346258a0c6c275168a10620bcc04502f1062e1df834883030fe4167844482a30c5c15940b387ae173203bc5ff0c35001e3c284650edd00162398204800711640f483430612001c0dd80050006062c0c6853f0b0d001e18481bb08b202cc1a1800700ee14040a88103030118060368069036218522e2c2550b89046659b81188b5f049c2d745a785ae2c1a0b0c161010d167e041860087d7118c1f543c587860f1229bc59f0b4d0cb6239853682170f24085424588e20912195c32d098e0caa100c201014d19d606e82128a2b145459b821285eb0bd404940d987720dcc06c852b870614ac28a45df8bbe18aa338c08703bd07f603581fc8cd701ac03780a88ccf0ac40ea832881ef03dc11c45418c3e1502332c49f046d194e12c84f68c6f106c20b83f50575162e1db858a88bb127411b424587ee05bc20b4075826204b40618074838306ac0e04111822211720d4c1a904890e7656a839d153917ce2f9861500ae18da316c06f0c590dfe259837e8ca309641234649812a080a1bfc61f0c91042e085837e8c930ddc2504645807202ba321c1ab04891906022841483ff050c59f402b805607fa316c299006113de27b82108c57096413b4109821202c2313c61f094104361de810c8927059c0af4193832626642498a96819708e406584a08c4b0b6417289c88c3f082c30f4605871e12822e6c3770b99064e0c986048c3f08340184193833e064c4d2461d93a2186e5718199158918461bd820d0941183e04183468c13127c11a46059572124c4de40c78086039a062c0c5018e1282301c20d046917fe2ff8ab9033a26f2300c3cb03c917361e480928b9317341dd85c886ff0dfc05845ff833606944d245fb862a13321eac2ad07a9102620482108bef0904257458382d6160a2fac2e70599120e24e844086bf120c1af43a1874215122f7c2af055a1fa22f2c0810a15154e2a9883a8bc7036c59c45b18b62119c23187a487d70fac22e45cf82d20bc22d5c3bb0b9d13d60b4875685e313d41784139827216aa2efc2c3042517762a3851c8bb705fc21545d989c609741aec35d0169175e00c802b01cd04ae0b58336807704ac096803b01cd175606d858487a30d541e8459786f212821d0c597074104be1b187ec807f00fc09745d381b6174618382ee821b0d8c08645cf876a205a2e6c8190782202a2e5c35501e517261de88048b8f036c17745c5879a02d22e1c019005e0aea2e0c82108ce1e6a29ac3cb08de020429a42eb80d201bc04a809f05d516f61aa83570b6516ee19880b706d916e60b382108b6f041c2b382788b6b05ac2ec45b389c602f22d8c83d08d61ea22d7c3bf023105561df81548b5b015c07e45a982d616222d3c5a7076a0ee439645a7902a0efc395445b88b616ec26a459f8786167a1eac5af07a9169606d83828b4304fc108459f876e0eec39c459381ea111226ac477094613522c5c373059116260b387708b0b0c1c1c44085894e0212143c41b082e0adc143458382d21d422c0c0d70db915fe1f48165082d15f60b5821088b70fb423b845a878b0efc1e288028af70f041dd83c30e4d100e20185b285270a4c1c44353853e0d4c079428d851a19c22bcc4b1094115de1a5836c8ae70934075457189c602d22afc0a50abd15be016801b01cd15b606d8212843f118c10f456981a603fc097456389ca02f22b0c3570abf021c017884e8abb114c28c427f88a609fa2acc4ad1311154e23b88368a9f11dc40f454381ba036c34c454186f6128229ec1690a3514ee24d8398819303241cc453981ba036c345424b803605da0afc24b02be0842199c045066514de15b8171083114d615b83328a67036c06e868e8a5f037428dc425071105561f381550231134604c808700560232146c46307d60a32150c0dd054111e6268847889d30d8428d44d985ba13a204bc3cb012d096e12d84d88a1f139429742758862143a12ec4e309bd070e03180650495016633e825d08c218ec080806100ca01640e181670c59097623084710ce209d412e452f84ca137a296c02b002e05da294c49d0889149624f82388a470f5c1404521808203a228dc2db0a1114661f984408a2f0abc15687628a2b0ee459e447b886611ea1d3c0cf074e2cfa289c0c916bd1446288816702d21c42288c70102d61c1a287c495093614360ae80ee8a170f2c0984381876e0dcc1c0410d821a0f9a11ec49f0479142628482e105c62c32284cb0305ca2c12283c3c7065d13a616c84e884ff0fcc20a414b84fe052a282c49f0731102619d84088a070c2c0c144ff84d6274a177c3b705dd13b60ca8aac89d30b544eb44b987e6105a252c4e913650146028818488ff0b5c577436795ae06ec57040a394ce045c504409788e6020c199405186ce060a011c169042100864a8811712e9007e0b5846b0811004e0518021003e12b425c809700a601440098abf0c56082423f4013812e0144011801305b60b4c4d289c7057e18ac20882090949137610d89c8897317dc00f84ad09d9121627b8212803f028c300801f09ba121200fc01f0026039c32884b90c35) (ReplayFast.packedGroup 6 0x7162a186e6837f187c11b419b8336035c06d870e83371abc06e868882130f24084418787960ca20c2c117145d060e02180e882f30a6415f417782ee2abc562819513a105de0bb819d032e26620bbca97034626920b9c69301b61cc209ac5ff0c3903b612c86b481c711e426b899081c3038453a819d130503860d181971309028e1dd83bf0e0900961f18025014d01de066808c80431294051802100ee12940518021132d02ae3e182570fb1028e25281a10346065c4d140778336264a039c2db05a6276202fc2bf005e05e200cc019005e0afa028c0dd0cf100e606b8b38804f0eb412d40258966027c04e806f00d61912001c0030052009400a802708fa0c0401c404d898613140fe4039802a00940718039012a01a4036802708960b4403b8051095e1304262820903060132028c039012a082401c8241002a009407182d100ee01cc001806f00d201b4013806b009a05cc0bb85cd059a0e3417c822500be257c0ce81a514890136034806d0362257c2f9804d00a101de0368a2a80bf17c431085d30c4501360de81bb1479011e2398b14803b112c16e85088007000c04a80390146007410482f2803b18bc00e8039012a080c0d181a5008e01bc034805f002a01b4013806b02e601dc54f8aa514d22a8c5068a9b01de08ac113833f05220b74055841d14b62a84026813503da13ca051c62f0346069400e8039012a0054036802700d6112c26284af0146080c0b9807714d22a6c11382431541028e12880ed039a06940c28015004a0384034806b01460b742fc80d7145903b60d180ed030b17b402b860a81db005401280e100d201ac05182dd0bf201e606b8a26803b007401c824080ef025400a8027040605cc010401d803a027404f80950a0200e42258095041201dc31740398896013c16583a8804306740d281a31529000e0c280790072027c244802701de01a4012801500da000c1ba85cd079605cc07480ed004218e2001c02701de027c04a836b0cee000c0c389b4800701b40df806f0a7e01a40358421083e000c53541bf837e108420f8ab4837f2b6c2118ab6830f108c4f1407980f20254225804f0411061603c803908960fcc28c8445013e122c258844b1666138c1138225016a0e2c17c418383ba05ca010c06900da01ac0c28183084626ec4ce802112cd060e034806d00d626844c98963004306f4010860681e30d9c50d40a3814628ca03cc07901e2060a0c2c95d084625520c1c09d075609aa078c039004e112c07840ed80d201b40df80ed12a606e44ac40ed837606f44cb40798072009c225807901da03c61f9859281db097404f848880f300e40768677013e123c01380f100f21b72076c09f0916157203cc42303050146034806d13e627c40dc89f480730614076803900f2061c20f842300da009c035844b166603bc4d08979136a014412189a680a3133c11484db12da01444d84187802a01b4013806b089619bc027864d01de18a40bb8169042225dc4ca89930a8e090c0cd81c4830b03b401c809d0896061433d804f04de193412c8015004e03bc3148177134e065c4cd418581da00e403c844b08460614226809d004e013c13780ef0c660fe44d34185813a009c339804f04de192c12c80ef134d03b601c80ed00f1060e04f848d004e03c44da841f0ced03b607684230cde1954228862881db009c078898480a301ac4bc813500de26b4148833f005200541cf83d30b3a166c5c6833d030e060c16a8303057a26a201cc03906160144076844b030a14ec2204185866a061201cc06f00d6198c19a8397089612cc04f809d00de01ac01c84c30916111c17e84ae830b027c2454051883a01e4028839306160e6c037897105220cfc034894f005200540358377030a07d42ba82c1067a140c4b7430b866a1162028c05108960cd41cb809d04e2027c11984f080a3107403c806f00d625ac4b98971073e0d14148805100de25c4034894f00520054181830b057a25ba1cbc335072d116604f809d07c50e5e2258459013e0e5c27844598896013c22c84ff07f30054013817700da01ac12c864b07f2186227fc015004e05dc036806b0ce618cc1fcc16907f1116600a802702ee01b4034895b1372266c0de8459133602540d08209137d116604a82090c010fe64bb824313290cd62258b3308b20254034801500da009c0bb820903620fe44ca89b7066a068430a4459847e0b2a1fcc06900da06c431e81ab0cfd06fe4ab8995037e26da17ec09d16cd01e6035897d00da26ec03789db00f2027c04e844b05fa2ccc25784c3091600e44f183f9015e116217ec069012a00540368027089613fc0278177133a0bf4034895d00da26ec0de86490c2a06844e044ff859601b44dd806b12fa027412184fe8cc70ddc044445988b2198a36ec9e3084226aa143c46f050d173e15881d5065d083e017802d041d1056237841486fb118c2e74317805a0df40fa831701251b463ea83bf0e351ade1eb80bc8d23096435b862a8d1f1d1c0b4870c838f01140e382be8d0701f40f045db894e176a33cc3c316710e8e23a83a28c3711c420b45418a8200c21f0c3e10169129630d84a5133d186e30d8199032a2a9a30dca99033e2af2001cacb159e2aec0018a10801716cc005825c8b9b131c26581dc822f045c502458788de106a275c7e504be1ed21aec48706ba)) (q (ReplayFast.packedGroup 6 0x18ac38d407181ae071431586be80a7014c1df858080a7034439b805309ee059413a870502d21cba01ccb3901a200e42ef873680730efc2ef881a804b094412680270996122c1d883cd004a0b34173803880a70964068403985e6014c03880d70072177c068407781ae19e2038c13701b62ce410980d10776151412c873d0e7e154c2f0815280a7014c39b83970e85014e028818b1035009601284cb04a21314245824d004e0ec41e683d9095e0ddc25f80ff074a06d403b84a1014601f403881d303a2014c04586bf05421a2a045c08b0d221aaa045c48701ca00840be8227019a07140b985bf08ee13542f385e902f6053420f82590aca0684558405384a2022c02940cd946e257c0d28a2c81170c0c045407d874a094426584c903ca141c20682d109a22c82029c251049a132c264807d03ca141c153840d080a0b44029407d849a0944068807103a601f42c3871b054e0d9c14940a3849a131401285f680fb0344087813d01ae0472012c25106ee132c25f84c9091612b407280a308a60ec41ec84b70026041c01283a500ee128420581fb066201f4590402587b20f340f8802704a2132c166802505ce0332083c25109960c5c1bb866b097e0cb4076c49d07a5009612684cb04da03b4176807d0049028e1268251004e028a066c6930d2a116c34c40a381ca12b4265848b089607c418b8377097e115425b8107079a0a040498399032210dc03b80cd0132050c0c7820902ae064c05186a2820f112c12b8155020e11f212bc0d10d821af435f83450d85028e34f869d0d4e1a940518344836b01dc1fe808c820f041c0da837d0e1506d60e58708820f06d412b83bf020d095e3bf81cb82d2194a0dac18b06fa1e020aac83f02aa1d3434782f082ab014440d83bf07561e2209bc73308b61cc2068c6d107860eec38e408b8bbe2ce441183bb107501e641d85df0fbd014e0d8815b0041009e01382510156093423e84630ffa16fc41082ad08c612d429e8256804f132c128848b091e0ddc26480e5004e00b41fa8317011604dc14a402784a2039402980130996122c01380ab091e0ddc335824d097e1314264825f0c3e0dfc14282f907a6034425680ff074a01e40da840d0662136a03cc4c9083618dc1538251049a1324243807906c2141c0e5815510420b2c3a5415582aa039414f83031472115c515407980f21a5c14fc2cb0dc901e618180e500f2055626b871e80f301e40aa8a3712be068c3c0425f899609442458053004e0ddc25f84c9002e05c4045827504be12741e985cb095a0adc2c3425f84a2039400984cb0916009c24783770cd613241968417026f12b425b86d880a7009c1bb84cb0cd6094425f84c90502024c0f3839900a60a7c09b83b105f209d40b8861e826f094426580ab049a04da12bc77305961c2209bc28101fe0d4c23184dd09d61e140b4868081570ddc26584c507ae1adc29184a301260d5c0f384f10731009e12684cb098a009c1eb83290a45009e128824d04be009c12b82590e3202ac06e80e5048228ba013c25104be12d41bb84cb04ee159c2b585470aae04dc109824701fe02c41e683e509c203743a180270e2d138640d80270f7d097e1268251096a097c38a87ad01ba1ec427983cd09c20f92279c24d0996094424584c5076213cc22985f684bf0944072824d04da0904280825f1505140e06e868a8a031f642a18a2e89ff12d427c813701fa0b941f344f38f66118c3db44f188721222275c84308c620fa26ec7e108c61f9a194c0b502860ca226dc7d30d22204a268c4d10361123e1288465091d135e3a7869704b20c0c242448f8ffa123c41044a582ca1a02247c48f0e95128e1bb83d70a4602d42bc814300ed123e15482ca89170e4c0f3828088fb1d143f0883f103a096406e848486a71d143f0883f103a20d432880dd0b5e156a082c353073102a61ef81048117022c054441f8946107a039c2d900e50c5e17b83168383119c0e0427d878609f2210c0b9084105461a5815086130184184447982822d6a065c20d01951166126867085e3118c17842a187860a82226c4dd15ed111e1eb85230ae2144c1d84441894e164221ec0ef168a0fdc20b443b89022d2425c442b952612b4544407584a2020c03a81e083772b6450e81bb15c9108e1e3846f05ee0ad4198442186a20db220fc3ed08ee10aa202c75f05961c0a1fcc02b0a41039e0218b3101cd0f561c9857087a7143411c43ad881e11521d5c169066d041e08385670c550e5e1dd85e286d717bc3f682ab10090d9e06b80db0e350d1623183d4865b0cb41bf433d89ca0a0a045c08d0116051404941ef867a07bc3b64343808615bc15f433f80e206ec1ce41ef83de0cf41548766867b145c0f7417382e6037406b86e0866b0f0c297432984d602d20c7c18f072a0d0a185c1690616085a070c0e114ee26440ca8a7e86170cec202430381b6035c39a430181b6035c39542fd900e11a441342f38dfe1be422d86fa85a302e459042cb878603742c2415982b216e2162c4730c1d077624e823481db03b412f81dc858302e45e242bd887a1282148c43b094102f605e84c3098a04c4046425b886e03ba121c435091106b60d682c484570a2c123420389d6095c3e641fd84b213aa0fac38d094107b60f6878b04be1e4a0f6c25904ae1e3a0eec0ed04ae1b1a076c0ed0d75) (q (ReplayFast.packedGroup 6 0x1fdc1df84e30fda03643f986750a8e06d405187d0852308fc15b41c18a8e19d2088c46703560444109405b83f2059c0e0805b0b7105be3d081f90ef500c60b8816f0061062e2868291086a08940c5440188a6186a1fec5890f310cfe4e589cf073e25ea16ac33f05aa0b8c4c6426b813209aa1fbc0e5145d0fb618985fa87d70fac35681f90d650fae0fc86c4867f2a2c16e898a802f005c19f42a5854a03e21f2c42100150b1e26182c687b3114c25743d387a60f621eec4890b650f66238867083430914018817103410f4e23883f702de10621e7c4b3078e06ba147c28f0a920bba1e6c12d012d0e5e25884e3008d0ade127839680bb0f2c02e41a7856a0adc0d343c5849a0e5a1e1c7df07761f5a1dcc16b09e90d6e1ad836884bf097c11d43a182d60e821dbc38f03910e860b4869a81ef083407b433389820e82125c46b0b69004e24f801281030f2c0408332825b020c12883cb0572092c09642f587b60bd2125c0c3018d00be017824a84a7009412942c18dae1b7c15486ce82570b04095433b82ce1e9200fc33b003d083e10782a4876b093c0d8432d865a1da21d8c255085d0eae24a841881db126c24a80ec829b03140a643a189920a221cbc26506790e1e3c083bd0edd00ce0ad803286ff1e8c1dd879a86fb1acc23686d882130f74084430386061b4a1b3c5ab104a0edc40c435d88d2043a095c6cb02561b3a1adc57706610d4e411854f104106c625984bc8137026c246416182c206c2150c06900de025404f82a0868b0e7c4f3433f805a0afa196c78106c61dba194c35b0ac50c5e1e5829c86070c0c37943058436042a181c3630db1010e02182be86030a7410d42ff95560b6c556405f8822017a169c13d04e101ce1a68038803b00740394295852a0b4a10dc44d043611fc4e642d393a22c0416d8afa8593114c1d4421b84360b4c4e34139955a27340ca8ac2822704e407e41018202044c156840109220b2217cc55913210bce248838683bf01b403481de85e31a0c05342ed81ca047451742e983322b72173c097038a0b1208ec11d06061b9216fc4650db102b605480ac83430684020c3f5008105560318154859b114c21d42c383ee0cfa160c2ad05561b52150c36d06550a7e03d850a852f11944174157869e0d440ab420384061cd41df881884070eec1e1874083fb07f4101401d803a13644ea82df13b90a5631289cd05ba2bda149c7fd08ce1e52143c25109f9010615a8414807b00f4020813083d70f5c0f54285881a004a140c78107761dd213bcb110ead097e332850c84af127c1188398841300940ef4201847608d41ca852880fb0ee403e41fb84220b0c2b241f1831211120bcc2c5012e01140bc41d781060f2c096419183ae06420f2c1ab07d5054e1ae84de806700cc0ec40138026054a0d6c0130359074e00982c0837f004c0df41d18026189a005c013001507360098200838b004c31641a78026187a0d0c013050d029e00980a68063004c018412b855e1b22082c3d70209042e3f681a70342042c1e384e302562ccc0f886b7094610b4244412b834e06841e3810b09c60ddc1eb86b70946122c22384390731042e25881a109c6011c3fc87f70f2a11ac1dd812a820b0ddc2b8826705fe042c059808f020906863f687e903421fdc1cb86d2837311cc59441b587ae0bfa0d7c4730ae5069e3f687f30ba61b4a0d2c24d0511068623487f880a7036c0298212831f0944041847303c100fe021803e80e701cc4f585a71619062e24e8499093e117c222407389d201cc4f0417d85de0594212417b896a146a0b9c1b9141d055e135856304e10556030806713f9054e2cb8540829b14840c18418827b0264052836c823b0c0c06e869681af015409883c903fd00e605c836c804f0ba40d34025804a009c02880390dc9014606b8514804f094401286970ba61cd2012c02504a21cec0128817004e04f4012825100a20374262853701ca28bc0a684ad146e054c08c811c82a71bac22786a0829b037433a85df0a8e028c3fa4027804a094429b88250e82040c01c8581004d04f609e8025049a1f6a09ec24d0fae0934128813d0b2a04fc29c8212827b171c28182ee826f0c1417740538a8e028a028c05300a2145402880d701ba1b92029c025049a014c3ed411981ae084c2ee85ac80a70144012825100a6209406b84c5077e046408e8169042e153427c85ad0fe504662628119020e047610985df0a8e028c3be411989921fbc13a827f02ca0a9c28d87ea820f015c083405384a2009402884c90d421b3408c86e908a609d40e680e500a6033208cc45102d20bc43764051804a0944028873a820f0394180895e80a309443a0825109921314126871f0e6a01442d1858f0b8e0e04177868d054e0ab413f842680a301442c785c70d2d01461da84ef079e028c02840e9852e034605480908157208423288048147168c2b382770b8a0f92045c3ed0bb5006e016801b01d101f608183a1042501e60b4840880e3011420881ae80a70c0406e86da80a3150c2e84039876e0dcc06e852a804f0464109402584a202ac1268251004e00940298051078a01c401c405380a61c94396810d0e41014e2bd807c804b009c128824d09920094029808b077614cc03c408b80a201f60878b39029a036c2a1862b0d15014e01c805300e3043c0a680710e6e) (ReplayFast.packedGroup 6 0x15c2005c1d30015028641986ef09c6209405080a50fb5028637780a1104e1dec02d88171066022c08c85d50e760aa40518806814b014c40b40a180b6022c050845100ed0286419881701160ab41ff824b02021e8417e83970e7606a403b406782de1f6a032c0db0681018e1ce82c3037a2a7a030c1f900ed00b601680610516183406d85ea80c3019c031806100ca2062033c11b0a4e15540e1406581b2070a016c21d0059016606d8818805b01640318691005a18d4031806502be059c30b405980b200b431f806300ca124c318405980b200b45b1806300ca298202cc02d16c6016403080651405016627184b10246049416684cc805b0924016806700c2282a016c059005a02942de835704de0524094402d8142016412481550612030c1d786850059030e03280610612218c130402d967e00b406182b901f104a61248309014216cc32380610492019405085b3025228520aac0a100b215842d9815504de052617280a10b660164124806300ce01844ff8a0113f6134c0a4415580b2157a050c24900c60184050814513ed028602c824903620f44033806100ca285c050815483630e5c23983e306aa0d3c1a3405980b6016433e804100ce01941464129854a193a02cc25100b604a4271805903610a9612c8686829319a40a48660825304a4336424981060922094c1290115098623c8b1f0a0a0e6415280a5074d092603180650cda195c1de867d08ca0982094c65706c60ef4031806700c2019432786870cfa1194124830f0252156a172c55f0141087617282e90cba019c0318149843a16640a481c285d317f432d80db05170a2c0e142e585ca018c032866d0c2619f41df826108ce119431d83cf0cad0b9612784e7059a06c216ac43501dd0b3602d80588123024408542b7906e05fc3e542af8f56078214ac26907c1007600e808a83ff0a5404540b383fe02cc04642a380b60cda0f4c605046d065e0cb81e8803f007c2be429b876606ba08fc3c102d211a4157811e851f0304084427d863e0da20cfc19f15550086010807684ef13b44e64111855a0442079c5bd01e5076611f800c8353037408ac169042e0c2c08a854c821f2c5c19b810f03ee05940a481a903b1080e0b48076820b064c03b407b85aa080a03bc00701ca01da003c07b070e01dc0698007167101ee03b80d30426151c2b3807b09ce138c3b0862b0f1101ee03b80d30eea016c2e8877b0966011c13b8b3880ef022c354877501b628bc25584ad146e01ec3c48077047e177c3b040778f021dd435480db051e1dec517805b04820414385827d09fe01da082c3b508c22ce203dc77501b61e0451784ab0536014c38587610eea036c02d85d30b0a1dec153807b02090a6e3ba80db00b628bc2568a37067216142a682e30a3d0a4e14d82be82af02940ab41f187f607c2148c3f30801017e022805e80fb03741b9810300fa171411542818552022a13ec54d0ce909ee11f83c484c70bfc4cc41e583ca0e8c321424787d61aa2013c0270421087e2568a52843726f425689c28433036c21284fa84072a4454682d7132107ae1ac832883af190420b41b5836a2d0c0ea41b583aa2c74151841883670fd420c41a185d22712053c3a1014d04260bf8a7a817709fc13a82cd008a06ca053c6b102ce1a9203dc4e5076a0ddc053836f00f6028c05d80b906560bdc1d285b30ae209ec599847b060902ee053807b079602ec18a81ea814f0f2c335810905ea029a0c8ca3f149a067c4b2418f88e209140bdc0250ce105b61cd884e80af015c045414f85ca022a096c51d01f9021e1c6819080b7021c09683c3029e016c1404087810e080c1b384b3049e139c02e85c8810f021c0a7812d03560d9c0b583b302da057c2a580ff024217d410f416d8afa04b20a7c821077620e2096c37f0b9204b41e78366825b0dfc10185c9072e080c12883b3078604b41dd8127107504b612881271045021e40e83bb106900de020811d0b0e11c41228009006e0934266832708b1012e5218969032a291a01bc4710972161c02080e5054e17dc10c80370116012c227877505961c2a025c81f05961d2201bc471097209141ff8a4312d204b45218969006e06dc0778a47029e05b42988b750096021c525412d832a10f452340998012011a04ac087075d010609680410822025c2cf834b012a020c12882b903ae030c0188423167e02641b6412d84a2020c09683d28083010404ac06f012a027c0bd4041808209440d082b90186075a0bdc36d0589049e12c8083024e159c2a38557042615a412341278aca07dc0eb818f01fe129208fc21508061534203811582660bca088c0db02f60e12085c21b01150366131827c8147093c25884e500b9022e36987f701161f4427387ed01b60eec2c285d304262ce43f9854d027e11841da812701461c8c3ca83cf023e0c343f4408b8116200412c848501b61fb2051c1b707760a4c087408b89c61fdc04587bb01461b4c14881b50fa1022e085811108a61fec225876909c61b4c06c854b0a8a04542a8844104aa137c23a808b0ff904463f6810b09c62ccc15b87d1047e1eec3b486d301b2153409985450aa21fdc1dd80db0ba6169427d87f309220a9c35b83d708ea02d43fe811104aa1e54220847104fe1fea15bc7f709c61b4c0dac7ed00a70eec02940d98ada1fb2051c6d30e46)))) (q (q (ReplayFast.packedGroup 6 0x6bc03980390056102c0d384a116c6017c067808c8057009c00b8019011a02fc0154073804e0da4003831d03b206bc0278311064209f409e834f16c6078c0ed805f804e00ac208840b00c605340c287128057009c00b801903060d240c280630e25001e09e83690016139c00381db00e60934239809d06ca07640754007800e00ac01380e5023a0a3a015c2c909ce06940ba83a9086e0412003c007069a01cc15882c706660ab2003c09d00be04f41b4800b004e139c257845508de0cc41ad834b0172026c0d2803502e609c45b1816d0056106424d80ed03ce0e4c003402b804e139c0d283f900562d14147808d14f6045c03e8712813b04f41b480270626040c16381e105a204a203ec0f1037610a43a4405f827a0da40138323064a054405b82ad16420d340f18129015d01460ab85d88017009c072800b00be0b240ba805101922ccc04e821f00fa2ab204ec00b03b6002c02f82c902ea01dc0648b330322064c03e80a5086e0b0c5558aa90496266202fcb3301f201dc028800b004e039408e8a5306d2076c0b9819103aa017c147407d81ba16a40884051804e047403e81b1013a027c06484e7042615142aa805104b102d6205814c80a30144372409f8192037410985450a9a155409982ef0206027a050c6670215027e27380b4813b032440280dd004e0fda005c07d001606c4073400b80160324050806900de027404f865f0cb20aac06c81de8143002c12684e704f60cf413380a103721ef40d28077039a04642de81eb03a60d7c40740a1849a0cf412a80a101e61742050c0f30192201405081b881e7009c08e40e79512002e2588369035e0c74150824d067a099c273800b0349032601380e500ee009c34b811d0123015c4b2407d804e1d04048824d1032016c27380dd00fa19d40dc854d02660a0c1c1825504ca0dc411580f301fd02463d18b631072009c40c81ab0e8201dc06e816714920fe454e408f825e2012045c0b106f60322013c20706d2009a043c28b010e022c154408785b2277a013c0771512093c2738289040e021c0b281f7095e0c0c2258057004d021e103824f09ce0a0c043800906d212bc048829d0b862cc420580e7052203bc53d807704ee0c0c25b8147076e023a048c08709ce12bc1038369021602442eb825b00ee29ec1b4827701af04b4181409186d2042c1ca84e7095e12dc14f830300ee0a44238818d0271021e1038087053a2a140f7812d0255021e273824f05060a241038b5d010e2cc407380d6810f0ea415282c9049e139c14481db17222d740438419098e04c42b78090810f093c27382891722076c24e808702150a7e1b4829f096e0e54085429f86d20c0c0958aee840f139c257844b049e0264144820703b6003414f805d06862624542821d08550b664ed839f12f9055627381548133139c04c42d780ae07e40b38175133e12b44cc42cd89ce0e241c081550239065e4b2824914a1012e025816b832e05aa0a5c11d00ee00240a580e501990ab62dd836885530aa44bf4129855a04a2096c0571311019606d806502590b0e5a480f501860062131cad304922b32033ca7b00ce04d40e78262855b0cfc12582ac83bf093423981df039a0bc212cc103016b06cc12c83b101690ace1f482b281ff06cc07f42c185020e020dcc103037103ee4cc8a5d01f628fa03cc07702ce01e215ac149045a117a14fc24f053d09d613a82af867e0924156caf914de0e7c57a426384c6084404589cc84c7098c4e8428f851e293a155c47302060cba07fc0ff011103660b280d8855327941cf89e8854b12ec1d54173968605ca13ac27515f90a5e1e08281071104ae09582c0851f25941258a50851b015c4cc428b93da0d144c0427595fe0e7c5384273841e01da131c24916010986080809284b304040d9800681170b64045424b85ae022a124c2db01150876170808a84230b74045420f889e022a0fcc45101150796171808a83c30e6c5b740b187362cfa003c0b1000d02be05780068113022400341d387b6001a0e1c3a5000d050e1e4800682030ddc00340b387960402024c1430165004e24b801280230124008412b87fe04aa0dec2ab011506de2568a8680f701ec045419d82ea022c1a184b7014e098a0b5c961033a28ea079c4b1041e03ca090c16b0422152c2a281210aaa07920d9c3d7000d06c61b1808a83530c04045417388de0ad40d9416f8f4e07e43f1415f83f21ee20aac3b5000d024e04980068103020c0128473055e0784040852d05cd052621884a082532bc4576839f14d901e603c87a4822303743cd410f833201da009c49b0025041e2c183fc82070f1c00340a1820608aa033cafb033a2722003c067000e022c40b82a900b61754377400789ce041c1278807000e002402e4007820e022c3778827000e044440b40678fb6019c03b81cb0141043612c810e80cf209c045810700ce1e840208807052e041c03387a100822094086880680cf04a441981b704e6019c03b813782ce07ea094c4cf0141049e2d0835c824b0ab4045411182d20442083c6ef0116041c03b412387720cea08dc19514f5046620e828e821305fc08484ad148d0406128812681f3115459940a5809e10d42874063873a018c0b98a18805b016c0b580a4802300b400840d981ba04dc10a40c387b2130413a40a588d60cda051c143028a) (ReplayFast.packedGroup 6 0x9425781ff09861314033807d072a08e4106804f007501f611682bc80cf00941c681fe804b2a24000800708a6019c0128037086e08cc08584b70526067418182510bc900de003838f0a49009654480670002114c00682b5004a12dc1ca80ae804b2a2418180370049019e00084530686042c1c684530686042c21b84a9151200340f980a5008e01741964039827a00e2000c0011311016602c83691512036c047402580ee064c008c07300662a241e683028003019c03b8001002200941ca80911635009603b80670022015c5448303043a026a008ca890492042c0ff83ad004a2aac05c81950066004453d406780ee0004003813d00e6025c0008395071e143453d819300ce0664012807c81370ac41c882ed0796061c1308461090e162c1a98af28123001c048825e812f00e412f4089810e09240a78b09161e0e7c539408384ea022203ac4e301a1017e1b481a8800f01dc003812d0de5017606b8a88800f001c176807700be0f2c0418073012e01742398074812f114c0618b490269020e02f808308a6010402880330269020e021805c80bf0da454481b1060600ac402405d806605d405381230519014606180410a6a2ee2021c2b9058a025c14c8042806f05e40ba402f825a01da003c00706d22a2405d80c114f5001e028807705da03041e5800d000e011c041804108e612a40bb8067005e173a003ca7b006e00cc0d085ff026a064c02f805d08aa026c5a1841102fe199c003821b00fb2b841258ade80a30bb41e58b3301f203041cb809b006605cc03b819308220284271805106da01f40a940bb817601dc407817f0f7902ee0d882b700ed029e0ba80a7010a2a7a04cc09900ed02e60cf8ae0816b114c24040af88960be412481b6814b00cc082409f8ae2088c2bc409d844a0af200dc01b016a010a04dc46f08a9001e003815e80cf001c0334099800e05ba048c0071675023600382fa810b001c123400f800e003a03ec00704d501ee0038be080e7001c0e74071800e094a02fc00703f9017600381ec800b001c002404f800e191a025c0070fad00e6003826e806f001c1364035800e1b12019c007040900b60038240804f001c3c840258822071a011c11307cd004601280070065002e063834308160312004c07b089612b40db82f904962a12003c02300220934005800909ce047401684fd000e00d40be8102800f001c01684ad002211c401b800b023a039403b823f004e03040258165066a0a043de880f04e60422016c037005a0b2c1408125101900b6005811d0022002401681ae806f002c08e801100ee002434b80370e8a05a408f81250e520a6c10c403780ee001c005869700ae0474008824d01ca12b400484e708e213f44b4820f0e92009c016c5d10205004600580770022008c165871302ce1a5c02d82188047002c00fc11d00ee1cd4372833900ae147c2a640118016047403b801f042e153427c80110dca015c07e4011854e002c0038011023a039403b84ad0502008c02b821d0496079436c8a5514ae11bc13f81b48047002c008811d003e085c2a6813305de0a0427c800b023a008c07e86d88047002c2378036803f0a9c0088077000e12b40b281670b0e1e6c1408796802301dc091801102ea002c072801f023a07944b0401f800e05d400580e5095a290c213802d0335004600381750016039425680110046006401c8a43084e007c0cd4039800e002c0728077047e047407a816a8047002c072811d14810046005810705961442005c24f0012139c02d800b00ba02642d88011020e0cda008c00b0132001c00484e7049e017411f801100461ae437b86fb0d6604840b186fe8047002400584e70132093c02e85b100b6178a008c00b01320024273824f00ba01dc37987a305ae20d2005c03900461bcc005807d0ded002e011805b00ee002c2a2854d02660044359837d02b10046003823f0d721b94256800909ce0a1c2388143004e0b341b986f9054e0acc042400b800e08fc01186b90dca00e403b800909ce16e4359828708e2050c01386f900161634160400b894e01dc0bf837308e2154400580850882088406a80df07de0fc409d80108047001c11f804f0b2a04fc011856d0f81008e0278595027e008c2b68818804701dc0278595027e16e401c8007047e008c2b6879b08e2009c0608070804701dc01c802306d2015c14081b1053a275a011c077009e165409f80231039013e01c8073009e017c40e881900fb01dc00384ad06d206f40fc81b1053a2c1a039c007047e017c3e0404f807201dc0038009047e139c027828708e2050c01380c100e6171c0384073903201641774071903e05fc03b836900ae06c44d7404f8072013c3cd805f81b60a5a027c07702ce00e423682a28073016c12780770012139c40286d901b600e417784fb02860554230836b101a13f40ac879680731b6440280db060d00de0818007095a052a01ac007095a139c01b4027800e08fc05d400b800e12b410a857f0109001e27384af01e6009c07280770016001c10f400b804e0394005896510f2139c257821d032e293c1c68071147e143408d400b80ee0ea422582c9004e03cc072800b01221b92005c05b00161bdc015c05700c9002e0928114800f002c273813d000e0d94169824d03b600d2003c369000e09f418e82eb064204f4013804f03b2)) (q (ReplayFast.packedGroup 5 0x3c0b8808d07ca01ec27184b107ba054c1c88223050a0012007c001095a0094019800f031d009600084ad004a15c41c8838b00160082012c001095a089c010401d89c60a5200cc0e5023a28dc4af81a3144d0056000822701c100460078054801b0004258850d013a002e00084b1044e062c12e4007805a0002002c001095a0072000c001000a138c1ec800b01de12c40ae838b000e2a2400683dc800f000400884e3000a0f6407484b1000e002c59980ef02ba0e2c205820b03d209a4080808b0b86056c2078411055e0c6c104803300c6009a005c0010022138c00283d901d22ccc258801506d22a24005830300b2065a00ac007000200445998015000a12c420581a70c0a08e2002c02500220a74002800f00660064014817a804b004400c8025005e00a4082402f80022ccc00382d504660972014c001000e009400880170032005425881ad045e0f52013c7a30d661e6c0298026804b00042718011038e0a741538b33089612c41a182ed008e00f407d85b100f1006e05180b0802b004400a8029057e0094034806d00d600440008b3309620dd42378411011a0f2c2e6801b00c6061430340258052005415d8011804a034c008810b005e0004006836d016e04f41b484e309620e2c080808b00aa04a403883ec805f001c0008011021600340178037045a2ccc258815d029203ba01bc0011666090c12e402f8002001c01783d5047500be000800701ee00dc008810b001a0db405b802501a600bc0248055023900be000800d06da02dc09e83691666138c258800707da01c402a80b1038602f41cc83dd085a0722008c00109c60042012c00109c60094147801181520e4400885b3059e1222012c56f001200460008b3300ea10cc1c885b2801b0f7c1a885b280030bb4012800d000200e401d802f0022001c01f8a8906d2010c0c48231009a0fcc04a803c809b07a40034043800e07741ca8448807f0d84181803f07e6114c0288442807700e4012803b000100fe040803c807700bc003823b001a00ec2548453086e00f4023805e807b00cc053403b80ee001c11b845d0cca003425784830982130c262804d059e06fc0eb803d007601cc02e8043006500ee053807f02c100e65e680010072131412884af07b200cc0ba8435020900e60128001000e00ec01c823b046a1824301839304160e5405a810b01060c5c01f81c48073000421a8038807700040038025007605140a0823b046e10fc12b403b8002001c0068025007612a4229842d086a10cc065823b0c12042c0588393062e024c266831900bd00ee012800100760804003403b800200e621f81fe804b00e4003800d0002) (q (ReplayFast.packedGroup 4 0x1e00f800701ba07042b38005006a039403b827903ee0332003c697000b001406d805b000e17040044007800a047406d804b00b6001c128800b103a11c402080ab0219002e03b81cb0095001e00280db0006208a002c00700ee016c02b806501fa008c00f84f906c204bc2b58005079a2012003c07700562062001c003000d000625680008013012c2db804b00c21e6a002c04b0f36018413c4003800200140048003044e002c1c58570801300041c982290ae1000e002800f0732003400084ad0012000c00b81b30036071c1a180110041003e00080090006071c256838f047a005403b400d8002002400181c7095a006403b40098012001600084e309620e4405681f5044615c2001c00f003a138c258840d0826184406380250162000c1b48321063a015403884cc80070004007840d004a011400684b10c22007400284ad016200a4013800104e6000c2568379071a0e2c0098031010e02240f8821101322b9a014c0010962003c2068611003a00940588045001a00142568029071a0e2c2b880870112089c131810f15d100a6000800f081a001425680278af208940718076804b00040d98101013d0036258806f0b7a0a640b6810103a10016000800f095a12c4019808d02e20914009800d000a06041f981d0800b00042568033048a) (ReplayFast.packedGroup 2 0x40048003000a1bfc00386b300ee021409b4007800e11c400280030dfe016c00486fb0016010412882df0219002e00280030dfe002408e85de8013001401a4007800a1b9437b8203000e1b641e08126800f001437b80030dfe080c01a8007010a07ea003c0050006001c37f80b30069))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19959 : (runProg 6 (evenMask 217) (s19959,get4 s19959 0) p19959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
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
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h30 h56 h64 h68 h76 h80 h84 h87 h90 h93 h107 h108 h117 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u124 (R u108 (R u107 Z2271 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2274 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2276 107) 108) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u107 Z3047 107) 121) 124)
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s19959 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5706 u56 56) u100 100) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1222,Z6931,Z1222,Z1222⟩,(R Z2581 u58 58),(R (R (R Z4038 u56 56) u76 76) u120 120)⟩,⟨⟨Z291,Z6152,Z291,Z291⟩,⟨(R Z1653 u80 80),(R (R Z7442 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2851,(R Z4718 u117 117)⟩,⟨⟨Z606,Z6464,Z606,Z606⟩,⟨(R Z1923 u117 117),(R Z7761 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3372,(R Z4904 u84 84)⟩,⟨⟨Z938,(R Z6777 u68 68),Z938,Z938⟩,(R (R Z2157 u44 44) u58 58),Z3663,(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z5783 u56 56) u106 106) u117 117) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1365 u25 25) u28 28),(R (R Z7038 u16 16) u80 80),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,Z2620,(R (R Z4152 u84 84) u106 106)⟩,⟨⟨(R u71 Z327 71),Z6240,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u65 Z1700 65),Z7513,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R u121 Z2964 121) u122 122) u123 123),(R (R Z4760 u76 76) u84 84)⟩,⟨⟨Z683,(R Z6544 u28 28),Z683,Z683⟩,Z1963,Z3439,(R (R Z4992 u100 100) u106 106)⟩,⟨⟨Z983,(R Z6806 u68 68),Z983,Z983⟩,(R Z2318 u61 61),Z3756,(R (R Z5289 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5867 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z7087,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R Z2660 u123 123),(R Z4322 u100 100)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z6312 u16 16) u28 28) u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1763 u106 106),(R Z7591 u28 28),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u126 Z3201 126),(R Z4832 u76 76)⟩,⟨⟨(R u71 Z742 71),Z6656,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1992 7),Z3531,(R (R (R Z5039 u56 56) u112 112) u120 120)⟩,⟨⟨(R Z1098 u30 30),(R Z6832 u68 68),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u62 Z2365 62),Z3823,(R (R (R Z5470 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6052,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u29 Z1569 29),(R (R Z7295 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2772,(R Z4587 u106 106)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6384,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1831,(R Z7690 u28 28),Z1831,Z1831⟩,(R Z3260 u123 123),(R (R Z4863 u76 76) u106 106)⟩,⟨⟨(R u65 Z854 65),(R Z6734 u68 68),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2030,Z3610,(R (R (R Z5124 u56 56) u84 84) u120 120)⟩,⟨⟨Z1128,(R Z6867 u68 68),Z1128,Z1128⟩,(R u107 Z2446 107),Z3880,(R (R Z5640 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5731,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z6939 u16 16) u80 80),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,(R Z2586 u58 58),Z4064⟩,⟨⟨Z297,Z6180,Z297,Z297⟩,⟨(R Z1658 u80 80),(R (R (R Z7448 u16 16) u28 28) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z4734 u76 76)⟩,⟨⟨Z629,Z6484,Z629,Z629⟩,⟨Z1928,Z7821,Z1928,Z1928⟩,Z3382,(R (R Z4917 u84 84) u117 117)⟩,⟨⟨Z958,(R (R (R (R Z6783 u16 16) u28 28) u68 68) u80 80),Z958,Z958⟩,(R (R Z2162 u44 44) u58 58),Z3677,(R (R (R Z5191 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5828 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1373,(R (R Z7069 u16 16) u80 80),Z1373,Z1373⟩,Z2632,(R Z4172 u84 84)⟩,⟨⟨Z334,(R Z6256 u28 28),Z334,Z334⟩,⟨Z1723,(R Z7523 u28 28),Z1723,Z1723⟩,(R u124 (R u108 Z3114 108) 124),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120)⟩,⟨⟨(R Z700 u80 80),Z6572,(R Z700 u80 80),(R Z700 u80 80)⟩,Z1971,Z3452,(R (R Z5009 u56 56) u120 120)⟩,⟨⟨Z1023,(R Z6810 u68 68),Z1023,Z1023⟩,Z2342,Z3763,(R (R (R Z5307 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5972 u16 16) u68 68) u80 80),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z7108 u28 28),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,(R Z2665 u123 123),(R (R Z4360 u56 56) u120 120)⟩,⟨⟨(R u65 Z424 65),(R (R Z6332 u16 16) u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1788,Z7612,Z1788,Z1788⟩,(R u126 Z3208 126),(R (R Z4838 u76 76) u100 100)⟩,⟨⟨(R u71 Z749 71),Z6688,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1997 7),Z3566,(R (R Z5048 u56 56) u120 120)⟩,⟨⟨Z1108,(R (R Z6841 u28 28) u68 68),Z1108,Z1108⟩,(R u126 Z2384 126),Z3839,(R (R Z5490 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6076,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1598,Z7309,Z1598,Z1598⟩,(R u62 Z2789 62),Z4647⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z6408,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1873,Z7725,Z1873,Z1873⟩,Z3318,(R Z4877 u76 76)⟩,⟨⟨(R u26 Z879 26),(R Z6746 u68 68),(R u26 Z879 26),(R u26 Z879 26)⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3616,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120)⟩,⟨⟨(R u7 Z1139 7),(R Z6875 u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2507,Z3886,(R (R (R Z5660 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5749 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z6964,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,Z2602,(R Z4096 u112 112)⟩,⟨⟨(R u7 Z315 7),(R Z6196 u28 28),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u1 Z1672 1),(R (R Z7472 u16 16) u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2945 57),(R Z4745 u76 76)⟩,⟨⟨(R Z650 u93 93),Z6500,(R Z650 u93 93),(R Z650 u93 93)⟩,Z1951,Z3388,Z4931⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R (R Z6791 u16 16) u68 68) u80 80),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,(R u108 (R u107 Z2220 107) 108),Z3710,(R (R Z5244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5834 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1381,(R (R Z7073 u16 16) u80 80),Z1381,Z1381⟩,Z2643,(R Z4187 u84 84)⟩,⟨⟨(R u7 Z341 7),Z6272,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1734,Z7538,Z1734,Z1734⟩,(R u126 (R u121 Z3151 121) 126),(R Z4778 u76 76)⟩,⟨⟨(R Z704 u80 80),Z6592,(R Z704 u80 80),(R Z704 u80 80)⟩,Z1975,Z3488,(R Z5016 u106 106)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z6815 u68 68),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,Z2347,Z3780,(R Z5436 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5992 u28 28) u68 68),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u126 Z1546 126),(R Z7130 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2682,(R (R Z4474 u100 100) u106 106)⟩,⟨⟨Z436,Z6352,Z436,Z436⟩,⟨(R Z1814 u100 100),Z7622,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3228,(R (R (R Z4845 u76 76) u100 100) u117 117)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z6716 u16 16) u68 68) u80 80),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2013 71),Z3572,(R (R Z5063 u84 84) u106 106)⟩,⟨⟨Z1116,(R (R Z6846 u28 28) u68 68),Z1116,Z1116⟩,Z2425,Z3868,(R (R (R Z5595 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z6112 u16 16) u80 80),Z247,Z247⟩,⟨(R (R Z1605 u87 87) u93 93),(R Z7357 u28 28),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,(R u126 Z2816 126),(R (R Z4683 u56 56) u120 120)⟩,⟨⟨(R Z515 u43 43),Z6424,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1895,(R Z7745 u28 28),Z1895,Z1895⟩,Z3326,(R Z4882 u76 76)⟩,⟨⟨Z909,(R Z6758 u68 68),Z909,Z909⟩,Z2083,Z3632,(R (R Z5151 u84 84) u106 106)⟩,⟨⟨(R u7 Z1146 7),Z6887,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u57 Z2522 57),(R (R Z3980 u76 76) u84 84),(R (R Z5683 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5771 u56 56) u106 106) u112 112) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1341,(R Z6982 u28 28),Z1341,Z1341⟩,(R Z2611 u122 122),(R Z4140 u84 84)⟩,⟨⟨(R u71 Z320 71),Z6216,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z1692 65),Z7499,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2960 121),(R Z4750 u76 76)⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z6516,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,Z1956,Z3427,Z4965⟩,⟨⟨Z976,(R (R Z6796 u28 28) u68 68),Z976,Z976⟩,(R (R u107 Z2241 107) u123 123),Z3741,(R Z5271 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z5847 u56 56) u112 112) u117 117) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1391 u123 123),(R (R Z7081 u16 16) u80 80),(R Z1391 u123 123),(R Z1391 u123 123)⟩,Z2651,Z4236⟩,⟨⟨(R u71 Z370 71),(R (R Z6296 u16 16) u80 80),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z7578 u28 28),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R u126 Z3195 126),(R (R (R Z4810 u56 56) u76 76) u120 120)⟩,⟨⟨(R u7 Z720 7),Z6632,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1984 7),Z3505,(R Z5029 u112 112)⟩,⟨⟨Z1077,(R Z6820 u68 68),Z1077,Z1077⟩,(R u62 Z2358 62),Z3801,(R (R Z5440 u56 56) u120 120)⟩⟩,⟨⟨⟨Z162,(R Z6020 u68 68),Z162,Z162⟩,⟨(R u29 Z1557 29),(R (R (R Z7192 u16 16) u28 28) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2735,(R (R Z4544 u56 56) u120 120)⟩,⟨⟨Z453,Z6368,Z453,Z453⟩,⟨Z1824,(R Z7651 u28 28),Z1824,Z1824⟩,(R (R Z3234 u61 61) u64 64),(R (R (R Z4856 u56 56) u76 76) u120 120)⟩,⟨⟨(R u65 Z847 65),(R Z6720 u68 68),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2021 71),Z3593,(R Z5072 u84 84)⟩,⟨⟨Z1124,(R Z6861 u68 68),Z1124,Z1124⟩,(R u107 Z2440 107),Z3876,(R Z5616 u106 106)⟩⟩,⟨⟨⟨Z271,(R Z6132 u28 28),Z271,Z271⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z7412 u16 16) u80 80),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,Z2837,Z4707⟩,⟨⟨(R Z540 u76 76),Z6448,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1919,(R Z7751 u28 28),Z1919,Z1919⟩,Z3337,(R (R (R Z4895 u56 56) u76 76) u120 120)⟩,⟨⟨(R Z915 u90 90),(R Z6766 u68 68),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u121 (R u107 Z2123 107) 121),Z3647,(R (R Z5168 u84 84) u117 117)⟩,⟨⟨Z1193,Z6920,Z1193,Z1193⟩,(R u121 Z2547 121),(R (R Z4004 u76 76) u100 100),(R (R (R Z5695 u56 56) u100 100) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5710 u106 106) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z6934 u16 16) u80 80),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,(R Z2582 u58 58),(R Z4048 u76 76)⟩,⟨⟨Z293,Z6168,Z293,Z293⟩,⟨(R Z1655 u80 80),(R (R (R Z7444 u16 16) u28 28) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2868,(R Z4719 u117 117)⟩,⟨⟨(R u29 Z609 29),Z6468,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1924,Z7798,Z1924,Z1924⟩,Z3375,(R Z4908 u84 84)⟩,⟨⟨Z940,(R (R (R Z6779 u16 16) u68 68) u80 80),Z940,Z940⟩,(R (R Z2159 u44 44) u58 58),Z3665,(R (R (R Z5184 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5787 u56 56) u106 106) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1368,(R (R Z7053 u16 16) u80 80),Z1368,Z1368⟩,Z2623,(R Z4160 u84 84)⟩,⟨⟨(R u71 Z329 71),Z6244,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u65 Z1701 65),Z7515,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3029 57),(R (R (R Z4761 u76 76) u84 84) u112 112)⟩,⟨⟨Z686,(R Z6548 u28 28),Z686,Z686⟩,Z1965,Z3443,(R (R (R Z4999 u56 56) u100 100) u120 120)⟩,⟨⟨Z986,(R Z6807 u68 68),Z986,Z986⟩,(R Z2320 u61 61),Z3759,(R (R (R Z5295 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5870 u56 56) u117 117) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1461 29),Z7093,(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R Z2661 u123 123),(R Z4332 u106 106)⟩,⟨⟨(R u65 Z418 65),(R (R Z6316 u16 16) u80 80),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z7592 u28 28),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,(R u126 Z3202 126),(R (R Z4834 u76 76) u117 117)⟩,⟨⟨(R u71 Z745 71),Z6664,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1993 7),Z3545,(R Z5041 u112 112)⟩,⟨⟨(R Z1101 u30 30),(R Z6837 u68 68),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u62 Z2367 62),Z3824,(R Z5472 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6056,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1578,(R (R (R Z7297 u16 16) u28 28) u80 80),Z1578,Z1578⟩,(R u62 Z2777 62),(R Z4636 u117 117)⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z6392,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1834,(R Z7695 u28 28),Z1834,Z1834⟩,(R u126 (R u124 Z3291 124) 126),(R (R (R Z4864 u76 76) u106 106) u117 117)⟩,⟨⟨(R u65 Z856 65),(R Z6735 u68 68),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2041,Z3611,(R (R Z5127 u84 84) u100 100)⟩,⟨⟨(R u7 Z1132 7),(R Z6868 u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2451 u112 112),Z3881,(R (R Z5644 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5735 u56 56) u112 112) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1276 121),(R (R Z6940 u16 16) u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2589,(R Z4076 u100 100)⟩,⟨⟨(R u7 Z304 7),Z6184,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1659,(R (R Z7461 u16 16) u80 80),Z1659,Z1659⟩,(R (R (R Z2875 u87 87) u117 117) u120 120),(R Z4738 u76 76)⟩,⟨⟨Z632,Z6488,Z632,Z632⟩,⟨Z1931,Z7822,Z1931,Z1931⟩,Z3384,(R (R (R Z4918 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R (R Z6785 u16 16) u68 68) u80 80),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,(R u108 (R u107 Z2216 107) 108),Z3689,Z5209⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5829 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1375,(R (R Z7070 u16 16) u80 80),Z1375,Z1375⟩,Z2635,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩,⟨⟨(R u7 Z335 7),Z6260,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1724,(R Z7524 u28 28),Z1724,Z1724⟩,(R u124 (R u108 Z3116 108) 124),(R (R Z4767 u76 76) u84 84)⟩,⟨⟨(R Z701 u80 80),Z6576,(R Z701 u80 80),(R Z701 u80 80)⟩,Z1972,Z3454,(R Z5013 u106 106)⟩,⟨⟨(R u29 Z1032 29),(R Z6811 u68 68),(R u29 Z1032 29),(R u29 Z1032 29)⟩,Z2344,Z3764,(R Z5309 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5976 u68 68),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z7116,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,Z2666,Z4448⟩,⟨⟨(R u65 Z428 65),(R (R Z6340 u16 16) u80 80),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1790 u43 43),Z7613,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u126 Z3209 126),(R (R (R Z4839 u76 76) u100 100) u106 106)⟩,⟨⟨(R u71 Z751 71),Z6708,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2007 71),Z3568,(R (R (R Z5051 u56 56) u117 117) u120 120)⟩,⟨⟨Z1110,(R (R Z6842 u28 28) u68 68),Z1110,Z1110⟩,(R u126 Z2394 126),Z3854,(R (R (R Z5491 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6084,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1600 u87 87) u93 93),Z7325,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,(R u62 Z2790 62),Z4648⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z6412 u28 28),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1876,(R Z7741 u28 28),Z1876,Z1876⟩,Z3319,(R Z4878 u76 76)⟩,⟨⟨(R u26 Z882 26),(R Z6748 u68 68),(R u26 Z882 26),(R u26 Z882 26)⟩,(R (R Z2080 u112 112) u120 120),Z3618,(R (R Z5138 u84 84) u106 106)⟩,⟨⟨(R u7 Z1141 7),(R Z6876 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2512 57),(R Z3975 u76 76),(R (R Z5664 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5751 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z6972 u28 28),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,Z2605,(R (R Z4111 u56 56) u120 120)⟩,⟨⟨(R u7 Z317 7),Z6200,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u1 Z1677 1),(R (R Z7481 u16 16) u80 80),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z4746 u76 76)⟩,⟨⟨(R Z651 u93 93),Z6504,(R Z651 u93 93),(R Z651 u93 93)⟩,Z1952,Z3390,(R (R Z4934 u56 56) u120 120)⟩,⟨⟨Z971,(R Z6793 u68 68),Z971,Z971⟩,(R u108 (R u107 Z2222 107) 108),Z3713,Z5246⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5836 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1384,(R (R Z7075 u16 16) u80 80),Z1384,Z1384⟩,Z2645,(R Z4188 u84 84)⟩,⟨⟨(R u7 Z344 7),Z6276,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1735,(R Z7568 u28 28),Z1735,Z1735⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R Z4781 u56 56) u76 76) u120 120)⟩,⟨⟨Z705,Z6596,Z705,Z705⟩,Z1976,Z3498,(R (R Z5017 u106 106) u117 117)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z6816 u68 68),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2348,Z3783,Z5437⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6004 u68 68),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z7132 u28 28),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,(R u124 Z2694 124),(R Z4484 u100 100)⟩,⟨⟨Z440,Z6356,Z440,Z440⟩,⟨Z1819,Z7625,Z1819,Z1819⟩,Z3231,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120)⟩,⟨⟨(R u65 Z840 65),(R Z6717 u68 68),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2016 71),Z3574,(R Z5068 u84 84)⟩,⟨⟨Z1119,(R Z6849 u68 68),Z1119,Z1119⟩,(R Z2427 u43 43),Z3873,(R (R Z5605 u56 56) u120 120)⟩⟩,⟨⟨⟨Z268,Z6120,Z268,Z268⟩,⟨Z1606,Z7381,Z1606,Z1606⟩,(R u126 Z2818 126),Z4692⟩,⟨⟨(R Z518 u43 43),Z6428,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1897,(R Z7747 u28 28),Z1897,Z1897⟩,Z3328,(R (R (R (R Z4886 u56 56) u76 76) u112 112) u120 120)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6761 u68 68),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u57 Z2089 57),Z3642,(R (R (R Z5153 u84 84) u106 106) u117 117)⟩,⟨⟨(R u7 Z1148 7),Z6889,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2535 121),(R Z3984 u76 76),(R (R (R Z5684 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5773 u106 106) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1358,(R Z6994 u28 28),Z1358,Z1358⟩,(R Z2612 u122 122),(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u71 Z322 71),Z6224,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1694 65),Z7501,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2961 121),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z6524,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,Z1957,Z3428,(R Z4981 u106 106)⟩,⟨⟨Z977,(R Z6797 u68 68),Z977,Z977⟩,Z2295,Z3752,(R (R (R Z5274 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5851 u56 56) u112 112) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1392 u123 123),Z7082,(R Z1392 u123 123),(R Z1392 u123 123)⟩,Z2652,(R (R Z4243 u56 56) u120 120)⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R Z6300 u16 16) u80 80),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R (R Z1760 u100 100) u106 106),Z7581,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u126 Z3197 126),(R Z4812 u76 76)⟩,⟨⟨(R u7 Z722 7),Z6636,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1986 7),Z3512,(R (R Z5033 u56 56) u120 120)⟩,⟨⟨Z1079,(R Z6822 u68 68),Z1079,Z1079⟩,(R u62 Z2360 62),Z3803,(R (R (R Z5451 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨Z163,Z6040,Z163,Z163⟩,⟨Z1560,Z7204,Z1560,Z1560⟩,(R Z2740 u61 61),(R Z4559 u106 106)⟩,⟨⟨(R u26 Z456 26),Z6372,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1825,Z7672,Z1825,Z1825⟩,Z3257,(R (R Z4860 u76 76) u106 106)⟩,⟨⟨(R u65 Z849 65),(R Z6722 u68 68),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2022 71),Z3595,(R (R Z5098 u84 84) u117 117)⟩,⟨⟨Z1125,(R Z6863 u68 68),Z1125,Z1125⟩,Z2441,Z3877,(R (R Z5629 u56 56) u120 120)⟩⟩,⟨⟨⟨Z288,Z6136,Z288,Z288⟩,⟨Z1637,(R (R (R Z7413 u16 16) u28 28) u80 80),Z1637,Z1637⟩,Z2839,Z4708⟩,⟨⟨Z548,Z6452,Z548,Z548⟩,⟨(R Z1920 u117 117),(R Z7752 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3351,(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z6769 u28 28) u68 68),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u121 (R u107 Z2125 107) 121),Z3649,(R (R (R Z5169 u56 56) u84 84) u120 120)⟩,⟨⟨Z1203,Z6923,Z1203,Z1203⟩,(R u121 Z2548 121),(R (R Z4012 u76 76) u106 106),(R (R (R Z5699 u56 56) u100 100) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5714 u56 56) u106 106) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z6936 u16 16) u28 28) u80 80),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,(R Z2584 u58 58),(R Z4052 u84 84)⟩,⟨⟨Z294,Z6172,Z294,Z294⟩,⟨(R Z1656 u80 80),(R (R (R Z7445 u16 16) u28 28) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R Z2872 u117 117) u120 120),(R Z4720 u117 117)⟩,⟨⟨(R u29 Z615 29),Z6472,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1926,Z7801,Z1926,Z1926⟩,Z3378,(R (R Z4911 u84 84) u106 106)⟩,⟨⟨Z942,(R (R (R Z6780 u16 16) u68 68) u80 80),Z942,Z942⟩,(R (R Z2160 u44 44) u58 58),Z3666,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5820 u56 56) u112 112) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1369,Z7055,Z1369,Z1369⟩,Z2625,(R Z4168 u84 84)⟩,⟨⟨(R u71 Z331 71),Z6248,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1704 65),Z7516,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3031 57),(R (R Z4762 u76 76) u84 84)⟩,⟨⟨Z687,(R Z6552 u28 28),Z687,Z687⟩,Z1966,Z3446,(R Z5002 u106 106)⟩,⟨⟨Z989,(R (R Z6808 u28 28) u68 68),Z989,Z989⟩,Z2336,Z3760,(R (R Z5300 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5956 u68 68),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z7096,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,(R Z2663 u123 123),Z4340⟩,⟨⟨(R u65 Z421 65),(R (R Z6324 u16 16) u80 80),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1765,(R Z7595 u28 28),Z1765,Z1765⟩,(R u126 Z3203 126),(R (R (R Z4835 u56 56) u76 76) u120 120)⟩,⟨⟨(R u71 Z746 71),Z6672,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1995 7),Z3563,(R (R Z5044 u56 56) u120 120)⟩,⟨⟨Z1103,(R (R Z6839 u28 28) u68 68),Z1103,Z1103⟩,(R u62 Z2368 62),Z3830,(R Z5484 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6060,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1586,(R (R Z7298 u16 16) u80 80),Z1586,Z1586⟩,(R u62 Z2780 62),(R (R Z4640 u56 56) u120 120)⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z6400,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1837,(R Z7696 u28 28),Z1837,Z1837⟩,(R u126 Z3294 126),(R (R (R (R Z4865 u56 56) u76 76) u106 106) u120 120)⟩,⟨⟨Z864,(R (R Z6738 u28 28) u68 68),Z864,Z864⟩,(R Z2053 u56 56),Z3613,(R (R (R Z5128 u84 84) u100 100) u106 106)⟩,⟨⟨(R u7 Z1135 7),(R Z6869 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R (R Z2477 u16 16) u44 44) u64 64),Z3882,Z5646⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5740 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1277 121),Z6948,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2596,(R Z4083 u106 106)⟩,⟨⟨(R u7 Z311 7),Z6188,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u1 Z1663 1),(R (R Z7466 u16 16) u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2876 u87 87) u120 120),(R (R Z4739 u76 76) u100 100)⟩,⟨⟨(R Z646 u93 93),Z6492,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1943,Z7825,Z1943,Z1943⟩,Z3385,(R Z4920 u84 84)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R (R Z6786 u16 16) u68 68) u80 80),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,(R u108 (R u107 Z2217 107) 108),Z3707,(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5831,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1378,(R (R Z7071 u16 16) u80 80),Z1378,Z1378⟩,Z2640,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩,⟨⟨(R u7 Z338 7),Z6264,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1726,(R Z7526 u28 28),Z1726,Z1726⟩,(R u124 (R u108 Z3117 108) 124),(R Z4771 u76 76)⟩,⟨⟨(R Z702 u80 80),Z6580,(R Z702 u80 80),(R Z702 u80 80)⟩,Z1973,Z3456,(R (R Z5014 u106 106) u112 112)⟩,⟨⟨(R u29 Z1038 29),(R Z6812 u68 68),(R u29 Z1038 29),(R u29 Z1038 29)⟩,Z2345,Z3775,(R Z5433 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5980 u68 68),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u126 Z1541 126),(R Z7118 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2670,Z4452⟩,⟨⟨(R u65 Z430 65),(R (R Z6344 u16 16) u80 80),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1791 u43 43),Z7616,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u126 (R Z3210 u122 122) 126),(R (R Z4841 u76 76) u100 100)⟩,⟨⟨Z811,Z6712,Z811,Z811⟩,(R u71 Z2010 71),Z3569,(R Z5053 u117 117)⟩,⟨⟨Z1113,(R (R Z6843 u28 28) u68 68),Z1113,Z1113⟩,Z2401,Z3861,Z5502⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6092,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1601 u87 87) u93 93),(R Z7354 u28 28),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,(R u62 Z2792 62),(R (R (R Z4663 u56 56) u112 112) u120 120)⟩,⟨⟨Z493,Z6416,Z493,Z493⟩,⟨Z1893,(R Z7742 u28 28),Z1893,Z1893⟩,Z3322,(R (R Z4879 u76 76) u117 117)⟩,⟨⟨Z887,(R Z6751 u68 68),Z887,Z887⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3619,(R Z5142 u84 84)⟩,⟨⟨(R u7 Z1143 7),(R Z6881 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z2518 57),(R Z3976 u76 76),(R (R (R (R Z5669 u56 56) u100 100) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5761 u106 106) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z6973,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,(R Z2607 u122 122),(R Z4124 u84 84)⟩,⟨⟨(R u71 Z318 71),Z6208,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u1 Z1678 1),Z7490,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u121 Z2958 121),(R (R Z4747 u76 76) u117 117)⟩,⟨⟨Z652,Z6508,Z652,Z652⟩,Z1953,Z3422,Z4953⟩,⟨⟨Z973,(R Z6794 u68 68),Z973,Z973⟩,(R u108 (R u107 Z2224 107) 108),Z3715,(R (R (R Z5255 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5840 u56 56) u112 112) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1389 u123 123),(R (R Z7076 u16 16) u80 80),(R Z1389 u123 123),(R Z1389 u123 123)⟩,Z2646,Z4203⟩,⟨⟨(R u71 Z363 71),Z6284,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1744,Z7571,Z1744,Z1744⟩,(R u62 Z3191 62),(R Z4800 u76 76)⟩,⟨⟨(R u7 Z716 7),Z6600,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1977,Z3501,(R (R (R Z5018 u56 56) u106 106) u120 120)⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z6817 u68 68),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,(R u62 Z2351 62),Z3787,Z5438⟩⟩,⟨⟨⟨Z160,(R Z6008 u68 68),Z160,Z160⟩,⟨Z1553,Z7156,Z1553,Z1553⟩,(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z4496 u100 100)⟩,⟨⟨(R u26 Z450 26),Z6360,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1821,(R Z7633 u28 28),Z1821,Z1821⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4849 u76 76) u106 106)⟩,⟨⟨(R u65 Z843 65),(R Z6718 u68 68),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2018 71),Z3589,(R (R Z5069 u84 84) u117 117)⟩,⟨⟨Z1121,(R Z6856 u68 68),Z1121,Z1121⟩,(R u107 Z2438 107),Z3874,(R (R Z5610 u106 106) u112 112)⟩⟩,⟨⟨⟨Z269,Z6124,Z269,Z269⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7398 u16 16) u80 80),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2825,(R (R Z4698 u56 56) u120 120)⟩,⟨⟨(R Z519 u43 43),Z6432,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1899,(R Z7748 u28 28),Z1899,Z1899⟩,Z3331,(R (R Z4890 u76 76) u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z6764 u16 16) u68 68) u80 80),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u57 Z2093 57),Z3644,(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120)⟩,⟨⟨(R u7 Z1149 7),Z6890,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2541 121),(R Z3992 u76 76),(R Z5686 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5776 u56 56) u106 106) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1359,(R Z7000 u28 28),Z1359,Z1359⟩,Z2613,(R Z4148 u84 84)⟩,⟨⟨(R u71 Z324 71),Z6232,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u65 Z1695 65),(R Z7502 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2962 121),(R (R (R Z4756 u76 76) u84 84) u100 100)⟩,⟨⟨(R Z677 u30 30),Z6532,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1961,Z3433,(R Z4984 u112 112)⟩,⟨⟨Z980,(R Z6799 u68 68),Z980,Z980⟩,Z2308,Z3753,Z5287⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1393 u123 123),Z7084,(R Z1393 u123 123),(R Z1393 u123 123)⟩,Z2655,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨Z387,(R (R Z6304 u16 16) u80 80),Z387,Z387⟩,⟨(R Z1761 u100 100),Z7586,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u126 Z3198 126),(R (R Z4826 u76 76) u100 100)⟩,⟨⟨(R u7 Z723 7),Z6644,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1987 7),Z3519,(R Z5037 u112 112)⟩,⟨⟨Z1082,(R (R Z6829 u28 28) u68 68),Z1082,Z1082⟩,(R u62 Z2362 62),Z3806,(R (R Z5461 u56 56) u120 120)⟩⟩,⟨⟨⟨Z164,(R (R Z6044 u16 16) u80 80),Z164,Z164⟩,⟨(R u29 Z1564 29),(R Z7205 u28 28),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2741 u61 61),(R (R (R Z4579 u56 56) u106 106) u120 120)⟩,⟨⟨(R u26 Z459 26),Z6376,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1828,(R Z7688 u28 28),Z1828,Z1828⟩,(R Z3258 u123 123),(R (R (R Z4861 u76 76) u106 106) u112 112)⟩,⟨⟨(R u65 Z851 65),(R Z6724 u68 68),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2023 71),Z3596,(R Z5101 u84 84)⟩,⟨⟨Z1126,(R Z6864 u68 68),Z1126,Z1126⟩,Z2443,Z3878,Z5631⟩⟩,⟨⟨⟨Z289,Z6144,Z289,Z289⟩,⟨Z1643,(R (R Z7418 u16 16) u80 80),Z1643,Z1643⟩,Z2842,(R (R (R Z4711 u56 56) u117 117) u120 120)⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z6456 u28 28),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R Z1921 u117 117),(R Z7754 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3353,(R (R Z4900 u76 76) u117 117)⟩,⟨⟨Z917,(R Z6772 u68 68),Z917,Z917⟩,(R u121 Z2126 121),Z3651,(R Z5171 u84 84)⟩,⟨⟨(R Z1205 u56 56),Z6926,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R Z2556 u117 117),(R Z4019 u76 76),(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5729 u56 56) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z6937 u16 16) u80 80),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,(R Z2585 u58 58),Z4056⟩,⟨⟨Z296,(R (R Z6176 u16 16) u80 80),Z296,Z296⟩,⟨(R Z1657 u80 80),(R (R (R Z7446 u16 16) u28 28) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R Z4727 u56 56) u120 120)⟩,⟨⟨Z621,Z6476,Z621,Z621⟩,⟨Z1927,Z7810,Z1927,Z1927⟩,Z3380,(R Z4915 u84 84)⟩,⟨⟨Z943,(R (R (R Z6782 u16 16) u68 68) u80 80),Z943,Z943⟩,(R Z2161 u58 58),Z3668,(R (R Z5189 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5825 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1372,(R (R Z7068 u16 16) u80 80),Z1372,Z1372⟩,Z2630,(R Z4171 u84 84)⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z6252,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1712,Z7520,Z1712,Z1712⟩,(R u57 Z3033 57),(R (R (R Z4764 u76 76) u84 84) u117 117)⟩,⟨⟨(R Z699 u80 80),(R Z6560 u28 28),(R Z699 u80 80),(R Z699 u80 80)⟩,Z1968,Z3451,(R Z5005 u112 112)⟩,⟨⟨(R Z996 u28 28),(R Z6809 u68 68),(R Z996 u28 28),(R Z996 u28 28)⟩,Z2339,Z3762,(R (R Z5304 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5960 u68 68),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z7105,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,(R Z2664 u123 123),(R Z4354 u117 117)⟩,⟨⟨(R u65 Z422 65),(R (R Z6328 u16 16) u80 80),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1787 u43 43),(R Z7596 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u126 Z3207 126),(R Z4837 u76 76)⟩,⟨⟨(R u71 Z748 71),Z6680,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1996 7),Z3564,Z5046⟩,⟨⟨Z1105,(R (R Z6840 u28 28) u68 68),Z1105,Z1105⟩,(R u126 Z2382 126),Z3833,Z5487⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6068,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1589,(R (R Z7300 u16 16) u80 80),Z1589,Z1589⟩,(R u62 Z2781 62),Z4646⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z6404,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1871,Z7713,Z1871,Z1871⟩,(R u126 (R u124 Z3303 124) 126),(R (R Z4867 u76 76) u106 106)⟩,⟨⟨(R u26 Z875 26),(R Z6741 u68 68),(R u26 Z875 26),(R u26 Z875 26)⟩,(R Z2054 u56 56),Z3615,(R (R Z5132 u84 84) u100 100)⟩,⟨⟨(R u7 Z1137 7),(R Z6872 u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R (R Z2480 u16 16) u44 44) u64 64),Z3883,(R (R (R Z5647 u56 56) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5744 u56 56) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z6949 u28 28),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2598,(R Z4084 u106 106)⟩,⟨⟨(R u7 Z314 7),Z6192,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u1 Z1666 1),(R (R Z7469 u16 16) u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2877 u87 87) u117 117),(R (R Z4744 u76 76) u112 112)⟩,⟨⟨(R Z649 u93 93),(R Z6496 u28 28),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1948,Z7830,Z1948,Z1948⟩,Z3386,(R Z4927 u106 106)⟩,⟨⟨(R Z967 u84 84),(R (R (R Z6788 u16 16) u68 68) u80 80),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u108 (R u107 Z2219 107) 108),Z3708,Z5221⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1379,(R (R (R Z7072 u16 16) u28 28) u80 80),Z1379,Z1379⟩,Z2642,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨(R u7 Z340 7),Z6268,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1729,(R Z7529 u28 28),Z1729,Z1729⟩,(R u124 (R (R Z3119 u122 122) u123 123) 124),(R (R Z4774 u76 76) u106 106)⟩,⟨⟨Z703,Z6584,Z703,Z703⟩,Z1974,Z3458,(R Z5015 u106 106)⟩,⟨⟨Z1046,(R Z6813 u68 68),Z1046,Z1046⟩,Z2346,Z3778,Z5435⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5984 u68 68),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u126 Z1542 126),(R Z7129 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2676,(R (R Z4459 u56 56) u120 120)⟩,⟨⟨(R u65 Z431 65),(R (R Z6348 u16 16) u80 80),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u107 Z1805 107),Z7617,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z3211,(R (R Z4843 u76 76) u100 100)⟩,⟨⟨(R u1 Z814 1),(R Z6714 u68 68),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2012 71),Z3570,(R (R Z5055 u56 56) u120 120)⟩,⟨⟨Z1114,(R (R Z6845 u28 28) u68 68),Z1114,Z1114⟩,Z2404,Z3866,(R Z5505 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6100,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1603 u87 87) u93 93),(R Z7355 u28 28),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,(R u126 Z2815 126),Z4676⟩,⟨⟨Z514,Z6420,Z514,Z514⟩,⟨Z1894,(R Z7743 u28 28),Z1894,Z1894⟩,Z3323,(R (R (R Z4880 u56 56) u76 76) u120 120)⟩,⟨⟨Z897,(R Z6756 u68 68),Z897,Z897⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3620,(R (R (R Z5145 u56 56) u84 84) u120 120)⟩,⟨⟨(R u7 Z1145 7),(R (R Z6886 u16 16) u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u57 Z2521 57),(R (R Z3978 u76 76) u84 84),(R Z5681 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5765 u56 56) u106 106) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6976,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R Z2608 u122 122),(R Z4139 u84 84)⟩,⟨⟨(R u71 Z319 71),Z6212,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u65 Z1689 65),(R Z7491 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2959 121),(R (R (R Z4748 u56 56) u76 76) u120 120)⟩,⟨⟨Z657,Z6512,Z657,Z657⟩,Z1954,Z3425,(R Z4959 u112 112)⟩,⟨⟨Z974,(R Z6795 u68 68),Z974,Z974⟩,(R u107 Z2233 107),Z3733,(R (R Z5265 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5844 u56 56) u112 112) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1390 u123 123),(R (R Z7080 u16 16) u80 80),(R Z1390 u123 123),(R Z1390 u123 123)⟩,Z2649,(R Z4208 u100 100)⟩,⟨⟨(R u71 Z364 71),Z6292,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1757,Z7577,Z1757,Z1757⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z4809 u76 76) u117 117)⟩,⟨⟨(R u7 Z719 7),Z6628,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1981 7),Z3503,(R Z5020 u106 106)⟩,⟨⟨Z1076,(R Z6818 u68 68),Z1076,Z1076⟩,(R u62 Z2354 62),Z3789,(R Z5439 u117 117)⟩⟩,⟨⟨⟨Z161,(R Z6012 u68 68),Z161,Z161⟩,⟨(R u29 Z1554 29),Z7165,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2723,(R (R Z4543 u56 56) u120 120)⟩,⟨⟨(R u26 Z452 26),(R Z6364 u28 28),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1822,(R Z7645 u28 28),Z1822,Z1822⟩,(R (R Z3233 u61 61) u64 64),(R Z4853 u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z6719 u68 68),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2019 71),Z3591,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩,⟨⟨Z1123,(R Z6858 u68 68),Z1123,Z1123⟩,(R u107 Z2439 107),Z3875,(R (R (R Z5614 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨Z270,Z6128,Z270,Z270⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z7409 u16 16) u80 80),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,Z2836,(R (R Z4700 u56 56) u120 120)⟩,⟨⟨(R u107 Z535 107),Z6440,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1902,(R Z7749 u28 28),Z1902,Z1902⟩,Z3333,(R (R (R Z4891 u56 56) u76 76) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6765 u68 68),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u121 (R u107 Z2121 107) 121),Z3645,(R Z5167 u84 84)⟩,⟨⟨Z1182,(R (R Z6917 u16 16) u80 80),Z1182,Z1182⟩,(R u121 Z2542 121),(R (R Z4002 u76 76) u100 100),(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5780 u56 56) u106 106) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1363 u25 25) u28 28),Z7037,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,Z2619,(R (R Z4150 u84 84) u106 106)⟩,⟨⟨(R u71 Z326 71),(R (R Z6236 u16 16) u80 80),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1698 65),(R Z7512 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2963 121),(R (R (R Z4758 u76 76) u84 84) u106 106)⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z6536 u28 28),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,Z1962,Z3437,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨Z982,(R Z6804 u68 68),Z982,Z982⟩,Z2310,Z3754,(R Z5288 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5861 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u124 Z1427 124),(R Z7085 u28 28),(R u124 Z1427 124),(R u124 Z1427 124)⟩,Z2658,Z4251⟩,⟨⟨(R u1 Z392 1),(R (R Z6308 u16 16) u80 80),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7590 u28 28),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u126 Z3199 126),(R (R Z4828 u76 76) u106 106)⟩,⟨⟨(R u7 Z725 7),Z6652,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u7 Z1990 7),Z3524,(R (R Z5038 u112 112) u117 117)⟩,⟨⟨Z1088,(R Z6830 u68 68),Z1088,Z1088⟩,(R u62 Z2364 62),Z3820,(R (R Z5466 u106 106) u112 112)⟩⟩,⟨⟨⟨Z194,Z6048,Z194,Z194⟩,⟨(R u29 Z1566 29),Z7276,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R Z2744 u61 61),(R (R (R Z4580 u56 56) u106 106) u120 120)⟩,⟨⟨(R u26 Z460 26),Z6380,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1830,(R Z7689 u28 28),Z1830,Z1830⟩,(R Z3259 u123 123),(R (R Z4862 u76 76) u106 106)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z6733 u16 16) u68 68) u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2024,Z3609,(R (R Z5117 u84 84) u106 106)⟩,⟨⟨Z1127,(R Z6866 u68 68),Z1127,Z1127⟩,(R u107 Z2444 107),Z3879,(R (R (R Z5635 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨Z290,Z6148,Z290,Z290⟩,⟨Z1650,(R (R Z7421 u16 16) u80 80),Z1650,Z1650⟩,(R Z2850 u56 56),(R (R (R Z4712 u56 56) u117 117) u120 120)⟩,⟨⟨Z599,Z6460,Z599,Z599⟩,⟨(R Z1922 u117 117),(R Z7760 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3357,(R (R (R Z4902 u56 56) u76 76) u120 120)⟩,⟨⟨Z926,(R Z6774 u68 68),Z926,Z926⟩,(R u121 Z2128 121),Z3661,(R (R (R Z5174 u84 84) u112 112) u117 117)⟩,⟨⟨(R Z1207 u56 56),Z6929,(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2560,(R Z4020 u76 76),(R (R Z5704 u100 100) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19959 ok19959)
