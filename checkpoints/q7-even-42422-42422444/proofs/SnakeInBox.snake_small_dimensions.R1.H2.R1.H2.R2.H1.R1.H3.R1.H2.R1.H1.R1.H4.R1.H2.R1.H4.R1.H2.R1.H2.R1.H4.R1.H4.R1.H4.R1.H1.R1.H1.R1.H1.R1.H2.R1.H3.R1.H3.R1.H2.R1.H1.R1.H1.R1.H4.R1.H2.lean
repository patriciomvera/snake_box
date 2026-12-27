import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s30860 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954857688062918700) (lf 155653) (lf 155653)) (node (lf 125355399856260) (lf 918828887084269612) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040714443) (lf 1103463281961631756) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 8191246162823429537812) (lf 16712130743) (lf 16712130743))) (node (node (lf 79791760605869320014209030) (lf 981901276328181844) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3154468903) (lf 109955995140148) (lf 3154468903) (lf 3154468903)) (node (lf 16711950549) (lf 101166881873968) (lf 16711950549) (lf 16711950549)) (node (lf 3408153) (lf 101166882226224) (lf 3408153) (lf 3408153))) (node (node (lf 11879587985) (lf 7527046284777389129752) (lf 11879587985) (lf 11879587985)) (node (lf 12685041819) (lf 8412697182392592056374) (lf 12685041819) (lf 12685041819)) (node (lf 7181492323) (lf 855771899257929736) (lf 7181492323) (lf 7181492323)) (node (lf 3293515) (lf 104465953521726) (lf 3293515) (lf 3293515))) (node (node (lf 6789122479188201341064) (lf 1008900880973791272) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 98531217785703672605851654) (lf 954875278302806092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 8781316788803793485836) (lf 1941613) (lf 1941613)) (lf 3441023))) (node (node (node (lf 1204359) (lf 116557292929076) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1008900880973955116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5704933443) (lf 134700913033236) (lf 5704933443) (lf 5704933443)) (node (lf 2105533) (lf 6493992586751244533782) (lf 2105533) (lf 2105533))) (node (node (lf 3020038157) (lf 1026940571136852058) (lf 3020038157) (lf 3020038157)) (node (lf 1450033) (lf 1117002666804314164) (lf 1450033) (lf 1450033)) (node (lf 122610379350227) (lf 134703328591940) (lf 122610379350227) (lf 122610379350227)) (node (lf 3162407) (lf 108862389420102) (lf 3162407) (lf 3162407))) (node (node (lf 1220629) (lf 819738699360550936) (lf 1220629) (lf 1220629)) (node (lf 12819292319) (lf 112157300195392) (lf 12819292319) (lf 12819292319)) (node (lf 125909316706469) (lf 6494001586253917896712) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 1071965570348154950) (lf 3318163) (lf 3318163))) (node (node (lf 6375596059) (lf 954863182198259752) (lf 6375596059) (lf 6375596059)) (node (lf 13490512009) (lf 9150566961834990714964) (lf 13490512009) (lf 13490512009)) (node (lf 7449960527) (lf 87970326315020) (lf 7449960527) (lf 7449960527)) (lf 954846692946640920))) (node (node (node (lf 2483134469) (lf 136348770959412) (lf 2483134469) (lf 2483134469)) (node (lf 11611234467) (lf 918828889097732140) (lf 11611234467) (lf 11611234467)) (node (lf 14295916741) (lf 134700913082394) (lf 14295916741) (lf 14295916741)) (node (lf 3162371) (lf 7453376400973216923670) (lf 3162371) (lf 3162371))) (node (node (lf 385035) (lf 1035953265466703883) (lf 385035) (lf 385035)) (node (lf 1387172460461703204) (lf 119853881704500) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101305037) (lf 8190984947447971807240) (lf 15101305037) (lf 15101305037)) (node (lf 3244337) (lf 1071946878650482724) (lf 3244337) (lf 3244337))) (node (node (lf 1237015) (lf 7527172385566955733016) (lf 1237015) (lf 1237015)) (node (lf 14161633475) (lf 125351439925312) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941383) (lf 855785093397463048) (lf 135805726941383) (lf 135805726941383)) (lf 3391851)) (node (node (lf 1008894837821472912) (lf 1026930672914726952) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 981896882577490058) (lf 9150612001129799385178) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974899) (lf 828744804740546580) (lf 974899) (lf 974899)) (lf 100059182333963))) (node (node (node (lf 1105927) (lf 1008916276754251848) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 9150593961442522431532) (lf 97318390292645) (lf 97318390292645)) (node (lf 14967005383) (lf 1103475378200330276) (lf 14967005383) (lf 14967005383)) (node (lf 3178765) (lf 8191120065332397817882) (lf 3178765) (lf 3178765))) (node (node (lf 1695879) (lf 83566373699608) (lf 1695879) (lf 1695879)) (node (lf 100617327796375) (lf 7822320307239519846454) (lf 100617327796375) (lf 100617327796375)) (node (lf 23623114846) (lf 7453160220494521352200) (lf 23623114846) (lf 23623114846)) (node (lf 3506497) (lf 891803992664358950) (lf 3506497) (lf 3506497))) (node (node (lf 13745439023113) (lf 9150539907251877609496) (lf 13745439023113) (lf 13745439023113)) (node (lf 112713432342661) (lf 8412697192288196706376) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500738633) (lf 8191264170624869285896) (lf 66527500738633) (lf 66527500738633)) (lf 3449251)) (node (node (lf 12013887651) (lf 1008926169741606952) (lf 12013887651) (lf 12013887651)) (node (lf 13758931085) (lf 87970057986056) (lf 13758931085) (lf 13758931085)) (node (lf 2007157) (lf 7231862348601457147924) (lf 2007157) (lf 2007157)) (lf 126452897726504)))) (node (node (node (node (lf 286731) (lf 1035922479140667403) (lf 286731) (lf 286731)) (node (lf 56628540153895) (lf 1026915279751774252) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695949) (lf 1103475376589717516) (lf 1695949) (lf 1695949)) (node (lf 2039929) (lf 999880488116797460) (lf 2039929) (lf 2039929))) (node (node (lf 900803497552822404) (lf 1026937269984591883) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449468967) (lf 123151745286196) (lf 7449468967) (lf 7449468967)) (node (lf 16711852185) (lf 104465953628222) (lf 16711852185) (lf 16711852185)) (node (lf 3162395) (lf 107764488863812) (lf 3162395) (lf 3162395))) (node (node (lf 1543675923) (lf 9150359763266782461976) (lf 1543675923) (lf 1543675923)) (node (lf 104466222563498) (lf 9150593966940080570422) (lf 104466222563498) (lf 104466222563498)) (node (lf 15504007363) (lf 999887087334047752) (lf 15504007363) (lf 15504007363)) (node (lf 3490125) (lf 1071964475802632260) (lf 3490125) (lf 3490125))) (node (node (lf 14698143899) (lf 100059182432296) (lf 14698143899) (lf 14698143899)) (node (lf 15503794375) (lf 981896876067078220) (lf 15503794375) (lf 15503794375)) (node (lf 7315693645) (lf 6493929530858903093260) (lf 7315693645) (lf 7315693645)) (lf 83565568262155))) (node (node (node (lf 1335435) (lf 123154362794036) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 7527172396562072010796) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916691) (lf 1103489670777962516) (lf 14295916691) (lf 14295916691)) (node (lf 1941725) (lf 6494001593950499291158) (lf 1941725) (lf 1941725))) (node (node (lf 81000834017446539126980612) (lf 119856096428122) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702701) (lf 1026932871938015284) (lf 11879702701) (lf 11879702701)) (node (lf 122610245066907) (lf 1103512763877933126) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309863) (lf 747687705076613156) (lf 3309863) (lf 3309863))) (node (node (lf 5704458261) (lf 8043600154838469885976) (lf 5704458261) (lf 5704458261)) (node (lf 175926223028272) (lf 1026937269984591936) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074083391570215076) (lf 8191102041038283653128) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490145)) (node (node (lf 10805829787) (lf 1116992771199516712) (lf 10805829787) (lf 10805829787)) (node (lf 13490495625) (lf 9150593983432754987092) (lf 13490495625) (lf 13490495625)) (node (lf 131407076245678) (lf 7453223273088327909388) (lf 131407076245678) (lf 131407076245678)) (lf 1026904284635267083))) (node (node (node (lf 4630814725) (lf 1116992772475125814) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 8412670155297269645356) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295802005) (lf 134701584220202) (lf 14295802005) (lf 14295802005)) (node (lf 3252619) (lf 909809595080851478) (lf 3252619) (lf 3252619))) (node (node (lf 647215) (lf 1117018059967332363) (lf 647215) (lf 647215)) (node (lf 1499191) (lf 123152416636980) (lf 1499191) (lf 1499191)) (node (lf 6510338139) (lf 828743704423596040) (lf 6510338139) (lf 6510338139)) (node (lf 3424565) (lf 7305703377987562766374) (lf 3424565) (lf 3424565))) (node (node (lf 10256632915856606773254) (lf 8412616101106624823320) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 46734412161093) (lf 136347495776320) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720846534) (lf 999900281473581064) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3539307)) (node (node (lf 123156108083344) (lf 954875276826345512) (lf 123156108083344) (lf 123156108083344)) (node (lf 59928551710733) (lf 1026943867457142880) (lf 59928551710733) (lf 59928551710733)) (node (lf 13651122103079349665842) (lf 738678309751390228) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 9328656424))) (node (node (node (lf 581639) (lf 1035937874518523976) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 9150620983040286703660) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108007568218308758) (lf 1103490771363348516) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3162383) (lf 792723705108496420) (lf 3162383) (lf 3162383))) (node (node (lf 7600842271574581133446) (lf 918817891967893528) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651925142) (lf 8486403093894271664182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321377) (lf 6272586614173472079880) (lf 15101321377) (lf 15101321377)) (node (lf 3195205) (lf 1071947978162110502) (lf 3195205) (lf 3195205))) (node (node (lf 10805780631) (lf 8412724187497681911832) (lf 10805780631) (lf 10805780631)) (node (lf 117111747289221) (lf 8486511190180933402696) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282196222757368004680) (lf 720657313635139596) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3187075)) (node (node (lf 55528088969251) (lf 1026943867054456872) (lf 55528088969251) (lf 55528088969251)) (node (lf 5302214727) (lf 1103473177297993736) (lf 5302214727) (lf 5302214727)) (node (lf 958517) (lf 7305658332095684329492) (lf 958517) (lf 958517)) (lf 136348502523944)))) (node (node (node (node (lf 548899) (lf 1116987273641295883) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 7379517379178834346028) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1843405) (lf 1103489670241091596) (lf 1843405) (lf 1843405)) (node (lf 16712130745) (lf 747685509140365334) (lf 16712130745) (lf 16712130745))) (node (node (lf 221195) (lf 1035944471856726100) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 136347495432244) (lf 12819243183) (lf 12819243183)) (node (lf 16711753881) (lf 134703731900490) (lf 16711753881) (lf 16711753881)) (node (lf 3293467) (lf 12349341800) (lf 3293467) (lf 3293467))) (node (node (lf 12013707411) (lf 918817891967991832) (lf 12013707411) (lf 12013707411)) (node (lf 104465551409306) (lf 1116992771199942710) (lf 104465551409306) (lf 104465551409306)) (node (lf 59930430971973) (lf 6493992579054663139336) (lf 59930430971973) (lf 59930430971973)) (node (lf 3490133) (lf 122058139566174) (lf 3490133) (lf 3490133))) (node (node (lf 156132396138508) (lf 119852807651368) (lf 156132396138508) (lf 156132396138508)) (node (lf 1646665) (lf 9150593979034708475980) (lf 1646665) (lf 1646665)) (node (lf 1941733) (lf 738678309214519308) (lf 1941733) (lf 1941733)) (lf 83566373568519))) (node (node (node (lf 1597603) (lf 125353654517812) (lf 1597603) (lf 1597603)) (node (lf 57727649128485) (lf 8486403088396713525292) (lf 57727649128485) (lf 57727649128485)) (node (lf 14698569923) (lf 134700913049622) (lf 14698569923) (lf 14698569923)) (node (lf 7449862207) (lf 828755799991205910) (lf 7449862207) (lf 7449862207))) (node (node (lf 774698310208405636) (lf 1035951068658057312) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691421747) (lf 981901273039798324) (lf 3691421747) (lf 3691421747)) (node (lf 999920078253867162) (lf 134706147213416) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244331) (lf 792723701350400036) (lf 3244331) (lf 3244331))) (node (node (lf 117108257235091) (lf 9150404799263056248856) (lf 117108257235091) (lf 117108257235091)) (node (lf 5033746499) (lf 1026940568519524416) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 7231889363602151653384) (lf 61029942616103) (lf 61029942616103)) (lf 3424613)) (node (node (lf 10671579287) (lf 125351036977192) (lf 10671579287) (lf 10671579287)) (node (lf 99739700883462732043010058) (lf 1035944469642133588) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958065) (lf 891813890684928012) (lf 1958065) (lf 1958065)) (lf 83572212711448))) (node (node (node (lf 13221568645) (lf 116557561364544) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 8265123224305089069100) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728711) (lf 134702926397502) (lf 1728711) (lf 1728711)) (node (lf 3514795) (lf 747685509408800794) (lf 3514795) (lf 3514795))) (node (node (lf 1302673) (lf 126453166194790) (lf 1302673) (lf 1302673)) (node (lf 11437512780695877238806) (lf 1117018059967332404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321435) (lf 8191020976244990836744) (lf 15101321435) (lf 15101321435)) (node (lf 3359031) (lf 891813892429758502) (lf 3359031) (lf 3359031))) (node (node (lf 100615985504407) (lf 7822338305145354944536) (lf 100615985504407) (lf 100615985504407)) (node (lf 97926681079912863791333380) (lf 918844282260521032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720617126) (lf 855758702970912776) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342703)) (node (node (lf 2886000675) (lf 112157300195368) (lf 2886000675) (lf 2886000675)) (node (lf 1495254455082893324) (lf 1117015860944126048) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2007219) (lf 855771900063236116) (lf 2007219) (lf 2007219)) (lf 116557292929064))) (node (node (node (lf 1630343) (lf 1117002667811340360) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486540) (lf 918834384642424884) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1745049) (lf 1103512761596231716) (lf 1745049) (lf 1745049)) (node (lf 3293455) (lf 792724804620124198) (lf 3293455) (lf 3293455))) (node (node (lf 3288473609) (lf 1026904284635398168) (lf 3288473609) (lf 3288473609)) (node (lf 136901614297241) (lf 8412634131997808754742) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101304993) (lf 7305604282303086018568) (lf 15101304993) (lf 15101304993)) (node (lf 3227975) (lf 8781541985277836836906) (lf 3227975) (lf 3227975))) (node (node (lf 101715631349909) (lf 9150620972045170425880) (lf 101715631349909) (lf 101715631349909)) (node (lf 7822338331541218279556) (lf 1026930673317609544) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930564976683) (lf 6493920523659648335884) (lf 59930564976683) (lf 59930564976683)) (lf 3416479)) (node (node (lf 29140078338053) (lf 125351439925288) (lf 29140078338053) (lf 29140078338053)) (node (lf 7449731143) (lf 1103486371437723656) (lf 7449731143) (lf 7449731143)) (node (lf 991351) (lf 792714905257377812) (lf 991351) (lf 991351)) (lf 94567060111404)))) (node (node (node (node (lf 1204357) (lf 109960223064116) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 9150404810258172526636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1843345) (lf 134699570495500) (lf 1843345) (lf 1843345)) (node (lf 25502318700) (lf 882793497961725974) (lf 25502318700) (lf 25502318700))) (node (node (lf 1269899) (lf 1117009263874179083) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 1008916274136809524) (lf 16040452267) (lf 16040452267)) (node (lf 1558297154224275530) (lf 1103490773108179006) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3473693) (lf 1071961175657136190) (lf 3473693) (lf 3473693))) (node (node (lf 14161207443) (lf 1026904284635496472) (lf 14161207443) (lf 14161207443)) (node (lf 4362592303) (lf 109958276907072) (lf 4362592303) (lf 4362592303)) (node (lf 107598678076773038304280644) (lf 8191093033839028895752) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440987) (lf 8191264204709729747014) (lf 3440987) (lf 3440987))) (node (node (lf 19059081228) (lf 7113965608) (lf 19059081228) (lf 19059081228)) (node (lf 57729259970569) (lf 9150621000632472748108) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676909) (lf 101165808320524) (lf 15906676909) (lf 15906676909)) (lf 83571943931928))) (node (node (node (lf 1409359877) (lf 7113965579) (lf 1409359877) (lf 1409359877)) (node (lf 10994466657705893576714) (lf 8043699245025388494892) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1531287650685304900) (lf 1103489670912180246) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 210014103650366) (lf 7453277321781414592534) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 918828891447050372) (lf 1117015861950873696) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282388643) (lf 116555346772020) (lf 12282388643) (lf 12282388643)) (node (lf 15101305051) (lf 720652915320127496) (lf 15101305051) (lf 15101305051)) (node (lf 3506477) (lf 101166076461092) (lf 3506477) (lf 3506477))) (node (node (lf 116558434312338) (lf 1008889885857677336) (lf 116558434312338) (lf 116558434312338)) (node (lf 15235326147) (lf 1035951066443415616) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798886) (lf 765686710423339016) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457383)) (node (node (lf 14966579351) (lf 918844280247222312) (lf 14966579351) (lf 14966579351)) (node (lf 120410282221763) (lf 1008926170412744794) (lf 120410282221763) (lf 120410282221763)) (node (lf 958563) (lf 8781541968785162420236) (lf 958563) (lf 958563)) (lf 94567328481320))) (node (node (node (lf 11074183301) (lf 136348770959424) (lf 11074183301) (lf 11074183301)) (node (lf 11068262641749675245580) (lf 9150566939844758159404) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1826967) (lf 134705073881182) (lf 1826967) (lf 1826967)) (node (lf 3227913) (lf 891800697484918810) (lf 3227913) (lf 3227913))) (node (node (lf 1433739) (lf 1117019160754192486) (lf 1433739) (lf 1433739)) (node (lf 105015777091735) (lf 981884780365217846) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008928926708908190) (lf 6272568599774962565128) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3350935) (lf 1071957877524906022) (lf 3350935) (lf 3350935))) (node (node (lf 12282159251) (lf 8265096191712208519192) (lf 12282159251) (lf 12282159251)) (node (lf 125907840311491) (lf 8412670170690432434248) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498665) (lf 7453376393276635529224) (lf 57731273498665) (lf 57731273498665)) (lf 3252619)) (node (node (lf 15235063971) (lf 1026937269984591912) (lf 15235063971) (lf 15235063971)) (node (lf 14832738507) (lf 1117019159479009382) (lf 14832738507) (lf 14832738507)) (node (lf 1859795) (lf 999887088139354132) (lf 1859795) (lf 1859795)) (lf 123154362794024))) (node (node (node (lf 79790579942186610048679940) (lf 1035940071326973963) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719403) (lf 1026920777309929524) (lf 3288719403) (lf 3288719403)) (node (lf 2040009) (lf 1103512761730449446) (lf 2040009) (lf 2040009)) (node (lf 3227927) (lf 1071947981517602854) (lf 3227927) (lf 3227927))) (node (node (lf 1187981) (lf 774702702281457688) (lf 1187981) (lf 1187981)) (node (lf 136351858475160) (lf 8412670160794827784246) (lf 136351858475160) (lf 136351858475160)) (node (lf 17248821409) (lf 747685508200841224) (lf 17248821409) (lf 17248821409)) (node (lf 3162443) (lf 891809490222497840) (lf 3162443) (lf 3162443))) (node (node (lf 101715631349897) (lf 94562295316520) (lf 101715631349897) (lf 101715631349897)) (node (lf 8412670172896167501956) (lf 1117002666804592712) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13355938164705535475754) (lf 7305577262904345001996) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3539325)) (node (node (lf 125905692565637) (lf 136347495776296) (lf 125905692565637) (lf 125905692565637)) (node (lf 1827023) (lf 1103492968507588616) (lf 1827023) (lf 1827023)) (node (lf 974903) (lf 101165002719252) (lf 974903) (lf 974903)) (lf 94562295316491))))) (node (node (node (node (node (lf 286725) (lf 954857684640038923) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 954857684640104492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972615) (lf 87970326421516) (lf 14966972615) (lf 14966972615)) (node (lf 2023655) (lf 891794097059708948) (lf 2023655) (lf 2023655))) (node (node (lf 684626317392527492) (lf 1008922873824018516) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228243499) (lf 112155286831156) (lf 4228243499) (lf 4228243499)) (node (lf 15101239449) (lf 134702523875376) (lf 15101239449) (lf 15101239449)) (node (lf 3424537) (lf 891809493980594224) (lf 3424537) (lf 3424537))) (node (node (lf 1319057) (lf 7822194189957278826520) (lf 1319057) (lf 1319057)) (node (lf 12684976283) (lf 981884781439172662) (lf 12684976283) (lf 12684976283)) (node (lf 15504023779) (lf 882793497022201864) (lf 15504023779) (lf 15504023779)) (node (lf 3342667) (lf 891820490707484740) (lf 3342667) (lf 3342667))) (node (node (lf 1269787) (lf 1026915279751708712) (lf 1269787) (lf 1269787)) (node (lf 12027736542807803314182) (lf 9150539935839179931724) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315742821) (lf 720658413146783756) (lf 7315742821) (lf 7315742821)) (lf 3506559))) (node (node (node (lf 1335431) (lf 116553870114827) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 1026915279751872556) (lf 26940786663461) (lf 26940786663461)) (node (lf 1745107) (lf 1103473178103300116) (lf 1745107) (lf 1745107)) (node (lf 2007277) (lf 828752501456273430) (lf 2007277) (lf 2007277))) (node (node (lf 5167521805) (lf 1035947767908483083) (lf 5167521805) (lf 5167521805)) (node (lf 35737416605737) (lf 954875276826345524) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510733439179) (lf 1103512763743715396) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211559) (lf 130852622024808) (lf 3211559) (lf 3211559))) (node (node (lf 3556941843) (lf 7379517368183718068248) (lf 3556941843) (lf 3556941843)) (node (lf 105015575691422) (lf 1117004865827602496) (lf 105015575691422) (lf 105015575691422)) (node (lf 1099008066820260036) (lf 828753600028393480) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3375457) (lf 1071978764487688286) (lf 3375457) (lf 3375457))) (node (node (lf 4228112407) (lf 1026920777309929512) (lf 4228112407) (lf 4228112407)) (node (lf 13490512009) (lf 8412724220483030745172) (lf 13490512009) (lf 13490512009)) (node (lf 13503516619794991923246) (lf 6272631652368769122316) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 954846693215076376))) (node (node (node (lf 4630618117) (lf 100064618348598) (lf 4630618117) (lf 4630618117)) (node (lf 11745452195) (lf 9150503889449974857772) (lf 11745452195) (lf 11745452195)) (node (lf 117112149942421) (lf 134702523695130) (lf 117112149942421) (lf 117112149942421)) (node (lf 3187075) (lf 8191246163922941165590) (lf 3187075) (lf 3187075))) (node (node (lf 385031) (lf 1035953267949748324) (lf 385031) (lf 385031)) (node (lf 1387172460461703188) (lf 1117012562409111604) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14832804045) (lf 5682263782215928414216) (lf 14832804045) (lf 14832804045)) (node (lf 3309873) (lf 828755801064947750) (lf 3309873) (lf 3309873))) (node (node (lf 84022336846697872777953286) (lf 7822320290746845429784) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235375299) (lf 1117018059967332416) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941351) (lf 882806691161735176) (lf 135805726941351) (lf 135805726941351)) (lf 3441003)) (node (node (lf 123156108132504) (lf 1035937872303685672) (lf 123156108132504) (lf 123156108132504)) (node (lf 981897982089117834) (lf 9150621008329054142554) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811091) (lf 675621314945531924) (lf 811091) (lf 811091)) (lf 100064886702120))) (node (node (node (lf 73735) (lf 1026930672914726919) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 1026915280154820652) (lf 97318390292621) (lf 97318390292621)) (node (lf 14161600663) (lf 134702523777060) (lf 14161600663) (lf 14161600663)) (node (lf 3195149) (lf 101165405372442) (lf 3195149) (lf 3195149))) (node (node (lf 1433759) (lf 819738698689347608) (lf 1433759) (lf 1433759)) (node (lf 105015642742935) (lf 8043681236124437119030) (lf 105015642742935) (lf 105015642742935)) (node (lf 23623114846) (lf 8191029983444245594120) (lf 23623114846) (lf 23623114846)) (node (lf 3522881) (lf 8781541983078813581350) (lf 3522881) (lf 3522881))) (node (node (lf 153933305790484) (lf 8412697165899917639704) (lf 153933305790484) (lf 153933305790484)) (node (lf 125908377215173) (lf 981894677043822664) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500738601) (lf 1071931485487693832) (lf 66527500738601) (lf 66527500738601)) (lf 3473785)) (node (node (lf 15235113123) (lf 1026940568519524392) (lf 15235113123) (lf 15235113123)) (node (lf 15906480269) (lf 134700912934920) (lf 15906480269) (lf 15906480269)) (node (lf 991349) (lf 738671709728833556) (lf 991349) (lf 991349)) (lf 126453166161960)))) (node (node (node (node (lf 548875) (lf 1035922481624170540) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 94565113954348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695945) (lf 1103478675124649996) (lf 1695945) (lf 1695945)) (node (lf 1693419988264583272) (lf 1071938082557460500) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 900803498022609030) (lf 1026937272601968724) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7449600047) (lf 125351036977204) (lf 7449600047) (lf 7449600047)) (node (lf 16711950537) (lf 134702926594110) (lf 16711950537) (lf 16711950537)) (node (lf 3195163) (lf 108864000491590) (lf 3195163) (lf 3195163))) (node (node (lf 1812127763) (lf 819738698689445912) (lf 1812127763) (lf 1812127763)) (node (lf 104466222563482) (lf 1026920777712959542) (lf 104466222563482) (lf 104466222563482)) (node (lf 15504007331) (lf 87970057879560) (lf 15504007331) (lf 15504007331)) (node (lf 3375445) (lf 108864000032838) (lf 3375445) (lf 3375445))) (node (node (lf 14698111123) (lf 4295393320) (lf 14698111123) (lf 14698111123)) (node (lf 15503777987) (lf 9150566957436944203852) (lf 15503777987) (lf 15503777987)) (node (lf 7315693613) (lf 828744804203675660) (lf 7315693613) (lf 7315693613)) (lf 83572212170776))) (node (node (node (lf 1597579) (lf 123154631229492) (lf 1597579) (lf 1597579)) (node (lf 57727649128487) (lf 7822320301741961707564) (lf 57727649128487) (lf 57727649128487)) (node (lf 1794259) (lf 1103492969312894996) (lf 1794259) (lf 1794259)) (node (lf 1941693) (lf 828753600967917590) (lf 1941693) (lf 1941693))) (node (node (lf 95117487743109) (lf 1117012562409111563) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879686289) (lf 1035940071326974004) (lf 11879686289) (lf 11879686289)) (node (lf 122610245001371) (lf 1103503968053215306) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326247) (lf 8781397866791225835556) (lf 3326247) (lf 3326247))) (node (node (lf 46732801155093) (lf 8264961083723387158552) (lf 46732801155093) (lf 46732801155093)) (node (lf 21475369008) (lf 1035944469373550656) (lf 21475369008) (lf 21475369008)) (node (lf 1099008066820014244) (lf 747672311913824264) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3514795)) (node (node (lf 10805829783) (lf 109955995140136) (lf 10805829783) (lf 10805829783)) (node (lf 1646729) (lf 8486529211176512684116) (lf 1646729) (lf 1646729)) (node (lf 16040960177) (lf 828753600296828940) (lf 16040960177) (lf 16040960177)) (lf 1026904287253135384))) (node (node (node (lf 9463472261) (lf 109960223064128) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 8486457131592242069548) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330671253) (lf 134701986873392) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260675) (lf 8781559988681230073878) (lf 3260675) (lf 3260675))) (node (node (lf 81605370723245044590002182) (lf 1117018061242564708) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 1117015860944044084) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338127) (lf 7231790284410349322248) (lf 6510338127) (lf 6510338127)) (node (lf 3473717) (lf 792724800862027814) (lf 3473717) (lf 3473717))) (node (node (lf 87421443301523) (lf 8486403077401597247512) (lf 87421443301523) (lf 87421443301523)) (node (lf 55530505183301) (lf 7822338331533634011208) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720846502) (lf 101164197412872) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342701)) (node (node (lf 1335331) (lf 1008918473160097832) (lf 1335331) (lf 1335331)) (node (lf 59928551661581) (lf 9150612004428334268512) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023669) (lf 747685509006147604) (lf 2023669) (lf 2023669)) (lf 109960223064104))) (node (node (node (lf 1122439) (lf 1035937874786959432) (lf 1122439) (lf 1122439)) (node (lf 6936768500368374268044) (lf 1116987273641803820) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1843413) (lf 1103492970386636836) (lf 1843413) (lf 1843413)) (node (lf 3211535) (lf 101166076919844) (lf 3211535) (lf 3211535))) (node (node (lf 1187857) (lf 954846689523728408) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 900819988146356278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321377) (lf 6493947543058389352456) (lf 15101321377) (lf 15101321377)) (node (lf 3227973) (lf 891813892698193962) (lf 3227973) (lf 3227973))) (node (node (lf 101715094462601) (lf 9150593950447406153752) (lf 101715094462601) (lf 101715094462601)) (node (lf 125907840311429) (lf 1008916274808094792) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282196222757367775272) (lf 6051198665889813790732) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3219847)) (node (node (lf 29140078370853) (lf 123152416636968) (lf 29140078370853) (lf 29140078370853)) (node (lf 6375989323) (lf 1103475376321282056) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 747678908983590932) (lf 2040053) (lf 2040053)) (lf 136347495235595)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987274916986924) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360931) (lf 7822239236948668891180) (lf 100617059360931) (lf 100617059360931)) (node (lf 1679505) (lf 1103490769752735756) (lf 1679505) (lf 1679505)) (node (lf 17249018041) (lf 765699907649880086) (lf 17249018041) (lf 17249018041))) (node (node (lf 352267) (lf 116557293109332) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 918844280247222324) (lf 16040468655) (lf 16040468655)) (node (lf 1117015867118911640) (lf 134705074077790) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3375389) (lf 130854233047150) (lf 3375389) (lf 3375389))) (node (node (lf 14161191059) (lf 954846689523826712) (lf 14161191059) (lf 14161191059)) (node (lf 1548461) (lf 954873077803057216) (lf 1548461) (lf 1548461)) (node (lf 59930430971941) (lf 828752500516749320) (lf 59930430971941) (lf 59930430971941)) (node (lf 3539285) (lf 130854232637544) (lf 3539285) (lf 3539285))) (node (node (lf 19059130388) (lf 123151745187880) (lf 19059130388) (lf 19059130388)) (node (lf 57729259987013) (lf 1026932872340865100) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941709) (lf 747685508469276684) (lf 1941709) (lf 1941709)) (lf 83571943833624))) (node (node (node (lf 7158066364012550996100) (lf 126450682724363) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 900814490588217388) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698569875) (lf 1103472078725873686) (lf 14698569875) (lf 14698569875)) (node (lf 210014640652382) (lf 7305676347593705472022) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 918813498284261508) (lf 1035951066443415563) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557187619) (lf 1008922871206674484) (lf 3557187619) (lf 3557187619)) (node (lf 999920078253801626) (lf 5460866824533992112136) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309867) (lf 882806693040783396) (lf 3309867) (lf 3309867))) (node (node (lf 117108257235077) (lf 900803493190172696) (lf 117108257235077) (lf 117108257235077)) (node (lf 13356277955) (lf 119853881704512) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 7305676339897124077576) (lf 57731273252903) (lf 57731273252903)) (lf 3457381)) (node (node (lf 12819095707) (lf 126450682822696) (lf 12819095707) (lf 12819095707)) (node (lf 99740291179273090748661770) (lf 9150621005030519259220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941681) (lf 101164465848332) (lf 1941681) (lf 1941681)) (lf 1116976279532273688))) (node (node (node (lf 10000375941) (lf 125353654517824) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416805) (lf 8412697176895033917484) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728663) (lf 134703329050692) (lf 1728663) (lf 1728663)) (node (lf 3383707) (lf 765699907918315546) (lf 3383707) (lf 3383707))) (node (node (lf 1433745) (lf 1117019159478976519) (lf 1433745) (lf 1433745)) (node (lf 101717107957927) (lf 1117019159478976564) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321375) (lf 666607518621007880) (lf 15101321375) (lf 15101321375)) (node (lf 3408183) (lf 909828290939273254) (lf 3408183) (lf 3408183))) (node (node (lf 10671562903) (lf 8412634115505134338072) (lf 10671562903) (lf 10671562903)) (node (lf 112713432342723) (lf 9150503904843137646664) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870067985174806694) (lf 7305793433487435923464) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3482023)) (node (node (lf 11208532131) (lf 1117004865827602472) (lf 11208532131) (lf 11208532131)) (node (lf 12249124496039062568972) (lf 1035953265735155812) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023651) (lf 882793497827508244) (lf 2023651) (lf 2023651)) (lf 116553870016523))) (node (node (node (lf 1122313) (lf 1117002668079775816) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 954863182198259764) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1843401) (lf 134702523793446) (lf 1843401) (lf 1843401)) (node (lf 3326223) (lf 101166211137574) (lf 3326223) (lf 3326223))) (node (node (lf 9731940489) (lf 1035911484024356888) (lf 9731940489) (lf 9731940489)) (node (lf 12416630936) (lf 9150503894947532996662) (lf 12416630936) (lf 12416630936)) (node (lf 2105569) (lf 7453178234893030866952) (lf 2105569) (lf 2105569)) (node (lf 3260743) (lf 891813893100847152) (lf 3260743) (lf 3260743))) (node (node (lf 10805780629) (lf 1116976278525526040) (lf 10805780629) (lf 10805780629)) (node (lf 8412634141899923931268) (lf 9150611991234194735176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076604459) (lf 828743704692031500) (lf 61030076604459) (lf 61030076604459)) (lf 3441021)) (node (node (lf 55528894341157) (lf 1117018059967332392) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449862223) (lf 1103489669972656136) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 855785094202769428) (lf 8121147495) (lf 8121147495)) (lf 94561490010123)))) (node (node (node (node (lf 1335429) (lf 109955995041803) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 900814488306450476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1008919579920498832) (lf 1103512759985618956) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2105589) (lf 891800697216483350) (lf 2105589) (lf 2105589))) (node (node (lf 1400971) (lf 1117009265149542484) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 1026930672914726964) (lf 12819226791) (lf 12819226791)) (node (lf 1558297154224275482) (lf 134702925938750) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3490077) (lf 891820489096872004) (lf 3490077) (lf 3490077))) (node (node (lf 12013756563) (lf 1035911484024455192) (lf 12013756563) (lf 12013756563)) (node (lf 4362592287) (lf 1117002666804314176) (lf 4362592287) (lf 4362592287)) (node (lf 107598678076773038304280612) (lf 738665112659066888) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473755) (lf 8781560015069509140550) (lf 3473755) (lf 3473755))) (node (node (lf 1302559) (lf 136347495333928) (lf 1302559) (lf 1302559)) (node (lf 13490512069) (lf 1117004865827848268) (lf 13490512069) (lf 13490512069)) (node (lf 15906480301) (lf 855771899526365196) (lf 15906480301) (lf 15906480301)) (lf 83567178874891))) (node (node (node (lf 2483101701) (lf 9329000500) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 8265060173910305767468) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1531287650685304852) (lf 1103503964563554326) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2105593) (lf 101165136936982) (lf 2105593) (lf 2105593))) (node (node (lf 253969) (lf 1117015860944044043) (lf 253969) (lf 253969)) (node (lf 12282388627) (lf 1117009263874179124) (lf 12282388627) (lf 12282388627)) (node (lf 14832853205) (lf 828739306377019400) (lf 14832853205) (lf 14832853205)) (node (lf 3522861) (lf 7453376408669798318116) (lf 3522861) (lf 3522861))) (node (node (lf 954846693886673028) (lf 1026904284635594776) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13624729795) (lf 123152416636992) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526599) (lf 828759097586614280) (lf 131407143526599) (lf 131407143526599)) (lf 3178857)) (node (node (lf 14966841503) (lf 954873077803057192) (lf 14966841503) (lf 14966841503)) (node (lf 8043708269824413548682) (lf 9150593986731289870426) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958547) (lf 6051207677487115059220) (lf 958547) (lf 958547)) (lf 9060122664))) (node (node (node (lf 13221666949) (lf 954873081225707592) (lf 13221666949) (lf 13221666949)) (node (lf 90673421184014633310388236) (lf 8412724198492798189612) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 2023623) (lf 16442982504) (lf 2023623) (lf 2023623)) (node (lf 3260681) (lf 909815095994433562) (lf 3260681) (lf 3260681))) (node (node (lf 1695883) (lf 136347495776267) (lf 1695883) (lf 1695883)) (node (lf 101717107859607) (lf 1026920777310011446) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 828744803935240200) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 7305766428382346068006) (lf 3375425) (lf 3375425))) (node (node (lf 12282224791) (lf 8412670144302153367576) (lf 12282224791) (lf 12282224791)) (node (lf 125908377182403) (lf 8486457146985404858440) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755017) (lf 8191246156226359771144) (lf 66527500755017) (lf 66527500755017)) (lf 3375481)) (node (node (lf 11476983971) (lf 1035944469373550632) (lf 11476983971) (lf 11476983971)) (node (lf 13758980237) (lf 1103458883646619656) (lf 13758980237) (lf 13758980237)) (node (lf 1859763) (lf 87970863185940) (lf 1859763) (lf 1859763)) (lf 123151745089547))) (node (node (node (lf 79791760533807327459983364) (lf 112157300195339) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 1035927976698888244) (lf 3288719399) (lf 3288719399)) (node (lf 1646745) (lf 1103489672254357546) (lf 1646745) (lf 1646745)) (node (lf 3277079) (lf 891806195445710890) (lf 3277079) (lf 3277079))) (node (node (lf 10805715081) (lf 6715389545532692463640) (lf 10805715081) (lf 10805715081)) (node (lf 136351858475160) (lf 8486457137089800208438) (lf 136351858475160) (lf 136351858475160)) (node (lf 1859683) (lf 765699906710355976) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 8781541988576371720240) (lf 3195211) (lf 3195211))) (node (node (lf 10805780617) (lf 900814488306286632) (lf 10805780617) (lf 10805780617)) (node (lf 1630279) (lf 8265096220299510841420) (lf 1630279) (lf 1630279)) (node (lf 13355938164705535279146) (lf 7453151215494289850380) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3359103)) (node (node (lf 94569074278532) (lf 819749693805723692) (lf 94569074278532) (lf 94569074278532)) (node (lf 1958095) (lf 1103503963624030216) (lf 1958095) (lf 1958095)) (node (lf 7986798647) (lf 1071957876316946452) (lf 7986798647) (lf 7986798647)) (lf 900814492534374444))))) (node (node (node (node (node (lf 548869) (lf 1026915279751708683) (lf 548869) (lf 548869)) (node (lf 125355869642884) (lf 981879282806980652) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040714439) (lf 134700912967692) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 8191264177221939052564) (lf 16577781943) (lf 16577781943))) (node (node (lf 7379382255801213173892) (lf 1008922874092453972) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449468971) (lf 116553870213172) (lf 7449468971) (lf 7449468971)) (node (lf 16711852233) (lf 1103490772168654896) (lf 16711852233) (lf 16711852233)) (node (lf 3490073) (lf 96767761514544) (lf 3490073) (lf 3490073))) (node (node (lf 1450129) (lf 8043555118842196099096) (lf 1450129) (lf 1450129)) (node (lf 12819194011) (lf 9150566945342316298294) (lf 12819194011) (lf 12819194011)) (node (lf 15369789635) (lf 891800696276959240) (lf 15369789635) (lf 15369789635)) (node (lf 3391821) (lf 999906881764573252) (lf 3391821) (lf 3391821))) (node (node (lf 10404368998033136959498) (lf 94565113888808) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12027736546106405347334) (lf 8265123241897275113548) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7315742797) (lf 6051207673089068548108) (lf 7315742797) (lf 7315742797)) (lf 3539327))) (node (node (node (lf 1597575) (lf 116557561364532) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 94565114052652) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698586323) (lf 134702523645972) (lf 14698586323) (lf 14698586323)) (node (lf 2007261) (lf 7305649325995941199894) (lf 2007261) (lf 2007261))) (node (node (lf 5167489029) (lf 1035947770391609434) (lf 5167489029) (lf 5167489029)) (node (lf 11215841098488869093392) (lf 981896874993221684) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510733373595) (lf 1103492972668338246) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227943) (lf 6494001601647080685604) (lf 3227943) (lf 3227943))) (node (node (lf 5704425491) (lf 7527091320773662916632) (lf 5704425491) (lf 5704425491)) (node (lf 175926223028272) (lf 981901273039798336) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099008066820260004) (lf 7305658325498614562824) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3408225)) (node (node (lf 6375596055) (lf 1035927976698888232) (lf 6375596055) (lf 6375596055)) (node (lf 1646789) (lf 8486511196778003169364) (lf 1646789) (lf 1646789)) (node (lf 16040911055) (lf 6493992581253686394892) (lf 16040911055) (lf 16040911055)) (lf 981868290979348504))) (node (node (node (lf 2483200005) (lf 100059853537291) (lf 2483200005) (lf 2483200005)) (node (lf 783720904639398026) (lf 8043735273822407524396) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14832804037) (lf 134701181567012) (lf 14832804037) (lf 14832804037)) (node (lf 3195139) (lf 8781541974282720559126) (lf 3195139) (lf 3195139))) (node (node (lf 385055) (lf 125351439925259) (lf 385055) (lf 385055)) (node (lf 11363716796102272647188) (lf 1026943867054456884) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1008927827197329612) (lf 720657313366704136) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3375413) (lf 765703203097755686) (lf 3375413) (lf 3375413))) (node (node (lf 10256524826167014998022) (lf 8043681219631762702360) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8338874188302428700867) (lf 126450951569472) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 891813890416492552) (lf 131407143297191) (lf 131407143297191)) (lf 3457387)) (node (node (lf 123156108132496) (lf 109958276907048) (lf 123156108132496) (lf 123156108132496)) (node (lf 1679437) (lf 1117012562409242714) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 720660612706942996) (lf 811059) (lf 811059)) (lf 9060220968))) (node (node (node (lf 188423) (lf 1026930675263766600) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 9150611975841031946284) (lf 95119232770189) (lf 95119232770189)) (node (lf 16577716423) (lf 1103486373316771876) (lf 16577716423) (lf 16577716423)) (node (lf 3244301) (lf 8191210137324945391642) (lf 3244301) (lf 3244301))) (node (node (lf 1695903) (lf 83567179005976) (lf 1695903) (lf 1695903)) (node (lf 7010591510958326464662) (lf 8265042165009354391606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2883681) (lf 720660611901636616) (lf 2883681) (lf 2883681)) (node (lf 3547567) (lf 999890383721447462) (lf 3547567) (lf 3547567))) (node (node (lf 153933305774088) (lf 981868288764755992) (lf 153933305774088) (lf 153933305774088)) (node (lf 125907571875973) (lf 9150566955237920948296) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731139051561) (lf 5534689831825006821388) (lf 57731139051561) (lf 57731139051561)) (lf 3506553)) (node (node (lf 8338730055520019054755) (lf 119853881704488) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854107422429315212) (lf 1103472077786349576) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958565) (lf 6494001592850987663380) (lf 958565) (lf 958565)) (lf 9329000488)))) (node (node (node (node (lf 286739) (lf 94565113888779) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 1116987273641361452) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1843407) (lf 134702523580428) (lf 1843407) (lf 1843407)) (node (lf 1693419988264583272) (lf 7010456384819777716246) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1138699) (lf 1035944471588290644) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 126450682822708) (lf 11879702699) (lf 11879702699)) (node (lf 15101141145) (lf 134703329247300) (lf 15101141145) (lf 15101141145)) (node (lf 3244315) (lf 111063023747146) (lf 3244315) (lf 3244315))) (node (node (lf 3422773267) (lf 83567179104280) (lf 3422773267) (lf 3422773267)) (node (lf 104466222497946) (lf 9150611981338590085174) (lf 104466222497946) (lf 104466222497946)) (node (lf 1035953273856082082) (lf 1071944681372106760) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391829) (lf 1071965575314260038) (lf 3391829) (lf 3391829))) (node (node (lf 981871590588432522) (lf 109955995041832) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15503843527) (lf 8412724216084984234060) (lf 15503843527) (lf 15503843527)) (node (lf 7315497005) (lf 7305586270103599759372) (lf 7315497005) (lf 7315497005)) (lf 774702701744422923))) (node (node (node (lf 1335443) (lf 125353386082356) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 8265042159511796252716) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728707) (lf 1103503964429336596) (lf 1728707) (lf 1728707)) (node (lf 1810621) (lf 8781397859094644441110) (lf 1810621) (lf 1810621))) (node (node (lf 112711552868493) (lf 1117012563684425818) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318457409680) (lf 112157300195380) (lf 97318457409680) (lf 97318457409680)) (node (lf 120410684874907) (lf 134703731245130) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162411) (lf 828759099465662500) (lf 3162411) (lf 3162411))) (node (node (lf 5704425477) (lf 8412535036313332006936) (lf 5704425477) (lf 5704425477)) (node (lf 4765294659) (lf 116555346772032) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 8781397851398063046664) (lf 1892455) (lf 1892455)) (lf 3539297)) (node (node (lf 12819112095) (lf 116553870213160) (lf 12819112095) (lf 12819112095)) (node (lf 1663051) (lf 1026937270387376212) (lf 1663051) (lf 1663051)) (node (lf 2105583) (lf 828755799320117260) (lf 2105583) (lf 2105583)) (lf 1035911486239457304))) (node (node (node (lf 10000343173) (lf 109955995140107) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 954857686116761644) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002017000365523092) (lf 12349341813) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 1071939182069088278) (lf 3318163) (lf 3318163))) (node (node (lf 1187979) (lf 126452897759334) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578662) (lf 1035953265466703924) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338079) (lf 7305577260705321746440) (lf 6510338079) (lf 6510338079)) (node (lf 3506485) (lf 855785095410728998) (lf 3506485) (lf 3506485))) (node (node (lf 100615582834835) (lf 900803495471939608) (lf 100615582834835) (lf 100615582834835)) (node (lf 55531042054213) (lf 8412634141893413404744) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071983720075411622) (lf 7453340364479616499720) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3285391)) (node (node (lf 2617548835) (lf 1026932871938015272) (lf 2617548835) (lf 2617548835)) (node (lf 1495254455082893380) (lf 1035951066711900256) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 2007267) (lf 765699907515662356) (lf 2007267) (lf 2007267)) (lf 109960491499560))) (node (node (node (lf 1237127) (lf 109960223342664) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486564) (lf 100059853537332) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1745097) (lf 1103503965503078436) (lf 1745097) (lf 1745097)) (node (lf 3244303) (lf 891802896910827556) (lf 3244303) (lf 3244303))) (node (node (lf 1140957193) (lf 981868287690604568) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 9150485880549023481910) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843421) (lf 828747002958528520) (lf 1843421) (lf 1843421)) (node (lf 3162439) (lf 101166479114282) (lf 3162439) (lf 3162439))) (node (node (lf 10268893321) (lf 1026904285038542872) (lf 10268893321) (lf 10268893321)) (node (lf 125908377182341) (lf 9150593976835685220424) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282196222757233557544) (lf 6124985642184786214924) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3375485)) (node (node (lf 55528357437477) (lf 1117015860944044072) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449731147) (lf 1103478674856214536) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 8191120062033862934548) (lf 2007269) (lf 2007269)) (lf 136348770959400)))) (node (node (node (node (lf 1106053) (lf 4295393291) (lf 1106053) (lf 1106053)) (node (lf 127005875298467) (lf 8412535047308448284716) (lf 127005875298467) (lf 127005875298467)) (node (lf 1843401) (lf 1103492968776024076) (lf 1843401) (lf 1843401)) (node (lf 1153058410315284664) (lf 792721505414152214) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 614411) (lf 116555346771979) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 954873077803057204) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 16443179112) (lf 1794139) (lf 1794139)) (node (lf 3391773) (lf 891817190561988670) (lf 3391773) (lf 3391773))) (node (node (lf 10403111059) (lf 981868287690702872) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 1026930672914726976) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 7305649318299359805448) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359067) (lf 891817186803892286) (lf 3359067) (lf 3359067))) (node (node (lf 19059130380) (lf 125351036878888) (lf 19059130380) (lf 19059130380)) (node (lf 40136939708425) (lf 9150611993433217990732) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941677) (lf 765699906978791436) (lf 1941677) (lf 1941677)) (lf 83572212269080))) (node (node (node (lf 1089541) (lf 126453166161972) (lf 1089541) (lf 1089541)) (node (lf 57727649128457) (lf 9150485875051465343020) (lf 57727649128457) (lf 57727649128457)) (node (lf 1744981) (lf 134702523662358) (lf 1744981) (lf 1744981)) (node (lf 210014640652350) (lf 7453250300183650320406) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 7527046280383705464964) (lf 123154362876000) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557187603) (lf 1026937269984591924) (lf 3557187603) (lf 3557187603)) (node (lf 990912328639266970) (lf 5534653800828964536328) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3375405) (lf 891813892295540772) (lf 3375405) (lf 3375405))) (node (node (lf 83572884127876) (lf 954846689523925016) (lf 83572884127876) (lf 83572884127876)) (node (lf 13624713411) (lf 1117012562409111616) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 7453250292487068925960) (lf 61029808136231) (lf 61029808136231)) (lf 3506533)) (node (node (lf 14966579355) (lf 7114063912) (lf 14966579355) (lf 14966579355)) (node (lf 99740291233317385788735498) (lf 1117009263874359380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2105521) (lf 7453376395475658784780) (lf 2105521) (lf 2105521)) (lf 1116976279800709144))) (node (node (node (lf 11074117765) (lf 126452897726528) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416781) (lf 8486484153190006341676) (lf 59926672416781) (lf 59926672416781)) (node (lf 1827015) (lf 134703463268422) (lf 1827015) (lf 1827015)) (node (lf 3178761) (lf 101165808435226) (lf 3178761) (lf 3178761))) (node (node (lf 1695889) (lf 1117019160485757030) (lf 1695889) (lf 1695889)) (node (lf 101717107957911) (lf 136347495776308) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967070927) (lf 5682272789415183171592) (lf 14967070927) (lf 14967070927)) (node (lf 3424567) (lf 999900283486847014) (lf 3424567) (lf 3424567))) (node (node (lf 12282175639) (lf 9150503878454858579992) (lf 12282175639) (lf 12282175639)) (node (lf 125907571876035) (lf 8043735289215570313288) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500755045) (lf 7453367386077380771848) (lf 66527500755045) (lf 66527500755045)) (lf 3359091)) (node (node (lf 11476967587) (lf 981901273039798312) (lf 11476967587) (lf 11476967587)) (node (lf 1495254455082844172) (lf 9150621013826612281444) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 2023635) (lf 891800697082265620) (lf 2023635) (lf 2023635)) (lf 116557561364520))) (node (node (node (lf 22541666230281) (lf 981896878281670732) (lf 22541666230281) (lf 22541666230281)) (node (lf 8707709976289488437388) (lf 981884780365135924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 2040033) (lf 1103490771497566246) (lf 2040033) (lf 2040033)) (node (lf 3162391) (lf 891803996422455334) (lf 3162391) (lf 3162391))) (node (node (lf 10805715085) (lf 83569997578264) (lf 10805715085) (lf 10805715085)) (node (lf 16644513974) (lf 8043735279319965663286) (lf 16644513974) (lf 16644513974)) (node (lf 1843361) (lf 8191047997842755108872) (lf 1843361) (lf 1843361)) (node (lf 3293511) (lf 101166881767472) (lf 3293511) (lf 3293511))) (node (node (lf 10268876937) (lf 94561490010152) (lf 10268876937) (lf 10268876937)) (node (lf 8412670170696942895236) (lf 1035937872572366920) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 58830516477995) (lf 7010429357724455305228) (lf 58830516477995) (lf 58830516477995)) (lf 3473789)) (node (node (lf 88253503491431971867082756) (lf 126450951569448) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1695947) (lf 891787500862357512) (lf 1695947) (lf 1695947)) (node (lf 8121147447) (lf 891813891221798932) (lf 8121147447) (lf 8121147447)) (lf 94567328546860)))) (node (node (node (node (lf 1597573) (lf 112155286732811) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 954857684640202796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 1103464382010146836) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 87970997403670) (lf 2105581) (lf 2105581))) (node (node (lf 1663115) (lf 1008926169741606923) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 1035937872303685684) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224209946) (lf 1103490773510832196) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522845) (lf 107762877792324) (lf 3522845) (lf 3522845))) (node (node (lf 14161240211) (lf 83569997676568) (lf 14161240211) (lf 14161240211)) (node (lf 11732417495893667069982) (lf 954875276826345536) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 107598678058756990325784612) (lf 8781388844198808289288) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3490139) (lf 999907975907491910) (lf 3490139) (lf 3490139))) (node (node (lf 2080595991) (lf 100059853537320) (lf 2080595991) (lf 2080595991)) (node (lf 13490512069) (lf 8412697198885266473044) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 891800696545394700) (lf 1957999) (lf 1957999)) (lf 900803497686532120))) (node (node (node (lf 4630585349) (lf 136348502523956) (lf 4630585349) (lf 4630585349)) (node (lf 10994736874783047434250) (lf 8412634126500250615852) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12544308434414017740820) (lf 134700241584150) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249018081) (lf 8191210135125922136086) (lf 17249018081) (lf 17249018081))) (node (node (lf 385041) (lf 1117015862219309152) (lf 385041) (lf 385041)) (node (lf 1466531) (lf 1008926169741606964) (lf 1466531) (lf 1466531)) (node (lf 14832853197) (lf 7305541231908302716936) (lf 14832853197) (lf 14832853197)) (node (lf 3178801) (lf 891802893152731172) (lf 3178801) (lf 3178801))) (node (node (lf 116558232961156) (lf 83569997774872) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161600707) (lf 1117015860944044096) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526567) (lf 7305703361494888349704) (lf 131407143526567) (lf 131407143526567)) (lf 3342697)) (node (node (lf 123705863954585) (lf 981894675969933352) (lf 123705863954585) (lf 123705863954585)) (node (lf 927853687049044106) (lf 8486529214475047567450) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974947) (lf 6272568606372032331796) (lf 974947) (lf 974947)) (lf 3489988619))) (node (node (node (lf 13221798021) (lf 954873077803057163) (lf 13221798021) (lf 13221798021)) (node (lf 11068532857727317475340) (lf 8486511174787770613804) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1630359) (lf 134706147623022) (lf 1630359) (lf 1630359)) (node (lf 3293449) (lf 87971265839130) (lf 3293449) (lf 3293449))) (node (node (lf 1302663) (lf 136348770959466) (lf 1302663) (lf 1302663)) (node (lf 135802102669479) (lf 100062672191542) (lf 135802102669479) (lf 135802102669479)) (node (lf 23623114846) (lf 7010438362724686807048) (lf 23623114846) (lf 23623114846)) (node (lf 3408193) (lf 855775195645329446) (lf 3408193) (lf 3408193))) (node (node (lf 6715326495144419672198) (lf 8486457120597125791768) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 117111747322053) (lf 954873079279550536) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500754985) (lf 891787499989942280) (lf 66527500754985) (lf 66527500754985)) (lf 3408249)) (node (node (lf 12013854883) (lf 116555346772008) (lf 12013854883) (lf 12013854883)) (node (lf 112713566560397) (lf 1103463281693196296) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 1071944682177413140) (lf 1728691) (lf 1728691)) (lf 125351036780555))) (node (node (node (lf 79791760605864921497911300) (lf 1117004865827602443) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228259887) (lf 100062672109620) (lf 4228259887) (lf 4228259887)) (node (lf 2039961) (lf 1103490771766001706) (lf 2039961) (lf 2039961)) (node (lf 3293463) (lf 909820593955225642) (lf 3293463) (lf 3293463))) (node (node (lf 11879456905) (lf 774702703086764056) (lf 11879456905) (lf 11879456905)) (node (lf 16644513944) (lf 954863183674900534) (lf 16644513944) (lf 16644513944)) (node (lf 6913040483) (lf 792721504474628104) (lf 6913040483) (lf 6913040483)) (node (lf 3244363) (lf 882809992917844030) (lf 3244363) (lf 3244363))) (node (node (lf 12416458905) (lf 918828887084204072) (lf 12416458905) (lf 12416458905)) (node (lf 56629748359235) (lf 8412670172889455689804) (lf 56629748359235) (lf 56629748359235)) (node (lf 13355929156955920744490) (lf 8191020978444014092300) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3383707)) (node (node (lf 125355869642914) (lf 94562295382060) (lf 125355869642914) (lf 125355869642914)) (node (lf 13893198023) (lf 134699302060040) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 7305793440084505690132) (lf 16712130791) (lf 16712130791)) (lf 900814492802809900))))) (node (node (node (node (node (lf 155659) (lf 1026915282369413164) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 1008900880973856812) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 1103472078054785036) (lf 16040845519) (lf 16040845519)) (node (lf 2023607) (lf 909808495569223700) (lf 2023607) (lf 2023607))) (node (node (lf 900799099506311300) (lf 1026937272333533268) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243495) (lf 119852807749684) (lf 4228243495) (lf 4228243495)) (node (lf 14295834777) (lf 134701986414640) (lf 14295834777) (lf 14295834777)) (node (lf 3522841) (lf 104465953980478) (lf 3522841) (lf 3522841))) (node (node (lf 1204243) (lf 8412490000317058220056) (lf 1204243) (lf 1204243)) (node (lf 12013887643) (lf 8412724203990356328502) (lf 12013887643) (lf 12013887643)) (node (lf 15369789603) (lf 909815094786473992) (lf 15369789603) (lf 15369789603)) (node (lf 3457357) (lf 107764488405060) (lf 3457357) (lf 3457357))) (node (node (lf 10671579283) (lf 1116987273641295912) (lf 10671579283) (lf 10671579283)) (node (lf 12027736546106338197510) (lf 8412697194487219961932) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742765) (lf 6272568601973985820684) (lf 7315742765) (lf 7315742765)) (lf 83571943735320))) (node (node (node (lf 1204363) (lf 119856096297012) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 1116987273641459756) (lf 57727112241189) (lf 57727112241189)) (node (lf 14295916739) (lf 1103486372243030036) (lf 14295916739) (lf 14295916739)) (node (lf 2007229) (lf 7453223278585886048278) (lf 2007229) (lf 2007229))) (node (node (lf 5167751181) (lf 119853881704459) (lf 5167751181) (lf 5167751181)) (node (lf 11215908654132681310224) (lf 1008918473160097844) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122610245066955) (lf 134703462809670) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260711) (lf 828753601907441700) (lf 3260711) (lf 3260711))) (node (node (lf 3556974613) (lf 7822239225953552613400) (lf 3556974613) (lf 3556974613)) (node (lf 21475369022) (lf 1008922871206674496) (lf 21475369022) (lf 21475369022)) (node (lf 1099004218327990436) (lf 7453232278088559411208) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3440993)) (node (node (lf 6375858207) (lf 100062672109608) (lf 6375858207) (lf 6375858207)) (node (lf 13490495625) (lf 1008922871877861460) (lf 13490495625) (lf 13490495625)) (node (lf 16040911023) (lf 828752500785184780) (lf 16040911023) (lf 16040911023)) (lf 1008889888475185176))) (node (node (node (lf 4630683653) (lf 900819990092513334) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 8265096202707324796972) (lf 1417261) (lf 1417261)) (node (lf 14832803989) (lf 134701315784742) (lf 14832803989) (lf 14832803989)) (node (lf 3227907) (lf 8191264178321450680342) (lf 3227907) (lf 3227907))) (node (node (lf 647199) (lf 125353654567012) (lf 647199) (lf 647199)) (node (lf 1387172460461588500) (lf 1035951066443415604) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1826911) (lf 6124985639985762959368) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 828759099599880230) (lf 3391797) (lf 3391797))) (node (node (lf 10256632915856673923078) (lf 8265042148516679974936) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1613893) (lf 1117019159478976576) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 909828288926007304) (lf 135805189808295) (lf 135805189808295)) (lf 3506539)) (node (node (lf 1008894837821472912) (lf 1117002666804314152) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 42336231399437) (lf 8486529217773582450784) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 7453178241490100633620) (lf 679987) (lf 679987)) (lf 4295294987))) (node (node (node (lf 319495) (lf 1026930672914726923) (lf 319495) (lf 319495)) (node (lf 103915728511141) (lf 1035922479409578028) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966907031) (lf 1103489671851704356) (lf 14966907031) (lf 14966907031)) (node (lf 3326221) (lf 747687708834709540) (lf 3326221) (lf 3326221))) (node (node (lf 1695919) (lf 900803493189976088) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925158) (lf 8412616117599299239990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843423) (lf 6125012661583527231496) (lf 1843423) (lf 1843423)) (node (lf 3178821) (lf 8781650069469870669862) (lf 3178821) (lf 3178821))) (node (node (lf 101715631349911) (lf 9150566928849641881624) (lf 101715631349911) (lf 101715631349911)) (node (lf 125908377247941) (lf 8412724213885960978504) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500509225) (lf 5682263784414951669772) (lf 66527500509225) (lf 66527500509225)) (lf 3539321)) (node (node (lf 1351717) (lf 1117012562409111592) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 747672312786239496) (lf 1695823) (lf 1695823)) (node (lf 958549) (lf 828753600833699860) (lf 958549) (lf 958549)) (lf 136347495235591)))) (node (node (node (node (lf 548883) (lf 94567328989228) (lf 548883) (lf 548883)) (node (lf 88859811120685952419553286) (lf 819749694476828716) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1679561) (lf 1103486371706159116) (lf 1679561) (lf 1679561)) (node (lf 206716307161204) (lf 8191048005539336503318) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 106507) (lf 1035944469373550603) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 7114063924) (lf 11879702695) (lf 11879702695)) (node (lf 16711950489) (lf 134703463465030) (lf 16711950489) (lf 16711950489)) (node (lf 3277083) (lf 122058140024926) (lf 3277083) (lf 3277083))) (node (node (lf 10403094675) (lf 900803493190074392) (lf 10403094675) (lf 10403094675)) (node (lf 103366039781530) (lf 9150620988537844842550) (lf 103366039781530) (lf 103366039781530)) (node (lf 1876069) (lf 6125057697579801018376) (lf 1876069) (lf 1876069)) (node (lf 3424597) (lf 111063023288394) (lf 3424597) (lf 3424597))) (node (node (lf 1812111373) (lf 116553870114856) (lf 1812111373) (lf 1812111373)) (node (lf 8486430125394151096454) (lf 1008918473831350348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429720636300764741676) (lf 7453160222693544607756) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 774702708119928856))) (node (node (node (lf 1597587) (lf 125351036878859) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 8412616112101741101100) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728659) (lf 1103512760522489876) (lf 1728659) (lf 1728659)) (node (lf 1153055660864929980) (lf 6494019608349008805910) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 112711552835717) (lf 1026943869403299936) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 1117004865827602484) (lf 1466419) (lf 1466419)) (node (lf 999920078253867210) (lf 1103512764146368586) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195179) (lf 7453277329477995986980) (lf 3195179) (lf 3195179))) (node (node (lf 5704687637) (lf 819738702179123224) (lf 5704687637) (lf 5704687637)) (node (lf 5033730115) (lf 1117009263874179136) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 828755799051681800) (lf 61029942616135) (lf 61029942616135)) (lf 3391845)) (node (node (lf 14966595743) (lf 119852807749672) (lf 14966595743) (lf 14966595743)) (node (lf 58829979623499) (lf 9150611997831264501844) (lf 58829979623499) (lf 58829979623499)) (node (lf 17248936113) (lf 8191120057635816423436) (lf 17248936113) (lf 17248936113)) (lf 83569997447179))) (node (node (node (lf 11074084997) (lf 116553870213131) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964941) (lf 9150539918246993887276) (lf 59926403964941) (lf 59926403964941)) (node (lf 1827027) (lf 16443179168) (lf 1827027) (lf 1827027)) (node (lf 3449251) (lf 738678310154043418) (lf 3449251) (lf 3449251))) (node (node (lf 1187975) (lf 126450951569419) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578646) (lf 125351439925300) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376087583) (lf 7453151213295266594824) (lf 6376087583) (lf 6376087583)) (node (lf 3522869) (lf 882806693175001126) (lf 3522869) (lf 3522869))) (node (node (lf 10268893331) (lf 9150485864056349065240) (lf 10268893331) (lf 10268893331)) (node (lf 55531042086981) (lf 8486421118188385828936) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108012517094375590) (lf 8191210127429340741640) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3309935)) (node (node (lf 2885984291) (lf 1035940071326973992) (lf 2885984291) (lf 2885984291)) (node (lf 1495237412451287052) (lf 9150621011627589025888) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007251) (lf 101165808386068) (lf 2007251) (lf 2007251)) (lf 112159514787880))) (node (node (node (lf 1368199) (lf 109958276907019) (lf 1368199) (lf 1368199)) (node (lf 8707655931444491223180) (lf 900819985864507444) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 2040021) (lf 134701181108260) (lf 2040021) (lf 2040021)) (node (lf 3260687) (lf 90170691747876) (lf 3260687) (lf 3260687))) (node (node (lf 3288473613) (lf 1008889885857480728) (lf 3288473613) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 7822338321638029361206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304993) (lf 7010456377123196321800) (lf 15101304993) (lf 15101304993)) (node (lf 3211591) (lf 7453376411968333201450) (lf 3211591) (lf 3211591))) (node (node (lf 12416393367) (lf 9150611964845915668504) (lf 12416393367) (lf 12416393367)) (node (lf 8412670172896167502018) (lf 8486529204579442917448) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030211084363) (lf 6272559594774731063308) (lf 61030211084363) (lf 61030211084363)) (lf 3391869)) (node (node (lf 55528894308389) (lf 1035953265466703912) (lf 55528894308389) (lf 55528894308389)) (node (lf 6375989319) (lf 134702523547656) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 765693307493105684) (lf 2007253) (lf 2007253)) (lf 94561490010119)))) (node (node (node (node (lf 1138821) (lf 9328656436) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 819749697295401004) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646737) (lf 1103503963892465676) (lf 1646737) (lf 1646737)) (node (lf 958573) (lf 101165808402454) (lf 958573) (lf 958573))) (node (node (lf 1155211) (lf 116557561544788) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 981894675969933364) (lf 12819226795) (lf 12819226795)) (node (lf 52232909840411) (lf 1103489673596534846) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 104464342908990) (lf 3440925) (lf 3440925))) (node (node (lf 12013723795) (lf 1008889885857579032) (lf 12013723795) (lf 12013723795)) (node (lf 4362592311) (lf 1035937872303685696) (lf 4362592311) (lf 4362592311)) (node (lf 59930162274341) (lf 7453223270889304653832) (lf 59930162274341) (lf 59930162274341)) (node (lf 3391835) (lf 8781541999571487998020) (lf 3391835) (lf 3391835))) (node (node (lf 156132396138508) (lf 126450682724392) (lf 156132396138508) (lf 156132396138508)) (node (lf 57729259986953) (lf 1035940071595622476) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676941) (lf 792721504743063564) (lf 15906676941) (lf 15906676941)) (lf 819738704125280280))) (node (node (node (lf 872488965) (lf 9060565044) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 7822338316140471222316) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 1103486372377247766) (lf 46734814781461) (lf 46734814781461)) (node (lf 210014640521278) (lf 7305703369191469744150) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 918828891648401546) (lf 123152416636939) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1499315) (lf 1035944469373550644) (lf 1499315) (lf 1499315)) (node (lf 999919527894007962) (lf 5682227753418909384712) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3457325) (lf 909828290805055524) (lf 3457325) (lf 3457325))) (node (node (lf 954846693886673028) (lf 981868287690801176) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 14161584323) (lf 1026943867054456896) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 8191120055436793167880) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408231)) (node (node (lf 12819095703) (lf 136347495432232) (lf 12819095703) (lf 12819095703)) (node (lf 120410416455883) (lf 8412724223781565628506) (lf 120410416455883) (lf 120410416455883)) (node (lf 140753462198448) (lf 891789699013197836) (lf 140753462198448) (lf 140753462198448)) (lf 94560953106443))) (node (node (node (lf 13221601413) (lf 136348502523968) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 981879283881033772) (lf 59926403915789) (lf 59926403915789)) (node (lf 2023647) (lf 134703731703882) (lf 2023647) (lf 2023647)) (node (lf 3211529) (lf 855771900465889306) (lf 3211529) (lf 3211529))) (node (node (lf 1302667) (lf 1117019159478976523) (lf 1302667) (lf 1302667)) (node (lf 105015777091751) (lf 954863182198341686) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967070879) (lf 720658412878348296) (lf 14967070879) (lf 14967070879)) (node (lf 3309887) (lf 101166210678822) (lf 3309887) (lf 3309887))) (node (node (lf 10671546515) (lf 8043735262827291246616) (lf 10671546515) (lf 10671546515)) (node (lf 117111747289283) (lf 8265096218100487585864) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273498697) (lf 8781532959386884407304) (lf 57731273498697) (lf 57731273498697)) (lf 3424627)) (node (node (lf 12013838499) (lf 1008922871206674472) (lf 12013838499) (lf 12013838499)) (node (lf 13758980293) (lf 1117018059967381604) (lf 13758980293) (lf 13758980293)) (node (lf 2023603) (lf 909815095591780372) (lf 2023603) (lf 2023603)) (lf 119856096297000))) (node (node (node (lf 40134926082057) (lf 1026932871938015243) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 1008906378532012084) (lf 1433647) (lf 1433647)) (node (lf 1843353) (lf 134701315325990) (lf 1843353) (lf 1843353)) (node (lf 3211543) (lf 91270203375654) (lf 3211543) (lf 3211543))) (node (node (lf 11879456909) (lf 1116976278524985368) (lf 11879456909) (lf 11879456909)) (node (lf 136351858475160) (lf 8265096208204882935862) (lf 136351858475160) (lf 136351858475160)) (node (lf 17248821409) (lf 738678308946083848) (lf 17248821409) (lf 17248821409)) (node (lf 3342663) (lf 7453376415266868084784) (lf 3342663) (lf 3342663))) (node (node (lf 12416393365) (lf 819749693805658152) (lf 12416393365) (lf 12416393365)) (node (lf 8412670172895966150788) (lf 9150620998433449492552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13355938164705535475786) (lf 7231790286609372577804) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3506557)) (node (node (lf 125905692565667) (lf 1117019159478976552) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695943) (lf 1103490769484300296) (lf 1695943) (lf 1695943)) (node (lf 974951) (lf 999900282278887444) (lf 974951) (lf 974951)) (lf 819749693805658123)))) (node (node (node (node (lf 1138823) (lf 112159514787892) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652230) (lf 981879282807078956) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6107603027) (lf 1103466581033435156) (lf 6107603027) (lf 6107603027)) (node (lf 2105565) (lf 6272631657866327261206) (lf 2105565) (lf 2105565))) (node (node (lf 1155085) (lf 1026940568519524363) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 109958276907060) (lf 16040583343) (lf 16040583343)) (node (lf 1558295504352788506) (lf 1103503967650562116) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227941) (lf 909835987118014534) (lf 3227941) (lf 3227941))) (node (node (lf 7748434236364146507923) (lf 1116976278525083672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819292335) (lf 1026932871938015296) (lf 12819292335) (lf 12819292335)) (node (lf 107598678076771388835266596) (lf 6272640657369000624136) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3539291) (lf 8781650087062056714310) (lf 3539291) (lf 3539291))) (node (node (lf 4228112411) (lf 900819985864507432) (lf 4228112411) (lf 4228112411)) (node (lf 1646791) (lf 981901274113589332) (lf 1646791) (lf 1646791)) (node (lf 7449960551) (lf 909815095054909452) (lf 7449960551) (lf 7449960551)) (lf 918817896196046872))) (node (node (node (lf 1409392645) (lf 136347495333899) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 8486421102795223040044) (lf 11745468587) (lf 11745468587)) (node (lf 1531287650685190164) (lf 1103512760656707606) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2105569) (lf 7453367393773962166294) (lf 2105569) (lf 2105569))) (node (node (lf 647185) (lf 1035953267681312868) (lf 647185) (lf 647185)) (node (lf 1466515) (lf 1026940568519524404) (lf 1466515) (lf 1466515)) (node (lf 15101305045) (lf 7453115184498247565320) (lf 15101305045) (lf 15101305045)) (node (lf 3211569) (lf 8781541981979301953572) (lf 3211569) (lf 3211569))) (node (node (lf 116558434312324) (lf 1116976278525181976) (lf 116558434312324) (lf 116558434312324)) (node (lf 15235342531) (lf 1035953265466703936) (lf 15235342531) (lf 15235342531)) (node (lf 127008828350631) (lf 792708308187611144) (lf 127008828350631) (lf 127008828350631)) (lf 3359083)) (node (node (lf 88521290481808) (lf 1008916274136809512) (lf 88521290481808) (lf 88521290481808)) (node (lf 981897982156300426) (lf 1026940568922259546) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974931) (lf 6493929535256949604372) (lf 974931) (lf 974931)) (lf 9328558120))) (node (node (node (lf 7231862348606289805445) (lf 981894679258415176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068532859376786243596) (lf 1008900881645305900) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 2023575) (lf 1103473179177041956) (lf 2023575) (lf 2023575)) (node (lf 3326217) (lf 828753601236353050) (lf 3326217) (lf 3326217))) (node (node (lf 1433735) (lf 774702701744554008) (lf 1433735) (lf 1433735)) (node (lf 105015642841255) (lf 1116992771199598646) (lf 105015642841255) (lf 105015642841255)) (node (lf 23623114846) (lf 7231799291609604079624) (lf 23623114846) (lf 23623114846)) (node (lf 3440961) (lf 8191246172719034187814) (lf 3440961) (lf 3440961))) (node (node (lf 1253401) (lf 954846691000483864) (lf 1253401) (lf 1253401)) (node (lf 125907840344261) (lf 9150539933640156676168) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273269289) (lf 8781541966586139164680) (lf 57731273269289) (lf 57731273269289)) (lf 3424633)) (node (node (lf 15235080355) (lf 1117009263874179112) (lf 15235080355) (lf 15235080355)) (node (lf 14832738501) (lf 1103464381204840456) (lf 14832738501) (lf 14832738501)) (node (lf 1108019663920054450) (lf 6493992585651732906004) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 125353654517800))) (node (node (node (lf 79791760605869319544422404) (lf 1117004867103031372) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449485359) (lf 1116992771199516724) (lf 7449485359) (lf 7449485359)) (node (lf 15101239497) (lf 1103492970789290026) (lf 15101239497) (lf 15101239497)) (node (lf 3326231) (lf 93469226631210) (lf 3326231) (lf 3326231))) (node (node (lf 1187977) (lf 7379472332187444281368) (lf 1187977) (lf 1187977)) (node (lf 12819341467) (lf 9150539923744552026166) (lf 12819341467) (lf 12819341467)) (node (lf 7181475939) (lf 101165808287752) (lf 7181475939) (lf 7181475939)) (node (lf 3260747) (lf 891817192172601406) (lf 3260747) (lf 3260747))) (node (node (lf 12416393353) (lf 954857684640038952) (lf 12416393353) (lf 12416393353)) (node (lf 12027628456416746422278) (lf 8486457149184428113996) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13355938164155175485482) (lf 666609717644263436) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3408255)) (node (node (lf 1026915284114751620) (lf 900814488306352172) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972619) (lf 1103512759717183496) (lf 14966972619) (lf 14966972619)) (node (lf 2040055) (lf 882786897804951572) (lf 2040055) (lf 2040055)) (lf 918828887084204043))))))
set_option maxRecDepth 524288 in
private def p30860 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17b4292421980de08621dec09d07790f0604e83c0844301bc110421d80de087210dc06f0435087e037821e848b026c122438f80e20e3a0aec06d02b902160358084811701ac04540b3812e02ca058c097016102de04b80b68a4717b4291452b8bda14aa293c5ed0a4d14a62f68528889b17bc226408780d6021a30ac5eb0c293cae04c8f2a831b02640c644f9809e13e27a1c0511e8541a614f8ff6a0cf01b40d5816702b94196667818f197d1ade3a986b69fe303c47f843e387c613c2831c59b04d9367e6cf818f1bad40460cf806705964042830c4f50385417e26c905d885612d236bc7210dad1c0e36c87028d131da4344505b80de06ac16d815ca0b306ac074505780620dda82ac14d023d3d160288f44a0a70a642d4466f80d6013c04340cb8cde032a0bcc04f02f1414608283f701d1413e082904d87f203a2378c6f10151412e0498fd8a0931bb432a50478dca1b8c19550458d161bba821c33120493f5e7eb80ca9f7b0a047de50418dde1bee3b586faa07f026c14680e8877f02741df503d820206fa81dc2ab01d140e608081c0a06f041481a43c3813a0f0a81ac06f051e03a2819c0d501ce0ab2818c77f0c651aa616586a8a05f139c26c502d85963f62815c0370151408e07883e9204540a607883ef0a66408a339c6730195409e06880e3055940962b983b4a04708d41cb864980c61922334c66901950816102820ca04305dc09a501f80c6089401d80789fcb19643604fc580c600f41cc807a8d53018c7f287210d52082c00680031f893f96031865d0cfa3f927ebcfd7041d407612382ac8d671c8435946eb8eb21baa7abc0591ead406e0ea82708def1b6437b46f18de2032a80cc05504ca405e0ea81faa02b401c195474d83a61d32809c6590cc9404608581429f6f01bc7db4239812608e27fdc5e31ff5403e151832aa01b0fdc2a4500b80b204d2804c0f704d20ab27e3c09701ee09a47e350078ebe1b7a802d003123a04a455c5003824e04bc4af5001851e0862306c60d1fff18643ae87710edd3ff60b484689f6f0a3c7db4ffb8be2183238bc7710e2d3fe6150859d0b6d1d7e3b0875e8ce319c4065470d8ee21c323bdc77d0ef63e8a7fbc3fb01d11936079864c9feb074c0fd408380d603fc04146ad8ed21ab2352c7590d4919663ac86589fe3019c1148ff0828b01940a24fd980ca3f627f9c10309ea071a35fc5e905823e8430646af8d5e1afc1524ff1807201e2331c76b0cc53eee7dd82a49fdf194c31b4fed8bc6194c7d14fe98d463f763b586ae9faf3f743524fd580ce3fa2378c6690ed21982350c0ef04a20a92326c0971fa9190e35086a90c86193432a86f51fad19b633680ca8c93032c334866d0c86192432a86f11faf3f5c03e4feb8eb21bc27f4c1d104193f9e19883869fcb01e400081429fc7198c35fc76b0d7d3f8604e8fdf87ea03a27edcfdb019519e63ac86789fbb1d643364fdb8cde3d8c0a14fd9819619b4324867902911b0e32686c29faf00141c046758ed219d27eac04b01613f2e0328fca9f7301e40658fb90ca91d3614d806f05ae0862347c74d0d1d3f4e1cd83729f873f0c3504fd185360baa7e7c7690d413f3603580828d171dac34546ed8ed21bb2335c0cb0d161dac3354fcb82163f26065866d0c9219e40a24fc780aa02c233dc67b0e9a1a9a7e2c14300f219d47e1c7690ca93d6604e8f589f8319343544fbf8efe1d063b88740840b1aa4065864d0ce107f60fe801b04093ef60e8820a9f77032c35e8fb98ed219a27dbc1d30431022603580889f6b17c431a8fb39e5e182a7d8c01d1f5f00c40fd43a780a20e9a7d6c5f71f5718d4329c77b0ca61db63b686189f5307740ef85de9f4f05541754fa58be6156c3054fa38be218da7d0c75d0d8f1dc4363464f8ebe193c36f83249f3f0a841924f958c3213847ca876e9f3b3d6c01946518ca21ca426f4f9b8bf218da7ccc6db0da31df43684f9789ba1c347cac7710e491b2636483270c9e1b7a7c9c2c31ebb18647ae86c88c1f178c30747578eae17227c8c6970e1f1d8438747158e2a1df434946858ca21a127c7c77d0e293e3608082ac9f170c2c18682bd04893e2634b8f878ec21b227c2c02d005e14327c1c1e3053209127c0c29504893dfe26e8f7d8ebe1d843934f7b8bf20c5c1664f79803200bc1b84f7783ae07541874f7586160c3c7b9c09b03aa0a5c1224f7188ce118408f4f6f822204d27b6c09d07fa0cec1e14f6b826a00b41004f69854a1a843b486bc9ecf0c4c1874f658de63d8e3a6867a9ec3036c07080329ebf18643988f5d8ec21dca7adc1d703b2177a7acc3ff07853d5e0b881349eab05f42494f53880e03a27a8c4c909c105e607d806b02f2020a7a1c0fb00d605ec7a14f4f82e6124a0e4c0cf01ba07120e1c1c901a2070a7a6c0e3038913e603580fd010d13c627c84f10c5d0eee04e833507753d2e1fb8f4980e20e6c199838e874f01ac07f83a7010d3d1e1fc84d89e8b01ac07f8f43874e02121ddc3d707ea0eea7a0c619064a1dbc3b886dc9e7f0ebc2c284991e7b186438a877d0ed93cee2f1860d0a363ce63ae872f8ee21cba79bc6190d6e1d4c3ba4f35898218ba799c3af093d3cc631a8f2f8eb63cb63be877a9e5704740c64f298bb217542a78549053a0862793c5e30bea183a792c427085200ca305c5e30c15) (ReplayFast.packedGroup 6 0x5f4179514380b204ea8a0c7290edd44fe04d829701d144f614d8218a27704240858d669f9301947e451398496074411c513780ba00ca89ac1cf049a08e2899c0fb02f60212898c509225f18142ef512d87e214bc1c050ed87fa43b226ec4dd0e4a1c9c386875f087e10ec1c985bf0c1544ae235847306e144a67c386dea24f0adc1845123816609c246bcf2d0c6522ce26f87838e521e0a447c4bf0c5d20ce300813f8c76185209cc13f003204e21e7d123111e0f3c46b883308ea22ca419c091011e20cc892c69d0e5a1392891c3cf08de235a890c6950e4943e614b8322a1db0cec1c750e38d3a065a3a1c72b0e850de62c8862e86df0dbc00e8378919f18ec31748c185621b3c16048a38e221dba1e7c3cf10f31d7487b43cf879e23043a088cf1013160c86d43cf879e22cc31f90f70eba1c5c1e788b321c616442f6862f21ee1d742f1831310121c1237cc42508990f3e87b875d0e2e43e437c83cf111e1a54048808f106720cc0cb43cf8122025404790ed2202228c25d844d068e0d9c1e78878a23f0d9c226511d8df21c9288dc5870af71db436c857aa233055488bc60708d1445630382e8a2271d2c39f857ca2231764292852300ba0cdc1b846b58db21ad2887c3670a514436303815505d1442e26384b0a2130c5418551078d361dba882c5050a45440e2838032a203132424e50ed8122025420e842521d943fe38890fd8eca183a38cc41f0e3243ee387843aa1f30484048808f21ee1d7434a8196a1ef17c430750f58a0e141401950f3884a12ba878c42b096140ee154903aa1df0c4c31750ed893e228a875d007064d43a63a4869d0329439e0978196a1cb1cfc3a550e38122025425c84bf1146434444750e1862a0c9a404c8090b0e233a86fc69d21ad43760ea8244a1b7025404990d2a1b33ffc30750d5a1aa1a5a86bc091011e0652419c12f106543563af860ea1a713fc2be50d1883e127a867c0670dea3fac7e0866d00120832866c09507da19a2732c01903f538f625e84b49c1f015c0594e0d9c1a067471e4e0d9c1e38340d28e649c1f068c0cf81a71c1d432e08190989c7b06840cf8e3ca1930e04863d04900f941360d7810320993d9603287571eca0522330c6750cc143162f68200a18700f40788235073201f2860c03d072a0e04824807aa17f012c05950bd89aa42ee21584ae895312a479550b988a612ba85bc1a30596050a85ac42b0972134425746af84921aba859c3ab011516ae2d5862ea16314ec2a085dea15f14342ef433d867e0cf42ef50118596404433d820aa15b3f9c1b850ab87ee0e3a854c41f09313f0e0e6901f1f86082a853c06d036e03a2852c2910559428e27581c6a1430a4c156505980da416284fc5b50b6618ba84ec0e70835426e24a8184a13313ac0e25097898618ba84ac323056e0c3a849c2910376413a7a9c1bb1ea54246196837ea11f01741b85069836e01b4834508d9fce0dd2845c27b0a62168a7a9c29f1ea542260188200a10f3d6c1005085828a3d8c009508387ee106a840c33306e141fe0188372a0fb19a433986550dee01f4002837e9ed309ec2988f6904190bb60ce810b05d941ee01181faa0f33d6c10150779f863ef283ac5eb05ed41ce12380b087c702cc1f181c4a0e306740858144a0df0a7c137c40501d109ae137862b04d50e861d0866ea0db3d7c28f505b805a080a828c0f907c202d2821c33306e940ae16482f2a053040c0e046af84f2073c357823aa04b1864811c6e3064d3f9e19c83370bbd3f5e14f83228d3f1b4436241f583ea1a7c3584f6b8206106a3bec6a71ec605223bcc0f901611dde30382ee8eeb181c17342ed8cf20522172c2e50bae0bb23b9c10b02911bc604786f0840b019c102477180ce3f5a3b5c09520451da613d90288c8701a43214761812a40923acc09520851d5e1f58fe68eab01647b5475380e241423a8c08f205501f6031807c80f3018c03c407f80c601fa03dc06300f5020603180808a3b179428e451f8bca147a105c067041502a604780a88477024c11d4185812206121c1c06907050e060348380876702541d9437f80d20dfa1c3c069070d0e1603483848423019c108420d80ce0832107c067041d05260328148828f01940a3414380ca050a1d8c09507610b162f482c4858717a416142c78bd20b1a21fc5e7087d10f62f3843c8877179c21d42c18bd20b0211ec09304790ed604a83b48873179c21c45198bca146228dc5e50a351d160b3905a8e631d843ab46d58ec21b52341c7610d051cae3b087308e0b1dc43aa46f98ee21c1234ac7710d29191e3ac86468d3f1d6434f46698ed219a2320c7690c811b963b486f88dc71b9437146cf8dca1b3a35dc6e50d751a76372869c8d0f1b9434347298e561ca238ec72b0e391c4639587108e131cac384469b8e561a6a39fc7530e891ce63a987388e0f1d4c38347338ea61cca2e4c77d0b911b663be873e8b1f1b642c7474f8db21d4239ec6d90e791c86390874e8c8b1dac32246e98ed61ba230cc7790c311dbe3bb86188eab1dbc30c474b8eea1862325c7730c3117263aa85c88b1f1d2c2c740138c96004a323c6470025191632280128c831904009431d833e0a0c18e4fbd80ce3ef2835c0f300963f32800c06f20013e0e04d8f829f03026c7c04f6f80b23dba05cc097017102d604b80b48a4b)) (q (ReplayFast.packedGroup 6 0x331c6688071199a136c2718391004a0054238845719a60e4c2998ccb06ea480c26e48d58de63fac7b1866d000e051245fc39101c2033c20d83c500d6124c261911f084611341eb8ccf00d601bc6638071199a334c6f48533117e2352446c4db0aa201c4035888d248f48f46a252459fd60e1a446d21d0aa201ac0bb888d1a95490e27f85830a3522361c8806b0aa201bc69184e3004a00541c985331a8611241ba922709bb235426e888ca483140c29248bf8ab6158445f4d3f9a7e34aa91fc17705f948f60bb921ca45f48bc1c884e3244205dc91e8395247d48f60389240a45f0e441cc8397248915462a8922f072248f49218399248b138c038922102ee235c74d524380e205dc920c8d71d4148f62a8922f072a0e5c91e8177247f235c74e523d8aa248bc1c884e3244115469178551072e48ee91c8ddaa0831b1c1634de986620fa407080dd0a5a136424a9041070d15461c884e300e201bc01280151bd2380c1cc822d1bfa15443f0922706ea11c446b8dd48aa3156c3f4454d8aa2174c2a6523982fa235a917c071245e48de6fa9235872e37e2919c4491d1148be1c884e300e248bc2498449246348c41cc83951e1548c678183971e0d48be238922d8042005409e5073a0e60a92915ceeb04963bca72cce59031e36721bcc5ed06f148a6038806d1c3605846ea511f8846130c88f52278c06480a912c5f10c65488e7bf8ffaa44305dc2248492a43f05f40e35041a0820ec28d4c0e1004a46a290ec021002a04d290dc33107613f2e0ce8fcaa4331d7490bc6c70581484666291d19972063c6724f2381ba033c0af8f22a353164c1de50c98022000c86450c18c7646a2815c5910a453f961a886e90cad3c8e0e087869e3b1954376837e9dcf04ac21f4ee5865a430270bc6cb058122ce7f282a48f0f01b42b5806b19fd15ae6e781611c2d138e3c3815f08f2235c237807100de01b477284e302c2386c70e88b31c21138e3c3847908de057c46b8edf1dca1824038806f1baa372c8cb8ddb072e216c43084e30e4a1cb442585330ad61c34371873d087e0cac32f90c29dcb057c76f88d700d64744662477d8efa084276fc021002a04ea46bc0dd019e071a459c397045a1f2a3ccc7991dca3b7c2978ee68f331e6478e85311e3d1e6629985351e451e1e23e87868f2f235c39147878f0e1eb43cb87a70f320c5c4598f9a8f5b01bc0368601056e0baa3c3c7a7002a008c308878720561e5c100921124061eb490ac5f7116618da3c3c6110f0e1e64150807100de16c42a887ad0bee48543cb9211242618da908c06f00da484290ac3171f36484e192920d8dc61e1269fc2231a7d1e1e3c380dd019e071c9065211862a0adc1774d1184563442907ccf9045633f2906c06f00d648348f88d0aa41b01bc035920b19f2089c67b520b845a08d473851d3a3a2474a8cbc06f00d6465a904cf970871481e11482251d5948160088386a40701c403792018a06153a8c2c627230947fe303833ca3fb09ec10246438c8608328fdc2b723f30c4c18551f7851208328fac04b01e60212375c6eb0df947ce7b0838ea3e33a141148e76a3df3ea410c51ed8766168c3908700a3d7125c0c24773833a1dca8f4c42d0686177a8f3c01b026947961408210a3c7068c0a451e1897a0edc85e51df81e6021a8eed0eb1ff5476e2008343077947663a5873f0aed1c6e39f871aa3ab47548ebc127025e256a8eac91902522ad28e9c7a1025e1e4a8e8c129024e208238ac7150329473e2f9860aa39b108c8e5c6070bbd47260268088a38f0d348e2c4ff0a31464e0aa860708f6470a2dfc5bf0b82464a8e1c42b095e43b423444378b8610dc28f51c18a06148a8dfc7090e691c1e2c680a707ab1d2c38383d48933132424c51bd86aa0d9401951bb8b1607b4151825ea3730c5c19351b780ae02e28dacd231d9e0e5476851b39d863b4c2b98ed8a363082476b51af8a060e242a751ad82420b128d5c5e321b146a62ff8614a34f03648d2c0290431468e3888438a3430b0c367919f8ece183a8cec097002e026c014820104e51b2e39986caa3370ac409382c2a3330ac416150e3a1c61862729ce5303d607cc3ef4e538f7e07b44184d958136394c6ca818f1b99365604b809b1b29463620f843a904b027404c84bb23191e8e4128795025e1e8a412c129024e20928cbcdcb198a08b46ed5195875e15f28c9c43b23230b0c8c7c6cf0e25463621284b4a317005c01481faa31300dc03c5187813239428c2d0c504e5394e04d80991ca5460e39f8578a303140c2ef517f84e6395e00b80290401374687285789b37395c6e8818f1b3545f6264849aa2f7027404c905ca2f300dc03d90130ea11e063988780a2ef43ec3255175914610e28b9c02701ae05bc0ae5171852a076c10d516f873208cc28a89c0a2db0a3c8b1516b93b227241a589baa2d317a4363870504ae0b1a7d6c5870b3e3eb20f0c1e103c6177a8b3c5df03c60c3a8b2c7170e4a137a8b1c1d3043545861f48331070e41041da515f80ce0734320515d87da0cc429a8386a2b714d41c25159877a0f0c25e90f0a2af0a1c0d3866ca2ab03bc65c51538bee18d28a8c101035a03a23bdc77b0eb53ce679c860aa29f13fc28f514da27e03a404c830ea28f451c17d514b8bc645267ff8f26a28f06b423a81c6a18f431c1c251458592) (ReplayFast.packedGroup 6 0x335a458c4c308991f4620f84388f0f1c3426ec72509c9018603080a905fa018423791d309b919163198f2f0c1d03160e68e0080c31aa426e80a9018a19143e8806086fb193c7fd406199720e440be815f00e201bc0358787078a01842d884110a9a0df45f08d071a1634341f483310a660a2445891ed0ade220e8a084e486fb01bc0358cf880c301bc0358cf9007e027c084806b19fa341c8aa827b07d20cc41be819d0346339468080610dde0e1c2998d0a80c301ac0308883060a33ea1bec061007e027c047810900d63f6c1be82cb1106340467d830523a132e60be806b199a32e23e8c3910c8a0f5c3c347bb8b9e13ce2e5846889db13b427947a783f614a2322c6a9015203140be864500d6342a322c06b0726340a1bec67702890316054817d0d520e541cb80c5199a3a72062c6a9072e02a40be806f1cee1aa41cb839509ba00e4054817d02120df474e839702fa057c1c888b90f0e0f7c6d080c51cde332c84f437d815205f435484dd06fa03b40788d9686fb05f40af837d0c891e1e07080cf004a005420d848306e119161cb8e8486fb0e5c7f8822904f6197436182a51b4204247f886550cea42dc1cb824b031e397474b83051cfd03160e68225011e03b480f86550cea3f3c8af814506fa031410644e38fa204bc3dd40a9815213740af81210f4e1e1a054c6a900d602a46fa8d4281531374035806d1bea336c084806f1a462fbc3548ccd197600fc27183c507ae0f7c6a383311bfa02a433b90b71bfe35040d2819d1a9233b417f909f1a9637a469d853304561f82054c08f00de01ac69180df00c2008c3318645110607346978d13048a091c13080a901de34ea6ffcdf500d613740368df119b537f60358df509ea33fa6fac6a9072e07247484df1821205126f7c1a502891aa635481c989ea0722666c0cf002a0f840594ccb84ce3332358c39919391aa666584dd00e237c474186a91c1201c46f78ea08d5301c46ce80ed00da386c0378e75024248a401c80df019e39646fa8e9503460a1c35482251cda0ab412382610d6239ea6fac0df019e01c41828e7b203a1ac603780711cea074414080ed04721ac432c8079045a3a826f8c4dd00e201b470d810900de39d40908ccb24523fc413d86550d5a19d485b8e951be2367472c8305227239ea6f8c4dd199601c4090922900de39d47f8865d0d8609ec11480f1019e00548394def87320f8474d4deb80e2005401190c518d1333600a907a89e713cc3174ccb80d601c46a287d91a09220e04981d10c891f660be87a781ba033c0df45518bb2113226ec07100d613743d385510fb233340358deb1996220c6814deb80d6008400a83932042334a6e1c493199f130c211844c8fb31e9c26e807100d6350c6a245518f4e01ac2a887d9199115463d3807100d61544666d23d1999235e038806f0c06153a2a8c4dd0f4e154403583930fb2332a2a8c06b0aa2334a441c17711ad1e9e44183990f4e1374038923100e248f47014cc78c0611a2661c2510151220e03884dd0f4e3c0c91e8dfc8f4f1374038923109ba0e541cb87a702ee37fa3d3c4dd072a0e5c90e8dfe89bb1374271c391004a005407080cf2256106a26ec88300420054271841109ba1e9c661839719860f141f7806f00da01846f58dc307ae0f840d28e071afe0254663915d1c1616c46f8924902be235c6ed4cc781da02540378deb01be018401186ef1fd6198c33687510502091c1228dee998701ac1e283ef01ba01bc0308021198e0f5c667833119a614cc3ab86ef0df60ec424a8497031a330a446c07100da17642e984688f4f220c44687a700e213d46ea488d91061e9c6fa88d7111937d6038817d1ba9220e038922d110637d246ac6cf058d220e1c8922d09ba220c0358025002a0dc41eb8d47078a352c198806b00de348c1f780dd00c2008429987570dde1bec1d88495092e0634676488389ba0fbc1c88025002a48b41b883e107ae01bc0368061072e48d47878e3b1dae36cc04a81a501da235477a924902be220a46ac06f1dae01b471d8025002a0dc41eb8f0f00c216c47898edf051245740af88d4a45b01ac0388449246e33226fad22d1be9492e2eb84689f43182c7d082c2a49303c4114827b0cd23f2432a800100f1491e0e88204a4770a0489a4fd585023f527e1c2251f8548be3bd8ffaa4430f1c1d84e09819e00540594e01844647f245cc025002a17bc2f683748aa305dc45c44dd89ba1f642a848b988d63b7a441c4491dbd1e9e22487a68fb311ac91647a782ee3b7a271c44902ee04da26ec55109ba0e4427188b91c021f64458855b0be6182c3ae86c70e1a38241ca87a71106124c46b9232910711c4441843d0b8e0b0c4144e0989ba1f6445884e31172156c2a8806b247a352a3ecce0109ba154470484e300d61f6491e8d439a960e4c6a147d991720e4403592210fb2352a704c39100e2009400a922f2462112491383748f4f05dc3d34e018aa248b470084dd08e21e9a700c55100e201ac9234df98b820b0a45fc75d0d8e4662446c0711ba9154626e855100e2380470184e709c622e43ecc55b111915462a883971bf23824273923a8f4f1e9c03b87d88aa3154423a84e28aa301ac0378cc719a213742a884771172334c299888d8ac222c491388ae8aa3139c45f44dd80d6136c2a884e3111a334445f806b00de))) (q (q (ReplayFast.packedGroup 6 0x10948f584b09efb3df430752738e5213928f5c3b7077208dc04e83ad03160c148ab8425002a47ac237806f00da130c9398367089a04d40bb82e5109649dc03090eb108d49de03088709097018442550eb862e43aa939d27324ea436c0308864a4eb018443651eb89860d748f552738bc617a441e51eb889a121c09a51578316090418984250986455c01980ad06d2113408291eaa4e303fc043526f862a0b32070c02501c118f62f5863d0c5d434e150832aa02b40543074e978b06434a38dc2fd18c516ee2fc83170c69038607083c2893f3a5c2dc85bb0afa1c6c24f4e978eda444c7c78e96a4db0f0c935c343066a148a0f1c1e303aa14928d8c28d236149a61af91c0a4cf06c408a818ca4cb183c931c75d0d8e1c348a05261a4323fea92fd0d5032549763649198a1f7444c32585c321f537e6382864b0eba3e1c6fc860aa4b7060c0c952598a06494a38cc7192479495e23e81389e7b3cf491e5255a47a2d8a929c5fd0a91493623e924ca4a33e1c163524f862a47e2926c341005e17ac2ff846923d20adc0ae52498a02444a279c40909e54106820875ca47b107c24c523780660afc91ac42f0bbd48c62ec8468a45b436c54d52298646487e2178159222d482e0ac91f1885e047a410c05d040113ce410920b23e20f64279521da43a2f42279c3c3013a0aac1a08313047e3db484f85d123f2429c279521d89922f12905c821078600bc1a083131eda06340d891f107b213cc84f50078656401c30551f785161bc25a2cb49168a2b747f889b4a3e320841e183350686090418983db04ea148c8f683c2919f17ac46751ed803a08028f5c05904e93df67be84e4904312f441090f08ef71dec307457f8a02167c2bf48bf917e3c9a875d0eb1e4d37ee1b58df783f214a2410c411104137ce6f98dfb0c6237da8f2c5c50585456e7c382c2a17f30b46138631185d22be2f185e7157520b60d480e890430f6c410882d217d218628183d70a4520b631083b707720274457882d00c2103c43048af876e08dc04e83ad115e456a8efc1e7058d22d62f490db0c96444c5d18f870b8a4792457c8b51052477c45751e5825e0b0a410c3db217e0f5c31083b707720274410882d111a148a40cc061103120b6120818b22ae00cc08281f904e920861db8237013a0eb4416882122b520b641691c78306471a416c3b7046e02741d6882d22b5463e2f88f3a905b179c4164f899f120b1a7c8c12f110d224e7c88192910f10fc8c782c690b7018442d48219042224c44391df8bd2436a41bc12f03263e4421f482d905a436c41b51d18bca47362c18882a38f04bc89051b1853216da890c4e52242064a8c2c12f1b9d457e087813ca17f12b425e83b7013a0c4c31790bf22b7104c8ab50bf8b9642fa8abc23f031203a28aacab5157245462f290db8b06436a8a7cf870e1e450621d91398b8e0b0a871c75f0d2d436e27f9112a197179c09790e2a19317c486c50bf80da01c42344fff9ffe3fea85bcad10b062b5283dca8f0b062a2a839c1a9038940860d88468a03f0fb48f6501d8c464612808d20b23e13fc62ae91b09fb7019c8ab4f65834a3d927ebc28720213da61158f689c07176c7014d978b06365a661c04119853ece0d091ea9f37160c8e34f818bde4732797c3f122b53c0e14891509dbf0a0c11c476187da1d823acc3e90eb11d5e0348756999706d46654e958b06453a736c3171f3536a60dd8fd6900b03e405947ff835e432a3a8c0ed0ea1012e02591de895306d425447478166015c73640b59cba207405a40f581ea1ffc04780950b2a16443a3880503fa36a2402c5910b2a201273ec3bf077a10946d1c33508991ffe3ff80f5011e024c3a385950b2207f44028da2903b006c00e880d848a039c1de47ff8e8e1654666880d0ffe0f1473e80e705320ef419d881c9cfb33343ff83c5048a00c41de840107fa20762c08095012615341e7881d0a0215f270dc5350c8503d63a38e951c3603d406985950ffe0f1473e4e978b86127a73ec095012602e400d82451cf93a563a387ff078a386c06a83bd003a165405c4e1b8ffe0f142ca80b690df12c42ee830e900b386c0f781eb100920363ff8581012a023c049880d0b2223140f9825d0d721c241e9834f06962254236886e9cff02e4736c01d00a61be41e04e5d81a60354122803107793966203829901d1386e3ee81f30f6d20362ca880c9c1707cc12e483982420b1a411c1d3043120762f490e48fff16443ff859310ed1ffe2c985950b02023c04987ff03e621ec12e86b521b5206e15b82e68e8f160441c8591105e436c3a38709012a023c2c9881d07a60d2c40d834f08da208a704c28f043d381e01680190401380e185831106263e0a700c1d3043937fe2ed854e9bfb03e405b4643a192190a6fac1d123c937a602c813c9b433c3c78985731dd9365e1a7914e9a87181428185489a0f0c3c1308f749a032a6c0978b5899fb0d3c1a689b899f719ec0a340f381e642fa676c425096133962ef8fe719b7142c0194cd78be23ecc3194ccd83b63e02665c3ff0956136265cc59505592f8600e81348fb3180c2a446a9836e0c8a28cc28f0435033e2c48518815314d48fb406180da01ac03080a90d5203740678be10fb2487c66b47d9872e01b43ec8e1c97c301843548be1072e13d40368e1c97c313d4036806b00c2) (ReplayFast.packedGroup 6 0x2e0c97e8b2e95df17a457792d116392bbe2f4919f15de4bf62c2861925d31b3c371831321fa0cac15782a125d20b02577d0eb15dd467e15b85f121fa467a978c31720494aee54288af1546161430c86e321fa0adc8dc8a72a55307bc4db51cf854209b27cfc555239d12b627984ad1f3e179c1d692f1258a17b4954812f245a2f5c5cd834f25754aa62f38acf15aa2ab42c492a91ffd4bc65e892af15913e7e18984f30af6179c7cf84b9258a21bc2f6818325e204bc91692f325f7186434e8192a5e3179c1d692f121924b5e2c2858315513e7e25684f30bce0eb47cf92d7025e4abc5c885850c321d2c367873f05860b1c2e281e70aee49042cf8bcea28318643b786cf0e22450296bc5e715962a9c968c5f10b0a4362256c57b09b63e7c25692d1151e4abc5a452d1a5a22b54097925d16220adc8e38f66a5a30c4c96b92d0895b136c25652f981a6039c15483bd04e24bde00e80b2895b15ec7cf85e709e612b497b8b231522161409786190ede1b3c388843f08760d1c2e382c503ce14aa97bd2af15061614977c5f10bce436295ec59f151912b62f392a5062612b495e812f25ee161430c869d0d9e43f40cc82af013e4bbc16252f7825e497497b8af2a4bb0c5c92e52f7825e0adc7b390fd03061c4c0c9843b0d2e171c8ad52bd955e161430c876d21fa3cb415e82b7057e4b2c53f8ad30b3e16ea256c31325ae179c25692ad8b0a220a87ec69d0dc60c4c7b3830903060c540ca8329013e0a8413844ad8be243ac53882b71ece060c25690fd0d36064c094911912213e7e2f3857b09e60eb47cf92ad17922e3c95e8ac8a5db171c21e52ad971a179c18992ad0c3204bc36782c70586079c15782731ece027c0c190ca971b16142c18b8ca55b179c5628aa70b064bb27cfc5e70af613cc1898f9f255a2f5c56a92bd17354ab62f392ad151e2d0459092bd825e4af297ac34f11454ab62f392d725593e7e2bd84f3075a4b9497985e706263e7c5a192ed16453e7e97985e706264bc430c812f0dc61a740c981990306027c1868271062a3e7a979c5850b062e52978c5e715a242dc55792ed8ede1d2c1a787090e660f4c9768e94a5df079c13952d7a5ae0a8497492d4a5db079c975c09f04e54ba60f3826ca5cf181423482e30a994b962f88f7ca5c72aa455592e18b3e476296fc3430a194b761a192c0a5b7055424952d98f0e10fa96bc12f0b7e405296ac12f0b7e49f2969c1e705814b462f885ed258a3df4564457b8af613cc96352cf8be24052966d2c903254b2e28185250a4607e419a8f6107794b260c190f0a58f0fd493583bca58b18fc25c90eea58710cc0c584b0a5830fd41de52bf813e09d295dc58920471dbc38483cca0072aa45679249159915ee11b84f3254a0eb481185e9200615ec8a88b810b121dbc38492a1176a11e45ae834b07994a862f892648af717a45be8bad249216145d591130af613ec2de859d24a649945d75003a04608dc27983ad20064a8295ad1390879400e8a885e9256a11e423a836f08fa04e40e1900325764af61a7858911454aee5a8834d1ba54ad68a892b5069e162495cc12f256f17a445152b5a55e2e6a950d023046e13cc95283ad0bd24a8423c847506de11f409c81c323aa4ad487d8b710692374a95ac1c3169a374c6eacdd50726376a950d2b525424abc5eb52a18bd21614889876f0b861c4495052b5972a4abe097922ca4cb17a486c52498b0a492287dc58521f5228e451843ea45b16fc9325023846e13cc18983ad22aa179c95788cf097211e4811847d24594ace094890ca45b45542f3922d15922b3c55692b18b12220a916c5e7245a436c3b78aa923aa1c441a4843ea55f0eb42798237204245542f392a525564ab65678aad0be2162486c52aba54e4a8c86d859d09f614043ec8acca2630adc89852a9959e158c4cc52a7a45a15ea952c33b07fa0ef2951d22d22254a86097843aa45b16148a88aa8a04748b454f502195a2454456a44f387b213ca3c2d0230f0913ce81085ed09e64a5a84ac18d21294a7e2c18704a53b060c24e529595622ad45428a7315662aec55c84c90b060c5c7f6524b8b3a4762914c2b706420c22810d295245203941e18341062613cc7b69021036606dc925830ea0430c4c07283c306823db4184830d0bae4082914c31309e64a54914830d061e0af415b832301ce0aa41e191ed04d948a618984f3252a3db40c6802f057e0f0c18480e724514a6e2648f94a53306cc0c6529786264a5a947d03b251e07dc136529589e612f4189886f031212b494a806d00e2037c94c8309222e0c8a94cc313097a21bc038806d095a492a94bc3db213e09c294ac09d09e60edc25e831310de062481d83db04e14a4e27f858325233d7c28d521985624862947d03b006602bc13851d989fe160c8ec525f8be2497a946c5030c06177a943c5670ab627ba93ed0410c1d47ae120809d23d603849458f2524f9368e04e8033026a368a941c13120a949f68f5927d098608fc120928b01c23db4238928725054a2e00e928988120f0a941c13525054a1e7b6802f057e487c1e191f9250b03941915283813a113419a8033057e047c90f86a923f149f612091eb01c2027493e8f2523d6130c93e83d7089a043c940c471026949fe0938dcea4fb006400e927b831a03941e152798bc6179456851eb8986)) (q (ReplayFast.packedGroup 6 0x266448e900f00ee04a436f868302c9470e2f38587110525d62f692c3141a233c4ba9181885617fc878818908fa05748e18301230125d64ff883305e225d447c8077025243c40b281830d024ace34a8192a4934abc25680a5099a492425680a5097a103c959860921d64b348c98a7ca59b161c97752b38c1212f487589fb23270adc8c952498bce0eb44fe8a8f0b0e1d2c7ff873f21f62a349348a810ace262a8c9c5ed092610ac8c992198c0e46028bac5e722e946fe90c8f26a29f298c4f881eb201e2bc689482c6899b12b40528af1099945262078a35069a10fa869c5e70b0e186434e864b1f0e04bc16382c30b8a444c11b824d0492439c7a08183062a0c42343c7130d0e0592578c12f229e12f434b92cc899b13345058acf0b16179c30c86e3151e403c4cc47ef8ac23ffa266c3ad099a1fbc57890d30b06179c8a4864b0e1e103c5408a91069a10fc23e92b2a293160c2f3864b0e56103c97f8a80a1a70eb45458af1a1a62bc283dc5dd06212bc62f38a0914f20c5c2c38af08fdf179c31f863b0fde29b483d914915211fbe2f383ad237e160c86d91d90c9618643b782370ebe1b8c34e87292492060c3f78a7f141a0c5c19447ef8fde4ba418b8a76a5d318c426f47ef86523c9c4fd44cd899a1fbc54585830bce192c395840f25d22a042b2898aa5ff15847cd47ef875a1fbc869c5830bce476430c859d0dc6434c2db52f58bce220c56552e9881e179c9498f9b25d207b44c652e9881e27fa864c59f081e2a747cd8565132d3fb62cf8ac68fe3179c44147ef8bce28242c386190dc6403c4ca44cd8bce18ec266907b21922a42266c63b0c420adc2f383b7075a46fc2c190db23b2186411b86e30d3a49241848183062a13341948a0c899b188415b823706120c7c18a9229050a160c31f83c5099a0ca60ca824b0651133618a87f10fde281c8a685a11fda06540c980eb099a04b437851bf8bce2b4450485f10b0e43621e9c3d3237e147a96ec0a703314b4e23c8a9e87a316742bb40a5895a02941e88a4d1702029c55c83ad0b1a17a40fa43d1895a446c05284ad075a4ba497a85e9075a128c3a5873f21f64bfc382877f0ede1c2496991d90b3a4b7405383d0a5bb4a945bf8b8325ba494a969d2a5175e2eac59485eb07ea0ef41a083432262494c9698af8a5ff4a941d68a49149e292c8ec85fd0b3a4bf696e8548a5eb128c5018aa3156a029c2f281f4a5d3128c95085e30946280c2528aa2a5a716742dd52c985620b0205ac34f0b0a179c3b7864b21b61c2439583d3049a365a052c4ad223612b405a80a525920eb43a1812f0bce290496980a70c321dbc86586cf0e12060c8cc83d3069e2c2c15b830f0c5a43c2969c74317264b460f988d591aa1862520c743025e179c52092f514c54b261d6911b25550296256911b01494a9e3a592a38e7e43ea924c61f0c4221ba8d8c1e72481029605284ad025e179c2519140a33f4b24865515583e60b1a251c5830945029625680a522374b043d3c031003a1e9a87dc5010b3e15da801c5870b0a2802578d0251515029605284ad25ae4a941d68af125ae179c3b791d90e121674801834f0799400e55792e30c7615347d6c5b7051e3a5e08282ac95e3179c1d68aa91412129605381f58ede033e38483d0814b02d495284ad075a033c31684a5061a0c3c18a85d70bb64b5c0fa880d0bce029486d41f58bce28242f887051f5a1dfc56681f50c69033e25680ce901b179c97191d903eb16742a440cf875a4a948cf92d7101a2bc4052c34f09fe179c3b7864b23b21c24395828507a6365c06780a7014a073c89a856303e92bc696b880d075a4a942f3809d25c647642ce8af10a9a16dc1fa8105077a40d41a0818909612bc62f3863f11062a9a406c5e71552282405386190d3a4b240ca41e38306065205ac0b5095a20340f18237200617a474b85e9199a08dc95283ad15e1400e1d684ad046e20340f180b522a93a5e5268b81175a1d0c0f992d295e345445be8a492492446c5d5859d0a9923064608618903b100407447438e86162c2c48a408e87298c2c68b928947161c2c28a3c816b12b4578880d03c608dc1d692d1016a2c8c5a48a911686289c2c284ff069e3a5c0f987430a3d02d625692d115e2203440e813d0bce078c11b92a5075a400c05a84a295e318ec1fa83bd006222d68d88244894729ac5cd92e917ad02d611b83ad016a128c25c88b4894704bc11b83ad0946233c18190f08947179c86d90fb172902d61d682370bce436c09780b50c4a128c95190fb21b628f492e858715e2444c15b860109f6177a951d2f314ca2e5430c80a70d3a066205ac4db075a08dc2f390db025e02d472e90f1060641cc4678d6914ca029c5ca50038bce408495590db254e4a8c801859d09f6494a974c1f30b1a4b4e0538f3704b94b46256880d03c64b4245acb8d11694b461d692a5046e467a955c5e725552036016802f1019467e95785e7233e4aae5058acf155a16341a780a70ede1c241e941e3903a078c01887a786860cd43d341e3877a078c7b0519fa55e179c955457b80aa02ca256c31309e615ec25688cf094a0c3418785db057a0adc8cf92bba5f20c8a8cfc0d101ca0ef400e8335016609cc291820095df0ac496944ad895a15ec5778ab9176a2cb42f8860f25d21d9a577c4f3095a15ec95d85e915de) (ReplayFast.packedGroup 6 0x132455d85f1115e0eb455a85831fde436c94a876f062a08dc15b871d253a0c42560d0fb1f7e2802555c58b0e091cd61a68f9b23461cd24bcc1f303de25e2538c59309e5298e7af91c48e431c8437a43d1814a0f4431585950b26298a2a9c2190aa5298e1df80e701ca0f040178031048a02d252ec12b087521be367886e8e330fd438c4a5580ba0dd2520c5870edd282618a91269403167c2fb8632939307b479d486f8b820b0242dc12b24590f46052885b0d6e0f4238cc411077d0f461e883ad014a216c2f3886f025e0fd41e183bf006200bc00e8335040604f4208840f13921c642c581f30eda37847c7834d24aa2daa38cc12f0e3127268a78b408e33295c38c8a5e90df179c1d68ac1159e282c955858b0eda3e3c91e84111591216e05284f303c51ade3d3857787ea0f0a1e8c4a509e602940fa885b094a13cc1e880a5082204bc2f383ad0aee160c8ec864b0b3a167c7c3870f22aa3db41d6914907ea0f0c1a1925314ba1c6452a45778bce3db41d6886f07ea0f0c1a186b70b0e192c3b68f870db243ec4e4859d23ca15da4e4d253177a1c645e3486f8bce2f2c5328bc10b0e3cf2430c1f32525216e95783d0906f0adc187922903191ade529871914b5129605281e287a3029435b81e309e6179c7b683ad07a2192c3b6872b0e1e3e3c0fa84a523b216741fa841107860d0c864925325e91ade2f380a50d6e160c0f1864b0e564bfc3f8840f08222a62406c5d70bb6152205ac18d01691ade2f380a5075a078c27983d10c961db43878f8f03ea129655f841f247a2b1423b91d508750f4616281f58f4e4a220f1c3f5077d02d684a830c814b02d405285930b22165431586290b0207d41e88b81149a029c5d681f30bd21d2c3b786b70d36097411b81e310dd0f4640681f50bd202942ca8593016a16442c083ad106e0f442528593163a164c4e485e90b020a8c8c043d18bd2164c95285910b2a18ac2c083ad149e1c1486d91d916761b4c11b859d24a615341e885db040e284c18482b10bf249ba41bca490bd212945be480d83ea02942c092a083eb02942ca8593016a280c55180a70b222ad42f28593154616041d681f4816b02941d680b50b2616442ca86290b02179c40692ab025e4b44520480d97262b3c53180a7233d20068c8843e816b02d40528581095b04bc194c5e7228102d605285950b264a942c8862b0c5216041d68801095a203441b80b50b26179c31586290b020eb454190db0ede1c1418b82370d361b744378183065120de55480a70bce2a2c3b6876f1e5a1a6c2dd859d032a060c2a68ccd10dd203640680b50bce164c2c892e2901b179c2c88581254e2b32256c801014a164c2c883ad095a203453880b514f1203640080a5075a20dc05a86050b264a942c883ad101a476c1e848378b26164455480a70b260adc2f391a90b2a18ac31485810ede1a6c0ca818307a221bc18584011cba0c8489f44ad895a200605285950b2616442c083ad141228041a784cd8bce408a256c0a50b2616441d684ad075a029426685810a0215dc39f85e70e9513362c985910b3e12b655580b515990f463028593254a4bf2162c5830b0e2822052c0a508220b1405284bd106e12b4961840f075a37541e88a85165a28742f485870e961cfc87d886116550f46266880107a22e9c2728b390e590f461d684cd100202741dc885b2206079c31d85870bd218643a586cf208e1cfc16082a10b8a0f442db4801813a0ee4400910303ce291c31d83d709ca148c39285d30d8e185496482c71426049c1788902899b280c55c8ab30b0e0eb41eb84e523821c942668ab69bab0b142568dd5165e2cb45168a1c9bab029425e8837058a12b42078dd50bd2434c8c98bb50b0e1864371900f13bd464e25680a5097a103c8698a2d21d6464c57e5181a08e1862881c52b0a4a0dac88150d3949e43ac8c98a129bab0b142568a0315722aec516c587144317c48d54837814a104416280a5095a28845428b29143a2c9c2f48836944328b45104b3b94924b845254a2d8bd228b45268bad0b16186459cc6e3201e2772516c5e9145a161c59c81f32526103c4418b570aca275a59cc883174528b652491cd148d28865018ab9156a2acc2c385e5110525d62c592a0911b160c95048378b16220a266c74121f50b160528411095a13342f383ad12ea04bc51682c514422cec2c3876f0e961c4439f90fb167247041a3843e858b0294266924912ea04bc51683ad106e0b1425e88cf025e17b496183b9013a10ac2ff90f10602177c283888d00660dac29581e7179b0b1c93986cc858b179c5a485870c321dbc3a586cf0e221cfc21d90fb0b8e2d1c8d882c4906f04bc25680a5097a103c2f68a27143620dc4674a2d92ea04bc25680a5097a4924266840f0bce0eb48c08a2d1baa233c09785ed085617fc878830108fa434c2ef813903862dac2818bcd13d6157c6ed4dd5897a2f442c386190d9e46648c98b08945b29844678a2d025e17b441bc42b0bfe43c40c1830108fa177c09c81c30a0643b46ea8836a303029425e91c721e125d6256897513fa2a3c8e18a8892eb12b405284bd2492027496184cd081e17b42f383b9075a25d48c08acb159220a42c3876f0e961c4439f90fb158e49042fe91c1068e0dac21c8033083a3d6a8c0c5ed097a4b0c8e18ad5153e233c8c0883305e2)))) (q (q (q (ReplayFast.packedGroup 6 0x449e189915704e5446e21284bb089a11c425d840f24ea164c961813509e6440a749ce871d1f3a4c3188e8ea21311bc0524da381c2130c1fa83c3006200bc00e83410912368a0fac0a508de07d24c0c1f303de260287dc12724b9439631d85a70a9a42de14785b683eb07d485b81e2a1c7181428585dea16f02940fa90b7084e4a2285bc3d7098611341fa90b70785436e0f981ef130d28261b38a08a1ab01dc0b24837856e20dc087830ea1a70c3c1858297048943260739284a16f00bc00e9280a12b178c84a4f618be207cc93e40b5862602d253dc561135510a62ee842914f64a647b34e7f8b0e294a72ec605064518362f1860c94f71774213842924f60c42504c3130b260cd41ee83c304e6039c0728e07016920f67bf860e90530adc7c047a7866a016c1b941f5814a109425d84b103064b0c1d681f51ec220a45c6883d155e161473f87a71cba29ec8648ad28f4f2abc2c887a7141a0ef405380d50e8e41cc601483da16e39742f483ad14122c8c2c2883c9413397418983ad14f61a64349869d0e7e3cb430c85851732167c2bf85bb22a608dc5048af2a16f164488d483da54e2d1a414cf6103ea029421284bb0962060c961809d075a0ee41db8367089a40840908829107a2b4c85b8a0d0b0e064c864d2a30d3120a60528425097612c420783b707723d840fa92c3013a20a493b90b6905312ec1b38425089a104409084b103060eb489085e9204229842c390e5105142de2c881890626455c9475095a4ca192c2e0915aa08f060c97d4f61814a109425d84b11ec207d41b3844d0242060c92f50238c1e079c8204fa58326438c7d250218b2247027b0c1f51ec228827dfc1f71f7d3cf62f184bb0ede1a6c79e4fbf848209ca7b0c5870b0a029421284bb25862e347b092e514753d8605284bb258617c421284bb0962060c86a8a7a9cbb164472e4e7f8b221dbc34d8a7b2235397692081f7259529ee2c881930242113473e836d066a3d841e9c50703ee14920fac0a503ea109425d84b11cba3efc81083d3082239fc53081f30b0617a425d84250c963e1c3958a7a9cff160c538c5e911050f4e052842509764b0c2588b8d204213fc2c181f51cba3efc1d68a711646289c05381f307a60d1c1a58e7f089a408c58d4a71814a109425d92c309622e3481084ff0b0607d472e8fbf075a29c45308b9103e6029c1e98347069639fc2268b6d2047121c0e1813509e63642538c425097612c40c18a70a04302940fa8425097612c472e8fbf14ca161c2f48425097612c40c1876f0d36064c7f6c12712e93efe0c183ad141a2b4485b92790c961dbc810872b0d36064c0ca8121049a11341a38e949f3707ac4f44a7b9d2a29ec1634e5d83ea029472e92a1084a12ec25881830b06161c2f892e514b6120c30789070eba049c9594f3d832604841fa8e7c9cbb07d41628a20971b0fd41de8031004a00742418da294f70d1c090844c8aa717bc8f5929683eb07d42ca80a523d6154a36cc2b7063e0c2235bc2b124c1154e2ca84bb0bde4a5a0fac595014a12ec2f792c5084a12c40c192c3075a07d42f4855325e61b645a184ff2226192c8ec82371f0e1cac2cf92a9168e3a5435b834715be113415891ac8db34bcc18983ad0db229c42f48bcb161245444308317046e079c8e78f4094e34bcc2f487050dba1dbc394869b0326049c26f897523b218c4193497588e225ba36cc5ef0bd24bcc30c8425075a0adc36c823721f920a687d8bce8d6f0adc18984bb084a17bc30291310bbe0ef428580d50d6e3d8236cc5e90eda1b6486d857f22262f5427d912e8aa707d42ca80a50bde4b149728b8d254107d605284bb24f21094258818903ea20a454592a5062616541d691d922a2167495e823725f24aec18485d70bb60af42a94829a5ae062441492a5062616541d6870523b2454436e859d0b3e08dc97c92bb0612175c2ed82bd0aa646e453d4829a5e229e20fad279056e165405284bb0bde4b1418992c3084a02741d681f510522b148ec91511fda08dc30291310bbe0ef428580d500661ade3a3827309e712ec21284a580ba016422641f5a5ae220a052c0a5093207d21e8cfa3030644220fac4a50b260f440fa8ab9014a2eb44ba84f3149a07cc2c585e907ea0f0c1a0834315821ada4bac3d103ea2eb45388ab9176a25d45264a7194e212926f0c5910f4d21862f488c08d6f230457e43bf862e3d020fac0a5077e164c72e86b71bc239741df81f507a202947b683f5078600c41a08343158221842fe92530a9e169c10c4f398b0e2cee1518f4090c3103c2f483ad1676161c4304e5d94e20efa6f0c3d103ea029455a85e51eda0eb41fa83c30686378492592529bc30f4455a8ab70bca0eb4970486190c237845d589db0aca2d6a6f0c5e9254d21862f492a70bd22eac4308a4a877f02941df81f501ca0f047b6924c967316142c18b7c958317ac15b86010bbd22362eb854e8c9f193c30541f5814a07d424cc59107ea49b20fac1f5014a1c620fac3d103ea029459c8499111a2cba24cc4ff0b0617a47b683ad111a2e845d484c91582444c8ec876f0eda2ecc11b859d0e3a3cb488084991cda060c20e8aff25ce375615b8310977b160c79c91c4967302941e881f503c6164c5d792a10b0e13cc52441f5814a1c640528b390b22078c27981f496730f4455980a51562) (ReplayFast.packedGroup 6 0x192c36e8f870e320caa555c5e51555228e2f388a2a697016c1b8534982063fda8d0c12723414d1e0288088a68b025c04e83e4a68705641755303a5fa4c0a9a0c5dd22294cfe2ea85d7023d0bb6176868ca67b14141ad8522a67714ac292850506e12c6658b859f1631150e2a185dea673107c21e533787ea106a99ac6050a9d4cce283914ea46b0adc7d352178c0e485a3e8cab30fa22af21e8c4c907a1134626890f09e133ae46d9824d1dd915ae2b58cfe9e0b180c91a4efd8132026c18747fd9dfa3c143188f088f1f1e3c3dc80770ff94c6604e9318a66306ec185532f8c4216da996c7d1150d4cae06680d90559407e19885730a6a407a994c2e70eee0bf28e5c42b23954c9e82f84b2a64b37841de53238b2240847d79240a433034490c5321a5ea16da98fd2f525fd4c7602e8522a1434bd485052498bb6075c924531b836204540ae509d81a64272732c02d1cc94c6619a8032a62f275c1048ba4a62b0a8c4f346c98d920b02457c5e9115d4c4e173816f05dd4c460aa8fa7222a4c3e14d821aa61b0a7c2d4530b88060e3a984c5d72406449a69dc0611a761f2a97fd2ff0b6d4c1e30390f8a40f181497e85de9a7734ec68992071d4d4c1622b8f5aa607181c91a52fd85724bf2828c05720a10b5616a85dea603117c22985dea5eb034c06a85a89a774bd469d52ff87f6106a97ec2bb00654be61fc841aa57b0a7410d4f318be23cc2322c5f10c892a3e95e8a8ea5eb08bc1118d22a5df352c973cef504523b5a971c607085e0aec2ef51538ab6263231cc63922a62f0c2648bce9f4f181c7d352e1a232124a69dcec7240e34ea96fc15b222d044e08881130bbd4b369668ec7045a34ea1a2c42d06894b5e42b92d18f8a157442a4f7b84123dea269c4d302b611a2966c22b046a348a965c34d14c54b1620f9212a577180c2a552b383e6154a958c0d301a20c8a955c2fd05d54536206841922994aa61488322a54718142a552a185e61852909d2130ed9126624c851a99b7180c2ef850919b54a761ab844ca533162c94c45c18bca17021e8c75d0eb61c5c79683d10935272627f858313911dee2f8877aa5331794395c1f30c96147e3958f87058e0b0409085c50a3e11324e4c56313914a5e191829f0536153294ac2b10bf21cc2949c42b1c794a3e2c5858314d54a2e26489668b8307cc2e052898b16160c5265285857e434a82dc05920b549ee31d85fd24df0bc430a514182564502936c12b11a9147e1a3851e8f2f1e5c26f52698b26233a8b3d16721a549960f688e0a4c30d343e851838e9613fc8c1525f858e1b1c3405255841214e2929c01b005a04ea137c07104dd447688e83cca49b0ebc1e6474383d62702251c4a30e853d7e2f292929b2f179c7af8d96a4970a748f752498a4601740fd4f319e62183a90cc0e50835485e21685dea4273e3c24d51eb86923e5e7cb87d0a32304ac8c8918ca3cb46f42914faf80ba3ebc1b851cf999a471e16b8308a1f30c3c87c830aa38b0ffc1de51ad8a0646b28e1c12b231946c614e8218a2130ac47c946e783aa4422320c6410dce0d42293c5030a4d46b61c487d8a3531644920514f8b221492801d0030b1a161452650039702161c51b4a0ba006453c505477782aa1dda8bec01b00620dc286cc5ed2431170630c86cf0582170486c4b8f883e45f251dcb8f0b0a161c51d4b8f971e163452f51a3a346156c2ae89baa3472d6c2b389daa33f0ac42fa82cca3270a8c192515ba24e0c228abc5e31ffd453e2c68aaca2930c2c186809b224d44be04c809b0619449e15e82bf00653e4e2f48f92a2374a241f25109851a0912799c76d1f1e3cca883c335077941062f682bd0a0e177a7dfcfbf0b0a161c5214fbf94d616345cd4fa58b22233a79dd2130c69385e0f582c09b47165c9344bc99eb607ea5c6c12f032528260f592c8906f17d493247ef8dba0caa3a3c033057a339238cc251058d154e7fd8f3b0eba171490b44998b82385a070c7470e321d1c07081e2885341047fd40e18e8e07d405285930986368c214855315aa2a3c56792790fde282c189928b23d6038450484988fdf162c23687ef153d154e05288370b26130c2a94a7d862a193a41bc42903ea02943a38da30bd220dc5e28bd114d62f5c264858b1f2920de41b85f12542183c3b2872914fa162c7a88a5694fb3d445df48378be2297c5e4858b24c91266226883721d629f2214c74709310386070809d085209047924747814a12ec3a38425258610445c64747a21207d43a38ad51e7b4b945644b458b2a43ba3a3c5e903ea02945a284bb084a12c40c192c30e8e3cf45eb8b9b25622f4279ed2e5171e2f242f8858924c92f4e2f491068e8f12ec04e859117a60cd41b1836d077a49d401980d50e8e3cf41898fbe9e7b2f4c1a385e91e7a2e6c3838a6a9e7b4b945c78a5f0b1a3cf27b0c5910a552f4e21284bb089a4a042c884f30a552d1605284bb084a12c40fa840f24ea2f4c1eb844d0242060c5a2902122423d825e9c3b70772164c25d85ef013a455c94b4b45814a109425d83d703ea12c404e83b92586446c21284bb07ae1134090840f24ea02741db83db0772164c0c18471026a006c27992df224e3d8441482f7168a2b5453e90eb151d2d165e985e9043a2d14441925d0b16285a5e9cbd717a63e945b84f6197a22b245e48f6114bd)) (q (ReplayFast.packedGroup 6 0xec46748d3519b234dc24b870087630ec405080d70dfe4a5c04e82d91a8d1bfe0508cbd0dfe1c0606b9297013a026430282d905c64cd42ec84b7027e22b237fc33107d214b406c80d701320e1c37a8fc106460b241718df519ce125c69443b1997a0ec467143b588920dd21d8c09d19c20cc404c8cd507de125c04b8cb50a5a1c041da83b1078a0f1c37f8d5b19bd1c061f792450df91bfe04e8ce1012e32d40158017078a0f1c66f8373090a0dda050ccbd00d2027404b808d0056005c04d80991a8235647f4917319ba48ec7068cb719aa32d466c8ce319c2125c1f7833101420ec41e283c719be0e941b940a185061c0437f87030d661a3c3398fb30142003476f4cb79ab23fa48b98cdd0a5a025c013809b013232dc6608cf51a6e0a0c65f86ef1fba44d468c818f1a123d5c6684cbf813a358419883e9070d32de296809d0056005c04d83ef196e34d41418cbf070e0e1419683911aaa11bc1ba4cbf81320274679810b013634d404b8cbf0dde1bcc7ee8f63226a37bc68b906502be1d5265bc52d012e02643ab86ef0d1634cc6758cb702163eca699c09b013233a40858d3299d714b43ab8feb07de068c034808d01320a0c822866d01de33ac8d38cef8b62153266ec52d013a02646a68cef247633748228d4ea477139c04e80db01ae033404c905f09b212f423c841aa08b042c6784fe98bfa04fa6a0cd411ab3026404d8dd49a830bd404d80991baa212442c83171a81354e04d809906260c32699c09b013233a469b8cf18eae41147d94cbda78232f467888dc9a2b036406b82d7064533c604e8d59119633c4208841510fe356c439834b1aa532f62fe813f012e035c00b809b00523fa417882011a2a32f4135903d1a0932f604b8cbd013634cc126932b0f7208c469e4fe98a5a036401482191a4a005c9df809b1a66089c91d8fe91fa948ee04d8d33012e48ec65e53c1a7864f249e085590aae11e43e653c181b2005c01493c10fbd4f2646593c78ab21fb26adc02b002e21fc1bb83af104a22b2678c8cb01b6035c04e802b002e0264678905f09b212f4412887f06ee226c1a78d5299e30264678809d1ab622b49e2c42b096d4f0e3f180d9002e00a49e0c21b1a4a089c9dfc2011a29440e2cb9102a77b158c0f78428a777165c29153b98b2a233a2a8c4c306ce154488753b58b0a1c1224cc5630931404e019818b229137de2cc836d1bed03de13980f701650ad628381f7221d048e15a812305853ff6809875091af06b42e685cb11ae4ee4074838d276a3ff29dcc5cd0b960a6c14f854aa76f189482f809901d13ff62e585cf1ff94ed67a98548a76740d42a5508985ea32527cdc993158a07b45034a5b80ba42241ba498193023e6c52d53b18b8a0b029d7c5ed009e08040ea81fd0c4e188c02584f904e14eb60f68a02a7572584097891ea7530f8470752558bda17ac92a53a7834637c29cdc5eb0bde4e6c5af501f81c212ba531c58314c5315662a8c5d1892311c80f8c56a74b17b42f79042a74717ac17b8c8ca74317443138efca73f169c2a5539d825e26329cdc12f154149560978ad09c1317ec92a45538aa638242db44a79dae38ec1658f0086830d0425383c2a6630784122507f803641fa981c2df043112660f784989d9716647d84eb18b321492754d303006534fe0da93309a373aa469f8d1a9d533aa411482251d613aa6754822f1d950ace15982c28c27184c17e53998462088c6955283884a0adc0c59282a56717c42c592b2a72f17bc25d862ea72b132491253938c5218b413846eb865e0ecc3758350a723179c2f489129cab39546cc538f8b2e14aa9c6c3db00a602e29a4c09b05324d2277fceff0a663b329c5c287041d386e1f88e1a9fcb00f419783c71fca4e26076807ca70f3b1c75c8ef504463b5a763d3870462089c76353879d5a08ac753520da41a46e29c2c5e70e093106620818f180939560c78e54a70727cc4cd81f3130d4e060f581ed15a14dfe9bf8a7903d628529bfc1ef03da27ea9bec04f179146968d280e8800708a4001421f843e086c16e8fa89ab7356c24b8d58a6f712540c6537986620fa41c05377806e01ea883c3f5220d4dd600c802f06e542ce07f90b2a6e71664291472183b60a5410c45bda19e0e04102c00b002208122d1c52f070e1c842d142d180ca019c1684553853a087a24cc5530b7a126251fc0f1116601f24beca3f12f94c8e02e8202947f4c8c521855d0ac6159c51f8a3d14523fd61c486030a0640847fa91a8a64725f4237847926453fd61b28ff50a9d4c8e514855f0aca28fc9918a3c8d3f1a7c9645371825210fa9b7c5090716153a319c5f30b3e18ca3c0c7810c6d1a1e343843ea6db017498c51838bca460a973c073259a4b9a9b5c06d2292045401953698a6a14c47854fdf97ae16245cd4049835202640818fde80270cbc0248012a6cf06946f8437f87d20cc41bf53658356059c0e05363834a0522676c4bb19d94d86078807ca6bf17fc42b535d825e46628d0c2b123414d6e037806d26b3176c2e982eaa6af16343825355a1c20bba9a9c65900f54d462c8836323814d3e2a292bc9bf7166c6fd510f8b2e443a661c0ef1985134625c84d087a716641e952798bd249e21f1c0f907c5000e353865b00f2000c1064fcb81223f2a9a6c41107791c6638c916984aa45a43f747198e0a) (ReplayFast.packedGroup 6 0x199c41287a3102e09ac6ca86090bc6025c04d80991b9e35a417b8dd50d3e0c543fa824f20491e7e1d791508ccf199c2c78575004e005c09a8827103e20ec1d788488ccf163c00f86090822164c33388310f6a103c24946678b1e007c2b187be8b1f15d400f8027002e210441281351092163c3cf85930f6a103c3d585610f39163e093801f002e009c09a85751092365406680970f4a42546b4824f07921ec42c786670ea23f3466247b1802e00a42878513040237223d2c1271016007a3cfc7a50f3e0ebc3d84849813a025c04c8d9f1cb51fb63f68d9501b603642b985711bba192c7c382c703ce46a42d44841803e15d43d18841245a225a420c017004e04ec3d1880b8fda36542b890948fdb027404b80991b3e371a3dac4c306ce4d123c7c01f0f72158c2ae88072352202a3c0c1fb235115d606b80cd037d04de2c29174816b4834736401f803e04dc05a8575115909ae4128027002e04ea05ac13704d602d406b80cd0382007c3c087b5004e005c04c8841026a049c6e247818f6a035c06681c10f02009c00b8497108204d409384551bb11e0604e8097004e005c04c8e5b026a367a135c471026e007c05a857504d51c0606d80d7013a0264993457588aa027404c93c484d7237445e889b0bce036c06b88ad09b2132420f826b1e7e21fa135c89b083e13242c9826b0e02226c2f3809d004e005c04d809917ce0c341878841027a212418a82af025e17e43c085751c091c0604b8027002e026c04c8e611b5e063c09e8dec84d7107c2f3862d1e7e21fc9a28347241104de00f802b004e005c014813708f247ca09bc47d08de17f409f80cd01b20bcc44682f3016a005c01381370f46290442c80cd010a035c0e2801f013a025c04d8029013209ac0fd82012726417422890d9055e0b4c4608cc5045a08d46f2426b802e03340428097013609ac662878f0fda1c02520c0d7019a07146ca48c18f7e1e2c3ea91910fad21661c4801e8fdb09341258dde816b11d405a40cf8132134205ac0b51026104443f88dd0132134445683af0b0a21042f480a7019e290205ac09909a2036406b8027013602d23e1c5e523b117ee10c854a840700dc2b693890e7a197a050c1e704d5007e0508203003e2f9c2fd801f0c0218843e186148f933644727818f1b911f0e34f809b01321fb416b8dd48bf7007c06b80cd012e009c00b87c90bf60bc43df878b0bd21a7c09a81bf0f72049c38c8d688bf7180430a862117cd007e06c80d72182007c3e487c305e617ec1918317012e02640be8d9a8bf705dc179401f845a430400f80d701b6033406c91a5012e0bcc0bb817d0bf51fb606c80cd002e00a415681fb0e0708b411a82331d49128604b8017013600a413588590401080e05087ed046608d411680d9019a005c04d80290132080c6ea869f055a07ec75282d71d59080e05087ed01b6036406b801f019a469417a92e7055a1c0c6a940a18142080c25088c10b22232a5f3c2b71df9232e06d809b0132375415b930d265e0c3a461c5331abd1a7e04d80990d3d230610180d9019a223604d8099055a1a7e15b8f668bf7461c6e585d5831e364a250c0a1040612842d88d42894346a442c918a84071284101932b01421664101869f0bf618ec2ea809701321854179817702fa484234fd32b0b32033400b80871f9a12442fdc0970136212446c87ed108217ec10482b11aa60c4c18a8273059a079c34f4873a45636c242cc09701361664435420384061c0e06c83b181ae0c8a101c0a10406216443980d90136026418687030c560ec2439c0a111ba212406c809b0052026446c822110e60c441868d531082176c31588130a4a161c0f388c090e72fd42998be690b3028406d80d910b216a431d85910b6d216606c85910a0617f42a783b190464902101c3b10fda17b400f80d701b6033406c91a5013602641888d5305ea17742eb937d270d0286050820310b121ae189827090b30ec446593c711b2128606d80d901ae007c066809b0132469425088358bae37fa381c54d013602641888e0311191c0604b809b1ade35ac1248d708407028410183b1819a005c04384911f99080e46585e511ba160c6ac8859062a1fb404d8099056e3d9c59d881281430ec40508cbd01b2005c04d802901320adc7b382030e0214cc38188071ca6086c6874703997a14cc00b8029040602842ac80d90052086c3df87b903e6343a380c0170052026c04c82b71ece080c06c80cd118620d440581f304361f8c15685a39a22343a1d8c0a1197a0ec429988d90b461bfe06c80db0b510ec606c80db0b5203640148221013a349c04d83b11a5a14bc46845a38a6602740158017013611e4237886b06ea0e4c6988d551aae0a041f483310ae6168a2eac5d701b2035c04d809909430c8c18843b19a3e15cc69640a181b2035c0508e5d09421bfc1d881412462153c0508d15027e128437f88cb115a1fb42b28873082a22f42648d488943027404c93c50142175406d80d901ae007c066809d0132417c9db862d0942180c38085db1df91c0606c80290a9e4c0c2ef45d5813a026425c84b50baa17642a78d15082a18fc30a88cb0fda159443943b18a5a32f41d884590dfe209424a809d19c20cc41f48097196a00ac00b809908560e1c71e86ef06ee1bec9108cde8dff036c06b902e8763028404e809b0132))) (q (q (ReplayFast.packedGroup 6 0x536470812f11d5021e15580190cc6053400c847b010d05c60b885310a6632a20b8cc790a5e31d20a6c2ab055201e45f185b117fe2ff440585ed1c0e2f9400c8663005e008401385eb0bde41345fd814d06ea2fcc28a8b73138218c42ae8bf111ae2dba0a6c14d0042009c2e585d108163c0c17481710379202e2f582f517dd198e7e6881e8bc317ac03d807d02be08cc38d41bd8ba2173c0b681ab0352047a0b6c1bf091a07120a8c5cb0ba217ac17382fd02a20bba0a9d39d137501e60de807902a60e442e685cb0ba2189c2ca85b10a9217846508c9d072e2fcc32990b3009605b42fd82ea8bc3173403c85cb0b6215240de8153072217b431385eb0bde0aac2ca88b906de0e9c20483e10822178417e85fb0cc2026c81f81510722172c2e885eb0bde173c177909325c119862f686270bde09cc4038a548bf745c48b682728bc3323c64a839717dd054e2f582f5101e323c6468397074e2fba03cc1bd072217342e585eb055216c403c82f5191a4e947a5801b0bf501e6413801f037a0e44154875310160aa4413801f0ea616c40a981bd072217342e5862705561654123807917e6207c9d28f4b02aa01742f0854a80f30aa4413801f0ea6209c0cd82c902a606f41c882ab0552091c0ad86610cc601e40a3483b85fa4452413c153037a0e442f685ef0552091c6508bfd101e0dbc9d287f50b62018c1e283d7002e00d460c8cb1195a1d4c07683ed03361bc4190828b193506f62f581bd0732209c17e817d18b5209e0de8817873232520dec3910b9a172c2e88627055616540de8bfd101e16c49d7804b0116054c2a4827322e2194c0b682ea837b17ac1c981bd05ea323c0a98bee837b0e4c1c885cd0b9617443138595037a2fdc85985b10f6a4ebc025816d0a920bac8b88272837b0b2400f82a902a616c43a98817103e05440de481f8bd60bf45f7481797fe17b42f5826304d22fac5f28515102e2fe42b989f10ace2f5a40bc3db2549203e2f590889017066c3fa804b05560aa41238bf319421174330866300f2051c6f882c918524e8c0b98c52900f00c400e901c8cc7035c2f685cd0b9617ac2f78c390b623d2c1b793a50fea152c208801b00b6124c10c8807183919862f585ef02be0bf462784f5092501e60a9839100f219843fa85b108aa328c64f863118a606b464b40799ec6196c2f685eb0bde03b401b80790aca159c1198ad1175e495444346618bda17342e586270bd617bc1558595048e30447a5836f274a16c42a5841100ba124c2f0c66104e506f60af819b02a617840a381bd18320e645ed45e197be0e6461e41bd868e054c1c885ed0bd617bc2f082ab048e19dc331880b037a0f2c1a4834b175e45ac2b38ffe837b1d445f181bd2105202e33b866301ca035c03886250552165412383c507ca1d4419d8be3209a06a48ac46618e420b248b8819b02be026c403847721060f1440593a500b62f7460086611839202e6088bf3187219863a88661028d201e0cd85cb0ba211dc22a9083078a201c46b817d05d1201e090818105ae301401f8c5d17c63164628806301da0fcc8fb415385520e4415585950c4e012c9d78273010e007400b808b0b9a172c2d887532156054c2a58721010e022c026804b0b961744329817b05d20c146208c248feb015c9d247ed8fda3ae476b82251a951fb63f6822d044e344a3f6cea70466348a3f2cb5b025e2a723efcf6703660c223ebd2cd25dd1f56808920f1a151f3e92481fc8f9b089c1168d1c8f7f1efc733822d19ed1efe119822719f11ee626c870101d11ed60bf90b28f5711f417947038c7617fc30a846f02ee04e22d1cd1b0f561c0c2d147b1931625e44d847ab9a3608c411982271a411e962c48a288f1f180493747818b121c12329c0fd02fe022a2e0c0fd055b0144043426b86ea00c499140cf825e4bb47c9401f8052005c06680d9003e18241358591019e170412382ad0ca61f8c10d88cb03f60bd476346538b8209ac123801700521e022e0c5c101b2035c34f83231aa5170600b802903f61e3a2b8c5851e65033e00f855d0fca033c2ad87cd081e1f3c1d785850bc64a9a135c01f04d6158c3df801f04d6158c2b887b90b82160c2c5880e8ae3165404b8017013600a4100824e84d7026c463801f0fbe178c04c885304d61a7c6ea8807062a3ce2135c01f0fbe005c01482010c12036406680970136086417a9387055a32e4127c31304e5033e0138017019e04f400f88250ca620940678121104e1e9443a801f0bc622a42c2824f03ce2352127c591104a007c8d4852b114a0d8c2b840cf81ae0334127826b019e07123d2c01f0b1e103c450856110bd09ae135824f01ae033423581c484d7209c00f92af1101093e135801f049e194e45085630fad093e1358827049e11c400f85e311521ec444045718ab6217a135c01f04d61eac41d8d95109215c42b985e30ca61e923d8c12f0fd91eae3d5801f104a4abc00f87d50aba22423d5c01f0c12178c00b80292352079c3d581fb012e02643f68e550d3e0bd23d5c01f104a4b5444b47a58be218d418a87a284d709ac4248d95104a007c2b885730f4a222c2b187d48f4b027404c93850efe10ac25b84c724491e8e04e809b01320c34188862d0bba12d2333c12f1f25163e2cb87b48aeb107c094843a84d7007c46385630fc9093e2ba858f003e) (ReplayFast.packedGroup 6 0x44da413c5331afd20860d6903c903f0064899480f85b635ca1ffc07f045a08cc6b688231ad50d061ff834090170b5c6b948078126491a3f2c22b1afd1f7e1eb91068ea335a40d78d7c8e9f007c6bf471b87ae35da1d0c0bb0a6208ac7ea86ab0e9e1c6c2b983a11af51c6e845866587e20fcc6bc866388aa35f21d0c19b07420ff60818d6887430ff40388531045644fc6b781d11faa3da47e782490caa35ac95283d71aee430c1d08cb28cc335942338d7c8c73059c6b941799ae635ac0bc8d6882cf35a48338167022a359c0cf8d752562451a0b5c16b1ae50cb629a832d07e20e1a2fdd1932252385a2f0c6350be218e2271c907099f16344a9445b8b122402142c45b08a2177a134c47904c711ec17e41bd86261f7a0b9c173049a09246c441739b0a092c710417180f2409a0b6cb2f025e2a420a9d2fd222905460a881270252280a0a8c903025e23e20a5ce551b9d01e603c814b103e2f8c0be807917de052e0438143989e02ce0bd90b2814b11ec1c740878bd605fc17e4079810e17ac17a807905ae02cc16482fd02be054413180a50076312462382251f7a3f3c32a816c80f302cc2f5808705ea0b2417e815f014a00ec0b7817718a2308461881a30212050c7b1865b00f2203a059c5eb010e05f417e4087814a313c04381c3082a05c2043cc4f02d217bc0438151189e1d44612815f014a0aac15484f500f232540e2907302a606b4621840f0296006c05941718bda17bc2088c9506de45bc646416d80f201fa0a8c0a50bde05440af81390cc606f20a8c0790bd617bc155815105fa05b409c81bc82a3029404385ef02a204840b9813d00b6314c62d85ed0bd617bc119851513e62764916899482a301e42ca8627014a079c13980630ba20aac1548151180216c404780ed26ee30bc32a8c210ffe30b41f98171183e0684334828b0512309c61181ad00de45340e241718ffe0c1485f415180f217ac155816d05ea05f40a8815318b5054631381710b6217342e58595073e15242fd8151036631020b8c5b100f2165431380a503ce09cc04d85cd0b9617bc15582a90ea615242fd8171081640fc2718233044a31da0b8c5cd0b9615242f781710fca32c4653853518ed05b66068c95031e054c6278c43035205b211dc401077908e62f584ce814b08e41348261100e17b42f78595014a198402e840f06ed02962f682691cae08e433282a900f208ec05285b118360fcc1f88c171bd64132052c079047602fc043866504d20a1411c8261100e091c8bc83c5014a16c43ff85e1195e0fcc65545e187da0f1c651423b847209a413088070bda395c33286250b9e0aac154823b0b6230642f08c1507ea4b041e1840f0e3606a40d784b08e3717342e58753206a15240b845e18b62306c13085cd183230242f68e570b960aa42b985e10ea6304c2a4852f22da23340b8840b104d178660d81ad035e303c3188c168477021c3328269050a091c076823b22f10a162f585ef02be0bf48a181bd02c2202c61a423b847209a413088070bda395c03182a9078a08ec6048c110b62024c01e8c1918364b041428c15065e17840af807b0caa1bb4334912d03361d4c60945e18bd60bf4606423b878a08e41348261100e199404385eb0556091c05285e1078e31ec2d88ca30476057c267c2fd191908ee2b98285006e023c031807b0caa1ab437286690ffe08ec64f8011099e1d822f0c037011e018c2f78c7f0b6232b465782850bc2057c03d86550cd237a40cd8c2b038a10540a945e18bd60bf464840a58bde4714052426984721994031862705560aa42ca824704e6301c04d808f01da00dc03c826902be01ec8bc86550b6217843ff8c7118ce31b41e383f318d60fd482c8c33034a19a4145828918ca317c0d6806f227d09a62f5871a82a717b42f7939b1a02158c0a94239909209a41318c610552091c2d885e100f231c4142823904c6025c2e8862710412126134826318c2025c2e8862705560aa412380bd00f24ea411c88218fbe1d4a11ccc670b6231c463785cd0b9631a42a4832d225a2084377821b1fba072c11c4665855219940768c4520123012420c05b02791d46029813c8ccb17342e582a9048e16c403c85e1188a314c62e900904c230144038c49050a1994207839f2582152462b916d078e3152332c03d0bd617bc42083c508221d44249866502be4d4a420d2c118ae0f1c2b98b5082e317b42f5817116ee270c2b18b6e904317b42f78c6f18e2317c6338531045a27bc4e189db081e0d3c4e745e180f216c42f685cd0b9617bc15485e106de0e6c2a48841043620846378c7118d2317c144822d1c3521062f685ef0036415a413c5ed0c4e0aac2ca903b207e025c8bf45e180f2165412383c5081e0f84330826118de301c01b87510cca19642f040878bd6021c91f8087189e05cc2f78138829730d42e585d105d2322c10c8c73044a07347eb4087810e17ac0a582fd037a17b47038c630cc717ac17e8079192a08cc3318161186a313c405c1ab1fe5198e2f688f111ce14541d28c8c829717b470385d10b9e198c0a5811f0352311433185d10b9e052c08f81b30bd6021c03981a903020bd416481b502be041c01d85b100f2202c32a880f80fe08cc62d480b833619d40a18c3f186e18c461d46638552008401385cb0b9e1d4c827814f08d106f62f582fd1849)) (q (ReplayFast.packedGroup 6 0xc6bc80cb1ada14d40838021004e00340b580eb01d20fe41fa8d7d19e235ea0b5c0671aca032c6b6839d059635d40b58519801a0c8a1cec003073a35e20b5c0031af20fc40658d6d0a6a019c6b2819d0122030408382c91fb2053e0018d7900ce35940838021004e003407580e907f20fd46be8f651af5032e01680cb029e226c28c8d70829f060c065814f005a05ac0ee414f800635e4033802d07e2360414e814f04410e761f881dd80ce3594048819d020e03047ec40cb8306000c0338021004e00341ce829d0a8e019c0018183073a0a742a18d65033a024403280c101963d8c0ee8772873b4cfc40685490bb2047a10cc291052e35c46b7889b0452201a0a2c0671aca0084013800d212604146ba9035059635b2001c0031ae645146b4400387ee00640a2800324e232ca001c2191ae200bc0a2842f071e019c6b28107001a11546be81a502923d8c001831d82be3fcc6b44003913614b40338d65018230040018d6d050e151408d8d811ace0fcc7e54145863a3d8c32d83a3196608646b8839d028a35da18ec0671aca0c740d28662863b019c6b28107029108660338d65020e00bc10c828f05220a346b68d751ade0e7c1c7852d23c619ec6fa42198042009c00681d0841b217c81a41dd805a0e820e8c85f01d105e60608107005a3f640b5c2c90439053e15d91f0828b430c6bf40a98d221b5c359868d0d4a07441658edf04160a8c18e40678182041c01781151ace02440a2814f01523604149829d1ae235b444d806702d635e42338d7d114235ec7d983eb0cd505ae0a280a91b020a746b68179053235bc0e880c10032034c1498d7102d6209c106416b845205ac6594179828a02a46c0829d1ada019c08a8d67052635c444d814f01ce02440608107005e1a8c352868b115219b2054c145015235c408a8291051a045c18840a98232045c0168c01015235b40bc8d79050e056410e4179815235b444d8179196606846b981151ace045c08c80c1005a0b6c10c821c834308d46bf4179828a034c00c816a81531f9444d84591afa0fcc05440c5913614d406281788153053c03381151ace0244060866d1fd619c47e0845d1af214d490280a8829f04546b381a1029d051600681451aea0564191414f88b235f20a2c1151ace041c0a286390d1e053c20384010c9235f20a7c6390d1e05142a181151ace0c540ee8d6d0232045c013802d1802203c29690b11af235fc429814f033e0304083802f100e22a60c283e9092a0f0c6bd4853801a08ac1168d7110a632ca407c5a9028919267d98d7a8c73051408a8d67033e024406081dd1ada019c2a180cb004e0084006854787ce0ff407445438042009c00680eb1fed05160108027001a36040a280eb01d20fe4446414f851635ba0a2cd81022a359c0cf81dd1ada019c04880c10a8619b47f5814f08ba35e41968f2f1aee0e449a381451965150e08b811507e60fc46be8f711af10a2e8fc824483bb203c0ee42878a7e151c2ef4219980207346c083f10a5a02446bf83970c7219220eec02d043103060608277005a086406082871b020a2c0ee44059eca3592143c02704ee0084060802f003200b46009127085e086c0e6c53d0a85030e8fc8ccd0621030613b8021004e00b40068d6d04f60a046b88d6f018240ec12240c19ada0a246c084011af610146bc8331080e35f41408d6f04f635c41438d750186030413b8107005a091413083051ad6359c0e68fb30d1a191c01d880a914310048ac4167834e059c16c8d74912308a49b0475185263fda2dec1691fe5083e3a28d7283970b2c67d938a835b3f046fa419b88aa35e2064c22d1afd00364058d7f001a03c46b888910b623602006c0c9039635b4116819b001a35e429983970b7a0a1c456400d839635b411688a11afa03240cd820f1af602540d68d751fb61a94006868988ba3592006c2870596082c0068fd8841f0cec45080e51eda06248ac40c9839635b411680e5114235f41f783eb1af235ec19d80c907220e646bb83d7269a4862064c0bf114235f41f78d79019219541f58d7b067601f401a803d073e35dc1eb912b243103267e786890192072c6b687510a5a0834107800d1152359416588ad835a35d2454c19b01ca06c40dc8d671afa0fac6bd833b21360f0a3a8c75107d635ec452c39f21d9226e078880b9ad202cc65942a784fe0a9a0d6c1ad1ad1072e44d81ca83bb202c6ba41cb839622446c041cb9aca038c0ee821905921df46598d69035206bc0d6913b1afa35d40e5936283bb076c0ee8d69035206b418841cb8cee19fc7ee86f7114a072c0e981db1ad635bc76f824704923e346b848a584364d3c2968d791afe0fbc1cb838482d705ac7e648a1835e35a244dc1ab1ad1225e3188d74912335a40d68d75035e22363188d7c9117002c6b783870a5a45c21d0c2c904310026038801f01d244fc14d82911ade35b46b8809303a2002407883a123f91df63da8d7284230e441cc838f066635da004c01f0a6614c46bc906f1b01001e0d180650596001c3368fd90d4a00341084007800e00243be488184ee0a3c1488d6d1aea074416582110cf61dca43ac6651b010a9613c82490549217e0808d6890b30e140a2c3971afd003e0078011028a19ec10646f58de61bd47b18fc1028a0034106485380d603f4074428381260a0c33648499fce) (ReplayFast.packedGroup 6 0x226c3be8cb31afe08d40328d6b0d5e0a942b986c11af619643ef90c31aed01966bf80651ad21ffc070406583a6002c3be8cb3046a003c14a8d6f053a360413b80e701b201bc0018d7b0ae601948618d7700ba00cc1998d79072e2712033c4e71b864be2007c06f001a3f846bd8067001e35e2033c06f001a0fdc033400f80de00340078d7d07f2019e3a780e8801f01bc6bf800b0efa32cc006801f01d20fec6c0852f04fe1dac0078d72801735c40058d7e801f059c0d28d6480171df4659801f001614b4083800f1ada032c8b6814f1ad600ec0338d790a5e0e5c6c0807d080219540548d7a80cf0a3c075400f8016007c00685310a6636046bc829304dd002e3be8cb3001601bc6b6822d0fc2002c038806f19dd002e00f877d1966000c0068c010016019c11682331ada35ac6b990351f6e074c16e82db0e9a0f9c169800f109235dc05e8d7903ba3b9205ecd751b02100c44640678016360400f877d001a05140338d6d0a9a02f481f80e91ade032414880931faa35d435284550cca3f6c6be4067828a002c6c0801f0efa32cc001800d206a0e346bc839707ea0fe46bd8d7d0662019c37b865f02023edc6b5803b028e01fc007815f02b904063be8cb30662019c37b865f072e007c00686050202077403f4145803e05146b680cb051e45b46b5814f028e03ac6bc414f8efa32cc001800f041e35a20a4cfa90435051e3be8cb3072e00ec1f390c6828b002c6c0801f0efa32cc0068289017a40fc0748d6f01923f547e78655028a35e41f8811a828b1df465982110efa32cc03e803d1e9235da05ec289003e1df4659800d01ce0f9c05e811b0ea635e208dc3970c8502f63be8cb3017a003a005c01f001a002a083c77d196608b41198d6d22da35aa080c77d1966000c6008001007a00ec6bb8d6b1f6e074c42482c905c21012075cc0108a2087c6b940cb801a0832060c16f02ba114c22f82d4817b35a400685bc801f032c6b2801f113635c4006807301921d4c6bc8397017e02ec05e80c11afa413c1fc806f1ada214c299800f0dea0e02060c0cb1aca007c44d8d71001a01cc06487531af20e5c05f80bb01d603041c2806f0a6635b2075c3970de61bdc7b1865f028e37bc164800107fd032e6b4800d01950326659889b1ae20a4c147828d1b0235b46b78531045a3f5435586f7019235e41cb8f2e819332cc44d8d71052636041488d750192119c44640c99ad200346b280c90197057c7f940c9913635c41478d6d052235d411682931b0214c405d81ca81830034075801f113635c43a88d810ea603a46bc83f500ce0cc46bd40a98dda0dfa033c39722590196006806f0cba1b0c32a8063003e03a481a829d053635c46c08d75113608d4866831b054d002e0828750800700bc0018d790152359c00583e707de0fa46be8d7b09560f0a005c00b1afa03240328d6d000635e40338d650182032c08381011b0214d40038d7505220a5c6b88d6f0fca3f5435586f722ba0cb46bd83bb1aed041e07380651ada002c6be80031af2019c6b281070176226c6b8814505260a340a48d811ade19f429a81ac820301946b680671aca0304083829f053235d46b781a30596412a065c0651ada002c6be80a91ace019c6b280c1020e12ac6bd8095019604046c0829f1aea068c8164101819602a46b3800b1afa12ac6bd849500ca35b40018d7900ce35940608535000e45846ba8573052e35ba065c0e7001635f40338d65020e02ec44d8d71028a0a4c14681491b0235bc33b86fb023501966b480b31966040429680671aca0194065828f1ae2226c06082951ade024c14d8d75034619b47f5800310b235e208dc0a91ace000c6bc849509561d646bd410181960a3c6b8889b00ce359414d8d7503460a546b7809302f1032e0058d7d01930084013904d1ad1002e01680c91ada002c14d83a1019235b4005829b00ce35940d280a91ace030408380cb1fb2024c1828d6e819700b4080400b819235b401680cb0016226c6b8828f0203053c296821a801735d408080031af2041c0338d6501964d8c33f86f70cf203246b681a50152359c08d8065018200b47ec8283001635bc1c382950a5a44541104101800635e408380671aca032c9b1867f0dee19e40648d6d034a019406081011fb20a0c44541018152359c08e8c01113635c4147821f0a5a053a065c0c91ada0b240338003098e02a46b3811d005a331c10e40c99ad2032c6c081d11ae203241488896819302cc65981d11ae204040018d790196360429a80671aca06940548d670182008400680491af603243ab81bf02be1bd2065c1d11ae2019c6b281a50182041c00682930a86032c7e481dd82be40f46b440cb8152359c0178095019635ea0e8c1d11015031629a87e50189074644d80671aca06940018d79018208a40b5c8270189032e200818b078503168678205070d02a605480c51b020084013800d0526074406283fb1b0102a60338d65019635b40b582cb1aea0b246b880a90a3105ae6b880a90042009c00685471ae2226c0ee40a9913603146c080cb1ada019c6b2819d000635e40608107005e039c14f82991aea35bc16580a911520772062c0cb1ada019c6b2819d0122000c6bc80c10a6a0fc40b586391ae2226c062839d19660b2c10c8d748c7305ac0018d79019635b429a80671aca0a344408d6e82d7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f6017801d02791f863f085630ace2c523f0ca7b13611f3687a81f90a551efe1e991e48f57182417a415381b24bf43038fd102a51e5e0769188819303244ab812f12291e0e1f68fd88d97049c365477d8e1a46323b8c16500ee279a3b5cbd317191da69d58129024e2aea17bc47105ed1d8618a82e88eb34e14559475788fa4a823a8c5db02911d3e5d18583174d1d3616988348e8b2cac2cf8b2c8e37137c3c18a008deb2f3c5008bd08dcb2c749578a828daf189c14382ee8d9704bc49a46c3a55e2b5a360c1c31b9d1afe23882fc8d7b4dd422646b3824e2aba357c2fd02910f2e1e581988d5b0bd43eb46a78b0a0ff2352d2af17591a8e0c1910a8d2304c409980328d1b44bc7c543bb8bee0eea345c34311411a2611793988d0f06bc851467f87d2486a080c603020116f60d585bc8cfb130c94e467b81da4dda33cc037271119c6301936e875712ec8794175875605d2335c0f9275119962c48d968cc716949a646618bd24a5232ec58b1c15134e30384d28c930ae487146438ac24a1a1eec5e30bd22b0a1cdc39b21050dce02c8f9c866b015c19a83dd06e518e62558f588b5f0a6486e45ab86663f4a275c9dd0ac62eb21fec4eb15aa0ff479e44eb88de2ae42758aad25a60d241fe8ac909ca1c94386843f025211f448e44eb88fa13ac56783fd15921e1c2c983fd0386247423c846f153e2ae409c81291bb610fc1cc8347198a068429544eb88fa2664275891c8ae7086c8b685070a49151e2fe92592402490414e88228a873dfc87b4519a2e20c22275c479153e11bc03b8ab9069a04a434341e5842a079224dc241061d119e281910e81cf179c07344058b3643ba201c4fd1c110ff61fe847515a9059e2f7816687fb0ff4201840508222ab2202c349082a2a7a201c5f10c1e1d74386843f025211dc48e44018b3a19121ffc36720410ff62358ab887e304bc21f426b80ba09aa1e0c77502b90eee280859f0a71097e0538f3704bd0ed62f285e716b10e861898274873b0d7c815438789ea3daa11ec05b076905ce11e81731b0d0a6e224813882930ba4175829b02910e162f39176859b3e64166438383de0cb62f4874b0c321ccc367832c8703162c0f9872f0d8e0cb69d8851a863b17a493642dd8bd2450216ac4250a3d0b2e3d582f4854f3ed493b42a58b5e16aa146c5db05760ae48de902a8513032c2868f8523cd09fe2c192ca84df0d7c9c742118aaa17cc35f420f841e08444e6423d813e05cc70f82511c5d0886016803122fa440c1ba421995260d3c54a4211a2d6083c1a489c0841f33f48b5420d841a04a4097891a841b25740938ab6840b060c2638497096e24520eed053261a0c220e8c0531009072e2648796837f13248b2849a835b4474272410783de041c163417582ea47220d0c04f0111066e1a183c082f3130c934416b8b2618fc79a41678c7e223a0a7c5832305051e0a38ee91d8208946b141478f9a34b41198eaa828b1efc7378d0b044a39da08dc3691161041e365851c820314241c5854881d7117417540e7825245da065c02f17c1032609481271561031604e806f053a2072001c06f000502f62cc852881533d745044081862a3cc2032c275068e079c74a403d95de46a2012c61f0c3a1de41f2400d8bce4b12005c5db0ba60b9a004c15f027215aa003c10f031900161ed80b9003a4b02001c1d3109100061fe8005000235e4038800b000635b413d877d196608a444d8063001a0fdc0038d7f003e03a414c8d6f0126002433688070cb214b48618f4b1aed002600380011af201c41fb800d1afe007c074829f0049001e6bf80071af602546c080011af20fdc002800b000635b413d877d196608a444d8063001a14c40048d75004a43343b883170d7a0a9a012cd750346069c3304007800235e4452852d000600046bc800b1b0200946ba80051ada09ec44d80070d1100960008d7907ee00143be8cb30016000c6b68229001a00246bf4005800235e4038800d0cca36040028d7d07d635ec1cf8fe10b4e43b2002c19b000300140638000800b1df4659800b1136000c6b6827b0452209c08d8d7e80030004036802507d20fbc6bd80051af9009600580031ada09ec3be8cb30452226c0b5400587f21df4659800d1fc200141c8839509ce1c6c20d40058016000c6b6827b0efa32cc114889b1c3636046bf82990a6635bc7ea86ab1f9e1bdc32a8383000a2242000c00b000635b413d877d196608a444d8d651ae60094296803d1b0235fc00f839702360fbc6be8d6909d600046ba92391ea5000611482cb27161a9c7e78f630caa478c0008890807b002c0018d6d04f6226c01e40258016000c6b6827b113600946c0803d87e20312012c00b000635b413d877d196608a40068d7f07f614cc1cb83cf0ed61da46bd8d7d1ad213ac0128d6f1faa3f3c32a90c31aee0e941eb841a804b4d240128869081e4712007c06320f9000e007800b0efa32cc03281a104ee0a746c082951ade0a6c6ba80030722039c44d877d1966003401e80a90caa0c7404040a98126226c3be8cb300c6003435686e50cd2069c0cf8d691afa359c27584d9047a332c24a80110ec235ea01ec29d10e9000e3be8cb311360e440498063000615cc6bd87df1aee00f403e86551ae635a43a28d65034619a41f88d79081e4a92032c00f052a35bc14e8d810016) (ReplayFast.packedGroup 6 0x13a40aa82c5042e083c00f82e908aa05fc0bb87d90b9a06e43fe8a83117a3d1a3fec0c3037200643fe84d503191ff6263801f037203a4209836f2356128c055805f03ce20f460092d50e9d13ae2ec84610a9113a6107860909250b7e15b82df0b3a083c30484e90a8a4b8420e842b21ee1d6c796875d0e1a178c38284eb08724abc2888c01272a2afa275c4eb0e9e160c9ca8b9c89d30b7c2ce820f0c0a182496d808105dd0b7e10786050c12124c0aa82c518361524228838d05be0adc14342df803e188c30d85b702e240da162c20f0c12124c0aa87e10c0a43dc3b386e311364d5211cc2c507f9083e16f859d041e131c322420f88ee182417e82df0b3a18142748545041e11a40409340841f0b7c23b860905fa13a422982e108220dbc60b820f04720732274c59d05cb1814798831505ca0b9c22e883485bf10441b784770c120bf460b820f04720b7c2748e8885bf306430287fd05c60b7c5fa8c1b8bb214fc23447fd86de305c10787fc983318142a6889b01d5305e2b1856712922d6442d8a9a982b0a9c2c28b4c9823056409a4c0f8c52187c2db4c09927615844994c078bb2118c99a4c0586e61132600ca990ac22b125ffc1bb01d11e163c2863484bf163412f4bfb886a47549164215842a4cd25d5cbab255e2b325fcc42d15052fd614287d897e343ac58a4be189923fba5efc2711eb623320dcc2b7037206d406182ee97bb0adc2ca831312ae47e49cb9171171b499c177421185620842577ca2f0b0e2dc256ac55d16dd2b3e0698f4c959307ac0f68a9a9573362c711824d1c612ab64c681f312f52a7e25e84438856407a00ac0150885240e00a89029173005445c482d802a20b2219c015086510c600a8430920300544804a63802a298a1b9c01506e51a4600a86908f9b00543e64153802a054a450c01511411efe00a87be851b00541464221802a0882541c01519b5212600a884894fb00549b648b1802a481a454c015202521c600a90f48f7300543dc486d802a48da434c0152691219600a915a809300540244857802a4c6242ac0152299212e00a92fc908f00548934843802a45223a3c0150e8d206600a91028ff7005467247e9802a46f23e5c015207d1f1600a913e8f67005481d47ad802a41323d5c0151ea51e9600a90928f43005482740e9802a03a2019c01500651e4e00a8f248df3005479445378b1614da344c12f0252243a29cc34f128114de0f988c6894f162c3d242a78b12160c5a841c98eba1b1c9ae40df8b16160c51940dda55e2de2038c5630aaa270a036c0b9236e014c226406b842a4a8a030c5931161008e25c8378804312ec37c401580c2008c00a80dd00da40f40358021232e0bf423791d28043008c00a8021228601be23782fc80d701bc035814480db0184037806b03921f52030c0610f9601b423c87e880db005430482fd004711ec00a807105e2018493b87cb1032037c03081ef10ca07ac3fd859903ce008c037806d00d61a2475892410bb6174c43482ef0aba17cc53e40df802a01c440c82f124ee01843e580df10d2157441385f30eba1d8c36387390582171415784a70a6e0a9c29c44a78b3e21b2153c06110d201bc29a82a7062a1dda06fc0610c0a480c43292750ac63d7a038c06101be01c423e88708277166c13a40bb817601ea06fc01509220bd2038c7ab002b005406f8071094e1e8206fc0df002a1e4c038c47b00e1037e03880df08f610d48e940df81be01c400a847b245a1eca00ac15f00e2008400a84a7027611cc79144a788da01c606f92770046018403884a7108d01c6037806d05ca4d6c18a806100e201bc19386df0ebe4cd430785f310d1129e40c8f270ece1b8c8df832b03ce0a8425340df8f5a037a253c06f00d634ea06fc47901be0374191802300e201bc0308847062e18ec25386150bfa3bfc4344023908621543e280150046489c10047c5909601bc03587ed0f89210e29688570c124b5c425884300e201bc454484380da212c0378a9f062a0b944218a8310ad2a7e2ce8a9f1f6a215a54fc52d25a2215a541cff10f89129e037806d094d215e42b863b10964d7c30a484b84d2212a2abc55715062f542b28b769507157c2ac8b728aaf271c4f9855713ed29ee2ed85d70bba153c925880c94c717b48209236888717bc089844306e5290628381d30a4927be2c48a2093334abc594498193023e6a416c099105925765e084c91795255e1898308923b17942f38bae92073c942264901a42e3aa246ec8dd1c820fac72148dd87de0fa472344338bbe10c621984310065235e7518ea10a6a39da420cde9108214a2466c0550401232e0bb829a918f17a409788d4918318847d648bd831610cc08f48b981363962459c0f1046a22cc86148b18bde425a456c0e1075522a678993691dad228689390f88f9b16643e683d32379226e2eb85db0a95225e44b8b950b1a299244bc58b0b12290a448d28f14ca161c5eb488f85764152166c2cd064d22363c391c29117179453148818b063e52407c80f2319028604f80a090eb066413e86a199863f8c350485f8bc637e242cc2fd1b9d03ee07d866e900b201454e8567132d214e2c189dc904f17cc2ae860a903b027c0ca45438992150a407c70d0e4a3d42405c7291ea1201e2808e08900b15748a943a18cd60e823f2c2170b4e4aea3e6c7cd0a45)) (q (ReplayFast.packedGroup 6 0x2a048758a6e95ab000c2f890f70d7e1d742e386c70582262c87589889507263c8df89a0932f46a4810805d0a0617b43018996938710ac54149b195c24b2454a49979fce21b24becc2104d92336001899e8ccf199c43cc7e121d6000c4d1856715cd199e00185610ac626344cf89bb138a0ac42c186668c93000c4cf8561134507662f6852103b10e868b883a085cb108c2f6801f0a06192497182e490d700cc43892168a4f0a7417742e585ca00561ad801485cb140c29385231d960b923dfd023271d04de1a481368eeb10c42574473806211ca2d2c5990f7d134e29888f288e700bc00e8fb10b32265a1d0c21b051e09b21c7c2d30ce10b962f6801f0a4618a460240158a060db41724003800611cc001846b00290dc64dc855d169d099e5ba85871461020638293b50b0e25f200ac003002a020420883710b2218fc20c840d04ce16dc1c7857b20a621aa1c7c3a10a55099e0018015010216442f6838f04ce13b21c7c003081a007c00a87b3010210441b88591222214ac7a584d286e31694040420d8832103485340158102000c1c78591082221e48be8015003a07ec99d40158c120204001838f0b4a10441b892c1216a21e429085db0b2218fc8be8441068e056c20c801f081a03a40aa8c190bc61dd42d188cd0ab6083400a487982b6106400f840d01d2104404085a502aa18fc2c886090a46176c28285072582110485a92670eea16dc8348e028eeb0a4417e8774871f020400185a50b221044206911109ce445c1c78f4b2209169628187e50c0e16942c8801f08221064888837101d20e2c26940158bc6005443c4997803e1fa44388522802b1c34382843f2005000e00a846d0005110610d92bd216d000e00184410c12020400a840f003e0a342c8860705fa2b540ac87cd1362079c4cb49b18b22007c29593330fd1265e4cb90031441265e51092d514151afe87f84388007110404080150b2247048d4801f051a1824001444188f600521b8c5912056423c29241d98882177a00ac60903b21afc0ec89b106e2305c04085911832070c99e85ed003e181c211801502b2307c1b98f5b006613cc02a9267029500562c8933d003e26f460e856b002a40aa1b8c47103b3182460082fd180226c40ec83709183265c95789da86e302042c891110bda18240b78607182a0dc42ed85050a0e42ac97084c70ef60c544e187770c42087c8b8916d1182034c610c57b04e10dc630480810b224444815917d00ba0dc40fd833306264b84263877b062a146260ac6090102164488885ed0a4a176c28290ab25c2131c3bd83150eee087c06992f89803182424980811362164415b8c0097eb212c7c049c38b22176c60a49bd8bb62fd2466c9b91386271446689bc983f007c295852506da21c260ec5ed0a56149422085db0ba60522357c5db0d5d30660d093470a55305e60b855d0ace252a60bc8e70ab623ca60ac50705de4af48b685b697eb174c56a4bc786b240aa357d2490a4907660ec89b10c1202042c885ed003e124c1b38423223e181c9c7852300b23dbc43881590d5d2b561758ad505d11a4600f933d06ce447c29185070d210766238801f010207641ac836b109626c430385910bda2f1c29090f70ece1b8c6038a4126260c547988bf5064e2c62603c84b120130069888a411f4d2f1e4d8801f010207641ac836b109605542c88525103208842ec8bc697eb159c2ad832713652cfe209840901d1076604085910a46007c59f88710a0a176c2ec938f03b226c40aa8bc7a62205dc08f89b10c12102485592e1036a22f426c4b3f8102164429185050bb617649c781d91362055430381f911824c4c18a877b098e42ac88b48c1810216449879171257a23041844ad594824c3a4d8c6090102140c4d88829092526c62388081136240848d4805d0b2217b41b891112261000e28186050bda007c86c92e30006301c95549b1803e40848d4805d06b2212c28186050bda007c971828500064802466c585075e4a9a1c2c12f0709190e2c6864a81030204321841500e1146615b8518906b12e43174643810220d497286428a3314643bb483d8bc63e5241ac0810ac61554510858313e920362c291aa8ffb2cfc2ae89b08f2700c400e81fe8c87190c4f44761884611a2321c55d178d01c632180710c862b544e046a58b2616da2d2c5a5201919162c189848a7f034406a84d889d323b40e588ee85cb17bc3c988b0841f102c1724081841e11ec04044018d4a0ff2040c081098e083c1c484e908022032274c08108b2131c302860905fa0ba418a877a85c318ac99742df863e0c840744081841e102c10783890c0a0b7c04085dd05c211a2040c2df041e13a410b859d0c120bf400f841701d2056c040911489d30b7c10b84e9041d0b7e1078389106a0b7a275c18d029513a61c4801f0fb2176496f82e5882e03a216fc60905fa18142a682e70b3a0202153cc15054e2dc2162c26d119a09c2107c20f084617bc30282c50b3a191426382df0a8a11a417081cc85bf083c162859d0c1211c417e82e4858b083c23890f70ece1b8c107846b058a203422a860905fa1f840e18e8f064d0b1630482fd0c0a0b14263877b08b21d82162c20f08d630642118605058a11a417181c31d250b162f7853f0509083e16f84c708020b7c10784551019083e16f84c70ef60c542f8860509d6) (ReplayFast.packedGroup 6 0x72681091a90a060d641b581f710d9040604d809704e500f6875802308ee193c01184710bea0024080860b0c1a1d743ad86c70e1a1c5c796803d100e0724810935d068e4cb2403c56f26ba2a2491e8a86807b2c94593803d272907263b1873903922a34403898a8203193c41b8009004617d4238860b0eba1d6c3638f2d097a45ec215810111f64892080c59d007a167c9ae8a8d0c064084281810106d6298a01eca85007a1d1247dc4c703ea12ba327c879001217d4305860d0eba160c363864e918314042cf8e08917b16548ce48a988ee008a41bd0eb106d21e62388022906f17d401180090c1a161423886e48d47137c35181928c9f2a2c9ae8b2880470024011864f125e269c56e8ffb0ece1b8c3b286850eba1b1c19584f707f91b0e9ae83fc8c9f008c361893d11ea00242fa860b0eb61b443ae86c707fa0c5c32746c3801217d4305875d0d8e008c41b44ef975a10a44ee44878d8e0ff4214c1ef2591008e0048023085224844718ffb0ece1b8c243900f11f5121e004802308523fec3ae860905f6178c9da8925090e24b42f6890b255e249c26187211181121e47188a9121510a600484290046121c2778ffb0ece1b8c3b286850eba1b1c80789fb065613de09388bd058d13be00489770b0e455a214c487004600244ce8a0f14da049c0f58428890f008c30482fb0012165448e8139090e17b43618a730252373c0e184ef09ee43ba361c0090d863fec3b386e30eca1a14011885b13420cac09388fc890f3fec3ae848714f221e45394487890e160c5fd8af8890f3fec3ae848711524e144d0491d923a24362ca898491fb10a445ec22f02c91b0e011800914da1b0c4ce88a915b616644c288fc915313fc2c181ef231d193e2fa92c90c9e088c8cf402391520024875802311fa17d4305875d0d8e25e445e89fd0b0e11ac9c28a84804723f4875863f0bea182c3ae870d0d8e260c4868997150a15d41898023150d265e2c88984930716444c189858626059a4c1c6cb233122f650488bc92f323948cd898a923b002447ec609119b0bec46048a9a1d622a2460c1c31d2122a600485f50c161d7436388a90b0646aa454c8a9127522fe4bc87b103da27f245ed199024e23f2454d19b151521e62c1938490cb0a2c188483d8b0e1c1241bd19b07f9155e2f493b483730c840dc42218ba6306a038c0710aad00a601482209033203440c406b8a1601aa343c1030d0d20362828bc68cfb178c48e4427884e19f238cc5e90e3120160318fb8840b0eb410244cd869213322b9c28f0ae5088600d82208f471e8c4544013812a004a3fed12f26d51efe89788648e4318fc5a2461d8b2a059a2b1c01d015e016c88d44e9869a0d2c4a844d3a2f6270a243d38515f1102e2b391b123590dc630e862104d90be61b18f6080130024236837080130dc420b8371081600220dec189030e12cc2ee8d3e830f062425a40818f6609840de400981020c4c2ca83710006182400f84870f9a0f4c00c85630be2087420a87fd02720be47e681c3057e061c3d990f90fae4c6c0c5800909d2134c7394187857e10bc0ab8187023d158e1e985671b461c848009122890f02041b887fd090e000c1898389100a158c37cc5d114f5158e3018d3f037a090437c8469036e4c6c18544878be21efc001860f0eb63cb436885630aba155424389a28ac72eac2b188c0900b165400f87b301d2169c3ec854d0a161c8416247fd88f60dc22eacdcb0baa3942322c645255e08e23dfc7fd0aaa158c4d94487862e16ec2cf8531233e0ff2040c4870be2020420783708d23062c869466783164a122adc2bf11790206510855b0aba02044e8858d1309156e2ad8081172d19263248a150b06285a324c5870b162c2a322d2891492161c5d6448786e23fd424345678c0646ba243c371144208e42b386490bea19142b192af2342292424389068c8b19144c145678b0e162c2b389f103d646fa324c003142a158c4bb456780062c2c2b189a68ab716342c28a6686e31924402855b10f219242b3883d0d220dc43df85850ccd1efe32489c50aba2dd2333c8370ccd1a462ca8691182e199c2f9c5f52341159e2f985670ab61f8441b45678ab6159c2ae88cc8be720342b385f30f7d20362b385550ab6000c4d8883715cd159e2ad864900062ba413388368ab7192440288790c9201c445f855b0ace000c4fa89a5139e17d440648bf8ab6159c001911f024222fc4d240818bc6183c040875c8f7f21e41b3911f02421efa43cc64910f24abc8d148798c922012400c12f100120f632480708ccf000c4cf855d15d11926324883d0cce007c2cc8996907b21e400186670c9220f42fa91ab17e2160c28991bf07f920f62ca831302ce2b9c5758ae50b0620f426384c9115a2b8a324c667150619223f0c7e11452161451947e18b0e16345a8464990f226c432485e325e21f82324c00315ce158c32449b181be2bba43cc9b10b2a199c00f8879132f140c1e9933d1bee4c244cb48798ac221e24d8c9b10cce2a0e810836d0b224cf4281801f0c06108c53149b1800615844d88ad5150617d48d090eb18112b562388666950743ac54549b1942a28b458546358be218d235fc1390001199e33391a903ce1afc0018a8321ee159c3ae86c713611afe33391a903ce40841a3800315aa159c2f890f70d7e1d742e386c70582))) (q (q (ReplayFast.packedGroup 6 0x8b47644a2396ee167c5bc48bfa0561414960421f853a087c0e682d30df11ec645f87b1151607ac5114a6396a22ab249ccc2b07260e6468240cf869e033a1adc42306b60db453148d58bd22352230c46508c23d6a347c0091d21004e009868f1f6524ae4958317127130ae74d83971a0530a68f492c0984f165461147c980321f22611d06b01fa022a610c1b3031a434a60fc94f24fe2a822a8c06300d23512271c4e31d65002e2a8800a983b3b441f78ed49837000c7da43558546097a0f2c24103c9054e1b2835502a61fa260bc4bd07ae417260ad171261e0c2202fc05f0a5130262f685d90a0a0832602c3d3006607e440c420d8c0e212c106803282a70564577815304352bbe3038aee816302c400c80551031300615d920a9387270c52c4bfba49a2f0a18ec5e90ede1c4418e8ee703ce1b925fcce6520152f262808dd089e710942f784f317912fd62f385e915292fc6291852500ba24025e3c4c916c1017e02f887097570d641b5884a972f179c2f48ab48f0317943c04b93825e2ed25c6c12f17652df609789de96eb04bc5274b5183de07b44ff4b4f83de4eb25a2c1ef1ebd10de2f2834d086d2c86474834f11d52aa655488df03de23e2585c12712112bbe15d93428197032c2134ae3869a2a8a570c0550ef12b760f080f695b71de441b4aa983e6499245fc50f117d28f607f866e93df005c01583752689039607180e50b5127367ad8032933300c48f648c38b16230a4a9cf150a6a3b7240ec02300061dd44f78953163e17c48ab90070b020adc40e8a3d054627324a9ca2112a6008c3ba85810946002415b881c92a726643ba89ef00122d042c284711516254c49d49998eea27bc4cc8a8a93df288401182b713de000c3ba85810b06128c590881d862617c47fd91dd200e1d7418a82a10d2a47e413a8183103928ee2c191568a2f04bc1638517256909760f6825c937b000c2c491568d4f1a9c5544953824e217a29cc95312b60d244a444e989d214e2201c5590805079628581e49153140c4de46d78c0a1b5a172c60305c9138e68983951d6908460f78210899f026404e84b288b7138c267845a9083055488b84770a7d1dd68d4800a8ca3215c3ba420d82b20522005c023041a11c48a785070b2200242f6865106260e847fd87650d0a11ac303860910820bf40a08a1700160c547da922f23ba2a3c454812702c519460118009229e083423586070bda182423888410ca2285e22c88ac8ca32b6c8ab86511476132450b4adba2ae194451d85850b1a132452b484185fa1d42372c3471ec10836372820d2666210418985990742182417e80230c0e0adc34f82eb02b21f34249420d90820c4c2cc93330dca0e8430482fd0bda0c4c2cc88350046181c15b869f149a0bac18f820c8dcb00248ab800910821b940118adb062a477256dc3130a311b96372858507fa29ec59648419ec20d1c0048ffb0eba1c348ab900307e2282a3a8c5d90ea104c61b6835b02610ae6089884083cb0ae40f24ad5937a1492546c5ed056e472a541c3fb20a529ee09785bf24c6182a53cc4c701c24f1207ec0fd04e91e5e7fe8796836b06d40744a6d8c0621b2533c2511b6129365c691f8906b18fc41a4a37a2e2471a50bca390b0e2e220efc1df10e2036410d46519ff6455c3b286511475285698a8a58941f259c1d7895493fb05bc23449fb972a2f041d78bd693eb434c0d98f2a93e32c8c5a483af166927467ad90ae939f4bcc7ef48c383da230a4e1c0a7171526ce082841a934b0a8495f499d8bca41b24cbc3af093d1af6211846d0d79262e52780a71705261683f8fe70a19260e88d80530ef125e60159345127b103c1ba492f8006455a496cff91f55249e2c48618924b2c6c9788aec8367038c12281b292432de45a983af16c906de98d90f9036e0c2a48ec309064606ce18481b3061d14e64a185391291242e028808492074c6c22c8cec91f733fc47d8e8891fb2ed42cf8bb28a6314c42978eda886f1d2c45191750e6610da373c6e70b12162c51b44a7894e2d342c68a2e81ef03dc13646e7949216345be44cf8b16133a25bc4b10dce12da47dc3951d15230e2f29290915324dc264893888c7118c175438b87161be21cdc105073517562ea921090f33c145fc80328f9300bc1ba4753a4321d4a2eac7c9044a175241bc4c307c920164028d250a5e34b2403c05b06e913c6278902887b30f6499b48058a62230a373c3d925811ade13086e68beb00e401b800084ff179413f458f9e1a3b642998f1289df4c3c175413190e22fd205ec22f1009008e4548022807b163c2a8910f026204cc438402390f2008c9728a77255e2bda011c023007a02f41fe85f50012182c3ae86c709de282443c935d13b913be9578471149902f62fa803d0012201c30587670dc61d7434a83fd0d6e079c41b84ef0b360c9c803831505420c4c13a809f015e06540c191f91086176c1ac80bc89df00f41fe82b10bea008c004860b1f421d743638471025e13ba41bc807001200f41fe86b703ce17d4305875d0d8e182441b887926ba401c99991a905420bd44ee821d270d20de01e83fd0bea0024305875d0d8e008c8a588fb0b1211c441b48fb807a00241fe85f50c161d743638b930852274241bd35d1759201e01e802307fa4abc2388b2c8c9f170c21e42b58aa20d9c15a81f91205) (ReplayFast.packedGroup 6 0xfc299816900d2181c1168d45051a03aa0c7c10915de031c0b4801108e617d43038f73103505ee08480690022000c02282c90a1e0e440bd8d2f1f7a1aac39e856c82f70044001850f0722080a0a9c60703ae118c7ad4011806e042402282c900d20e446a5817b002236cc0c78eec806f0424063816915de181c2f6805510e216947d8884b26020baa008c17b00d2352c0848567018e05a402282c90a1e0e440ea901902a636cc78380370cf21adc7f286550cae3bd47878fcf0dd209ec105801106a20f1445f417b82f6056c0aa810900d21f5c0b48aef051a0f044108e9082f704240b48607051a0baa0b4c109008a0b2403480990136023404b809d003e36cc6a58eed1e1e398c076828102d205ec71d8f13033a042c3c1418fa0ee19e20b4c0690212159c0b4804502f61174045417b81b6036408485670b5105a604e801f01361f8c46887d70b623682084c0c700d20e440e981090a5a0e2420582c90aa205a404c809b012e027400f8db31a963bb47878f0b1cc603b49bc83e90de63fac7b187731c760b8c780819f050505a62f681090a06031c0e9840b25c61fa48104109818e38048b180d903a6054c81580c703a645b42ed92bd05c23052063c0691ec2453c8d4859106ca031c08482690fda2b540ac81de821301a4063914f0a0e46a410e87ed08f20bd2063c47904de1dd417c89df13f2274c2c2899b063a11ec47b40b3916247ba034c06907523d82045d3690b1d020e77f8f0080d311ec0278082808f034c14993b2808b011c691808b1d9e1b5c0348ed511a6379c0238d23007201140bd8f630cb619ea045c0471a46011403d8ed311a6379c1e683f7011638ac9d48dab01da115476a83eb0746063a045c45d0089011e022808b1ce5011673984f51ce601140d583cd02d20702022c0b3008e38ac03d8ed31da2031c1bf80450cee1bec33f849500d23b5424b8e5f1ce606a41c8881f031902ee203930c80d339cc0d783cd2131011603d8ed31da238ac02380c706fe0e4419883e90166234c6f3810900d2025446c83cd1bde41c49d38ed51cbe3b343378ea7008a02ec1d986fd0c8e073c1828ec281770f3404c87ab00f602ea063c8d31bce042403d8ed306620fa446c83cd0dde1bcc37d8f63076637bc83893a71daa397c76680990f5602ee18291b2816738ac768807b1da6234c6f388d91a4600e42d080bb06fd011e4698de71c5601ec7698ed107d223641e280b31d9e0f1c6d580f31a4646d4023909101771bcc37b8f630cbe02ec6f840b39da239cc3358dab01663d0c69140b380f63b4c46c843b12e101ee73983cd00f636ac1ed83f525ee0ef203dc0b300f5022e1e6808a80f7027c1c38ecf11b2348c076807b08aa3b540bd8f630cb63f1476b407b9a460e1c76788d31bce236476891b500f6195437686752122031c60e8df1073905ee4698de711b211740bd4387874a0fd41eb83871ce50e8e04788d31bce23641e68109034a3f2413b882d1ce505ee9b38e2a81170e8c0bd808a91a7269423b88d28cf7348c46c807f0cf629a24d2c9f708f62692534cdab0fae3f1c3f649a5934a04e24fbc9f7134a495a4fbc9a51e9e39ca0c8cf890321269623881c31ce525c619883e91e3a19ea46cce7302be4182469c46b0271210e14c82448e131a040b2418f831e397a36bc3991dad16866918ed108770e5c76b43cd820639ca1cec4591c5508a6872889b08ba1b5a0b0c6891286049c54a413d862616649c785ed07be18ba07dc98f024e23aa077c1610f2d00fe5a3897101de2ecc2f38ad3171a16840778ad3171a2d1c4b8803f0b322ecc1898bd90b0a2e644fb83cd03ce07e416386cd0d8e1a6c36e819903260cac193809f03060a8418a827123f647e4421917105ea176c09e91851bce0e7407d822919910f360778ad3171a2d1c1e68bcf12e200fc2cc8bb306261bc4389872d231a10ec26f8bc3083a131c25e901e8de31b8c34e832b134a06622d0d02522121dac18a8b0f056b060c8fd40ef81de00fe5ea85e5007d03be2368a69098625c446c82b502422d1c569925d161e0adc2f780ef23fe42aa077cb7712e229a41b383cd11b2130c15a847103860bf48e488fa807f2f543848b4712e229a42cd83c5048e234c3828619204a4bc436e869d062a0c6418d8b0f065647ec15b818317b243f40c9819509fe08dc01f80ef1ba216843784c478c623e52534cc47079a2f3c5cc92ad17b10f361e6897082fb05f40e1497195a629a45a38971171a2fee38c81990d2e1a6c5e982539f0e1b841638253065525c64fb8a69168e403c5348ad303d61b7436382c7024e11c44b847098b062f621e6c5950626059c20a8411173231445d98b7717320d242f3876f0e120f341d68bd9216a2fea628c58517b1312611f8270988f17a4569464f8e22193a621c5ed0bbd31065aa812f152d2bfe0978afe97ff0fe45ff411f8bb2176c08f4b978bca2e5a61fd38318764e0486d8a0c987727cc9c08a64871700ac1c5887890d717b4435486f8c3221bc3064a5d8d8e1c3452e4c398e1a1b1c28b938494bb0b0c2e38a5c986f0adc4ab4c3380064aca578c12715e20caa617c6050bda005415b90ac985b00248c74c2b8bca17a454d45f583f207dc019407b8bea01ea5a8c7cf06212ab62c892c695172a2c5568d5d04563492556c23504523b82545cef91a7a)) (q (ReplayFast.packedGroup 6 0x10ac71e818b0066186c8e586070a0e084e207908c830f10ac26b83b90c72211c9839166818b164c0188a41127902be25e8443015e02b425e8593030e031402e81fb03fa17b42159304830f02bc05685931f62027431c8341030d01ee0118e01006a0bd401f8213041201ea0c3c1fd0f9e061c5a881d501760b9a0eac5ed2519061e0ea88b4818b2b841f240af815e03140c3421380462b7c5888a7f143217a4101c2a3107a1fba01ac02313f2261c4cd85870069022e0458044830f02bc60b8f60818b062c04c8818815f084c0c383b7040602bc81b85930b6e104c06242eba6fe26244bb81f3134502be05682eb015e008c17f8c3e86031ec40118c3f098e10444c0846f09c22e5c3918f951e5a39b432442ff8bfe1d5a057c0af030e03841dc8639076e084c6ea841305bd0bae10180af030e03841dc863904260bac6ea831f167d0bae1018593015e061c07083b90c72084c2078b3f05d60c442eb85db05963ae430a939f00e10bae6d482e78f4a16da146d2b12149080e0c384d701c1061e0578213097a080c20980e30312061c5ff84b28427164c25e828c840702b425e841108262cfc10982e7038a417418082ff0406085c30282ea8407080c181c02305d30bd461f8e6a85cf02bc25e8593015a49a431786d905ea008c61f8c62842712f42c9905d04261744180862e8427164c0568413081212f42078b3f05ce0ba416f821305d70bac177421384261102175c45921710ba6056840f05ce008c174875700e10ba617482cb1d710ba63ab8c3e85cf17fc303829385ea01c40118c3f1d710a3600b882512f1061e0c4907b030d0a0e3b68f2d1f2a1bd2057c0ad015e164c07088b50486026c17340af8b2612f4057862f06064172057c5cf097a12bc0c3840908261f2c45c86a4815b0a342c984bd062602bc3178379117a06f493480ad04e308fc59f40ad80f2174418988bd0b2609c44ab80ad0822102459f82df159e0bd462740af897a0c4c14681bd0c3618fc3808283015e0a4c0c582e905d61ecc831830f101a17d2187c31305d2186c14684bd0c7e1c0414181bd153e0bac3d99063015e0a4c2548593061e180c5ef431d88e2032a187c4bd062649a431f82e90c360a343808283015a06f454f82eb0f721b64011803f0f66418c05782f50402380402281d708c2077404542eb897a0a3485e42e9851a12f431f87010c360a0c18981bd015a08fc85e80e885270c4c71e85dd093610c2146ca9f0626164c25e84ab076e0a34149862e851b0c4c2e88d3f051a47e2149c3b7153e027414984d70f650b86022808b007d0a4e14983b9153e12ac04e83130b260b847bb85f5058a08fc173c4d7167d0b86189827506e202bc120803285272a7c1dc83b709560c4c0168019057e1e8c69f828d861e104c3e24283897a0c4c0de8593213e312459f42818ed21afa137c183062a47ea102c5830bca10444418916821b11bc48940b387fa2724470401380460ff405991a91232002430482fd1d722aa42c184ff1ff61d743a0875b1e5a06bc2ce85f1177a23840f485e30f2209bc18a922f098e07d47878da1060a398c1028013083a04342e4426f856e181478082e90c62116478841af8c6a15e40c7c315046e30da059c3fd03ce02cc48c858309fe30b2059c60900120bf464a80230c0a1e54281902100ba3fec3ad8f2d0166167431a831510360adc0e988788167408402e85030fca181403585490a9607ec19980b3085e17d20bdc9170fe2244a0b4c5d90a42113208ec85b129103ae260863c80ff2acc0bd807f148e05a45d185990bd203ac0c786010bd6221415b8313023a2e9451b83d3035e0c548fd830905de2fc45d38237022a13ec2828c0516f6167c2c28dd0835f05a45d180eb023a2e940c7817b05e2256403f8a470b32275c0d7847916ae306403b855f1aa106be08e8ba50bd2063c442831f064217dc5d3859f1f56161459f8b7a823b01fc5238313031e0adc0b48ba30b32221486c91c124820cdc0f381af0bea098408e8f6682f703ac419818e82d305ec4eb818f01d62d5c2b2863b0f1e05a44ac42698342308a0efd1c12482151c02e9080831f2bdc4eb818f17462acc0f7874f10c1063e0ef81e7031e03ac105c63b040717f43ab41df81d618ec03f8a470b2a2bdc92093170aa6073e1658044835f06bc4eb80eb00fe291c44285950c7616dc2ce85a7174e073c0ef8ba3029e159411b8b572452083a0efc5950c7617f430a85eb0a0607dc9718bf1071e17d20e7c1af00fe291c2ca80eb174e22147af93b9174647040fb81f9074a0f7c61741af81d618ec0c7807f148e0adc2ca85b707f607720d4c1f7033f07e4435418f964e2e944eb8af715660ac496486c50da23dea0bdc47901d505a60e18139024e376a075c0eb02a70adc03f8a4706262e9c5d480031ff6455c3b185810e9e1ce40a98ba50b3e0eec60d8207062a181c28c82fd05cd054e2f682b700fe291c44291a90a0604260fb8bf080ff01fc59340eb80462ea2054c5e9015101fe5d3858713ae0a8c19586dd0e0a17a45594069862e3cea01bc4c1103900d62f48f9513d900460848567018e01a423c85ed07220b24577804502d200dc008800308e600fc299818f01d6266c0bd8dad197636c47de81531f9e00cc32a803500b201fc23680010256277a075c0110212011423c85670006) (ReplayFast.packedGroup 6 0xc8ab85f10c161d7438b870d0d8e1a544318867030611ac5ac90d11536340409190e7058e0acc95a83c900820cbc32042638006477458a421384c22a0c2db4207a1920c4c0ee8efd0425073e53d807e8367068461340e787fa06cc553858501ce288456541b381ce2b2c0118009039e0ff40d98ac7040e0ffc51d8ac4840f18145658a99052620ac03f827f1ff62b143ae85ed0a0640848d4870d1bf60d1c5d581f708661f42073c20703662b1c0e78a9901ce12241ff801303862b144c981c9a16601dc2b28d0a81cf081c1fe807f052616540d98ac7105617f42f5831308fa004c46784bd157a107c073858303922b12103c1cf15320ff4553858508de01fc1a488a3025211f448b41cf87fa073c562858308f22b2c0048ffb0eba11b43ac41cf83662b1c14983d3081611e41318010836706cc0e78acb1326157c17441cf8aba264a0d9c1cf1596008c0e78acb1ff61d8c39c8293060e0ff42cf83bb0b0a3ed41038aa7062a00a430381b2860f0a4c0e78acb1ff61d743a083fd0a02167c2bc818f1f690c0e18a8c36839f073c31d878f08de0c0a0e7c63b052616542968a771326154c10481ce8607004c0e1807f027204a46ed42e78b0a4652149c293158e0c0c5629021068e0b9c56585910a0607fc41591a90bfa281c1fe85870bd639943e78fb10e8e076420e917500fd0c0e503899315120c061518aab0fdd0ba623c8a9885270ba4180859105ce2b2c4c98a990abe0a4a180c99305d22a642af83fd158a26047af42e985ce11e4565429388de11f403f813900263064094829285cf281c51683fc85c30c4c1548c4885bf016c7b042bd901a3012156c29518721d7214ac0031ff50a4e03b8cd28507329c1ca8ca0840b0bf427741af9d423a741ca8d0a82f717a4009410d805215da009c283021a004c48c80b7035e004c14989188027004c48f817b002611d448f410d850608140868293816e05ea102c283040a0ff2141c28325ca11bc48f4205923e004c48c80b71226245c0d7829282f7244c1fe8917040a05ec149c9110b0a1fc2102c3fd040a245448b939100524ab44884205922e11e44878913099247ac48882051232408438d891a82f7244c48b834702f624542648f9682f718ec1028919097a0de418988f90b0e05ea0d7c91707fa081448c8293035e124a149c3fd0846447c1b384c308de0484810891f123617c4004860f0b3e1d743b28cd70d2a1ca426486a3122906be23c891f0026246401182fd0021043648c8013123e043448c8013123e244423a89190b121fc448b40138c12004a059c4c10809028605081948027247c0598013123502ce1fe84ff0b06247c0118f9f0eba1d6c3a08f2d0166167c0d740b391f2247c2f880b2850711ac48b4281884a444205bc4110bda164405b8835216a0c4c20693248487090c1f583f31e35090e78c83ed1e3d084e04085b6816f11d423584f509ce11dc10982830822090c20c85910bda1da409c8dd909da0c4c05b82811316270c24b88930ae90a0e2c88411258e084c23b84f508d604e43b48dd68487283c4b9421388ee13d417e868e83ff4c7429241b3856e29320c3c0af1f6242aa062cafb13b62adc5048a4a81632bfc53f40afa1563d2c19f8528815b24b47a04029804a006c0578621015a00a415b81b3097a18fc38081870c76102459f82df0db2333403dc607265100a6057863b015a18fc01484bd0e0218842c98025030e01ec0de83e5038a02c402a830280f712f4057863f0e0200a40128187003a006c31d8023015a18841db80e1098e18e486985db00f607f40628acf05d1061e06980d1167d03163dc81bb0d1901ee2c9902100f614a2012c029015a02bc0c38024806b26a418b89b6805312f4057863f0e0200a41b48357015a18841b3835d042600cc423863b115a07f469f91e108260ab43dc85b505ce090c36c4029818a00a40ff801b003a017402887df015e18ec056863f097a1c04310861b037a427c20985ad167e071401a86d9060500d625e929306f60a5418385a30a9a143485d84c7239600d20ffc02903fe00c449e41ff815a02bc3108213005203141bd84bd0c7e1c0431d80330ca207fc1a9833905060adc37c8292850712f40578621015a084c31f863b0c36131c33e84d32396008c4488282842700b43334029818a0dec05680af0c7e12f4380862106be0d641b58847042600a43488818842712f4057863f0e020dac1ac8847015a18ec31085931eea062c019901714821efc20484130b5a0b7c2a6802305ea0b820c3c0af0c7e188430d80ad030d03161d380c4830f038425e8701030d031605680af0c76188454f84c7018a006c00e836b00ba0d8402b82bd06023054985807104263b846ae8ebd1b6e0bd417e8c3f0f6203b4164815f245e0c647e14301a3c2135c05680af0c7e12f4380863b0c42186c301909f08262cfc173821705be4ca2173c4c705ea00d41808ead1d7208d468942bd856e0bd410984550df1084e98580711e1503162c980ad015e18ec31f8a9f098e12f4380861b018a176c15b82bd108e1f3c17a838b043a1fb401a40c5815e2a7c30d80c508ae3f9a062c4bd015e18fc38080ad0c4218ec54f842b0c36061c71e818b0066131c173821308ca031484f8a8b0069084e25e80af0c7e1c0471e818b0066186c820821285cf12f4057863f0e02)))) (q (q (q (ReplayFast.packedGroup 6 0x39ba0f8c1f1044e089469c41f19d8a08cc68f417b82564ada083c80d133101a601484c30196447c1b38982808f04bc0f782c7020e193c3664015929a01a42ca82e9002a01042c185e5008e17ac2768883128d005603480150b3a0ba42f5879d07a6167c4a58fe903e24084281925903f20bcc199884b10f101a600a859d05d218ec3ce8069008216440bd4047802a1674174863b0f3a18ac18988ff0b0e080c02085e50b3e252c2fe85b7054204144998e97204e40cc852828f008e176411483bf1245080e189862b002a1674174863b0f3a05ee2db859f12963a5c81390330bfa140c023401582f6005449985950082160c2f2814f0e0a186411b877f0b76248c15b90fc82f7005402080698bca0acc499820311fd005617482b3002a23fc2c3846f02f6004c4a1864b03d61a24928401585d20f4c2c8879d00d23fa40f891c105e6079c1a380131f2200544a14069929617dc17483d30b2218ec22082b31266306405b81c30faa0514150821300d23cec1818922860f160c51042e9929e178c0048ffb0eba4ed44a087650e5200a44a28a210b06010405b8f51128d03ee09480fa85670ba4159846f02990ace183829311e20acc47485890026425423788f6860f0a4c47882b311d2162400988eb16424ada159c2b305d323dc011800305d2455a159c013052623c415988df0a6e0c1a159c5eb052623c431d82b311ca004c14988f10bca4094978831511c647ec202818309861dac475430788de23aa174c29311e20ace2c188f4852702dc09bc29308f2164460c80dd026e47042918505215609fa09bc8ef052611e406e85ff056623ac3c5834705d2176428285030a4223cc85588f5060e10e43858f2d1402131c264846911da12dc08a8819026e23a2183c347056623ac2e3880100250ba62c8852503ce0acc4758f9100250ace237829391ee0a4c47790f70eb63cb4159877508ce23cc47a8633099200a447642b391ee43dc3ae801303ce1b1c14982c702420acc474855711e90ace1b3846d1b850a4e47b88eb255e004a13fc1c3035f24e40d7410d821a4b02131c129101d05e62e98178842b04446f441ff8a1608520f8c5031d6102f64fe8492807700ec05e41cb8bba27d20bcc5cd0ea1059e2678650827b049c0c941098a0617b42cc83d303fe29b443c82b70715037609e899f03e205e4084847d08de239c0e189bb0252263409c82dd02ce376c2c081cb0a26010406e852a827b04f44d591b90dba1b1c9ae898c83e311d408441cb839625ea0bcc1790279072e2c389c482f3079c4c6812f02ce267c92e89aa82cf04bc16386c70dba1b3434d89ab0326066419388c7030645a418a91fb12f504f6084846f137504264e38109137227140048585103a079c4c681238bc621ba084c9c7021226fc09189c7001226344e38ffb0eba166c08489bf062602dc0208c3902ce26ea091c97b016e01040118c331319042626d89c70be23df44df40dd8b320c4c34f8109024604f42c280dd16b904f65a992af1695048e05b8f7922fa0adc1a385ed0c0242b442480512482305441982f1038605840918585028a26e2091cb5d25b22daa084c69f068e1664014813d0212048c0bc413d86d60d642f6863b07a6301c290813c821302dc18982b7068e16640bc8003052a17c43ae86c70e1a04248d481cb1f424ad42e38b5707a22d520e5c75b1e5a05846208519062a17847d1859f09922da2084c69f056e16642f68521021105e61898b5f16ca04bc99c87130d9e2c6c16381e70de1048e9578b5c823b187c98f8c0e815b010408e80ad0c76048c49180b715ca049c5e641238b2230644cf81e72352154c17987ec823b11f4056c02315d9010658a80ad16b20104517812315ce072c1e28029023a2d840bc8b730be2000c14a860d19ae1d742c386c70e1a1c5c8548a9b1a020fb416392b503e21baa0bcc041145e2704151847d12920cac36e86c702f1072e0208a2f015a0ed425387050dba403c4e041799536010451780ad16b204ac3a182c6823b02b45ac8029178e2d9c23a8477153604745b94123815a2a6c680925c815b02b45738b1502462d9c2418a9b21f62522091c179005202b45738123162905e60bc846f16e505e602084a7015a452c57340ad962a010451780ad16e62704151848912922a6c5648af0815b000c7fd87650e5202b40148b6108d63d445b340ad9ff61d7c2f18041145e190c5a64041962a0104056802316e502b60bc82a706264ee431d804115ce0c5c2fc859503962d9c0b383b50159072e18b9025016a0ed425d8bc682f3010457383130b2a00a40758b6702472f1c05a4041856e0c4c0918b6f0bee010431d860102f22dc42cf850103960c541848bdd046e0ed46e841cb98563eaa0bcc12316de0c4c2ca817916ce03ac15341798bee2dc4153859f0052072c5b04123862601049dc927b1536252409182a7005213040bc8b611a022d9c4078b5882470b742378b5880832dcc2f880030c16098c3ae875b062a1c5c79691fb0306010431f8b67125e2dc4153802916c22f1c24e856f27290106131831523f6060c2f880030c161d7438b8313125e0a9c020802900c22d9c5b08b8f16b1010600191570b02048c0b380030be2182c3ae86c700822d840148d01103a477c54d4123862626c2020c2b7024601041854123856e0c7c19088548083) (ReplayFast.packedGroup 6 0xa8c41980b705e21f6c09b8127224103d60478093010b096404286b8811b0244047881521ce213a037c08d01ea01bc07e807f08de014207ec89d0122025404790d10e3e1a7487380e681eb024404790e900a201bc07a80ff016e03f207fc091012a229c868846b112903f604880951012227c8688481111103d60288091011e1c7c38e869d016e03d440481970902123c8ea40f580a217ac46285e50ede0c4c2c4816b10f50236037808d0122025404990d70d321a4c39f8f8f2202229c8a8857f113e04241e740db8bca249a042c69b21ad01be037831300a202149dc84b9116e449486b408580a218ec189808d012a024c04285850b0621dc86b869902121cfc2bf83ce810b10ac028809501260214404857f0afa0f3c27d8479158203d49cb81df10ee01042668888810b437c3a4406f8626014425e926880a3014445d90d70d263e3c0378085115501be86b86990e7e1a7404a8093005221f446d858501b5014605b88c901fa22ac25c8051113217bc46d806f0e422042028c0fd1156014441f40fd8122023c38a8091012a4344235889881e73e1c50487c681b715f42dc8618819b0f6c05c40ab83761ee2042c091012a440202fc7af00be1ea2037c8090e921aec2c187eb011e024c12e405f811e024c40486b50cb9016e2c3808f012607b440486b504b50146048808f219600a443e858511b5013e28781fc808b008c2c5892e808703f400382f5009e11b40038c4d00860114020805b00461624492404588da1e9c744846b07ea106c07f8cff07323a42021c045009e11b40038313048e010c745846b2106041495880ff0b2a3a0413a8e8719fe09f402c85ab1d1222cc74840439d1a01146cc804f08da001c1898247121a0144021923280a3486484e83231d0e05d41bd85ef19fe01442258e8911f60f1c02dc02316a5014684f8e811d2209f41cb8235147d013e2368007062611ac23881c305f6313402780510976240c01081bd213a3d14191856b0046273c743888312550146003846d08d611c417d81c31b9e01146cc804f1d1a014490c84ea80a30bec0e193751d120f1c01186b312a9013e003846d03c60eb4235847105f6070c25d890300421af41a3907f10ae29f4028881d0ad625d44b589550b1206b2022c1d1000e0bdc235846d000e11c407981c30cd601140118c1e808b23ec07c9082804f406c13a40118046001e23685ef0846181c15b8011000e009c4cc89d0804f11c4003801108de0adc2118f81004e0114235805d00b2013c08d860726520bf40e1831526b2117447d82a724f224bc02d4045884617bc0088607210e001a013c4230c0e00440038471056e17bc7c080450eaa073401382171eb6080400b8055097e11c40e1846f05fa12ec15b860700be1d8417192671caa37ca02fc4590a7e2ffc88a40458bde181c00384231eb600442528200800f11c42368595002211bc003927908d6011466781c3103a273c11282fd1d123a4428a8e6a808b11141898101008a0adc0088607084617bc02f827500ae08f43fd405f8bde0c4c84f405ba04a1dbc9398b3c80a7181c0ac8c01060a0bba022c00700220adc30384230bde01142cd8ccf084e3e0428681e107c2093a022c313056e001c235801108de181c21185ef0b2a014c0228f81066e007419f921909e202140d74045808a0102029c011056e181c2f789851f010116010881d16f2248451187c2800f16540034027867a3ea4143850c800f004423782b7084617bc003802700360074414850d00a60a1c0224053804e0c4c0298275049e08fc00381010c0e1d840dc87a0804f0c4c080802700b6111c30384230bde00447d480330626427c11e405b856e3e04003846f008b0bf49ac4027856e3e0400383130bde111c31780270c264d62013c313056e3e0428480310741001e003805b004d001e235815b06260404008846f142e001c6088053009a49e413a91fb20720c5416c8045103a273c81282bb163501162618562802311c40378011056e3e042828507084607542cc846f0c0e0c4c2f781492622056416f84bf098612ec0cd80cd041a04c42fa83a10366017c029804480bf0c4c15b8f810a0e108c0ea931108de14142f786070292056416f84bf0986033410681b30bea04c40ad85990016117402f80ab038223ec60f40cd819a036c20d42df8bde181c15b842303aa05240ac8f810b320c4c16f844d02d2040409842df8bde181c15b842303aa05240ac8f810a0e4c4409ac13500b20b7a013c02702690cde28689d100362b7215dc8fb213a1d4a112c883179503f62358471038502168fa80fd0109011640e81c305fa01147448e6b19fe3a346cc8225078e274a11ec46d08de006415d8471011211ac0e18e070bde081417e823d1d1223ec7488e6b0a2a010215dc15905760c4c0138337180211c423782fd060a445219bc02d26ea166c16243318ed2373a102c159057600b4303820510750a6e81289b6804f009c14d423d885e0aec1438aee804f232c15d802d004e00bc217801908f608f42f681d504190cbe17e814a864314141a24311953a2d6c13382dc861f13f42ac88c28607309431742e996162832115c22d0ad239d42978e7882770dbc1ba8057027508a60658982844f16246239024844732047a042038406088c73882311ced088e11382231d09080e7348e670456)) (q (ReplayFast.packedGroup 6 0x26b4413875d00522c742ab8b2c82e7056c59780a9165626b42ae874519ad056e4d681911652056c0b941918b2226b40ac80a916561d1423c847d162624d460c855f00ee358c97a80e5038e342a0b9c0a9165605cc2ac89ac82e73d7c5964159935a02dc594815902b707bc542415988ea2cbc0ad8ad7052a1d7439780b7165202a4595855502b1056e23a8b2f016e2ca40548b2b04222a120acd243165902a65968159143a161c0548a21165d0566542815b02e62ca427f80a902b20642054c0a9135906466168b2e82e72144084415b90a2160c0848b2882b307bc4d640a9950a3fa40ac8a1d03d6161c46a80a90d960bc456b415988f22c4c4288109165215945a28a84829315645a2411b8012157c01f41199d2e16da089c0d1204e4bfa082c4f90b8214aa081c1f703c904062f682b881ff07bc537405180a2421201dc0510075003e028800e81f3014433940cd80a219a205fc0510cd902760288fba812f15ac0c0805a80fb08641a58ae280ab162c1964049a3022cd201cc1ef135d00c69578b9c804b4abc5cf400582562972000c001007216c422f83ef07ce0fac024845d048e01540128005006201f4229821e80fb0f9c1f783eb0092117402a8247004a0014018807d0a9e03fa03ec4c707de0fac024868b0362117402a816f00fa40a4080407d87de0fac22e84f5020100c66098c7d04963212012c299048a006c01883c3004a08ea02ac2471de601542d7800514ce3ad202acef3048e3bac4398249019a3ad2024c45d1dee012400c81170232117c65282470bbe3e0c777824b0ef236d2024c45d1dee01f422e8ef7194a114c22f80491dde092c1248db51d76025c02a89cc809311740248e9e80fb00c422e824708a6117c03e88431ddd01f600e8ca5048e092c1248db51d7641441909078809306ac4344039800211740008039048e131c1f983ef029200146dc8ef10496093477d83f307de3afc3ef8f170b663c841cc804924d61e4a024c3e7077a103c07e80dc8073131c1f983ef029200e41f3824708ba3c3402483c300520ef2024c031005e0d0c12280e3018100e622e8ca880030fac1f783f30002392c7228f6d00524a92000c001048e131c46e83eb0b6238e47248235023500061f78001007216c471b4039848e0412000c8a5098e0e7c228800109ea040c1ec85a71eda01242584001800215142a0852d1c3a00e4123809d1862384403e815b1c2501f605f82471faa3f3c32a807d073238648288d830b62092c70a409d845a08d42d88e28800314ec2a0833b013a091c0008c351b82044c9c6845106e6056c55c400186760e7c0ac86630b6236fc0b9800101f20f6c8414173848e092c1288dbd0b5e36ea0acc4510a76150419d809d048e4e340ac85ef02260dcc2d8817302b70a649984159848e4e340bb839f0676056495293bb0322056c14c92530489064682d914282b716c40b9415987ae4d2a0a4c45d0485046e08d8d8f20a238fc1cf8e490732037208dc24704a2092c71385af1c6904160828e330b5e001471282511b190416123824b0492363471280cd80aa0332080c2471f0639ec74f8e830496476c1ed8d9c81ff4c0408b80e5018103f61f783f307ce4cac81380fd045a40dc716845d1dc503f6726845d1e4103d60d88115018103ce3019200819734ac6ae85351ac502565be899a81270fe40da4091816e273a02dc05b127d023e1e2804280b725cc02d896f0b06024c00985e90c961c3c047809112a9023e04a863f011e259c009897300b625bc2c185e90c961c3c04980cb231a0c4c0308960819711ac3b44095802617a44b9805b12de160c047896b25163e5202dc0b7012a255404680b703860d9c88f80cb07fe11b48e480152156016a04ac973011e259c1d780b7078a070c17e8aad1d19024e00985e912e624242c38092811b0bf4046408f802617a40148955011e24242c680938c321b8c80788f6811f00a44aa808f002617a44b985850c321b8c05b91b905fa24c4003808c811f00a44aa80130bd225bc2c4808f1212192c3878091819e010c4b0408f92de00a44aa801303e6023c163801303e616242f487690c8612ec16a408f8052255400985e91f0e190a046c13903860cc2042caaf014e2832028c05100460a543ae869521ad01be16991ce80bf3784086405b85fa23ea028c05b00be1e6c02881271029014602d806f109e1f1c02f879b00a2024404781970d2e1a0c24290d5109901be02d805100de11e4426406f80b60244047805f0f3604a40cb86970d0643543e3405f80b6017c238808c80bf016c40a805f108a01bc3fc80f30d2d017e02882f11066014202dc06f00b61fcc02d806f21ae1a5c34d8f870d061b8402f878d065613dc3db405f80de016c028863b00be1e3c3fb405f80de016c86b86971f0e01449ae84891005016e048808f032a1a5c7c3805f00b61f0402887bd26ba466c3e984890f11017e048808f032a1a6c370900e80b7017c0f3805100de024c31d805b106602dc2c891a9229e3d8417881c30a0e232c7a288b5088207c43de8293024e373202dc05f00b607cc0f587dc80bf017c04780930f7a0a8c042405b87fa1ef441782a300b5017e0378091011e03d40fe809500be049c0c8409580a201bc04a808f09120bc493d84911d6e369c87683350c9a138c42e8537008103d607a80510122) (ReplayFast.packedGroup 6 0x165c233803d0986002c1b38228805f295409d402b8056185c164801713360bd450682a319120a34111402b802e266c1fe8f391419007600b863b0b22040c015801d01c6046401780e4803b00ac014801c8057040c31d8479002e164435780b7022600ac00e90330502436401a401d803a02dc7a340358c7602dc2c8841b13664c8200ec017006a18ec05b859120664cac081878f0c0220cc35784791832007402580532156487c02b887113660dac03a827f01b901d6081863b0b22005c3008479003a00d43c788330d5e3064995804b00a642ac02b80b708de428408c82770bb2445c16c8141204e40e4304850f010600541888799014a030407e808b00c601d406640c1900a032a052c1a701ee3a62045c73b0456235a041c1030c76164400b860108f2007401a90330f1e20cc3578c192656012c02990ab243e015c43880b713660dac8139039035d015e01a80170b22040c300932b10661abc02585ed26020bbc1488e9680a717b428182850a9d012e2f682db0ae629041108bf0806b11e42c8801708fa1abc31d90b30b6e02dc2f690c10c22040c0158413005e061c01a85230bb2039410f81c702b206bc06e40358dfe0fec2f6836b243e4c3407285a910e20304293402f802e164435785ed238246a4281836b03f60a140ff402b802e164401591c1235211bc7d7402b8b2218ec2db83fb016e42742d4401d803a3ec499e880d2675005e1e980b70bda0c4c00b802b005e175c2ed82b7057e4dcc17987cd06b604fc249402f805e0c4c69f802b0bda02dc1e980170b32042460a83f90d0e13643d981dd005210ac60792c7096a233c0c582fd0f9a04d460c87d7026e11642b5402b805e1ffc01a85ed07a60c4c00b802b0bb6140c60a402b86260f4c2cc8525021245c410d86d91c01005e04d8017005603645f38196806b00bc01a847d0b32115423d817f01e648d4011803f01161bfc07292f5080e03a402582e0806b11f40178599006a115c22a8459089e11ec23880f300ae05dc17a869f056e06e43bb80bb010614ac2d1814705561ecc26a80a500a60af40c68e0f0ba9014e15b877700a63de4127809f02b50296004811b1445020e2f683d30b320adc34f8bf10a0a0c7c01780b70bea156c29f8bfe80af0c4c3f687d7030207e410a915f1a0d00d623e802f098e02dc2cc845708aa116423880f300ae04040bb88a9004626a44db83170069015e0178459030200bc22a80f308fa00bc2638313016e0bd428c83150ef600d601f921513d900be1e985990bda00bc34f82b717e2141428180350bea487c02b847b2155015e1028479215500d61e983130bda166401782b70d3e2fc42818c150a0a176405b8007018e14ac1a380350556041402b836b014a020c88c92df038e051405b813726e21e1c07389eb139616140bd4083818e42aa02bc599005e031c34f85ed07a60adc5f885030a0a21c4855921e806b166429585030a0a09d48558057243e21c2017c31307a600bc89e821d225e0422017c02306260f4c2cc802f2352031c758852b0bb2176c2e9850501a60aa408290ab08d21aa40db847d02de00fc3f680350105034e189826d04ea42ac11f805708d21aa43fe402f8046166407a84a1021200bc06980e3047e0b840878505020e383c9b9410f894207e401183130b3217b442385f50f7e22841038115021e18ec1f1857b05ea103c51e8096805f008c07a84a1021203842cc811d0426099430f863b05ea00fc01785ad01160e7c855402f85ea008c01f81f9016e16640178505267a041c21687cd26e64204257808b1bd2064407292f5038a052a08ec4a1021207e418983d3016e16642f6891d032e17742eb85db057e4cf408393730f9a420408e846902ce1aa4933830c81eb07e418983d30bda0aa4130891d0bba175c2ed93730336065c19984690d520c3407a931b08fa00fc2d8808a832f24742ed85d7032e21b20cdc3130ce204240cbc3b10f7d06460178107243206320b3d2c302cd05ce2c2832882b70c54189888f03060c1483182a102b63fec3ae869506fa065c0548c1b025e2a3a0adc1950d2e1a6c38786e1064e02a40b6918d166901460d28050815b02b453741598f6a1f52091c0030245040e31d82fe81ef14c44a940a5820602943ae82950dba0adc34f80a9064e0c544ab8237047e0cac15080f7115e2e0c01f8bb511fa16145e440f7816e0c4c0ac818901ed040e05286dd015243848fd40f78b324ee4107811c814b040c05280f7046e056c8fd8315015205cc05481910b0a1c142dc819a83232dfc2fb859f0f0905ce5d885f7064e1b6c7968a790c6d056e07b823702061a540c181730eea064427d815b033e0ff409e847d12bd067e34a819b0b0a18ec551878f027a25420cdc7410e0a15e42f4859f156d064654680a482e702940c580f704820adc34f819e81ef029415b869f1ece062c0d483130b3209cc07b80570a55029605281f90eea05ca052c0a502e705640adcb83176a22bc9da415986264ee405b84c4814b1a7c0ac88710a0a141c2e985d902060adc18985990152182414a87670dc630541028c0926520c5419282a1014a05dc60040a586260c144be80d5014a21020acc2b70d3e17b41e989008207040c0fc91a882070adc08185030d3e17b443c405583e60152054c15b165e056403f80a9165605cc2648b25150a))) (q (q (ReplayFast.packedGroup 6 0x186c31185b7082e0a64049401b8002006c2e685cb005e153c2e88627007602ec184403b806a186c31185b6805f00bc0078415082e00041fc84c7006a189430d862308f616dc14e87b920ea0182017c0350c46186c2db800f082a105c00083f90c4a174414e8027005e026c0ed8093051500be000829d0b3a131c01a85ed0c4e17ac311805d04da00bc00f80030f5a30fc622402f98de17b42f58cd7187d009e14f80aa801f003c00d801500d617b42f7800f005e009c52d803517da2f941188bfc805f17b42f783e106dd009e2f785ed06de0f140078a5b17b600d45f686270c462f9413a86a104f609e45f48ccd17d5006e22a8000801f000422a800f002a17b42f7836f00e5003e00a8073078a000401a85ed0bd617bc0078c8509ce0f842498c1302be006c3cb824704a209ac634401b806a3214117802718d1003e20885eb0bde17b4311862513de00541cb849302be000422c80350c36104c1eb83e100f216dc6438c3d195a1eac1f48c9b04fa068c01d802718dd000600085ef0bda003c05285cf0b9617ac1b78411017a0ccc1eb9043003600d4313802f0f92189425785d11841003e00080150116029400783990106316a007c08318a50006052808b073e00043dd85bd18b1000601a86230c3616dc1d2839f082a105c1c887bb02820304056806301e200041f7800f1942326c84881a704fa0102007c3ef046a003c64b90912092430a007c3ef01e2069c13e800e800303c40318c9d194e326486181a704fa19644598001017d03069d09068815b4d9462540a5989e16f43dd839f002a022c40b87bb073e022c01a86250bda189c30d85ef0c4630d46418c8d0fea0ccc1b78a55181a201c1e28c63060608bc12880ee8117022c3dd8bef073e020c5f1408b8b7a2f8a035c06b17f9017601a85ed0c4e188c0e9805c810717ac2f784f51ea901e601a80f101da302a02ec2c503f9009e02e80350bda189c2f7862303fa2664862837707c2009a039c073050601ae03586b117ed01ae1c9839717e501862e886271a7e324a020c6f701f100d601a807902e217ac17a85ed03fa318c3d882eb25520c5c64540358b9617442f5803505220a3c994403580f23e342f681fd054217ac6228c3f259e1ec200ac03508ea00542378034802b01ac03f80350116039c03080c5008249ec00a812b16d6160c194406b818a01ac0418b55099201045fa888116b9020e062804100d6020c8e88b628107020c030808b006a49ec446801481070314020806b17ea2a5c056929a80c3018400a847d006901ae0458035014a0bc4035801d008207f453180c680d700d404580a505e2037403585eb003a18ec02083130c5e09a40be813902c212f46628ddb06de0a9c1198dd311aa01f2030c0dd01062da454e8b5b162e04ac2df80050d021b74392816506560c9c80784df046a28c43188060814b00d400e808b010600d402080a5153a2d6c58b8c390a6e04bc36e8a31064e0c5421583131582146414486c0814b3fa401a408b806a082c0418ae9162e03140208a9d01ba0ac418b808a8107029404183fc814b00d400e8041018203742ac8737014a3d7c46080fe818300d400e80410bca020c38280ad8b060ff2041c0dd014a14b401a80ad0562030436987371ef62c6420180828183029405680350d8e10a404140a58bee030401a801d008230ac06e84fd0ab2029403083fd0b0637440c78faa80c300d406e801d008218ec0358383168a0a9c189802901d601845b18b6b16ba132461c9030814b00d400e804101ba156431d80c100d6167c1fe8383054e0c4c01480eb00c22d8c5b580a516b902b657581490159031e0e1813902c23722052c2630149030601a801d0082037418789ff0082031c06e830f0ab200d40f781fd0e0618ec0658a11018200540938de2819717dc10482b1062e0b32063ca1b018a010418780dc818b007401a40c18f1e00d2052c78f0029020e00e804080d700d4314862b24d20074020859500d62a0454989ff01b6029c35d91bb01b901ae3158629006a020c03580a50c5200d43159269145207cc2c0853711aa2d2c0938489002901ae06e80a514c6143c0fe85e90c5618a42c080350bd6192c1c188d51f0e1564090842905821714157899d068e0d3c06280c1054a097c052862b0c5216045088a2b146201ac28f8021039503161a780a501ba00d42378a2b054602a2060c3c5006a030475783c71bfa3692060c6290bd630a41fa8e7d0bfa180406240a58c5600d431493b881073e9402040358106030405280410bc6031c14a875d0eb61b1c3828f2d0fc2032c2c389ff255e28ac1ff82671402131c4568034819701041fe8a33255e03745ae81eb1072447a063c0230105030605280170081029604185e300460a543ae875f0c96037c2c183fd1872001c5ae40839542029405b8041010628d42c581f30a6e23545af81270906016a041c08316ca0294189861d16be107c05b804115422de42c18384814b2a842f4808316ca2db40528017008213244408b78814b28d458d8b6d01062d9406e900f10161b82045c1ef0d91020e5508b1b010628d406e81eb0bd20d540148b5281072a845bc8017008200a45a985850bd2192c38780cf00862d7a03ac12f0a2e217a02bc1cf01cd014e483858712d9012e56c935d150d00f609380e6806b447c2388bf90017) (ReplayFast.packedGroup 6 0x5443be80a914060b1c0f78075064d012e01182b7009e012c26884fb030611ac0148023052a1d7434a872f0006143c40e81e70a361b9c22d8129032501d643a832a809f11dc238804f103a008c14a87650e5201d426f80ab099201d614a875d0e1a1b1c001860901ce01d40a940a184ae0662049c2f50a060b94840933480732d0c5688093175e04bc01c8a6524ba1c645868199015a02f2049c03914ca02ec00585e9012602cc38280a48127024c01cc0bb001600e45e5895d016a2c340038baf025e203a01cc0bb001600e40508b94817b17a48128bd3062a064c0cc81830e3247ec53240bb81760c5c586831515a202f45d780bf0052273a05fc76b118e060c8fd8c3e817b02ec18b8b0d24f2001c5328029172a4d5c052c6dd014902ee19386dd0d2a1b1c386927915a240940148b95112e010c05d8baf07964ad205dc12f1fda2eba059cbcb14ca25d45a1812722d2066434e872d1ea102b634b869b04a502ae014800a814b403c4f940a1a4f20f1405086dd064e12541898315062e2c3415b91fb06122f5c4fd8091030608dc24f40a1a76a2f5a049c9f315a230ec04986dd0d8e0b1c093812f12de120c5d74093a01e2992045cb8f0151021e08f8870810700740fe407981f60532000c00117e101ce000909e80d7000441a406980021c82031c00102d50186000828680bb0004858404b8002472a024c00121dd00ee00085de806b12f400540318bc61a9c32540278aca012a012c5e925e1006e15883170d91002e00580b7004e006c012848f178100960058027003600942478ac2804b002c013801b004a123c4f34025804a07bc01880270036002c241848d174210dc00a40318036009401d8062804f006c013800b08ea016a017c34d0029006e011803b005e2efc49785870062006a017c04900460a54017875d18720c1c5cf4031805e008c024803b001613040188001052a1d746198c3900690126005805d0016008c497858b0b12281455280398c7e0102017c00b09060004017802300060a543ae80390702002c25f80270e42241201cc00b004e120c009402f801602dc00580270906258a013c00b004e005423f80610072002c017804880c300e4005805d816e2afa01cc049004e00540af8023052a1d7434a805d08da03240c98199030600e202ec049004e005442d8127277a11b44ea4049804e0054005848b0002002c02484c10e42017202fd02504de4bea02ec03b17822b0c013801514b211b429b8ba08093002c02480b7178101265c58ac3166a049c87d8b0507ba036c2c4869d204a01240c98315056a2962024d2dd171500ee05b800a804f009c235800a80732a1c2f8860f0ece1b8c1938315202a2884875825514ea47ec5024027804a057c0648027150e2b0c2f8860f0eba1d9487586950d0a064c0b1819d021600e2017c0b7005d00e61768184804f057c0648025004e2e8400286810ee1009e000815f0192002c2f890f724fa1d740f38037004e158461c8381006b1c8452240278be6009a017c85b1739009e005802f000629ec05b8b9c804b11d4005c00b003a00d40128abf007229d401391b90dba1c3423c801508de2ac41a69370804f002c025800b004a009c2378ab0804f002c00e8025157e00e453a8035004e264201cc00b004a18ec01c878f002500e6005804b02be070c012800b132200740e48abe804b002c012801d0072258c15981ef007623542c189648073002c01c8035003a049c0248bb713c20adc0f782c70d9a1b1c34d86dd064e403c18a8a5124b647e2024c00b007217a401a804900ba005402f91cd13c9017e09381ef24be435202ec47900150126093801d13c60adc02490d5009711e400a4049824e17a434086850d2a1c14370813d033245a41938183249e294a01cc039004a002c024892908de2bd416e85831605012601280350016497401dc46f019100e60128035001600744b190fb160100d6005863b003a2a1c59885e91666160c30c86cf007224dc01a80a90f1e012a01cca87001600745988b330b06049c01c88d4806b1224005402588fa002e1ee800b166a2a1c95780a900462ccc14a875d107a001c50f400b8016039c5dd802500462ee407382950eba155c5c28051176e160c24c89e0804b4abc03f400b806a002c1ee8bc5002e29642c38024806b0f740058bc1178a160c02482a1142a0f742c19025062a2b0c38287250c321b3c34e84ff00c208dc9748dd0804b4c54024400b807600d42c8801700be0174028800b0049017601182950eba0f740058a5726ae2e22028c01700be16440348367223e04cc56d400b8a1e008c14a875d07ba4abc41e8a4500360d9c88f8adb00b2002a01ac023052a1d7401d83dd0e0a017401a805080bb008c035858300b901ae01192af000e2e7201dc3dd00460ff414a875d0e0a00ec2c18017157d018e5e08583178901861898957061a0abc0c180a105810176003802480a3295c6198bbe80830004059403b87fa161c5024035860e39fa017d2af15e9009e2fc8565069a0c5c05a91b90dba1b7c397870d0daa10fc21c8125025a170c2e384210a3a0b3c16881e900a1006e00491570b0a28e400b8b86801f17a44cd4001801e021c000400f8286000600d800f000200d4312861b0c4616dc1fc8415082e009a00dc5d10036189c185401b803602640078001006a)) (q (ReplayFast.packedGroup 6 0x7e00884ff0b062672007c00f003e46a40f3804505ca010418b801b0055007e05b800f26a20d9c84e91a906da0e9c00f80710736024c3eb40718a9a16c4038401f86ce0db4007801f03a630bc41140718a064cd4356403f8bd20214601400f88de00fc1a3807300e203341b38057001e1c1c00b805080e711bc01f843506c6000c2ac8072813b162405f85e502161c1c18d831907aa1e047ca80a30dba132c04e832a8013181c004406b8042014c01487050dba01aa00ac395002901de03b8014819b157c00a40cb8aca0052064c3990029002e0c4800a818f12ec00540b58972002a04dc42b0015024628784e880d7403c02740298022161c029802180220c4c00b800324f2160c27f87050e961c9439f8091046e008400582e701ca018c7a880e68043005c0018011012208dc0a7927901b61654189802900d6008411380e6812349e400185830ede1a6c382877f0c9613fc06d859500720c4c186830903060abc15b80d90bf20c5c7368731098e07d4048800b075600a404d81e725d60652048c31317c2107c073861d01a5008601084bb01da179c072812f018e03ac05a80e90122005c08040c781ca04bc92e80de816b03945fd80de8123411c048402181ca008407580df24ba43ec097805b08e203b2010c0df016a000c07880c701d22fec0908127025e016c076928302620082063c0b5002e000a05ac50f020217a405a80ed0ed6060c048853701d102468fd8315012102d628784252532010c07440ad8c761e3c859409f86960052047c053221201d201cc08f004600e4047c3130b2a023c056826d0542027c18a80170202031a056c09f062a079c00880170202026e00188af0122199404d409f881e02b2047c3150022023c014800b013e005c45780030b06026c20f80c9002a02d439a40c9881e023a04fc46d013e0052047c0170202023c1508315018f49e404880030c963d0438780db019e010c05440b580061594085408f80220c1411b80170006023c005814f22a216741d68c0f20b9023e0478017020249e40018011046e0c543cf8090811f023c056c015062a027e014800b0022005c011800324f2160c325870f24f2000c930809ba04a02a2048d02501bd023e2078011002e000c27f858324f20c1414b809b046e004418a8dd122261674607841717fe43c481280fe80e711b401b4065804600e600b80428047005c00880030b0649e430c874b0e6600e4011831d021900e634e809f0cd6333c09081988047130c1898595106e01cc03240118072005c04780e3007200442358023000e0322047c039011e004201cc0cd015a00441fe8bfb024e11c402d4023819a02d401480f4802300e40058011004600a40794023802e004401c800b00520402008c0cb0bce186436780110d860322008c011015a032c2f380cd07fa040c02f401187fa008c0f58010807300e406380cb101e040c1fe40398072024405b80fc81230ff401c80ad016e000c0f9802280730c4c01c8063012100e61fe80cb083e0e12001c0030071003e001800e8057000c015408d80060232048c003012102160018084821f000c17440978006025a058c00301610256001809480b7000c02d410b80060a6a01fc003007d04260018c3e820f000c585410580062dd2081c0031725040600189ce81ff000c4f840fd8006224207dc003112d03e6001876881ef000c0b640f580064872079c0031f7d03c6001887e81df000c59e40ed80062e0a075c00315e503a60018a4281cb000c55740e380062e6a06fc003164503760018b9081b7000c54840d9800629fa069c003157503360018b488197000c5da40c980062c42063c00317a103160018ade8183000c4f640bf80061f9a05ec003149d02ee0018a608167000c51340ad800629aa055c003102502960018b0880eb000c50c40578006274a029c003141901460018986809f000c4cd4045800626da020c003135100de00189de8047000c4638bb48023000c4fc4009856e00ea001ca210012000c00b801100464abc505402380460a543ae870d0052002c8c6812f0a86039a008c00300460a543b28729001200440148051001600c67a8807e8023008c15b8003002e288414a875d0d8e1dd4505900303ce0b1c0908f811cca174c283816909e618b46104009816e000e01880110012000c8ab8239006e0104022812708e2014a022c011006208e40048ffb0eba1b1c163846b130101062a1800a806f0044004804f22ad00c600491570c8a00460018031006e00445d640378062000c21a84008063011431f80091ff61d74363875f00060c4c03480410c3a00dc0f380230062048c163812f1671011697280230012001c02b4003804602ac01180a500060a543ae872f00ea079c9218045137a2e02052c2950eba01d40f380030e5e490c15683fc80eb2074022c0450c12008c14a875d0eca1c343948075002a0c4c05280630052002c9308f5102a502ae0038044814b0044022407588f6104423686090046000c17e9157038604e42c190051b9d012e257800a808b012c01182950ece1b8c3ad8f2d0eba000c28780450bc64a7c5128a5f064e488c318939522ae002c027c0290945012e235804b0016008c14a875d0e1a013c28785e300ea1c14373857508b501d6025800b078a008c14a875d009e2aac01182950ece1b8c3ae86c70d2a) (q (ReplayFast.packedGroup 6 0x4e0178012803300140008007015226d42c184ac8027032c0234005800a005c49d4005802610440038b370152000400284dc8027001c5a080a9000204ac0b98b1e801301dc0054001801e001c0738001002e263c0068011132a00bc03c92d88003003400c8001002e004c03b801f0036002400e85b10fa9007601681a104050026018802700222b3400b801300ee000400d85a7003a00cc0ff853d005221940048183083a06fc04d401b800e00440138031159a007400987d90a9a00ac11084c709be1c9c34191d502c9000600b801300ee0074018802700222b3400f883108a20e3400080390036167444d87d5028a020401240398062009c566801f1a1a0adc02e40318032003406684db0062008400980772166070c6854027801a001c06583fd004e222a01bc0c91bb5009e01780148037009c00d40338e9a006a018c2cb003500b6329801a80570b6c00d40218042006a014c2d70035007e00d800f02f90076179801b803e007400d402785a60182000c0ad0001009604180008047233c000402185e2000200fc5ff0001007631d80008037185400040038a26000a00cc00f01cd005600a8019002202a400d8af9002e256c87d8ab48037000423c863b0f1e2ad44ad813900ee11d400080a923ae11e40e18bfb198a292418981b280330054000801d13b10056000801508ea01fa00bc47d0001005605484db002a005c5a783011406006c50980010a1e07f431d84790f1e032c0e18e6e802f000400a863b0152005c4bf898f17f61e3c03c4017802a02a42f29289003100562f28015002e214c0548019a5e2268200bc001002a18ec05485e513ba1e3c2c1807900bd005600085950c7602a426d8019002e005423c85e50b061dbc39480cb0706222c03e80491ea200d200ac0010c7611e4189878f038604e40d9895f200a005200cc5e523724bc436e8583090d005e000802715fa2d14539401580ee3312008c01d0001003e23a8000801b11e4000400b8256001438440038a22221a000c001002e000c00885830bca0034007864b0e1e008400380391aa60054038807f056e47ec0678957001609c406e401580064744008400f816a01a2006c00d00460052006c015002e000c00885830032060c18980630bca1dbc394876d1f1e007c0188039001e0adc4ab8237002e000c00885830032060c0a785e5001a18c4812401f811603ba00ac039001e0adc4ab82370032060c00b80030022160c2f2801f0c321a740108065002a064a00fc583132d003e00c8183002e000c00885830bca0c4c0108007001e007c03180710c32132436791392425007e27f85830bca186432586cf227215c40394019800e005c00180110b0600e48fd802106260c2c15785e50c321b3c161800f8162009407b4001800e003c0008019016203145fd80748033003c00382b10032041407b83170bf6025200cc00f23321b1c36e801f0032442200fd1b9016500060078001003e02dc014802b058e1b3439480110b0e0212015c00f0002007c0158347001e000400f81e72352001c01b80b7011a0554014843f0e261a7401680090136028440780ba805b05e40bb801101e6161c1b580ab24b6021a015c1e71ec100a62f480070ede3e4c46a87110b8e079c01b86e50879007e08480fd11a900060078007020a03e404a80010006015423d80ca80030adc0078007020a03dc04a801f062a01ec07c910d0b2201bc06186210132290422085030001007e2f48b3b0033161c0084015825e03b2007c0db000e22bc0354007802a11bc007800308da001c065804e802b11bc00a84c3001e000c23680070196108c94c802300a10056237846d001e001c02180150006042400f401580ae000a003c46f08e211ac00388cc801f164400a911f08d611b4237800708464cf400784711ec24084815844d0032176c2e9861f0c5a035485592ff00ce1d8498d8d06801f11b4237846b000e11c4007836d01120102007c02908de11c4222846d002a447c23580070846117c0ae802d022e076400b806d01e600ac84e800f048a0bec784402988e20db42c8933d08d611b423780070846035c014845f02ae21c4019914f03ae00ea014c0d11216010200cd09d136616a4607401588da11bc00384710892164499e80b7204242ac17d81c31d123a2c00a817519fd001e014801d005200f42358471000e013402c8019005200f4003805905f100660e1836d0b22408417e8e8919fe02bc00a8e8a800f00a401e836d08461134063847108d6447c23680070386006490c8dfd26f60cba01ec0290096447c235847100b6001c0e180b9011e043c022803d0b1a00fc441408f88e2012c23581c310b1012e014860708464a04088804b0a06310a025d28108e20812014c46f0052130c00380fb24f2000c00384bf0ede1ca4025808589ca02ea025c64b1f0e11c402d84c30096039402291548097029c04283d4805311bc23592790846023c014804a811f49e40478007017603f4538408f8006108c2c5872a8097039c7ca84c709920384025408588da027a039c66101d501c607780250149015e04f80cb00ad014e0488538806f034c05e81eb006d011609380e4801f11bc007404183860bec2248096801f0e94007402b80a6041c047400f801e000c065802b08d6000c02b8045068e0274060402b868e000c00f80230211) (ReplayFast.packedGroup 3 0x68011002e001c002800306de000409c8015005e001c00a812f20c2374a002c007002e04e48ea8003002a0014003801702724754001836f003e374a002c0070002014c005801f006d000e2088007000a008409c8003002a00040e1800f12d200244f4400f825e376c3c383f1019242cc6624005800e000c00a8001000a003c009935d0d8e1b748dc4013800204bc1948593160e19244078313006a008a001c007002a007c000802f002600640978003257100664458001025e200415880190042269a00cc0070272376a002c007000202a40028019001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30860 : (runProg 6 (evenMask 217) (s30860,get4 s30860 0) p30860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h46 h63 h64 h78 h84 h90 h93 h96 h104 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30860 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4214,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5197 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),Z6030,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),Z7155,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z166,Z4560,Z166,Z166⟩,⟨(R u7 Z1141 7),(R (R Z5340 u90 90) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2280 108),(R Z6493 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3433,(R (R Z7434 u16 16) u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z368 71),Z4773,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u93 Z1479 93),Z5482,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u57 Z2518 57),(R Z6784 u16 16),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3668,(R (R Z7739 u28 28) u116 116),Z3668,Z3668⟩⟩,⟨⟨Z593,(R Z5066 u84 84),Z593,Z593⟩,⟨Z1788,(R Z5713 u117 117),Z1788,Z1788⟩,⟨Z2772,Z6900,Z2772,Z2772⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4274 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R Z5240 u96 96),Z969,Z969⟩,⟨(R u57 Z2091 57),(R Z6110 u16 16),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3203 126),Z7204,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u14 Z261 14),Z4628,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1182,(R Z5361 u90 90),Z1182,Z1182⟩,⟨Z2322,(R Z6622 u116 116),Z2322,Z2322⟩,⟨Z3498,(R (R Z7472 u16 16) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z440,(R Z4800 u96 96),Z440,Z440⟩,⟨(R u93 Z1591 93),(R (R Z5604 u96 96) u117 117),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2596,Z6807,Z2596,Z2596⟩,⟨Z3756,(R Z7832 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z720 7),(R Z5092 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 Z1851 104),Z5766,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2839 63),(R (R Z6944 u16 16) u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4308 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1054 93),(R Z5264 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u108 Z2164 108),(R Z6234 u16 16),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3317,Z7272,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z309 7),Z4675,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5393 u90 90) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2388 126),Z6728,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3547,(R Z7566 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z493,Z4838,Z493,Z493⟩,⟨(R u65 Z1703 65),(R (R Z5639 u96 96) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2656,(R Z6839 u28 28),Z2656,Z2656⟩,Z3803⟩,⟨⟨(R Z806 u78 78),(R Z5132 u84 84),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1922 u117 117),Z5826,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2941 57),(R Z7043 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨Z88,Z4486,Z88,Z88⟩,⟨Z1103,Z5296,Z1103,Z1103⟩,⟨(R u107 Z2226 107),Z6354,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3372,Z7340,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4752 u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1381,Z5444,Z1381,Z1381⟩,⟨(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),Z6758,(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3618,(R Z7616 u116 116),Z3618,Z3618⟩⟩,⟨⟨Z548,Z4866,Z548,Z548⟩,⟨Z1751,Z5681,Z1751,Z1751⟩,⟨Z2680,Z6871,Z2680,Z2680⟩,Z3861⟩,⟨⟨(R u65 Z854 65),(R Z5165 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1963 104),(R Z5969 u16 16),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2965,Z7087,Z2965,Z2965⟩,(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4235,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z926,(R Z5202 u90 90),Z926,Z926⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6054,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨Z3071,(R Z7170 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z191 u84 84),Z4567,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u7 Z1148 7),(R (R Z5345 u90 90) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2284 108),(R Z6533 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3441,(R (R Z7445 u16 16) u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z389 1),Z4782,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5492,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u121 Z2547 121),(R Z6790 u16 16),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3677,(R Z7747 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z5073 u84 84) u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u107 Z1799 107),(R Z5728 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u62 Z2789 62),Z6906,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z3979 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4286 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z976,Z5247,Z976,Z976⟩,⟨(R u121 Z2119 121),Z6138,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3207 126),Z7216,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z270,(R Z4636 u117 117),Z270,Z270⟩,⟨(R u120 Z1212 120),(R Z5367 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2334,Z6650,Z2334,Z2334⟩,⟨Z3505,(R Z7499 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u14 Z453 14),Z4805,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5611 u96 96),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2611,Z6815,Z2611,Z2611⟩,Z3762⟩,⟨⟨(R u71 Z733 71),(R Z5100 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u108 Z1859 108),Z5772,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6953,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4027⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4364,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,Z5271,Z1077,Z1077⟩,⟨(R u108 Z2177 108),(R Z6302 u16 16),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3322,(R Z7281 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z316 7),Z4687,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1341,(R (R Z5399 u90 90) u117 117),Z1341,Z1341⟩,⟨(R u63 Z2404 63),(R Z6738 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3566,Z7581,Z3566,Z3566⟩⟩,⟨⟨(R Z519 u43 43),Z4843,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1723,(R (R Z5648 u96 96) u117 117),Z1723,Z1723⟩,⟨(R Z2660 u116 116),(R Z6845 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3809⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5138 u84 84),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1934,(R Z5839 u117 117),Z1934,Z1934⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7068 u16 16),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4140 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4494,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,Z5305,Z1114,Z1114⟩,⟨(R u107 Z2241 107),Z6374,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3382,(R Z7400 u16 16),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z333 71),(R Z4757 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1390,Z5449,Z1390,Z1390⟩,⟨(R u108 Z2487 108),Z6767,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3633,(R Z7632 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u108 Z579 108),Z4883,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1756,Z5688,Z1756,Z1756⟩,⟨(R Z2687 u56 56),(R Z6886 u16 16),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3866⟩,⟨⟨Z868,(R Z5172 u84 84),Z868,Z868⟩,⟨(R u7 Z1990 7),Z5978,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7100,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4247,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,Z5210,Z943,Z943⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6070,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u108 Z3107 108),(R Z7189 u16 16),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4572,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5350 u90 90) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2288 108),(R Z6546 u28 28),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3447,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z421 65),(R Z4788 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5504 u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2572,Z6795,Z2572,Z2572⟩,⟨Z3713,(R (R Z7766 u28 28) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R (R Z5080 u84 84) u90 90),(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨Z1818,Z5736,Z1818,Z1818⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6932 u16 16),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z3985 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4292 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z983,Z5253,Z983,Z983⟩,⟨(R u121 Z2126 121),(R Z6174 u16 16),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 Z3231 63),(R Z7228 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z294 u78 78),Z4654,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 Z1239 57),(R Z5374 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2344 u125 125),(R Z6710 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3521,(R Z7520 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z470,Z4811,Z470,Z470⟩,⟨(R u1 Z1672 1),(R Z5626 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,Z6821,Z2620,Z2620⟩,Z3778⟩,⟨⟨(R u71 Z742 71),(R (R Z5121 u84 84) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1893,(R Z5779 u117 117),Z1893,Z1893⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6994 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R Z4036 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4432 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,Z5285,Z1088,Z1088⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6314 u16 16),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3337,(R Z7294 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z320 71),(R Z4696 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1365 u28 28),(R Z5406 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2428 107),Z6745,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3572,(R Z7590 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z525,Z4849,Z525,Z525⟩,⟨Z1735,(R Z5659 u117 117),Z1735,Z1735⟩,⟨(R Z2664 u116 116),(R Z6854 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3825⟩,⟨⟨(R u1 Z823 1),(R (R Z5144 u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5848 u117 117),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u121 Z2953 121),(R Z7073 u16 16),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4506,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1126,(R Z5316 u90 90),Z1126,Z1126⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6398,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3388,(R Z7412 u16 16),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z340 7),(R Z4762 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1430,Z5458,Z1430,Z1430⟩,⟨(R u104 Z2495 104),Z6772,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3645,Z7672,Z3645,Z3645⟩⟩,⟨⟨Z584,Z4896,Z584,Z584⟩,⟨Z1760,(R Z5694 u117 117),Z1760,Z1760⟩,⟨Z2729,Z6890,Z2729,Z2729⟩,Z3875⟩,⟨⟨Z881,(R (R Z5179 u84 84) u117 117),Z881,Z881⟩,⟨(R u7 Z1996 7),Z5994,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7126 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4190 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4266 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),Z5220,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6094 u116 116),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7194 u16 16),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4583,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5356 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6574,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3455,(R Z7460 u16 16),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z428 65),(R Z4793 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u63 Z1562 63),(R (R Z5594 u96 96) u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2581,Z6803,Z2581,Z2581⟩,⟨Z3737,Z7820,Z3737,Z3737⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R (R (R Z5084 u84 84) u90 90) u117 117),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨Z1834,Z5745,Z1834,Z1834⟩,⟨(R u126 Z2816 126),(R (R Z6936 u16 16) u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z3998 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4299 u90 90) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1044 u29 29),Z5260,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6202,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7242,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z4666,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u121 Z1276 121),(R (R Z5378 u90 90) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2377 126),(R Z6716 u16 16),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3533,(R (R Z7529 u28 28) u116 116),Z3533,Z3533⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4831 u96 96),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u65 Z1695 65),(R Z5633 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2635,(R Z6827 u116 116),Z2635,Z2635⟩,Z3789⟩,⟨⟨(R u71 Z749 71),(R Z5127 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1902,(R Z5819 u117 117),Z1902,Z1902⟩,⟨(R u57 Z2935 57),Z7021,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4464 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1097 u30 30),Z5290,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6338 u16 16),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3353,(R Z7300 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z325 71),Z4704,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1373,(R Z5435 u96 96),Z1373,Z1373⟩,⟨(R Z2451 u127 127),Z6752,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3613,(R Z7596 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u107 Z535 107),Z4861,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1744,Z5666,Z1744,Z1744⟩,⟨Z2670,Z6863,Z2670,Z2670⟩,Z3854⟩,⟨⟨(R u65 Z847 65),(R Z5151 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1952 104),(R Z5864 u117 117),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2961 121),(R Z7079 u16 16),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨Z162,Z4535,Z162,Z162⟩,⟨(R u7 Z1132 7),(R Z5321 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6446,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3425,(R Z7422 u16 16),Z3425,Z3425⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4768 u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5467,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u104 Z2500 104),(R Z6780 u16 16),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3661,(R Z7716 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z589,(R (R Z5060 u84 84) u96 96),Z589,Z589⟩,⟨Z1764,(R Z5703 u117 117),Z1764,Z1764⟩,⟨(R Z2741 u61 61),Z6894,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3879⟩,⟨⟨Z909,(R (R Z5188 u84 84) u117 117),Z909,Z909⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6006,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7135 u28 28) u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4203 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4215,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z915 u90 90),(R Z5198 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2021 71),(R Z6041 u16 16),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7156 u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z188 u84 84),Z4562,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1143 7),(R (R Z5341 u90 90) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2281 108),(R Z6494 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3434,(R Z7437 u16 16),Z3434,Z3434⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4774,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u93 Z1481 93),(R Z5484 u117 117),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u121 Z2535 121),(R Z6785 u16 16),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3670,(R Z7741 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z599,(R Z5067 u84 84),Z599,Z599⟩,⟨(R Z1789 u43 43),Z5715,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u62 Z2777 62),(R Z6902 u16 16),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4275 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,(R Z5241 u96 96),Z971,Z971⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6118,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3204 126),(R Z7205 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u14 Z262 14),Z4631,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1193,(R Z5363 u90 90),Z1193,Z1193⟩,⟨Z2326,Z6626,Z2326,Z2326⟩,⟨Z3500,(R (R Z7488 u16 16) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u14 Z446 14),Z4801,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5606 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2607 u116 116),(R Z6808 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3758,(R Z7852 u116 116),Z3758,Z3758⟩⟩,⟨⟨(R u7 Z722 7),(R Z5096 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u108 Z1853 108),Z5768,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2848 u56 56),Z6947,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4012⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4318 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1060 93),Z5266,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2171,(R Z6254 u28 28),Z2171,Z2171⟩,⟨Z3318,Z7275,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z312 7),Z4676,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5395 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2391 126),Z6732,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3550,(R Z7568 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z514,Z4839,Z514,Z514⟩,⟨(R u65 Z1704 65),(R Z5641 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2657,(R Z6840 u28 28),Z2657,Z2657⟩,Z3805⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5133 u84 84),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R Z1923 u117 117),Z5830,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2945 57),(R Z7051 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4489,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R Z5299 u117 117),Z1105,Z1105⟩,⟨(R u107 Z2230 107),(R Z6362 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3373,(R (R Z7360 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z330 71),(R Z4753 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1384,Z5446,Z1384,Z1384⟩,⟨(R (R (R (R Z2479 u16 16) u40 40) u44 44) u64 64),Z6761,(R (R (R (R Z2479 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2479 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3619,Z7617,Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4877,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1752,(R Z5683 u117 117),Z1752,Z1752⟩,⟨Z2681,(R Z6883 u116 116),Z2681,Z2681⟩,Z3862⟩,⟨⟨(R u65 Z856 65),(R Z5166 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1966 104),(R Z5970 u16 16),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7093 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4236,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,(R (R Z5204 u90 90) u117 117),Z938,Z938⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6058,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7172 u116 116),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R Z192 u84 84),Z4568,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u7 Z1149 7),(R (R Z5346 u90 90) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2285 108),(R Z6534 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3443,(R (R Z7446 u16 16) u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z398 1),(R Z4784 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5495 u117 117),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u121 Z2548 121),(R (R Z6791 u16 16) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3707,(R (R Z7752 u28 28) u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u93 Z644 93),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u107 Z1805 107),Z5730,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u62 Z2790 62),(R Z6907 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z3980 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4288 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z977,Z5248,Z977,Z977⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6146,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3208 126),(R Z7217 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z285,Z4643,Z285,Z285⟩,⟨(R u120 Z1224 120),(R Z5368 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2336,Z6662,Z2336,Z2336⟩,⟨Z3506,Z7500,Z3506,Z3506⟩⟩,⟨⟨Z456,Z4806,Z456,Z456⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5612 u96 96),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u116 116),(R Z6816 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3763⟩,⟨⟨(R u71 Z736 71),(R (R Z5115 u84 84) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5774,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u120 Z2908 120),(R Z6961 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4422 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,Z5272,Z1079,Z1079⟩,⟨Z2180,(R Z6306 u16 16),Z2180,Z2180⟩,⟨Z3323,Z7282,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z317 7),Z4688,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,(R Z5401 u90 90),Z1358,Z1358⟩,⟨(R u63 Z2409 63),Z6740,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3568,(R Z7586 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z520,Z4844,Z520,Z520⟩,⟨Z1724,Z5653,Z1724,Z1724⟩,⟨(R Z2661 u116 116),(R (R Z6846 u28 28) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3817⟩,⟨⟨Z811,(R Z5141 u84 84),Z811,Z811⟩,⟨Z1943,Z5841,Z1943,Z1943⟩,⟨(R u121 Z2949 121),(R Z7069 u16 16),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4496,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1123,(R Z5308 u117 117),Z1123,Z1123⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6378,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3384,(R (R Z7401 u16 16) u28 28),Z3384,Z3384⟩⟩,⟨⟨Z334,(R Z4758 u84 84),Z334,Z334⟩,⟨Z1391,(R Z5450 u117 117),Z1391,Z1391⟩,⟨(R u104 Z2489 104),Z6768,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3635,(R Z7645 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z580,Z4887,Z580,Z580⟩,⟨Z1757,(R Z5689 u117 117),Z1757,Z1757⟩,⟨(R Z2691 u56 56),Z6887,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3868⟩,⟨⟨Z875,(R (R Z5174 u84 84) u117 117),Z875,Z875⟩,⟨(R u7 Z1992 7),Z5982,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7105 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4248,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z954,Z5212,Z954,Z954⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6074,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u108 Z3116 108),(R Z7190 u16 16),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4574 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5352 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2294 108),(R Z6558 u28 28),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3451,(R (R Z7452 u16 16) u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z422 65),(R Z4789 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5588 u96 96),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2573,(R Z6796 u28 28),Z2573,Z2573⟩,⟨Z3715,(R (R Z7768 u28 28) u116 116),Z3715,Z3715⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R (R Z5081 u84 84) u90 90),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨Z1821,(R Z5739 u117 117),Z1821,Z1821⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6933 u16 16),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R Z3986 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4295 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,(R Z5254 u117 117),Z986,Z986⟩,⟨(R u121 Z2128 121),Z6178,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7231,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),Z4655,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 Z1244 57),(R Z5375 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2345 u125 125),Z6713,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3524,(R Z7523 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z481,(R Z4826 u96 96),Z481,Z481⟩,⟨(R u65 Z1689 65),(R (R Z5628 u96 96) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z6822,Z2623,Z2623⟩,Z3780⟩,⟨⟨(R u71 Z745 71),(R (R Z5122 u84 84) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1894,Z5781,Z1894,Z1894⟩,⟨(R u120 (R u104 Z2920 104) 120),(R (R Z6999 u28 28) u116 116),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4448 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1089,Z5286,Z1089,Z1089⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6318 u16 16),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3341,(R Z7295 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z321 71),Z4701,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1369,(R Z5410 u90 90),Z1369,Z1369⟩,⟨(R u107 Z2434 107),(R Z6746 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3574,(R Z7591 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u107 Z526 107),Z4853,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1739,Z5661,Z1739,Z1739⟩,⟨Z2665,Z6856,Z2665,Z2665⟩,Z3830⟩,⟨⟨(R u65 Z840 65),(R Z5146 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1949 u46 46),(R Z5853 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2955 121),(R Z7074 u16 16),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨Z141,Z4508,Z141,Z141⟩,⟨Z1127,(R Z5317 u90 90),Z1127,Z1127⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6410 u28 28),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3390,(R (R Z7413 u16 16) u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z361 71),(R Z4763 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5462,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6773,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3647,(R Z7690 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u108 Z585 108),(R Z4899 u117 117),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1761,Z5696,Z1761,Z1761⟩,⟨Z2735,(R Z6891 u28 28),Z2735,Z2735⟩,Z3876⟩,⟨⟨Z882,(R Z5181 u84 84),Z882,Z882⟩,⟨(R u7 Z1997 7),Z5998,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),(R Z7128 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4267 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R Z5235 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2078 104),Z6098,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u126 Z3200 126),(R Z7195 u16 16),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4584,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5357 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6594 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3456,(R Z7461 u16 16),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z430 65),(R Z4794 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1563 63),(R Z5596 u96 96),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2582,(R Z6804 u116 116),Z2582,Z2582⟩,⟨Z3738,Z7822,Z3738,Z3738⟩⟩,⟨⟨Z705,(R (R Z5086 u84 84) u90 90),Z705,Z705⟩,⟨(R u104 Z1845 104),(R Z5748 u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 Z2818 126),(R Z6937 u16 16),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z3999 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4300 u90 90) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,Z5261,Z1046,Z1046⟩,⟨(R (R Z2159 u44 44) u46 46),Z6222,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7255 u28 28) u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4667,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),(R Z5380 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2380 126),(R Z6721 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3534,Z7546,Z3534,Z3534⟩⟩,⟨⟨(R Z490 u90 90),(R Z4832 u96 96),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u65 Z1698 65),(R (R Z5634 u96 96) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2651,(R Z6829 u28 28),Z2651,Z2651⟩,Z3793⟩,⟨⟨(R u71 Z751 71),(R Z5128 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1919,Z5821,Z1919,Z1919⟩,⟨(R u57 Z2936 57),Z7039,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4474,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1099,Z5292,Z1099,Z1099⟩,⟨(R u108 (R u107 Z2223 107) 108),(R (R Z6342 u16 16) u116 116),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3355,(R Z7301 u16 16),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z326 71),(R Z4715 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1375,(R Z5437 u96 96),Z1375,Z1375⟩,⟨Z2454,(R Z6754 u28 28),Z2454,Z2454⟩,⟨Z3614,Z7598,Z3614,Z3614⟩⟩,⟨⟨(R u107 Z538 107),Z4862,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1746,Z5667,Z1746,Z1746⟩,⟨Z2674,Z6866,Z2674,Z2674⟩,Z3858⟩,⟨⟨(R u65 Z849 65),(R Z5152 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1954 104),Z5954,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2962 121),(R (R Z7080 u16 16) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨Z163,(R Z4539 u117 117),Z163,Z163⟩,⟨(R u7 Z1135 7),(R Z5322 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6462,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3427,(R Z7427 u16 16),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z365 71),Z4769,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5468,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2507,(R Z6781 u16 16),Z2507,Z2507⟩,⟨Z3663,Z7717,Z3663,Z3663⟩⟩,⟨⟨(R u108 Z590 108),(R Z5061 u84 84),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1765,Z5710,Z1765,Z1765⟩,⟨(R Z2743 u61 61),Z6895,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3880⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5193 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6018,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z3033 57),(R Z7136 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4231,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5200 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),(R Z6042 u16 16),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),Z7160,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z189,Z4564,Z189,Z189⟩,⟨(R u7 Z1145 7),(R (R Z5342 u90 90) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2282 108),Z6506,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3437,(R (R Z7442 u16 16) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4776,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u93 Z1487 93),Z5486,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2541 121),(R Z6786 u16 16),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3672,(R Z7745 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z5069 u84 84) u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1790 u43 43),Z5725,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u62 Z2780 62),Z6903,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4276 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,(R (R Z5243 u96 96) u117 117),Z973,Z973⟩,⟨(R u121 Z2115 121),(R Z6130 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3205 126),Z7208,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u14 Z265 14),Z4632,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1205 u56 56),(R Z5365 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2330,Z6630,Z2330,Z2330⟩,⟨Z3501,Z7490,Z3501,Z3501⟩⟩,⟨⟨(R u14 Z447 14),Z4802,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5609 u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2608 u116 116),Z6811,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3759⟩,⟨⟨(R u7 Z723 7),(R Z5097 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5769,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u120 Z2857 120),Z6948,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4020⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4319 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1072 u117 117),Z5269,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u108 Z2173 108),(R Z6294 u16 16),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3319,Z7277,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z314 7),(R Z4679 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1312 u28 28),(R Z5397 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2396 u78 78),(R Z6733 u16 16),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3563,(R Z7576 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R Z515 u43 43),Z4841,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1706,(R (R Z5643 u96 96) u117 117),Z1706,Z1706⟩,⟨Z2658,(R Z6841 u28 28),Z2658,Z2658⟩,Z3806⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5134 u84 84) u117 117),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1924,(R Z5833 u117 117),Z1924,Z1924⟩,⟨(R u57 Z2946 57),(R Z7053 u16 16),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4138 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4490,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,Z5301,Z1108,Z1108⟩,⟨(R u107 Z2232 107),Z6366,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3375,Z7367,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4755 u84 84) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1388,Z5447,Z1388,Z1388⟩,⟨(R (R (R (R (R Z2480 u16 16) u40 40) u44 44) u46 46) u64 64),(R Z6764 u16 16),(R (R (R (R (R Z2480 u16 16) u40 40) u44 44) u46 46) u64 64),(R (R (R (R (R Z2480 u16 16) u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3620,(R Z7630 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z4879 u117 117),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1754,Z5685,Z1754,Z1754⟩,⟨Z2682,Z6884,Z2682,Z2682⟩,Z3863⟩,⟨⟨Z859,(R (R Z5168 u84 84) u117 117),Z859,Z859⟩,⟨Z1975,Z5974,Z1975,Z1975⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7096,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4239 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,(R Z5206 u90 90),Z940,Z940⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6062 u28 28),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7179,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z194,Z4570,Z194,Z194⟩,⟨(R u71 Z1158 71),(R (R Z5347 u90 90) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2286 108),(R Z6538 u28 28),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3445,(R (R Z7447 u16 16) u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4786 u90 90) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5497,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2556 u117 117),(R Z6792 u16 16),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3708,(R Z7753 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z5076 u84 84) u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u107 Z1808 107),Z5732,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u62 Z2792 62),Z6910,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3983⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4290 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,Z5251,Z980,Z980⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6158,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3209 126),Z7226,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z289,Z4644,Z289,Z289⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5369 u90 90) u117 117),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2339,(R Z6666 u116 116),Z2339,Z2339⟩,⟨Z3517,(R Z7512 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u14 Z458 14),Z4807,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u1 Z1663 1),(R (R Z5613 u96 96) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6817,Z2613,Z2613⟩,Z3764⟩,⟨⟨(R u71 Z739 71),(R (R Z5117 u84 84) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1871,(R Z5775 u117 117),Z1871,Z1871⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z6972 u28 28),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4423 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,(R Z5273 u117 117),Z1082,Z1082⟩,⟨Z2187,(R (R Z6309 u16 16) u28 28),Z2187,Z2187⟩,⟨Z3326,(R Z7292 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z318 71),(R Z4694 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1363 u28 28),(R Z5403 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u63 Z2411 63),Z6741,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3569,(R Z7588 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z522,(R Z4845 u117 117),Z522,Z522⟩,⟨Z1726,Z5657,Z1726,Z1726⟩,⟨(R Z2662 u116 116),Z6850,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3823⟩,⟨⟨(R u1 Z814 1),(R Z5142 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5843 u117 117),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u121 Z2951 121),(R Z7070 u16 16),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4498 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1124,(R (R Z5314 u90 90) u96 96),Z1124,Z1124⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6390,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3385,(R Z7404 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z335 7),(R Z4760 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1392,Z5452,Z1392,Z1392⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6769 u28 28),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3642,(R (R Z7650 u28 28) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u108 Z581 108),(R Z4890 u117 117),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1758,Z5691,Z1758,Z1758⟩,⟨(R Z2692 u56 56),Z6888,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3873⟩,⟨⟨Z877,(R Z5176 u84 84),Z877,Z877⟩,⟨(R u7 Z1993 7),Z5986,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7115,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4263 u90 90) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,Z5216,Z958,Z958⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6078,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R Z3119 u116 116),(R Z7191 u16 16),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4575 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5353 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,(R (R Z6562 u28 28) u116 116),Z2295,Z2295⟩,⟨Z3452,(R Z7454 u16 16),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z424 65),(R Z4791 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R Z5592 u96 96),Z1553,Z1553⟩,⟨Z2576,Z6799,Z2576,Z2576⟩,⟨Z3733,(R Z7780 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R Z5082 u84 84) u90 90),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨Z1822,Z5741,Z1822,Z1822⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6934 u16 16),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z3988 u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4296 u90 90),Z35,Z35⟩,⟨Z989,Z5256,Z989,Z989⟩,⟨Z2136,(R Z6194 u28 28),Z2136,Z2136⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7232,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z296,(R Z4658 u117 117),Z296,Z296⟩,⟨(R u57 Z1245 57),(R Z5376 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2346 u125 125),Z6714,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3527,(R Z7524 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4828 u96 96),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u65 Z1692 65),(R Z5630 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z6823,Z2632,Z2632⟩,Z3782⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5123 u84 84) u96 96) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1897,(R Z5784 u117 117),Z1897,Z1897⟩,⟨(R u120 (R u104 Z2924 104) 120),Z7016,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4450 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1092,Z5287,Z1092,Z1092⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6322 u16 16),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3351,(R (R Z7297 u16 16) u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z322 71),Z4702,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1370,(R (R Z5413 u90 90) u117 117),Z1370,Z1370⟩,⟨(R u107 Z2438 107),Z6748,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3575,(R Z7594 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u107 Z529 107),Z4857,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1741,Z5664,Z1741,Z1741⟩,⟨Z2668,Z6857,Z2668,Z2668⟩,Z3833⟩,⟨⟨(R u65 Z843 65),(R Z5149 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5855,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u121 Z2956 121),(R Z7075 u16 16),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4152 u84 84)⟩⟩,⟨⟨⟨Z158,Z4524,Z158,Z158⟩,⟨Z1128,(R Z5319 u90 90),Z1128,Z1128⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6422,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3422,(R Z7416 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4764 u84 84) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5465,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6776,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3649,(R (R Z7695 u28 28) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z5057 u84 84) u90 90),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1762,(R Z5698 u117 117),Z1762,Z1762⟩,⟨Z2738,Z6892,Z2738,Z2738⟩,Z3877⟩,⟨⟨Z885,(R (R Z5183 u84 84) u117 117),Z885,Z885⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6001,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z3022 57),(R Z7130 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4271 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R Z5237 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2083,Z6102,Z2083,Z2083⟩,⟨(R u126 Z3201 126),(R (R Z7200 u16 16) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4623,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5358 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6602,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3458,(R (R Z7466 u16 16) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4795 u90 90) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1574 u29 29),(R Z5598 u96 96),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2584,Z6805,Z2584,Z2584⟩,⟨Z3739,(R Z7830 u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5089 u84 84) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u108 Z1846 108),Z5762,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2825,(R Z6939 u16 16),Z2825,Z2825⟩,Z4004⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4306 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1049 u29 29),Z5262,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2161 u46 46),(R Z6226 u116 116),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3302 126),Z7262,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4668,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5390 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 Z2382 126),Z6724,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3545,(R Z7550 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4834 u96 96) u117 117),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1700 65),(R Z5636 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2652,Z6832,Z2652,Z2652⟩,Z3800⟩,⟨⟨Z791,(R Z5130 u84 84),Z791,Z791⟩,⟨(R Z1920 u117 117),Z5823,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2939 57),Z7041,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4475,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1101 u30 30),Z5293,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6346 u16 16),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3357,(R (R Z7305 u16 16) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z327 71),(R Z4716 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1376,(R (R Z5439 u96 96) u117 117),Z1376,Z1376⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z6755,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3615,(R Z7603 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z540,Z4863,Z540,Z540⟩,⟨Z1749,(R Z5668 u117 117),Z1749,Z1749⟩,⟨Z2675,(R Z6867 u116 116),Z2675,Z2675⟩,Z3859⟩,⟨⟨(R u65 Z851 65),(R (R Z5153 u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1957,Z5958,Z1957,Z1957⟩,⟨(R u121 Z2963 121),(R Z7081 u16 16),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨Z164,Z4547,Z164,Z164⟩,⟨(R u7 Z1137 7),(R (R Z5323 u90 90) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6466,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3428,(R Z7428 u16 16),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z366 71),(R Z4771 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5469 u117 117),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2509 57),(R Z6782 u16 16),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3665,(R Z7733 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u108 Z591 108),(R Z5062 u84 84),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1768,Z5711,Z1768,Z1768⟩,⟨(R Z2744 u61 61),Z6898,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3881⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5195 u90 90) u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R Z6022 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),Z7145,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4232,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R Z5201 u90 90),Z917,Z917⟩,⟨(R u71 Z2023 71),Z6046,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7161 u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z190 u84 84),Z4566,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1146 7),(R (R Z5344 u90 90) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2283 108),(R Z6526 u116 116),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3439,(R (R Z7444 u16 16) u28 28),Z3439,Z3439⟩⟩,⟨⟨Z387,Z4778,Z387,Z387⟩,⟨(R u93 Z1490 93),Z5488,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 Z2542 121),(R Z6787 u16 16),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3675,(R (R Z7746 u28 28) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u93 Z637 93),(R Z5071 u84 84),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1791 u43 43),Z5726,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u62 Z2781 62),Z6905,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4284 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z974,(R Z5245 u96 96),Z974,Z974⟩,⟨(R u121 Z2117 121),Z6134,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3206 126),Z7209,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4635 u117 117),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1207 u56 56),(R Z5366 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2332,(R Z6646 u116 116),Z2332,Z2332⟩,⟨Z3503,(R Z7491 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u14 Z452 14),Z4803,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5610 u96 96),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2610 u116 116),Z6812,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3760⟩,⟨⟨(R u7 Z725 7),(R (R Z5098 u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 Z1857 104),(R Z5770 u117 117),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u120 Z2858 120),(R Z6949 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4022⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4322,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,Z5270,Z1076,Z1076⟩,⟨(R u108 Z2175 108),(R Z6298 u16 16),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3321,Z7280,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z315 7),(R Z4680 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5398 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2401,Z6735,Z2401,Z2401⟩,⟨Z3564,(R Z7578 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z518 u43 43),Z4842,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1712,(R Z5645 u96 96),Z1712,Z1712⟩,⟨Z2659,(R Z6842 u28 28),Z2659,Z2659⟩,Z3808⟩,⟨⟨(R Z809 u96 96),(R Z5136 u84 84),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1931,Z5838,Z1931,Z1931⟩,⟨(R u57 Z2947 57),Z7062,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4139 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4491,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1113,(R Z5303 u117 117),Z1113,Z1113⟩,⟨(R u107 Z2233 107),Z6370,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3380,(R Z7398 u16 16),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z332 71),(R Z4756 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1389,Z5448,Z1389,Z1389⟩,⟨(R u108 (R u104 Z2485 104) 108),Z6766,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3632,Z7631,Z3632,Z3632⟩⟩,⟨⟨Z578,Z4881,Z578,Z578⟩,⟨Z1755,Z5687,Z1755,Z1755⟩,⟨Z2686,Z6885,Z2686,Z2686⟩,Z3864⟩,⟨⟨Z864,(R Z5170 u84 84),Z864,Z864⟩,⟨Z1977,Z5977,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4181 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4240 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z942,(R Z5209 u96 96),Z942,Z942⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6066,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7185,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4571,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5348 u90 90) u96 96) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2287 108),(R Z6542 u28 28),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3446,(R (R Z7450 u16 16) u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z418 65),(R Z4787 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5501,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2560,Z6793,Z2560,Z2560⟩,⟨Z3710,(R (R Z7757 u28 28) u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z5078 u84 84) u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1814,(R Z5734 u117 117),Z1814,Z1814⟩,⟨(R Z2795 u56 56),Z6911,(R Z2795 u56 56),(R Z2795 u56 56)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4291 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z5252,Z982,Z982⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6166,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7227,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z292,Z4650,Z292,Z292⟩,⟨Z1235,(R Z5371 u90 90),Z1235,Z1235⟩,⟨(R Z2342 u125 125),Z6670,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3519,Z7516,Z3519,Z3519⟩⟩,⟨⟨(R u14 Z459 14),(R Z4809 u117 117),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u1 Z1666 1),(R Z5615 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,(R Z6819 u28 28),Z2619,Z2619⟩,Z3776⟩,⟨⟨(R u71 Z740 71),(R (R Z5119 u84 84) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1879,Z5777,Z1879,Z1879⟩,⟨(R u120 Z2913 120),Z6979,(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R Z4035 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4431 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1086,Z5275,Z1086,Z1086⟩,⟨(R u108 (R u107 Z2216 107) 108),(R (R Z6310 u16 16) u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3333,(R Z7293 u16 16),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z319 71),(R Z4695 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1364 u28 28),(R (R Z5404 u90 90) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 Z2417 63),Z6742,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3570,(R Z7589 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u107 Z523 107),Z4847,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1729,Z5658,Z1729,Z1729⟩,⟨(R Z2663 u116 116),Z6853,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3824⟩,⟨⟨(R u1 Z817 1),(R Z5143 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1946 u40 40) u46 46),Z5845,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u121 Z2952 121),(R (R Z7072 u16 16) u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4499 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1125,(R Z5315 u90 90),Z1125,Z1125⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6394 u116 116),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3386,(R (R Z7409 u16 16) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z337 7),(R Z4761 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1393,Z5454,Z1393,Z1393⟩,⟨(R u108 Z2493 108),Z6770,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3644,Z7667,Z3644,Z3644⟩⟩,⟨⟨(R u108 Z582 108),Z4892,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1759,Z5693,Z1759,Z1759⟩,⟨Z2722,Z6889,Z2722,Z2722⟩,Z3874⟩,⟨⟨Z879,(R Z5178 u84 84),Z879,Z879⟩,⟨(R u7 Z1995 7),(R Z5990 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7116 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4189 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4264 u90 90) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,(R Z5218 u117 117),Z961,Z961⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6090,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u62 Z3188 62),(R (R Z7192 u16 16) u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4576 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5355 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2310,Z6570,Z2310,Z2310⟩,⟨Z3454,(R (R Z7459 u16 16) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z427 65),(R Z4792 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u63 Z1560 63),(R Z5593 u96 96),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2579,Z6800,Z2579,Z2579⟩,⟨Z3735,Z7802,Z3735,Z3735⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R Z5083 u84 84) u90 90),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1828,(R Z5743 u117 117),Z1828,Z1828⟩,⟨(R u126 Z2815 126),(R Z6935 u16 16),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4298 u90 90) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,Z5258,Z1023,Z1023⟩,⟨Z2145,Z6198,Z2145,Z2145⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7241,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4659 u117 117),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5377 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2347 u125 125),Z6715,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3531,(R Z7525 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z488 u78 78),(R Z4830 u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u65 Z1694 65),(R Z5632 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,Z6826,Z2634,Z2634⟩,Z3786⟩,⟨⟨(R u71 Z748 71),(R (R Z5125 u84 84) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1899,Z5817,Z1899,Z1899⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z7020 u116 116),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4462 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,(R Z5288 u117 117),Z1095,Z1095⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6326 u16 16),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3352,(R Z7298 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z324 71),Z4703,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1372,(R Z5433 u96 96),Z1372,Z1372⟩,⟨(R u107 Z2440 107),(R Z6749 u16 16),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3611,(R (R Z7595 u28 28) u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u107 Z532 107),Z4860,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1743,Z5665,Z1743,Z1743⟩,⟨Z2669,Z6862,Z2669,Z2669⟩,Z3837⟩,⟨⟨(R u65 Z845 65),(R Z5150 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1951 104),(R Z5858 u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2957 121),(R Z7076 u16 16),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨Z161,Z4531,Z161,Z161⟩,⟨Z1129,(R Z5320 u90 90),Z1129,Z1129⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6442 u116 116),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3424,(R (R Z7421 u16 16) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z363 71),(R Z4766 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5466,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u108 Z2499 108),(R Z6779 u16 16),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3651,Z7712,Z3651,Z3651⟩⟩,⟨⟨(R u108 Z588 108),(R Z5058 u84 84),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1763,Z5700,Z1763,Z1763⟩,⟨(R Z2740 u61 61),Z6893,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3878⟩,⟨⟨Z897,(R Z5185 u84 84),Z897,Z897⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6002,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7134 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4272 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z968 u84 84),(R Z5239 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2089 57),Z6106,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3202 126),Z7203,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z247,Z4627,Z247,Z247⟩,⟨(R u71 Z1175 71),(R (R Z5359 u90 90) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6618,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3491,(R Z7468 u16 16),Z3491,Z3491⟩⟩,⟨⟨Z436,(R Z4797 u90 90),Z436,Z436⟩,⟨(R u93 Z1590 93),(R Z5602 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2585,Z6806,Z2585,Z2585⟩,⟨Z3741,Z7831,Z3741,Z3741⟩⟩,⟨⟨(R u7 Z719 7),(R Z5090 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5764 u117 117),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u63 Z2836 63),(R Z6940 u16 16),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4008⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4307 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1051 93),Z5263,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6230,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7266,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4674,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5391 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u126 Z2386 126),Z6725,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3546,Z7551,Z3546,Z3546⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4836 u96 96),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u65 Z1701 65),(R Z5638 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2655,(R Z6837 u116 116),Z2655,Z2655⟩,Z3801⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5131 u84 84),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1921 u117 117),(R Z5824 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2940 57),Z7042,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨Z87,Z4484,Z87,Z87⟩,⟨(R Z1102 u30 30),(R Z5294 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6350,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3359,(R Z7322 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z328 71),(R Z4751 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1378,(R Z5441 u96 96),Z1378,Z1378⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6756,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3616,Z7615,Z3616,Z3616⟩⟩,⟨⟨Z546,(R Z4864 u117 117),Z546,Z546⟩,⟨Z1750,Z5670,Z1750,Z1750⟩,⟨Z2676,Z6868,Z2676,Z2676⟩,Z3860⟩,⟨⟨(R u65 Z853 65),(R Z5155 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1961 104),Z5962,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7084,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨Z165,Z4548,Z165,Z165⟩,⟨(R u7 Z1139 7),(R Z5325 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2279 108),Z6470,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3430,(R (R Z7432 u16 16) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4772,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u93 Z1476 93),Z5471,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u57 Z2512 57),(R (R Z6783 u16 16) u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3666,(R Z7734 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u108 Z592 108),(R Z5063 u84 84),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R Z1787 u43 43),Z5712,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2745 u61 61),(R Z6899 u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3882⟩,⟨⟨(R Z913 u84 84),(R Z5196 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2018 71),Z6026,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7150 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30860 ok30860)
