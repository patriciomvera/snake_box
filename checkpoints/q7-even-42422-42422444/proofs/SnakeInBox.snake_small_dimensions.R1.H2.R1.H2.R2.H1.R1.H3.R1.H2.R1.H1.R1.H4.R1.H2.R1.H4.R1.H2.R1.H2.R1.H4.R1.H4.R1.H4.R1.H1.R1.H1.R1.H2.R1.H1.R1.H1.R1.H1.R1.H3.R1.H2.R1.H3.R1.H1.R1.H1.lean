import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s36657 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 85770967138332) (lf 7305631313796454940698) (lf 548869)) (node (lf 90068884478223274941366282) (lf 8855301941074556616748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 117654858416212) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 972854491231649800) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552868493) (lf 12886007872) (lf 12348686372) (lf 112711552868493)) (node (lf 132504104607917) (lf 100062672142390) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107586579) (lf 16107044970) (lf 6107586579) (lf 6107586579)) (node (lf 8121147447) (lf 972868784883023880) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972877333) (lf 131950455947370) (lf 972885284000301124) (lf 5972877333)) (node (lf 35738356244527) (lf 12885426234) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232909840411) (lf 16844619798) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490073) (lf 76968230043660) (lf 3490073) (lf 3490073))) (node (node (lf 14966841503) (lf 112160655638556) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342661) (lf 1026926275271098432) (lf 112713432342661) (lf 112713432342661)) (node (lf 6913024035) (lf 138001058709546) (lf 6913024035) (lf 6913024035)) (node (lf 3408215) (lf 828755799856988180) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335431) (lf 819749699241558060) (lf 972865486348124192) (lf 1335431)) (node (lf 90673421238059478307602444) (lf 8855355984270085161004) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 1080989262411497556) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192058031) (lf 84664140349448) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433739) (lf 1026932874287022156) (lf 828759099599880230) (lf 1433739)) (node (lf 12416606357) (lf 900819989085880374) (lf 12416606357) (lf 12416606357)) (node (lf 52232641470487) (lf 137999044263944) (lf 52232641470487) (lf 52232641470487)) (node (lf 1007725) (lf 972874282441244680) (lf 1007725) (lf 1007725))) (node (node (lf 50031738707987) (lf 774704903452196892) (lf 8191246189211708604484) (lf 50031738707987)) (node (lf 1441187619047702576) (lf 7114227770) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305037) (lf 1130494776270176282) (lf 15101305037) (lf 15101305037)) (node (lf 3522857) (lf 828750301761896460) (lf 3522857) (lf 3522857))) (node (node (lf 106113677893777) (lf 8412724189696705167388) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217821735768159698950) (lf 109958277005384) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676933) (lf 138000521101360) (lf 15906676933) (lf 15906676933)) (node (lf 3391845) (lf 792721498568917014) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630683653) (lf 94567328989228) (lf 1071957877122252832) (lf 4630683653)) (node (lf 7449468971) (lf 1008900880974168108) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 1035945570093285462) (lf 6375989319) (lf 6375989319)) (node (lf 16175194289) (lf 101165404733448) (lf 16175194289) (lf 16175194289))) (node (node (lf 5435957257) (lf 1138772) (lf 7969885243834116915238) (lf 5435957257)) (node (lf 105015777091763) (lf 12214501430) (lf 105015777091763) (lf 105015777091763)) (node (lf 1108007568553951430) (lf 1130484879725854732) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248821441) (lf 107757508788232) (lf 17248821441) (lf 17248821441))) (node (node (lf 85837127663781805736280084) (lf 864776894657544220) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1597507) (lf 125351439925306) (lf 1597507) (lf 1597507)) (node (lf 1008928926440472734) (lf 1130500274231050272) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3350935) (lf 909828289194442764) (lf 3350935) (lf 3350935))) (node (node (lf 12013854883) (lf 7084369473998944649260) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964805) (lf 1080973869785677896) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 1130525565012131902) (lf 15503777959) (lf 15503777959)) (node (lf 3408241) (lf 792726996127137814) (lf 3408241) (lf 3408241)))) (node (node (node (lf 106507) (lf 1080963975187660854) (lf 972868784883023908) (lf 106507)) (node (lf 4362477615) (lf 1035922479409578028) (lf 4362477615) (lf 4362477615)) (node (lf 62128917192781) (lf 983130) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023651) (lf 96760244764680) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 1026943869671735392) (lf 7305766433879904206896) (lf 12013756563)) (node (lf 33539064422427) (lf 126456051843126) (lf 33539064422427) (lf 33539064422427)) (node (lf 5973385289) (lf 137998641578004) (lf 5973385289) (lf 5973385289)) (node (lf 3178765) (lf 5682263784414951669772) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 864776897476165660) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 963875879145603136) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345490649) (lf 138002265882660) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162443) (lf 6272586620770541846548) (lf 3162443) (lf 3162443))) (node (node (lf 1035923583015338118) (lf 963864884029112364) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118760746303684) (lf 8486529206778466173004) (lf 118760746303684) (lf 118760746303684)) (node (lf 61030076801099) (lf 138003608223824) (lf 61030076801099) (lf 61030076801099)) (node (lf 3187075) (lf 891820483057057814) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548875) (lf 918820095219302428) (lf 828753601236353050) (lf 548875)) (node (lf 783720904639398026) (lf 7896107278036934131756) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 51132458688525) (lf 123151745499220) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906676941) (lf 81366276538376) (lf 15906676941) (lf 15906676941))) (node (node (lf 6346382602072256233604) (lf 1008916276754251848) (lf 891820483057057828) (lf 6346382602072256233604)) (node (lf 1080969475564880044) (lf 7527136373262611120182) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 117661905731730) (lf 137999045009434) (lf 117661905731730) (lf 117661905731730)) (node (lf 16577781975) (lf 101166478606344) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214764553) (lf 1138794) (lf 972888582535184458) (lf 2214764553)) (node (lf 11732417495893935505438) (lf 109958276907066) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 104576584816600607743361050) (lf 16845832214) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277083) (lf 882782497342144524) (lf 3277083) (lf 3277083))) (node (node (lf 6509830175) (lf 85769021194268) (lf 6509830175) (lf 6509830175)) (node (lf 918844288368394372) (lf 12885770304) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15369789635) (lf 1130514568553513002) (lf 15369789635) (lf 15369789635)) (node (lf 3440987) (lf 7305793440084505690132) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597579) (lf 864785690750451723) (lf 7305658338692754096160) (lf 1597579)) (node (lf 96768634470540) (lf 94564040474668) (lf 96768634470540) (lf 96768634470540)) (node (lf 1062962225558880396) (lf 15435874388) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131957436039342) (lf 96760244649992) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1695879) (lf 1080976070084001868) (lf 855785095410728998) (lf 1695879)) (node (lf 1507476) (lf 8265060179407863906358) (lf 1507476) (lf 1507476)) (node (lf 103367511432038939215151126) (lf 138000118136840) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 892989) (lf 108863999754248) (lf 892989) (lf 892989))) (node (node (lf 85232590957989897410068490) (lf 8855211860285916020764) (lf 999907975236288582) (lf 85232590957989897410068490)) (node (lf 106115691389105) (lf 14362001466) (lf 106115691389105) (lf 106115691389105)) (node (lf 1826911) (lf 138001058578458) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 7969714092754625363980) (lf 3309867) (lf 3309867))) (node (node (lf 864779649745649808) (lf 8855464061865049227292) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 127007486189767) (lf 8265105225299742343240) (lf 127007486189767) (lf 127007486189767)) (node (lf 65428391780423) (lf 104465953628222) (lf 65428391780423) (lf 65428391780423)) (node (lf 3539301) (lf 999887084514967574) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221666949) (lf 11543863340) (lf 8781532972581023940640) (lf 13221666949)) (node (lf 11879702699) (lf 94566053789740) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 131955757547606) (lf 14966972619) (lf 14966972619)) (node (lf 1153054011731837104) (lf 972862187813158920) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10805715085) (lf 1026938371845161046) (lf 7969786166841337839658) (lf 10805715085)) (node (lf 135802102669479) (lf 1026920777310224438) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 137998104821772) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195139) (lf 108857020432392) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682651) (lf 85767947239452) (lf 121506840682651) (lf 121506840682651)) (node (lf 6644342851) (lf 126450951569466) (lf 6644342851) (lf 6644342851)) (node (lf 122609909481630) (lf 1130514567882424352) (lf 122609909481630) (lf 122609909481630)) (node (lf 3522881) (lf 7453367388276404027404) (lf 3522881) (lf 3522881))) (node (node (lf 1017911383730471075) (lf 819749696221659180) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 48933166964745) (lf 1008918473160163404) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870067985174806694) (lf 1130522266879852612) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506545) (lf 101166881308694) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1155211) (lf 12214951990) (lf 93463857414180) (lf 1155211)) (node (lf 3288702993) (lf 11543593004) (lf 3288702993) (lf 3288702993)) (node (lf 62128917192721) (lf 1080987063388291168) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056403) (lf 108856349065224) (lf 2056403) (lf 2056403))) (node (node (lf 5704491029) (lf 15033491552) (lf 7969876242132420296752) (lf 5704491029)) (node (lf 32439015923739) (lf 131953610063926) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120967257) (lf 1130496974890811412) (lf 8120967257) (lf 8120967257)) (node (lf 3326221) (lf 6272559594774731063308) (lf 3326221) (lf 3326221))) (node (node (lf 6375612447) (lf 7527172387765978988572) (lf 6375612447) (lf 6375612447)) (node (lf 46734412161093) (lf 105560230494272) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345441441) (lf 1130496976098770982) (lf 141302345441441) (lf 141302345441441)) (node (lf 3457357) (lf 6125039689778361270292) (lf 3457357) (lf 3457357))) (node (node (lf 3288653861) (lf 94565114003500) (lf 3288653861) (lf 3288653861)) (node (lf 58829979607107) (lf 125358016593996) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288176133265261609002) (lf 666609712007053320) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3416479) (lf 108857020432406) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026906486276390940) (lf 7453250302382673575962) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 8855337969871575646252) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 737364) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 855765297221763080) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980775231620) (lf 109960223457352) (lf 972886377069330468) (lf 7527046286980775231620)) (node (lf 1080969475564863632) (lf 8412580088802280210486) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 102762974708232082422267924) (lf 138000521404464) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1693419988264583256) (lf 972870983906312200) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1261056276323024916) (lf 1106040) (lf 1071975470918910040) (lf 1261056276323024916)) (node (lf 105565935550638) (lf 1035940071326974010) (lf 105565935550638) (lf 105565935550638)) (node (lf 6241869901) (lf 138002265882646) (lf 6241869901) (lf 6241869901)) (node (lf 3522845) (lf 6125012663782550487052) (lf 3522845) (lf 3522845))) (node (node (lf 4362346513) (lf 963856089278496796) (lf 4362346513) (lf 4362346513)) (node (lf 1026932878649892996) (lf 918844280784126024) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1035953273856082082) (lf 1130534359763107882) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277151) (lf 972858889278717972) (lf 3277151) (lf 3277151)))) (node (node (node (lf 7158066364012550996100) (lf 94567060373548) (lf 8781415878990712094752) (lf 7158066364012550996100)) (node (lf 129754184654988) (lf 94565114216492) (lf 129754184654988) (lf 129754184654988)) (node (lf 1695823) (lf 16107044948) (lf 1695823) (lf 1695823)) (node (lf 62129856946257) (lf 5368889352) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7600842271574581133446) (lf 9328869460) (lf 101166210482214) (lf 7600842271574581133446)) (node (lf 30239992635415) (lf 963870381587464246) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653084887) (lf 138001863180296) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056429) (lf 122058139484168) (lf 2056429) (lf 2056429))) (node (node (lf 86871821664394) (lf 7379517370382741323804) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115288670369) (lf 7114276922) (lf 106115288670369) (lf 106115288670369)) (node (lf 52232909938767) (lf 1130514567479771162) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522861) (lf 828753600296828940) (lf 3522861) (lf 3522861))) (node (node (lf 1008911880453062800) (lf 126454307012636) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 127008023109831) (lf 13422510152) (lf 127008023109831) (lf 127008023109831)) (node (lf 13208400238163494748198) (lf 16845832272) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457383) (lf 12348325910) (lf 3457383) (lf 3457383)))) (node (node (node (lf 188423) (lf 918834388870463542) (lf 972865486348484640) (lf 188423)) (node (lf 11745452199) (lf 1008900881645305900) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 15033172058) (lf 16040845519) (lf 16040845519)) (node (lf 974899) (lf 101165807435784) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 14362001419) (lf 972878685991010346) (lf 1543675923)) (node (lf 1107989974287311026) (lf 8486511180285328752694) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 6510288983) (lf 138001058463756) (lf 6510288983) (lf 6510288983)) (node (lf 3285391) (lf 111056043720712) (lf 3285391) (lf 3285391))) (node (node (lf 121506840682645) (lf 1080949679992553500) (lf 121506840682645) (lf 121506840682645)) (node (lf 13356277955) (lf 16107044922) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 1130534359092019232) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227973) (lf 81366276554772) (lf 3227973) (lf 3227973))) (node (node (lf 1368103) (lf 819749697295401004) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 13690896460) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175112393) (lf 138001997496390) (lf 16175112393) (lf 16175112393)) (node (lf 3252619) (lf 107764488110102) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155085) (lf 9060565050) (lf 891809487940616228) (lf 1155085)) (node (lf 7583834161) (lf 864791188308705334) (lf 7583834161) (lf 7583834161)) (node (lf 101553901350691461298487312) (lf 125352379498596) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1728691) (lf 122052099211272) (lf 1728691) (lf 1728691))) (node (node (lf 85771907383428) (lf 15301640199) (lf 972874282441506864) (lf 85771907383428)) (node (lf 4362575931) (lf 105558753935418) (lf 4362575931) (lf 4362575931)) (node (lf 15034163414) (lf 1130511268542185492) (lf 15034163414) (lf 15034163414)) (node (lf 3260687) (lf 7231790286609372577804) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 900805695434719260) (lf 4228112407) (lf 4228112407)) (node (lf 55530505150469) (lf 8486466149786613104704) (lf 55530505150469) (lf 55530505150469)) (node (lf 1153045214564941984) (lf 1130511269750145062) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3342673) (lf 7305631310497920057364) (lf 3342673) (lf 3342673))) (node (node (lf 162730942447652) (lf 7379562415175108132908) (lf 162730942447652) (lf 162730942447652)) (node (lf 99740291233317385788735498) (lf 1080976068272013388) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742821) (lf 747674506507681800) (lf 7315742821) (lf 7315742821)) (node (lf 3539325) (lf 118753162035222) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335429) (lf 1080949681804935196) (lf 747685501624156192) (lf 1335429)) (node (lf 33538393350181) (lf 918828888023990316) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947084) (lf 1080987063388209236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110620845065368920025317422) (lf 81369229328392) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302673) (lf 112159514853452) (lf 6494019617145101828134) (lf 1302673)) (node (lf 1466531) (lf 900819986669961270) (lf 1466531) (lf 1466531)) (node (lf 52232775721031) (lf 81371712356360) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056315) (lf 882802288551657480) (lf 2056315) (lf 2056315))) (node (node (lf 32437539397651) (lf 774704901707366428) (lf 7969885257028256448574) (lf 32437539397651)) (node (lf 105015575691422) (lf 13690830906) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510321693) (lf 138003608223766) (lf 6510321693) (lf 6510321693)) (node (lf 3227943) (lf 7305604284502109274124) (lf 3227943) (lf 3227943))) (node (node (lf 87046201075363972919820304) (lf 1035913683048022044) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98530627489893313900199942) (lf 918844283200045128) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076771388835266596) (lf 1130507971886301232) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440993) (lf 765696601867108374) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630585349) (lf 94567328858156) (lf 891813892027105312) (lf 4630585349)) (node (lf 4228259887) (lf 963864884297777196) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 14362034262) (lf 7449747535) (lf 7449747535)) (node (lf 1657386792527724592) (lf 84664811470856) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 3288473613) (lf 9329000532) (lf 7305793449980110340134) (lf 3288473613)) (node (lf 65424633159703) (lf 1035927976699134006) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917878962176198) (lf 16844980232) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1941725) (lf 104458973855752) (lf 1941725) (lf 1941725))) (node (node (lf 15944730714125) (lf 8412535038512355262492) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231119024) (lf 1035951066443415610) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12913148743045081579550) (lf 1130534358689366042) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3359035) (lf 7969759128750899150860) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 1080949680529866780) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489772093574) (lf 126457259802696) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16040911047) (lf 1130512370872401982) (lf 16040911047) (lf 16040911047)) (node (lf 3457387) (lf 101166210138134) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1630343) (lf 100064618561590) (lf 101166210138148) (lf 1630343)) (node (lf 16040452263) (lf 1026915280154820652) (lf 16040452263) (lf 16040452263)) (node (lf 62127843434569) (lf 15435874394) (lf 62127843434569) (lf 62127843434569)) (node (lf 811059) (lf 972865486348091400) (lf 811059) (lf 811059))) (node (node (lf 5570256915) (lf 9060679770) (lf 891813893100847152) (lf 5570256915)) (node (lf 12953526455) (lf 1026920777712959542) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332425) (lf 1130514566540247052) (lf 53332287332425) (lf 53332287332425)) (node (lf 3482023) (lf 130849266335752) (lf 3482023) (lf 3482023))) (node (node (lf 990879889489084564) (lf 864776895999770652) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13624729795) (lf 8412634137495366893632) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517664) (lf 16845832228) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260743) (lf 972858889278242836) (lf 3260743) (lf 3260743))) (node (node (lf 88859811120685952352403462) (lf 864785690750566444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125765) (lf 112158239834188) (lf 119310502125765) (lf 119310502125765)) (node (lf 16108011720) (lf 1130522267282505802) (lf 16108011720) (lf 16108011720)) (node (lf 3449251) (lf 122058139484182) (lf 3449251) (lf 3449251)))) (node (node (node (lf 81000834017446539126980612) (lf 1138746) (lf 104465953177636) (lf 81000834017446539126980612)) (node (lf 106114751783085) (lf 963870381587251254) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 15301804132) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 882796790993436680) (lf 958549) (lf 958549))) (node (node (lf 5838921751) (lf 126453166194790) (lf 972881985465417790) (lf 5838921751)) (node (lf 4362575901) (lf 1035933474257109050) (lf 4362575901) (lf 4362575901)) (node (lf 52233044189211) (lf 1130525562193559572) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227927) (lf 7969660049559096819724) (lf 3227927) (lf 3227927))) (node (node (lf 12819112095) (lf 8265060165114212745244) (lf 12819112095) (lf 12819112095)) (node (lf 112713432342723) (lf 8412724209487914467392) (lf 112713432342723) (lf 112713432342723)) (node (lf 6913040483) (lf 1130522264866586662) (lf 6913040483) (lf 6913040483)) (node (lf 3473749) (lf 747678904554389524) (lf 3473749) (lf 3473749))) (node (node (lf 58827831877675) (lf 864785692495446060) (lf 58827831877675) (lf 58827831877675)) (node (lf 927853687049044106) (lf 131955086458956) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584194637) (lf 882782497342062600) (lf 7584194637) (lf 7584194637)) (node (lf 1105931) (lf 6125039693076896153626) (lf 1105931) (lf 1105931)))))) (node (node (node (node (node (lf 548871) (lf 85771235573788) (lf 765696601867190298) (lf 548871)) (node (lf 90068884532267570048622602) (lf 864785694508711980) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921925) (lf 1080981565829988436) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177957) (lf 81365337014280) (lf 16175177957) (lf 16175177957))) (node (node (lf 95118293049477) (lf 918844284206678088) (lf 118759604551716) (lf 95118293049477)) (node (lf 132503030833297) (lf 1080963973643714614) (lf 132503030833297) (lf 132503030833297)) (node (lf 102157552558725185994768402) (lf 983146) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986798679) (lf 999890383049900040) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214780937) (lf 131950724382826) (lf 108863999836230) (lf 2214780937)) (node (lf 35738356211743) (lf 963880277192015930) (lf 35738356211743) (lf 35738356211743)) (node (lf 50033349713947) (lf 137999849668630) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522841) (lf 765688905285681164) (lf 3522841) (lf 3522841))) (node (node (lf 999903581619609754) (lf 85767947452444) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 125907571875973) (lf 8855464081656258527296) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181459523) (lf 1130507971483648042) (lf 7181459523) (lf 7181459523)) (node (lf 3424599) (lf 855785094202769428) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597575) (lf 819749693805658123) (lf 6272640670563140157472) (lf 1597575)) (node (lf 97318390292621) (lf 918828890037256236) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 125352379449428) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957436235982) (lf 87963077885960) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695883) (lf 1035940071326973959) (lf 7305703377987562766374) (lf 1695883)) (node (lf 1507506) (lf 109963377180726) (lf 1507506) (lf 1507506)) (node (lf 65427317907527) (lf 137999446966280) (lf 65427317907527) (lf 65427317907527)) (node (lf 1007709) (lf 999895880608120840) (lf 1007709) (lf 1007709))) (node (node (lf 85231410240267290920763402) (lf 774704903854850076) (lf 972885277557784644) (lf 85231410240267290920763402)) (node (lf 1441187619047702560) (lf 131948912214074) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101304989) (lf 765696606900404250) (lf 15101304989) (lf 15101304989)) (node (lf 3195179) (lf 7010483400919983849484) (lf 3195179) (lf 3195179))) (node (node (lf 123705863938193) (lf 1008892085552283676) (lf 123705863938193) (lf 123705863938193)) (node (lf 118210990497987) (lf 1080973869248577608) (lf 118210990497987) (lf 118210990497987)) (node (lf 129757741859012) (lf 1130522265537675312) (lf 129757741859012) (lf 129757741859012)) (node (lf 3424613) (lf 101165807435798) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630814725) (lf 1080958477897957420) (lf 7305793446681575456800) (lf 4630814725)) (node (lf 4228243495) (lf 1035922479141044268) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 126458199326806) (lf 7449731143) (lf 7449731143)) (node (lf 141303419363505) (lf 855768595756695560) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288604689) (lf 117656804606038) (lf 972868784883367974) (lf 3288604689)) (node (lf 101717107957927) (lf 8265105215404137693238) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 137998104707084) (lf 1777753) (lf 1777753)) (node (lf 141303352131776) (lf 972885277557686280) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 85837127663781805736230924) (lf 900805692213379100) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4765294659) (lf 1080989262411497530) (lf 4765294659) (lf 4765294659)) (node (lf 123160269340830) (lf 138001058627616) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375425) (lf 101164465651724) (lf 3375425) (lf 3375425))) (node (node (lf 15235080355) (lf 7379517379178834346028) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 131954818023496) (lf 40136939708425) (lf 40136939708425)) (node (lf 127008828350631) (lf 1130534361105285182) (lf 127008828350631) (lf 127008828350631)) (node (lf 3441009) (lf 101166478606358) (lf 3441009) (lf 3441009)))) (node (node (node (lf 221195) (lf 1080963975456096310) (lf 792726996127137828) (lf 221195)) (node (lf 7583703087) (lf 126455380754476) (lf 7583703087) (lf 7583703087)) (node (lf 53331750395921) (lf 125359358771296) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023635) (lf 12348325896) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 1035951068658057312) (lf 7969849220534656024624) (lf 14161240211)) (node (lf 34638576115755) (lf 1080963973644107830) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901717) (lf 1130488178797658132) (lf 8120901717) (lf 8120901717)) (node (lf 3195149) (lf 5903624713299868942348) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 8855301932278463594524) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 1008911876090396736) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 16844980260) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195211) (lf 7010456383720266088468) (lf 3195211) (lf 3195211))) (node (node (lf 1035927981061849222) (lf 94564040261676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 1026932872340865100) (lf 1663051) (lf 1663051)) (node (lf 61030076801067) (lf 138004682096720) (lf 61030076801067) (lf 61030076801067)) (node (lf 3219847) (lf 909834881834975254) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286739) (lf 85770967351324) (lf 7231871359099246788634) (lf 286739)) (node (lf 95669055742090) (lf 900814489514475564) (lf 95669055742090) (lf 95669055742090)) (node (lf 59928551710733) (lf 7114276948) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676909) (lf 747678904554258440) (lf 15906676909) (lf 15906676909))) (node (node (lf 7526974222789667537028) (lf 1026930675263766600) (lf 107757508788260) (lf 7526974222789667537028)) (node (lf 1080961229026328720) (lf 864791189650931766) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 51132995625029) (lf 137999447662624) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 882798990016725000) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972959253) (lf 131950456012912) (lf 118759604551760) (lf 5972959253)) (node (lf 11732417495893667069982) (lf 13422362682) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1810525) (lf 138001460477974) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 909804095509020684) (lf 3391773) (lf 3391773))) (node (node (lf 4362346525) (lf 1080949679992766492) (lf 4362346525) (lf 4362346525)) (node (lf 8412634141899923931268) (lf 1080969471739166784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789603) (lf 138000118448170) (lf 15369789603) (lf 15369789603)) (node (lf 3473755) (lf 891794095449096212) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335443) (lf 864785695783780396) (lf 7969741125347505913888) (lf 1335443)) (node (lf 129754184655018) (lf 1008900880974118956) (lf 129754184655018) (lf 129754184655018)) (node (lf 1062970472097464460) (lf 131948912394324) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1080995317645164718) (lf 12348211208) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433759) (lf 13690830855) (lf 882806693175001126) (lf 1433759)) (node (lf 1499191) (lf 8412634131997808754742) (lf 1499191) (lf 1499191)) (node (lf 122610110882003) (lf 138000520839176) (lf 122610110882003) (lf 122610110882003)) (node (lf 761917) (lf 111063023042568) (lf 761917) (lf 761917))) (node (node (lf 711654513434574986) (lf 94568469331996) (lf 8191327255104513048646) (lf 711654513434574986)) (node (lf 106115691389089) (lf 123151745499194) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690034775) (lf 1130507970409906202) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326251) (lf 855760899175383052) (lf 3326251) (lf 3326251))) (node (node (lf 1008894837821505680) (lf 1026906485001322524) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127008023060679) (lf 963880278534307912) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029808136231) (lf 138001461477438) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359079) (lf 91262015537174) (lf 3359079) (lf 3359079)))) (node (node (node (lf 107762072780933) (lf 100064886734902) (lf 891800692518862880) (lf 107762072780933)) (node (lf 11879702695) (lf 11543461932) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 14362280022) (lf 16040714443) (lf 16040714443)) (node (lf 1007735) (lf 87963346403336) (lf 1007735) (lf 1007735))) (node (node (lf 11879456909) (lf 117656804737110) (lf 882806693443436586) (lf 11879456909)) (node (lf 105015642841255) (lf 1080963973643976758) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401685) (lf 1130494775330652172) (lf 5973401685) (lf 5973401685)) (node (lf 3219847) (lf 972886377069330440) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 1008892084880883740) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 15435874362) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 137999447359520) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 8781532961585907662860) (lf 3547567) (lf 3547567))) (node (node (lf 6778298403) (lf 8264961094718503436332) (lf 6778298403) (lf 6778298403)) (node (lf 48933703852101) (lf 112157300260940) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175128805) (lf 1130525565414785092) (lf 16175128805) (lf 16175128805)) (node (lf 3359091) (lf 96762392346646) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1269899) (lf 112159514787898) (lf 972870983906312228) (lf 1269899)) (node (lf 7583703085) (lf 1080958476622889004) (lf 7583703085) (lf 7583703085)) (node (lf 101553901350691461298487368) (lf 15033253984) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 2056371) (lf 111055640756232) (lf 2056371) (lf 2056371))) (node (node (lf 5704425477) (lf 1080989263955099748) (lf 891809488611885104) (lf 5704425477)) (node (lf 94905178124558541550665770) (lf 12214796342) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120901705) (lf 1130500273425743892) (lf 8120901705) (lf 8120901705)) (node (lf 3162383) (lf 6493920523659648335884) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 900805693018800156) (lf 2080595991) (lf 2080595991)) (node (lf 55530505183301) (lf 1080969471202066496) (lf 55530505183301) (lf 55530505183301)) (node (lf 1153045214564942040) (lf 1130500274633703462) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178833) (lf 6272613642368306118676) (lf 3178833) (lf 3178833))) (node (node (lf 2617548809) (lf 1080958476085575724) (lf 2617548809) (lf 2617548809)) (node (lf 99739700883462732043010058) (lf 1035940071595622476) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288167125515646877738) (lf 693631310173929480) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3441021) (lf 972886377069330454) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1106053) (lf 1035913685262712860) (lf 972878684917268506) (lf 1106053)) (node (lf 26941055131685) (lf 900814491527741484) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132727140365) (lf 1026943867054456916) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129856929895) (lf 882786895388639240) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81605370723245044590002182) (lf 13422362631) (lf 972888576092618788) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 8855301946572114755638) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 138001460928574) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 206716307161204) (lf 1071950177184858120) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1261056275651919880) (lf 983051) (lf 7305793463174249873470) (lf 1261056275651919880)) (node (lf 105565935550622) (lf 112157300195386) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241869853) (lf 16844980246) (lf 6241869853) (lf 6241869853)) (node (lf 3178785) (lf 6272586616372495335436) (lf 3178785) (lf 3178785))) (node (node (lf 6509830161) (lf 117658213859356) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 7896125307828606435400) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 101166881923120) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 8191327227616722354196) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 963864887317676076) (lf 7969786161343779700768) (lf 872488965)) (node (lf 1433647) (lf 1080958476085788716) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 983124) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 118753161560072) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187857) (lf 123154631229524) (lf 972878685722574886) (lf 1187857)) (node (lf 34638307581975) (lf 100061598613558) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 138001997414408) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056413) (lf 130854232637448) (lf 2056413) (lf 2056413))) (node (node (lf 1286173) (lf 819740899725983772) (lf 1286173) (lf 1286173)) (node (lf 141300197695665) (lf 131948912263226) (lf 141300197695665) (lf 141300197695665)) (node (lf 105784551419033653416149022) (lf 137999044706330) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309873) (lf 7969741114352389636108) (lf 3309873) (lf 3309873))) (node (node (lf 1335331) (lf 1080949679992946716) (lf 1335331) (lf 1335331)) (node (lf 7896134315035445444742) (lf 1008916275747618888) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911075) (lf 138003608961118) (lf 16040911075) (lf 16040911075)) (node (lf 3359083) (lf 5369004054) (lf 3359083) (lf 3359083)))) (node (node (node (lf 319495) (lf 100064618512438) (lf 999887084515360800) (lf 319495)) (node (lf 12819226795) (lf 8855446056262632734764) (lf 12819226795) (lf 12819226795)) (node (lf 1071978770998051014) (lf 125352379449434) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1007715) (lf 882793492458504200) (lf 1007715) (lf 1007715))) (node (node (lf 1812111379) (lf 123154631229530) (lf 7453340383171314171946) (lf 1812111379)) (node (lf 1107986675685277862) (lf 8855446061760190873654) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 66526426882121) (lf 1130507969470382092) (lf 66526426882121) (lf 66526426882121)) (node (lf 3318163) (lf 972888576092618760) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682637) (lf 85769960505372) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624713411) (lf 983098) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 137999849668644) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162439) (lf 747678904554274836) (lf 3162439) (lf 3162439))) (node (node (lf 3691307043) (lf 8855256905078282829868) (lf 3691307043) (lf 3691307043)) (node (lf 12101460469257547055112) (lf 1008918473160212556) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 131956832239816) (lf 1130525565549002822) (lf 131956832239816) (lf 131956832239816)) (node (lf 3375481) (lf 108863999754262) (lf 3375481) (lf 3375481)))) (node (node (node (lf 42334217805837) (lf 9329000506) (lf 909823886718533668) (lf 42334217805837)) (node (lf 7583703057) (lf 900819985864540214) (lf 7583703057) (lf 7583703057)) (node (lf 101553901350691461298454544) (lf 15301689444) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1126035161941164210) (lf 765703198936973320) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 3691175955) (lf 15301927012) (lf 8191327243009885143088) (lf 3691175955)) (node (lf 4094124077) (lf 963875879145439290) (lf 4094124077) (lf 4094124077)) (node (lf 14564376776) (lf 1130512368053829652) (lf 14564376776) (lf 14564376776)) (node (lf 3293455) (lf 7305577262904345001996) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 109961632350236) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021381) (lf 117660629778496) (lf 55531042021381) (lf 55531042021381)) (node (lf 1153045214564909216) (lf 1130512369261789222) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3342675) (lf 7453205263087864905748) (lf 3342675) (lf 3342675))) (node (node (lf 162730942447624) (lf 7527136367765052981292) (lf 162730942447624) (lf 162730942447624)) (node (lf 113813212455107) (lf 112158239965260) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315742797) (lf 765688905285599240) (lf 7315742797) (lf 7315742797)) (node (lf 3383707) (lf 122052099571734) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 85770967646236) (lf 792721498568949792) (lf 1597573)) (node (lf 26941055082509) (lf 8412634126500250615852) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114897932) (lf 123153356161108) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503521126143666798638) (lf 972858889278226440) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1433745) (lf 963882479503720524) (lf 828755801064947750) (lf 1433745)) (node (lf 1466515) (lf 7896107283534492270646) (lf 1466515) (lf 1466515)) (node (lf 52232775720983) (lf 81372115009544) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007723) (lf 891809487940616200) (lf 1007723) (lf 1007723))) (node (node (lf 50029725442067) (lf 7084324429206577840156) (lf 972881979022901310) (lf 50029725442067)) (node (lf 1581121) (lf 123151745450042) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 138004682096662) (lf 6241820749) (lf 6241820749)) (node (lf 3260711) (lf 720652908609404940) (lf 3260711) (lf 3260711))) (node (node (lf 106113677910173) (lf 85769021243420) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217785703672605851654) (lf 112163608428616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134604257418382180388) (lf 1130511270421233712) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3490145) (lf 855768595756695574) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409392645) (lf 1026915282100977708) (lf 101165807829024) (lf 1409392645)) (node (lf 7449485359) (lf 963864885371519020) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 1008923972329013334) (lf 5302214727) (lf 5302214727)) (node (lf 16175194349) (lf 747682203089190920) (lf 16175194349) (lf 16175194349))) (node (node (lf 5435957261) (lf 9060679764) (lf 882796791798988838) (lf 5435957261)) (node (lf 11437512784544503578662) (lf 100062672355382) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568621101266) (lf 138003205521416) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140754267504860) (lf 972881979022753800) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 33537051025421) (lf 8855256896282189807644) (lf 33537051025421) (lf 33537051025421)) (node (lf 1153027620231119008) (lf 123152416636986) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123710025162959) (lf 137999446999072) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391803) (lf 7010555458514021908492) (lf 3391803) (lf 3391803))) (node (node (lf 3422904355) (lf 131951865233436) (lf 3422904355) (lf 3422904355)) (node (lf 8486466157489704943750) (lf 1080973869248757832) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 1130514569895690302) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 91264834125846) (lf 3285391) (lf 3285391)))) (node (node (node (lf 73733) (lf 100064886997046) (lf 855775192826560548) (lf 73733)) (node (lf 16040583343) (lf 8855464070661142249516) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192783) (lf 131948912394330) (lf 62128917192783) (lf 62128917192783)) (node (lf 679987) (lf 999887084514967560) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 737287) (lf 909828291610361904) (lf 10403094675)) (node (lf 12886417590) (lf 8855464076158700388406) (lf 12886417590) (lf 12886417590)) (node (lf 66526963769429) (lf 137998105182220) (lf 66526963769429) (lf 66526963769429)) (node (lf 3514795) (lf 999917870841004040) (lf 3514795) (lf 3514795))) (node (node (lf 990879889489084556) (lf 864776896402423836) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161600707) (lf 918839884214009920) (lf 14161600707) (lf 14161600707)) (node (lf 12986944727638820388896) (lf 138001460477988) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3342663) (lf 999880487445118996) (lf 3342663) (lf 3342663))) (node (node (lf 100617059360931) (lf 900814488306401324) (lf 100617059360931) (lf 100617059360931)) (node (lf 13490512069) (lf 13690945612) (lf 13490512069) (lf 13490512069)) (node (lf 16107995336) (lf 1130525565817438282) (lf 16107995336) (lf 16107995336)) (node (lf 3473785) (lf 130854232637462) (lf 3473785) (lf 3473785)))) (node (node (node (lf 81000834017453136398098442) (lf 900825487650652224) (lf 107764488110116) (lf 81000834017453136398098442)) (node (lf 132503030849709) (lf 100061598400566) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933443) (lf 15435907174) (lf 5704933443) (lf 5704933443)) (node (lf 2023543) (lf 891803990382395400) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279781031942) (lf 126452897874022) (lf 891820490707484740) (lf 84023517546408279781031942)) (node (lf 4094009373) (lf 105560230330426) (lf 4094009373) (lf 4094009373)) (node (lf 51133398278171) (lf 1130534358286712852) (lf 51133398278171) (lf 51133398278171)) (node (lf 3277079) (lf 8191020978444014092300) (lf 3277079) (lf 3277079))) (node (node (lf 14966595743) (lf 8412634117704157593628) (lf 14966595743) (lf 14966595743)) (node (lf 125907571876035) (lf 1008911876761583680) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181475939) (lf 1130525563401519142) (lf 7181475939) (lf 7181475939)) (node (lf 3490133) (lf 792714901499183124) (lf 3490133) (lf 3490133))) (node (node (lf 58827831894059) (lf 8412580083304722071596) (lf 58827831894059) (lf 58827831894059)) (node (lf 113263389532298) (lf 13691191372) (lf 113263389532298) (lf 113263389532298)) (node (lf 7584194605) (lf 891789696731021320) (lf 7584194605) (lf 7584194605)) (node (lf 774704906874748956) (lf 6272613645666841002010) (lf 774704906874748956) (lf 774704906874748956)))))) (node (node (node (node (node (lf 155659) (lf 900805696441352220) (lf 792718200034066458) (lf 155659)) (node (lf 90068884532267569981440010) (lf 105564659515436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 117655797940308) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177933) (lf 693635708220506120) (lf 16175177933) (lf 16175177933))) (node (node (lf 112711552835717) (lf 109960223162440) (lf 130854232637476) (lf 112711552835717)) (node (lf 132504104607889) (lf 100063611666486) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134467) (lf 16107110512) (lf 14430134467) (lf 14430134467)) (node (lf 7986798647) (lf 1071947978161569800) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959255) (lf 1106026) (lf 972886383511928902) (lf 5972959255)) (node (lf 34638576148527) (lf 109957203165242) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584825608357357961290) (lf 138000118136854) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162395) (lf 792710503452557324) (lf 3162395) (lf 3162395))) (node (node (lf 1318945) (lf 1008892084881096732) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 125357211287616) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181459491) (lf 1130511270018580522) (lf 7181459491) (lf 7181459491)) (node (lf 3359067) (lf 972878684514615316) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1204363) (lf 94567328596012) (lf 6494001599448057430048) (lf 1204363)) (node (lf 130304007577771) (lf 112161729380396) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062970472097464516) (lf 15301640276) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131957436235950) (lf 2416099336) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1302663) (lf 112159515033676) (lf 792724799251415078) (lf 1302663)) (node (lf 12349489300) (lf 918834385179476022) (lf 12349489300) (lf 12349489300)) (node (lf 52232641372183) (lf 16844619784) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007677) (lf 104465953177608) (lf 1007677) (lf 1007677))) (node (node (lf 85232590831888008332066826) (lf 8412490002516081475612) (lf 999906875724660804) (lf 85232590831888008332066826)) (node (lf 1441187619047604256) (lf 688186) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832738461) (lf 1130496975293464602) (lf 14832738461) (lf 14832738461)) (node (lf 3244331) (lf 7305631306099873546252) (lf 3244331) (lf 3244331))) (node (node (lf 123708011454621) (lf 8855446047466539712540) (lf 123708011454621) (lf 123708011454621)) (node (lf 127007083520195) (lf 109959216529480) (lf 127007083520195) (lf 127007083520195)) (node (lf 1892455) (lf 1130525564072607792) (lf 1892455) (lf 1892455)) (node (lf 3457381) (lf 87966299193366) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000375941) (lf 94567060668460) (lf 882793493264105504) (lf 10000375941)) (node (lf 7449468967) (lf 94565114265644) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 14362165334) (lf 7449862223) (lf 7449862223)) (node (lf 16175177905) (lf 891797393312530440) (lf 16175177905) (lf 16175177905))) (node (node (lf 5436088337) (lf 1008923973335646294) (lf 8191327237512327004198) (lf 5436088337)) (node (lf 105015777091751) (lf 963870383869182006) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348821) (lf 1130488178260787212) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162371) (lf 999906875724562440) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397525) (lf 918820090991296540) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 125352379449402) (lf 5033730115) (lf 5033730115)) (node (lf 123160269275294) (lf 1130507970812559392) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408193) (lf 972878683977744396) (lf 3408193) (lf 3408193))) (node (node (lf 12013887651) (lf 7527091331768779194412) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852103) (lf 13422755912) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143297191) (lf 1130512371275055172) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457393) (lf 909820588183601174) (lf 3457393) (lf 3457393)))) (node (node (node (lf 352267) (lf 100064618807350) (lf 101166478606372) (lf 352267)) (node (lf 62126769446959) (lf 1080958476085968940) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 1035951067651424352) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023603) (lf 104457765683208) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 123154631311456) (lf 7305793455477668479024) (lf 1220629)) (node (lf 34638576115739) (lf 12214681654) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526963769417) (lf 1130491477332590612) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244301) (lf 666609713080860684) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 864776898415689756) (lf 2214846487) (lf 2214846487)) (node (lf 55530505150531) (lf 1026926274868314176) (lf 55530505150531) (lf 55530505150531)) (node (lf 141302345490593) (lf 138003608223780) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260747) (lf 7305604288900155785236) (lf 3260747) (lf 3260747))) (node (node (lf 1035927981531652230) (lf 1026915279751823404) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 50032947060803) (lf 8855464088253328293964) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076604459) (lf 1130534362850115672) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375485) (lf 107757508788246) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548883) (lf 963856091224653852) (lf 7453232287984164061210) (lf 548883)) (node (lf 94569476931722) (lf 8265042159511796252716) (lf 94569476931722) (lf 94569476931722)) (node (lf 51132727140421) (lf 131948912263252) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906480301) (lf 792714901499052040) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046280383705464964) (lf 1035937874518523976) (lf 972885277557686308) (lf 7527046280383705464964)) (node (lf 8855301943827497320592) (lf 7896071254737473241142) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 102762974726248130400632900) (lf 137999850315814) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577650871) (lf 891806189405683720) (lf 16577650871) (lf 16577650871))) (node (node (lf 5972860937) (lf 16107233392) (lf 130854232637520) (lf 5972860937)) (node (lf 11732412989545260630046) (lf 112155823800378) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510321755) (lf 138001863180310) (lf 6510321755) (lf 6510321755)) (node (lf 3440925) (lf 76971182833676) (lf 3440925) (lf 3440925))) (node (node (lf 6509830173) (lf 85769960718364) (lf 6509830173) (lf 6509830173)) (node (lf 1026930679425286276) (lf 131954281152576) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15504007363) (lf 1130522265135022122) (lf 15504007363) (lf 15504007363)) (node (lf 3162463) (lf 7969885233938512265236) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1597587) (lf 900814492534374444) (lf 8191102054232423186464) (lf 1597587)) (node (lf 1062946280693907596) (lf 1026915279752036396) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854107422429315212) (lf 868436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407076245678) (lf 107756703105032) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695903) (lf 13691314252) (lf 891813892429758502) (lf 1695903)) (node (lf 34638307680295) (lf 918834387595395126) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441748167) (lf 16845832200) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020074998952721350716) (lf 12348686344) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 86871888846986) (lf 819740897981153308) (lf 1071967769371213898) (lf 86871888846986)) (node (lf 141300197744825) (lf 125351037190202) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332690034767) (lf 1130511268944838682) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391789) (lf 76971182948364) (lf 3391789) (lf 3391789))) (node (node (lf 1008911880453079196) (lf 125354795368476) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 118211393151171) (lf 963880279473832008) (lf 118211393151171) (lf 118211393151171)) (node (lf 13208400242012121219142) (lf 138001998348358) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408231) (lf 93461307228182) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1105927) (lf 864791193341919286) (lf 7969885240535582031904) (lf 1105927)) (node (lf 12819243183) (lf 8412724198492798189612) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 1035951066443415642) (lf 14966972615) (lf 14966972615)) (node (lf 974947) (lf 747685501624123400) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 117656804851798) (lf 909828291207708714) (lf 11879587985)) (node (lf 855785096552530086) (lf 12214550582) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 53332287348809) (lf 1130496974353940492) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227907) (lf 999907975236206600) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230797) (lf 1026906483658801180) (lf 121506572230797) (lf 121506572230797)) (node (lf 5570617411) (lf 131948912394298) (lf 5570617411) (lf 5570617411)) (node (lf 53332690051153) (lf 1130522264463933472) (lf 53332690051153) (lf 53332690051153)) (node (lf 3178821) (lf 693635708220522516) (lf 3178821) (lf 3178821))) (node (node (lf 6778363941) (lf 8412535047308448284716) (lf 6778363941) (lf 6778363941)) (node (lf 44535120437257) (lf 1080976068271833164) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504023753) (lf 1130534361507938372) (lf 15504023753) (lf 15504023753)) (node (lf 3391859) (lf 972874282441244694) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1400971) (lf 9328869434) (lf 101166881308708) (lf 1400971)) (node (lf 62126769446957) (lf 131952938975276) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553310987325458780586000) (lf 15033368672) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 5369004040) (lf 1859795) (lf 1859795))) (node (node (lf 10537312403) (lf 1080989264223535204) (lf 7969885249331675054128) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 900825483422728250) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709622509769) (lf 138001058529300) (lf 123709622509769) (lf 123709622509769)) (node (lf 3211535) (lf 828743704692031500) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 900805693421453340) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 12885590080) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976714764448) (lf 138001058676774) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211601) (lf 828750302298767380) (lf 3211601) (lf 3211601))) (node (node (lf 3288653833) (lf 94566053527596) (lf 3288653833) (lf 3288653833)) (node (lf 99740291179273090748661770) (lf 1035940072535146572) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 720652908340805640) (lf 1941613) (lf 1941613)) (node (lf 3473789) (lf 999907975236206614) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1138821) (lf 85770967531548) (lf 8191210137324945391642) (lf 1138821)) (node (lf 26941055131661) (lf 109962706092076) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132458639373) (lf 1035951066443415636) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856929871) (lf 891794094777597960) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1187979) (lf 13422878792) (lf 118753162035236) (lf 1187979)) (node (lf 3959873587) (lf 105565330604086) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400518164) (lf 138002266234954) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583256) (lf 101166881308680) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1261056276323008520) (lf 1138808) (lf 882809985938522174) (lf 1261056276323008520)) (node (lf 105565935485086) (lf 1080976068271767610) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510321749) (lf 118755510910998) (lf 6510321749) (lf 6510321749)) (node (lf 3211553) (lf 6493947545257412608012) (lf 3211553) (lf 3211553))) (node (node (lf 6510092321) (lf 1008892084881145884) (lf 6510092321) (lf 6510092321)) (node (lf 56630687899719) (lf 8265060189303468556360) (lf 56630687899719) (lf 56630687899719)) (node (lf 13134604257418382426180) (lf 138001058758704) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3342687) (lf 720660604922314774) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1409359877) (lf 94564040146951) (lf 855785095008075808) (lf 1409359877)) (node (lf 3288719403) (lf 94566053740588) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 117654858448982) (lf 5436465223) (lf 5436465223)) (node (lf 1657386792662171728) (lf 122052099096584) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1140957193) (lf 125353386082388) (lf 999900283486847014) (lf 1140957193)) (node (lf 65425170161703) (lf 1008906378532257846) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976631495) (lf 111058526748680) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105581) (lf 882809985133166600) (lf 2105581) (lf 2105581))) (node (node (lf 18143888236565) (lf 819740900128636956) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695649) (lf 737338) (lf 141300197695649) (lf 141300197695649)) (node (lf 12913153249393756454942) (lf 1130522264061280282) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3359031) (lf 828755799320117260) (lf 3359031) (lf 3359031))) (node (node (lf 2617548835) (lf 85769960898588) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 123158724870216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504007367) (lf 138004682702958) (lf 15504007367) (lf 15504007367)) (node (lf 3391851) (lf 118753161674774) (lf 3391851) (lf 3391851)))) (node (node (node (lf 581639) (lf 100064886947894) (lf 8191327234213792120864) (lf 581639)) (node (lf 16040452267) (lf 1008900882584829996) (lf 16040452267) (lf 16040452267)) (node (lf 53331750412365) (lf 15301640282) (lf 53331750412365) (lf 53331750412365)) (node (lf 1007699) (lf 891800691847462920) (lf 1007699) (lf 1007699))) (node (node (lf 1812127763) (lf 9329000538) (lf 8781505956480817807402) (lf 1812127763)) (node (lf 1107989974287311014) (lf 1008906380142968886) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973401673) (lf 1130511268005314572) (lf 5973401673) (lf 5973401673)) (node (lf 3326211) (lf 118753162035208) (lf 3326211) (lf 3326211))) (node (node (lf 121506572181645) (lf 10469457948) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161584323) (lf 109964048269376) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 138000118136868) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211591) (lf 792714901499068436) (lf 3211591) (lf 3211591))) (node (node (lf 3691372583) (lf 819749698234925100) (lf 3691372583) (lf 3691372583)) (node (lf 12101460473106039095304) (lf 1026932871938129996) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16108011748) (lf 1130534361642156102) (lf 16108011748) (lf 16108011748)) (node (lf 3408249) (lf 12348686358) (lf 3408249) (lf 3408249)))) (node (node (node (lf 80999653353768227677749252) (lf 131950724382778) (lf 96762392346660) (lf 80999653353768227677749252)) (node (lf 62126769446929) (lf 918834384642457654) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728595) (lf 1080989262948466788) (lf 1728595) (lf 1728595)) (node (lf 991349) (lf 792724797103849480) (lf 991349) (lf 991349))) (node (node (lf 3691241495) (lf 15301640203) (lf 8781623053369664536624) (lf 3691241495)) (node (lf 4094124061) (lf 105559156588602) (lf 4094124061) (lf 4094124061)) (node (lf 123159866687688) (lf 1130514567077117972) (lf 123159866687688) (lf 123159866687688)) (node (lf 3326223) (lf 7453151215494289850380) (lf 3326223) (lf 3326223))) (node (node (lf 6375858207) (lf 918820091528314908) (lf 6375858207) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 1080969471202115648) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214430691488) (lf 1130514568285077542) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3391829) (lf 7969714097152671875092) (lf 3391829) (lf 3391829))) (node (node (lf 162730942431240) (lf 864785692092792876) (lf 162730942431240) (lf 162730942431240)) (node (lf 113263389532354) (lf 13691076684) (lf 113263389532354) (lf 113263389532354)) (node (lf 7315742765) (lf 792710503452475400) (lf 7315742765) (lf 7315742765)) (node (lf 100064618266635) (lf 999917870841004054) (lf 100064618266635) (lf 100064618266635))))) (node (node (node (node (lf 1138823) (lf 10470088732) (lf 101165807468576) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 8486421102795223040044) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886871749) (lf 15033172052) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503521126143398363182) (lf 999880487445102600) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695889) (lf 112159514902604) (lf 7453250308979743342630) (lf 1695889)) (node (lf 12282388643) (lf 900819987072614454) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 137998641561608) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 909823886718533640) (lf 1007707) (lf 1007707))) (node (node (lf 50031738724379) (lf 7379472334386467536924) (lf 891820483728162884) (lf 50031738724379)) (node (lf 35738356260913) (lf 125351037141050) (lf 35738356260913) (lf 35738356260913)) (node (lf 6241820701) (lf 1130491477735243802) (lf 6241820701) (lf 6241820701)) (node (lf 3309863) (lf 6125039685380314759180) (lf 3309863) (lf 3309863))) (node (node (lf 123705863954589) (lf 85769960767516) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217821732469624815622) (lf 963880277192114248) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676963) (lf 1130512369932877872) (lf 15906676963) (lf 15906676963)) (node (lf 3514795) (lf 999883785980035094) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 1035922479140667399) (lf 972878685319921696) (lf 2483134469)) (node (lf 3154468903) (lf 963864886311043116) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 123159664394326) (lf 6375989323) (lf 6375989323)) (node (lf 132507192107185) (lf 765696601867108360) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2214731785) (lf 1106004) (lf 7969876236634862157862) (lf 2214731785)) (node (lf 11437512784544503578646) (lf 1080963973643927606) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108004270019068102) (lf 138003608223752) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17248952545) (lf 891820483057057800) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143888187405) (lf 819740902141902876) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620231053472) (lf 1080987063388209210) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123710025162911) (lf 1130494776672829472) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244351) (lf 7969786150348663422988) (lf 3244351) (lf 3244351))) (node (node (lf 6644129827) (lf 10469965852) (lf 6644129827) (lf 6644129827)) (node (lf 1646665) (lf 109959216709704) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 138001460625470) (lf 16577781959) (lf 16577781959)) (node (lf 3309935) (lf 972868784883023894) (lf 3309935) (lf 3309935)))) (node (node (node (lf 139273) (lf 1008906381418037302) (lf 891803990382395428) (lf 139273)) (node (lf 8781505959783715651750) (lf 1026915281094344748) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750395977) (lf 868442) (lf 53331750395977) (lf 53331750395977)) (node (lf 111830139851395718072385586) (lf 91262015537160) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013707411) (lf 1106010) (lf 972878686393663536) (lf 12013707411)) (node (lf 34638710399019) (lf 125356540198966) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288981) (lf 1130525561656688652) (lf 6510288981) (lf 6510288981)) (node (lf 3547567) (lf 1071975465952673800) (lf 3547567) (lf 3547567))) (node (node (lf 990878240020267148) (lf 8265006121918684200988) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235342531) (lf 8855355995265201438784) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212121) (lf 138001863180324) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457353) (lf 693635708891643924) (lf 3457353) (lf 3457353))) (node (node (lf 127005875298467) (lf 918828887084318764) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270279) (lf 8412724216084984234060) (lf 14564270279) (lf 14564270279)) (node (lf 61030211084363) (lf 1130534361910591562) (lf 61030211084363) (lf 61030211084363)) (node (lf 3506553) (lf 891817184522125334) (lf 3506553) (lf 3506553)))) (node (node (node (lf 95118293082253) (lf 105562445086784) (lf 108863999754276) (lf 95118293082253)) (node (lf 132504104607919) (lf 1008906378532044854) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107619411) (lf 15436021862) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 909818389160312840) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214780949) (lf 15436144742) (lf 909834889216999492) (lf 2214780949)) (node (lf 1564735) (lf 1080969471201902650) (lf 1564735) (lf 1564735)) (node (lf 51133398212635) (lf 137999044263958) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326231) (lf 8781316788803793485836) (lf 3326231) (lf 3326231))) (node (node (lf 12819095707) (lf 918820093004709916) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 8855446067257749012544) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778806307) (lf 1130534359494672422) (lf 6778806307) (lf 6778806307)) (node (lf 3539285) (lf 6494001592850987663380) (lf 3539285) (lf 3539285))) (node (node (lf 58827831861283) (lf 8486367059599694495788) (lf 58827831861283) (lf 58827831861283)) (node (lf 112163810721930) (lf 1008923970718318676) (lf 112163810721930) (lf 112163810721930)) (node (lf 7315693645) (lf 909804095508938760) (lf 7315693645) (lf 7315693645)) (node (lf 819740903148535836) (lf 828750302701420570) (lf 819740903148535836) (lf 819740903148535836)))))) (node (node (node (node (node (lf 286731) (lf 918820094950866972) (lf 6272640667264605274138) (lf 286731)) (node (lf 783720904639398026) (lf 900814489111822380) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 42336231399437) (lf 14362001492) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177901) (lf 720657306387382280) (lf 16175177901) (lf 16175177901))) (node (node (lf 112711552966797) (lf 963880280480464968) (lf 972881979022753828) (lf 112711552966797)) (node (lf 864788446912544912) (lf 12214288438) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134419) (lf 16845283350) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 792726996127137800) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972877321) (lf 868363) (lf 111063023091786) (lf 5972877321)) (node (lf 96111964126363120197550110) (lf 1035937872303685690) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 104576584825608357357961242) (lf 138000520839190) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195163) (lf 101164465176588) (lf 3195163) (lf 3195163))) (node (node (lf 4362346527) (lf 1035913683047972892) (lf 4362346527) (lf 4362346527)) (node (lf 1026932878649893058) (lf 126456722931776) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15504023779) (lf 1130512369530224682) (lf 15504023779) (lf 15504023779)) (node (lf 3391835) (lf 999900282278887444) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335435) (lf 864785690750451719) (lf 828753601639006240) (lf 1335435)) (node (lf 130304007577741) (lf 963864884029325356) (lf 130304007577741) (lf 130304007577741)) (node (lf 990904631520952460) (lf 126451891093588) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080995317645164718) (lf 91262015422472) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433735) (lf 1080976069815566412) (lf 7969786164642314584102) (lf 1433735)) (node (lf 1458324) (lf 918834385582129206) (lf 1458324) (lf 1458324)) (node (lf 65427317907479) (lf 137999849668616) (lf 65427317907479) (lf 65427317907479)) (node (lf 893021) (lf 107764488110088) (lf 893021) (lf 893021))) (node (node (lf 85232590957989897477251082) (lf 774704904928591900) (lf 972886377069412422) (lf 85232590957989897477251082)) (node (lf 1441187618913386528) (lf 117653784674362) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123160135041180) (lf 1130500273828397082) (lf 123160135041180) (lf 123160135041180)) (node (lf 3260715) (lf 7453205258689818394636) (lf 3260715) (lf 3260715))) (node (node (lf 123708011454609) (lf 123155772080156) (lf 123708011454609) (lf 123708011454609)) (node (lf 118211393167559) (lf 13422461000) (lf 118211393167559) (lf 118211393167559)) (node (lf 61029808365639) (lf 1130534360165761072) (lf 61029808365639) (lf 61029808365639)) (node (lf 3506533) (lf 972865486348091414) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221601413) (lf 11543830572) (lf 7969876233336327274528) (lf 13221601413)) (node (lf 7449600047) (lf 1080958476085837868) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 1080981566367072342) (lf 13893198023) (lf 13893198023)) (node (lf 17248952497) (lf 84667764260872) (lf 17248952497) (lf 17248952497))) (node (node (lf 5436219409) (lf 1008923970718318603) (lf 828759099868315690) (lf 5436219409)) (node (lf 135802505339063) (lf 117659958689846) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106603593) (lf 1130491476795719692) (lf 48934106603593) (lf 48934106603593)) (node (lf 3187075) (lf 1071964470836232200) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397517) (lf 85767544586268) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570601027) (lf 15301640250) (lf 5570601027) (lf 5570601027)) (node (lf 1008928926440472734) (lf 1130512368859136032) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3440961) (lf 7453340366678639755276) (lf 3440961) (lf 3440961))) (node (node (lf 15235113123) (lf 819749695819005996) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 112156226519116) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805189808295) (lf 138001863278660) (lf 135805189808295) (lf 135805189808295)) (node (lf 3482023) (lf 1071950177184858134) (lf 3482023) (lf 3482023)))) (node (node (node (lf 614411) (lf 12214919222) (lf 855777391849848868) (lf 614411)) (node (lf 4362477613) (lf 94566053920812) (lf 4362477613) (lf 4362477613)) (node (lf 53331750363153) (lf 126458870415456) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056419) (lf 107756703219720) (lf 2056419) (lf 2056419))) (node (node (lf 5704425491) (lf 123154362990688) (lf 882802289357127728) (lf 5704425491)) (node (lf 34638576050203) (lf 1080963974181027894) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288969) (lf 1130494775867523092) (lf 6510288969) (lf 6510288969)) (node (lf 3293453) (lf 6124985642184786214924) (lf 3293453) (lf 3293453))) (node (node (lf 4228128799) (lf 105563585773596) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021443) (lf 1035933474257272896) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890961569) (lf 138004682096676) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391821) (lf 720657306655916052) (lf 3391821) (lf 3391821))) (node (node (lf 8486322024707295297670) (lf 1035922479140782124) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 1026932873280389196) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261609034) (lf 1130534363252768862) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391869) (lf 1071964470836232214) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548899) (lf 1026906486007955484) (lf 6494019610548032061466) (lf 548899)) (node (lf 95668988559498) (lf 900814490588217388) (lf 95668988559498) (lf 95668988559498)) (node (lf 59928820162629) (lf 8053801044) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994217999302828) (lf 101165002031112) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7527046286980976582794) (lf 109960491778120) (lf 108857020432420) (lf 7527046286980976582794)) (node (lf 1080969475564880016) (lf 864791190053584950) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 102762974726248130400632852) (lf 138000118751274) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805122822326) (lf 93463857414152) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 5972959241) (lf 983047) (lf 999917876880851032) (lf 5972959241)) (node (lf 864796144030826654) (lf 1026932871938015290) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241869909) (lf 138001997414422) (lf 6241869909) (lf 6241869909)) (node (lf 3490077) (lf 693631310845132812) (lf 3490077) (lf 3490077))) (node (node (lf 53330676293661) (lf 10469670940) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026932878448541828) (lf 12885884992) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15504007331) (lf 1130525563669954602) (lf 15504007331) (lf 15504007331)) (node (lf 3244383) (lf 8781559987581718446100) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1597603) (lf 918828891043889196) (lf 7969759139746015428640) (lf 1597603)) (node (lf 129753983303820) (lf 1035922479140995116) (lf 129753983303820) (lf 129753983303820)) (node (lf 1062970472097415308) (lf 131949449314388) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1974385) (lf 108856348950536) (lf 1974385) (lf 1974385))) (node (node (lf 1695919) (lf 117656804573268) (lf 909828290939273254) (lf 1695919)) (node (lf 34638307680279) (lf 112162400469046) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610110881991) (lf 138001460477960) (lf 122610110881991) (lf 122610110881991)) (node (lf 2105595) (lf 118759604551688) (lf 2105595) (lf 2105595))) (node (node (lf 85772310036618) (lf 7084369465202851627036) (lf 85772310036618) (lf 85772310036618)) (node (lf 106115691323553) (lf 126450683035706) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690034719) (lf 1130512368456482842) (lf 53332690034719) (lf 53332690034719)) (node (lf 3457325) (lf 972854491231846412) (lf 3457325) (lf 3457325))) (node (node (lf 1008911880453079184) (lf 1035913684256079900) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 127008023044291) (lf 117661166649416) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400242012121219110) (lf 138002266783818) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424615) (lf 96760244764694) (lf 3424615) (lf 3424615)))) (node (node (node (lf 73735) (lf 918834388602028086) (lf 8191246169420499304480) (lf 73735)) (node (lf 16040468655) (lf 8486511174787770613804) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 123152416637018) (lf 16040714439) (lf 16040714439)) (node (lf 974931) (lf 792721498568917000) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 14362402902) (lf 101166478917674) (lf 1204243)) (node (lf 9076653869361651925158) (lf 8412724203990356328502) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769431) (lf 1130500272888872972) (lf 66526963769431) (lf 66526963769431)) (node (lf 3252619) (lf 1071965570347876360) (lf 3252619) (lf 3252619))) (node (node (lf 88521223348365) (lf 85769020981276) (lf 88521223348365) (lf 88521223348365)) (node (lf 6644359235) (lf 868410) (lf 6644359235) (lf 6644359235)) (node (lf 53332690018385) (lf 1130525562998865952) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195205) (lf 720657306387398676) (lf 3195205) (lf 3195205))) (node (node (lf 6778298373) (lf 8486322023603420708908) (lf 6778298373) (lf 6778298373)) (node (lf 48933166948361) (lf 112158239785036) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175128777) (lf 1130514570432561222) (lf 16175128777) (lf 16175128777)) (node (lf 3473779) (lf 104465953177622) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1663115) (lf 123154631229498) (lf 855780690384781348) (lf 1663115)) (node (lf 4362477585) (lf 11543707692) (lf 4362477585) (lf 4362477585)) (node (lf 101553901283135817486237712) (lf 1080989262411546724) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859763) (lf 118753161674760) (lf 1859763) (lf 1859763))) (node (node (lf 10537312389) (lf 125353386246244) (lf 7969903263730184568880) (lf 10537312389)) (node (lf 94905178115550791936065562) (lf 918839882200645690) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123159866687688) (lf 1130507970007253012) (lf 123159866687688) (lf 123159866687688)) (node (lf 3244303) (lf 7010429357724455305228) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 900805694495195164) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 8265105220901695832128) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005191840) (lf 1130507971215212582) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244369) (lf 7010483405318030360596) (lf 3244369) (lf 3244369))) (node (node (lf 3288637449) (lf 11543199788) (lf 3288637449) (lf 3288637449)) (node (lf 99740291233317385855918090) (lf 126457528238156) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584194667) (lf 76968229961736) (lf 7584194667) (lf 7584194667)) (node (lf 3506557) (lf 111056043720726) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204357) (lf 85771235967004) (lf 7305793443383040573466) (lf 1204357)) (node (lf 24741897609229) (lf 918828887621337132) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 123152416637012) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856929839) (lf 909808493555515400) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1187975) (lf 112159246417996) (lf 999917870841004068) (lf 1187975)) (node (lf 1499315) (lf 7527172402059630149686) (lf 1499315) (lf 1499315)) (node (lf 1761367) (lf 137998104625160) (lf 1761367) (lf 1761367)) (node (lf 206716307144792) (lf 855780690384781320) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1269787) (lf 6715389547731715719196) (lf 891817185193279550) (lf 1269787)) (node (lf 864796144030826654) (lf 112158239719482) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321741) (lf 138003205521430) (lf 6510321741) (lf 6510321741)) (node (lf 3293473) (lf 7010456379322219577356) (lf 3293473) (lf 3293473))) (node (node (lf 53330676293649) (lf 1026906483659063324) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630687883331) (lf 918844282260521032) (lf 56630687883331) (lf 56630687883331)) (node (lf 13134604257418382426148) (lf 855780694075883568) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408225) (lf 84664811470870) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483101701) (lf 94567060422700) (lf 882806692772347936) (lf 2483101701)) (node (lf 3288719399) (lf 11543412780) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 117655797973078) (lf 6376005711) (lf 6376005711)) (node (lf 1657386792662171696) (lf 720660604922314760) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 2214731789) (lf 125353654517844) (lf 1071957877524906022) (lf 2214731789)) (node (lf 65425170161687) (lf 1026920777310175286) (lf 65425170161687) (lf 65425170161687)) (node (lf 9076798002144061571270) (lf 138002265882632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105565) (lf 891817184522125320) (lf 2105565) (lf 2105565))) (node (node (lf 18143888236557) (lf 8264961085922410414108) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197630113) (lf 1026943867054456890) (lf 141300197630113) (lf 141300197630113)) (node (lf 12913153249393488019486) (lf 1130525562596212762) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3522871) (lf 7231889365801174908940) (lf 3522871) (lf 3522871))) (node (node (lf 2885984291) (lf 10469851164) (lf 2885984291) (lf 2885984291)) (node (lf 8486466154191170060422) (lf 125357748158536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504007335) (lf 1130511271360757822) (lf 15504007335) (lf 15504007335)) (node (lf 3441003) (lf 792724797103849494) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1368199) (lf 963870384875814966) (lf 765703198936973348) (lf 1368199)) (node (lf 12819226791) (lf 123156845821996) (lf 12819226791) (lf 12819226791)) (node (lf 53331750412361) (lf 1080990361923141722) (lf 53331750412361) (lf 53331750412361)) (node (lf 811091) (lf 87966299193352) (lf 811091) (lf 811091))) (node (node (lf 5570224147) (lf 131950724382810) (lf 882806693846089776) (lf 5570224147)) (node (lf 1107989974220161190) (lf 123157516910646) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901719) (lf 1130512367516958732) (lf 8120901719) (lf 8120901719)) (node (lf 3350935) (lf 122052099571720) (lf 3350935) (lf 3350935))) (node (node (lf 720662262378037388) (lf 7527136358968959959068) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 918839882737614912) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738600517712) (lf 138000520839204) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227975) (lf 101165002047508) (lf 3227975) (lf 3227975))) (node (node (lf 6912663591) (lf 100067101294636) (lf 6912663591) (lf 6912663591)) (node (lf 12101460473106039078920) (lf 1080976068271882316) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15436906696) (lf 138002265931850) (lf 15436906696) (lf 15436906696)) (node (lf 3424633) (lf 118759604551702) (lf 3424633) (lf 3424633)))) (node (node (node (lf 81000833945388945089052676) (lf 1105978) (lf 972874282441244708) (lf 81000833945388945089052676)) (node (lf 91882494649641645491191824) (lf 100061195747382) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5839167571) (lf 131956697071716) (lf 5839167571) (lf 5839167571)) (node (lf 958565) (lf 101166210138120) (lf 958565) (lf 958565))) (node (node (lf 5838725143) (lf 15301959780) (lf 891817192172601406) (lf 5838725143)) (node (lf 4362575917) (lf 1026926274868150330) (lf 4362575917) (lf 4362575917)) (node (lf 15034163400) (lf 137998642053140) (lf 15034163400) (lf 15034163400)) (node (lf 3162391) (lf 666609716033650700) (lf 3162391) (lf 3162391))) (node (node (lf 10805829787) (lf 918820091930968092) (lf 10805829787) (lf 10805829787)) (node (lf 97926681079912863791333380) (lf 12885639232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 137999850012710) (lf 1859683) (lf 1859683)) (node (lf 3424597) (lf 8191075026037589147668) (lf 3424597) (lf 3424597))) (node (node (lf 1400875) (lf 7896071249239915102252) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 1080976068808933452) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584194661) (lf 101164465094664) (lf 7584194661) (lf 7584194661)) (node (lf 123154362793995) (lf 720660605190799386) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 1204359) (lf 10470121500) (lf 891800691847495712) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 918828889097732140) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 125351439925332) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503516619794991923246) (lf 1071938082556772360) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302667) (lf 1008918476045942860) (lf 7969759143044550311974) (lf 1302667)) (node (lf 12282388627) (lf 900819988146356278) (lf 12282388627) (lf 12282388627)) (node (lf 52232641470535) (lf 16844505096) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007675) (lf 96762392346632) (lf 1007675) (lf 1007675))) (node (node (lf 50031738740763) (lf 7527046286976412385308) (lf 7969885260326791331908) (lf 50031738740763)) (node (lf 35738356162593) (lf 126450682986554) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241755165) (lf 137999044345882) (lf 6241755165) (lf 6241755165)) (node (lf 3457321) (lf 6272613637970259607564) (lf 3457321) (lf 3457321))) (node (node (lf 123708011454623) (lf 10469720092) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217821735768226848774) (lf 1008916274136907848) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789637) (lf 1130514568956166192) (lf 15369789637) (lf 15369789637)) (node (lf 3375461) (lf 747685501624123414) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630618117) (lf 1035922481355735084) (lf 999900283084193824) (lf 4630618117)) (node (lf 4228243499) (lf 117659287601196) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 125358687682646) (lf 7449731147) (lf 7449731147)) (node (lf 17248952559) (lf 792718200033984520) (lf 17248952559) (lf 17248952559))) (node (node (lf 3288473609) (lf 688139) (lf 891803991053746214) (lf 3288473609)) (node (lf 11437512780695877238806) (lf 100063611879478) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108007568621101254) (lf 138004682096648) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 17248952513) (lf 909834881834975240) (lf 17248952513) (lf 17248952513))) (node (node (lf 33537050976269) (lf 100066027552796) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027619828400288) (lf 15033172026) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123160269340878) (lf 1130496975696117792) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277119) (lf 882806691430170636) (lf 3277119) (lf 3277119))) (node (node (lf 11476983971) (lf 819749694074175532) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 13422641224) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 1130522266477199422) (lf 16577781927) (lf 16577781927)) (node (lf 3342703) (lf 999890383049900054) (lf 3342703) (lf 3342703)))) (node (node (node (lf 598025) (lf 100064887128118) (lf 91264834125860) (lf 598025)) (node (lf 1450033) (lf 125355869110316) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 16107044954) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056439) (lf 93461307228168) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 1138778) (lf 1071957878195994672) (lf 14161191059)) (node (lf 34638710399003) (lf 1035927977907241014) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426865737) (lf 1130534357749841932) (lf 66526426865737) (lf 66526426865737)) (node (lf 3383707) (lf 666609712141336588) (lf 3383707) (lf 3383707))) (node (node (lf 990879889489035404) (lf 8412580074508629049372) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15235375299) (lf 112163071557696) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212065) (lf 138001997414436) (lf 123710025212065) (lf 123710025212065)) (node (lf 3490121) (lf 6125012668180596998164) (lf 3490121) (lf 3490121))) (node (node (lf 819750800901554310) (lf 94563637608492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564270277) (lf 8855446073854818779212) (lf 14564270277) (lf 14564270277)) (node (lf 61030211084331) (lf 138003205521488) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539321) (lf 999903577189629974) (lf 3539321) (lf 3539321)))) (node (node (node (lf 112710479126669) (lf 1080969473014235200) (lf 111063023042596) (lf 112710479126669)) (node (lf 106114751766673) (lf 1026920777309962294) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107586627) (lf 131949449314410) (lf 6107586627) (lf 6107586627)) (node (lf 8121147479) (lf 91264834125832) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675913) (lf 15435874315) (lf 107764488208452) (lf 1543675913)) (node (lf 35738356244535) (lf 105561169854522) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909905947) (lf 137999446966294) (lf 52232909905947) (lf 52232909905947)) (node (lf 3408153) (lf 693631310174011404) (lf 3408153) (lf 3408153))) (node (node (lf 14966579355) (lf 918820093944234012) (lf 14966579355) (lf 14966579355)) (node (lf 125907840344261) (lf 123158187999296) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181492323) (lf 1130500274902138922) (lf 7181492323) (lf 7181492323)) (node (lf 3359063) (lf 828753600833699860) (lf 3359063) (lf 3359063))) (node (node (lf 90067113590792198824411146) (lf 864785693569187884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113263322349706) (lf 1035945568885194836) (lf 113263322349706) (lf 113263322349706)) (node (lf 7315693613) (lf 76971182751752) (lf 7315693613) (lf 7315693613)) (node (lf 819740903416971292) (lf 7010483408616565243930) (lf 819740903416971292) (lf 819740903416971292)))))))
set_option maxRecDepth 524288 in
private def p36657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33c06a871b1a4933468f286c700061b2c8eb91f719a11cce3998092a3ef08548f6c6b10d5e19246d8863314d9479636380031b2a1b2e8eb91c904ae015c35982c510720c640ef809f015a05840c0817d005e06cc0ad83ff23ca1b2c6a08d27199e355c6bf8da51b3e04dc280821712451b2e02891f723da1b2c1098215199147b602891ed1ac147de359815b199a35546928d3f1b12363c10d81370a02248a8f2c09f2392479468251f58fa21be28f9c6f90fa21bba399c6f304ee1b4e3698732a3e347bc69b817319f947be0b5816f1a3147ae2f28d10a3d3018c0328d24a383349c0b58d069b6b01a40a791ba8def1f8437b40038006095c02b866b1b6a077a41ac4a501f5000e358825700d2478c11586c7003200ac017871b23d602640568161030205e4046808907fe1004099883500561c6c0d986b104ae478c1158065048247a4028800323da349c6d28d9f01aa111428085e507de470409251ed83de084c65b86cb8482019421f85e5148a080439186cb0dda024c0618d1d0a02353a001cd571a3e34ec6b28d6101aa030c00151eb84ae0c641628d591b2a07bc65651e98d62095c8f1822b23ca479e18c82c51a114796015871b005e02b40c083ff1a0e340467e8d111a32084c2f28501148920d641a8d049b6b0b141514d5d9aba32941e18d5e906b34fc6bf8d251b1e3624061823b00c60354001c4450a02000a363c6b1106a1b1c03491db04ae36d411591e3837e083a6dad1db23be36d28f0c5a50741477e19491dd858a0c428edcd671afa07ac65f51d985560c428e7c14723791b1e363809f239d1b1e41a86b10d8e08ba8e7c83523ae09348e78314a3871f8c38346c799be20d48eb91c51aa202dc8e1824d00c208441078d67005600bc01e871b1a7204dc03a86e10d8e1c148ec8315015a06041ff8de71a36377406a85010249476641a91cf23af1ac411851d583da35f28aec4012306107c6ea8dcd1bc6015421a8343077e47346f384490a8a15242a5849722b9474e3f08752a39b10d402a816f01261bac37786c70d9e1dac3ab846d0a560e623b2c7070da31f8c3764003824a1c1c38486cb0da21bb43b2809300060faa8e2c179049a0cbc18a4835906a36d28e0c7090f761d928dfc09323821c4a8dec06b025946d68de813700d2337a51cc66b0cbe015c16991b4907305e419583148e3705f48d746fb8df61eec38d4835a37e28e416c88352392364418a8099050e20e28dfc835239236441268838947320d48e48d9106220ca441ccda70426359a41ac835147236d416c8839063128e641a8839062920d68e688349073095c1268d7d1b4e07a46b34835907220d48e291c91b2219a432f8099030205f40bc8de71a3634e406a91bf1bba460c6ea84c1094a28e28e8c7f30f954736334865f030205f46f38d1b1a7214046ee9183239a37528e7c3291b69473626084a5147d472603691c8a2d701bc8b5471d8da61c723dac7e90f69472e38e80930da61bca8e4c253041547168e28d3902d6346a8e3c32b062147168e18d5102c201ac096814519f6346c07f8cbea387059468d51c18fc21baa8dfcd391aa246f48dc80630a0229144f181fb024a1c1c36586ed012603146f151bd826604d409b8cfb19be46ee0228088a373110421e91b79baa460c6ee51b5814a029c18c51b383de359a8d8c09901360c623e2c6370db31b643e2431380b20d4418951af80d604c2189c6690cbe0ed41db844d09750c4618980ab062146b612d862d0e6f02b418a46dd8dba1cda8d5c1c1038619ca8c8c525232146a60e882ba8d2b123c3bd86950db71b6c3ee51a78a3206342ac51a58cfa1a420a0c11d0281465e8cb87388e870a5c15246df8dbe1d0a8d1c27114b5468619182bd0e861cd63f98734a33f155c3ba87e90f2d467607c82bca3371c343bbc7d90eed1c0636d8700a333017c26a8e328f0b1fcc3c251978fe61f4a3bfc7f30efd4656142827d0161464e015802d0b2146460d0807f02b5463e34384d104eb03e4254420784a6081a0c8c27503220c9a8c6c2510411120623c848106ea00443a687e10d89462e348855723131f5c3ec8798a30f19e426384770919461600b802d07110fde1ac83f6a30701bc223835907fd46062da8672a2ff1af42ed517d813a02b40d5517b80b20ed434483b2a2f31d648bbc7bb0df545d61da85b50b7a19ca8b9c0a3015200c28b8c6ad0f461f643f5516f80b2111c1d9516d80de32f48b5c44907fd45a622880b0a2cf037c24451658a4210aa8b1c6610cda12ea8b0c17b0a811e3621984708a6f10dc23885370ed61f843c641b18a4210ba0d6c1b1013206b28afc0cd06620a3a8aec39908da456e3a987e10ed512fe127862a87ef01bc22383f6897312fc33184b8a2b31abc3598574a2af32dc2808cbc8a8705ec0d481ab0d82157c35d453f8a8602b429f51558ce20a8a8a9c6ad06421f9c3f48744a2a31a042748694a29f1834334914d8a4a1aea8a5c50522931ab43c291478fe61f928a2c2550415450e33a86930b2e45063ea87a18fd21e82397c21d0d5a1cbc3e387eca27f183489ec5210d7544ee34e851107ce142289cc6750cfe135c34a51378cea1a0434a5135a26a0bc417c8950a26b258c17a8afca2670be417d8a00a263258c17b8928a25f17ec136863885d71a7c14a82ff05e20baa348c6750d21) (ReplayFast.packedGroup 6 0x34e269ad2bb258e07ac69a52c987fe3582963c1eb03da19ac32f8d57238a0cc416b82daa58b039415352c185ce36423a8c7d10ea14aee6b692c125754b0e320915ea583340c0818d3d238a20e412d9236a57f0b9c18652bd8e821d6a95dc66b0cbe340c16b810305b634f419892aca5730ca495bc641051d4ad6034822304154ace12792b18c8218a2957d21101254ab692d8d6aa5571bb4049476585ce024c3b281229aab4a9c6aa52a99afe0b9c6cc52a780da4a3a952d293064d4a2e33582a2a4d303fc9344d4da5163532951c2e7024533b607f8ceca5430b9c0ff529b8a1a11f42958506a52b05f4948c24d06294a1e03281fe825b01ac359824b050e0264065812d235e036c0af5275821a041c670526b85ee099c19351e399c601ac33591e302ee04b40a282a6a3e3092410751e38a62478c16c91f08e771fa439d47278f761c9a900c06b025a1acc8d780db02be01c490051f199c614c4335865f23e20b42900d20119c249a60848cfea3c7338c298806b0cd6197c358926924d604240818ce124ea478c683526b80d619ac32f86b11a8233fc07f8ce524b2478e90d80db05ae04c4125809923c608bc143526983de34d669d81031a01338e65092871942338c9348ce30a6219ac32f82d905a1338e69a929500b60174695805f009e4a446718cfd24d6040c1258d1d019a0a3c143862f04224a6c0d781a90a96158c099814f1a6634dc662843708e6018403a929f8ee24a763a086e8a53733f40b8865f0cd2027c0bd91e31a6e34948f4823f253634bc26084a518894a6e02b91831a6210f404986ed0de61f8c3c987230f7a08040d981e10b4a171430f8d38a52b471468e810319f934d694a8d34a533348494bc1eb1a3d1b9e39487930dcd4a560838cfca5271f5c3a346d78dae1dc2948c0e525014a3e0df8251041d4a361e18d2ca513092c0ef52738d2646fe35687d50fd21f9a38fc7c70e3d14c69409273169e4a24035921b01b604bc8d78133028a02ac0b0817f0a6246fc081805f15ca241432f866901f20acc6228bbf1a7a13041d581e4a37f1ac464b8ae50566329c8f18ca5195208bc10b8a688a634a2c6a68cc319fe346464f8061016e013c02f8531188a2efc2768c6b0aa6344a298d26f15ca0c1462e852b0a6246fc0cc528ba51633fc0878c9ea517041c0828ca29a9b345c6a6810319754a26939926f24da33f465081031a5234741989287a50a349a34ac67508f2138c28786948db71b6c3bd528583de347a941c32906214a0633582a6a46f48dc6b5527d8b8207923c3c7e90f0d49ce93e8b89121219ac93982a701ca4a04695832b24ea34740818ca0a503036c92c812f1a1605146a28103195d49ce33592731b5549fe1388320a4fb0c6c188927b85b636aa3ebc7d90fad49e63798092a4ef47148eb527599fa496467047758fd21dd2939c2a524b234a2938c3ff1b7549be18d87398e722d3a5a6c633169949b639c8afaa4d73484695866b0cbe33f416b82b30e722a02934c3291a511ce657282ff17111b7e19086df0e71499e2308b12a4cb069419e52638d5e1ac43245261a44e36ea92fcdbb087e370a926c06b249949760be8318a49b0834105802b015646ba90dc06b01b6052c0974db5819236d2900c10301fe33948e78cc0a3e3496415251ed9a4a179469847338e661b1c90d825f23d91cce90d87331ada07a46ac5157a2ae3282399c25b2402486c51c91c90b76189431681e10c5e10c4228802b0e3647a48f88315063634240288d811b6208d40638732a403096c90d91c904be1abc056816102fa06040bc862d23d20cfc90085c506220aac5028dad1b661104130826f1a1234a4252923381aa47ca918c235046e35a28f2c4510a8920d60288d8f1b0e47940b98834a43748f490d82c52465486e91e825f246e493412d8839244a47248f4831106320c6c05681810c5a18a431785bb1a0635a490d8d7b00a208d43998441087a48c2926c25f246e096c0be924ca4b707bc6a9525981b61c6a92bc099013e46ea92ad25524ae330409a8cc4a4af04f409b8ce2a4ab339468e8139198d494e312862d0c5e10c4399524da49a0c62912d22519fa058c67f52519a7e0594682524984be4922927c20101261b44391524d85b20c52925d1831bad492691e9236a48f36248c18d86a48b06e42d581d8a4871f4438c52419a0a33a407f8ca8a47f02fc05c8c96a47b07a40f68ca4a477086c10a8d54a47332dc8c18cb2a46f000c91952358bca35d2919cd5303de329a918cd75230635ca917c4391aed47ce028809323e603ea916c0c7012548ae3f98738a45302b418c5227a3063742061c0c3017e328a912c16502d63472911c66b0cbe05e441c82d3063148866ba85ab1b9d487e3f186e2a43b348469885ab230634ba90dc0c71aed451e32e86ad228e1f2a8e8c5970f3f19748e8879ea433184c62e52178fc61c8a90ac1a5067d484e0b18137012601dc908c6eb0fc21b82907c0470119483621f84431b9d482e3ad86d781261b5c37a46cf8d9e48263778092a40f024c1cd86ef240b1f443ab520380a601546b952018d5e19ac32f82d3067e0c428ffc34b094a0e828fec02b041d36561558d95062147ee8e78d409b2b0cac6ca51f9887e110c668cd9f23063672365d1831ba5000e00191d723921b1c3658cd11b0147de21c8d8aa3cb)) (q (ReplayFast.packedGroup 6 0x197c334817b1a0e13049728da4856f354c971926d24d2354c95391e9009e000c993926124da46cc18e82b6894f0b9c580431d887e178215bd2691aa64a9c8f48003264e058402780930de21eec39f82b706120c740f78d54863b49a41739284856f354c9538003264e49b493491e902c202b404f804f26260adc69c8d51258205ec68d8de701aa46e404986ed0dde1f8c3e887070eae04a42808ddd23060ffc6ea834106a612941cc83c31b990ade02792691aa649b400192a7264e4c4c18e91e902c202b404f926f094e177c2f285e30bc2024c37787d10eae0adc9808d3123060ffc67e8d2f06820d4c252928d0731178696f844526610ade1738b3524da49a46a992a723d20584027865f0d3219a404986ed0dde1bc43f187d10f761c1c3ab873f061a0aac2f091f702f60adc06a81230a260abc27f847d25f2376a8fbd2a70d6234ec115821313dd0ade6a992ef1a210abe15b82af228d1786056809f0cce1ac433b8c95168e0fec1ff85dd86fa168a253d1e902c2197c34c86691a7e349464791f702f6024c6828d8f0dda1bbc37880d50fc61f443dd87070df21e442508d89248e460c25284c101f60bfc59444a181aa14042f085dd0252049429a853905ca146425384a1228d49be8f4816119c649bc15593331a7e47dc0bd8d051b1e03548f984a518ba1404923533385ce2d3a998c44302f61b2a995d1831bb54c4e95391e924c34a5c6958dc31b06370468580d5262647860b0926101261bbc3e887571b7647848c182ab1b724b2625291f2a4e3354c9538d8324d247a4056809f009e00dc0db801104020d042f29270a4db4cd413893311aa602b4055862900061abc0c2833d266a09ac953932724d21ac4999926d1a723644115932aa4db354c05680ab014a027c0f7933903be3554936802f0bca4b2299cd2691aa64a9c8f48161009e4ce404986f10f761cfc155830aa67318545c4533784ce2e3299acd53015a02ac998862900061abc0c2833d171a0c7c999c1ef1ab54cc635786b1265e1922906d20d1baa10ec6ee532fa5c6354a996c6eb01254cae18f932985ce2762993d3070472360a992c5b91b394c8e9878d26a6430f1c239531f85ce2caa98ed31d048a091c6b7531d9afa090c6e1531b9afa07ac6b3530ba61635ea365c6cb1bb54c6669081ed1a4d4c5e0f58cc8a5db16ac97642b58b5635da156c2b5055a451a98ac5e516614c4e28093118bca31726a9cd53259f4b3c681530f815a02ac958530d8156027c0d981b9041e341296fc43f08864b7a39ec7190fa21cf418553098bca360a94bc17b030235126a9d2971aa6040c05581eb1ab6488c69d47cd8fd21f3432e52979aa6040c335865f05fa0b5c94b9309261707ac6b2530982f607ac69d530583720b9c981c21103fd4c0669b817b1a394a5e1598243252e0bf4934852903062b340b0865f0cd2018c06a8501150e047449f819d15ae14ac2968ac723e61304060924a9aa7040c93480ad0156027c335865f0cd2348469e922302f60b5c6b78d7b1aa64bec2808d7523060ffc6b984c1005e12941078d6905ce2ca297dcacd05fe2cd26a9c1031a7a05ec6bd80ab244635bc335865f05ae49a469086691aa635a41738a87166a14046ba80f925f3460c2608b289aa7040c69e817b1af602ac9348d21015a027c107802f07fe354c6ba850116ee35b419892f8a5ef07ac6ac52d7892e152c29f52cd823a26da94bd29724d305dc96b92cd25f64b340bb817f015a02ac9539301118e4bdc93448c78d66197c357866900ca019c69f8d89248e460c25284c10ae2362c2a988c6a4d34a9c966817724d2040c69f5269a59a05dc0be8161013e013c9819269020635149828ce5047e00cc06d8093025e1bac09987e10dc201d410b8d3aa60f08fc11a8d98a60b331c90d8ce4a60705dc96c5301a59a05dc0bf92ff8206353a97ec0ad015610ec21f8dd31bce17162e2862ca5f7040c69e52f983de35aa97bc445086e11048dc92f58c5a17146e852f3848e36426aec0ad013e013c6b0918307fe357c1a08353094a35741cc51e1815a02ac052809f1b76460c1ff8db9005e0d0425291e103cd4bc60818d48a5cb129459452cda5ae045c8f1817702fe05f40b0804f1a0633fc6858d19254e02f49668d0500ca08fc04986ef0fa21d5c97282ab25de34442f292e31a354bbe05680ab014a027c027918307fe343c017834106a6079c68685a525db0f0c1cd52eb8b4a0782972c17f1a324b340be8d0b25ae340c9538d05047e05dc67f80bd02c2013c03280930de21eec39f92e51a0e0c7c18552e98aa611ca973c30b0c5e0c6c14752e582fe3464966817d1a164b5c68192a71a0a08fc0bb8cff017a0584027806501261bc43dd873f022e478c05680990156027c35892e31a3617941858d1106360fec1ff8287005a08bc043812ea5c702b405592e18b7618b26abc1eb1aad4b7622291b8a5af05dc0f5817f25ae05f4335865f03a20b5c96e52df9a92460c6a352dd9a761acc3578d651ac615c42a98ad6a5b71eec39f52d9817a03046a552d782fa4b3c15992d583d6356a969c31b25a3084414352cf83d63402966c43d088234448c18d0ea597040c6a25261887a10dc2209260a57736641598d06a4bb093492e4d35a57607ac69a8d588da3004404986d10d911ca63c98728a58f190431252c1a582) (q (ReplayFast.packedGroup 6 0x491c21f8d9099c349540c08d53254e4cbc670926fa51a4cd2670d255265e0474099811924d2354c95391e902c2026404f804f01261bb43f187070e461d8c9779257230633846a892971a920fa42f283ed040610040398211011e331a670c11d026649a46a992a723d204d409b8103269a338292bc1331a8e04d409b8cf319ae495c9818d5ea4ab495497f8d18a4ab14046b2918323ef35248f0c1031a21359608c8d470206343a66ac0ad0156335496e8dd325fa4caa66ac5c51ba610dc6e845e19b7237048c185011b75060e92385011b1d04669348d53254e47a40b0804f265e49bc08c8d391a4a495412080928233060c08c8b3519aa49c40c1926f265e49a46a992a723d2058402785e125c6024a686c0d51a091786686818399aa4cbc1c98d53254e197c334818502f205ec8fb8d831b86478468584c1094a36ec2f285011869046608c8cd524de4cbc9348d53254e47a40b0804f250a1784049933d0726197c33484c10306359436345e199aa0adc9348d53254e47a40b086ed0fc61c1c09280d50bc2342a942ccd524de4cbc9348d53254e47a40b0804f250a024c971933d83024cd66c182411b854b8e6a992a724d2060c363824125bf4b8c69f528599aa3434938c181252e350e0818d0a9a1b0adc6a992690306477c6a1810324de354c05680ab014a027c68c85011a220ffc94283531a1947869348d53254e47a49378161009e33549978dc31b06090404980ad0156029404f8ce587fe4a141a98db682333354997839324d2354c95391e9009e197c334811d023233940c2817902f647dc68584c11b06370c2528241186a17948f04d658482356e6828d8f1a13129461c4ce599ca0adc6a98d01a3be350c0818d0899cb04cc66a926f265e49a46a992a723d205840278d831b8635141208135026e024c6778cd30dda495c3f18d5b04221b24391927099ab49bc99792691aa64a9c8f48161009e4a3404986ed0dde1bc43f187d10f761c1c39187570f224954672817b1aba33546b28123267a002c06980d503fe33841088db51a02085c6614d6582f6354c95380ad013e013c17392df1b1634146c78d89078e12941ff83410731357659a82e71a0a363c252853899ab04cc9348d53254e47a49378161009e4cbc946809324aa33940bd86ef0fa21d5c37687e30e461c1c08e933d19aa359499a9341042207fc6ae81b71a014d060568099013e1acc3588089011e006c02383ff08494cd6334865f0726130499a92e519854b4e155830c9acb19a432f8393098201c409c933525ca338266ac0a5015602640b08d5324d24a9c8f482b724de4cbc946804f01264954672817b267a4b4c37787d10eae1bb43f18723015a027c35986b126924d0c9a693451aba084492b8cd5268210aa6aed2691aa64a9c8f481ff040606dc6b38d650bca35729a4c0ab1aa60adc9979269254e47a49378161009e4a34049925519ca02643588071045e4d240cf8286a69349a46a992a723d249bc0b0804f265e4a34049925519ca1bc43dd873f035a0c6c184533d8cd2197c1c984c11a0a4b946c75255a4de4cbc6a99269015a02ac052809f26260ffc94283531a5933966a992a724aa33949348d53254e47a49378161009e4cbc94680930dda1f8c391870705ce048c006800b01aa07fc108933d078e344a977cd53254e49569778d3e99e310041fd4ce5a4d2354c95391e924de0584027932f251a024c37687e30e461c1c15b80990156029404f813319ca4d2492a934f05ce4b4c094800b01a607fc6788211008e02229a7cd3f026a33a29a4cce5026649a46a992a723d249bc0b0804f265e4a3404986ed0fc61c8c3838099013e4d3c173812926920034005934303fe0844044933d078e336a9a7c13324d2354c95391e924de0584027932f251a024c37587e10ed6026404f8d8b1a7e0f1c09b8ccd008a022c200818d08d94d2e200846c99cb354c953926923d24cbc946926f02c2013c04986ed0fc61c8c08e934902664d2c9a78cff01fe33929a7c135020633829a5d2691aa64a9c8f4934d0206331c69f934b1a754d366828cc31a024d2e92b9303836e4c0a9a4c1371a7e34ec0db821703fd4d1e2a98b3ea68b02b404c809f07f6022c66c850119b94d0e6a992a7265e4a3493782b724d247a40b08099015602940248045199a4b4c66a534186a60ffa99fc4a3228d4cf69348d53254e47a49378161009e4cbc94680930de21eec39f86ef0fa21d5c15b8099015602941cd933b8b4a0c1e0f2828705560c6c18352d3809e024c37887bb0e7e1bbc3e887570dda1f8c39183c306860e6c2d281e103ca06cc15581ff25a60c1a99cc01903c14cd668c8cf919ba035409c8122a66719a4294865f0726130459a8b290a024cc62528d10a627354c95392692603478c97cd1ed1a714bce2f283f0a5df354c95392e38206341296fc16102f634146c784a50a0214e2946c23f25e54a1637787d10eae0d04017804f07864bac1cd526fa65e49b622184351bc549861ff8d88a3ef4a5c6e081791a9d46e68ef8db28bc3477c68442b79aa60adc2f08d9925c6000a2f0cd53254e0adc6bf92691a4e0b9c05680ab0bc236748c18d9f0b8a369c8d9c5e5169d350617d914687d308fc173800d001e04a41f482048bc349a415b8d271aa64a9c6bf82e70bc235040818d069aab00bc0ef45e18726) (ReplayFast.packedGroup 6 0x4952981c073089e374c1e3834b013a028c21980c1056e018c027816d25ca363c11f80930dd61bb437787e10fc61f443b587230eae0e6c2d286250c5e483e237840107ce100c20282031b963374108920e9b37013c22086cf1b35333e05f80b5199d366e027875707360f0c6b881ed1b3549a61fd83ff08020d0494b407380e609641278233015e0284280808123060fec1ff8401068249a297ec16f00c6013c0608437252e024c6e286eb079a1f848e6c76b08dd371e6bb886f83da3682040d30b1b3d01ce03982b702321acc35891cd25fa18a4316886f00de460c1fd83ff00460d4c058842f0102032c2e7930316160f1c51cc3c31b8d21be97e862d0c520adc039850102321acc3578dbb1bae0c5498991c5147215c46a4855310dd4c4e6cf85bb261707b46ba4a39a32a0ca451c52fd856e1404227844b2666373a8e6c50102324734314862d25fa01bc1fd92e307fe10046c58d83248e008c1a08315232a4a5c6bf85bb24614bf608c8dbb1b120c54036928f041635d414081ed1b3d4736051844b1aa63622039c1190d661ac48e6823f00e601bc8c1844b07f60ffc316840100460d041a992fd016101ce8e6823f0a0205bc15b8063009e49546eb80d5018210dc04986eb0dda1bbc3f087e30fa21dac38387230eae1c6409180730c5218b431785a524c2373c2e28d75056606e40ec40739bae10dc05180a9013a113c6e783c719b201cc0ff51cd8a02497c8e6806f0896008c1ff52fd885e032c2dd9269a4d24bae6b992d983da3672934d2971ac7358c0f58d76a4c310dc060804f078e11cc295839e99b3013c0d9800f03720e6c9758d7480e704cc35986b1042201cc044808f008e1092039c6b30d6210ac66c8073163146ee099809d014604d409b8cf5237633628e6c50124be4b8c9349246856f0adc8e6825b25fa37028e6cd1925fa37040818d4f107236ca15bc2b700c64984037844b07f60ffc200834125b208cc12d8dbd239a178296cc6b124c201bc22583fb0d660ffc1a9842f0682008c20092e323060adc08c86290c5a02c40648081019601fc2e792df26064b646b18dbd25fe3682981c5e11abe367497fc2130e65498615b850124aa36ec12d81031a9220e46d742b78a020b9c15b8021003a008c05380a9041e498297ec2e71b1e4bbe03692e5a51e4c2a96cc11d078e4a5c0fd896e856f140417392d9030601b494782b725c701b412a820f005e112c1ff52d985ce49a2951c2551b1549a628081190d661ac492f806f08960fec1ff8401005e0d041a9842f24d24a5c6c58255041d4a5e03191cd81820f1c8e65269846608e4058820f019635fa92fcd891acb01b46a9d28f056f35d4157c1eb1ac104669348119018234cc15b8b35055e05e408c80c11aa60b9c6de4d539aa604640608d5ba54e362a15bc2b7023203049138dd7055e140408c80c102f63782686cde7094a346a66ac6690cbe0e4c2608d5a856f19a4157817b0cbe0e4c2608179023203046a992a71b16344c6de82e725ca3782157d2d90233354c93480ad015604641578d2f2306171498942af823249a46a992a723d2058405680ab009e0abc15b817902f6350c66a80930dda1bc43f187bb0e0e1c8c3b1879124be17146b28125252e34326b2d25f23064a8c6b2925701aa04a417392cba62236ea6b2cd1b1aca370a951c699191e360c9238d051b1e364406a812918ba0bd4250525f9a1e361c6dc8d6581aa0fbe1738128856f0abc08c92691aa64a9c8f48161015a02ac02782b70302350c99783ef1aca460c97792970e0e1f8c376925f01254a5e092812701aa0b9c68543efa65e0adc0c082af02324bbc1f792972306497e8da925ea52f37549068d558872489a1f7d2ef265e02ac0568d5302320adc0c08d43055e49a495391e902c2026402780930dda1f8c38387230ec635541f7918324ae035409482e72595495e6858d1107d24bca1f7cdb905ce495a15bcd53254e0fbc99780ab015a04646a186c704820adc670d1df1b010fbe9978d53056e046466a82af24d24a9c8f48161009e024c68086f10f761e4437687e30ec61c8c38391e902c20fbc0938125001a33841738db91b86460c9798dba99c31bc43dd87911a7e363c29a85531b150fbe0b08099013e04cc6708d55236a36e46a29183026a04dc6dd8cef19a6179402283ef0802022a8dac2e7166935566a88dc3236a0b9c1088129001607fa670cd3f1b1e063429a431d8dea024a157c11924d2354c95391e902c202b405580a5013e013c18e817902f617846a1818319aa0b9c04986ed0de21f8c3dd87070e7e4cbc67091831aaa495415780d502450abe17386990a2649c46ed8c9509fe2d3c184830d0bbe178c17c82aea4e30b9c8d952559a3214046884d559bce14048db4ce1a54e060c1738dd30a02373c18683ff0556355218ec1191aa602b405592550302350c6708d65230617149388103063949c668d843f1a2147869538d870b8a49c26a1cd43047e09046dc85c51b85350e9538d831b0e17149464ce199c249540c0811924d2354c95391e902c202b4055804f01261bb43f187070e4647848c185c525de350c091800b01aa08148f58d1a9a874954977818105ce350c6a251e19a1e361c6dc80d525453386670932f23c20c7618e8d50a3c3046494b8439087e489c8f05297a36e4a162198de2a4e3)))) (q (q (ReplayFast.packedGroup 6 0x460c33385c925ba05bc031804f01261bbc3e88719266a4bac93e92dd00c605bc3678241009e024c37987930f7a1bbc3e887570dd61f843b584f909fe1a649a085ab24c22d2c30f81ed0bde0ba41708c911acd4d0691b8d6ea66b01cc96e806302de060c6a986cf0482013c04986ef0fa21c6437587e10ed6197c15691830cce172435986af26824cd45a58b4f0c264d146a3cdb9238a351c2b89346a68b0f1c2d592e91ade471469e533580c605bc120804f012613e427f811d05d20b8499a933ea68736e418a83291b594d0693e8dd0a66b1bac3f0871302324cd46e1cdb91b8647142a98d46a67f0464934cd6f24d20c5299ac6f30f261ef437787d10e321d5c1208119009e1a640dc85ab262e0764649931385560c6293ec2410232013c6bb8dbd037216ac18c82ab03b1370e6dc8315238a0c6c0cc8d469aa701cc32f82ad2306199c2e4818302de018c173823f1b862d2c93e80c11aa549f65a7865f2306199c2e48b4b0c262d4435786b10c924b7402780930dd61bc43f087bb0ed61cfc1868309063621dc03781190d661ac493e83fb07fe02c4978c353019610ba93ec65f2306199c2e48b4b25ba027497885ab24fa35da978c1d71ae549f65a78613023216ac1e3847325d2152c0d78d3c9b87370c0608de29b8735f411f865f2306199c2e492dd009e024c37887bb0e7e1f3e5a581d70619060e03987cf03064a9c6c18003238a4b7a0c1c7cf0306370c129824922bb35bc0f68d989b87060c03987cf0d9e0ab408c915d1b864c7411d8245062a35ac934c3291ad9370e037820f005e0ff4200820b0422197c8c186670b924b740b78063009e024c37587e10dc24ccc978841f256a4c4a6a9cd770b563742367c6c71b85060e3e782ad230601cc96e816f00c6013c6c88d691b0609140c1915d0d9e49a20c1c0731b2235a41228183055a01bc05783fb07fe10041a08d52a4d31be408c8319055620d468247cf855a01bc3e780af04660fec1ff8401068249f49539268a4fb0ab403787cf015e0ffc017927d04924cd4106533d817e03046d0533580e6197c15691830cce172403783ff06a60fec94b93138d661abc358842f0c92021c989811d169e2d2c3098b50a52f35f40f68da6a4fb0ab403787cf015e0ffc1a083fb080208cc934c1831aa74a5c6c547cf855a01cc8ae8d53254e060c953928d00de13e427f85011b160b9404e926885cb4a9c6c583c725ba018c0b7804f251a024c37887bb0e7e1bac3f0876b1b221abc35882e50616192493e8d7e86174a9c946830906362c2c14785cf06150b969538d8b078e4b74031816f009e4a3404986f30f261ef437887bb0e7e1bbc3e887570dd61f843b58d91191e1a6435786b105ca0b7c98b85a50b4e16a432e87cf0f8e1ee418586491afe18cc640846f0be617aa185c05700de07940f082ab005e0c2c1fe831b08020a3c317846ea62f187c30e85ef1acd457605f80b50182362c6d092b519b5354e03982fd263a197c15691830cce172403792dd02de018c02786af0d62024c37587e10dc2354c8ae820b041e084401783fd08024c5c08e8b4f1696184c5a88649256a4bc4999c03300f14c5e2008211009e024c37587e10dc2197c33385c90d5e1ac403d92f1256a021c3249313937626dc30989b0a5e34c5c665515d80e64b74031816f05fa4c7402780930de61e4c3de86ef0fa21d5c32f82ad2306199c2e484f909fe1a640c18c8f1ad216ac63d8b4b0c3a0b9416f85ef1b16359e02783c726060e7c1a7933e9aa701bc03181191b22082c1078211005e0ff46b3840122ba00dc03c8cde856f3774333865f25e10ab6039850125ba05bc031804f1bae0304156823301261bc43dd873f056e36246a98dbb04ae09340404d538a02375c6ee86af0d620b9c6a9824b2625354e2808d531bb94bc62e48dcba4422d2a15bc0a1251e092404042ad8a02375c06080731bba13e427f92dd02de018c08c804f056e35946c4824101261bb437887e30f761c8c39f82ad00ae372c6dd8003238a4bc492a4dcb9bae377435786b105ce21e40588dcb019a4c4e3248d9f24fb18cc5a84dcb9bae1acc3578571268e3522156c1191aea0ab46dd920f06290ab66ba81b9048232540b780630d320b9c0ff820506120c342fa82f70bc60ab215bc5011bae03040398ddd25ba05bc0318119009e02a42298393056e362412080930de21eec39f8dcb0bc20c6418a920f1aea0b146d7520f83da36bc1948d9e9b9714046ee824102de0b9c18682ab24fa354e173816f04820c342808d750566495215bc0a30a02354a039c073056e01bc8c1844b07f60ffc6e9840106820d4c6e583c31bc2483c21a80c10c5218b431785a508de456c98142b780e60adc907c24f04b24cba15bc0731bc20adc9078d8f23de4c4a997cda503da35ea989c62d0b4a01cc6ed93331b824c4c99792ef8866013c1a592eea66718b42d284330182018c027823f01261bb437787e30fa21c1c391875707d24c0c997c5b91ba54c0e02792ef878e0e6a907c07325dd0ade0398ddb1bc2028c04e844f1ba64c0c6e092e51b1e47bc08c8315078e01cc6ed834b0866030415b8063009e4c4c1cd85a50c4a18bc90782351b4a4cae1948db2a41f10cc04986eb0dda1f843f1876b0e46483a989cddb08660304031804f0eae1f443778093046a36948e28d4f0206) (ReplayFast.packedGroup 6 0xf8c6b892ad25c649b46aacd55236d4ab61f19247086a362a6b8c1190892152424b806f07fe0d4c1a0802f23060bf402792ad251e4b8c107931d0492024c37787d10eae4a5c975804f07320e841e185ab1ae14ab608c84490a8a152c03783ff06a60d041fd840107c6491c6c292ad07861d4c3f0876b08da362a437d31b10de10e421f8dd690df4c6c123816d00e6018c08c804f01261bac37786f10fc21f443dd876b0eae1cfc43792a71b12368c6c3844d1a0a152425792e7820e36326d1d2a7009e0d2c9568da31b1635fc31983c708e64b5c1cc52ad8232013c2a4849707320f1c6c54da384960d2c9538057048e013c04e8d8b078e4bbc1cc85a5092e14fc2a581e508e60aac973486fa636091c0b68073262e046c43780731b4635e608c8d73089a340c2a484af020e35e26d1c119255a02bc2a492d9095e07b46d181071a0d4ab603681190d661abc358820b041e008411892d9089a15242a280b1095e03242ba486f848e05b4156c08100c64ab402780930dde1f443ab85ab25de21ba08dc06d00c6013c0498073023209242f0820b041e084401081b3023635841568dce9ac31acc357844d0a92151405884af199303342ba42ad8dda1f8c36486eb0fc21b84031804f1abe335c01b82ac8237018c02780930dda1f8c36486eb0fc21b84664803703d635d4665834b0235332637687e30d921bac3f086e100c6013c6b08cc9069600cc08dc11b00e94c5e123806302da013c04986ef0fa21d5c08c8d891ad24cac6c3844d262e3412995c5ab25de362a98dc0730f9e4bb298bc54901aa0acc24b91f2a5fb0f1c6f152ed9b2201b4947931a8f9f11443e792d384b24b823e7c45107ca46e43e792a31a8e4ad66b481ed1afd4a8e9308dcf08663742930c43b086a375a8dcc239048635aa3e7c11907ca05b4031804f01261bbc3e887570f9e4bac2288549092e05b40318d471ad20c246824d4784aa16e431647cf823211442a48497009e497c1a583a1073216941e392a30c590f9622892b2861303540c1c2b323e501ce03981830612351c27c8dc107ca1f3a27cd1b900c605b417384f8a37303046f044f99bce13e46d28de11b871abc35886330c922d4227cd18309f2379c6e984430482013c04986eb0fc21bbc3e887570e32370c02b86f10f761cfc3b5824b1bc246e498185a525a607928dcc24b00de0d041ff809d0615370e6f382411ba6013c6bd81b90b5607641598d189a8f060c1848d471b1d13e68c184f91ba5351e03792e489f30f1c6f0430980e6060c6f38ddb061202f405f80b51a9e369466e91c51b82178427c4c938b9216ac5a445e184924ad2184c0730306376c1848dc10bc21f3e6bd91b9000517860c183e587ca0464126932b06290c2603981831bce0c2495384f9a4e2363a184c0730306379c21f806302da013c12380930dda1f8c3918d7b0612363c2f282e703720812184c1831af601cc6f3843f00c605b4027824701260c241f2c1ed1b490c2603686ed0fc61b2437587e10dc2060c031804f04924ad4105820f19ba08440d98033055b4ccc03a83e50237046c008418380e60ab40c187cf061213e405e80c11b7a359c00144f9830601cc15687cf06121b3c12092dd02de018c02780930dd61bbc37987e10fa21e4c3b587570f7a13e40018d990bc236f430dc6330e26186a27cc07325ba018c0b78183055a1f3c18486cf0482013c04986ef0fa21d5c37587e10ed613e46cd91830d661abc5a78d470e2701bc02783c709fe184c64944ff878e01bc02792fc89f3018c0b7824109f213fc08e82e905c21c4c6cdcdbd1917477c6d847138496013c04986eb0fc21c4c8c181191b86013c04986eb0fc21dac37787d10eae092c03783c7191616a42d38631192711cc237852b08020e641a083fc8c631a643098631228e19d46414c8b878e013c04986eb0fc21c4c37787d10eae1bcc3c987bd0d32354c98b839f0636324c2958199238a322a184c16f00c60b9c6cd824b267a366c125823f25ba013c04992ed0dd61bbc37887e10fa21eec3b587570e7e0c226cdc05d047e07dc96e804f01261bac37786f10fc21f443dd876b0eae1cfc6cd92ed06130c2499a86af0d6219249308da0a66b2d3c8c1806f25ba013c35786b10c922d4430986331b3a0f1c97ed303073e0d04295934b07f94bb696e823f009e024c37887bb0e7e1abc3588da70c920c24930c27116a1366e96e804f01261bcc3c987bd0de21eec39f805724c20c3418482ab0636366c358861d0c5e0a3c065822f0511498696e804f01261bc43dd873f00ae460c6ea8de3061a0c24155831b1aa6366e2d281e49aa7013c04986ef0fa21d5c37587e10ed601bc9819261068218bc1ff8c91813a0a3a3e7c183055a01cc64887cf1aa602fc0608dbd049a36826a9c073055a060c64887cf0d9e01bc05783ff06a60d04119918325ba05bc031804f01261bbc3e887571aa609349758d9b0b5648da6a9c0730d9e013c2f08d6f25da36da3e7c06f015e0ffc1a9834107f61004119865f2306199c2e492dd02de018c02782e70f9e024c06092271bc60ad45a547cf8466197c33385c902de1bc43dd873f0f9e0c345a58b4f0c264bf40eb8d768f9f1bc43dd873f0cbe199c2e487cf1af932466a98c9124fb02f405f80c11b7a36846b3d1c51a9532460c180731aa61b3c120865f055a)) (q (ReplayFast.packedGroup 6 0x1f843e8876b0dde11b41f38b4f05d3047c0498233048a4cfa08dc1bb00e61134228811b1b720ba46ce80030a0707b46b942e9823202bc0dd8073089a4d0c08dc1bb00e6114408d8dbd05d2368400184fd83da35da174c119015e06ec08d8dbd062a0ca46d8411b837601cc22886cf08921abc358811b05d2192427e80031b7636642f28633190113f6039845105d22c1a0dec6ef0fa21d5c37587e10ed60f1c027834b25de0e642d584971ad614fc31981bc85d306ec0398449198e0ba46dd91df1b5d0ba617481bb00e6114436791b302350ba6039844903760ba46dd91c523ed0ba62188063037601cc22886cf02360904027811f01261bbc3e887570dd61f843b582e105d20f1c28184fd06964bbc1cc85a70b52125c29f854b0c6211ca663c1bb00e6046c22480af0232331c6708dbb062a0ca46d74ce180e6114432f844d0cce17240dd86cf015e04642f28b490b5649a2663c1bb00e61144367811b0482112421880af00c60464027811f01261bbc3e887570e324cfc0dc85ab25de07649898dba823701cc22881bb0236331c95380031b05331e039845102362c1e0dd86cf0892113421886670cbe1724156811f14732d2c2d58dc31ad50ab6156886f847609146b546e583da35a208dc1bb02364a9c6708d82823706ec03984510d9e1124226843100c6013c333865f0b921b946e5886f023617846c18d69238a091499592512415046e0dd8cd3023647140b18cc690df1acc3588071080a10ac58c46e5837601cc21880af00c6046408f811d10de1b9408d85e11b060c541948d80823706ec03984510d9e11242188ccd0236332a437c1bb00e611443678449086236246ba811b848a046a372c0330696101403b86e50dc61f443f187570eda35c20ddc073023206ec05980bf016a03046d08d5505ce336c034886f147237249138b0699270acc2f28a80960f28e417e866b0cbe375c6898d7705ae0acc9598a810bca378a51cc44d1ba121be03981bb017a02d40608cdb00d202fc6d08d5505ce02cc08c86670cbe0e4c64985451b924acc4378de30b920fec6a58d77083e158c2d58a3907c22c1a6e4c057049602c2649c0730892324a437d2b31bae378c2f2886e9aab336c2f08d8a992706ec06080b5017e01cc9368dd71b42336c2f092711b1521be1c986670cbe324c6bb41bb80e606ec1f1844910de37246aa922722fb10e496991b69aab01cc22491831ae6355495992d89aab0f8c6aa4dc990de01cc0dd8449088610d46f192d308924acc6e34a3987920f0c6e4486f80e604640dd84490a8a152c2a4849700de0ffc1a9834107f610048c1886f047e05b4031804f01261bac37787e10fa21dac3ab8a391b8a489c8a5c3cd08d9376603783ff06a6008c1fd86b1049602c406581b09473013c6b88a39073106ee43782e7037610c49308dd91b9e452c2e28ddd0872375a2e2c2590b89452e68882fd0cd6197c6ba82d71bbf0acc5434dd980e606ec9308433023210c42a48dd1095e344c0838dde8f1b0c7c57d41bb90de01cc08c81bb0f1a49c46e7844d1a22152425781071bb11e360dd886f047e01cc08c82030a92125c6a092d31af21e341848d109a83046410185491baa346c25781071bc9325612592b08f1b01cc08c82030a8a152c2a4849710de08fc031816d009e024c37687e30e461bac3f0876b05ce35e40dc820507ce0c2468d8c9519b2188c317878d1a2533660f69324992b093c64a430982da018c1844c9584060bf408c866b0cbe4ac46ea80591ac20b5c68d82b31095080e22684511ba906ee437823f00c605b402780930dde1f443ab86ed0fc60b9c039852902321a649569271192a06ec2a48497056e080c1cc42b7878e375a101c7230e0e018c006800f069a048c10281ff0a260bec2ef914a837721bc11f806302da013c04986ed0fc61c8c95692710376015c30886ef0fa21d5c17380af1bae0f1c66c81ff0422080c6e18d9e84070f1c04e80af00ae018c0b6804f01261bc43dd873f0dde1f443ab86ed0fc61c1c37587e10ed6080c99d9302840702740578063001a048c09991bb05163524317917d037b152c23941bba55a18441c9886f047e018c0b6804f01261bb43f187630e461c1c17382b70c22197c1c986670b920b9c11f816d00c61a6428184fd07d217941f682051692080c300800b037206f40dd85a9024632346a052ad80e64b5c9568ddd25fb114496952ad90de08fc031816d009e024c37787d10eae1bb43f187230e0e01cc08c83e9255a02bc12c8549092e4bf41cc52d7a6360204437823f00c605b402780930dde1f443ab86ed0fc61c8c38386eb0fc21dac173807307d24b5c6e3531b90de08fc031816d009e024c37587e10ed601cc08c931b04964ab46ee84510c5215143178dd70a964c82956c05710de08fc031816d009e024c37787d10eae1bb43f187230e0e1bac3f0876b05ce01cc08c83e9255a0f1c9778d710732169420083e7080a125c99c887304061524108809d08a2023466f531b80e64c6c1f28ddca63721bc11f806302da013c04986ef0fa21d5c37687e30e461c1c37587e10ed60b9c03983e925ae4ab41278de2a5af046402783c71ae20e641f38497040a15240dc84511af94ab608c804f24da152424b83a10b4a18b46f1526d88a2378a6b8c04f078e0e6496b846c90df05b4039806310de) (q (ReplayFast.packedGroup 6 0x5b498e809307d2313437687e30e0e1bc43dd879123062c141d483bd0de61e4c3de86ef0fa21c6405486b30d5e0d04006800f0252323424b83b70b4a07640f582ff1ab22ddc30e833108ca15c46284c8d82da10c418485391a310fa637687e30e461c1c0b68063236e4bb41f48ce0960b05b421880630d3232346bd8d751afa2cd462e82df0942340a1d4c6eb0fc21dac218807319ae2c146708c5d17620ea462c86830afe184c62f846f0ba217cc62a8c6103d6450a670c6ed0fc61d8c383816d08620274051807300c646dc97683eb05ce10042018405024e373466f8133008e022a582d1830de21eec3c886ed0fc61d8c0398ce125da0b9c58283a7164d33860b68431014601cc031853925ca376c9798d8e99af1bb43f1870702da027403980630232003409281eb026635646648ccb866206a2664c6b30d5e15c469d818d18a131361cb8d72961305b421880af0146018c225844f1b9e35cc12180930dd61bb43f087e30dc21c1c391876316120fac00083e91b0e17841058cd7042201e2584c243013a028c0318401080610146e28cd70bc2011c6c3930501190e5e0f58d5e837b01cc333865f072606f495985c9072e35bc2d486ce872f06f4959931d078e10d403980630232013c0b680930dde1bc43e887bb0eae1e4415b8b09019a0e5c03783ff004602c41248d5c872f1bbc3e887570dda1f8c3b1865f0726199c2e4843500e6018c1cb9303189a48842d583eb198f4bcc2028d690bc2332a626c43500e6197c1c986670b920e5c37687e30ec60f1c0318de71bba4bb424c83eb05ce37942018b0507be37321cbc39718b12c260278435078e0e4c95986ef0fa21d5c15b86ed0fc61d8c38386eb0fc21dac0b6865f0cce17240398c4d161201bc1fd83ff08020d04237921926052c2635786b30ae20f1c21a839300e6018c5849303244216ac1f88d7b1a7a184c9744c4d8d5e1acc2b880731bce35449768553263d2c260398063001a0d2c1cb81251a92063462642b787260e641cf8341069618c49108ddc837b0e4c03986670cbe06f46e08d6f02de0adc367875b8b9216a62d58c58856f02bc21a807300c6013c2258dbb06960adc0dd92ee856f1d543ab87e30fa21d8c37783eb0126101411e8cd30bc2360a0dec4350726018c027816d037a4c742298093056e018c0b6804f01261bc43dd8791014601cc6ae92e5094a4b3a15bc6ef0fa21d5c37687e30e0e1bac3f0876b02da027405183c7086a01cc0318119009e0e641cf8341001a0ff4094812508020b9c099846d25da152c0c685ab035634f20dec16d086a018c02782b7037a024c1218d7b094a340a15bc44b02da02bc05183c7086a018c02782b5012608fc121925f1ad20d2c2f0820b0732332c108875b080a4a7499942b5809e1bb437787e30fa21c1c3ab811b073106f622580af086a1bb437787e30fa21c1c3ab811b260606ee2d292c6823705b40398063001a0d2c09482e724bd01ce0dd927d02362c2403985a904ae4b840014073856a06f40398119023615142a481bb056e1acc3578b071ba12c2615a8dc70b5228e608c8a38960f12bc2ba42b582360ad49698b07000616a2583c1bb023601cc08c85490a8a06f415a92d30d9e10e4953849700c61acc357824b0b520c648e282ab0ea615d42578d871a1e090491942b5837a01cc08c811b0a8a152424b81bb0d661abc15a86cf087216a451c886f25d612bc2ba8b0703da35e2583c063022e470468380d51b2a47ca51cc66b0cbe093418a83190deb0ca416945a9837a01cc08c811b0a9206ec1facdb9095e342c0838dbe856b046c95981bd056a0ba612d862d0b72140c99242b5837645720dec11b03760ad40de82e925a6000c6de42e9837a0ad46e341bd856a01cc08c811b0a8a152c2a484970376018c0278435078e06f495382e90d9e000c6c18d99048218cc23987710e821bd4049811f1b850ba612c82e8837b0f1c21a82b500e6046408d85450a96152424b81bb00c6013c2d486cf10de28e408f8093037a0fd251cc65f0726199c2e48a388b530f1c02782e904b6457215ac1bb056a16a46cd4753822e48922d4c2b504960464039811b0a8a3764953854b0a92125c0dd8063009e10d41e382e90d9e16a46dd8d89238a0c641208d490556058c9198d108b5306ec027811b00e604642a484970a8a152c15a824b078e0ba4367843500c61acc357834b07321d4c3ab87e10fa21dac377846d080a0f9c2d48093023e21cc5848dc909da33222d4d2a70482333448485a781963722174c4350c5218b431785a50b510ad608d81bb00e6018c02792b30d9e110c17485a7056a1d5c3e886ef0126058c15b8d671a890ade8e28dbc856b110c1c981190a92125c02782b506820d2c3189221056e0e7a318c06f07fd169e1228d76856b110c08c8549092e013c15a83a085d306ec08d92b30d9e110c03981190a8a152c2a4849700c6013c1e385a707ea0ba42d586311ade09048e2809302c634f2174c04f023601cc08c8549092e15142a581bb07264acc36783c70b4e0fd4221865f0cce172403182e9169518c61c992210b5601bc1ff8d69005e47c22d4c39f22b611ca1fac44307261bac37787e10fa21dac3ab846d07320e7c200834107ea48822d3c3c70376046c95986cf088601cc08c85450a96152424b8063009e0d2c1cc87530eae) (ReplayFast.packedGroup 6 0xfc42d28c8ba4a607e459a486d809e367c1a583990f67129468347538942000403187530f6608dc92d47b3800213e23a9c0af0146046418a831b256a082c108844b009e024c37787d10eae13e492985a503da4bbc6ba44f99aae35aa250c45100024cbc2258001037a457430883c7000201cc031804f0d3246e492f809306961bb408d82b50fc6128c24c876307e20fac2bf85f30bd21ecc3f987d30d2231820dec0010eb64572000c1190002015c953824b037a10c42508c8b23c24bd496e84f90d9e10fc3a944f9a5ba01cc08c84f905ce37444368d6099171284218843b08821d4e6f08dd71bb21512250c431086a10e42198b05236e15142e28dd91b9d0fbe6f182e5889e37420dec1bd0002322c17243a988a23782172c1bd1b7a01cc8da81bd1ab600020dec1bd02da05ac3a991c51a1506f60de84a1000106f617280010496015c039811907de0ea49698c8f0d9e37046dc91831ac206f46dd4c8f84964a9c02b8073023213e42a485451a82376464782e7166221b42f28d611b9d323e6c384af25ce341227ccdd31b1e379c8c182e7262a376a1d4c063009e0b94000824b07de350c04992a700e6334c64783a887df0b9400092a700e6018c08c804f078e335c64a926f01261bb43f1876307de360c3678dc1072e15146ec8dba87df1bbc3e887570dda1f8c3b1870700024a9c03980630232013c27c85490a8a125c6ec8399199600341f744f980e6018c6f38d8f09f20e5c6ed4c95992a000266bc2e50002092c953805700e6018c0278cd324de024c37687e30ec6323c6c186cf072e36ec0378ce4991f0b94000824b00ae01cc08c8c8f0de21eec3c88001254e01cc59a853505ce154c69f4cd38002092c17292b0991f033446f80b085cb000417284a1a38a34021f4c44f1b590e5e1a592f2860f0e64006834b01f63442172c2e5060e05b4663844d1b710c1e1728001254e0e5c03983070753360c6dc86cf23064b2a183c001254e0e5c9378063009e024c37887bb0f221bb43f1870705ca01cc1f48307236a363c2268d86860f4a9c0318699166a317417382df248e323c2508d0485cb0b940b6816b1a150b9600092a7072e49bc0398063009e024c17286ed0fc61d8c1838dc10d9e11246dd834b07510c1e00092a7072e49bc031804f01261bc43dd873f0dde1f443ab86ed0fc61c8c38382e5013a092c02b807319a60b9c094800d00164c0c0ff85a504220c1a669d2a71b1e1124665c6f10f761cfc37787d10eae1bac3f0876b254e4bb46d18d8885cb0e5c03982e50a520e4c32f86690982342468542e580c6013c04983930a52114c04e8073236a1bc43dd879107c6000412580730a7214d424f854d05c90e5e00092a700e611442278cc7072e33266dc91b51b0d331e0b6816f1b810e5e1cb8001254e36046d5875b80e646d21cbc44b08a20274000824b254e018c02783970eb6024c6638331256d331e6a2823f1a7d1d6e1cb8001078e092c08c86eb02361f842d2876b0c4a18bc239854b0eb6323619881ae8eb735146a78cff094a0ad21cbc001254e01cc031804f0d661abc0c28571072e024c62885531b8208fc6c7439780020f1c12586eb0fc21dac08d85a50c4a18bc97481031a31046e37787d10eae1bb43f1870725de4c0c08d8dba800300041268119062a0ca41cb8d6c87eb154c628439782320004126831506524bda0dec06d26122352000cd63072e06f46b7800100e60464646854925661b3c1fa86670cbe0e4c3ad4c8d80e6018c2268451089236e43678dbb0b560d2c97783a9189b1d54584c7e30ec506f60de8397886210d421c8433256646da0dec16d000201cc0318119009e1acc35781bd0a92151424b92b3263a024c37686ef0fc61f4438387230ec61d5c15783971a8235e402c9183095e0c2492b8575262e0334036824901610e5e08c8549092e4acc031816d009e024c37787d10eae0abc62642b780de0fea157c04f078e0ada0dec16d000201cc031804f089a1144224931d01261bac37686ef0fc21f8c3e8876b0ec61d5c0de8d731aea35f41a58cc71ae106f632f84510cce11342e48449072e018c0b6804f01261bb43f1870700e606f41738129165e03542d58d1a837b018c0b6804f01261bbc3e8875725da16ac97782ae800306f4582800125aa35ba582c43708661b2a000c16d000206f403980630232013c959931d01261bc43dd8791160a01645848d7b166a237c29a82e70aa635a469e8249019a02c2584c06302da013c049805f00e62c248da918300b21bc43dd87910dda1f8c3b1816d00e6018c08c8c8d0a6a2ec42a78cc90492359414183eb08c2317a664d2471b1a0fac1ec84031b092c2637687e30e0e05b403980630232003409281eb0266356466480cd19952c16333865f1baa172462c8b3518ba237430982e718be361c124828380da082c14180b0801f03340d54001837a01cc031804f014602bc218800f1b8236e40b79183089e36ec98e86cf01261bac37687e10fc61b843b183a900022c149888d82960b17841058cd30422101403c43a9a5e60fac6c184050bc2334a007c431037a01cc031804f02da2c2498e80930dda1bc43f187bb0e0e1d8c3c88c4d23062c141d4800f236a1acc3588c8d0a6a11741f58bdb248e17842154c8d9bb6363c1f585e1080a3372007c1bd009e01cc584843100c6))))) (q (q (q (ReplayFast.packedGroup 6 0x47a469291ed0bc6177c22481291a6e024c37586ef0de21f843e887bb0ed61d5c39f87910e260c2c29a853905ba0b8c2a684a3093e451a250c00125310ea604986eb0dde1f843e8876b0eae13fa174c835049e4ac4174865f0cd21144227875b09420ea42d48d128eb7000422780a30eb51286228844f08960ba432f86690942376c68885a989823422250c4a1254e114409484310152028c27c824f023216a4098802b01b607842d2800b047e21b627e8d048b531284953800108a204a421884f9049e349411f886c894300042288129089610c405184f9049e04644378d75094234c46ed824300ca16a2437c451025210c4051824f023221bc098802b041e2c1411f82431ad12c1627c824f10d921be0008451025210c427c824f1a42090c436c1bb00150ba6174883580021f3e6858d2b00d604643b1c13101b603fc67745c580d646f4098801f01b6171405842e989f20ba495944f98002046405e80b50182352c66d91cf1a650ba600084510252113c2258431014613e411f824f02321d8c1748d330262344c06d87b381fe33da3b1c0010eb7046469781311a1e036c383c0ff19e50ba6000811905d234c40988d1101b61be607f8cf48dcb00042288129089610c4051811905d234c46ed8d750b5304c468880cf05664b2227cc4f9254e16a22e2c0cb019a057a2d4c0011a4a341403581190262036c27ec0ff19d113e695985a9049e028c2258451089e13e41f484a10252090c27e45a9816a03046aa44fd80ce10c4127804f01261bbc3e8875705d20ea40dd91ff1a250fa600081191a5e0fa46c344f98002046469083e91ad1128600081191a6236241f4d1fd02610ba600091e307ce01ca094c17102ea3462039c067078e013c00580930b4a1bac31287e10c5e4732005c04f00ce482c977400180ba000403982e900161b1c001812903da48ba183cd9f087a3692005c001001601cc2188da125a613f2172c31f15e907ee97d8b76837b492c6e84129a3f2369a039c00100e60ba40948003037904a617480730016046412d831903f608d409482ab00c635dc9698d1305ca0ea406a816b25910ba60058dbd0eb607ea15ac4970a9107ee0058d5b03f507fe91a8d7c83f7002c6bb812983da01ce00580011b41002e00080730cd6197c0058431086a10e42198b05236e45f41748cd103f6460c6dd8d7502521f3a0fdc4350a0504a616b8d1102370b9c1598a7a80170004094800b0006046c0dec1ed246d046e00081290016000c27c400b80021abc35881290c9201cc0de8127025207ec953926f00c6013c039811b00021abc3588649037a07fc0b680930dda1f8c3918707022e002a0ffc6cf1b72360c31991830569002e6c892c1001507ee0de80730252000435786b10c921be20dec00100e60c1c000806d251e13e2094c11b023204a412d8319037a4b4c16283e8837b00040de81fb05d106f66ce844f0b8a0ba2094c11b00e604a495392d3089e3322094c11b025206f403991b50002046c09481fb0dca351c97541fb889e140a094c00100e636742278d47060d046e00080730cce197c35786b1072607fc324811b0006476c2e481270b5235aa08dc0010d5e1ac40ff864900e612849538307023605b4094411b83fe1284953926f00e6000435786b10c920c1c08d83c700c6013c04986eb0dda1f843f1876b0ec607ec3678d830c660e5c46b846f19e236ea0fdc1ff09424a9c9378063009e024c37687e30e461c1c03980010d5e1ac4324830703f60b9c00544a1800207fc03986af0d62192425086f9824e4752250c3930cbe199c2e48d6b0b52369a1f8c5cf176107fe08d92d31a6906f60f68d6e8237000403986af0d6206f4953811b0006192418381ff02da331c3678d83089218cc15acdbb0bca316a0ffc073000206f4953811b00061abc3588649060e49bc031804f01261bb43f187070e460ad400582e70253049c367400b80e6018c0948b33001609ac0ff4307a5522cd215ac6af0d6219246bf81fb9b22049e3198c5e823711448f7844b08a206f495380af078e0e4c00080730232013c32f866902360c5418c831b05560b142608127056a08d41568c3503f62c9a15ac3c70002018c02780930dde1f443ab86f9060e0ab46d983f126610ab63d98da4824f0e4c6c78d891a0a0d2c41a84a50dfa4af41cc411b889611440de809d015e02a405183c7000201cc031804f056a4c1c04986eb0dda046c3f087e30b4a1dac3838625267218bc239846f08020ab46ed8dc1080a0b9c66e81270266022a156c3c700e6153c3ad8dbf1b76100c1568db6856b112c22881bd254e0f1c000807300c6013c6c18d8f1afe362411c834b01261bb415a87e309321d8c6c683eb08063614156c3df176106f600080730d5e1ac42508649037a05b43678c5f0c6613e20dec00109421d4c05780630232013c04982ad0dde1f4438c81bd0632476c1559245246d06f600084a10ea606f4156475390de476a156c001015e028c25092b5041e00bc031804f01261bac3f0876b09f21d4c15691d48ea70f1c1fe840108de18cc94b44a180021144250816f265d12862288001265e00043a981f7094248c411e8d6a89431d4c08c80af09420c5418d844b078e0004031804f01261bbc3e8875710da0fc49078d7487e3018c02780930dde1f443ab86ed0fc61d8c039834b25de) (ReplayFast.packedGroup 6 0x344c6bb8de109820acc2528ac68167000408c844b0c6200b48d79318806b00d415792a7037a01ac08c813101b613fc01a82af254e06f403581190262036c00091e3254e02ca157c037055e060a174c43f25090abe03581190262036c0ff81ed24b507fe68380ff19d502ce04084fd0bca0c2a040c1ff1a3501ce6cf8d7f0bca369a01ac07325a601cc01b8119030601ac09880db006a05c409483ef0a9212bc93a8d16806b00dc0c1806b023204c406d82e900e6046401a8549092e00dc0c1806b075204c406791b903da367c95d8d0700ce47cc2198da0806b00dc0398035030601ac08c8131003e00b40408d730b7202ca040c03700e600d40c1806b02320ea4098801f019e00b48dc81ed010102ce32f8669076a0eec1ee84ba810300dc6cf8d9d2576341c183806723e6336424b83ba806b01cc969807307260abc1f78037075202cc12a803501010fbe08c865f0cd205c40b3812919fe15242a283e98ac612f21d4c119017a02fc8fd8cce806b0d2c21d8067237201ac08c813101b6013c04986ed0fc61b2495a803505d3340c07f8ce6806b01ac08c813101b6033c02781b9002200d40f68cea816701ac08c8131003e46f431680b10b4a02cc174854503464802174d1b90252020421d800b1b8d0abe03992d3006e060e000931880e700dc08c80a3089e01cc09880db0b5200dc05780a3023201cc098802b0152060c156c5bb03c1080e98393271afd060e01b8dc701020d2c218803723720004228812909f2013c05780a3023201cc098802b041e036c920806501261bbc3e887570cd6197c16b91e3078e177c37283990b4a4bec64582ac80e70004228812909f2113c218809d015e028c08c804f1a4e34c46998d371a5e08e4033807300160f1c0498401080610142d286eb1a5a331431287e1008e0234317876b042211cc97492530a96347418d81ae806f000408c80371a56342c0358762806f0ba408c86b30d6200dc0c192a704960b8c0de806f07f60ffc9788dc8830700dc00081190306080c037918307fe34bc016813084070ba401b811909420b8c124806b023204c406d820309fe01ac08c813101b600048f185e510d9080e03581190262036c2a64183806e04640c185490a8a0e4c32f8669094212f42b192008307197c17486670726172498e803700020464027812903060f8c03783ff005a0d041a991af1a5a34e490e83c308860e6c47f87570fa21bbc27c80928307197c17486670726172498e80370002478c08c866b0cd2483415783e905c60b5c2608249030601941d485e52442376c1018d10875301ac08c8131019e04a468d8d0d1afa0acc8f980bd016a14d2157c2e9072648340008129263a00dc8f18119009e19ac32f80c107de01ac09882e305ae036c12481830752019404986ef0fa21d5c157854d094a47aa1f7c0c1072648340008d391a4234c42d5800a85c71acc2e241bd80024c0201bc2e90002478c01b849f02520b8c953928d09460fbc6c585e50379128e05492a707d2028c08c81310056033c24f843125120aac27c8de11a26362c252806523e50fa60008d3285c7000401b849f015e028c174811907d234cc098802b01b6083c91382e2893f02bc051800123c6046493684491a66375c09885e50056083c6c543e98cbe0ba433383930b9200dc3348de31aee37842d58d130982080e2528c428307197c33383930b92128c24f4037815e02a405182e90232060c101812907d24a9c9468037026200ac06d81e10bc6170422943e98306080c09482e9263a1be2101c0af0152028c00091e30232080c6b0844907d217946e746f9815e028c08c8037026200ac06d820f05c6178e8c185a98e0e343a171c00123c649042a685e509fd00de0608431015e028c00091e3009e34bc69c918323da34c42f0820b00ce347c6628211012600dc202921100f1060e05780a901460ba400091e302320b8c098802b01b6083c946807b03c216940c184490b52177e0608431001613fe37c8d10830719ac32f82e905c601ec05480a3023204c40158393015e078494482d10b4a083c946802d078e0304218804f0252114c1fe84010306335403280930dd61f843b5846f0c5e457c90041838726114c09480af0146046417181310056083c94680db018210c4027818300ca024c37586ef0fc21f443b5875709fe346407f8cf8830702bc051811905c604c4015820f251a030421881290cd2197c1c984c108a6363c96f8d05066212944688d5280f702bc0518119026200ac10780db0002478c335865f05ae01ec22481830b5305c468d8d1103ff17946824183a51a00048f18183094607fc2d5854d9a360c2e07f8cfa83070e4c32f86670b920304218800b1aea0c2c688407b8cd6197c16b83930cce172405780a3023204c4015820f251a033c01691bd02660f1c06084310002478c027812908a60ff420083a90306335403280930dd61f84370876b08de11b42a98b3503f201ec62c86130a6b35448e78cde87530e4c32f86670b92379c6bd8d190b560c2a0c1d28d078e030400091e3009e0ea4251806501261bac37787e10fa21dac3ab846d0e2614ac68d81831af9128e6c885ab1ad10ea61c9865f0cce172494680c1009e127c03283a8893f35a4682830b85662b82171c3c7018210c404e80af0002478c0278699191234e412384a1254e)) (q (ReplayFast.packedGroup 6 0xa1c10882010e461f8c37682ae82330204049824d06520c540c091c5244a019c08c812d8bc2472410880011942328c8ab8ca5192e035401e8137016e01d4092811b8dc21f843824119812609341948315238a489404f8001194e32a411e85e5023232fa040c093049a0ca418a8181015a471491281bd1a0633f467f930d1a32495421e811b0102317208dc093049a0ca418a818119fa495464391c519fe097c17e86b30d3217840ad8cc3026e046c4ad894912ee0bc4205840922a502060338d05010208f43168d130b4a03148e581d882371acc358842a8167018405c821b007a01d2049c093016600040968cb7195e019c0bb91bd028a04cc8e780011956327c91f8c97193a08e40288171007604c403a86e30fc61bb408d8cb8826300041088215249a32a2096c001195e024c09692a70d5e0cf405980011956327c651831f026203f464e4131800232a465586b12436325c1168215140904b618580938376092c9538057016601ac000866b0cbe024c0bb91cf019a049c8de813105c605140158431251207841688331050e16ec2e0821124de32cc65b8c9f1972325c64e805500ce05c405d803b080a04a2049c1270166045c335865f01260b4409640938166045c049812d8a6206ec9538001196e32a41d485e5197d024e0dd80b3000232dc1d48cbf00024a9c65485e5087e08fc64f80511946059c033803701261bb43f1872305b204b41088201036e32920ddc0b3037619ac32f82d7000232bc0bb91bd028a473c08b85310cd60a9419881fb00021acc3588ca7196e327c15983e708562aba0ddc127016619ac32f82d7037506f602880531a0506ee08b853100d600046538cb71946327c029824300ce059c1598119197e10fc2f28ca9249a17841088ca5192e02dc01e812907ce2b3208cc06700a600041278cb9006e10cc04986ef0fa21c6408c81d9036606e41078ca88233093c0dd40b383fe049c14182e708e606f405992a700021ac465583ef0232127c57a82670456278a24fc00125fa455a08cc0b3093e006408c43ef800232ac65b86af0d6232fc32483ee82334a9c08c80c900d2000465580570d620964652822b042602244f1819b22d2455a24fc259055b015c1564119800232ac65b86b30d6208b464b821513d2278c215811888e711cc1418001196e49c465f4473875202ca1fac001066232b21d4c24b0b764b1a141c0b3254e00d20dec1270d5e0a0c19e80b3254e06f46cf8d491b120c7c25341bd81660a0c357833d254e000465581bd25fa0ea2141c12700f602cc14192a7000232fc9388ca8850702cc125828308a24ac2141c28307ea36ea141c0b3254e00041418ca887ff01b48a243fb84aa18b21facd451b82140435786b31b7a15c41fa43ef800232a465c82e70bca2d321f2c00119450ea60008cbf1952328c2f282e70f1902ce059830b860e000491e8ca6860f000465542e58de2024a0dec001195232ac651915705ce0b9208dc433245904661f389dc8167046404f80ab02c2046c6958d311a42019c0298243037a02cc69c85e1041610fc68f8cc5042200f41838129017634ca183c4051a6506f612f93228237049c0008cb7023202ac04f811b041608442f0830700c605840de411b8cd6197c16b811b060f4c3c08c42af806e024a141c2e70d5e1acc2b8800122ae32f465c8ca30aa62caa08dc001023632a2101c001197d046608c81ff8002328208cc119024f0004657411980c6049c08c806d0492082c10885e102da000465b81bd800232fc21f8ca700a606f2093c001194204640ff844f0002049c65741ff80da09241078021050618a2093c063024e04640368249041608442f092032546000465b81bd8002329c65c8ca5192e090c01e8405017604a69578078824f049c69583e50251049e1f28cc68233000408c80b3006a049c6574183960e1522093c66b0cbe0b5c17381271aea377c68841278cd6197c16b811b85ce00046538c9f192632fa08cc001194200d41f2866b0cbe0b5c0008ca7193e32bc8ab811a817f15ac0d740b3a5f2338a03dc001196d00de0008ca3018a32e201ac0011951000e12792b6800300d401b8d35000202cc0014001817e046401a80011a6900de01a803700f6496401a811904ae0c641628ced006a046412b91e6817f046401a91c5240101ee01a80370232000612b8319058a00046944073a52a1bd492e40378002478c01b8035094201ec129825b00e61b1c95a85e5261501ee08c80352446480201bca39006b00043e78037006a460c03d92a7040602cc05f812908920fba05fd18300de0f8c0008119009e197c35786b10cd2060c8db8cd11a5e491c05f813100ca00b41ff83fd0862112420080931ba2192436584c10dd618cc09387e118921dac2958470830701bc08c804f030604c41d4802d01b60ffc1fe8431089210040ff854d037a024c03280611a0a363c66691cf118d06f637587e10ed606f43d98d12837b0f1c319846e8307000408c804f1a4e33f48f48d39017e110c04986eb0dde1bcc3f087d10f261dac3ab87bd030618c41a083531a5a0f0c1cc8497094a152469b4183800234e42218d27017e1abc35884491a66192469b861b024d02ce22592d280f700dc01a918307c601ec2818cd080f700dc01a80b3230601bc08c866b0cbe19a40c1813105ae00b41ff807b0892) (q (ReplayFast.packedGroup 6 0x341e340829505fe4682682c6db091d340e36c85e2992b32542f04cad995a1232680cf63027a3c5a67fc135026e3bba67ec251037e078267dc047011933e6226875a838f07140e386728f8f0d443e3443f887e0d2c2d583a099ef4034203900a8aab15442aa8ed699eb100c2088f4699e703340bc80b0883b148420e86ba99e30334677c17b016133b688083cd221533ae124820899d30cc419590e099cf00b40784ce5a2821a4a2ccc57b0b312286672888306da2282672c36f06d2222a671c40508063bc2670c67519bf44dc17b91be99bb18dc66dc6d90fb5336677c81071dbd335e02c84b880ef00cc202807699ab085403a86e7250d334e126828699a3095c0ef4ccf81c246ba666c58d19971a2c339473d847e06e4159873d03b10e462d186090c160242148c4470721089e11380cb01190a26148809b0511332619d81510d75331e292808702bd331612683189987114425f4cbf928e0be45784cbd8af2165a65dc477098a123a65cc57923a132de06d812a9967197c35d439186b20ed21c3c38700360e42658c047083e0d4c1c44caf8cde168a656c7050d3130d62f88c3499571dd43d085950cae1232654c6a70d5601840328c86994f1a342604ca58d8215aa651c6bd0ae9328635e86ba993f1b040d2833a8deb1bd434c4c9d8f2e155a64bc7050fba1a4264ac777091d324e1298314991f1afc35d47998f2e1e643ba8c8b8fae123c32786909913162c2c48030960b136c2468363085d0c8e2878b0483474a4c191419d834606740584c8784da087a624d1bf0d2130d60338065164d2d363eb87b6964f15ec2f54b078d821aea582c4790a112bd603480c9016128e62929191016201a40ad495b86a20f641d948d1808e022a463c2b70c620d4c0d8486f918e05ac43748c7918e3e6c0b99014918f05c40b681751f3921be0b7816d1fbd21b690f87548def1bdc37048358a46057a3f9c60d085915ce04e809b0c5115b62b986b70ad91fc6070812a8fdf036c0bb814502551fb605d803f082201e23f5c63d05191fa60a787e7808a1ec23f2c52501191f8e1ae835b0ce51d96032823f0ec91f8629084248fb30d5c1c447d1866e1aea3e7c3330d751f2e14b82a28f8f0f6c1da47bf8c8e1aea3dec24f0c820a2a3ddc0ab03511ee630286ba8f67181c11747a583021e923d8c0f101ba0a8a3d7c34307311eae1ab838c8f4b096c8b447a3882201da3cec5b902591e6e04d809906291e56915861a8f270b6418c4791894a03ea3c6c72123991e0e15591f28ef70224102808a8ee7026418c477186860e6a3b4c7130d591d9e2fb865c8ec7096c18a476186a20e323afc6ad0e260c8a1abc35706aa19ca3aec47906d2123216ac3dd07710abe022814f055d0b36166866505a904a60308128890302dc909447f88fe12023adc05922e9002e21d800a810308fc040475780ca4a823a7c0c122950e5e03383968613090c184474b80c24cca3a4c00122ad17ae34d85ea8bd31a6c2f445e78d36179a282c69d0a09166633b859880f3018403c420180ca0802092c06302490e7602a839c873701541cd407580c201d21f6c06707d90e6602a8398874301541d0439f80aa0e7a0ecc05303b103ee02880fa87d7019c1f5407780c201da248c6790921125633c8494892719e4249448f8cf2123a349c6750d25142634e85088a0f1a7428342ef8d3e0bba176c69f05d91a5e33a8696891b19e42464741a26644c22cdc6770b35165633b85948b2f19dc2cb473f8fb21eba398c7d90f051cb63ec87a28cbb1fa432e47278fd21d9a391c7e90e591c2e3f4870a8b8b1f442e247218fc24cb22a6c7e10a991c663f087608e271d2c3a447118e961cc2387c74b0e411c263a587108e071d2c38147078f3a1e6a382c79d0ef51be63ce875e8deb1e7438746f38f8e1ee2378c7c70f611bbe3e387688ddb1f1c3ae46eb8f8e1e922efc7f30bbd1b963f987aa89071d0424146e38e821efa36ac7410f291b363a087708d971e4c3de46c98f761e422d4c7e30b511b163f1874e8d5b1fc435646998fde1ab232ec7e70d59186e3f286ac8bc71fb435645e18fd61ab22efc7cb0cb9120e3b9848280231b5400845c58d9a00422d4c6c90021153636280108a6b015c94445038d3a4a6a27fc06d2319081e0368206812301a4048408d80d202320efc05703bd0fe603783f887fb01bc1fe41e780ae079a0f1c05703c5078602b81e083cb015c0f2420f80da083a104c06d0411082e036820a841b01b410643b580b20ed2045c069011502260348088811f01a4047412b80d604aa097c06b025d0ede02c83b6877301641dc43b380b20eca039c3e300e513f603691f089f3000491c44a786b245ba251c001197912860008cba893f000465c4473800232ca205c001196110260008ca687df000465243bb8002327a171c00119390b460008c96855f0324034808b011206ac0fd81a885071b0489e42058c1a08aa091c123026e04d477a41239e4e04e47b9408180ca05b41738081024507ee360913e837b159c0ddc5690d7504c60bd8563035504b602c83ba81030814393870880e7024c335865f00e6024c04092832515046662e92cd169d020694582ab01264714126806706520c549128181010204b41558119012609341948315030202648e29225037a019c0008ca7197a32a421e823d0372) (ReplayFast.packedGroup 6 0x3e8a6a1c1d90df603ea6a0c103207d34fe71a8e5b01fa387243dc889032a21ea69ec6bb0a4a0e2269dc0591fa63aa408190389a7307b40f5906c9a6b182c699ccaf0545348602b829705a534667ea8ead020640ea68bc1eb20f9344e02c8ea903da436266ac66d0ce2072208dc0bb02de04e428087a302363352684c44f076933fe056809d035d33de04e809b0c5933d620f835307f1335606981390249322e8d581de947308d466a472b82d6035407d46cb847a076230cc17101f509a602a85ab00ce17940dc826904021cac90b86e3255609cc30c426984d609a4365861892130654481c1a30d2d06760ce88d291f3178c37985e68f171bcc3c548ed80ae078401380b091cb1f543d08594917317f445c48d786da23562bd859491a7148c2b848b986d6165245bc6c704b61892459c36d195522a635c815b02b2011404648a58bc61bbc20d489f8d1a12da43cc6130afe179a43ac60d010e08b2434c37b070600c242fc5ff05ee073413382208123011c048485d8246200c42585d490b7426c85785e5216d048e091887890ab1dfc25448518a3a03a4690412382462452420c1cd20f5209620290fe8b3707342cd481f81ca123a40cc8191e1a100c7844819880a101c7f2480980de01a4304842a8f2b0394154412390d22124091801d1012207c48488c103f217d414a82f300d2009400a806d0a3a1e5479a813901e23e0240bc7d50d252026051806f00da2024292889f11a623940fc83e721992046382848c9013028c459885d0d0201a4035815d01ca1a5446942df8c061aea091c8490246007416f881f1012145428688b09013152c179869f1022136c4044811902234d2404c2f30cea1a7c0378069226e1f5432e85ed0c0222943ffc52508550b7e2a582f30cea1a7c42f87ff1a12215428a86990e0a1c1c28a806900d60b7c0c2880902ad0b7e28a806f00d2156c40b852510a2216c23c82df0919205e28a806900d60574404c0e51a52216a091c01d1012216c08e81330a96027c04a806b0245202642488090a320bcc33a869f1a6620462fa88b89013146442482f30cea1a7c00e84db1012204434086910faa19742ff88f69023217c0748c8a9013136c28c813310d2028401381df05e619d434f806b226e1f5432e85f51082172c47c88b703ae402216fc41108063d02091c1ab031a3ff200ec915003a048c4248869104a2064050802703be0ca412f884b1a321a0434f88630bda183416f82f51a56147c289889c85bf1a0434f806f00d201ac4088809102e1a4c2bd87d50fb61e8436c85950c7210342088cf51a560b7c67f486380d201b4117484b80d201b442548198142009c0ef880300d201b443188191097182c1174819900601a403688ed045e200c19883290d3e01bc034806b0bda1ae4306815b1152240c40c857b05ea147c42586eb0b2a0d8c46b811d19fe33dc68b8d12909719d42f1482580d201b41144123803a209469c891510961a04050802703be1a4c3ed86d90245200e034806d0502343a091cd19100601bc034806d045208bc12f832906620a042f68a3911aa21d443981230bca18da69cc01d104a346468f4d378d7208b200ec01d10f1028e034806b014534c634086929a371874365c6cb24f134467b381371dc933fe77f8f1105663c5a46ac06900d6344467f401d803a0cc446a8d1b0142009c0ef806d00d6401c80781ed1c79235619880a1004e077c0368d3111aa34dc73981ef213134de0f581e91d0d2356050802703be01b446a4d3186560cc403482e71a62085c1098f3a9a37346c034806b042e084c78a4d319e5608548374d2f8d0234ae33a92729a1715ec2cb401d922a007468f881f147207e44844a3980da342c51c813702723daa51ccd0b00d201b477481351e3d23863eb869291ab418c72f81ed20ad22de46a8816803b01a4035801d0147148c0d2815a803b028401381df05e61a7c051809f003a01bc034806b1a6234bc2928a3902ba0cc4195833501ca024c35d85ed0c1222dc645885d1a56238245bc0a1004e077c42a88b71a5707346954c8b8a2a322a698c0a1004e077c179869f0cea01a403586011a6234d469b8157065634e426d85e10fae1a4434088689a7301bc036885d11a634744724d378d3e0394645885d11a61a0434a4c8b8cea136c34c85e10e0a322a69ac67510aa22cc699d1bf22a134c628d8517116534be179869f0cea214444f91510fae22942f08515113122962fa88a49a5701b46954d2d87ce179a695cd1b1a560b9c82d8e6503da41ba695d0671f5a0acc82b4d2989ba349e23c848e9a4b3d3476f81371e9d348e343919c9a4311dc265848e9a3f009400a80f09a3b07e41f390d31f8a0acc84e4d1b80d201b40358f0f200608548024d1980d201b40358229045e0cc435c815a9a2f0acc71081eb1f2d344668882b31e9a3e5409e8efe9a270ca41988f9b1ffe040c72145b38b6619ca688c06900d63fe47af813d1e211e5634f806d00d60bbc69187949a1f181c11647c58f8a178a686c5e30dd61652685c06900da01ac7898ffb027a3d82680c22d0142025414748d5823a2352421c66f054d210642189030bf62102421c5ef0bea210a67fc06900d633fc68046dd8d021b7267fccff1ede04e47914d019a023ffa36ec2bd0d221b743ef485f8bea217a683c2f11a0d342642a84db10b9)))) (q (q (ReplayFast.packedGroup 6 0x139c13488e31afe016438e88e707a236de0f5908e91cf016400083bd224e0f34473911e9b5b097c0f68d5e9aff1b0435e8d7f1b5a01646cc90eb07a243b26d6c6bd0d820f1c1e48d9921e135fe02b8d7f078e0f240f690c29aff07b438e48e384d2139c0da83bd00b2238c6bf8dad1d961c7476483cb1d7a39a447386c10d7a366464d4dad9b3e238c6bf83bd014e015c6d68e811daa0efc7618da51cde36e42ba86bb1af2457c6db4db980ae3a0436086bd1b3236de0f48ea09b631fe49044dad91c635fc1de8057078a0f0473f8ec11cda239c36086bd1b3207a474f48e78046004c4734da58046004c29083889b3f01647548eaf078a3ab26c7c6070d7535fe05480a500b219a432f84bd0a9133d66d2830691c7016476d8ecd078a3b5a134c8e309ce06d41de8023002633d413484a31dae0efc76283891ae2363c36086bd1afe36660538097051d09a60da84e711c633d41de85630aba15846cc83bf04d2015c01180130812239c73c42698152029c0118013004236b41348db10712363c3188da507de083c049822b1b3e36ce97f80349b63102c35d4269886a025c0098d711c5a394c0b28db11d1609a42ed86090c160234733803d1bf109a611e82689b5b36b46b88e2d1ca605940628d77886a01346d88e8b00ca08f439086e11b66176c134c63b1aee19147638ebf04d23a626d9c0a9012e008c00986090c1602341fc8e671bf23afc10b840500f136c60538021041236be30586070bb536b66d68d9f1b4a1aea6d6d23d0d7536960548057004618c46d1c07300f5367e18386ba9b1318246c44d9b9da2101c6ff4d9991c606d42738ead093e15842ae83bd09e61aec15084b1095635c43398ec10b3a366445ac8a1112e0dac45a4d998b3a362630285da99eb238c02c84e71d9a0ef467a4d5b8a1e349a67ac0590ac2157423986bb1cd2016402b8e7b1b06326e0f48e9a91c7139c02c88e3079a0f0c8948fe90ac6040c82548e3836a238c2734c9980ae42ec0f5908a91d7410c1e3904491cf0e341c486091b1d238e00083bd00b2008c00f801311c60e341c480f10c1245342b4856111ce040c7f683c71fe5239e82983c7209d238e02c88e3078e44847f0856311d5238e8928fe50ac6040c82247f783d64202273c4e711d116ce0f585b28e3b016402b90c11ab642fa2d9d09107a2423a0dac1b500b2017c70a434f8a1e1f543ba8494836b017c0da8e1d09ce366c24b82e3077a386c25584b1069e15742b08d98869f326c02b8e0b1c06326470783bd009a1fdc4738e19086a16cc38e8da31c3e0d3c2d288e31c1a015c646ce0b03d23822471c6410bb10d3e3fb834f11c51c760528097018a031c7038c8d1c1916ce70180a5012e05c40b28e111b12381a1a7ce0f0e3a326c02b8e0b1c063264171804d1b460ae470f82930b6506d670e83bd036a221c27a8e1a836b015c7058e031c1e02a40268d9f1c0e38646b98435018a233c1ca81b50e3a0d3c03080671bd233d470b471d80ae382c0538097048a090c11b8e1f1c224ae4706434f82ca49e438e834e836b015c70581b51c110d3e07c81d88573482490283a1001a0d3c1a691f3057236826d1c5ab048a482490283a1001a0d3c1a691f305720ac46d0c6910bbe1f4a6cfc5631b3b386c6cdc3c51c31366670c8d731b2b35c435d44e78a96139a6c6c57b0be2165a273c4e71b19364633686610979363e00f8013229a03c237cc6f90fb9363622b8d811daa139426c88ba9b0b176c2ec85870b45360e05380970c8a176c305828a8903018c24044e789ce36061de84f689cf139c1e4845700ae359e84a81eb2185139e273845700b2449a480cc8f114f029404b81ae88cf3f44081903688af0ef402c8d8508ae3aa41e884f722091196232900102723c92232c13d026a3c6222bc4571b060f441de80a9014a13d42a38d6688af360c1e683d11b0a115c22e846708ca0ef424b8901114e13dc6b248eb8206410a453cd81014a025c02c80570046004c0d581af028a054419a832b114e1aec475838b1fc242e4485d1130612405a453c6bb0c12180c45349019b060f446c283bd00b2240407f84f71fd524066c28d8307a20ef402c84f71f1923ae2f686051202242c475857b11ca1a5a6c1cd8500b2360c7664d8b8c1a021c2174d89865606ba6bbc0a9004635da6c3c34b07d536161de84f7078a359c6c1c0a9014a15126c0c0a9014a15142514d7f80ae3a0c73881e91d4535f66bd8e071bd204dc7024d7b9af637b409c8e369af704f409a8dea9af3008c00986050b420e2a6bbc60507f1240630289008b3717fc2cd4d7585020cfa6b9c0591ae60f1c1e68f889ae7016470a83bf1c2503ce07a80f30da135c601180130b420e326b7c60b0d7535ae0f581ed1aaa0cc483b4d699fea040c82a4d6780b23b6c1e3912a9acb01641e38feb020641326b1c4770919358613883269abf016402b8e7b1abb41740f790a29ab7016402b83c507a239ea6acc0571cfe417c0f790a49aaf07a40f58ea09aab3ed473781032041354e70481011c49354671481011c19353e02b8e811a973ef4081902a9a93015c6a48e27021a3d4a6a4c057020e0404705488980ae39740838faa910f222446284e7110d222626884d51111351e75781051c5535166a28d471c1e03f47154d479ca235166a2810302123d5a6a2cf6d01fe) (ReplayFast.packedGroup 6 0x3f46c08d77092e47cc15884e70ac61554261805900ae013464d85c90b5610fc47d8cb50571365605480a70c7618a26c4c0970026023430588b503d2399a6b2c0fd1b02139c2b38d171ac935de1de84f29acb0ef46c481ba88af02fc07e84f51a2e16cc1de845709ee16cc2b483bd1b4a365222bc4571aca02fa6b9c50f08f212326b2c0ff1cad345e46283e492171f5428784791215115e05f80fd00760f1c1de84f51a2e35946b983e51bda115c6bb4d9f83d239326b9c0a5012e008c00988a7035635cc1c48331118a015c29286bb084637c46fa81e91bdd359601d83bd0b6613d46d28d650ad235c446286ba9acb0ef46d283c700ae39341f28d649a2f345c2d94d778dae393c02b8e4d03d2392a6b9c335114d345e0388d3d1a2d359672586d703d2393a69ec023015218c268bc3bd1ae2008c009838922ca13da674c329062d326e76c83bf1d8d326602b8c9892171dd42464489891219ca2d9c0bf01fe16cc08080be8b6700ec2d98ec3077e3b52443c609229916ce05f80fd1cb2128427a83bd014a025c01180130b6606ac0d783351a7a0ef46b847958ce20b5a2d9c3bd1b4a02fc07e8e591ae200ec25086bb0aca335c6b28eda89eb1e5405f44578046004c2108388807700ec22b805900ae345c8564457807613d42d984568fd709b417b83268b670cc402c8473014e457c32385b3114e159c44345b380b216ca27ac03b09ea015c02c902903d6407a0a3c54b028d13d601d8109017d115e6d680591abe0a360f590708077016471780bf1d520a3401d80fd1ca9051e2a984568263326c734403b80b213d47658e2f01a200ec76488a700b238bc1958eb702e2015c73d83311d3608dc1598131018e1fac8f9830900c239140a38dfa8fd7016405480a5086e1514766403b80b213d47658e2f0ac63b340b98ec9086e15a40688131034a148c02b8e7b08e6029c01d8e4500c61fac4438e9b018e0c248f991d91d6d221e6e186ba8fd7016402b8e7b014e08dc1228e9b25863b3a01dc0591d9204cc02b8e7b08e60ef4053804d028e37ec35d8061007602ec6b88ebd0f46370c3708e9b046e1c82098c05700b239ec71780a5012e007c09881a91d9a0cc41958e9b1d6e3b240638437061204ac72244f580b20404717428d817e0164717828d02023b2a146c0591d9213d405f8e2f1d5211cc1de80f901fa03dc72a85670ad2158c76686bb1b5e10dc02b80591cf6029c04b828d110e08dc12182451d3633a43f58ece910f242c02b80591cf6029c02680212412490c4438d729217029c02c802100ca35ca146c0a7012e016400980bb018e37ec74d808d0c0a0cc41464887837208f41de81d90b4a176430185d68237010408d46f98bea3122315c6f907a513d624b8059077a221c27a8eca89cf01640dace531cae0efc72a40bf817e06d46c0434f9bfe0efc6fc42af9d320efc74f41b592160d3c05f81b5014e029402c804d0042367c6df84e71b7a18ac2398ebd1caa38bc70a81bb02e63b2415784371bf600fc05d84111b863a6c11b8129042208546b9c2091d1918ae6de83bd014a36dc3158e131c5a394c0b981bb1d820abc6fc80bb1aee00f4733462b86860efc6db84411b7a02a405380a5009a35cc6dd8e5702e612940dd82af1bfe370c74f8dc1257a0e842d285ab1db218ec3154dc38c8a457a6e0c061046e02e418e4dbf92160d3c0da83bd1b7a061429485710d6a1af46c24dbd803e004c29180f11ae536ee7168db9877e38c245ac3bd116935ce6b98e189b6f14a405480a500b2008c00f86690cbe0eec31891af098212943a488c29b3f242c1a7805900ae360e73d8c999cf20efc73f490b80b2015c64c890b079a42fc48583cd193201646db490b993200041a780bf036a0ef402c90fb1f12242c6cf90430ace15a435d805900ae42e46c181ed21c9367e02c81031fc1242e02c911d086e03047f083bd09ea125c4858d9d820623aa485c05900ae42e47f080a5012e06bc0d5832b028a242a480c7db0d2d239e473890099330f1c1e1834f19311b5e6c187cf0f7e3662238c6d708e135fe0fc82ea869f237405f8363098622f41a789108e3b1b6c34b455580b219b433084c0869f0d3c34b44e7836a0ef405f852900b213cc15184998ce2199426042698cfe1a4205fc0bf036a0164273849911ce155413485b38b661c722aac5290932239c66b83bd0aa9239e052809702a206aa24cc01f0026148c07840bf836a015c05f88e7093235e67508e8103d239ba24ccd7f0a52126466b8d789aff01642948cd71d9638bc24d8d7989d62332473c05911ce1c746bc83d103da43aa6bcc0590e3a07b48764d65894a233a471c0a7014a1b0418b48c58152029c0118631107320e404944e780b2139c4628f8d07a23e2a462c3c9078e3e42273c0591b3a385205fc0bf00b2367c27383c9078e442a273d10507a2440a05fc1b5017e0ccc3238d98817f14a405f856f077a14a466b84e70aab1554443852919ae396476a8e330aa612944624555878e0f2482881031fe1139e1de852919ae016413488871aca449a134c52919ae016472a8ecb0aaa38bc24d88c4817f029404b8331017d06d61de80a709ce09a447180011afe06d41e383c3079236ec6dc9123221615d48af8d790d7536ee6d291229b73238c0da826911cf0f241e38057218607b487841b5836a)) (q (ReplayFast.packedGroup 6 0x417e2bf86130bd1417633882a6a0b705e40ac50578492032c1454a8d8d0219fc5465055835e056a829c0af013a0a2a827d18309812b0e33f86811585407e80f85f30bea289280fca690c022fd2510d01f0bea17bc53647898f1217cc2fa85ef1441410e8218c5b0bea291a821c5ef0bf6291281fc1a10679142608b8508a0531a7462e4fa58d3a3e9280fcc810bf629a280bc5150a1a302a3c4c78917e21804532501586a60ff23c4c5f90bf6287a398c7310f1131be63785fb0bee2962807c68115c931be63785ff14c9403602280889daf449489483c31dad402e345858f0ce5401e02280cb0111400e33686632005401622e8556a00707742e450018cea31227ffd1410d213fee34486729f2b17c47ca4ff39fe6145c28c897a9fe72f7428f89a09fdb318c28b8be89fd730442888bd09fbf3f141044a29945214345154ddd8c0e37724c2cfdf0a1a144c4c24fdf981214644c14ce58be2339446a4fd58bfe19727e8c7a711a920461b688d70f4f20443d34c3788ee30da4cac51d13293f2e7b682b69f8b162c2d14cad8bfa0dbc65649958a1e14544ca4fb38a1e146c5ed472d8e5a1d1a7d5c67d18913e9623c8cac9f3b0dbc6554f9b839a450a5e9c50f0a3614545e94f9793ae03e451f4f958bea27ea7c8c5210ad53cee79d87a69f1b146c2f149378a2a24da372c6e50fa53e2e389926a8f7703343dd8286995b19e46564f8980e2050a7c0c77d0e0604527b9c5f11ee53db6057809d1ed92f8e5f185ff0bfa287a5f1ca590c022f8a7b9c5f50be6286a7b7c475091d3db61438f349ec7168c2e8838892f325e47b189750a2e26127b1c5190a3e2f224bcc51b0a2a14744bc4f6196ae147c4ac4f4d84be08aa7a3c5f30be22f9a79dc70509293cd622586489e570dbc793c5fd028d205e23c88169e4b45c42cb4f2384b6192247cc69b0af617c447c4e65813602747324f1f8d12172278cc18d12bd3c5e2ac8f15a3121a42786c2ff1bc13c2601d88949dff00ac016820f015e18c2767c0ab015a399264ec78719393a8e1bf8d749d3b12140184e8da54a1a42593c5f1164d2c1629287d50eea2c1240bc69b0afe19f43e688169d17124c738c7050f4d39ae8a483229ccb083c0178630969b19f45a688789cbb112c3144e5b8cba39163ea86969c871ed43e08634825302ec0944e3d987a2ed456b8e3781f2466271ac4cf09ca2e72718c4870ce538866308c7d178a312c1ca852b2255387e2438ca69c3b32ac3ea4ced99da3aba70cc5f116f1385e07486949c2b1af42b84e13992e1252708c4db0929381613f82309bdb02ac0d74deba3121a5a6f3c6131851379664b848c9bc70dfc2d14de1834644da6efc3850b4537761408c9a98eb17bc63a4ddb84920a3a6ecc7d50d21201601d88049baf136426d84c5175937567ba8f910aa63e4a51ccc7f0bee31c2484c4e912111d960b68764817302e451c473d82e21cf26dec23f257d002e060800a82830bd40a04d298a1e34a246bc5f111ad1e8e05d87a299e709346794757847e1d5a1cbc43b072d362e0e08dbc91cb05fc4724d758a4a362a65dc6bf1ae916662f8859890f317bc43c474b8a2a32ea05ac0b50e9536de000916c99eb04bc01691bd015a18c40be80928f070084053820f003e02948d791e9077607fc06a805908e6008c054863100f610ec67a8057081208dc6db84a30a92125c0b580932446030c3c183189ba719d48a84dd182fe038a36bc5b70dad373e2288255016137366e68e6b03da41ca6e6c1e903d63a726e5c44d095e256a6e3c4610aad1b6e36d91389b8b06944694dc390f21ed43e086369b8307342ff8cbc9b7f092c0f24dbd8586078a6ddc5f70b292d365a686909b5f18e466d86969b5b19c41694da586621f921cec343073936562288d8983021512365c1b90d9532fe65f82f105ea25626c0c99305ea2ca24bbc50f12ed35de5f28d770bf217dc5f14d7797ca31bc2fe8bf097cb17bc2f985f117c935c651885fb185525de28e851b12ed3596346868b076d357648f892506de248268bc0bb087204a20a0c513028134263398357196b163c0184c9b8d7e192264cc5b91a1113fe0df84fe81c7038c8d7428d9aba07b414648e588921512453c2870c0e0a3a3f2c0cd035206bc143828f0c4b148c35e8d8e8c47188c05786248daf1984333866d2356092c0f045b3808e022227ac06301aa05ac368434f8996134426b8c1a855f17f42ca41478cfa15e44728692817f025c00987e5011100ee15784f50076015c05f8147069e389c71188a7066238a421fc1e91c490d3e1de8023002610fc1c4834e887f0f1c21f80a5012e14940d58fa4887f0ef41e383bb00ae3eec36b8fb303d23f2a0a3c2af0076051c1e3843e828f0abc05f8e31028e23a205fc2af00760ef41a78d71017e00ec27a82af069e0ef46d283bb01ca1aec36084e785b6115e14b82a6887f015c7dd81eb1f650d3e6dd83c3078e3f92157c0bf01fe00ec22b85b3017e13d407e8d8109ce158c1a780a9004635941fc82ae869f3b1415cc3bf1dad0abe05f84f50b66115c6b280fd1b02139c2b3856901ca345c35d82af0563199415342af807611040b980bf01fa115c2738c9909ea16cc6c08d77092e152c053804d1b860abc11b8d89069e018405c8dc1257a1b54299869d1b2a00ec22b8c9902e602fc06884410b66) (q (ReplayFast.packedGroup 6 0x45f490784750c9e227c3284d39a142398c69c9058a41f19d434b920f0fa945f68ba917ca41f1dd4246865d0bea30b2841d0dd2106084c8684547990607e45a941c58a8e011c0e280cb011a107c143824b1b46180c323914ca4171a3471851f193de29bc5348a371496298c4eb8817852a19d440b5109854e1f1e0768030838b32c40e2859f0a8e011c0348603105a1f1c292837d0c7e192435786bd22124704888c299053600c2884c82d008e0d8c03482970f96139c26c80e501da00c40e482c9235611d488847c7808e33ec1c4809b013202740648cf706a20c5432486bd0a8a44248c291af05b613dc26c87c6a21333ec04d8099062a024c27391f70d1a0e568848394a35b27bc52b8a6f140a407c34f82f118ce19d45708c48a1e70a74879501380ae029c8f8463f8c7e38d435d47c7a0260c7c868932921f107162a386030416095432486bd041602bc3e380ab041a071427f836305460a9c07284f70a8a0b6c26c9097222211d444f9108a22329bc38e8a3689b3476c26c510994ae292c2958a3e872b295c50a8a3f144a298c22e8394a143483c85050f3853e00c271ad1ad012522966418bc5210230cc4528b528a8f32c42a34e2188ba156a2a3c047010e38d43018389005e482c710822b0a8e083c65082530125388613d864703c2368c35d4547808e021c1c4802f0456192467e820f0d5e02ac05784f7008e021c1c4835106c643cc2638547212e41b416d8bd309ce47dc072867b098e3884328c6750d2219443ea8775092a30442958c06a1e713dc2a284b8a18b442c88490b321f244147579111202609142d5816d001531be2728c6ea12f425c87981e9218938461789000914b17cc33c82f108ba2292633c5151c2119466358c1d18ce31446368651102d1bbe2f986eea41f07bc0f48e769bc30bfc1788de09c6b180c71a8641045538d612a8e35041d48363468487053e19ca650c5231941139626c84e309c944a68948b3ea4170554273c4e7055138867108c6ca1472f141b48c32a00b2d545af836916d9209641290fc98df31bc34b8bc518c230cc5fd90a318d931be3ea87dd0eea1c1c6378d73174e2f448028c1c98df31445ed8c6f0aad480626d8a7689b32f1461984d918d9242e5c78b8716da2ddc48591a4863f43e486e831f207942868508d391d2947fe8598eaf03d6420a8fbc04923ee0e228fec29f054d47ee0a986baa3f3021c3ff51f7852e0d5a8f5c2f105dd461e5858b29230e2c9206ec0dd01be19ca3f9c5250fe544a65858b1923d62c921cac395225147ae22e91ea98cb075c63251f1814a0c5416651ef8bf24002621c67f0cfa310a8f6c5f91a5547ae1b484d9224547a6043822ea3cf0d4c2d14feb8a462c1a7d9cfb31fd5478e009802300b20e3c1f043f387e645928f0c42b07e7231c1f9916aa3b7138c2758a06a3b3138c51b4ba189c613ac5d051d589d6138c5d3508589c6135c513478188f2143c3c0507f89c22f1226ac4d509c2132c5d544d5980213545d04fe59fca13842658bae9fcb2e9c26a8c069fc328d42658a3c9c5b3f9471683c71fc122e62bd88b895d31a04574482d807620b22f5c1f707c617aa832d065210a179483f51d18af6179a8e7cae10d21473607c8fd6a39714a413ac47704e9430627685748b3316646b9481f8a4615d23c0d0c10c351cc628784770d0e03e439884a9022e1e040ac8775103d470616d82a2a37f02742a451bba376143c2888bcea377303c28d8bd8a37311e423e8c04a09f44ac82751b78d7e465419f4cb58d1219cc2c6c58d196946d68058030a3671a047cdc57b0be23e6a480c9010b2d215642a87d2a31317c48c451a1a58a1a528cfc605085d4676242858d1ff5466694f846c8e331c6437049018dd624028c8cd050d2d342e0e68d0b0d2d46362ff85f1146146263488d0ba282342a398c68701f21cc42834e7189de2ff45cf8e37156916667388598a2fb31442878c1ca2eb14542868c10a2df045c0ac4c6f88ba2ec2604c2f71811296e63785ef0bea17c452d516d8a2a28a28b4c57b0bd1457634d917111a9456e1388a64a2af15fc34286130b5f075c2d747318e6212a23c5c78b0bcd45462498e7111a93dce072849497c73dcc5f1514b839a27e28a4c36f1fa1451e25d84bd089a15128a2c2711b5d44e61f19133890a0e8c1b04c9d8a1a3274282513185ee06547c586aca257112415b512584d618da881c4850ce543ee230826b1b5d43863ba92c5091d434e1f18424a19b0f8c1b18424a1831e1428350a581de0a9a851c36908ba13648cf8d728f931c1c3e4509d88c211745d1509984da18da5efc51b17bd420634d8c82a0fb11241fc507b8cfe325c8c3507386d2461a392c69b0cb917160db85c50e4a4a1a2a6c54d0e9a0dda604c195064d2f4e5e98c088ddf11e41f384d906d2117424684170dde1de2838c479227540a600c8e35805e0e22604cc091c23145c2868bc698132f242888c089997161c6654de59722145c5cf4d718d3640a232dcd710bde17d451946518cb619446f24dd78d3a1a6c60544e5983a13945d34c1b89d2307238ec71d09212ea62fa8fa4899b099c19044c7898e375c71a84cc89a7145470844c789a62ea426344d397fa306c2698b9e9753132426f8ba8898f2ecc2638c3aa0db42cc75781ed21b9133660284cd17492b86340867d15c1) (ReplayFast.packedGroup 6 0x30c09284b70b9608bc67e87530c0608c42928401045e172c10887150ffe00ac48586470c820a440568431089245348d78c9309460fbc98e920305a2127c0ff816f007a04a23a9c0c3096e3cf4301859f0ea61c52835c621041d37b604d8deca0ab05dc8d74fcba4222e3a7d5c1eb1d493e9e15b80929eeb162c3a94f6d890a0d8279ec603045e08c42d1827b0b16083a718c68d2205388667b86488e2b08bc118827b041d12de2e584b68c7f0a5c66644b7896e130c38a80c30c0618fc71086bd23c215aa31fc715024a180c71086bd0c7d388627284b69c2313a45e4421d83f2087225bc5cb0c0612dc35e8125018638440d8916506fa3db43184e118c0612dc35e8715024a18fe7e5863e8e670c1c39982d08c7f180c35e863f0c92191c66980930d7512de09284b7171e30cc63686790a2a29bc6369081190617d489847bf8d1238c23a9c6030ea512de25b87150186180c21581250d2e172c3df87150186384414c8297041a46b4710818502be0a8427b90829c431f743838f751c4138465e9901f024a3c2425b86970faa1dd42e587bf0cea180c85284f7054e0a8c07682db1f1638442d191290b12162c34f80310cba3eac17b88489c2303945e9836323ee41ac24a867b164a375c7084ba9812a027c82a44b7824a3c242e582910d2e1f7438387d50eea1cec38a80c30c063cf4149866f05320a6c14b85a302c60e1402491ad096e05740af8117030a2ea47104f3d824a1c540618603214a0a9c0768f3d085e0d4c7d3506b96fe134c5b64f3d9e7a16241fe4fa78c6202b467f8f39a35e056a25bc35306c60e2402490a502ba057c33882930cca045c472818509ee12dc71091eb1e71058e03781629e7b180c8f38f629e5f3cbc8648f3d042e41da79ccb25167e14548c34f2f9e5e084c10d8f389e5f3cbc10a906a9f170c1c0498db39b660fba7bacf8b0fbd398e28a855a9c432dfc5aa8b5f18ce38823dfc715024a030c3018cd3072a242c04987be9c7b025405082869b1703340d7490b8c0618c415b837d085d1d76124820a872b02bc1ca47158a4613943ae81250a4a142c2e587148ebb172c092850b0a4a35c433a86970faa1dd4485901f0eba0bc472d471592161c546c54dd585e227ba669c79b19a5362e5378bfb1866425c6304395813a0a1a092c0c30c061afc0928523034a0e52399d1c924761cca3d1c03f0f4513666d98306872b1aec33383130b45049635f80c30c06071409286bb09ee128416883ef09b2086c10b8307006a09f410543138f06056c0af806b2442036c92c80490126058e1a98030824b180c06181c50b961afc2858525024a066c0a884f7054e0aa433886650cde0a6414b8d8b06560cc42d19147098e0e5410683130cea058a1cac3531e6a0fe2092c5250a16180c06181c50b961afc6b881251a660a8c3e582a906760cfc2cf86710cca03bc13e8f6306320d440c084c1241e407c189839515c21a4480087d505e61dd43ae412585b2180c292850b038a172c27283130cea0492624c3fd0b12479a189cc33062631b23a9c019005e3d8a38bc6ef1eea386c0818f58838b0a0411840c38c0601a40e286bf0186069465087831b8a4564279853d0a7646548db833d19360b6412d83188187071430180c30a4a05540a982a709ca19c4332866f052e168c27b804707120d4425e853f1c7a1bbc6ea4715a1462fea377c6d31c6604247d346d381fa03fc72c431399062f145fd86ef18c109de67b8c9a8333094c1074163824a398c5374125a03e35c457086910faa1dd43ae91f105e63122061c6030b961afc18d80690c5e04cc35d86670f064a2c1f785a31962024c194832b060e0f94061922303fe058c1dd80d50626152c0cc87150e2e470c36981250e9236cc108807d045609dc3d28cfd0ea536ce8e48db28627197c33484f70942131c18984bca44732c4049871b24424614043820d1b6508062f282008ebb2c9459a8b0b0eba2c62910c02f005646bc38d80ad243b18c4049431f8c8e0c7a266c2f7099946fe04c91bea433096c3165213889a0ed22a3c54714dd48465a982ff15d5483e26184b9098d44268d78158838b180c0e285a30b1619bc90780691e12429488450058cea396a7d5ca0517122db45c78b01170e0bcc2fa86791f55242e802890aa1d73a7c87383c321d530de8dc8c37181d483e0e286030b12168a850cf35056d425e17b86011f4907162e581c49cc72bac5a98c8317f634746304c6f85e60bdc580489f8d1643cc339465185fe2d3a0e2c1c50422011c30186510196191c0468287083e092c6d1914c8ca3180c65886510a461af431f86488df30d44888465189ca07143288b6d171e2e1c5808b7f171219e428a867d0d3e0bcc37c465180d2011c78484e5038a227c27b84a12106167c1b1865106fa444415380e501da00c416d81c9059246ac23a8c6f178a151c02f8e9098df1a5c38e87df183a1c4c452c19524d5194627290830422011c1b1807119f60e2404c809d06a219446368bfb18ce2292328c2f709ca0b6c27380e50a8a45f43288c6e99bf2c040fc8b8897530bdc66f8ba905d9337e33a8211203e2d3c5438b3f0d36319c66f4ba985fe07e4572489f89ca0714108836319fa0834017829905460a9c27b80e505b6082c05580af076a151484b917d12160bdc3288c3319062ea463046519ae2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x189e17886de8c3b4a9477742d58b8207820b6cde902da3bf477281ef0c4e3baa0b6ccd925663b8c958804f02ee05ec0bc8edf1dc23bec777816d1dda3b9c31992bf048e018c0b080ad063a0c243718497094a187477985a505a905b60818ee31dda01440b692bf81823bda0f2c4a5073d05b60bc8eef048e05ec77d844502ee3b84031816101560b9418e92db0dc618cc30e85a503ca33f4155816d1dd118ce055862f22be3bac3198ef68c4f02b405586410b76189a004c0091dd20e842d28cfca5770aac0ef52b983020c6295bc44f0259350e12d832f256d1cae12d8c99089e00a405840078b4a3bdc1288ee900ca092c77582591dfa014411980c7087218cc68d4005800a001c6a141d983b21bec39552b59dc6040c6f452b382063b7a958c4391ded04ae0958ee0a55b019411f9208a557114431452a986523bb2952c2c51dd94a8e0f48ee4a54310d477b529f818e3bda94ec1ef1dc90fa61f484c0a5370f6c64c52998c0a22a2891d2991d860f1c8915299877e0f0c76a529789c613a460945378aa614da837cadd170a0bfc5a35067896612b43395063940a3d3e4eb82ff13dd3c1681e8e51020e3e8a780c107021a043c7a742139e02085c1098f049e033c0410a8fae94ab28ac52a4ea78a4a1092233c4671d4d08d611a90630472419a11ac235047e41ba3b6c5c90bad0fb63b68b0907d94a5667e822e801b00341cc5293a04e4a3e7dc81031ced4a360bf91bca32f19bc150829905360d840258030a06b078416b4b7395822c9417f8b6c96532ca456382ff16e53fde34f8b0a9f070a545854f6788c2156a7b2c4770992123a458c479113b03a424742eba26e465c17547b380d201b43d94899913a22c428888988f170f9c2f9878b0a093d7610b82151ef523e633b88f89e3718348a64d0f80d201b46874e87a06a040c7e74e8581fe3e0a688cd111eb904e678d8ff702723d9a6fac0a1013e0c526f9c1391e3911962328f649bdf37cc7428def042637d2742c215042e3982739ce730bca3a1272fd2bd247537ce6f98e5f04363a1a7ffc29108552d8e34d85f30a3e19724accb630a322562595cfff11a925269468b2b0a322522946c5130a1a252a944c22f250f032c04552858d3617bc800527d85f6146432e527586de2352939c5f70c6d120e0d2856e8023120c00851d38f3e16523a6d1d30e9945762f8915c83471a040d14c1589d23052938c68b05ad49be0fc82eea4db3c7c1d585da8b5f1a142d74f4d85e20bfc175832103ee3d328a9c69f05e2454a934c25703be07041515261839a363292fc25719150876179821ca4bb0eac25e525b99563762165c6730b9246ac12b82cb03bd495e17b8320a4ab095c1628c8aa4a714d4928c299054543a61e690e8a14703942734c93992600c267dc4512145108e8fd84230c1633ea923c04f248d492e358822b1f15491e02880551c5d4916291812aa48348741a98092a47f114491b4f11827a04d47884c279882132c613523b82ce031418e4f7184aa083a36fc2eb05fe1b7a7b4c6790a3a19727b2cf651de53d7e7af8ee69ecb3dc409b8f649ebf3d7c09b8f6899b7336c31c488f8bca223a91cc1ed1f7948de12d86289a8f351c08781031fad347668e896e9eb73d6c08781031f993d6e91b8e289c4b38940878f5aa46f04147504e259cde0414712523583ca078416491aaa467071c1044a9b99ea07fa41ac6810cfe2a6a176c29505d9042608488351c193c4e03280631e2548c607e8eeca1ef42b415990f6a45f06fc12881dea45b111c1ac812c96ff48b45bf818d12cd48b60ca818b134d489e1ef85d8a0fb0d4c83e5225888a10e42ab522380a2014c15f52118d6a08aa907c6070455482e12c81e4a407138c8e151f78a3a03a424a4f819f021252842c6710cca12ea52aca3509ba2952515c4e909c628aa7f0d0851fc147c624384bca3d70b643a151e785ea19728f0c2d90f9544b61408fa98d7e0cf272dc6750a3e0be472d4e439c86179a21ec43d086e11148964f7798e217f45f94f5588760d2c1cc479182e61e42084c10902063d527adc1031f690c0618083209a7f34fc7d48f7702063d6a7d4c0ff02123ea2882d105094a3f5a758c5170cb935067ec8d411d61371e34688ce90e31a7c34d88708a07145c6e340d7823a140a068c0d701a2123a8b8d171055d3c5e28a84db1e2d336e66d8692a3a3015c337866105a5470e28e9000a36f0a4c2ef51ad88ee34166828690a3370a5417f82baa30f1a2c690516981e60afa8b2c68b0b9136f60e3820e82db05b46de47f3810e1fca8a3c5f123a1377e2f891689b8b1b046e24985932a2612473c60d1bbd23562f888d4918b460c04940f380a203ca214c8c511cd06ee46281ba884f10a435c84269fab19dc7ea427f84fe09e405851298a221782881c049230a03c2839c51b20e543ce02483888347068c34950c98a2611e4074848f23360502851c24f19e1425e0c785190ab131fe84b8c7f0bf22fca84bc5ef0be62fda7c2cf851d5e03fc7eb5083846238161178279041d01f603e8e049f4b011c02481569e7b02ac0568628975301ac0348ba8885b01a4037842c9bcb12f490984ba992743cc9054b9585fe0c8244ec50f0a362272485c50f1f4920d608480fd1c511d4e8e28092896f069441a412988f2124a092cde50a2a146c5ca40c38c06) (ReplayFast.packedGroup 6 0x2f6a0fac1cd0bfe099c2cb89010f521c4c387926b021e07d2169c67d18b21a0456682d303a2172c2e68c5f176213ac02f86970fb61c7c0f9827123c22dda169c67d18b2161c33f8c390cf617241c983ab17620b4c1b184eb00be18ac34b42d38cfa31642e58c5f17621a045668d8505a617b43048bdb08be47848a28b7685a7137c60842cf98a219f462c82cf18be317460884e30d2e1f543d085cb18aa235c1f842cf8c5e1a0456682970c2215cc62e85ef05a62ec416782d916ee09c431b87c30fae1a5c363c4e318210b3e33e8c590b7619ec46e867f18721a04566867d18b2237c276864d059e1e942b68c110b9a350c2718c55216643740f4890085a713ac2f7867d18b21a0456686110cf61a5c3ed86d90c6e0b4c16c827116ed0b4e14b85bb05a518761a986308a9f14742a745c784da495a2abc4ed0971153e0748c94872f143464e85570c9e3c521a7c34f072e138c2748bfc8937138c60a444780de1124677439f8d6a0ce21cbc34f18760d3c26e8c04868b3e141a28f57021a38aa1a2c1070202383a161c28106710ad689183cd1d950ab62c487e306a2096635885a2840348fc36341c39a8e3c120e0c29b01da0a9a0dfc5ef20bd05b630585a282bf0bdc7ea412b8d6a109207bc69d0cf21e0205ec60d23f100361458c8f050d002620f9014800b1adc0af4003800a3bac6f481c30005001e1a883b28007000c002d29d1bd1000e77580031dee4a94773824b0b8206fa001c0051bd205b40018ee900da372436f40039de6003477b8003000e3b9c0048ede800f3bcc0068de91dee001c77a92ef0eaa2c24002816d01ee372477e806b048217941cb8ee10016047c4394003800e3bd47798de91dee0f1c002816d00063b9c12588ed01ee372414785cf111e3bf2001c00d1bd24bbc3aa9217037208f400580031dfa4aa4100824d25a1002621a8de92562013c77683291dde4aa415992ad24861b2a003c00502da01bc6e48006800b330400286b9017a4a9477386d7252a04ac2df905d001219ca095d22f045d02f66f483951dda0cc40e04005815e3304002828b072a191412c4005886202bc6f4804f000a05b410882ad0c8a229c1128ee91dca01940db8eed22be0ca4771815f1dde02f40b3823f24f21ca43ab812a855b02bc66086bb0c8e0a3c12cc7cf1dd90036006800684a3016405880290769003677b85a519fa3ba40b682591dfa092c47682511de637a40068efb19861914156929507290ab68f08dbe84b319043114251849606fc77b41e7a35607820f2c435077e1dc20dfc1bf05a9070e06681c1a5663b8a07bc2590b7623b2033c351253500261618eec800b019c77992a1000a001e9528ee6800b00240028edf04ae3bbc0b88006800b001477d800904a23ba403281c104963bac94f8edf04ae3bbc0b880af019e00ac0b682b50a9d00260048ef700ce3bcc76f80cf005637a41e381c30b4a0e7c3ac917703be0aac30c861c80133bdc0028efb00ce3bcc76f81c10056125c24e8ef901ee37a40818ee30ac6002477a81e5001500262249160800b00ac0028ee70012095c95d80051dce3b7c0b980671de612940e080cf068a47cc03281e683cb16940f040099dde019c77980cf1dbe07943c886fd257a47d40028ee702e6129402881c1068a47cc956800883cb001477382ab1dbe05cc01581e3000e077a002cedf000a0acc1568eee800b019c77981e51dfa16ac76f8173094a07040678345000a47ca156d2a31dd6019c77981e51dfa16ac156816d055633a477642ad80ce3bcc76f80cf049209347748eef0566171c3c841e5a5463bac76f817300ce3bcc25281c1019e05b41278345055a47cc0f282ab05663b8c777832f061d0ab60158065041e3ba20f2d2a31dd60d1476f817300ce3bcc25281c1019e47cc91882ab0566079477741e7a54e3ba2033cedf00ce079c7738eed05663bbc6f482ab02da0ab49518ce91dd50ab612681ed1dd5079e2e08de9005a079c37d83b483cf019c1558edf005602bc0f38ee705663bbc77691c72569019e76f81c1019e00b41568431089a111c77d8ef51dee05cc03392b123e6125c24d8ef919b20f741db4cd99bd2170436f42ad9dee00b467183b3055a3bec66c8de8855b4ac40168ce3076a16941d98487092e3b7c0e080cf198205cc21b91f300c600147708ee701c20ab266cc4af19b1338e6f486fb87ba33622e3c6fb0d95153e8f982ab03c50fb63648538868b4ac477b42ad8b86171c33941c3805607820e0c1c1046600ac0ef81c103863bf4123861c81f703ec8bc8f5483870704119802b05590706773823d1dd208cc015820e837f06fc66081c10386419c66c8de8837f00bc096922d256e0edc218844d1dea3bf477d92a51dce06fc77485e507ba0f6c77c8de91de2338c2a7834507da1d3a801c29d2006402a954ceef02e23b7a0f2c25b02da33a2006c00d02ea05a47778ee3255209340b68cc10fc900361e392b108860154120806505ca0c748bb92bd258207942d58ee71b7e0aac76f84a5001a1e420f2c0650482110c02a92b1063a4af41e381e4a5830154958831d257a0f1c2d281e583ca3b7a100c2410401330e2d28cc31dce092c14592950c161752661c5a50b56330c77e416d82da37a295fc6cd08d905b60b686df8dbe3b9a958c0c11bd14a966f486df83d63b92319c3bf0f5d)) (q (ReplayFast.packedGroup 6 0x156c0608fa302e6125c69d844100ae4a4c05380a5062e3a0c12182b30fea1a5c8f987d50eea0342187c911061e1d0c0c28881116a03e4467430f8e860aac052809703520c3c0a281af0a463c243c180a9014e016402b84ed19ae159418b83e10d7616848f186d7083a18a4862884f89c622f23a1c0a5012e06a41878145035e148c78487830152029c02c80570e8613b466b856507c21aec2d091e30dae107431483152026431427188528e87029404b81a9061e053c07281af030a22043e5878320ae215c4298ab10d2211dc3ea87df0eea1c4c7b284910a360d8c4278f550dae20843f58860861f029404b81af030a3c241a2874309da219c44080a5014e0c3c48888b51d0a03e459448b59a0e21da450c05900ae3f72442c8a1116a22127eed0f71fb941d635e8648a0d3144c60a505f80ae0b6c14b9270a0bb07bc74050578cfe1a0442b504185e60bd448e4f0f937e0bec49644598c2a116431a440f8c26103c31a4d118a3a03a47b241398272344209ec5e521b504e609c813d026a3c3a388c71104391d361a181e50e9a0dda7f7d33714d93f6e8df856c9e531a3425e8d910cd219c440c4a6b84ce09c45354f0b8cee19e46114ac78cfe2b1a649c0bb018a3ca2221c343088520667188c9288870154221920681ef0bd407b421b9032086c78584111fdd3d5630681b09e5b15d40bd856a8403080404948d188422342742ce851d4921b6319886d0fd9373e0368dce8fe305f43f8495d92ba255210ad0691e5a085483a45e78a562eba207c40f0806179a626cfdb22c525ae28f851b12d52afe17d89de95632ac426584e315892ac655884d7157d1c6e61984dd18d9055e38d8156887710ec6268f54a04b146c1b78f3b0b2d408e0bf8449235e00b431845b3885616cc2124c95831a1374864470d8cee17dc60a45518cee457207bc479023a1a7c07b8c950aa21bd20a0c18d09d2050438687d70d2d406e26d8d5aa03330ac2f98bcca017161c0b64ff1820a380a791c315049a3c8a7f1c5f90bee2fa27edd2131b2125764ae89669fa332141388b8e9f830a3c11442ed85fe0bb24aec2ff127d25664ac851d0a2a25727d6cbcb0bde2f32708c4e31c213ea62f88bf49c3338645bd4f9d832a062c4a54f9187b6168a571cc810be231da56dcadb0be22b8a11fc243047e426a77ccef916f6062c4d1487b807621ea7c2c6650cd619c46de40e181c204ba563c681158d3b962fd90989b0f17f477248b18a1e22c210ec5f5043910ee21d8d8689071b042414633886a18ca7b9c54b059d3d9e11190568e67475c39945a780d2169a3f0c6050fc13d8e140920e838b181c0e2488f829e223a789c0611e251cc626587309eaf19f48f747158c0e1c5278ec5f122913c5630090fa8da7180c7b144f58be23f42214c05109e906ee21485670375040608086d29e0b14848604f038a9645b275ec4a7085536b606488d08257148409585748717011c1a9841f0715346e3318dac878305d468d42b5856a448c1e483c507823b0215ac2b51d7a0f3c1e58ec89d7b44741e88ebc856b0ad488f47918cc219bc33387909dfb1484304837f08493bee35e8f909df306340ca89609def145c1b784db24b53bd62748deb234d387670e86969de7145c7b34d2385fe348a2a6c5790b021532778c0f91fe13bbe30d922b05d93bb60eb81f2895311dc33f84db0a2a1a4478b87d50fa61dd43bf8f6501fa12a2396cdc10e5a49aa36fc5f90dbd3bae14987cc9a470a546914ee98cf2325240fc6c1103d215642a869099bb3374349450788f2349c28380e522dd3b9e1b18f729dcb146c7ce454f8cf2153a771c0f909963d62770c0e91a09120e29184829dbf15e42d74ebf89ae473236dc51d01d21b6c7b24e9d8d7a14842b842b5856a449a161c6bf05853a1e63e8c850c26320a741ce871d49392e8208fdb02063aca707c5f10bfe27fa6f4c58f041d37262e880c29b3f138c603406580ca493a109c049071900fe01f82131e05351e2c38ffa9a870934145809919891f0e34f82950f991cfe3e1873f0b5d09a6267826899df46547d44ce9a0b241e41598fb099c72c6422f8b0a928311dc33f8d0488a3114490c464383ba072231ec6430c7a1aea2ddc5bb241524664a0891b05e224624a0c2f705e625024f6c2fb05ea27b266cc4490c391be602c86f899873b042028ebe843720647f1403f80e2084c7d6821b1f8100ce019803d007e399a660c7e3076532be00c802b01e1327607780ed0b1930ee02487aa987303240474c158d3e479a602c631084d2ff680c8f1d042e408a0dfc1f9037d2c262f086530b2924061b7915091db037c74e463f852e18fc8da48df8bfa17cc63948a7991205b237ac2f50dea0502447c0c910e7011404547918fc60eda3c0ccaf054d1dc6888921d0ce51ca626d90008e1f1c3c3948e4f03d64092394c1ef1b3d1c3e80d8e4b03da406237ec60725311bee34f82f520011b7e230863486bf0d7c1fe46d78c0a1af489e46cb9d06154c73f46c785fe062c0d144c98d0e13248d6462ba2220a9a2cbc36f055d0fc6329914285a7062c48142cf859e0b4c62a867d18b21a04566864d052e47845bb81f514960a9c07283f1133e062c17c86c70d2e1f743ef87010e260454193805f04e22ec42e78c5e8ae71a5c08887010fb90fc63278c1109c61c741b783631aea) (q (ReplayFast.packedGroup 6 0x29c1048097011a00ec02b801f04de03c40d2870f021e21144108833106220bc28d84c884df015c13785331c1607a4706453383d607bc7be449da3c200ea060c03b01820b64060803b0d821e0c24e85430d76182c29945438076030400f80130a4603c48f5449d814e025c02b849c8a67474405480a700b2015c31491650ba90306060886688cb138c074902484eb19f470b426f80ae3de470481ed1ef504c602c8057051a04c46af410d81e20a9a060c0c10a52043426184ed12221a0489b87d30efe233c13a88bc821b04344278910821b09bc060803b021a1e0c053809700b2015c21f84cb034a150c1f083630b4217542328d9125563c7a232c8cd119244dc8a084648997015c3878f5b0e86389221fc03b06620ca46a78d6b1c660acc75d426f821a00ec02b80f9087e135c26588ba818304341378cd70a6603044664591911638ca299ccd70076015c46784d701f210fe7198d6b1f7909be26184ed087e44dc3ea877504de22bc01d8dc5101a22c4461426f898644dc3ea877509da00ec36087830152025c011801301f20f7c6e285330d7609bc3068089180909be05480970046004c13745338152025c01180130a4209be1fc826f0116086a21fc4ed021a233407c88bb0076015c00f80130a6610fc6e2881b01e203a47a94533917600ec00f80131b8a206c07880e91c0510fe0f6886100760cc445d803b0d82029404b801f002637142b8881b01e2491429080e901163492086c0570b2213b4299810d087e2332299c03b0d821e0c053809700b2007c00985630aba35140788c9f067e1aec145860b054648fc33886650cde0b2c2ea410d898644dc27683bd00ae10fc3ee87010faa1dd42a58059115e19ec2998731021a3f4c159872c8e6303d47ec8169022114ce01d80e501d235140d2880c821b152c01d801f002614cc7c3810d1a811cb601d8d3b11420cbc689467b80b2015c7dc90ad1cee42d407a80ff0a67110429945918076007c0098345021a070a24ec28b1a71119646a88ca887f03e47dc8e2b03d63ec2143c5290e6106be1e1904a82d700ec3c18097002612dc31286d7011904360d280f081f7016423284a50435030601d84831036007c00988bb01e203a4771403b8076030482f80a7014a0c52059c27124e500ee440878301f604340b5803b0316065447486250dae202c40d8813101e3cac403403b922203ec01d80b30cfa13ea059c0c10166130c34b87df0e2603ec0b582db052e22043c18057035e097c746832505f20bc417e82d70d1a200431284f0835f029404b8057035e06a4387426f912e226c6888806835f03ec0b58783014a025c02b8625035e1c3a0ddc6b70c9105ae06080b3021a175c16d82970f06029c052809700ae008c010828702d61c3c0d784ed09ce164407291670ce619ec0dd884510621a5441b41bb8f060084011810d018202cc02b8097014e0a1c0b5870f014a06bc2c882db052e175c27384ed22ce19cc33d84c311020bdc1338e8d11de1cb447d416b81f622040ca88e9016604340098021012e029c14384c30f06139c36b820901ca0234087883b106220bc8128579107d043e01f81031bdd043607d80b3098600ec44087830ba2180c448888d0d2e1f7c389810d105a49ac0c5887b19422012086c881018202cc01d85d11122130c34b87df0e26180c02b84e703760434387825f064e0be442b8804821b22043c1818b10f6189440240fb91fa24344408271122216ac48240b3816603043c180a7014a03ec7378743021a3a8207dc0fb01821e0c05380a503da220c086cda5112903ee0598783014e029402b8d4f20c21f943a190a681671e0c05380a5021e1f94059888303da07bc44440b3814e043c3c180a50fca015c0598e29087e389a059c0a7021e1e0c052810d0fca025c0d4814f028a04cc440805900ae013407d8e751cf638ec6f8888904de0984031816b01661b8439084351ab103ee053810f0f06029408687e5012e06a40a280c100b2238c0f48e9b1c7e127407d82ab0566471c74b40fb81aa05ac02c8e9b007603ec69e8dcc91c7029c0878783014a04343f280c1012e06a40a2888100b239a47308e39093a09bc130806302d6035416d82ab23e610d4736410d8f06029c0528d49021a1f946a881e91aa50436086810703d63d42087c89500ae1c3c7ad810f020a38940f48e26912b22547848d990ba2328c29091e2912b23a444a88b589d2137445d4895910223a40ca80a5012e06bc72c8d4f03d64082445c05724723f32442ce4f1f42041c819488380ae2184083907703d6429a430c0571f5e07ac7db47af9bde3cbc083803e8f1f184c7724399886a0e62299cd5b0a661e3c90287af073211ec2484857807622443c184f70a461af436b82df1106222c4428f268feb061c22144fb912a173c47e401189f600423a1c05703de07a474045ab8cfa17bc3098cdc8acb1a748944451810e1834118441d8bfa3bda18bc5d123c50c3e2fe857922e10bb617882ec859b143c28340c1917a0c3c0608d411a76015c9498881014e02941668e83062e461c47e85ab08a2392a166c05705fa0b3420e40c19102007c009830f1a8a03c40e18529018213c4469901311c63a0c20ec86705fe21da060c529018205ce02c80571a36329a060c30f11023c240e184ed11d206547288515098624446a280e50f32) (ReplayFast.packedGroup 6 0x368c399480591be2fa2001c0031eba3daa3fdc0190ff5200602482a68ffb091c11d90e28ff70a9c02287148ff3006c67347e585f224622b2cb630aca260a3e4c4d71b3d1f1e06d812e8eb31a7c3ac47a98d3631ca3d3c2f91ed11e962a18ffa8f33121429943f987f225ac5c8412182422e423cac4e31dc11e0e3a58bc48ee31af429085748eb30bcc7ea4757839a0d223a5caa30d022c2c5db8ba7052a138c33a8ff7177e15ec34887d50f9a11e45d8474385e2065478646c38d864532398c6c124c91cb6308926c8e57069440f471189c62a620aec52502b9071e0e3820c8dcf1f8c3ad46d18a3234aa365c03f020e37ba33dc11d2275196604e80ad035118fe08181eb203918d67838fb1042e3f0a21dc5010875101e20384038c6a10142018f3e8c6b43f42088f40815302a46cd8403082237f2203cf43220e101c87f46338a224002315cf5b2065189e0fc86268b63032c147428385062bb417b89da833b027c055819c8b5f05f482d4591995e0a9a2c6c0cb011d004e0098dce8b03004c794457d802620622aac0130c55153600988a6888f004c2234543802623b22a0c0130b1914ce0098cb48a5f004c64e450980261dc2283c0130c7d14160098cee89f7004c39544d18026227a267c0131911132e009919684ff004c13f44c9802633ea0b1c01302c5127600991108933004c6844467802621a2231c01319e1116e0098cf288ab004c57a443f80261e92214c013232902c600980b08063004c018441d85f2062c19343f98a3a146c4b4419d802602b40ce42af8a360dbc20e864d0c9e1e9c157439d9b0e37621ccc3631ae90c5e271831682bb021c3f9815d07c614221bac4e30a9d0dce14982a286930d246c640418082047a1a6c60d23d10d2638887a8824342745cf411f823e048436843179b0e3912182c2f30bc10a0e17982f113e109be33e8d2a84d30bcc69541d585ea3d5a0e9cd870f8105ce3e486de82d705dc0a281a880eb00f410b81b700ea1b9c3ab40fb894a21b207ac01301de1f1a060c0870a4a331c0ae87150056415205fc0cd1bb502a66618df8814b0f0c85d409786860dd202cc64b0caa341202bc609050500ee2fe856480431b0490a40139e12015c009802111d200ec267849700b213c442c80f91fae10fc2c8405984d21f4c3bf852b08fa463c254885280af004c24b803b004223a405480a510ca134407c88d90a8214ac2788ff48027004c488404d8be634b2009c03b0026008447488cf10ce1a046e987d50fba1dd43c38707009a14a402b88bd11ba4b1480d404d89d2142c8c591a7103a149445688bd11ba11e46b984030a0900ee01d82d91a42371c488803b05b2461c8f5802111d2133c07288fd234a1f543ba874b1179008e072901a803f11dc3e140138042029404b80230356008402684f1004201341a78023003e004c0788716809b008c00f8013009a03c4153805780b21262026c52900460084474881d1dea2442011c8bd00422444011804d11d2145427481850076219c02b85590f3203948f540578076016402b8529017e05cc3468ca706561e5205fc03b00b213c446782d92209013601088e90a2a244427486750046061434091371e2e1f543e987dd0eea1cd4383855b086e21dc34f829501f6029c02688dc814f03d40ba86dc809b1fe41de804d08f234a46b985df01ce03ac1a480a711fa13ec2e6890d11e611a42be86d0814f0d242c0854d08c61b42011c02310ce029c0108023017e13c424b80572526074c0eb81d51a7604cc01088e9077a01341ef84671a320d0c1ce84350eaa481490f87a30182064c0c48db0818335147d18e511e42017402d814b08523ff2053c021004602fc2788497098623a41de805900ae029c2aa891110ce22f489b86810a2a1f543ed87d30fba1dd437887350e0e09bc30892251e3e23f40eb816b0b620c147cf902d0ab6393407a80c101fe1d6434a83ec860b015c18281030d950c1602b8fbf0aa63eea137d1370fa61cd43ed86d90de21f543c387750a2a1a043fc867500b2013413781d503ae074c47e8689098217342e7847511e62434246848f11ba17dc1b9836724e6039c283852f0c6a031c29686d084df1dd402c816b0b5e23f434484c108ea1f0c43b416b80ae195c32c848f057e03f407f8e4c814f00844748023017e130c27885291222125c1de80a710cd04c619686ba814f1a0445e8515231605ac78b818903261fe489b87dd0e0e1f4c39a87d50eea00ec3c180a7014a013418c887701f6482490280c104de1f3c098426f8d3e00ec3c185ed0d6a400419e82f3108e0a0478d890d0a0622b20b5c03b0f06115422d88ad121a043e3028c8e81f70a540ea8305057503063198399069a123205fc1c3004223a445a84cb087e219a011c02100760b64690868d09e2070a010c03b0f061b0406080211b1e00ec05380a5003e004c291852101e20c5c2b391eb063244b2010c0c10ba2008c00f80210182148418b84ed0aba159c26180130a4603c405483f9017e0294922850b00760e3c8f08be310e2043c09c816b106620bc07d8d3e82d70bec0e6900511dd043e40d87fb101e1ff48d988148043030401d86c10f061b5c16f91e301821e0c01d86c10d761b5c32280130042029c1048097011a1274276810f01ca05ac13787fb01d220c2137cdef01fe00fa087c0130042)))) (q (q (ReplayFast.packedGroup 6 0x3afa544c5eb15110166074851d00b23da2531cad114c5206e40d80f087330e645a04a6d8bea17bc50049eb96a2218453648718d361a044388af70e5217d45e689ea949b1a6c50088710bea1ca20dfc9f516d62d9c0df8af0937f17bc2f98b5c9353181475383e311b22c9a4bdc8191a550bb617882f713b90bae4f982f315dd07f689b87dd0e0e1f546bb8be1135225ec77989be81b344dc3ea873b1361004689b87d30e6a1f5439d86810cea0a5417682eb03fa1f0c91180d90021242643082ff121229325f0cff31aee34ba5efc5f117bd28a61548d3501ca0d8c5144bdf8af62cac5ebc3630bd524b617c82f112592f5617c82f7122d2f3617f890894f329e40a149a19342062c78c8b78903b161c40e42af89b60aba1f8c64b07e12c261aa916686271acc1894b058cea3c2a57dc6b115e708c427e822e95b714545824ad98cee2c2237ac69f0de9132e33884ca920317f448046c785e21b1a394c5150e511a862f78e4287e31a841f8478b8a221e2a26bc4d7184d108e0648422957f146c78e454d909615323f9cadb0bee17bc56c45eb869a17ac3f94a799df217c44d0818b1e3238624d0c95f032a26824a3c0490f61248649082f5157d24864a382f31241249e49382fb05e6253a4f0c2f5122d249e4f482f5124d26464c889f505e62bc24c8c2f705e2277a1ccc2f10d561aa459d8957055e32ac1cc8b128d4b26247b28990803f29e434887d30e6a1f5445a86ab0d4a19d42bd89e1003e0bcc5788afb15e5007e33a8a2713ee007c4ec49e194f215ec34887d30e6a1f5445a86ab0d4a19d417b82f1144e278457dc477236e43824ffca8d13fe0bcc57d4a8d85ee0bc44f44a798cfe1a0454682f114f125164a2839d197d2f1e5ad82f11625255e59082f116d125164a28aef05ea255a4b0cb7515f60bd44b04bbb96460bc45b54b5785e22c6245cc2f1164922ce34887d50f421aac3548b2b116622e458782f116ad2e565c28b8185e22d1a5bac2f905e2253a4a2c2f905e22512217c60d010a01242174b63a00a01646eb4af58d1219bc57a849c96b326dc5728b890d8e2d3a5a5c79520090e3e024838e967b0d5c8794b2986da2a92587c36d06d62c32569c32715a60c8257ec6750af6339424585de95d32ba46954af996d6480c4b149a9970630843d389a895ef2dac55e8c2b146621845914acb98b62dd45658b3310c2291a57ac3af0b912bb660b851913112b4e0c5895c95a3405c6354acf8f2a2aa2564d18319b21302559cab30a3a143c49a4ab39566144c4994ac3956e14545674ab9898615d41a74ab58ca20c82513c9f513be348c5134ab1985a3da44db4aa9a002193c3408ac106ea24fa541c0f918011e5634f864b0caa1a6c4a787951641298e6b88d2e94a7401469584e9158529065148c30945b2d441798a6c94531aac709415d86c60572508ca11129a0bec4f24a1185e60bd449249b39366253417c8af693833dbc339497b96b20be44bd49bf93420be45bc49b385e20bd44af49b1985a2c945b68d7f146d20be287882e92a314bc153493b97f2146c61849298d124972444c93b136624a44b18d7f12a1220e444851f1105269656984db1579265e2898bc692fb265c4c4851b12f9265e28e851f1795262e4cb898b0a3230624cbc5150a3a26924c1cfcf020e3a924b5d27b0c49205640a82f705e2279a49bcf5f1e2237cc7fc491986720cec0cd842890b3216455b4867963a146c587481990ce2062488cb790a2a2d92486cab7183e28b46bf8b6490d321a44ac8b95129124162718c2491fb138c61448fb93623da461448f395a2136c55c48ef85f627ba086c02d00360432476c7f102fa32dc15248e9955e146c56048e38a362a2246ecbe90a36309246cccdf1409145e28b8aa90a362ad228bc5170a2a2a92467c0c508e1233619d81810981232e33884bc91932b5c26d8ac091870a8c15480ef093922f607a82a6917731bc6ea8a048a0b026c04c809d03420c6428248b5916a0bdc17889be916b29c417989c0915f22bc4c7851b130122be28e851f17a122b67b0851d0a36255a434c869156a146449948a78d522b1c34887d51b021dd46b1898f11431bec5924865963207e45fa415fa26e1f7c38987d51ae20c84432815f20c50f0622283c0913f227c4e685f113a1227e2fa85ff15b1226e7078f951701225e2fa8c728b230a642c8489586de2d7a448d18d145a17d460f488d87f608aa445cff7176a25cc93e8a148c672d743198b749113265c288897a9107144c5ea488191020bc417b89ea910328041798afc90f7274c1798a8290ef3cf418c487198d22df45698a5310c22cf2436c86d177617d4508486d8bde17ec50748698a3a24da433c2f105ee2792432cb8518e6297c5a3886183f20baa42cc50f1591215e7818a290a1e2902429c22f0456032c43941e199fa0782427c0dd01e1211e7d685f92031211601884cf1c6120fe243881e9077182c5834837906e306428b8bcc906f14545ef48338d363202418c4e309d23062417c51b17ad20b6305823083c30784125822a904319642b847338e66024a40fc68d1bc91d8e0be8762903b1624626481ba326037226bc4e309ae2ffa40cc9fb05e62bda40ac9fd05e62be2409d1932419203e2fe8eb0901b104c10f47e592321f9417a82fb13b1202e2038be0900f298c1798b4a8e67) (ReplayFast.packedGroup 6 0x212c69a88c305463d341a8835506f6199427b84bd1d5e2bbc02f8b02817f004406c86810d221f6c37882db017e0a24079915703ca07f4942850b1752230c8aa8b870d1217341a3c3af050713dc25e41fd85b620542e684f70d8e0a0a0f2c2db09e2073e57790dd04d627da079cb6b1102293205fc6810d221f543ba869b05b602fc2f780f3109634d446182a306f60d44088c66509ee232a079c68105b613c45778b6116de28a439440bf96d62df42738d350a2a3b9a02dc451017e0d3200fcb5516be017c22f83d68023036400f80110d021a443ef871300b61a0434d895f16ca2e0c28e85ef136634aa02dcc7704e210744d640118d021a4400f805b01b21f7c38982db022200440f280f2802317c434d91351a5e0dcc00841118d021a443ea87a11b1a007c02d82db022207340f292850a1622b40e7891b0a3a27d20e7c1cf09cd07963f2894509ce14840e7c42f0f6104462f8801f01b21a6c5b589630a3a44d457440f384e22b4a00fc01f01e61a0434887df0e2604445ca827120de0c82088c01f01b231da00fc6810d221f5416d82a3052603cc02d80d90f6a044413881cf17be0a2400f90dd09da176a0e7c0f301b217c434086910faa1e8416d82a3052604448a2827111aa1f7c38987d30d36073c697832115fa103417f8b0c839f03cc34082f111720e7458c41118be21a0434887d50f6a1a6c008900111022f7c43340118d021a443ea87a111aa19d434d857b0f9a0d1c6c680430f6a30d43e9873515fa2c8c691801081e72e1434086910faa17c406c87d30d360b6c33a82a3052603cc32e8afd16d903ce34086910faa1e846c682db05460a4c3ed86f1039a03cc8ab82990cde199433884e711aa0d8c2bd85f10f6a04442f587c282231a0434887d50fa61cd43d088d506c61ed4459874b0c7e21f45788b6701ea0e941b083e3228e2c9c30882dd23521722079c6910faa1e8446a83630af617c43da87e70bd6280202dc2db01b211fc0d6869b0e9a03cc4d0903d0bb617541ee83df077a1694728903b207240dc02d81e506861d543628377080207f2079c6810d221f7c38987dd0e021f6c36c87d50f6a1e8434d85f11b1a235461a81cb039e1ecc1389145083a18dc30b861501e621a469740f385e232fc2738f9d12960d9c072846901e604423d9d135131634ba3a6c2db01b211fc0d686810d221f7438387db0de21ecc5c18b791342257c8ab903d1de614642ed83dd07be156c1de8e51207240dc02d874c8f670b6c23f86810d3617c44ac8d2b0fca251427385910c1a1ec40228af288ff03642ed80d910c21a0434887d30e6a1f543da87a10d360b6c33a83bd106e296c452857b1b1a235461a8f9b0396073c1b191c109ce19c4149866f01ca488c00f87cd092e1ecc200852508fe2ea446183a306c20f8c5938acb10ae278c5b182dd04e2454a41bc0d910c20b6c48488370a4a2ea46ba8379118520de34d8be5106e45145f4846118c520de41b900505e22d0a484c0d90d021a443e987350faa1ed43d0869b0cea17c42bd8d8d11aa30d45ef81cf23820a4c3e68347121209c48a2890d073a2bf45ab9000921b19d448682ff1a4600448a9490d961a118458d4909906e4014433c2f117760e7458a48618d02036434d886114b61f0c488897a8f871a0434887d50f4219d42bd8d8d1f3627d44ec87c308f2452a430cb850d021a443ea87b517be18fc5b647e796d60e745ae40d985b6036418f87e710c20be434086910fbe1c4c0c582d324d63d3a430c6810d221f5439d88611afe2552430c31f12551f9e34086910faa1dd416d80d9063e259c3f385f50d361f9434091c316d91f9e4fa88b113f11b1e02f8eae81b3372434080d90d221f7c38987e7144e2e14363894d10c22492363c6c7031649ac4f247e78d02036434887d50e761f9c51388a51292206434d8ca10dae17b4697886710c2243428d8a1a914b1a0434887df0e26206448489e5114a2cda58ec9490c49289e06c87e70d021a443ef87130faa1dd439d860709ce3d340728b1d1ab62cb24efcd7502c602f24d4cca1129319ac8e047e7970a0366340869b0be203643f389a9226e2cac8c487d50fbe0d8c3da87130fca34bc4a486bd13be18143f083e3228e1844324825f15a5277e0e68d5d0f4e396c50b4949929244dc3ef87130fa61cd434082ff233607a419049a98fce036434086910faa1e846c6869b0be21f9448d90050a26452a48dc1cd12351f9e06c82db063f139c15182990fce1c5215dcf850455007e89b87d30e6a1a048c485f10d36007c6978afd039a289a06cc6810576470418f91370faa1a6c14984e701ca1dd43e985f101b22bf46ad8ce11a5e0bc44f147b38d022cac89b87d50cea1a6c2bd87cd068e1f4c2f887b3073a2bf41768d2e8f6744dc3ea87b5186a1a045959189008615ec2f8869b132234bc00881cd13bd0c7e34082bb23820a6433786650cd619c427382db16560d8c89b87df0e261f543da873b0c0e2f7c7a687b30c4a1c5458788c3029e05543c186bb06220c7c27883a3209e3db215dc6810d220aec3ea87a10f6a36344d481cd13ea0e744f949a991aa0d8c4d442bb85b61a042bd85f10d221f543d087b511aa0d8c8e084e70bd60a4c14c8715029e0c4434086910fa61cd415d8b730c7f0e745af42bb85760af431f8ea495ef14648024aef85b6)) (q (ReplayFast.packedGroup 6 0x185e54c80f9173917ce13587568bbb0db479d88d68b8b31b40c689bc8b531474287899c8b2b02bc91440d798062c8c06b8c0c8ae748fc16545658a3a1a7c17a8ee88a63101c5cb451f9a6a145e4a382a88a23017c08944d1867e350c19d4119960e0464298447f8e7e1b7a234c5792049119e3f084598c6245ac32c8e9c83cb1aac0f2899712e9110e4c78513182110be217851f0a22248a217c91f0a262862206c7a10f6a2354866914687af0fcc77d4399999a15042684325954a2a9c1928a9686ef287c5188a3b20e6283a1b9caed0a2a14744d143678d261f543eb87a115b10d861f88d2a86ab01b40348d00864b137c16943218d3e34ba18fc7a10eea165432b84928607136c731415d9ab635cc072815c85ff183415382ff0cde177217fc84b054e155433788e685a7356c6b980e506c61e0215ec6750d221f542bd869b1dd643820fec57b17ae33920f2c5f30ac9073e337829b0532168c1be83850061068e61a9147164e09042e241878136083a0afceab1d66179474441058d3615ec8e940f38c120a9c6c2837d093903ae3048d8481a3212c0e082a70cde0a6400fc46702d9004600f801109c62b0200fc01101a2007c073c4e31649034602e8010816b138c60d405d89c62db200fc6810d261f4c39a82f1052a0bfc15e8105034500460088ae500ba007c0088b7516b1017634086910fbe1c4c00882db003e02d40688a8d01d6017407340eb8d021a443ef871301d649ac266819505fe2cea075c9e90e862942068c0b5003e1a0434887df0e26004454680d101cf1944266915b0641034616d80110d021a443ea87df0e26007c05a80d1151a181418880e71942298c353815f04ce29a2073c7391b55034606880e714b2133417f8b4081cf361c50f8b1305fe1332068ca31099a0bfc59040b5803e1a0434887df0e261f543ba873b00220b6c05a860b1096139c69a88c31e9a03941b1837d16422c4c28d8494816b004400f80b501a21a0434887df0e2632041388ab481a3004400f86810d220bc40688b410022255c043860d05e21aac35487d519560d8c0d8839881a3004400f82f11682004434086910faa03446c38bc681a300444ab40b58022007c16d80b518d606546f08b4e816b189439c83111b550176301928b1941007e5c4801180ba1a5c3ef8713016a004413384cd083a2572008c011003e02d402e8bd5122e418c16940b5803e004416d805d0d2e1f7c38980b505120344073826724d63a540818fc881cf274c13885ab139e173407589c281a302d434b87df0e260344266805920dd034614486970fbe1c4c3ed86d90faa1e8441189d3139a271c13888d511ae49cc2d590dd0bb60f7445a861706aa436205ac0b51b92227a05acdc90d36275c17b805910b2401202ec011152901662fa8d0a803f0b6c00f805d0022007c02c892d0d2e1f7438087d50eea1c2c108869b156640142f885f312722adc0c582d301d21b6c2b981150286034430c86f70169016600f80110cea24bc02c8a930d2e17bc3ea8a7120d22a3a02cc2db063e007e00882db003e1a5c3ea877500b2372442584e71a6a230c072836306fa039c3538495108d039e69a83630d2e1f5447487750d3619d424a88b90cb9036675180c280b3007c00880590fe62b7434b87d50f6a1e8434d857b11aa0d8c2f58aaf0cea361c55e8a77228a0bc4206865c80b3181c4d480590be22b7202cc69b00b22b0c80282f114fd016634b87d50f6a1e8434d857b11aa0d8c2f58517200a0bc453b8d8714e9007e00882db109a1a5c00f87d515221dd42738d3511862a2c072836306fa238c24a401f8af617c434b87d50f421ed427388d501ca2a2c1b190251511004600f86810d221f7c38980d900b2004413887e515a5016606c85ef003e1a0434887d50e7600443f2896700b226c206cc0e7003e036400886810d221f7c38987d50e7622247f7841c81cf007c06c80110e821a0434d8a6d15f1004600f8011017f0b6c02ec4e7128e34d200fc01101b21a0434887df0e261f6c36c86f10faa1c8c34d82db017e152c00f80e70bde03cc144827122ae451431b90dd0c2e18540c3805d0b9a073c17b87eb099a3384654819101d6224c5d3923b0a364afa0e7c0eb142901762ec88ff077a0f741ef8e9521b2435c02e8442830f0c0c0c3832481e7007c07385ef00221a0434887df0e261f5439d82db0c1645144258d3511863d341bd837d19c5039e00f80d913d6007c00880d90d021a443ef87130faa1dd439d82db0c16212c2738d3511863d34072836306fa2c8c4178494803f02fc00880d90d021a443ed86d90de21f5416d801f051229b45c6915701e6073c2ec80e704d62d54075c05f1d29039e24b869b05b619d441389f5105220ac4f888c308b2017c016801b06820ebc9458ea913f21e641d084790d2a0a4c3aa80eb01ce1f342c285a8839f13b42e690dd04d627f2079c0f30b9a13cc0e740f396e227f407c826b1f91007e00886810d221f6c37682db01e6212c69a88c306c60df41bd801e81e7036400886810d360b6c5b5887f1a6a230c514837d137e18ca05fc01101b21a0434887df0e261f6c36c86f105b602fc079828903ca17bc13891570c6e437430b84f707ba17341de83df03fa436447f90d706ab06443fa832683cb0364440887081e71a0434887df0e261f5439d82db0c16) (q (ReplayFast.packedGroup 6 0x1afc7f2838709421ee23f3c4ef011614940618386895328242548a0c89df13cc35f84ef011647847f280c309421aec32287918f060ad442385d689df022c29184ef0f22030c0454791a3c2022c29184c70f2247840458523098e1ae42eb87e70f060ad42dc8c9b06621c5a3f3c5d7003a478404586b301da14bc1508783056a16f43f1848883bf13543f381de908f170437741ed814a07b4413c74303d2209a24cc1c900261722146c2990056006400e84a109321f3c3fa41ed851a211c0f683c721cd04e609c81eb126d21364238d9c877f3adc1df8eb8908f0f0c14648378d7215c23b6c63b0ed920ae213882a9053494c92f83388f2b1e5473b421b843625fc58b8a2317b207e408e8f988def38b437b8828905f101c5f9482b880e2ab2414cdb91c5d0b7629f82b505b9209e74d90eb077e3a6213bc2810c0e32ec161817904ee06aa083d0b3020e3ee2411c8231cfe0f3c85d482387a20f2c73c47f58b7e1bba3cad0ad078e42c215ccec505723b3228bcb2915550b762f3910e81170b742c891e1011613cc7f284a10a2e0cc4377837383c6077c2e085cb0fce1e0c36b83728a2f13cc7f2859123c2022c35f85170672334483645178a2e47843228d330f2333b43c144d58a6a334419e42dd89e63f942c891e1011613542e581e305ba1bbe3778d571cde07b483b46efa14e4174830439f8092213a16ec4f31fca1c5c2798fe50942022c26a828523c20e7c2c8820d0c06172c377859f00920b72377c59103c63f9427985a30cde1e4415382b5142a355480686ef03d6380410b8e908ddf41847998217213d135626a84f31fca47842eb87830dde1e5404586bf067a13cc7f284a123c20ad42de859519820a8438b46ef89aa13cc7f286ef0f2b1c5c3c0c2a1009204341c646ef89aa0ca42c891e10a6a1e0c1cf820d0636175c2798fe50486169439e86a59ace07ac1e6908c8a93017c6bc44d5a3c2022c35f833f06760a8c15485170c8a190492986650cde1ec4699801b0bae17242ca83b2873f16440458f631ee237721b9c38705690b76347884e857743a487842439d0242f41e690c2847b131c676415f847a0914749413fa0b23cc410b909a827b04f40f6815e827b431c09e90de822708f4122824321a902960528d828117022c27991e109aa12842ed839f003a320c16e811300ae25f43c4813e82270dcc089892705761e5452942bb8bb617b43c48d85070a03ca089c4d50d2e1f543ba83730226176c2ec85870942039415d86a51b0a03ac2f68377056a0bec2de8a530fe634545418aba85bb13cc2ed85d90b0e164404584d5094205b416e805722060a9c33280b885bb13cc2ed860b0bb2161c0b6808b1906164426a86970faa1dd415d82ff210636b438b42bb86e60d8c072849518590826641813f924e2b3a089cff712de2eac507886d153e2ef417d86871a55035e3d882a8817305b430580d7160d022e0898fe5073e0b6456386910fae176c27984a10116015c36085d90b0e164433a869b04121e2410680b906c6168435d850b114e178205cc789158e13cc34d8d850d72083c0c2832b066230e44578fe509e61a443ee87010faa1dd43eb86750f02178402f8e911d8639bc7008ebb1d4204540db82dd008604fc05c420f8d8215d2104c16d0c162c1c8418dad1fb62342045c39f041e0cac08985db0bb2022c2c887e704120b640ef85a509e63f9418d854900be1cf2107c1131fca0e7c34b820f06c6176c2ec808b09e619d434d87f50f1225e437782ba8feb176c34b87d50eea0d8c00e838501e603943fa86a78d4e125432d47f58d2e0d8c33a869b130a0aee3ea87750fae125415d47f381ca0a844e042bb92421782107c1130bb617641cf808b0b223f942ec84f3041a152415a84a70b72017c39c408b8b0e022c0b640d7a106011c21088d1250e1f6404d82ba81170d8c30582d9022613cc7f284a10fe61f3c416822b008e3f9434b87d50f0e1dd45638591041e026c04582ff01ca261424a8e71131e035c2f788a08fe7182c2c890830842149a3c0c6750bc2410449089431a222c0a2a4cfe50d2e1f5433a85488e7b3a447408e330e7a3aea2a4c86d11150e7e2ed85d90b0e13cc7f284a10a3e1f2c15182a90f6219c4332801b0092361435a86b90f023cb42ba81a7194a15241cf8595076615ca3c0c2a30cca19c42508781073e497c83647818f02070a3f3c09b015606aa3e1cf371e9217947a547b38b720ad22a4c28b015e15223c0c0cd0efb06ac055828a8eab1f8c8b98cc08e9b277450c891f2192285a3a1ce691cda0efc733474184b621da07bc67901ed179e5d885e717690cbe19784d0814b02941e683c72171029605290be8e7f37e46ff83bf1bf51ce67488edd0bca3b4a394ce99077e3a6a381ce731cf91bde1e683c31fd11b6e02482a88d8f3b6476885e51d1d1b160f79088803b0b6400e4651947a38dc4ea4473893e102c1df84728c7f017c054463380be37ba30cd10d220e17948674511a3c23312089cfe509e614445d68971174a03a4428877d0e06186416c8aa101f23d640898caf1f6a07ac0f78fbd0a6a3f3230cc4f30f9615965d691cd1541144627985110c320b646198c4b0bde11dc71b893d01d21594542461989e6176c2c8851f041a151c868451189e626e46238c2f01d221443be87030d8e0b6457380f90a21) (ReplayFast.packedGroup 6 0x12d4214816106e60dde6aa81eb1a950dce76a8e591db6324c29b428d995e14d211ec0030bb60a843228c8f0c82175c0458689066208f427b855d051a172433684c0851b16d4833423d85421a2410a866d0b92149c25a856c842b1a248c084bc83bf077c1df83c3079a445a0efd1151d6a0f1c88941a789c213ac61941578b0e04363df87990061042622084371d9102e61e683c721c9000e0458157021a000c02b86090cd2197c33385910b462b24049803f8332492a001c10d02ae007404581df0b2208f42ec86890b0e085415386710cd602e410680030656069c0cf83e90b7217041d88376800708540458157021a077c11e85d9054e19c433585910d12161c05c820d0526130c36082d9067a135417e87f106e612bc217809100062a8c5e2870f0dba040c146803e8007000c02f803f8e1e04246468d7b1255000e6f7803f01fe040c001442f906e168a1b9c6890ae6130210ac10d02ae077c11e85d90b0e022c344859109860b6407282a12206168c80585ed0d6219cc427906708ea121402283fd1ae208341b98185042a0fe4551842f12e227b42a78ba4885f2aa43408d051241085610a863f0e9908566f78215079a0f1c36290e4842b37bc87581ef04290dce360833d09aa1d0478f428d9bde00fc081870e847b1b040458603047a0a9c338866b0cca19bc16f85a31936157412ec067098108f630186c12206168c33686670cc2162416f8c9b0aba326426041df821a055c360801d0116077c2ec86890b0e164411e82a70cd6232c2dc85c107620a3419581a7033e02c4842825d0abe35bc106428d82ae022c153866b0b22043436082d9067a421429e83190136094c05c808f0dde0dcc319828c847b055c04586c1021a077c2c885d90b0e1a2415091030b46402c35886b90ce6213c106820f008a061465284b5056a08f41b9c6cb23b6284a11ecf2f1416281c4ed90c91239077e301881d0b46440c1538665047a232a086c5db02ae0b6408686d70cd6498c2eb8783054e16e43c08472821b16440ab81df021a0a9c338866b0cca19bc360801d0116175c1b9832b034e067c2b383e91b1e16e42e083b1094d0dce2eb86c105b2022c26a83730d721db4257857086e72c1c64d855d03db16e4260410d8542077c26183870b22055c00e82d90116175c344878303da0cac2b181a7033e223c2b381c5021a08341fe8093160e18ec1b980b104ba17041f4847500be02a46f78a1b142e10bc4088a1e86e70ec422941ed82ae077c16c808b0b221e0c1c386c109aa07b432486b90ae212bc05286f7109a209a0f6c7830bae0e1c2dc81ec851b476c14641df8116175c34481df0cd20fbc18384bd03d2170420441df8b22055c360801d05b2022c0ef86b90c0e18ec6528f2d0aea14ec19581a706e6129e106837784ba02c20efc157070e077a146c4e11469077e2eb86c105b20a320abc01d0116055c0ef84f709ca164425084230d7e0dda211c0eb06fa0e1424e8031103a1efc2ec43778c1213dc045881d0b460d1432484b91b2a47940bd833c868b181411ec0670c91077e0ef823c863700b41c6419d89ee0672146c7830f6619220abc4f702ad077e35f85da82af077c153829905b21394146833502ad0a3604581df054e1394146866511960cf435f88470bb10a36332866b0ce2495437741df89ee077c35a86bf2206361211ec4f703bf0b640cec4e50b22055e0ef86ee82ab095c91a4125a3c20c62002c00502ae0cf2079c1810339022e2798125011603cc0aa85250fce0df440488c282ab13bc079808b024a176c15486db230a40a40b191e10b421cac26384a10386054444787d1105a0834797815510da179c2548a0682ab131c11e40f38116049427785db0b423f940aa8525003a0df41c280f301ea1764584828c85bb07bc76a4155824a13bc2ed85a101163f9425085d902aa0c6c19a833305ba1c5a18dc08b09423fac35d886102a214fa0aac08b09de04947f285d902aa0cd4199871709420b7607782a10fea1f620aac08b05b213bc2ed81251fca12840aa871705ba0cc4211882c85bb40a47f284a10bb61c5c1988423202a0834797823d847a1a5c328423d8faa1dd41bb805f0dde16ec39c4155811613bc2ed8fe5094204942d086bb05b240a42ec85a502a2055426a823d1c0a20b211ec20d0636017c2a483290e7904968f0808b0e56131c2df823d0d6a049475384a705b908f6045872b098e12843f38887024b08f4045872b024a16fc26391011d5e3f5c2b2910b0c2e03fc41a869103860d143ea888f0eea3d147b28411172508f604585bf0e5608f22dfc4ef0b7e1ad46c245bf81161cac26384a10fce221c3f384ef0bb2161c045872b098e128442c88571ade1aec2f685bf054e0a4c43687170662131c41a86910fa61cd455186ef03a20afc07c8bae8b7f022c39584ef098e176425080e510da21a42df8bc30dde097c433486d975a2a843dc8ef090d3049441a86910faa1dd43f98ba3173e2e4478a8a0690cf049441a869119b61f543ba81211eca2eba29fc53f0bce35a476d485789de215a430c53f0bce3b6c7fa80ff1f2521663f384ef0bb2161c045872b098e128415a85c10b7a215c6b788590e2e0cc4377485981da03bc1508cc10eaa02bc10581c890af1ae46c247e789de176a3dccbc1173211845d944ef89e61f9c04580c309de))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc2149241087e498a023c00309ee1394250400b8006197c3348001003a0b64045904f01260ca41838033001619a432f904f01260ca4183832b2362030c3c18387008e37142578472808f1acc357856f087e4922005c6690cbe413c0498329060e002c019c7412491002e194865f0d6219a40618c9b0bae36540f640038002000c292810f0016015c2ed400b80060004292810f003a00cc075837d070a127415380330006022c16c80010a4a043c443833501d6139427b8333065a182424b85d9008e052c20f88470bb2169402586ef245e16ec03a81ef2126425484882352042421c0b3800a80eb438c81990ef21e243d487681670ffa002a025cea11d7639647248ecb1da63b5411c806300aa10d41a58e5f0741011e29287ff02b6239442384b88067000c0008525021e176a001c001003a022c0018331066600cc023918500ea148c2ba8dc5095612c429e804b221101d627b808b003a000401980030186011c03a8331230a0a9c33288cb0df23e948d7817f210901d607680ef054243cc3cc85d8808f022c00e8001000600cc19880470e56371429184ab096214f4052804b81da03bc15084cf0ce5011e045801d0002000c19880330186011c27284f70e2d011e27b80ed01de0a842a684cf0bb236143ae821502ae1ae411381c902b617046e884b880670e1c045801d0002000c01985db00ea3712019c00305b2022c00084f709ca176c13e828106520cc400e8033054e1e0c33886651916232c91982430bae191432087cf15ea0fdc025814d0d4a0202019c2a10116000427b8003003a0b64140827d01de03b42eb852f0a6604343c182b50b82082c66a4003800200cc00181a50a461b0439880f3008e02960548158808f022c29181a501de0a843ec820f09623712001c0330006000400e82d9011613dc27280a5054e19944658351210a484c0458001000613dc16c801d0066139405282a7230a199446586f9008e0014842819b07621512052d029230a03bc15084cf0f4a078c3774033800200cc05281a50a461cc40ac85af0153333c15340a58006000427284f70066030c04582a70bb2199442388ca8067000400180c3003a0b6404580ed01de0a84267854d0b4617640ab853308ea00cc39584ab1b8900ce2ec84f709ca00cc0cd81a1029e211c2ec8689056a12e424c922f1e5e2852019cbd309ca13dc35a85d901ca0cf48e481c90b820ad43158d5505ba04848c887b880070e1c2ed82d90002000c04584f70e621b040d285230ae212ac258925f030212bc7f5801d0c4a141445485d70eda333c4a8400380021cac27282d90f21000616c808b00060cc41998329006619a432f86b30126024400080a519b215c427b40a58cce0962000c09323060f9467a80010d661e0c2398cd906a60e2c25185710426127c6be80a88123460c25e408f8496322a03ac53d0a7610a2019c003003a022c0698033054e0a64047805709ee01d4211408f803a034c01982a700060ccc198808b014a13dc04785a10f9e024406588d08123022c16c800306620ca40698033003a0a9c338866505320ccc26a80a509ee023c2d087cf0aba038404890830bb20d8c14c86650ce233ac12e80e1098619bc78f839307ee042409c805f025d04266be812f07a61bb43ed89bb0d2e320c4bf845f0d8d02461b184c30b960a04320809119d640540898d7d02122b8434887db0dda13041c983d3025f036c498411380be04e44b94109935e26d4084893c811f19bc2d1808f0d72089c2b884af2256132a052c00306660b641988033054e0a6426a866f0cca007406983290116232c03a85d90b722bd404785a1008e420c05240a98aa6269a052c66511960a6467583f7014a15b49468717034e2a8c05480db92da25a44a18d1d123902a609c8d7c814b139438b408f82da163402540758cca232c2e5813506a2484c842403381a6000c19483330662007416c808b0b221354019860900ae1f3c27b84e508460a0409a8385084203c467580db00e900ce04580030666034c1508331220604bc27b80330bb2361434485870d7219cc25585708067000c194833301a60a8409784f70986440c16c83310b221354072825f0c5e172c140827d0c8a190416f82851fbe142c2ae808f0f8e00cc02f8bbf142a2f145708691177202943ea81030e462ff40f581d7043a29ca052cae10d221f543e987750e6a2ee40528a991a4e2a72052c1d71f060afa019cf130b460d7c2c4866d09ee152c26180a9173600cc1c9875b086221bc0528bed155a2fcc084c1d70e05029657086910faa1f6c3ee87750e3e1bb438083251dda07cc1ea81151146044c4674033857206d439f816900663c4c05282b9036a1cfc0298113021202dc24084711c8d04be069808b003a000c19982a122060b64198859109aa0ca409a85d91b0a1a24805858702ae1ae467580dd008a15d409784e500eb0ddc7248ebb1daa38047488e6f1cb2324c09b8074826b191440e85a281a7000c1948331003a0b6404585d70bb61a24140827d0c820a1411e82a70ce219bc14c8ceb0f06322c2e48af5051a1b5c27b84e501c2460c02f80819c36392475d87391d2239bc72c80d3036e04d4040428d811e0e1c025423d8006176c320862f0bae022c3448331003a0b6424b82a1051a08f420086d709ee13942c882150cda150c2e480450762) (ReplayFast.packedGroup 6 0x1a5c80287d50fb60bd43ba86f104ea0b4c4cc825d126909d64c39157126508d64c28d710d2e40143ea82f50eea08d20a0c5ef0bf6261430486970faa1dd40a0823593120b4c4cd41418c1205043ba870b0d5203a44588235189e06347c490828283305c6058a310282039417f425984ea0964464825d0935096613a82df0d2e1f543ed87750de20b4c12c42df965e097453d427596622c845a48275129d0b761c782a68577184c1f384610d410ace4198d2e85533c3c17989e0854b047417785e506450a361358a02850719d43e2427d839a022a134c6111dbd097669886e522ad09665918a7722ae2c7a129c477098a2afa0f1d25103c509461f38b4c84870dbc187423d847a2b143418ade847b1a143438c4084731a7c1344235a086356c32d421da44e1bba10dc26b19b904f62bc80e9027905ce0b98ef2841308244b282f515fd02e687580b90e51085e51c85f118e9085628986f4841f18c48b58820824304846384207869e081a104c2f905e2254a103c4f10e2d07b62a184ba83cb25f44bb87d50fae07920e4c357091106fe02280f081130224065814c8377060479141b58d3e195458c813d164906be326808a834f069c3ea850b0d461f9455890d3169904be221851d025d069e618851d137506860df8b68833b04247728a3682fb480453e41698cfa1a0447941658d020e720afcb150a362c8a0abc67509c611e46d0415396020bd44b3414d99ee41d20a5c1bb084904fe0da88eb079a06ba09ec36f1d16165a09dc3a30aad04e662a8695184904de28d8cac826b021c1bc8f54825f143c4cf4127a08e41441e68e58824b1fe41094121968a07e452e411398c2143c619411185da0baa084cc311bce30b2069d2890455032606480d3184503ce2d48c0f0a26263206dcd2f15b9034e1b4836d17cd03261b5836d179d02de35c856a814b260c87c408fa2363aec1e39118811719dc792408188f22402010ce87116d005635b833702b5002e30185a28003478400580150002327c36080f30042144464f401580024a2c00580010116005404085db1a6a212c8aa82a311860d44332828281031afc6c7828119760b0c0a98d370336094c18c401580160054061812300160004461808b22aa17643448346802b00542ed80010d7e0ce419f800b03360c6412b8d388097304c1b48bdc802b097c091800b0002022c15482a31186039407786710cca0a6467580150d7e09f4142808f009602041d683af06b2094448c819b030248640be90850dfa130c8a6808d014a28542989065039a2eda052cbd3014a02dc52f80c90f8617744128a16819329845188469143d02de4208c730f8620945f440a5814a02dc2038a1a816f0dac1b68a16814b029440580b703ae04fa05bc4070a2d0296587836b06da07341a48bca80971afc02585950c8a332200ac00100160a8c09188c3002a022a023c36b06da2f2200ac6650ce20a0c1d785d28017000494591e100161b040008015067249a469c401580161b0404580150502048c023819f085214ec00082a30ce2199484283e90ace0ec416f85d6808f022c000800b002a0a0409186c106761b5c13e854b05520a8c09288ed0b2a19c433281610a7a233404791c907ee02043d8801b014a172c3c1858d0c5e1904789805f080e350421e8e511cee3ab46fb80b700a6057c2384015802a000428f85da802b000415182990cca19c4154800b0d82022c091804706720cfc41482071b6a0fa404085db00ae0fdc2ec85b9002a042406d40158002042400a40478002002c360832f00020aa480382a3053233ac3328671011e414c091866f00161b04045833b0fde03341f4828b0102093c8c1884f00360ed49368057008e036c06991db09d61c4442d9065019218d206dcba1105d011e00082a30016022c15486c106761fbc332867107d2460c0918081030a005402380d39056086c674885b01930acc7d540478f1235c402383f91546216c83281eb1552036c720813b1bed011e42d861920ca100c3a6804721960f347444047842e07ac6fb4015884e1e244be82088017000494591e10016000406980150d7e18140238345067e0ce40bc81110522032427d86488193032421341118016005435f8001008e0ce4302833f02f20c643108648821304f442d404780020aa400a8281200e011c06982910246002c00082a30102109a023c0150502048c13e86bf01a600040458689076210a408482a5008e19c419d84f708c612ea084c01500020a04069800b200e022c1d783b10502048c15180811809005600580d302120054034806f0246109c42587608213034c00580010546020407585da809709f435f804b0851034e000808b02220a8a005d1e101a6002c2ec40d381161a240698001054619c404784f709ca47fa069c00b0bb2022c344800109ee13948aa84bd0b8241b2054c3c3211d029613e86bf08520ed40254047830213dc842400b8016149c02340818db61be2025c8cd08c61302023c645191d007641182428017478435f819c8007000c00583cf07a2439a005ce9f07963a62001c2bb1d410006045849705b2007400080030d62002c02381a5009600cc1948093024e0f8c27c8dc5093e00dc29e853b07e6408c21a83bb0b4e07fc184840880671cc4019830680eb05941dd404b834a030c3b885051d3a1e0c257853d0a76)) (q (ReplayFast.packedGroup 6 0x138c0cec8af164a2f444c78c310d3e0bd48f6416982220004019884b07060dec2aa80e523c21734570837f06c61a443ea8775115e0bac24a8b2517a230a44c781d51861057e261881f1fc9044601984e70c160444333866f0cc2161c2c5801103c2055605082d70f3606641028123849a0a3a088c03302221734273851f017e1644881868b04522bec6588093058a06646d18204822300cc27380490c16212c15985d901a60f7c1ed80bf0b2233f42c087c909fa1bba044c30f185100ce01985870b96044414b91e10f961a2c15380890b4617342f686b10c12475434b87d50eea048c7d987f281130554044837f23a902260448111052e0a9c07690a500661a2c8f085cd167a40a40b1832082ab0d8c0448111052e0a9c07680e50066172c8f08289214a05541be815f0e3a11d46658321060e058c91e81dd0811057e34b87df0e260a5c46082ff01ea0bf40ee927082ab0d8c0888297054e039401985cb23c21a5c3ea87750d4e048c38e8475034e332a091cc311ae2264480286970faa1c8c5928c2d16da28dc5e881f9190e104c8a2411180660b7c00840eb83f22032020c2f3164900ce0448dc9006635c40448041052e478415380e502221e240e380ea8223149430482b3085a045a075c19d1ae203ac28d8bf90d2e28943ed86d916be2fbc3c78bf481d71e2434b87db0db21f543da8775092a123c802865713fe044440a840f110101060448123022e0acc02084c301d6004208bc66f0b12162c45e4041806602242d186b50d7201040aa91cf0faa1c8c39d8bd30d560a4c3c48011034a13441508169096e056428d8071022e28940d0815f24de2fc20d0c26b10ca087a0aac7891ae240145168ae1100e055417982510c262d3a0bec4ed0e55010601985a30f12022457082a3214a0a9c34887d50eea01040b44155900e29a412e89d6808303946ad80ed0d721ac400880011f661fcc331868f0082069427681550906089c29e8f3880830104599817d18ad055639884ed02aa1bba019c0891b9200cc8f0859f03420acc6b8832d038f22ec47e8fb304dd068601991e10bb20dfc0d081a7a02a0c820d0c36300660a5c15380e523c21f2c34b87d50eea067424884750512167c33982c90439067634b87db0db21f543da81a1033a30c2019c08902460044000838306fe0dec24e82a701da133c3698011011200cc26180eb8e562b84515883104a2138c08440338112048c008800107060dec24e82a701ca230c1bf8ae106c61a443ea87750f1205a424a8bd31b8a41f401980ea82d32b840848c31043628da075c0890022048c000838306f6127415380e506fe0d8c07585a11fd503ae5708041148205a2019c0332506024a044c0890b9a0c248f080890b961f948ea81a701d6071a0d3c3090112172c1b191e10fca1a5c3ea8775064a0394353812f16950226044830923c21f942e88d71034e0cb447e867d025e34aa0d3c089041a174418491e103de18246b887e514421a5c5a587d5034e23ea106c089061247843f2837f041a35c447e88af203e09ba106c08906fe08320f7c7e5038f22bc3c48b4a81134754044820d01d60c8c33386610cda071c2c4830923c207bc23384f71039083618491e1065d022618491e1052e1764153859122061fe4024820d01e2037c0f7881f09ee1af4290808883df47543f284f31886128436b81ad16fe07bc46c902e81130e143018089041e10aa197cd710fca22bc80f900483df06b45bf90211cb207bc746432d89c6196a192c45706110c8e2d186030bb10c860498cd31f150c660c58b5e861f2b04618825d18590c260458011000217342e88ae10566199c02b86930faa35c433a82ef1442197447d8ab1156609744c542ff946e13345b6412382460042176c93f15821194271864d0739022e17682ef17c60bfc457808a85df0bbc477895481170c2434f8d2b0c9a1a0404581cd13ad0c2654389ef0d0207341b042ff97c628444418b4706422b72176c01100020bb434f82ef115e1734570901f1a550bbe17982f512550bb64578b25150e255458c89ef0d020bec30084e301d21a4480087d50eea0bae34f8655091e2c9216fc5cd00010b2e63c81cd14dd0afe33f88548143182c65780a109fa214a050ccaf105a02840c3c18710e508a63048587073e168a050c22b0452182c022881a812b01b4034809501423f02159c60905650af61ab82dc851b29ac5c58a6b05190aee5f38c5307ce31c2159cde30bb109462fd821a84730e94165417d8cfa05a4179887b14ca28cc40b8a4682d31e246b88bd30566269480040419ae22f4c33a862f0f1205f411c88ff02d229845178a1d107a273c5218a4f07ce1a0414a8d3108f2118426d83970faa1f4c68285df19b614b439387870b0616141318273082e010483842398c5e1e245e9823904a20af44e589d1138a0aec4e442bd8cfa0a5469881d704ba1f543e987dd148a294450f87750e6a1c1c26d8d5b057e03f47794251946209744e342398cfa08e20bec62f057a05f459c89e705be2c420bec62f0f1205f412e82eb04d627a20beca7b14ea05f41288a8085d719f412e8cdb24ce2cea15ec2bd163d0aee2bf82ba82d30bcc0b442df89b63c5215ecb211646097453b416982d2401213acf471eed096614a8156846b11e415e416982d234aa0a0c60904b2050411a8d71130a) (q (ReplayFast.packedGroup 6 0x2acc560811111921a5c3ea8775113904463408ac715821b047828a871ee6061427190c8819f033c08885f10d3606d4355857b0be21a6c34987d50cee071c08c8955131e09644cf41118d261f6c37887d5019e044400089b715ca2b440d18c810e1a2d3a0d1cddd0c22173c76f8c7a8233305459a8e171649033e03e81110c1a148408c85f10d8244fc67a866b0c1a14846b882110d261f543d087b519ca36341b180431eaa1094153812f010a0f8c69580f103fe13e459380cf00aa0d0c17081a2836b34ac4ca898f0da23072041c5ff010504460da869b0be204443278681127e0aa41ba8ac082230bbc08841c795822b342718234822315ec2f8869b0d26450c69587d5022214743d09261146d06d653489b7201e17fc17d81cd07e2480c61641a78c2210320a9c1a702a506862e7827680fb00cc03e8be9034206d40028011052e00cc03e82a701ca19d44d68c55168e062c10a41b58066237a0d0c00500662e1403ec07d034e068403e40d381a62bca0d7c36f092501f60d7819d052e01f400286751632260418c82a701ca08545ed41af80fa3ea202dc6750e8a1d1c02d865c82230734495407d8bfa04444bc818300fa0dbc34d898f183a13a457b41118bfa19d46b881110c9e3dcc45781830c360dbc3c28b25131e19ec61641a785f20bc44aa41a1800a054a0cec0050021060e33a83670c9a192c686415586da05520b4c65303690596072831e827300642aa411f805a20fa05fc58f017d029e8c18753012611346c486af0d6606040c1406380c6047a045c2470781022628d890081070734045407d98d60abc61640418bfa17dc5fc400580fa00148f08bd302ca01045578bd116321a7c3408088808317f418b88bf183a30c45608b251ba613a42308681052a1f6c3e98daf23161b6439a826304e61b7c2228c2d19ca46241b28371039607a48b4400580fa059409c8bd323c201040198add11ee2fa447888f518ee318c6129297168e1a047f18d3108c20a543ea87db0fba36bc8c587270db21c1c12f826304e6029c36f8ef3088a061417286c9000a03944a086950a71001600082a70cde0a6c00280710106106c20c82070aaa0d8c89c4165800204e403e91e1008200cc30386bf05023d8c0e28803010635c40b2816909c6069c5578b1917b61a0414a81570b9e15e45f74169983a2b046e985cf0fb6192461486f104d105966b8922f0c0e2b746129297168e315434086490dde0a540ab869525c60f7c278857701ca44cc2aa413982724784019819d00fa47840198add17d226b463b8c63184a118469887dd0e0e063418141398082200c0e28f6323c2377412a8f710272006401785548273223c4398773225901f68f0813900fa1a045608317155d01f66b891e1027201f45578bd1163202265fa82950af6055c5ed407d808200048f0816500fa04e434987d51ae219d418b8089185a2b04592857b052a1f3423a8c1108fa301c276892882730104019816500fa478456e868102d2039409c4165808206bc0b291e1006606760d0819d0d022b020d0c8af03422abc5fc898116321a047f184e30df5068645785fd05da0dbc70e8681034106be01991e115ba1a044d68c55184a241464b88b082d3028c00082a7096e19c433586650cde0a6414d80831fd600c41138dc50baa1cc491f823882cb3d8c03e8ddd0b223dc203ec52301460694303912d1c2a01f421f8ddc81170fc40d78d2a80834784045803317c62f4c0b48165039a0fc40e38c1d09d2010480241c787e2138c0d3900505e62c620d3c2af073a1a0456b416997a600cc5f1867514be4a5c34b87d7168e1a7c182416594ae28941578a36811700cc045800102d205940e6800102fa2b1c3e486910faa1e846c6859b17ea0dbc616416995ba3094482816881f303e415f4187987e472c6e2416593ae289451b84e302c905a60be8dc5187e14a407c804b88ee0afa023c0470095057e1798a5e82ab137c83d40d3808a034a088c6750d26079469540e3815e1cda06fc09306524a2a05fc29d0c85028662480928133091468b405b8c962382019c0a11b92016c00091e10b9a00cc2718088806700cc050884b022e016c8f0816d000203442e68ae11b920f7c39586930faa1dd4072837f06c602245e9849480b700cc42580a1022e05b40088297214a016c04c84c3017e173434587d907123f9433482ad01bd02fe05080991b9202fa06fc68d097902fe2718168813300cc0088297054e0394050884b022e05b46e480bf00b70a5c852884b022e05b46e481c10a4a021c22882b3069a016c189815b04920a3c283809901c502fe1b180bf18622db45e885f9228a117c5d385cd02d102fe34b87d50eea3ecc24a40a181be0a5c01980a10ba2000405f40df8066028415381410b9617443fd80110ff203c406f815f014204440a0c5d10001044601982a70142172c30587fb0b22078438a80d30ba205040b686670dae04420a0c41f0282044627b81ad16fe04420a0c6bd0dae38d46d1864881a7061c0694111a04240ac0f58e58814300cc088816d0cce19bc33085870b1605548f0808909c600cc088816d0b0e199c33786610b160a9c0aa91e101122b8430580a100ae1a4c3ea877505a6050462f41558c1607841538155017d05a65b68c2d185230c413885aa82230444000837f23c2173457081690343) (ReplayFast.packedGroup 6 0x26f203bc2f50bc501d60cb8e63018e0c9a037c1d7001d01b623c815c80c319f40474051804a00ac2c040138e320faa007d0b1001e4a3c81380130fd23dfa009ce7701fe3ee2007d28f204e003c8558fb90026027c05681791cee041c07f8f7f009201441a883d912b6084c8bd83b5095a161c2844051801e42ac7dc928f204e004c0bb900902f642d40568f31215a1e5425280510c3a42ba028c4050875004e00981071ced004e69c8fb900a23cc405d928f204e02446b68e7701fe3dfc8e290a9002606a46c5816b026605442b1856920121aec85a80d500c1004e9479027001e42ac69c8fb91cee03fc7bf91c50092004c64f87b0802734e49479027066e3ee4048800f215639dc07f8f7f238a42a40b880511e6202ec6b681ab02660514664900901aa004c85a8061886e1d9484d8249044a082a009c0bb00c202446e590ad086a1d9484d82490026111c85b90af048e4abc03b400f80ea3cc42088363251e409c69c800f238a01b2007d28f204e04ec73b804f082202ec8e2806f04221fb437486cd0e9e11bc2a5862f0156046c007817b216a3ee408380fb215a0f74000411ba51e409c19b82110fda1b84854813b1ada066c13f813d047e091c11290b70d763324264844b02923dfc85a90af0236402209ed0a9017601840b7406fa51e409c8e290a9027639dc027841101760184048806f02661e8c37086e90d9a11bc317819e80df4a3c81391c5215204ec73b804f082202ec030809100de1dac366813d02c2067e145823302dd058609d80bb00c235b40b090b7048e05be39081711f710586264863d0ace019a09ed28f204e47148548e77009e0184048800f02c20c7412387bd216d01be3a7846f0a9618bc3be406da15201ac036806f2012426c21382e710d504ee21c8437216e132485a412d882246643d1409987ba12cc25686e681234a3c81380cd1a7101d61e68e7680cb1b0c0488450807b019495380d90cd6199c32f86690802182c10880d706fa2a6c1f7840900a601d411882d11b4600f49718db7093e080c0b7809880eb4a9c204822303d20c1a032c66711ce03643058211045e0e4410280090ea6024c6d1803500f60fbc01b807505fa0ea40db82e90d9e0eec2f2824100a2019203ac07507c9036606c806f0179036604380d90c1620b41a681170b4609241bf8001051e39943ff41219b2e454a070cfa70d75035e2d186b10ce502067e5805920dd019e040806704e62f12040c6410101023e3428aea8103020435e856b04e642042e88b050b9e148c2858efb041231e4047897f131a090c4d7408f97f630cc63e8c6108f204f2040c2730d7a15ac35c90810b9e174404785231df60b642dd827521420204149829901c23dc4842822b024230dc11e86ef1fc2135c0e681c281031af42b586b91df615b40cf808f2142174413982d90b9e148c28586b301ae0f8422783fb237a08ac0908c39054e03943d78a67146a29240408a2281af0af416e813b0d1d023e15185cf011e006c36d83e1089e4214096408f8d7a15ac29180d680cf3bec13782730d7a15ac29186b91df60ef413b8067011e440c153408f877a000414b83111f96023c12e822c84ef0ef42d182b50b123262139c6bd0ad6148c77d807c829b033c0a681a884df0ef41c387b30bad09a60c685190ab5098e13182691cae0f1472c4269878e0f248284263a09639541e8904c84bb0f441e4911684b3225c52f425580020042128c5fb2249087610e8b8304d627ea126c0b50e350916291856a847317c433b85510bc60d8c37985ea844319e47c641a78cee18043d087230cba166c20a822082171af42908605034e1922080c7171e0208e4080810b1c4508e67808ff11c0d08d600082da845b3adc1e28eb882472bcc11580cb0245089e0578c908157362c05582268453005c18d4227819a0a3a10fc6092279087613391a2821f1494087421b831e398a090c9ab168a314c15d8121023a4042107c6230405083622a8230840f3b5c15c83c7079a44820fcc60b1f8907be60a87c083d717ec681912483cb13641f741e18cee203a0eac479026d072e5fd836f1865071e844908b078e1d0a0e1c677197101a60368069045903e604283811ea903be07689de819f02ac056862c8123191c78d40598022012e00280cf00960464000805901220d3a02cc00100b202460778091066e1142048c0870c1a149478d914f196649dc04981b5012103be0438525198e056c07680ef00d603e435781c7118600bc4ef40f98c1a149478d8cb301f24964462405980b20466043860d0d8244fc0d28313036103e678d914f24b2024c81184c080b3183429284f109421aec02c87d1066a21d4917906c80b312840e381c28097033c292800100b21b040d28f051b8a2ae456385290d221f5402581d50f42166c93081e1188a2b9424580f88097016406780011b8a14a436081a51e0a149455c8a37147e3e5c025405983961f4c3ea805914aa232408c8681052a1d646b881d515fa2b420abc3dd0b9101660e587d503aa01640f0815713ad07863d092610eb22d3a0abc68103aa35c44f78a69052a15ec0ab8a4a80b31454568805914ad07563d08a3724c230b20e5c6970d261a0446441c78c1a14943e78450836b0f7c6ba41a38d6a0cf208cc4e909c62c6a088c5ff04f9033e008807d0002033c3278681127e)))) (q (q (ReplayFast.packedGroup 6 0x8c41c58105187500363338c3a80171a2c3e58003052e000422b8049001a03b400583951c7a0a242a085cb0c821eac2e482c52481002e22b8003001a03b414b80490d16002c1ab8c3b0066245407a900307fe02fa005c2970cd207940059270801b01243458001024a440c07880330b0e172c06e828d0299002e345829703ba13fc2db8163249619ca003c60d10c5000e006800306a20a5c0008007001637d440080308017000c1a88001052e3594006800b004e042a005c00706a200746b282970002002c3aa400786a2359414b80010032001c05780e305aa0b5a00cc3511aca0a5c0008019004f02bc07183b1206900661a8801d241a00641da401d9aca0a5c000928b02920b5c07183b50766125c07b40198b0e08a2006c00306a2359414b8019004e00ac0068667099e1eaa006c01906a20a5c000800d20520e343e584f320ce460c0a480931b460c1c01e8db2801b0074015801906a235940009029071a003401480ab025900a61a88019071a40a4304800109ce16446da81511d7a3ffc1d880bf2392042a006c7cb0c120a5c8e280cd05ae139c2c881db0292054406c800c803b00641a88d65052e00046a68101167a16441c680c3003a0364144401d820200641a88d65052e35341c680330b22030c59e802b00020074055828c803b3d6c442400b8092139a001c003005a0d7400d829700520d6400e809306b60e643f180f30016175a00ec00306ba0d6c00d802d005200bc14b8001003a4a2c2be839901c60ee200ec359005e0a5c16382c50fc6368c01f40038006000408f80e30f960b1414b801d01320eca00ec39309f201cc1838c992491000e001849f08160f2c25040038f96047c1628001000602b40bc8181076602742b69163003a139427386ef09ca00046fa8cd302da049c2c88d7502363b547618edb0aa6011a093c0f516fd000e6b282970266000c67c84ba8007000c09940b78002139a001c4b50cda326408f8003001605142b6917f024e033405b8648800700042ed85d9201600cc948828d000505163e584e5023e0b1400092910ddd04ce08f8001076602bc18a4127800215b48bf82450351047e6b28297023e0edc2e082d6823f359414b8127095a0b5c09983b1243a047a099c291076a024c05781e6824f000408583b10bae1764061805f0cb20274019808e8217042c1da411f852e419c2e1927082170a5c2e0927081ef16941c982ab09f2052490e807308120c1c1dd823701ee07fc0ec9249036606e412d862920d600d207bc763249103ce2de85d881af30cc63689bd01ee2d4a05dcb85112a2db2050c60b007a0282048d1bb023203ca03acc610066315402c91e116ee3044085809118c201d45ed85fd06de05140a38bb10b9e316203ac4010216024431788db0176267c17c8075059e1a4c6b887d51ed217c462e407581060be426d818f0d2e240c3ee87df0e0e1c4c84b807504360c9c21b817504c21e34172815507d902ee0488605017601e45258c51010e136c34b8adb0c9e1f543da80d718b902ee05d809082173184048917d1f6604bc05dcf730d261f5405d8c5d04be042a05dcf730d261f543da8b3518ba1d5c06b8a4a8123020c46d8c5f0bee318413880910d5645f48ba851b1ee61a4c66d8cdd0faa1f7c21c87a10e2606446b0927f048e48ec36686e308da0db446b81470c3d024662f827118c217dc05d8bdb0122267c17c805b083902ee62f8c610bee0dbc05d8182812304cc62f827118c217dc27186971c3a45143ea87db0fbe0d8c1b687230db21c4c6ba80b3149610e4604809110bd02ee1788b34803f007c2ec405385e607aa027c053009e07ca041c0831226241c61a87b70fae1a5c27188be815317bc392408391ea00cc489407980b24784637917d0105004e05d8405002601e204ec09d024e0f2c0b0409d813a394a053c1c70e860f34054409d824e0f440b04025a3fa0094346809d07b647c204ec3df004b00b41098017090e0a7c016802500561a348c2809d23e207b408f844d199618c401e80a71f1502768c291e1090e1a3427b8ac9013a00f4190409d8a42017c3048487053e00b400b868d1a8e087c2b0842b1c3e0ed4057809d044e36f43bd413b8b2e195c09d4177934e264c295899e82e33f9c7638103209105be3fb8eac82d70be43b4841c82cb0bc46b04161824e395c1e7904482bb19dc3b3414d860e00f4144414b8bfa146c1b78165054d05268ee88c4828b137c70e40ff8cee03fa09ec609039d014600b80508277146c0d7413985560162063c67d018d04a62878128825b009c09c411b83a21a92083c2f5054904166d1830a81ff17c408240f78a1e03da07dc6050295038630283d681af17c40fe40d598ca2b52026c57f009901b63ba878700d902ae3068451037e08c2037c1e300dd024605d812c80974784025405f806602445fd80ab012246ec2e88dc9186626f41b48001171e41fc02f80e903163e02055c5d1178902466e480ab1d3a148430186bd0b961aec65986690cce19ac01e80d719b20242063c683189502ae05580c70662033430186bd09ce47146e4865903521eec0bd80d50ace06f401e80e081ab180c77d8f7501a5031e301814109ce34cc36d8dc90f6102ae2e880010d7a180c32485cb0ba2180c061814c813f00cc5e240918c0a10ac2d980cb1c41023e5c78c6d031e) (q (ReplayFast.packedGroup 6 0xa5c3068af323c20112023c2970c1a17c42bd85eb0b222bcc8f0859307c62c9c0fb8045840a048c2d8824b24e21752012c0590032002c3ea87a100461ed42f8857b11aa0d8c2f580a50b22001c3068af3010a00c48f0802508b201b2012c7e122fa054c0224023814a008c290801900b2001c02d859100c60214018860d004a10948b586311dfe02bc29091e1040a19642d886470ae1009603a800b0faa1dd41b180250f9235cc61640238032029402c800b0faa001c02d8063010a01c414b870b0b2645f401180250f9213c48f082a70102258477c80e5008e011404f817680470064052805900161f543ba800700b61644031808500620a5c3ef87130b26019403a91e112c206b477c83e500da01e412f8327054e2dec0118b6c80f303ec2e7881309e2020c1f0406da30645ac1f08e1f09e101968be8d7100161f542c991e112c201140ae8ae280c700640528059000e016c2c8860d15e5016e461805b05b2021c1a68451254e018c04887331d9e362a031c60d00c9001e0038018804b009407885548087143426d806c8033012c04b806300b2002c3ed86d900323b94055401980b2002c3ef87130fb61b6438f809700f2152c0218095080202941de80631176003492b8327048e059c055912f0872031400c846c8157016400587d50f42025c02192611901018e04b805900161f543d08062814f099418040a188724afc01f40438086025e02c88bb014201d402a8a36808735c402c800b0fbe1c4c3ed871f01561e8445d80a5052e0ef402180a724c207342668dc104ce07c417e81a703a249c45f5404380f21b5c03a859b080201e42a585ff0c5e0d8c3f083e3093e13e421a834308d61dbc9028751073632f40218055012d02ae3ea800b00b1029e008800b052e1f543d08b6d029627cc9308b5a812b029c00587df0e261f6c36c871f0faa0a5c04a8b6d02962d7a04ac09517f2052c6184095814a0ef404a8a2504da3b9489785c70fd610e4062846d048e059c00cc76b009e006204ac8bb0296375c51b800d0129029e45d80ab0faa1a5c34991d90c9a192c05381108157028416d88bb0cea0a24053865d001a364a053c13911d102862f885ff14d1018e9308b8880ab143c022404982f2116c106403786d20122004c6b1001208ac953830a801300241fa809080130a0413c8021010e088c01a83f5014e0fbc1f2800924360b8c07e83ba80130f9425181b700ea07fc3a48501056e002472e83fd09f210c424f80370816080c1a080550aa6010c1208063167d024635986b115e648840ad402180020244291883b0282173401980210141024608c8005000205f429181a50d822ae408c8c79012230dc0e58c3309ea320a053d12b01bd01be155806f18f9019e2af856700ce3772047cb8f01b231e48408b5305e2320c2bd811304710176047805c814b000c12a40818102029463640818b260202052c00b0faa1dd460e8c3d10a2269a040c31105b60204052409f8d52478453c409d9d2640c40818fc6811700040454099899a297a045c08b15b902560e681a6811f0144001408b85560042041c44f0f3901767e5831112d5016e08c80870c1a02f44638451044e014604381b501c1012604f8bc500061d2a023cdeb0ab1003e2e881410c16003c431813d00064702007c5d10006050416d860b0b96003c67e85bb1b7e4844324400f8ba2017c01985cb001e03540078c7d03ae2a84556845d02dd00f6290803d1075011600587d50cea35c432e400b8d2e1f2402380030d2e138c019804918620eac022805d0d261934612800b1f6604bc30680f9010e04d40d883631b761e843e08c25118247845b6804918621a5c26180510a8200c405981dd0e59002e8f08045009230c461288c116da0eac34b86930c96002c4c7805b05e2039a02dc271052e17dc34b84c30d26192c02d82831ac218440c282a7214a45642979003021901768f086930c9a1a5c02e804700ea143c5b68a3723aa17340fa890480bb011c041808b23c21a5c04182f700b9022e349864b0c9a1a5c00185cd02222412041d1d90d2d012600185cf008f1a4c33e88fd0d2d011605a8696807f020c91d402b81060c72013c08305c900660418720801b3fbc13582711409000e0068003177e000c00c8bb70be23fdc5e28b0b05e22e9c8ea9005003b143c03a40198006027a006c00300022d52005c5f70cee09c40b540038f9602dc006801d0032002c00180270c5e017c36b86bd0bae00fc65086bb09e6164403e87f91a3e15742b38e1f019200c41038045005608c413d822f0c8237a4041813f0d1616942e492470dee05c4162810303be3b04062808a8057006400e80030016009c01f8ca10dae01f4015403f8016000c00c80b7004e017c2eb801d0dae029c072800d09860a5c2f6863b0c0e191480180b9007e01f4279919d01ea22645b18219109100fe0058003004e181c00c802b80be0b2c0534029839a31e2013c0010bb63614019860b051a0a2405c401d8016000c239401989ee003600580030569002e00180010016175c2ec803300be030c0478001035a13dc131400b8f96000c14b80010d16002c273800d24e207742db80190b9630ec57d838b0125006602482970002176c04a80a101ba21140e4400d8002139c3458297058a00342ed80e30b0e48dc2e4400d8b96181c00685c90c82) (ReplayFast.packedGroup 6 0x1546b882f10079007602088bb008e017c58280070052099c0138d71008a0074028872e808f001c6b8804122fa011401380310cf244c2022c04500f217c400f4045803e17d4022800f000d011601f85ef003d010e0d18230804b19e4012403d806206543af403780ea009c23c86790082148c0188525007600f434e850b008601e4126804512163ba401b80e501a244c400340458bf2372401f4043804e093409b403d80660bc402040258a1e39aa010c03f08c200c200cc5d50c160134022822b03ee175403a803d0042005c00c8065003e15fc34e812f0c16188c02c804f0bd2010c02380250de619e403b40458baa182c03a804d004204bc01e801704be006425f804f00b201140218047004a18dc33c81ee809f007c15b805907ce3e3c2c880d2809b0134032801f0afe175401e85290a7601d4027805900dd0136032801f0afe17642ea803d00b2188c03d858900ea0ff42298393074e031c2d687ad0f6a013401d407b8c16168c7c8837b07fa114a01ac029000d005e013801701d2008a00bc6c10a4606942b886c101ca12dc03d80cb207e026c95c802101ca069429181590d8212dc03d80cb207e0cfc00b80351fd601fc16382c11ba20204339407b8042020c8e480e5010601ec8f5859480f703940d2852302b2005c395808300020084051843f02fe02c412b82a70cca19bc0424035a49a408c100803500f6179400f4083802e00840d286c1067a0a2c072852302b2093c12584b70e56327c04182b101ca0cf47b38843010b055c02c80510139020e0bf823509e612c416b829f235d02062ce860e802f148c07281a502b202040bf91af010203940d2852302b2020c25b80210e62021436b8017011a47ac8d84085a49a408c9254083834a148c0ac817f014610a422480df034a148c0ac817f050a008425b86d7011a005c8d74081834a148c70a407d823a01f2009c43300250066033801880fb1a7c7774049a38a01f40338ded1a1e01f4033860719fe012203ec0670d7a05e43038f2280cf00046ee85cf05021afc03e825b00ce0cfc067879280cf01f419586bf0c0e4a2c35d8067034247ec0e2407d8b9e33dc161912d0d7e181c14085cf00fa02bc0568f3510721aec03381ab23f608c203ec2810c0e2232037c78b00750016002806e80f3001463c4073800a023a02ec00500b901c600285c480530014014406d800a035a032c00518f9018e00281ca80b700147e84059800a3a1a02ac0051f9501460028546809f00148dc404b800a243a023c005179d01160028bf6808700144bf4041800a2e3a01fc005190900ee0028bfa806700145a94031800a31b2013c005186500960028b16804700144de401f800a320a00cc005003200f410b4019800a09d40a08c7e802300141b1836f18f217340fc8117003d002e0028aea800f29bc002c033000a006400587d50eea001c61289ad120a004200cc007184a00144d68add0d02241434887d50eea00464588074800b004400280190046001c0108c6300ea30940038add1a621f54021819c804747840084019800e2d1c0038a5f05e6296c3d48019000e1ea4011917d2009006600380a5034a1b048f08905184a2b7406d86970d0223743e98f050efe061a008c007000a19d400882ab00161f543ed87df0e461c7c36c87130032296c10e804f014a0ef46398a5f170a026463b8251225e0bdc9358c09048e1854054819102ce00fc01386cd25b611b4075830c80330064008800b0faa1dd40038905184a35d41b18d7300e90066002801100161f54003867518e62e1463b88dd170202a2002c007168e00c400280310032069403a802500161f543c387750a461dc474e84c30a520b340038c248063009400c8031000e002c3ea87a90cea029402888dd007619741788b848077001c4024031800e01d440c8259000e0154612402580ea006429180070116004456e81a502fa371461f82871849006600c8007004a00c404380c10a4a07148cf80e500220d8c00587d50eea134c6124031800e00145a380110062001c5c2800b0faa001c3d4867505e2201432e4031800e3fb2012c00718c5008e00392968033006400886bf004617b45f1889f229a1a0403a866b23422242011c019000e1ea48be80db000e057c5a340198032002c3ea80070f5219d48be865d23c2206200cc00b0fbe1c4c00c91e1113500660038c63000e06549358a5e800f016400380230032012c0128b188033478434f80230032002c3ef87130fb61b643ea80070cea010401882f10cba319c28d893b1156029c2718191014a0ef4059816524fe02848a240318046001c18b8b5e804b002c3ea87750f42428c09d4023800e2f4401191e10049008e00587d70cea00ec03a4019814a0064003804b00161f543ba87d70cea0a5c15387cb01ca008c8be81690062052c70884950b2602ec58c82f11f521782018c007052e006415380e500961f2c011917d02d2002c3ea8b6d183a2c9417881e117a1009645c8b6c804701f43038ca10d7a173c0118e35012601ec83a91df00e5008e89583fd11a600bc0a78afa800f016400c8007003600bc14b82a701de1fe2003c059000e0a5c00c800b0faa1ed43ba87a10c1a164c01185f10af623541b185eb054e16440728af3010a00c4012804700ea01140fb92a70332377c93880930212204c3e48d5a808b))) (q (ReplayFast.packedGroup 5 0x1e400f8009000e17cc01940098006478400580050006003c16f80790012009c01d8013002a00c436f824d03a50056013803b00060b7c03c801700360052009c02700060b7c03c80090026006400dc47900e9006600b803b002b022400f4013804e002401d851b00060b7c03c80630b4a0934009864f09ea007a009c0050c5e008401880270a36012c022824d1b0e1e5c3e085031de6489431c8193031208ec019802b052a1b54371861f01fe094c23c8538801f001431780030032019442e8011001e002a008c0050c5e0162007c003000245f400280090c5e009c01d8031049a1b7c23f81730f82195c0388775091a07040084009801219e401340098012003c00180330012008c17a8d71004e04bc1088045002a00c460a86ad0bc21bfc3cb87090eee006c126818d01d2153c8fb8269022a050c23d80390025006e0138c95006500560fd807519ea04740ff400f804604bc00f800300660bd46b88027000a01142f1861b0de61e14915887900ca0b7c03c88f923c2002c14a810700e90026306800300123c6c0438525001e0054461802f005a006c4ef401580d600540344005807e007400191e1000600042e7800500150076013803f003a19e400182d90002019c0228d71001600cc018829500be173c03c803500ea01942bc8cbd08f201843cf401d807e137400e80e501d2008c00f800300ce4a040878dc900f200d4031859900e9007600180010b9e0194001801d00ce008c00380751a521de43758dc11b9201e200ec033192a01d2007c00902620cd41998042801b000402b85cd00b2083a001c00f007e009c0018023008201146b887a70e8a09c420e4003801e011400e8025001a009c01d8041006635c417882210db21bac001805b0c6e007c02c92750b9a01e2006c033001e009400e80450006007c01b806500b2188c039800d051217546d3802907c6370a01bc0030b9a01e4039801f0be6001a014c6091dfa1b0a012c00f007d00760198041001600747d9831100aa003c02282db1b52016c8a9401d862201540078045003a01cc006828902410076007917d003a183406c835505b6230c09a85da803b003c00680070c4e007a007c033003a181c0148003052e009401b800f0d7a189402e8cb3007a234c0248093056e0ff405785cf005e40d201ed12b0376024a007c02500ea007400780791ae201040138073049a00ec17881d4804b01d400e800f160a01e40a98d71008a04bc34c8705004e008c23c811d01d2009410a806d02523ba41f1818506c6018c261812a805301d400e800f160a011402a8029025e054c005807d004500a600e800f160a2c74020917d008a) (q (ReplayFast.packedGroup 1 0x19e400480070016003400240018006000400785cd0021003e0048079000a001c13580330eae007a006cd7100a600ca005c003000a18bc8be8fb3001a) (ReplayFast.packedGroup 0 0x1004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36657 : (runProg 6 (evenMask 217) (s36657,get4 s36657 0) p36657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h63 h64 h68 h75 h76 h82 h84 h90 h93 h94 h104 h106 h109 h116 h117 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s36657 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4066 u93 93),Z7300,(R u1 Z7 1)⟩,⟨Z1046,Z5244,Z1046,Z1046⟩,⟨Z1924,(R (R Z5757 u106 106) u117 117),Z1924,Z1924⟩,⟨(R u62 Z2792 62),(R Z6727 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z289,(R (R Z4466 u63 63) u127 127),(R (R (R Z7526 u28 28) u82 82) u104 104),Z289⟩,⟨Z1223,(R (R Z5427 u93 93) u117 117),Z1223,Z1223⟩,⟨(R u57 Z2102 57),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3022 57),(R Z6814 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4710 u117 117),(R Z7744 u28 28),(R u12 Z550 12)⟩,⟨Z1555,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1555,Z1555⟩,⟨Z2310,(R (R Z6180 u75 75) u82 82),Z2310,Z2310⟩,⟨Z3437,(R (R Z6903 u75 75) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5011 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1751,(R Z5639 u117 117),Z1751,Z1751⟩,⟨(R u57 Z2522 57),(R Z6456 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3718,(R Z7108 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4194,(R Z7407 u82 82),(R u65 Z26 65)⟩,⟨Z1102,Z5265,Z1102,Z1102⟩,⟨Z1968,(R Z5776 u106 106),Z1968,Z1968⟩,⟨Z2858,(R (R Z6748 u68 68) u75 75),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z325 71),Z4530,(R Z7578 u28 28),(R u71 Z325 71)⟩,⟨(R u90 Z1317 90),(R Z5452 u124 124),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2202,(R Z5968 u68 68),Z2202,Z2202⟩,⟨(R u62 Z3181 62),(R Z6835 u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z618,(R Z4927 u106 106),Z7800,Z618⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5547 u93 93) u106 106) u117 117),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2388 126),Z6244,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3515,(R Z6936 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z798,Z5036,Z798,Z798⟩,⟨Z1791,(R (R Z5668 u106 106) u117 117),Z1791,Z1791⟩,⟨(R u116 Z2598 116),(R Z6516 u104 104),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3776,(R Z7191 u75 75),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4240 u117 117),(R Z7452 u28 28),(R u1 Z44 1)⟩,⟨(R u7 Z1145 7),(R Z5285 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),(R Z5809 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z2911 116),(R (R Z6769 u28 28) u68 68),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4588 u63 63) u106 106) u127 127),Z7614,(R u7 Z341 7)⟩,⟨Z1368,(R (R (R Z5472 u63 63) u106 106) u127 127),Z1368,Z1368⟩,⟨(R Z2241 u75 75),Z6032,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u126 Z3306 126),(R (R Z6858 u68 68) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z675,(R Z4966 u93 93),Z675,Z675⟩,⟨Z1659,(R (R Z5573 u93 93) u117 117),Z1659,Z1659⟩,⟨(R Z2449 u109 109),Z6308,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3613,(R Z6995 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z851 65),Z5209,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1820,(R Z5705 u124 124),Z1820,Z1820⟩,⟨(R u116 Z2649 116),Z6592,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3827,(R Z7227 u75 75),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4358,(R Z7497 u82 82),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z1187 20),(R Z5303 u117 117),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2044,(R (R (R (R Z5837 u63 63) u109 109) u124 124) u127 127),Z2044,Z2044⟩,⟨(R u121 Z2955 121),(R (R Z6795 u68 68) u82 82),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4652,Z7698,(R u65 Z430 65)⟩,⟨Z1455,(R (R Z5502 u63 63) u127 127),Z1455,Z1455⟩,⟨(R u12 Z2257 12),(R Z6104 u75 75),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3372,Z6885,Z3372,Z3372⟩⟩,⟨⟨Z705,(R Z4987 u117 117),Z705,Z705⟩,⟨Z1706,(R Z5608 u106 106),Z1706,Z1706⟩,⟨Z2486,(R Z6380 u82 82),Z2486,Z2486⟩,⟨Z3661,Z7056,Z3661,Z3661⟩⟩,⟨⟨(R Z966 u84 84),(R Z5226 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5738,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2731,(R Z6680 u104 104),Z2731,Z2731⟩,⟨Z3866,(R Z7265 u75 75),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4080,(R Z7322 u28 28),(R u1 Z14 1)⟩,⟨(R Z1072 u117 117),Z5249,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1933,(R (R Z5761 u106 106) u109 109),Z1933,Z1933⟩,⟨(R u126 Z2815 126),(R (R Z6734 u68 68) u82 82),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z294,Z4486,(R Z7539 u82 82),Z294⟩,⟨(R Z1230 u84 84),Z5432,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2131 u106 106) u109 109),Z5890,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z3058 121),(R (R Z6819 u28 28) u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z557 12),(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z7755 u28 28),(R u12 Z557 12)⟩,⟨(R Z1577 u63 63),(R (R Z5528 u93 93) u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2320,(R (R Z6196 u28 28) u75 75),Z2320,Z2320⟩,⟨Z3446,(R Z6909 u75 75),Z3446,Z3446⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z5017 u106 106) u117 117),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R Z1760 u106 106),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 Z2541 121),Z6472,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3737,Z7145,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4203,Z7416,(R u65 Z30 65)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z5269 u106 106) u109 109),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R Z1973 u104 104),(R (R (R Z5782 u63 63) u106 106) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z6753 u68 68) u75 75),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4544,(R Z7588 u28 28),(R u71 Z329 71)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5457,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2212,(R Z5984 u68 68),Z2212,Z2212⟩,⟨(R u62 Z3192 62),(R (R Z6841 u28 28) u68 68),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z625,Z4934,(R Z7824 u104 104),Z625⟩,⟨Z1637,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1637,Z1637⟩,⟨Z2401,(R Z6256 u28 28),Z2401,Z2401⟩,⟨Z3524,Z6942,Z3524,Z3524⟩⟩,⟨⟨(R Z805 u76 76),Z5044,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1797,Z5673,Z1797,Z1797⟩,⟨Z2630,(R Z6533 u28 28),Z2630,Z2630⟩,⟨Z3783,(R Z7199 u75 75),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4252 u63 63) u127 127),Z7467,(R u65 Z70 65)⟩,⟨(R u71 Z1158 71),(R (R Z5290 u109 109) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),(R (R Z5815 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2928 u104 104),(R Z6775 u68 68),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z362 71),Z4598,Z7639,(R u71 Z362 71)⟩,⟨Z1376,(R Z5482 u109 109),Z1376,Z1376⟩,⟨Z2245,(R Z6048 u82 82),Z2245,Z2245⟩,⟨Z3319,(R (R Z6864 u68 68) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z682,(R (R Z4971 u93 93) u109 109),Z682,Z682⟩,⟨(R u1 Z1669 1),(R (R Z5577 u93 93) u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6328,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3619,Z7010,Z3619,Z3619⟩⟩,⟨⟨(R Z859 u82 82),(R Z5214 u109 109),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1827,(R Z5710 u106 106),Z1827,Z1827⟩,⟨Z2665,Z6616,Z2665,Z2665⟩,⟨Z3831,(R (R Z7238 u28 28) u75 75),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4368 u63 63) u127 127),(R (R Z7507 u82 82) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z1194 20),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2050,(R Z5847 u117 117),Z2050,Z2050⟩,⟨(R u121 Z2959 121),(R (R Z6799 u68 68) u82 82),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4670 u63 63) u127 127),Z7708,(R u12 Z453 12)⟩,⟨Z1464,(R (R Z5507 u63 63) u127 127),Z1464,Z1464⟩,⟨(R u12 Z2261 12),Z6124,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3380,Z6889,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z714 7),Z4991,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1723,(R (R Z5613 u106 106) u117 117),Z1723,Z1723⟩,⟨Z2499,Z6404,Z2499,Z2499⟩,⟨Z3675,Z7069,Z3675,Z3675⟩⟩,⟨⟨(R u20 Z971 20),(R (R Z5231 u93 93) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1888,(R (R Z5742 u63 63) u127 127),Z1888,Z1888⟩,⟨Z2741,(R Z6713 u68 68),Z2741,Z2741⟩,⟨Z3875,(R (R Z7273 u75 75) u104 104),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4100,Z7337,(R u1 Z18 1)⟩,⟨Z1076,Z5255,Z1076,Z1076⟩,⟨Z1937,(R (R (R (R Z5767 u63 63) u106 106) u109 109) u127 127),Z1937,Z1937⟩,⟨Z2825,(R Z6739 u68 68),Z2825,Z2825⟩⟩,⟨⟨Z298,(R Z4506 u124 124),(R Z7548 u82 82),Z298⟩,⟨(R Z1234 u84 84),Z5437,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2160,Z5910,Z2160,Z2160⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6825 u68 68),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R (R Z4730 u63 63) u124 124) u127 127),(R Z7765 u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5537 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u62 Z2356 62),(R Z6212 u75 75),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3458,Z6919,Z3458,Z3458⟩⟩,⟨⟨(R u12 Z775 12),(R Z5025 u117 117),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1764 u106 106),(R Z5653 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2556 u117 117),Z6492,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3754,(R Z7163 u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4214 u106 106),Z7433,(R u65 Z34 65)⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z5273 u106 106) u117 117),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z1977,(R (R (R Z5787 u63 63) u106 106) u127 127),Z1977,Z1977⟩,⟨Z2881,(R (R (R Z6759 u68 68) u75 75) u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4560 u106 106) u109 109),(R (R Z7592 u28 28) u104 104),(R u71 Z333 71)⟩,⟨Z1355,(R Z5464 u106 106),Z1355,Z1355⟩,⟨Z2221,(R Z6000 u68 68),Z2221,Z2221⟩,⟨(R u126 Z3197 126),(R (R Z6845 u28 28) u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4954,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1649,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1649,Z1649⟩,⟨Z2412,Z6272,Z2412,Z2412⟩,⟨Z3534,(R Z6961 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5050 u63 63) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1808,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1808,Z1808⟩,⟨(R Z2637 u52 52),(R (R Z6552 u28 28) u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3789,(R (R (R Z7205 u28 28) u75 75) u82 82),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4328,(R Z7479 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5294 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2941 57),(R (R Z6783 u28 28) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4619 u63 63) u127 127),(R Z7648 u28 28),(R u1 Z389 1)⟩,⟨(R Z1390 u75 75),Z5489,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u12 Z2249 12),(R Z6064 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3324,(R (R Z6869 u68 68) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z691,(R Z4976 u93 93),Z691,Z691⟩,⟨(R u65 Z1689 65),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,Z6348,Z2461,Z2461⟩,⟨Z3635,(R (R Z7039 u75 75) u82 82),Z3635,Z3635⟩⟩,⟨⟨Z917,(R Z5218 u117 117),Z917,Z917⟩,⟨Z1836,(R (R (R Z5716 u63 63) u106 106) u127 127),Z1836,Z1836⟩,⟨(R u116 Z2704 116),(R Z6636 u104 104),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3854,(R (R Z7249 u28 28) u75 75),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4406 u93 93) u117 117),(R Z7515 u82 82),Z247⟩,⟨(R u20 Z1200 20),(R Z5418 u93 93),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2054,(R (R Z5858 u117 117) u124 124),Z2054,Z2054⟩,⟨(R u121 Z2963 121),(R (R Z6803 u68 68) u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4689 u63 63) u127 127),(R Z7723 u104 104),(R (R Z488 u76 76) u106 106)⟩,⟨(R u62 Z1504 62),(R (R Z5511 u93 93) u106 106),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6140,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3386,Z6893,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),(R Z5000 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1731,Z5620,Z1731,Z1731⟩,⟨(R Z2504 u104 104),Z6420,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3696,Z7075,Z3696,Z3696⟩⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5235,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1897,(R Z5747 u117 117),Z1897,Z1897⟩,⟨(R u62 Z2777 62),(R Z6718 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3879,(R (R Z7283 u75 75) u104 104),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4112,(R Z7398 u82 82),(R u65 Z22 65)⟩,⟨Z1087,(R Z5260 u109 109),Z1087,Z1087⟩,⟨Z1948,(R Z5771 u106 106),Z1948,Z1948⟩,⟨Z2848,(R (R Z6743 u68 68) u104 104),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z320 71),(R Z4516 u106 106),Z7567,(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5444 u106 106),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2194,(R Z5957 u68 68),Z2194,Z2194⟩,⟨Z3124,(R Z6831 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z605,(R Z4923 u93 93),Z7778,Z605⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5541 u63 63) u93 93) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 Z2364 62),(R Z6224 u75 75),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3501,Z6925,Z3501,Z3501⟩⟩,⟨⟨Z782,(R Z5031 u109 109),Z782,Z782⟩,⟨Z1787,(R Z5661 u124 124),Z1787,Z1787⟩,⟨Z2585,Z6500,Z2585,Z2585⟩,⟨Z3760,(R Z7176 u75 75),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4224 u109 109),(R Z7446 u28 28),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),(R Z5277 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2904 u52 52) u64 64),(R (R Z6765 u68 68) u82 82),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4576 u106 106) u117 117),Z7605,(R u7 Z337 7)⟩,⟨Z1361,(R Z5468 u106 106),Z1361,Z1361⟩,⟨(R Z2237 u75 75),(R (R Z6012 u68 68) u104 104),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u126 Z3207 126),(R (R Z6851 u68 68) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z657,Z4960,Z657,Z657⟩,⟨(R Z1654 u94 94),(R Z5567 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2427 u63 63),Z6292,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3589,Z6978,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),(R Z5054 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1816,(R (R Z5701 u63 63) u127 127),Z1816,Z1816⟩,⟨(R u116 Z2645 116),Z6576,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3806,(R (R Z7217 u28 28) u75 75),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4338 u109 109),(R (R Z7491 u28 28) u82 82),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5299 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2036,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2036,Z2036⟩,⟨(R u57 Z2946 57),(R Z6789 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4642 u109 109) u124 124),(R Z7690 u28 28),(R u1 Z405 1)⟩,⟨(R u90 Z1421 90),(R Z5495 u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2253,Z6080,Z2253,Z2253⟩,⟨Z3335,(R (R Z6877 u68 68) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z701 u94 94),(R Z4981 u106 106),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1698 65),Z5602,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2477 u64 64),(R (R Z6364 u28 28) u82 82),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3647,(R Z7049 u75 75),Z3647,Z3647⟩⟩,⟨⟨Z943,(R Z5222 u93 93),Z943,Z943⟩,⟨Z1846,(R (R Z5730 u109 109) u124 124),Z1846,Z1846⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u124 124),Z6660,(R (R u116 (R Z2717 u84 84) 116) u124 124),(R (R u116 (R Z2717 u84 84) 116) u124 124)⟩,⟨Z3861,(R (R Z7254 u28 28) u75 75),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z270,(R (R (R Z4420 u63 63) u93 93) u127 127),(R (R Z7522 u28 28) u82 82),Z270⟩,⟨Z1210,(R Z5422 u93 93),Z1210,Z1210⟩,⟨(R u57 Z2089 57),(R (R (R Z5862 u63 63) u124 124) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6810 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4696 u117 117),(R Z7737 u28 28),(R u12 Z503 12)⟩,⟨(R u62 Z1516 62),(R Z5516 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2299,Z6160,Z2299,Z2299⟩,⟨Z3425,Z6897,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z739 71),Z5005,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1739,Z5632,Z1739,Z1739⟩,⟨(R u57 Z2509 57),Z6436,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3712,(R Z7082 u82 82),Z3712,Z3712⟩⟩,⟨⟨Z1032,(R Z5239 u109 109),Z1032,Z1032⟩,⟨(R Z1920 u117 117),(R (R Z5751 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2786 62),(R Z6723 u68 68),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨(R (R Z3971 u63 63) u127 127),Z7294,(R (R Z3971 u63 63) u127 127),(R (R Z3971 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4068 u93 93),(R Z7308 u82 82),(R u1 Z11 1)⟩,⟨Z1047,(R Z5245 u124 124),Z1047,Z1047⟩,⟨Z1925,(R Z5758 u106 106),Z1925,Z1925⟩,⟨(R u126 Z2809 126),(R (R Z6731 u68 68) u75 75),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z290,Z4470,(R (R Z7527 u28 28) u82 82),Z290⟩,⟨Z1224,(R Z5428 u93 93),Z1224,Z1224⟩,⟨Z2105,(R (R (R (R Z5871 u63 63) u117 117) u124 124) u127 127),Z2105,Z2105⟩,⟨(R u57 Z3032 57),(R Z6815 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4712 u117 117),(R (R Z7749 u28 28) u104 104),(R u12 Z551 12)⟩,⟨Z1559,(R Z5523 u93 93),Z1559,Z1559⟩,⟨Z2313,(R Z6184 u75 75),Z2313,Z2313⟩,⟨Z3439,(R Z6905 u75 75),Z3439,Z3439⟩⟩,⟨⟨(R Z754 u75 75),(R (R Z5013 u106 106) u109 109),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1754,Z5640,Z1754,Z1754⟩,⟨(R u57 Z2524 57),Z6460,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3719,(R Z7128 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4195,Z7411,(R u65 Z27 65)⟩,⟨Z1105,(R Z5266 u124 124),Z1105,Z1105⟩,⟨Z1969,(R (R Z5777 u106 106) u124 124),Z1969,Z1969⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z6749 u68 68) u75 75),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4533,Z7581,(R u71 Z326 71)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z5453 u63 63) u127 127),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2206,(R Z5972 u68 68),Z2206,Z2206⟩,⟨(R u62 Z3182 62),(R Z6836 u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z620,(R Z4929 u109 109),(R Z7808 u104 104),Z620⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5548 u93 93) u106 106),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2390 126),Z6245,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3519,Z6937,Z3519,Z3519⟩⟩,⟨⟨Z799,(R Z5038 u117 117),Z799,Z799⟩,⟨Z1793,(R Z5669 u106 106),Z1793,Z1793⟩,⟨(R (R Z2611 u82 82) u122 122),Z6520,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3778,(R (R Z7192 u28 28) u75 75),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4244,Z7461,(R u1 Z45 1)⟩,⟨(R u7 Z1146 7),(R Z5287 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R (R Z5810 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2913,(R Z6770 u68 68),Z2913,Z2913⟩⟩,⟨⟨(R u7 Z342 7),(R Z4590 u109 109),(R Z7623 u104 104),(R u7 Z342 7)⟩,⟨Z1369,Z5474,Z1369,Z1369⟩,⟨Z2242,(R Z6036 u75 75),Z2242,Z2242⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z6859 u68 68),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z678,(R Z4967 u93 93),Z678,Z678⟩,⟨(R u1 Z1663 1),(R Z5574 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6312 u28 28),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3614,(R (R Z6996 u28 28) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z853 65),Z5210,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,(R (R Z5706 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2655,Z6600,Z2655,Z2655⟩,⟨Z3828,(R (R Z7228 u28 28) u75 75),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4360,(R Z7501 u82 82),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1189 20),(R (R Z5306 u63 63) u127 127),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2045,(R (R Z5842 u63 63) u127 127),Z2045,Z2045⟩,⟨(R u121 Z2956 121),(R (R (R Z6796 u28 28) u68 68) u82 82),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4654,Z7701,(R u65 Z431 65)⟩,⟨Z1458,(R Z5503 u117 117),Z1458,Z1458⟩,⟨(R u12 Z2258 12),Z6108,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3373,Z6886,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),Z4988,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R Z5610 u106 106),Z1712,Z1712⟩,⟨Z2487,(R (R Z6384 u82 82) u104 104),Z2487,Z2487⟩,⟨Z3663,Z7059,Z3663,Z3663⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5227 u93 93) u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,(R Z5739 u117 117),Z1871,Z1871⟩,⟨Z2732,(R Z6688 u104 104),Z2732,Z2732⟩,⟨Z3868,(R Z7266 u75 75),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4082 u106 106),Z7324,(R u1 Z15 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5250 u109 109),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1934,(R (R (R Z5764 u106 106) u109 109) u117 117),Z1934,Z1934⟩,⟨(R u126 Z2816 126),(R Z6735 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z295,Z4490,(R (R Z7541 u82 82) u104 104),Z295⟩,⟨(R Z1231 u84 84),(R Z5433 u106 106),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2141,Z5894,Z2141,Z2141⟩,⟨(R u121 Z3059 121),(R Z6821 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4722 u124 124),(R (R Z7759 u28 28) u104 104),(R u12 Z559 12)⟩,⟨(R Z1578 u63 63),(R (R (R Z5531 u63 63) u93 93) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2348,(R Z6200 u75 75),Z2348,Z2348⟩,⟨Z3452,(R Z6911 u75 75),Z3452,Z3452⟩⟩,⟨⟨(R u12 Z770 12),(R Z5018 u106 106),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1761,(R Z5650 u124 124),Z1761,Z1761⟩,⟨(R u121 Z2542 121),(R Z6476 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3738,(R Z7153 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4204,Z7419,(R u65 Z31 65)⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z5270 u106 106),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R Z1974 u104 104),(R (R Z5783 u106 106) u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2876 u127 127),(R (R (R Z6754 u28 28) u68 68) u75 75),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4549 u63 63) u127 127),(R Z7589 u28 28),(R u71 Z330 71)⟩,⟨Z1341,Z5458,Z1341,Z1341⟩,⟨Z2216,(R Z5988 u68 68),Z2216,Z2216⟩,⟨(R u62 Z3193 62),(R (R Z6842 u28 28) u68 68),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4936 u63 63) u127 127),Z7827,(R Z646 u93 93)⟩,⟨Z1638,(R (R Z5559 u93 93) u109 109),Z1638,Z1638⟩,⟨Z2402,Z6260,Z2402,Z2402⟩,⟨Z3525,(R Z6950 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R Z806 u76 76),(R Z5045 u124 124),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1799,(R Z5676 u117 117),Z1799,Z1799⟩,⟨Z2632,(R Z6536 u28 28),Z2632,Z2632⟩,⟨Z3784,(R (R Z7202 u75 75) u82 82),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4316 u93 93),(R Z7469 u104 104),(R (R Z87 u68 68) u82 82)⟩,⟨(R u71 Z1161 71),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R (R (R Z5816 u63 63) u124 124) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2938 57),(R (R Z6779 u68 68) u82 82),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4606 u117 117),(R Z7644 u28 28),(R u71 Z363 71)⟩,⟨Z1378,(R Z5485 u109 109),Z1378,Z1378⟩,⟨(R u12 Z2246 12),Z6052,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3320,(R Z6865 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z683,(R Z4972 u93 93),Z683,Z683⟩,⟨(R u1 Z1672 1),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,(R Z6332 u104 104),Z2454,Z2454⟩,⟨Z3620,Z7015,Z3620,Z3620⟩⟩,⟨⟨(R u20 Z868 20),Z5215,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1829,(R (R Z5713 u106 106) u117 117),Z1829,Z1829⟩,⟨(R u116 Z2693 116),Z6620,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3833,(R (R Z7243 u75 75) u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4380 u93 93),(R Z7508 u82 82),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z1195 20),(R Z5310 u124 124),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2051,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2051,Z2051⟩,⟨(R u121 Z2960 121),(R (R Z6800 u68 68) u82 82),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u12 Z455 12),Z4682,(R Z7713 u104 104),(R u12 Z455 12)⟩,⟨Z1469,(R (R (R Z5508 u63 63) u124 124) u127 127),Z1469,Z1469⟩,⟨(R u12 Z2262 12),Z6128,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3382,Z6890,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),(R Z4992 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1724,(R Z5614 u106 106),Z1724,Z1724⟩,⟨(R Z2501 u104 104),Z6408,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3689,Z7070,Z3689,Z3689⟩⟩,⟨⟨(R u20 Z973 20),(R Z5232 u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1893,(R Z5743 u117 117),Z1893,Z1893⟩,⟨Z2744,(R Z6715 u68 68),Z2744,Z2744⟩,⟨Z3876,(R Z7274 u75 75),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4102,(R Z7358 u28 28),(R u65 Z19 65)⟩,⟨Z1077,(R Z5256 u124 124),Z1077,Z1077⟩,⟨Z1939,(R Z5768 u106 106),Z1939,Z1939⟩,⟨Z2826,(R Z6740 u68 68),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4509 u63 63) u127 127),(R Z7553 u82 82),(R u7 Z317 7)⟩,⟨Z1235,Z5440,Z1235,Z1235⟩,⟨Z2161,Z5918,Z2161,Z2161⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6828 u68 68),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R (R Z4731 u63 63) u124 124) u127 127),Z7769,(R (R u12 Z570 12) u28 28)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5538 u93 93) u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u62 Z2358 62),(R (R Z6216 u75 75) u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3469,Z6920,Z3469,Z3469⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z5028 u63 63) u127 127),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1765,Z5654,Z1765,Z1765⟩,⟨Z2560,(R Z6495 u28 28),Z2560,Z2560⟩,⟨Z3756,Z7167,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4218,Z7440,(R u1 Z36 1)⟩,⟨Z1129,(R Z5274 u106 106),Z1129,Z1129⟩,⟨(R u7 Z1981 7),(R (R (R (R Z5788 u63 63) u106 106) u124 124) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,(R (R Z6760 u68 68) u75 75),Z2888,Z2888⟩⟩,⟨⟨Z334,(R Z4564 u106 106),(R Z7593 u28 28),Z334⟩,⟨Z1358,(R (R Z5465 u106 106) u109 109),Z1358,Z1358⟩,⟨Z2223,(R Z6004 u68 68),Z2223,Z2223⟩,⟨(R u126 Z3198 126),(R (R Z6847 u28 28) u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z652,(R Z4956 u106 106),Z652,Z652⟩,⟨Z1650,(R (R Z5563 u93 93) u109 109),Z1650,Z1650⟩,⟨Z2423,(R Z6276 u104 104),Z2423,Z2423⟩,⟨Z3550,Z6967,Z3550,Z3550⟩⟩,⟨⟨Z811,(R Z5051 u117 117),Z811,Z811⟩,⟨Z1813,(R Z5691 u124 124),Z1813,Z1813⟩,⟨(R u116 Z2640 116),(R Z6560 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3801,(R (R (R Z7210 u75 75) u82 82) u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4330 u106 106),(R Z7480 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1169 71),Z5295,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2024 u104 104),(R (R Z5826 u109 109) u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2942 57),(R Z6785 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4624 u109 109),Z7654,(R u1 Z392 1)⟩,⟨(R Z1391 u75 75),Z5491,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2250,Z6068,Z2250,Z2250⟩,⟨Z3326,(R Z6870 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z693,(R (R Z4977 u93 93) u124 124),Z693,Z693⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5586 u63 63) u93 93) u124 124) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,(R Z6352 u82 82),Z2463,Z2463⟩,⟨Z3642,(R Z7040 u75 75),Z3642,Z3642⟩⟩,⟨⟨(R u20 Z919 20),Z5219,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1842 u52 52),(R Z5725 u109 109),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R u116 Z2713 116) u124 124),Z6644,(R (R u116 Z2713 116) u124 124),(R (R u116 Z2713 116) u124 124)⟩,⟨Z3858,(R (R Z7250 u28 28) u75 75),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4408 u93 93) u117 117),(R Z7516 u82 82),Z267⟩,⟨(R u20 Z1201 20),(R Z5419 u93 93),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2055,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2055,Z2055⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6806 u68 68),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4690 u63 63) u127 127),Z7727,(R u12 Z496 12)⟩,⟨(R u62 Z1509 62),(R Z5512 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6144,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3388,Z6894,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5001 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1732,(R (R Z5624 u63 63) u127 127),Z1732,Z1732⟩,⟨(R Z2505 u104 104),Z6424,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3706,Z7076,Z3706,Z3706⟩⟩,⟨⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5236,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1898,(R (R Z5748 u117 117) u124 124),Z1898,Z1898⟩,⟨(R u62 Z2780 62),(R Z6719 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3881,(R (R Z7284 u75 75) u104 104),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4114 u124 124),(R Z7400 u82 82),(R u65 Z23 65)⟩,⟨Z1088,Z5262,Z1088,Z1088⟩,⟨Z1950,(R (R Z5772 u106 106) u124 124),Z1950,Z1950⟩,⟨(R Z2849 u63 63),(R Z6744 u68 68),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4518,(R Z7568 u28 28),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5445,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2196,(R Z5959 u68 68),Z2196,Z2196⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6832 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z606,Z4924,(R Z7787 u104 104),Z606⟩,⟨Z1606,(R (R Z5544 u93 93) u106 106),Z1606,Z1606⟩,⟨(R u62 Z2365 62),(R Z6232 u75 75),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3503,(R Z6932 u82 82),Z3503,Z3503⟩⟩,⟨⟨Z787,(R (R Z5032 u109 109) u117 117),Z787,Z787⟩,⟨Z1788,(R (R Z5662 u63 63) u127 127),Z1788,Z1788⟩,⟨(R Z2586 u52 52),Z6504,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3762,(R Z7179 u75 75),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4230,(R (R Z7448 u28 28) u104 104),(R u1 Z40 1)⟩,⟨(R u7 Z1139 7),(R Z5281 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),(R Z5800 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z2905 116),(R Z6766 u68 68),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4582 u106 106) u124 124),(R Z7607 u104 104),(R u7 Z338 7)⟩,⟨(R Z1363 u28 28),(R (R Z5469 u106 106) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2238 u75 75),(R Z6016 u68 68),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6852 u68 68),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z660,Z4963,Z660,Z660⟩,⟨(R Z1655 u94 94),(R (R Z5568 u93 93) u117 117),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2432,(R Z6296 u82 82),Z2432,Z2432⟩,⟨Z3591,Z6983,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5055 u63 63) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1817,(R Z5702 u117 117),Z1817,Z1817⟩,⟨(R u116 Z2646 116),Z6580,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3823,(R (R Z7222 u75 75) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z4340 u109 109),(R Z7492 u82 82),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u71 Z1175 71),Z5300,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2038,(R (R Z5832 u109 109) u117 117),Z2038,Z2038⟩,⟨(R u57 Z2947 57),(R Z6790 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4645 u63 63) u109 109) u127 127),(R Z7691 u28 28),(R u65 Z418 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5496,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2254,(R Z6084 u104 104),Z2254,Z2254⟩,⟨Z3337,(R Z6878 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R Z702 u94 94),(R Z4983 u109 109),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1700 65),(R Z5604 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2480 u64 64),(R Z6368 u82 82),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3651,(R Z7050 u75 75),Z3651,Z3651⟩⟩,⟨⟨Z954,(R Z5223 u93 93),Z954,Z954⟩,⟨(R u116 Z1847 116),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u124 124),Z6664,(R (R u116 (R Z2718 u84 84) 116) u124 124),(R (R u116 (R Z2718 u84 84) 116) u124 124)⟩,⟨Z3862,(R (R Z7256 u28 28) u75 75),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z271,Z4422,(R (R Z7523 u28 28) u82 82),Z271⟩,⟨Z1212,(R (R Z5423 u93 93) u109 109),Z1212,Z1212⟩,⟨(R u57 Z2091 57),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3018,(R Z6811 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z519,(R Z4702 u124 124),(R Z7741 u28 28),Z519⟩,⟨(R u62 Z1520 62),(R (R Z5517 u93 93) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2302,Z6168,Z2302,Z2302⟩,⟨Z3427,Z6898,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z740 71),Z5006,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1741,(R Z5634 u117 117),Z1741,Z1741⟩,⟨(R u57 Z2512 57),Z6440,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3713,(R Z7084 u82 82),Z3713,Z3713⟩⟩,⟨⟨Z1038,Z5241,Z1038,Z1038⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R (R Z5752 u63 63) u124 124) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u62 Z2787 62),(R Z6724 u68 68),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z4054,Z7295,Z4054,Z4054⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4074,(R Z7309 u82 82),(R u1 Z12 1)⟩,⟨Z1049,(R (R Z5246 u63 63) u127 127),Z1049,Z1049⟩,⟨Z1928,(R (R Z5759 u106 106) u124 124),Z1928,Z1928⟩,⟨(R u126 Z2812 126),(R Z6732 u68 68),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z292,(R Z4474 u106 106),(R (R Z7530 u28 28) u82 82),Z292⟩,⟨Z1228,(R (R Z5429 u93 93) u124 124),Z1228,Z1228⟩,⟨(R u121 Z2123 121),(R (R (R Z5872 u63 63) u124 124) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3033 57),(R Z6817 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z553 12),(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z7750 u28 28),(R u12 Z553 12)⟩,⟨Z1564,(R (R Z5524 u93 93) u109 109),Z1564,Z1564⟩,⟨Z2316,(R Z6188 u75 75),Z2316,Z2316⟩,⟨Z3441,(R Z6906 u75 75),Z3441,Z3441⟩⟩,⟨⟨Z758,(R Z5014 u106 106),Z758,Z758⟩,⟨Z1757,(R (R Z5642 u63 63) u127 127),Z1757,Z1757⟩,⟨(R u57 Z2525 57),Z6464,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3733,(R Z7133 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4200 u93 93),Z7412,(R u65 Z28 65)⟩,⟨Z1106,(R (R Z5267 u63 63) u127 127),Z1106,Z1106⟩,⟨(R Z1971 u104 104),(R (R (R Z5778 u63 63) u106 106) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R (R Z6750 u68 68) u75 75) u82 82),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4540 u117 117),(R Z7583 u104 104),(R u71 Z327 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5454 u106 106),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2207,(R (R Z5976 u68 68) u82 82),Z2207,Z2207⟩,⟨(R u62 Z3183 62),(R (R Z6839 u28 28) u68 68),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z621,Z4931,(R Z7809 u104 104),Z621⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R (R Z5550 u63 63) u93 93) u106 106) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2394 126),Z6248,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3521,Z6939,Z3521,Z3521⟩⟩,⟨⟨Z800,Z5039,Z800,Z800⟩,⟨Z1794,(R (R Z5670 u106 106) u124 124),Z1794,Z1794⟩,⟨Z2613,Z6524,Z2613,Z2613⟩,⟨Z3780,(R (R Z7197 u75 75) u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4246 u124 124),(R Z7463 u104 104),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),(R (R Z5288 u109 109) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2917 116),(R Z6772 u68 68),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4594,Z7627,(R u7 Z343 7)⟩,⟨Z1372,(R Z5479 u124 124),Z1372,Z1372⟩,⟨Z2243,Z6040,Z2243,Z2243⟩,⟨Z3317,(R Z6860 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z679,(R Z4968 u93 93),Z679,Z679⟩,⟨(R u1 Z1666 1),(R (R Z5575 u93 93) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6316,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3615,(R Z6997 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z854 65),Z5211,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1823,(R (R (R Z5707 u63 63) u124 124) u127 127),Z1823,Z1823⟩,⟨Z2658,Z6604,Z2658,Z2658⟩,⟨Z3829,(R Z7232 u75 75),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4362 u124 124),(R (R Z7502 u28 28) u82 82),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1191,(R Z5307 u117 117),Z1191,Z1191⟩,⟨Z2047,(R Z5845 u124 124),Z2047,Z2047⟩,⟨(R u121 Z2957 121),(R (R Z6797 u68 68) u82 82),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z440,(R Z4660 u117 117),Z7705,Z440⟩,⟨Z1459,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1459,Z1459⟩,⟨Z2259,Z6112,Z2259,Z2259⟩,⟨Z3375,(R Z6887 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),(R Z4989 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1718,(R Z5611 u106 106),Z1718,Z1718⟩,⟨Z2490,(R Z6392 u82 82),Z2490,Z2490⟩,⟨Z3666,Z7061,Z3666,Z3666⟩⟩,⟨⟨(R Z968 u84 84),(R Z5229 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1876,Z5740,Z1876,Z1876⟩,⟨Z2735,Z6700,Z2735,Z2735⟩,⟨Z3873,(R (R Z7267 u75 75) u104 104),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4086,Z7326,(R u1 Z16 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5251,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1935,(R (R Z5765 u106 106) u109 109),Z1935,Z1935⟩,⟨(R u126 Z2818 126),(R Z6737 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z296,Z4494,(R Z7542 u82 82),Z296⟩,⟨Z1232,Z5434,Z1232,Z1232⟩,⟨Z2157,Z5902,Z2157,Z2157⟩,⟨(R u121 Z3060 121),(R Z6822 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4726 u63 63) u127 127),(R (R Z7762 u28 28) u104 104),(R u12 Z561 12)⟩,⟨(R Z1579 u63 63),(R (R Z5532 u93 93) u106 106),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2351 62),(R Z6204 u75 75),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3454,(R (R Z6912 u75 75) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5019 u106 106) u124 124),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1762 u106 106),(R (R Z5651 u63 63) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2547 121),Z6480,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3750,Z7154,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4206,Z7420,(R u65 Z32 65)⟩,⟨(R Z1126 u94 94),(R Z5271 u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1975,(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),Z1975,Z1975⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6756 u68 68) u75 75),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4550 u63 63) u127 127),(R Z7590 u28 28),(R u71 Z331 71)⟩,⟨Z1352,(R Z5462 u124 124),Z1352,Z1352⟩,⟨Z2217,(R (R Z5992 u28 28) u68 68),Z2217,Z2217⟩,⟨(R (R u62 Z3194 62) u64 64),(R (R (R Z6843 u28 28) u68 68) u104 104),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4952 u93 93),(R Z7836 u104 104),(R (R Z649 u93 93) u109 109)⟩,⟨Z1639,(R (R Z5560 u93 93) u109 109),Z1639,Z1639⟩,⟨Z2403,Z6264,Z2403,Z2403⟩,⟨Z3528,(R (R Z6954 u82 82) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5046 u63 63) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1802,(R Z5678 u124 124),Z1802,Z1802⟩,⟨(R Z2634 u52 52),(R Z6544 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3786,(R (R Z7203 u75 75) u82 82),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z88,Z4320,Z7470,Z88⟩,⟨(R u71 Z1163 71),Z5292,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),(R Z5818 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2939 57),(R Z6780 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4614 u124 124),(R Z7646 u28 28),(R u71 Z368 71)⟩,⟨(R Z1388 u75 75),(R (R (R Z5487 u63 63) u109 109) u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2247,Z6056,Z2247,Z2247⟩,⟨Z3321,(R Z6866 u68 68),Z3321,Z3321⟩⟩,⟨⟨Z687,(R Z4973 u93 93),Z687,Z687⟩,⟨(R u1 Z1674 1),(R (R Z5581 u93 93) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2456,Z6336,Z2456,Z2456⟩,⟨Z3632,(R Z7037 u75 75),Z3632,Z3632⟩⟩,⟨⟨(R u20 Z877 20),Z5216,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1831,(R Z5714 u106 106),Z1831,Z1831⟩,⟨(R u116 Z2695 116),Z6628,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3835,(R Z7244 u75 75),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4392 u93 93) u109 109),(R (R Z7512 u28 28) u82 82),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1197,(R (R Z5311 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2052,(R (R (R Z5852 u63 63) u124 124) u127 127),Z2052,Z2052⟩,⟨(R u121 Z2961 121),(R (R (R Z6801 u68 68) u82 82) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 Z472 90),Z4684,Z7714,(R u90 Z472 90)⟩,⟨Z1470,(R Z5509 u93 93),Z1470,Z1470⟩,⟨Z2273,(R Z6132 u28 28),Z2273,Z2273⟩,⟨Z3384,(R Z6891 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),(R Z4994 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,(R (R (R Z5616 u63 63) u106 106) u127 127),Z1726,Z1726⟩,⟨(R Z2502 u104 104),(R Z6412 u28 28),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3690,(R Z7072 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u20 Z976 20),(R (R Z5233 u93 93) u124 124),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1894,(R Z5745 u124 124),Z1894,Z1894⟩,⟨Z2772,(R Z6716 u68 68),Z2772,Z2772⟩,⟨Z3877,(R Z7275 u75 75),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4106 u117 117),Z7367,(R u65 Z20 65)⟩,⟨Z1079,(R (R Z5257 u63 63) u127 127),Z1079,Z1079⟩,⟨Z1942,(R Z5769 u106 106),Z1942,Z1942⟩,⟨Z2828,(R Z6741 u68 68),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4510 u63 63) u127 127),(R (R Z7557 u82 82) u104 104),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),(R (R Z5442 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2162,Z5930,Z2162,Z2162⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6829 u28 28) u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R (R Z4732 u63 63) u124 124) u127 127),(R Z7771 u104 104),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5539 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u62 Z2360 62),(R Z6219 u75 75),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3470,Z6921,Z3470,Z3470⟩⟩,⟨⟨(R u12 Z777 12),(R Z5029 u109 109),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1773,Z5656,Z1773,Z1773⟩,⟨(R Z2581 u52 52),(R Z6496 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3757,(R Z7173 u75 75),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4221 u109 109),(R Z7444 u28 28),(R u1 Z37 1)⟩,⟨(R u7 Z1132 7),(R (R Z5275 u106 106) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),(R (R Z5792 u109 109) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z6761 u68 68) u75 75),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4566 u106 106),(R Z7594 u28 28),(R u7 Z335 7)⟩,⟨Z1359,(R Z5466 u106 106),Z1359,Z1359⟩,⟨Z2226,(R Z6005 u68 68),Z2226,Z2226⟩,⟨(R u126 Z3201 126),(R Z6848 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z653,(R Z4958 u109 109),Z653,Z653⟩,⟨Z1651,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1651,Z1651⟩,⟨(R Z2425 u63 63),Z6280,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3572,(R Z6972 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5052 u117 117) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R (R Z5692 u63 63) u127 127),Z1814,Z1814⟩,⟨(R u116 Z2642 116),(R Z6568 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3803,(R (R Z7211 u75 75) u82 82),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4332 u106 106),Z7483,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5296 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2032,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2032,Z2032⟩,⟨(R u57 Z2943 57),(R Z6786 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4636 u109 109) u117 117),Z7659,(R u1 Z398 1)⟩,⟨(R Z1392 u75 75),(R Z5492 u124 124),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u12 Z2251 12),Z6072,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3327,(R (R Z6874 u68 68) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z696,(R (R (R Z4978 u63 63) u93 93) u127 127),Z696,Z696⟩,⟨(R u65 Z1694 65),(R (R Z5597 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,(R Z6356 u82 82),Z2472,Z2472⟩,⟨Z3644,(R Z7042 u75 75),Z3644,Z3644⟩⟩,⟨⟨(R u20 Z922 20),(R Z5220 u124 124),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1843 u52 52),(R Z5726 u109 109),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u124 124),Z6652,(R (R u116 (R Z2714 u84 84) 116) u124 124),(R (R u116 (R Z2714 u84 84) 116) u124 124)⟩,⟨Z3859,(R (R (R Z7252 u28 28) u75 75) u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z268,(R Z4412 u93 93),(R (R Z7517 u82 82) u104 104),Z268⟩,⟨Z1202,(R Z5420 u93 93),Z1202,Z1202⟩,⟨Z2083,(R Z5860 u124 124),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6807 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4691 u63 63) u127 127),Z7729,(R u12 Z499 12)⟩,⟨(R u62 Z1510 62),(R (R Z5513 u93 93) u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6148,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3390,Z6895,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z725 7),(R Z5002 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1734,(R Z5629 u109 109),Z1734,Z1734⟩,⟨(R Z2506 u104 104),Z6428,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3708,Z7078,Z3708,Z3708⟩⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5237 u106 106),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R (R Z1918 u109 109) u117 117),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u62 Z2781 62),(R Z6720 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3915,(R Z7287 u75 75),Z3915,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4118 u63 63) u127 127),(R (R Z7401 u28 28) u82 82),(R u65 Z24 65)⟩,⟨Z1098,Z5263,Z1098,Z1098⟩,⟨Z1956,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1956,Z1956⟩,⟨(R Z2850 u63 63),(R Z6745 u68 68),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4524 u109 109),Z7572,(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R Z5446 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,(R Z5960 u68 68),Z2198,Z2198⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6833 u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z609,Z4925,(R Z7798 u104 104),Z609⟩,⟨Z1608,(R (R Z5545 u93 93) u106 106),Z1608,Z1608⟩,⟨(R u62 Z2367 62),Z6236,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3505,Z6933,Z3505,Z3505⟩⟩,⟨⟨Z788,(R (R Z5034 u109 109) u124 124),Z788,Z788⟩,⟨Z1789,(R Z5663 u106 106),Z1789,Z1789⟩,⟨(R u116 Z2587 116),Z6508,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3763,(R Z7185 u75 75),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4233,(R Z7449 u28 28),(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),(R Z5283 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),(R (R Z5801 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2908,(R Z6767 u68 68),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4586 u63 63) u106 106) u127 127),Z7608,(R u7 Z339 7)⟩,⟨(R Z1364 u28 28),(R Z5470 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2239 u75 75),(R Z6020 u68 68),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u126 Z3304 126),(R Z6856 u68 68),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z663,(R Z4964 u124 124),Z663,Z663⟩,⟨(R Z1656 u94 94),(R Z5569 u93 93),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2434,Z6300,Z2434,Z2434⟩,⟨Z3609,Z6988,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5056 u63 63) u124 124) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1818,(R (R Z5703 u117 117) u124 124),Z1818,Z1818⟩,⟨(R u116 Z2647 116),(R Z6584 u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3824,(R Z7223 u75 75),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4344,(R Z7494 u82 82),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1177,(R Z5301 u124 124),Z1177,Z1177⟩,⟨Z2041,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2041,Z2041⟩,⟨(R u57 Z2948 57),(R (R Z6793 u68 68) u82 82),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z7693 u28 28),(R u65 Z421 65)⟩,⟨Z1449,(R (R Z5498 u63 63) u127 127),Z1449,Z1449⟩,⟨(R u12 Z2255 12),Z6092,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3339,(R Z6880 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R Z703 u94 94),Z4984,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1701 65),Z5605,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2481,(R Z6372 u82 82),Z2481,Z2481⟩,⟨Z3656,(R Z7054 u82 82),Z3656,Z3656⟩⟩,⟨⟨Z958,(R Z5224 u93 93),Z958,Z958⟩,⟨(R u116 Z1852 116),Z5732,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2722,Z6672,Z2722,Z2722⟩,⟨Z3863,(R Z7258 u75 75),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z287,(R Z4432 u106 106),(R (R Z7524 u28 28) u82 82),Z287⟩,⟨Z1217,(R Z5424 u93 93),Z1217,Z1217⟩,⟨(R u57 Z2095 57),(R (R (R Z5868 u63 63) u124 124) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),(R Z6812 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4706 u63 63) u127 127),(R Z7742 u28 28),(R u12 Z547 12)⟩,⟨Z1553,(R Z5518 u93 93),Z1553,Z1553⟩,⟨Z2304,(R Z6172 u75 75),Z2304,Z2304⟩,⟨Z3430,Z6900,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z745 71),(R Z5008 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,Z5635,Z1744,Z1744⟩,⟨(R u57 Z2516 57),Z6448,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3715,Z7096,Z3715,Z3715⟩⟩,⟨⟨Z1041,Z5242,Z1041,Z1041⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5754 u106 106),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u62 Z2789 62),(R Z6725 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z4062,(R Z7297 u28 28),Z4062,Z4062⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4078,Z7320,(R u1 Z13 1)⟩,⟨(R Z1070 u93 93),(R Z5248 u106 106),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1931,(R (R (R Z5760 u63 63) u106 106) u127 127),Z1931,Z1931⟩,⟨(R u126 Z2813 126),(R Z6733 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z293,Z4478,(R Z7535 u82 82),Z293⟩,⟨(R Z1229 u84 84),(R (R (R Z5430 u63 63) u93 93) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2125 121),(R Z5886 u75 75),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3034 57),(R Z6818 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z555 12),(R (R (R Z4719 u63 63) u117 117) u127 127),(R (R Z7754 u28 28) u104 104),(R u12 Z555 12)⟩,⟨Z1574,(R Z5527 u93 93),Z1574,Z1574⟩,⟨Z2318,(R Z6192 u75 75),Z2318,Z2318⟩,⟨Z3443,(R (R Z6907 u28 28) u75 75),Z3443,Z3443⟩⟩,⟨⟨(R u12 Z764 12),(R Z5016 u106 106),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R Z1759 u106 106),(R (R Z5646 u63 63) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u121 Z2535 121),Z6468,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3735,(R Z7134 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4201,(R Z7413 u28 28),(R u65 Z29 65)⟩,⟨Z1118,(R Z5268 u106 106),Z1118,Z1118⟩,⟨(R Z1972 u104 104),(R (R Z5781 u106 106) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2874 u117 117),(R (R Z6751 u68 68) u75 75),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z328 71),Z4542,Z7584,(R u71 Z328 71)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z5456 u109 109),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2208,(R Z5980 u68 68),Z2208,Z2208⟩,⟨(R u62 Z3191 62),(R (R Z6840 u28 28) u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z623,(R Z4933 u117 117),(R Z7823 u104 104),Z623⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5551 u93 93) u109 109),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2396 u106 106) u109 109),Z6252,(R (R Z2396 u106 106) u109 109),(R (R Z2396 u106 106) u109 109)⟩,⟨Z3522,Z6940,Z3522,Z3522⟩⟩,⟨⟨Z804,(R (R Z5041 u63 63) u127 127),Z804,Z804⟩,⟨Z1796,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1796,Z1796⟩,⟨Z2625,Z6532,Z2625,Z2625⟩,⟨Z3782,(R Z7198 u75 75),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4250 u63 63) u127 127),Z7464,(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),(R Z5289 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),(R Z5814 u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2922 116),(R (R Z6774 u68 68) u104 104),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4595,(R Z7633 u28 28),(R u7 Z344 7)⟩,⟨Z1374,(R (R Z5480 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2244,Z6044,Z2244,Z2244⟩,⟨Z3318,(R Z6862 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z680,(R (R Z4969 u93 93) u106 106),Z680,Z680⟩,⟨(R u1 Z1668 1),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2452 u127 127),Z6324,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3616,Z7003,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z856 65),(R Z5212 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1825,(R (R Z5709 u106 106) u109 109),Z1825,Z1825⟩,⟨Z2659,(R Z6612 u104 104),Z2659,Z2659⟩,⟨Z3830,(R Z7237 u75 75),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4366 u63 63) u127 127),(R Z7503 u82 82),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1193 20),(R (R Z5308 u117 117) u124 124),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2048,(R (R Z5846 u63 63) u127 127),Z2048,Z2048⟩,⟨(R u121 Z2958 121),(R (R Z6798 u68 68) u82 82),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4666 u124 124),(R Z7707 u104 104),(R u12 Z444 12)⟩,⟨Z1461,(R Z5506 u124 124),Z1461,Z1461⟩,⟨(R u12 Z2260 12),Z6120,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3378,Z6888,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4990 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1720,(R Z5612 u106 106),Z1720,Z1720⟩,⟨Z2493,(R Z6400 u82 82),Z2493,Z2493⟩,⟨Z3672,(R Z7068 u82 82),Z3672,Z3672⟩⟩,⟨⟨Z969,(R Z5230 u93 93),Z969,Z969⟩,⟨Z1879,(R Z5741 u124 124),Z1879,Z1879⟩,⟨Z2740,Z6708,Z2740,Z2740⟩,⟨Z3874,(R Z7271 u75 75),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4098,Z7332,(R u1 Z17 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5254 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1936,(R (R (R Z5766 u106 106) u109 109) u124 124),Z1936,Z1936⟩,⟨(R Z2821 u117 117),(R (R Z6738 u28 28) u68 68),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z297,(R Z4500 u117 117),(R (R Z7547 u82 82) u104 104),Z297⟩,⟨(R Z1233 u84 84),(R Z5435 u109 109),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2159,Z5906,Z2159,Z2159⟩,⟨(R (R Z3069 u124 124) u127 127),(R (R Z6824 u68 68) u104 104),(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z564 12),(R (R (R Z4729 u63 63) u124 124) u127 127),(R Z7763 u28 28),(R u12 Z564 12)⟩,⟨(R Z1600 u93 93),(R Z5536 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 Z2354 62),(R Z6208 u75 75),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3456,(R Z6918 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z774,(R (R (R Z5020 u63 63) u106 106) u127 127),Z774,Z774⟩,⟨(R Z1763 u106 106),(R (R (R Z5652 u63 63) u124 124) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 Z2548 121),Z6484,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3753,Z7162,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4210,Z7430,(R u65 Z33 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5272 u106 106),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R Z1976 u104 104),(R (R Z5786 u106 106) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2878,(R (R Z6757 u68 68) u75 75),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z332 71),(R Z4554 u106 106),(R Z7591 u28 28),(R u71 Z332 71)⟩,⟨Z1353,(R (R Z5463 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2220,(R Z5996 u68 68),Z2220,Z2220⟩,⟨(R u126 Z3195 126),(R (R Z6844 u28 28) u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4953,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1640,(R (R Z5561 u93 93) u109 109),Z1640,Z1640⟩,⟨Z2405,Z6268,Z2405,Z2405⟩,⟨Z3531,(R Z6955 u82 82),Z3531,Z3531⟩⟩,⟨⟨(R Z809 u76 76),(R Z5049 u124 124),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1805,(R (R Z5679 u63 63) u127 127),Z1805,Z1805⟩,⟨(R Z2635 u52 52),(R Z6548 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3787,(R (R Z7204 u75 75) u82 82),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4326,Z7471,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1165 71),Z5293,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),(R (R Z5819 u109 109) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2940 57),(R Z6782 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z387,(R (R Z4618 u63 63) u127 127),(R (R Z7647 u28 28) u104 104),Z387⟩,⟨Z1389,Z5488,Z1389,Z1389⟩,⟨Z2248,Z6060,Z2248,Z2248⟩,⟨Z3322,(R Z6868 u68 68),Z3322,Z3322⟩⟩,⟨⟨Z689,(R (R Z4975 u93 93) u117 117),Z689,Z689⟩,⟨(R u1 Z1675 1),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2459,Z6340,Z2459,Z2459⟩,⟨Z3633,(R Z7038 u75 75),Z3633,Z3633⟩⟩,⟨⟨(R u20 Z880 20),Z5217,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1833,(R (R Z5715 u106 106) u124 124),Z1833,Z1833⟩,⟨(R u116 Z2698 116),Z6632,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3839,(R (R Z7248 u28 28) u75 75),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4396 u93 93),(R Z7513 u82 82),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z1199 20),(R (R (R Z5312 u63 63) u124 124) u127 127),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2053,(R Z5857 u117 117),Z2053,Z2053⟩,⟨(R u121 Z2962 121),(R (R Z6802 u68 68) u82 82),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4686 u124 124),Z7719,(R u90 Z483 90)⟩,⟨Z1472,(R Z5510 u93 93),Z1472,Z1472⟩,⟨(R (R Z2290 u76 76) u106 106),Z6136,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3385,Z6892,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),(R Z4998 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,Z5618,Z1729,Z1729⟩,⟨Z2503,Z6416,Z2503,Z2503⟩,⟨Z3691,Z7073,Z3691,Z3691⟩⟩,⟨⟨(R u20 Z982 20),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1895,(R (R Z5746 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u62 Z2774 62),(R (R Z6717 u68 68) u82 82),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3878,(R (R Z7278 u75 75) u104 104),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4108 u117 117),Z7370,(R u65 Z21 65)⟩,⟨Z1082,(R Z5258 u106 106),Z1082,Z1082⟩,⟨Z1945,(R (R Z5770 u106 106) u117 117),Z1945,Z1945⟩,⟨Z2829,(R Z6742 u68 68),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z319 71),(R Z4514 u106 106),(R Z7561 u82 82),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5443,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2189,(R Z5956 u68 68),Z2189,Z2189⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6830 u68 68),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z599,Z4922,(R Z7777 u104 104),Z599⟩,⟨(R Z1604 u127 127),(R (R Z5540 u93 93) u124 124),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2362 62),(R Z6220 u75 75),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3473,Z6923,Z3473,Z3473⟩⟩,⟨⟨Z778,(R Z5030 u109 109),Z778,Z778⟩,⟨Z1779,(R Z5659 u117 117),Z1779,Z1779⟩,⟨(R Z2582 u52 52),Z6497,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3759,(R (R Z7174 u75 75) u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4222 u109 109),(R Z7445 u28 28),(R u1 Z38 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5276 u63 63) u106 106) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),(R (R Z5794 u109 109) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6764 u68 68),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4568 u106 106),(R Z7596 u28 28),(R u7 Z336 7)⟩,⟨Z1360,(R Z5467 u106 106),Z1360,Z1360⟩,⟨Z2236,(R Z6008 u68 68),Z2236,Z2236⟩,⟨(R u126 Z3202 126),(R Z6849 u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z654,Z4959,Z654,Z654⟩,⟨Z1652,(R Z5566 u93 93),Z1652,Z1652⟩,⟨(R Z2426 u63 63),Z6284,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3579,Z6974,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1815,(R (R Z5697 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u116 Z2643 116),Z6572,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3805,(R Z7216 u75 75),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4334,(R Z7489 u82 82),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5297 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2035,(R Z5829 u109 109),Z2035,Z2035⟩,⟨(R u57 Z2945 57),(R (R Z6788 u68 68) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4640 u109 109),(R Z7689 u28 28),(R u1 Z402 1)⟩,⟨(R Z1393 u75 75),(R (R Z5493 u63 63) u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u12 Z2252 12),Z6076,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3328,(R (R Z6875 u68 68) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z699 u94 94),Z4980,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1695 65),(R Z5598 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2475 u64 64),(R Z6360 u82 82),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3645,(R (R Z7043 u28 28) u75 75),Z3645,Z3645⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z5221 u63 63) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1844 u52 52),(R Z5729 u109 109),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R u116 (R Z2716 u84 84) 116) u124 124),(R Z6656 u104 104),(R (R u116 (R Z2716 u84 84) 116) u124 124),(R (R u116 (R Z2716 u84 84) 116) u124 124)⟩,⟨Z3860,(R (R Z7253 u28 28) u75 75),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z269,(R (R (R Z4418 u63 63) u93 93) u127 127),(R Z7518 u82 82),Z269⟩,⟨Z1206,(R (R Z5421 u93 93) u106 106),Z1206,Z1206⟩,⟨(R u57 Z2086 57),(R (R Z5861 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6808 u28 28) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4692 u63 63) u127 127),(R Z7734 u28 28),(R u12 Z500 12)⟩,⟨(R u62 Z1515 62),(R Z5515 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6152 u104 104),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3422,(R Z6896 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z733 71),(R Z5004 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1735,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1735,Z1735⟩,⟨Z2507,(R Z6432 u104 104),Z2507,Z2507⟩,⟨Z3710,Z7079,Z3710,Z3710⟩⟩,⟨⟨Z1023,Z5238,Z1023,Z1023⟩,⟨(R Z1919 u109 109),(R Z5750 u124 124),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u62 Z2783 62),(R (R Z6721 u28 28) u68 68),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3947,(R Z7293 u82 82),Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4120 u63 63) u127 127),(R Z7404 u82 82),(R u65 Z25 65)⟩,⟨Z1100,(R Z5264 u117 117),Z1100,Z1100⟩,⟨Z1957,(R (R Z5775 u106 106) u117 117),Z1957,Z1957⟩,⟨(R Z2851 u63 63),(R Z6747 u68 68),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z324 71),Z4528,Z7574,(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),(R Z5450 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2200,(R (R Z5964 u68 68) u75 75),Z2200,Z2200⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6834 u68 68) u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z615,Z4926,Z7799,Z615⟩,⟨Z1614,(R (R Z5546 u93 93) u106 106),Z1614,Z1614⟩,⟨(R u62 Z2368 62),(R Z6240 u82 82),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3512,Z6934,Z3512,Z3512⟩⟩,⟨⟨Z794,(R (R (R Z5035 u63 63) u109 109) u127 127),Z794,Z794⟩,⟨Z1790,(R Z5665 u106 106),Z1790,Z1790⟩,⟨(R u116 Z2589 116),Z6512,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3775,(R Z7189 u75 75),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4234,(R Z7450 u28 28),(R u1 Z42 1)⟩,⟨(R u7 Z1143 7),(R (R Z5284 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),(R (R Z5806 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2909 116),(R Z6768 u68 68),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4587 u63 63) u106 106) u127 127),(R Z7613 u104 104),(R u7 Z340 7)⟩,⟨(R Z1365 u28 28),(R (R Z5471 u106 106) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2240 u75 75),(R Z6028 u68 68),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u126 Z3305 126),(R Z6857 u68 68),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z669,(R (R Z4965 u63 63) u127 127),Z669,Z669⟩,⟨(R Z1658 u94 94),(R (R (R Z5571 u63 63) u93 93) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6304,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3610,(R Z6993 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z849 65),(R Z5208 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1819,Z1819⟩,⟨(R u116 Z2648 116),Z6588,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3825,(R Z7224 u75 75),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z4356 u117 117),(R (R Z7496 u82 82) u104 104),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1182,(R (R Z5302 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2042,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2042,Z2042⟩,⟨(R u121 Z2954 121),(R (R Z6794 u68 68) u82 82),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4648 u63 63) u109 109) u127 127),(R Z7696 u28 28),(R u65 Z422 65)⟩,⟨Z1450,(R Z5501 u124 124),Z1450,Z1450⟩,⟨Z2256,Z6100,Z2256,Z2256⟩,⟨Z3341,(R Z6884 u75 75),Z3341,Z3341⟩⟩,⟨⟨(R Z704 u94 94),Z4985,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1704 65),(R (R Z5607 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2484,(R Z6376 u82 82),Z2484,Z2484⟩,⟨Z3658,Z7055,Z3658,Z3658⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5225 u93 93) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1858 116),Z5735,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2723,(R Z6676 u104 104),Z2723,Z2723⟩,⟨Z3864,(R Z7262 u75 75),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z288,Z4460,(R (R Z7525 u28 28) u82 82),Z288⟩,⟨Z1222,(R Z5425 u93 93),Z1222,Z1222⟩,⟨(R u57 Z2100 57),(R (R Z5869 u117 117) u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3021 57),(R (R Z6813 u68 68) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4707 u63 63) u127 127),(R (R Z7743 u28 28) u104 104),(R u12 Z548 12)⟩,⟨Z1554,(R (R Z5519 u93 93) u124 124),Z1554,Z1554⟩,⟨Z2308,(R Z6176 u75 75),Z2308,Z2308⟩,⟨Z3433,(R Z6901 u75 75),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z746 71),(R Z5010 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1750,(R (R Z5637 u63 63) u127 127),Z1750,Z1750⟩,⟨(R u57 Z2518 57),Z6452,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3716,(R Z7097 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z1044,(R Z5243 u117 117),Z1044,Z1044⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5756 u106 106),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 Z2790 62),(R (R Z6726 u68 68) u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z4064,Z7298,Z4064,Z4064⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36657 ok36657)
