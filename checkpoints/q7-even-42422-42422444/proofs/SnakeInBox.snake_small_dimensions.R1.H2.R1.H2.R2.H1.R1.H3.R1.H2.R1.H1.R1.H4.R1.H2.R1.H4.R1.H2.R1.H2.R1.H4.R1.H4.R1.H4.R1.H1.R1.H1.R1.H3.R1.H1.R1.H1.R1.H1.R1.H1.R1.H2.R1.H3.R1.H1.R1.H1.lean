import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s34063 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162439) (lf 108863999836230) (lf 155653)) (node (lf 11476967587) (lf 98967589650476) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389089) (lf 9150503900445091135552) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099008066820260036) (lf 6125012668180596998164) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1269899) (lf 3506553) (lf 1269899) (lf 1269899)) (node (lf 10994520702001000833034) (lf 15301640264) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 48933703852103) (lf 9150593986731289870426) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911023) (lf 7453340372176197894166) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422740499) (lf 810733698323546123) (lf 3422740499) (lf 3422740499)) (node (lf 11216124826914795126800) (lf 94562832269356) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843385361) (lf 828739306377019400) (lf 62127843385361) (lf 62127843385361)) (node (lf 136905775325369) (lf 999883785980477466) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 18143888187405) (lf 954868679756480523) (lf 18143888187405) (lf 18143888187405)) (node (lf 32439015923739) (lf 1026926274868150326) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558295504352788506) (lf 5682272791614206427148) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277083) (lf 909828290939273254) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335435) (lf 3490133) (lf 7453376422963449479230) (lf 1335435)) (node (lf 11611185315) (lf 105565196386356) (lf 11611185315) (lf 11611185315)) (node (lf 14161584323) (lf 9372062987713613070400) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 7969714097152671875092) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552835717) (lf 3506559) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351106279510458380) (lf 126458065109076) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13758980291) (lf 16442785800) (lf 13758980291) (lf 13758980291)) (node (lf 16175186096) (lf 8191327228716233981974) (lf 16175186096) (lf 16175186096))) (node (node (lf 10182836931262867980292) (lf 837764092583575563) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16174817457) (lf 1026915279751938092) (lf 16174817457) (lf 16174817457)) (node (lf 1744981) (lf 90169080578056) (lf 1744981) (lf 1744981)) (node (lf 1720444884026638398) (lf 909828290536620064) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 846764701413179532) (lf 954875280248963148) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 855787295844221082) (lf 1144030862041055286) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8523604059) (lf 6272613637970259607564) (lf 8523604059) (lf 8523604059)) (node (lf 3211559) (lf 122056931524646) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 8191246189211708604484) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 14630469686) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 1026940568519524424) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130857723248842) (lf 7453340371076686266388) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1302667) (lf 12482723851) (lf 1302667) (lf 1302667)) (node (lf 6936768500368374268044) (lf 131956697071716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 87968782614560) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 7453223280784909303834) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 98960878764043) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 1008905279020384308) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973270551) (lf 7305766411889671651336) (lf 5973270551) (lf 5973270551)) (node (lf 3318163) (lf 8781559994178788212768) (lf 3318163) (lf 3318163))) (node (node (lf 10671579287) (lf 1117012563684425818) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244535) (lf 864793387868880954) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018337) (lf 765688907835981836) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244337) (lf 909820588586516522) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1237127) (lf 3441009) (lf 13288210502) (lf 1237127)) (node (lf 12416508041) (lf 136351925076026) (lf 12416508041) (lf 12416508041)) (node (lf 5302198343) (lf 9150539935839179931724) (lf 5302198343) (lf 5302198343)) (node (lf 69826572574823) (lf 7305649325995941199894) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288473609) (lf 15301927012) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 918820090991411228) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 1103500669115629636) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 855785094605422618) (lf 8121147447) (lf 8121147447))) (node (node (lf 102815008792731) (lf 125351036895243) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002857885867424759956) (lf 8412697181293080428596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769429) (lf 8191264170624869285896) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326221) (lf 7453367401470543560740) (lf 3326221) (lf 3326221))) (node (node (lf 123708011454623) (lf 1144046255204073483) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200551866527) (lf 9371900854828492554298) (lf 140200551866527) (lf 140200551866527)) (node (lf 15504023779) (lf 107761535320076) (lf 15504023779) (lf 15504023779)) (node (lf 3473723) (lf 11811815472) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548899) (lf 3424585) (lf 111063023091786) (lf 548899)) (node (lf 12013854883) (lf 11543314476) (lf 12013854883) (lf 12013854883)) (node (lf 106115288670369) (lf 8412697187890150195264) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099008066820014244) (lf 7231817312605183361044) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 42334217707533) (lf 3375485) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611234467) (lf 17046683720) (lf 11611234467) (lf 11611234467)) (node (lf 44535120437257) (lf 9150621008329054142554) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773452463) (lf 7305793441184017317910) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10403094675) (lf 864776894657298443) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 7084387488397454164012) (lf 106114751783085) (lf 106114751783085)) (node (lf 696403) (lf 7453151213295266594824) (lf 696403) (lf 696403)) (node (lf 1121531563521802424) (lf 8781650062872800903194) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88521223397525) (lf 1080969471201902603) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414162721943142426) (lf 112155286896694) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245001371) (lf 6051225687487578062860) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473693) (lf 104464745218086) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597603) (lf 3424599) (lf 108864402407486) (lf 1597603)) (node (lf 125905692565667) (lf 119858847760436) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235342531) (lf 1035940071326974024) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720846502) (lf 90169885884436) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7527046280383705464964) (lf 10470088732) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 123159932829786) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504387) (lf 76973666336780) (lf 14698504387) (lf 14698504387)) (node (lf 974899) (lf 6272613645666841002010) (lf 974899) (lf 974899))) (node (node (lf 117108525670547) (lf 981879282806915083) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 1144008871808401452) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 828755799051681800) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140204243271902) (lf 7969849211738563002400) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 4228128799) (lf 1117004867103031372) (lf 4228128799) (lf 4228128799)) (node (lf 12953559227) (lf 1080983764853276726) (lf 12953559227) (lf 12953559227)) (node (lf 123710025195679) (lf 7305631306099873546252) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 882806693443436586) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 3457381) (lf 972885277557784644) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 16107044918) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377247941) (lf 1144034160575987784) (lf 125908377247941) (lf 125908377247941)) (node (lf 130857051963562) (lf 108861583835156) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1433735) (lf 589831) (lf 1433735) (lf 1433735)) (node (lf 8707709974640019669132) (lf 136354877866086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 129756131049612) (lf 1103500666968145956) (lf 129756131049612) (lf 129756131049612)) (node (lf 991349) (lf 7453232287984164061210) (lf 991349) (lf 991349))) (node (node (lf 10134634630) (lf 1026919677798285323) (lf 10134634630) (lf 10134634630)) (node (lf 1387172460461588500) (lf 918833285130944564) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 7986536471) (lf 104462731952136) (lf 7986536471) (lf 7986536471)) (node (lf 3514795) (lf 122056528871456) (lf 3514795) (lf 3514795))) (node (node (lf 14966579351) (lf 1117015861950873696) (lf 14966579351) (lf 14966579351)) (node (lf 69823350956087) (lf 8486367067296275890234) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457250336) (lf 7453277316283856453644) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391797) (lf 891813893100847152) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1188959098322862084) (lf 3359091) (lf 8781650087062056714310) (lf 1188959098322862084)) (node (lf 12416589961) (lf 116561118134336) (lf 12416589961) (lf 12416589961)) (node (lf 56630151012419) (lf 9150666036628746534988) (lf 56630151012419) (lf 56630151012419)) (node (lf 69826438291535) (lf 7305676347593705472022) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436219409) (lf 15435874315) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 1026906483658915868) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 13288513606) (lf 16040714443) (lf 16040714443)) (node (lf 974951) (lf 972878684917268506) (lf 974951) (lf 974951))) (node (node (lf 120409073885339) (lf 864793387331960843) (lf 120409073885339) (lf 120409073885339)) (node (lf 30239992635415) (lf 9150611980239078457396) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354476007636) (lf 999873890375827464) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260687) (lf 891802891542118436) (lf 3260687) (lf 3260687))) (node (node (lf 123708011454609) (lf 10469425180) (lf 123708011454609) (lf 123708011454609)) (node (lf 9371810785588751483038) (lf 9371981919621785370682) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1892579) (lf 111060070252556) (lf 1892579) (lf 1892579)) (node (lf 3244351) (lf 909831590682116158) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 1507408) (lf 1204357)) (node (lf 8338730055520019054755) (lf 123156845821996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 869299194036617376) (lf 8486511185782886891584) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61029808136231) (lf 84672327663636) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000833945388945089052676) (lf 3473789) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 125358016593996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 9150666047623862812768) (lf 1663051) (lf 1663051)) (node (lf 202317723713616) (lf 8191246163922941165590) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 12013723795) (lf 1008892087498440732) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607919) (lf 8265006130714777223212) (lf 132504104607919) (lf 132504104607919)) (node (lf 680003) (lf 82472499068936) (lf 680003) (lf 680003)) (node (lf 2007229) (lf 91270202834976) (lf 2007229) (lf 2007229))) (node (node (lf 103914386186381) (lf 116557561364552) (lf 103914386186381) (lf 103914386186381)) (node (lf 105016045559963) (lf 125351037042742) (lf 105016045559963) (lf 105016045559963)) (node (lf 120410617757850) (lf 828747003226963980) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211553) (lf 108862791794726) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 999903577189777470) (lf 1409359877)) (node (lf 15369347237) (lf 131953475846196) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 981901273039798344) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 7010528441314304147476) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385041) (lf 11543085067) (lf 385041) (lf 385041)) (node (lf 130303739125901) (lf 136354072559706) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921869) (lf 82471224475670) (lf 44535388921869) (lf 44535388921869)) (node (lf 13651122103079349665842) (lf 7305631313796454940698) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 117110136348821) (lf 1116987273641295883) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959873587) (lf 8043735273822407524396) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 855785093397463048) (lf 117112149942421) (lf 117112149942421)) (node (lf 1148553160883421374) (lf 882793493264105504) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6375596059) (lf 1026937272333533268) (lf 6375596059) (lf 6375596059)) (node (lf 12953559221) (lf 1080987063388209206) (lf 12953559221) (lf 12953559221)) (node (lf 140202699612319) (lf 828752500785184780) (lf 140202699612319) (lf 140202699612319)) (node (lf 3375405) (lf 12349423658) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221666949) (lf 3408231) (lf 122058944790596) (lf 13221666949)) (node (lf 11745419427) (lf 12482838586) (lf 11745419427) (lf 11745419427)) (node (lf 1026937276964839618) (lf 1144037459110920264) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1941677) (lf 8781559987581718446100) (lf 1941677) (lf 1941677))) (node (node (lf 1695919) (lf 14227767307) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 139654620758136) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 134703731900490) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 7305676349792728727578) (lf 2040053) (lf 2040053))) (node (node (lf 32437673615379) (lf 1144013269854748683) (lf 32437673615379) (lf 32437673615379)) (node (lf 103915996995749) (lf 1035926877187407924) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777753) (lf 7969876220142187741192) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 93469494558756) (lf 3211529) (lf 3211529))) (node (node (lf 53328528777233) (lf 1144037459983581280) (lf 53328528777233) (lf 53328528777233)) (node (lf 96111964126363120197550110) (lf 954865381221662778) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101313240) (lf 891813890684928012) (lf 15101313240) (lf 15101313240)) (node (lf 3522869) (lf 7453340386469849055280) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9731907717) (lf 3506547) (lf 118760812511306) (lf 9731907717)) (node (lf 101166211170440) (lf 126456722931776) (lf 101166211170440) (lf 101166211170440)) (node (lf 113263053914246) (lf 9150566961834990714964) (lf 113263053914246) (lf 113263053914246)) (node (lf 17114734831) (lf 855785094336987158) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805715081) (lf 16107266160) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 8265060165114212745244) (lf 16040452263) (lf 16040452263)) (node (lf 53331750412365) (lf 13556949066) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130791) (lf 107762474844186) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043492070650799079562) (lf 918836583665713163) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 1008908577555300406) (lf 12953526453) (lf 12953526453)) (node (lf 16644833497) (lf 122054918258696) (lf 16644833497) (lf 16644833497)) (node (lf 3227925) (lf 111061680865316) (lf 3227925) (lf 3227925))) (node (node (lf 8265006124671624773776) (lf 116558702215196) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356162593) (lf 981890277923422272) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859747) (lf 130851279847436) (lf 1859747) (lf 1859747)) (node (lf 3408193) (lf 12752191550) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 15973417070) (lf 1204359)) (node (lf 55528894341157) (lf 136350985551916) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033746499) (lf 8855473088855513284672) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 7231844334202947633172) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479126669) (lf 3383707) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 139651667968076) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175256455500754599946) (lf 9372026979807314968678) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507192107185) (lf 111060741341206) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7748434236364146507923) (lf 1080949679992307723) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 918828887084433452) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 7453205256490795139080) (lf 14295916691) (lf 14295916691)) (node (lf 69826438225983) (lf 96767761055776) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 720662262378037388) (lf 136348502523976) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911276699) (lf 139646433034294) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701915) (lf 7453178237092054122508) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195173) (lf 111061815083046) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 122058542137406) (lf 2483134469)) (node (lf 99517413499013) (lf 12885426230) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 1080980466318344264) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040878283) (lf 882806691967041556) (lf 16040878283) (lf 16040878283))) (node (node (lf 1187975) (lf 1105974) (lf 1187975) (lf 1187975)) (node (lf 103915728511117) (lf 131956428636256) (lf 103915728511117) (lf 103915728511117)) (node (lf 1495239061920104460) (lf 84670247731226) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007219) (lf 6272631660065350516762) (lf 2007219) (lf 2007219))) (node (node (lf 954862087519248530) (lf 837768490630152203) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550824099) (lf 9150611975841031946284) (lf 12550824099) (lf 12550824099)) (node (lf 1098995421161226388) (lf 972878683709308936) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3219847) (lf 108862389141536) (lf 3219847) (lf 3219847))) (node (node (lf 10805829787) (lf 1144030862041055243) (lf 10805829787) (lf 10805829787)) (node (lf 12685058205) (lf 1144039658134208566) (lf 12685058205) (lf 12685058205)) (node (lf 9371954918371161129118) (lf 7453232280287582666764) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3506477) (lf 107763548586026) (lf 3506477) (lf 3506477)))) (node (node (node (lf 188423) (lf 3285391) (lf 111063962566726) (lf 188423)) (node (lf 11879637157) (lf 123157785346106) (lf 11879637157) (lf 11879637157)) (node (lf 8412670172895966150788) (lf 1080990361923141704) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676941) (lf 7305604289999667413014) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 14630871130) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 85766739247132) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 999903578733396030) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 93468823470106) (lf 2023543) (lf 2023543))) (node (node (lf 85232590831888008332066826) (lf 112159514787894) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916265447573) (lf 8043699249423435006004) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288969) (lf 7969885227341442498568) (lf 6510288969) (lf 6510288969)) (node (lf 3178765) (lf 909828290805055524) (lf 3178765) (lf 3178765))) (node (node (lf 87046201075363972919820304) (lf 1144039658134208523) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 140200686117051) (lf 1116994970222919738) (lf 140200686117051) (lf 140200686117051)) (node (lf 1859683) (lf 7231979437793722482700) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 891809488611885104) (lf 3522871) (lf 3522871)))) (node (node (node (lf 221195) (lf 3408249) (lf 15972810832) (lf 221195)) (node (lf 32438747504683) (lf 13690830920) (lf 32438747504683) (lf 32438747504683)) (node (lf 1035941177349128326) (lf 9150621005030519259220) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203907735759) (lf 972878684648833046) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1204243) (lf 16644137080) (lf 1204243) (lf 1204243)) (node (lf 62126769446959) (lf 8855446047466539712540) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750395977) (lf 2007120) (lf 53331750395977) (lf 53331750395977)) (node (lf 1693419988264583256) (lf 909811792493494298) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1286173) (lf 1116994970222805003) (lf 1286173) (lf 1286173)) (node (lf 136352328261812) (lf 105557948629046) (lf 136352328261812) (lf 136352328261812)) (node (lf 50033349713947) (lf 7010429357724455305228) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293463) (lf 7453250308979743342630) (lf 3293463) (lf 3293463))) (node (node (lf 2885984291) (lf 126454307012636) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421881) (lf 1144019866924679232) (lf 106115691421881) (lf 106115691421881)) (node (lf 13134604253569890156580) (lf 7010438369321756573716) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3522881) (lf 972885284000301124) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 972886383511928902) (lf 286725)) (node (lf 12013838499) (lf 11543167020) (lf 12013838499) (lf 12013838499)) (node (lf 106115691323553) (lf 8043735284817523802176) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099008066820260004) (lf 6272586620770541846548) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1400971) (lf 3539321) (lf 1400971) (lf 1400971)) (node (lf 10994520702000933650442) (lf 15435874376) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535120453641) (lf 9150612001129799385178) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114718415) (lf 7969849206241004863510) (lf 17114718415) (lf 17114718415))) (node (node (lf 5570224147) (lf 810733704162213916) (lf 5570224147) (lf 5570224147)) (node (lf 91882494649641645491191824) (lf 981879282806997036) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 101553310987325458780586000) (lf 7453115184498247565320) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905708437720) (lf 10335420442) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1279039888305635340) (lf 981890277923356683) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414164371814629418) (lf 1035933474257109046) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12765570287405265141786) (lf 7305586270103599759372) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293467) (lf 972878685722574886) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597579) (lf 3539285) (lf 891817185193279550) (lf 1597579)) (node (lf 12148056227) (lf 12080185396) (lf 12148056227) (lf 12148056227)) (node (lf 15235326147) (lf 954875276826345544) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 87970862596116) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552966797) (lf 3539327) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351104630041640972) (lf 131955623329876) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698520779) (lf 1103466580496564236) (lf 14698520779) (lf 14698520779)) (node (lf 16175169712) (lf 118757322850326) (lf 16175169712) (lf 16175169712))) (node (node (lf 10182981046450943836164) (lf 864785690750451723) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16174686353) (lf 1035922479140896812) (lf 16174686353) (lf 16174686353)) (node (lf 48933972254741) (lf 828753600028393480) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310388927) (lf 972878685319921696) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1302559) (lf 1026932874287022156) (lf 1302559) (lf 1302559)) (node (lf 855787295844155546) (lf 1008926169741606966) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8523604047) (lf 828750301761896460) (lf 8523604047) (lf 8523604047)) (node (lf 3227943) (lf 7305703380186586021930) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3375461) (lf 108864805060676) (lf 10000343173)) (node (lf 1368103) (lf 15033172022) (lf 1368103) (lf 1368103)) (node (lf 117111747289283) (lf 1035947767908483144) (lf 117111747289283) (lf 117111747289283)) (node (lf 130857723248810) (lf 104463537258516) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1433739) (lf 12483387450) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488486564) (lf 136354743648356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 10738376736) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859763) (lf 90170288537626) (lf 1859763) (lf 1859763))) (node (node (lf 10256632915856606773254) (lf 98965375221812) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387172460461703204) (lf 8043618184630142189620) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6376022039) (lf 7453340364479616499720) (lf 6376022039) (lf 6376022039)) (node (lf 3416479) (lf 999887084515360800) (lf 3416479) (lf 3416479))) (node (node (lf 12819095707) (lf 1144034161448697946) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244527) (lf 7822284280641524072506) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332689952801) (lf 93467883945996) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260721) (lf 111062083518506) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1368199) (lf 3457393) (lf 8191327255104513048646) (lf 1368199)) (node (lf 12416589989) (lf 139650460008506) (lf 12416589989) (lf 12416589989)) (node (lf 56630151028807) (lf 9150593979034708475980) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129856897103) (lf 7453223278585886048278) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5435957257) (lf 15301640203) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 954848888547246108) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 16443277380) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 882806692369694746) (lf 8523800679) (lf 8523800679))) (node (node (lf 120407194837147) (lf 131948911968267) (lf 120407194837147) (lf 120407194837147)) (node (lf 9002839869819446395028) (lf 8486484157588052852788) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426865737) (lf 111059801817096) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 882795692287361060) (lf 3162383) (lf 3162383))) (node (node (lf 106113677893777) (lf 1144050654123114616) (lf 106113677893777) (lf 106113677893777)) (node (lf 864796144299262110) (lf 9371954898024021098554) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1876195) (lf 7453376395475658784780) (lf 1876195) (lf 1876195)) (node (lf 3506491) (lf 118759067680816) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490121) (lf 999910180299456586) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 112161729380396) (lf 15235080355) (lf 15235080355)) (node (lf 869299194305118384) (lf 8855419045659984740416) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 7305604288900155785236) (lf 1892455) (lf 1892455))) (node (node (lf 42334217674757) (lf 3391869) (lf 42334217674757) (lf 42334217674757)) (node (lf 12550774955) (lf 116561923440716) (lf 12550774955) (lf 12550774955)) (node (lf 48933166948361) (lf 9150666044325327929434) (lf 48933166948361) (lf 48933166948361)) (node (lf 9372026984762097385646) (lf 882787995705966614) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12013707411) (lf 918820090991050763) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849709) (lf 9371783753541599313964) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107603027) (lf 81372987424776) (lf 6107603027) (lf 6107603027)) (node (lf 136905573990584) (lf 7453223284083444187168) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 88521223397517) (lf 1144019866924613643) (lf 88521223397517) (lf 88521223397517)) (node (lf 11584834533905444192282) (lf 116553870278710) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122060489244874) (lf 6125012663782550487052) (lf 122060489244874) (lf 122060489244874)) (node (lf 3490077) (lf 107763280150566) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 909831583702794302) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 123157382692916) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 1080976068271767624) (lf 14161633475) (lf 14161633475)) (node (lf 1071983720075411622) (lf 6272640663966070390804) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7527046286980976582794) (lf 10469212171) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915460059301) (lf 125358956118106) (lf 103915460059301) (lf 103915460059301)) (node (lf 8043708269824413548682) (lf 1103475377126588436) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811091) (lf 6493974574551758274586) (lf 811091) (lf 811091))) (node (node (lf 117110136283283) (lf 1008900883591462956) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421747) (lf 7822338316140471222316) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486509076) (lf 7453250292487068925960) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 140204243271870) (lf 8191210140623480274976) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6375612447) (lf 981901273039798283) (lf 6375612447) (lf 6375612447)) (node (lf 12685107381) (lf 1117012562409111606) (lf 12685107381) (lf 12685107381)) (node (lf 140202833862863) (lf 7453205258689818394636) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244331) (lf 891813892698193962) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074117765) (lf 3506533) (lf 999906875724660804) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 16643981366) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747289221) (lf 1026943867054456904) (lf 117111747289221) (lf 117111747289221)) (node (lf 1974509) (lf 909808493958610964) (lf 1974509) (lf 1974509))) (node (node (lf 1695879) (lf 1105992) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488437388) (lf 139653412798566) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062962225558880396) (lf 909820591069544490) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958565) (lf 6494019610548032061466) (lf 958565) (lf 958565))) (node (node (lf 10604437638) (lf 1080962874132037643) (lf 10604437638) (lf 10604437638)) (node (lf 103916265447603) (lf 954862082686779444) (lf 103916265447603) (lf 103916265447603)) (node (lf 12618104422856315781190) (lf 7305793433487435923464) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3547567) (lf 7453232293481722200100) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 1117015860944044043) (lf 14966841503) (lf 14966841503)) (node (lf 69823216705591) (lf 8855301948771138011194) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738332016672) (lf 96766418878476) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3424565) (lf 909828291610361904) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205138888510980100) (lf 3391859) (lf 130855172161606) (lf 9740205138888510980100)) (node (lf 828759099600830600) (lf 119859653066816) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6912860231) (lf 8412697198885266473044) (lf 6912860231) (lf 6912860231)) (node (lf 13503584177088541343790) (lf 7453250300183650320406) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 9731940489) (lf 15436177510) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 1035913683047874588) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 111058526797898) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 12349292570) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073901723) (lf 102263641669690) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638307581975) (lf 9371981916323250487348) (lf 34638307581975) (lf 34638307581975)) (node (lf 15034163412) (lf 9127460872) (lf 15034163412) (lf 15034163412)) (node (lf 3293455) (lf 108862657576996) (lf 3293455) (lf 3293455))) (node (node (lf 864779649745649808) (lf 102265050841116) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1144019871287591070) (lf 9372062984415078187066) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15504007363) (lf 999876089399083020) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 104465953325118) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 999917876880851032) (lf 1335429)) (node (lf 1351717) (lf 125355869110316) (lf 1351717) (lf 1351717)) (node (lf 869298094524989600) (lf 9371954901322555981888) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 13208400242012121219142) (lf 6272613642368306118676) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 126457528238156) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 9150621013826612281444) (lf 50033081294923) (lf 50033081294923)) (node (lf 202317723713584) (lf 108861718052886) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14161207443) (lf 1008892084880637963) (lf 14161207443) (lf 14161207443)) (node (lf 12953460909) (lf 8855301941074556616748) (lf 12953460909) (lf 12953460909)) (node (lf 6107586627) (lf 828747002958528520) (lf 6107586627) (lf 6107586627)) (node (lf 1941693) (lf 7453250305681208459296) (lf 1941693) (lf 1941693))) (node (node (lf 88521223348365) (lf 123154362794056) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916399648939) (lf 126450682888246) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 7010456379322219577356) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 909818389563260966) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 12751339582) (lf 2483101701)) (node (lf 12148056197) (lf 136351522422836) (lf 12148056197) (lf 12148056197)) (node (lf 46734412128323) (lf 1008922871206674504) (lf 46734412128323) (lf 46734412128323)) (node (lf 16040960203) (lf 7453250299084138692628) (lf 16040960203) (lf 16040960203))) (node (node (lf 647199) (lf 11543863340) (lf 647199) (lf 647199)) (node (lf 103915728511141) (lf 139652607492186) (lf 103915728511141) (lf 103915728511141)) (node (lf 42336231399437) (lf 765696606900404250) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 7453205266386399789082) (lf 2023669) (lf 2023669))) (node (node (lf 117110136283269) (lf 1116987274916986924) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 9371900847131911159852) (lf 12550840499) (lf 12550840499)) (node (lf 119311307415701) (lf 882806691161735176) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162371) (lf 107762877497376) (lf 3162371) (lf 3162371))) (node (node (lf 4228112407) (lf 1026937269984591883) (lf 4228112407) (lf 4228112407)) (node (lf 12953559213) (lf 1144037459110920246) (lf 12953559213) (lf 12953559213)) (node (lf 1144037465621479630) (lf 7010501415318493364236) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3391789) (lf 7453340383171314171946) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 3424615) (lf 130855037943876) (lf 13221798021)) (node (lf 15503515811) (lf 112162668904506) (lf 15503515811) (lf 15503515811)) (node (lf 954875284410613892) (lf 1035953265466703944) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175177957) (lf 9932767252) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600842271574581133446) (lf 14228217940) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 774704902646890524) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 118759604789336) (lf 5436465223) (lf 5436465223)) (node (lf 2007269) (lf 7453250302382673575962) (lf 2007269) (lf 2007269))) (node (node (lf 50031738740763) (lf 102258474139659) (lf 50031738740763) (lf 50031738740763)) (node (lf 103915996995733) (lf 1080962874132201524) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510288981) (lf 107761266884616) (lf 6510288981) (lf 6510288981)) (node (lf 3227913) (lf 7010555471708161441828) (lf 3227913) (lf 3227913))) (node (node (lf 53330676293661) (lf 1080989262411497483) (lf 53330676293661) (lf 53330676293661)) (node (lf 96114251527134608856825886) (lf 1026922976333332538) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101313184) (lf 909828289194442764) (lf 15101313184) (lf 15101313184)) (node (lf 3359031) (lf 104465416306736) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79174032212100) (lf 3539315) (lf 999917870841004112) (lf 79174032212100)) (node (lf 101166882275464) (lf 131954281152576) (lf 101166882275464) (lf 101166882275464)) (node (lf 1035941177349128326) (lf 9150593983432754987092) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194319) (lf 882806692101259286) (lf 16175194319) (lf 16175194319))) (node (node (lf 11879456905) (lf 16643981319) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 8412634117704157593628) (lf 16040583343) (lf 16040583343)) (node (lf 62127843434573) (lf 16443326538) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114783975) (lf 7453376403172240179226) (lf 17114783975) (lf 17114783975))) (node (node (lf 8043618172539944263818) (lf 954865381221548043) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 136902151184565) (lf 1026922976333217846) (lf 136902151184565) (lf 136902151184565)) (node (lf 136354476007636) (lf 5534689831825006821388) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162391) (lf 8781559996377811468324) (lf 3162391) (lf 3162391))) (node (node (lf 1008911880453079184) (lf 119857237147676) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 175926223028272) (lf 1026926274868215872) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 5682272796012252938260) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 891820490707484740) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 7453367415764194721854) (lf 1335431)) (node (lf 10773132750418740527108) (lf 139649520484396) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97322144410151951708749891) (lf 9150620994035402981440) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407143526567) (lf 7305631310497920057364) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552868493) (lf 3408255) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 119860995244116) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410416455883) (lf 909801899371872264) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175186156) (lf 8781559988681230073878) (lf 16175186156) (lf 16175186156))) (node (node (lf 1220629) (lf 1116978477548142603) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 954857684640268332) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569923) (lf 87970057289736) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640414) (lf 855785095008075808) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 846764701413228692) (lf 136347495497739) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 105015911211163) (lf 954875276826345526) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338127) (lf 693631313797922828) (lf 6510338127) (lf 6510338127)) (node (lf 3227941) (lf 11140726822) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 130854635290686) (lf 4630618117)) (node (lf 125906229502117) (lf 589878) (lf 125906229502117) (lf 125906229502117)) (node (lf 55530505183301) (lf 1117009263874179144) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040878251) (lf 891813891221798932) (lf 16040878251) (lf 16040878251))) (node (node (lf 1302673) (lf 442379) (lf 1302673) (lf 1302673)) (node (lf 130304007577741) (lf 136354475212896) (lf 130304007577741) (lf 130304007577741)) (node (lf 1495237412451287052) (lf 16442933274) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023651) (lf 6493992588950267789338) (lf 2023651) (lf 2023651))) (node (node (lf 954862087049461892) (lf 864790088797028363) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12550824083) (lf 9372062976718496792620) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070629994644) (lf 999900281473581064) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3227907) (lf 909815091028377632) (lf 3227907) (lf 3227907))) (node (node (lf 10805829783) (lf 1008926169741606923) (lf 10805829783) (lf 10805829783)) (node (lf 12684992669) (lf 1080990361923141686) (lf 12684992669) (lf 12684992669)) (node (lf 1144037465621381278) (lf 91268860657676) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3522861) (lf 7453376411968333201450) (lf 3522861) (lf 3522861)))) (node (node (node (lf 319495) (lf 3309935) (lf 8781560015069509140550) (lf 319495)) (node (lf 12416508069) (lf 125356808634426) (lf 12416508069) (lf 12416508069)) (node (lf 1026937276964839556) (lf 1117019159478976584) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906676909) (lf 7453178242589612261398) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 15033491552) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 837755297430192156) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 12751642686) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 7453277323980437848090) (lf 8523817079) (lf 8523817079))) (node (node (lf 85232590957989897477251082) (lf 116557561364534) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 101716973625493) (lf 8043735278220454035508) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120967257) (lf 8191246156226359771144) (lf 8120967257) (lf 8120967257)) (node (lf 3195149) (lf 7453340379872779288612) (lf 3195149) (lf 3195149))) (node (node (lf 10625756967207516225552) (lf 1117019160754192486) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 140200686117039) (lf 1144016568389795898) (lf 140200686117039) (lf 140200686117039)) (node (lf 6913040483) (lf 7453340366678639755276) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 108863462883376) (lf 3359035) (lf 3359035)))) (node (node (node (lf 352267) (lf 3424633) (lf 122060286967896) (lf 352267)) (node (lf 32438613270563) (lf 14227767368) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535120453701) (lf 9371981933915436531796) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203907735727) (lf 999900282413105174) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1543675923) (lf 17046757502) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 8043591158634331406380) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 130849736343632) (lf 62127843418185) (lf 62127843418185)) (node (lf 206716307161204) (lf 8191264180520473935898) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 18143888236565) (lf 1144016568389681163) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 954868679756480566) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275530) (lf 7305577262904345001996) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162395) (lf 7453277330577507614758) (lf 3162395) (lf 3162395))) (node (node (lf 2886000675) (lf 131951865233436) (lf 2886000675) (lf 2886000675)) (node (lf 106115691421873) (lf 7822338327135587500096) (lf 106115691421873) (lf 106115691421873)) (node (lf 1603345245796859940) (lf 7453160227091591118868) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3547567) (lf 999906881764573252) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 999907981276201030) (lf 548869)) (node (lf 15235063971) (lf 102266124582956) (lf 15235063971) (lf 15235063971)) (node (lf 106115557171377) (lf 9150539929242110165056) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099004218327990436) (lf 6493947549655459119124) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1663115) (lf 3187075) (lf 1663115) (lf 1663115)) (node (lf 11745468587) (lf 16107044936) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964745) (lf 9371972930014716657754) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718383) (lf 8191210135125922136086) (lf 17114718383) (lf 17114718383))) (node (node (lf 5570256915) (lf 85771235541020) (lf 5570256915) (lf 5570256915)) (node (lf 11216124835161333678096) (lf 1008900880973873196) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901350691461298487312) (lf 76974940848136) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 136905708437688) (lf 118757591285786) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1279038238836817932) (lf 1008911876090232843) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1414164371814629402) (lf 1116998268757737526) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245066955) (lf 7453160222693544607756) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375389) (lf 12349390886) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3359063) (lf 7969885257028256448574) (lf 1335443)) (node (lf 15369281699) (lf 112162266251316) (lf 15369281699) (lf 15369281699)) (node (lf 13624729795) (lf 981896874993221704) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 6272631656766815633428) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 6346382602072256233604) (lf 1105931) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351106279510409228) (lf 136353669906516) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13893198019) (lf 720652914045222924) (lf 13893198019) (lf 13893198019)) (node (lf 974947) (lf 6051252716781923729434) (lf 974947) (lf 974947))) (node (node (lf 10182981059645553156100) (lf 918828887084204043) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 132504104607889) (lf 1080958476085690412) (lf 132504104607889) (lf 132504104607889)) (node (lf 12544308436063486623812) (lf 7453232278088559411208) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 140204310257855) (lf 12349341728) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214846491) (lf 1026932871938015243) (lf 2214846491) (lf 2214846491)) (node (lf 846779546229620890) (lf 1026940568519524406) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025195727) (lf 7010483400919983849484) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309863) (lf 7453277332776530870314) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3391845) (lf 909834882237677636) (lf 11074084997)) (node (lf 56628540137507) (lf 15301640246) (lf 56628540137507) (lf 56628540137507)) (node (lf 125907840311491) (lf 1080983764853276744) (lf 125907840311491) (lf 125907840311491)) (node (lf 130857723052202) (lf 107762072190996) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1695883) (lf 12886007872) (lf 1695883) (lf 1695883)) (node (lf 8707655931444491223180) (lf 139653278580836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129756131049668) (lf 134702523777060) (lf 129756131049668) (lf 129756131049668)) (node (lf 1728691) (lf 6272640667264605274138) (lf 1728691) (lf 1728691))) (node (node (lf 86871553228934) (lf 918833285130780683) (lf 86871553228934) (lf 86871553228934)) (node (lf 1387172460461703188) (lf 864790089333997620) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 5570617367) (lf 855758701360300040) (lf 5570617367) (lf 5570617367)) (node (lf 3449251) (lf 10738073632) (lf 3449251) (lf 3449251))) (node (node (lf 14966579355) (lf 1026943867054456843) (lf 14966579355) (lf 14966579355)) (node (lf 69823350956091) (lf 8265006138411358617658) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457315920) (lf 8781415867995595816972) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309873) (lf 11409162282) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1630343) (lf 3482023) (lf 118760544075846) (lf 1630343)) (node (lf 11879620745) (lf 12885491776) (lf 11879620745) (lf 11879620745)) (node (lf 6912811079) (lf 9371954907919625748556) (lf 6912811079) (lf 6912811079)) (node (lf 69826572574799) (lf 90170020102166) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288604689) (lf 15301959780) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 981870486714122268) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 108859503542342) (lf 13893198023) (lf 13893198023)) (node (lf 1040503) (lf 909828290133966874) (lf 1040503) (lf 1040503))) (node (node (lf 102814874558611) (lf 136347495350283) (lf 102814874558611) (lf 102814874558611)) (node (lf 9002857884217955877012) (lf 8855419039062914973748) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769417) (lf 8781559980984648679432) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 107763145932836) (lf 3211535) (lf 3211535))) (node (node (lf 123705863938193) (lf 94568469331996) (lf 123705863938193) (lf 123705863938193)) (node (lf 1144019871287689390) (lf 9150611983537613340730) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 15369789635) (lf 891789697402585100) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 882809992917844030) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 13557497930) (lf 1106053)) (node (lf 12013887651) (lf 116559775957036) (lf 12013887651) (lf 12013887651)) (node (lf 869299194305118368) (lf 9150566950839874437184) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61029808365607) (lf 7453178241490100633620) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 42334217805837) (lf 3416479) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550791339) (lf 119860458373196) (lf 12550791339) (lf 12550791339)) (node (lf 48933703852041) (lf 9371972933313251541088) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974385) (lf 107762206408726) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 954848888546885643) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 864785691287486508) (lf 12953460911) (lf 12953460911)) (node (lf 5704933443) (lf 7453160220494521352200) (lf 5704933443) (lf 5704933443)) (node (lf 3113076) (lf 90170691190816) (lf 3113076) (lf 3113076))) (node (node (lf 103914654638235) (lf 112159246352456) (lf 103914654638235) (lf 103914654638235)) (node (lf 105016045559987) (lf 119852807815222) (lf 105016045559987) (lf 105016045559987)) (node (lf 122060489244826) (lf 6272586616372495335436) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522845) (lf 891803991053746214) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3359067) (lf 111063425695806) (lf 1089541)) (node (lf 12148121765) (lf 125356405981236) (lf 12148121765) (lf 12148121765)) (node (lf 15235375299) (lf 1117004865827602504) (lf 15235375299) (lf 15235375299)) (node (lf 1108012517094375590) (lf 7453232284685629177876) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7527046286980775231620) (lf 10470121500) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 126458467762266) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1103492969312894996) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 7010483408616565243930) (lf 811059) (lf 811059))) (node (node (lf 99516339626117) (lf 1008900880973791243) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959857203) (lf 8265060173910305767468) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530437) (lf 7453277314084833198088) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204243140798) (lf 104464342564896) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2080595991) (lf 1008922873824018516) (lf 2080595991) (lf 2080595991)) (node (lf 12685107373) (lf 1026943867054456886) (lf 12685107373) (lf 12685107373)) (node (lf 140202833862815) (lf 720652911562194956) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260715) (lf 909828291207708714) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221601413) (lf 3539301) (lf 13153992772) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 17046683702) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840311429) (lf 1035951066443415624) (lf 125907840311429) (lf 125907840311429)) (node (lf 1941733) (lf 8191264177221939052564) (lf 1941733) (lf 1941733))) (node (node (lf 1433759) (lf 13691314252) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 136355548954736) (lf 3288719403) (lf 3288719403)) (node (lf 129756131000460) (lf 909823889604427824) (lf 129756131000460) (lf 129756131000460)) (node (lf 958549) (lf 828755800259641370) (lf 958549) (lf 958549))) (node (node (lf 1269787) (lf 1116991671687872523) (lf 1269787) (lf 1269787)) (node (lf 101716973740197) (lf 981883680853655604) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856315781142) (lf 7453367386077380771848) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3383707) (lf 828755800930730020) (lf 3383707) (lf 3383707))) (node (node (lf 1318945) (lf 1117015862219309152) (lf 1318945) (lf 1318945)) (node (lf 69823216705567) (lf 9150449853951027707962) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401054597152) (lf 855785093665898508) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473717) (lf 12349472816) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9740205138888510980100) (lf 3424627) (lf 999910174259544138) (lf 9740205138888510980100)) (node (lf 101166882275492) (lf 123158187999296) (lf 101166882275492) (lf 101166882275492)) (node (lf 98531217785703672605851654) (lf 8486484175180238897236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503584176538181550126) (lf 7305703369191469744150) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10805715085) (lf 16107233392) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 1080949679992668188) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 134703731048522) (lf 16040714439) (lf 16040714439)) (node (lf 974903) (lf 7453340374375221149722) (lf 974903) (lf 974903))) (node (node (lf 120409073868947) (lf 102259413696523) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437512784544503578662) (lf 102259413696566) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354476007636) (lf 8191327221019652587528) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326223) (lf 909817290051633188) (lf 3326223) (lf 3326223))) (node (node (lf 1008894837821505680) (lf 105563585773596) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1144019321196232862) (lf 918839882200711232) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15504007331) (lf 9395896332) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 972881985465417790) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 14497022040) (lf 1597573)) (node (lf 55528894275619) (lf 126455380754476) (lf 55528894275619) (lf 55528894275619)) (node (lf 1597507) (lf 9150611986836148224064) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219110) (lf 828750302298767380) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 112709673787525) (lf 3539325) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131685) (lf 131955086458956) (lf 26941055131685) (lf 26941055131685)) (node (lf 50032947060803) (lf 9150666049822886068324) (lf 50032947060803) (lf 50032947060803)) (node (lf 1657386792661942320) (lf 909809593470238742) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12013756563) (lf 1026906483658555403) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 9150449846254446313516) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 7453178234893030866952) (lf 14698586323) (lf 14698586323)) (node (lf 16376496316) (lf 7453277327278972731424) (lf 16376496316) (lf 16376496316))) (node (node (lf 103914654638221) (lf 125353386082376) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399583387) (lf 131948912115766) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510338139) (lf 7231817308207136849932) (lf 6510338139) (lf 6510338139)) (node (lf 3277089) (lf 7969903258232626429990) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 8191327250706466537534) (lf 4630585349)) (node (lf 15369412773) (lf 139650057355316) (lf 15369412773) (lf 15369412773)) (node (lf 55530505150531) (lf 1026937269984591944) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040960171) (lf 7010555462912068419604) (lf 16040960171) (lf 16040960171))) (node (node (lf 81605370723245044590002182) (lf 12080701492) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 125359358771296) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 1103475377529241626) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007267) (lf 720660608143589402) (lf 2007267) (lf 2007267))) (node (node (lf 810733704834072708) (lf 1144008871808172043) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12148170915) (lf 9150566939844758159404) (lf 12148170915) (lf 12148170915)) (node (lf 1098997070630109380) (lf 891813890416492552) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3187075) (lf 7453376406470775062560) (lf 3187075) (lf 3187075))) (node (node (lf 6375596055) (lf 1117009263874179083) (lf 6375596055) (lf 6375596055)) (node (lf 12953559197) (lf 1035953265466703926) (lf 12953559197) (lf 12953559197)) (node (lf 1008928926708908190) (lf 7453223273088327909388) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440941) (lf 8191210146121038413866) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1105927) (lf 3457383) (lf 909835981749305414) (lf 1105927)) (node (lf 15503581351) (lf 116560715481146) (lf 15503581351) (lf 15503581351)) (node (lf 1026932878448541828) (lf 1080989262411497544) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175177933) (lf 5903651740395191353366) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187857) (lf 14630838362) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 810733699665920028) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 909831586185822270) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 765696604417376282) (lf 2007253) (lf 2007253))) (node (node (lf 50031738707987) (lf 105557411676171) (lf 50031738707987) (lf 50031738707987)) (node (lf 99517816152213) (lf 1116991671688036404) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385289) (lf 7453376393276635529224) (lf 5973385289) (lf 5973385289)) (node (lf 3260681) (lf 7453277329477995986980) (lf 3260681) (lf 3260681))) (node (node (lf 10625612834976808796176) (lf 1117018059967332363) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691405487) (lf 1035930175722291258) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709958062240) (lf 972878683977744396) (lf 123709958062240) (lf 123709958062240)) (node (lf 3408183) (lf 107763951239216) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1138699) (lf 3252619) (lf 14496235600) (lf 1138699)) (node (lf 101166882259080) (lf 136352327729216) (lf 101166882259080) (lf 101166882259080)) (node (lf 126457193447558) (lf 8486529211176512684116) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175194287) (lf 891813891356016662) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879587985) (lf 16644104312) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 8855355975473992138780) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 122053643190352) (lf 62127843434569) (lf 62127843434569)) (node (lf 139654621749478) (lf 891797393983979546) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 8043618171440365453450) (lf 1026922976333217803) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622837) (lf 1035930175722176566) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 5682263784414951669772) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 11006509092) (lf 3227927) (lf 3227927))) (node (node (lf 1008911880453062800) (lf 123155772080156) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 175926223028256) (lf 1080969471201968192) (lf 175926223028256) (lf 175926223028256)) (node (lf 1603345245797105732) (lf 5903633724897170210836) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3473729) (lf 909834889216999492) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 7969876249829001691198) (lf 1597575)) (node (lf 10773348923200854310916) (lf 12080037940) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13356277955) (lf 9371981922920320254016) (lf 13356277955) (lf 13356277955)) (node (lf 127008828350631) (lf 7453205263087864905748) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293049477) (lf 3441023) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068262641749675245580) (lf 123159530176596) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13893214411) (lf 1103492968507588616) (lf 13893214411) (lf 13893214411)) (node (lf 132507124990128) (lf 999881586957221910) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 29139004465171) (lf 1116978478823964700) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030833297) (lf 981879282807144492) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 828752500516749320) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640382) (lf 882806692772347936) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 846764701413228684) (lf 136348770959432) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 102816351084699) (lf 1035940071326974006) (lf 102816351084699) (lf 102816351084699)) (node (lf 8523620447) (lf 8191048000041778364428) (lf 8523620447) (lf 8523620447)) (node (lf 3309861) (lf 8191327237512327004198) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 7453376426261984362564) (lf 2483200005)) (node (lf 125905692565637) (lf 13690830902) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042054213) (lf 1144030862041055304) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040681643) (lf 909828289731313684) (lf 16040681643) (lf 16040681643))) (node (node (lf 1433745) (lf 1138742) (lf 1433745) (lf 1433745)) (node (lf 103915460010125) (lf 139653010145376) (lf 103915460010125) (lf 103915460010125)) (node (lf 1495239061920055308) (lf 909815093511405600) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023635) (lf 828752501724708890) (lf 2023635) (lf 2023635))) (node (node (lf 7822230220957683957892) (lf 98960878764039) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 837768498751226002) (lf 98960878780468) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6376071239) (lf 12349145096) (lf 6376071239) (lf 6376071239)) (node (lf 3260675) (lf 8191264183819008819232) (lf 3260675) (lf 3260675))) (node (node (lf 12819112095) (lf 1008926172627337306) (lf 12819112095) (lf 12819112095)) (node (lf 7084401006900703232156) (lf 1144040757645852726) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1144036915530023070) (lf 6494019602851450667020) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178801) (lf 891806190077001770) (lf 3178801) (lf 3178801)))) (node (node (node (lf 581639) (lf 3375473) (lf 972886377069412422) (lf 581639)) (node (lf 11208532105) (lf 126456320278586) (lf 11208532105) (lf 11208532105)) (node (lf 1630279) (lf 1117024657037197384) (lf 1630279) (lf 1630279)) (node (lf 15906480301) (lf 693636811356061718) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 15033171979) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 864776895194464284) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 16443228222) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 8191147086930162090010) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590957989897410068490) (lf 119852807667723) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103915996881045) (lf 8412670159695316156468) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901705) (lf 108860778528776) (lf 8120901705) (lf 8120901705)) (node (lf 3244301) (lf 104464611000356) (lf 3244301) (lf 3244301))) (node (node (lf 106113677910173) (lf 1117024657037197323) (lf 106113677910173) (lf 106113677910173)) (node (lf 140200686117023) (lf 7822338323837052616762) (lf 140200686117023) (lf 140200686117023)) (node (lf 6778806339) (lf 104463000387596) (lf 6778806339) (lf 6778806339)) (node (lf 3391803) (lf 909823887121399856) (lf 3391803) (lf 3391803)))) (node (node (node (lf 614411) (lf 3449251) (lf 130856380121176) (lf 614411)) (node (lf 90067113590792198824411146) (lf 14630469704) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933166964805) (lf 9150666041026793046100) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114718439) (lf 12349259798) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812111379) (lf 17046683659) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446929) (lf 837764092583657516) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192781) (lf 16443441240) (lf 62128917192781) (lf 62128917192781)) (node (lf 1693419988264583256) (lf 111061009776666) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 18143888236557) (lf 105562176553024) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576115739) (lf 981890277923356726) (lf 34638576115739) (lf 34638576115739)) (node (lf 1558297154224275482) (lf 7453151215494289850380) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195163) (lf 96768163708966) (lf 3195163) (lf 3195163))) (node (node (lf 6644097059) (lf 136349911810076) (lf 6644097059) (lf 6644097059)) (node (lf 106115691421857) (lf 8043699256020504772672) (lf 106115691421857) (lf 106115691421857)) (node (lf 125909316706469) (lf 675621313334919188) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457347) (lf 13154844740) (lf 3457347) (lf 3457347)))))) (node (node (node (node (node (lf 286739) (lf 3408201) (lf 13289062470) (lf 286739)) (node (lf 11476983971) (lf 105564659515436) (lf 11476983971) (lf 11476983971)) (node (lf 106115557105825) (lf 9371900858127027437632) (lf 106115557105825) (lf 106115557105825)) (node (lf 9003074083391570215076) (lf 7010456383720266088468) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 102815948431523) (lf 16643981384) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933703852101) (lf 8855473103149164445786) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203773452495) (lf 104463671476246) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10134659219) (lf 837755296490422283) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 1144008871808253996) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 828743704423596040) (lf 1728595) (lf 1728595)) (node (lf 1121531563521802424) (lf 122056126218266) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1279039888305586188) (lf 1026926274868150283) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1414164371814563866) (lf 1144019866924613686) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245066907) (lf 675616915288408076) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440925) (lf 7453340380972290916390) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3408215) (lf 8191246185913173721150) (lf 1597587)) (node (lf 99517413499043) (lf 116560312827956) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161600707) (lf 1026932871938015304) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846534) (lf 7453223277486374420500) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7526974222789667537028) (lf 136348770959367) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 139652204838996) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698537163) (lf 1103475376589717516) (lf 14698537163) (lf 14698537163)) (node (lf 974931) (lf 6125039693076896153626) (lf 974931) (lf 974931))) (node (node (lf 99516339626131) (lf 954857684640038923) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855301943827497320592) (lf 1116987273641525292) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12544308436063486623764) (lf 91268592222216) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 140203773386943) (lf 7453340377673756033056) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214846487) (lf 1117004865827602443) (lf 2214846487) (lf 2214846487)) (node (lf 855786745484361882) (lf 1035947767908483126) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202833862875) (lf 7231844329804901122060) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162411) (lf 96768432144426) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3424613) (lf 111063828348996) (lf 13221568645)) (node (lf 56628540203047) (lf 15435874358) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377182403) (lf 1117012562409111624) (lf 125908377182403) (lf 125908377182403)) (node (lf 129757540335786) (lf 891794095449096212) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1302663) (lf 12885426187) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486540) (lf 131956831289446) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713499443340) (lf 909817292534661156) (lf 112713499443340) (lf 112713499443340)) (node (lf 1108019663920054450) (lf 7305658335394219212826) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 86871553228934) (lf 981883680853491723) (lf 86871553228934) (lf 86871553228934)) (node (lf 11363716796102272647188) (lf 8043645206227906461748) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6375923735) (lf 7969849198544423469064) (lf 6375923735) (lf 6375923735)) (node (lf 3482023) (lf 118757993938976) (lf 3482023) (lf 3482023))) (node (node (lf 12819095703) (lf 1080987063388209163) (lf 12819095703) (lf 12819095703)) (node (lf 35738356211759) (lf 8412580091001303466042) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401457315872) (lf 7010555458514021908492) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375413) (lf 118758665027626) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3539313) (lf 122059079008326) (lf 1122313)) (node (lf 12416491657) (lf 112163071557696) (lf 12416491657) (lf 12416491657)) (node (lf 5302181955) (lf 9150611993433217990732) (lf 5302181955) (lf 5302181955)) (node (lf 69826572574767) (lf 7453232285785140805654) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5436088337) (lf 15436144742) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 1008892084880998428) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 134703462613062) (lf 14966972619) (lf 14966972619)) (node (lf 8523800631) (lf 101165405175834) (lf 8523800631) (lf 8523800631))) (node (node (lf 120407060603027) (lf 139646432886795) (lf 120407060603027) (lf 120407060603027)) (node (lf 9002857885867424645268) (lf 9150566944242804670516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136904298930389) (lf 972852292208951304) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244303) (lf 7453376408669798318116) (lf 3244303) (lf 3244303))) (node (node (lf 123708011454621) (lf 98966515908636) (lf 123708011454621) (lf 123708011454621)) (node (lf 1144019871287689374) (lf 9371972912422530613306) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15369789603) (lf 108861046964236) (lf 15369789603) (lf 15369789603)) (node (lf 3211583) (lf 891817192172601406) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 122058139484240) (lf 1138821)) (node (lf 15235113123) (lf 119858310889516) (lf 15235113123) (lf 15235113123)) (node (lf 869299194305052832) (lf 8412724209487914467392) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 65428391780423) (lf 693635711844433940) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550758563) (lf 123158993305676) (lf 12550758563) (lf 12550758563)) (node (lf 12101460473106039095364) (lf 9371981940512506298464) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 62129856716849) (lf 891795194960723990) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403111059) (lf 981870486713761803) (lf 10403111059) (lf 10403111059)) (node (lf 16174686383) (lf 8043645201829859950636) (lf 16174686383) (lf 16174686383)) (node (lf 745555) (lf 8191029983444245594120) (lf 745555) (lf 745555)) (node (lf 2007277) (lf 7453232291282698944544) (lf 2007277) (lf 2007277))) (node (node (lf 86322065875085) (lf 116553870278667) (lf 86322065875085) (lf 86322065875085)) (node (lf 105016045559979) (lf 123151745351734) (lf 105016045559979) (lf 105016045559979)) (node (lf 122060489179290) (lf 6493947545257412608012) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178785) (lf 8191246172719034187814) (lf 3178785) (lf 3178785)))) (node (node (node (lf 872488965) (lf 3391835) (lf 972881979022901310) (lf 872488965)) (node (lf 11611185285) (lf 126455917625396) (lf 11611185285) (lf 11611185285)) (node (lf 8338874188302428700867) (lf 1144026463994478664) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720617126) (lf 6494019607249497178132) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 253969) (lf 11543830572) (lf 253969) (lf 253969)) (node (lf 103915460059277) (lf 131956025983066) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921925) (lf 81371712847892) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 7231844337501482516506) (lf 679987) (lf 679987))) (node (node (lf 117108525670533) (lf 1080958476085461003) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187603) (lf 8855355984270085161004) (lf 3557187603) (lf 3557187603)) (node (lf 119311307530389) (lf 96766150443016) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203706269886) (lf 7305793446681575456800) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 4228112411) (lf 1008922871206674443) (lf 4228112411) (lf 4228112411)) (node (lf 12685107357) (lf 1035951066443415606) (lf 12685107357) (lf 12685107357)) (node (lf 140202699612367) (lf 87970325725196) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309867) (lf 972878685991010346) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074183301) (lf 3359079) (lf 118760409858116) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 105565599039546) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182341) (lf 1117015860944044104) (lf 125908377182341) (lf 125908377182341)) (node (lf 1941709) (lf 111060607123476) (lf 1941709) (lf 1941709))) (node (node (lf 1695903) (lf 13691347020) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 139654083887216) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 111063023394890) (lf 1695823) (lf 1695823)) (node (lf 958517) (lf 7010528444612839030810) (lf 958517) (lf 958517))) (node (node (lf 50031738724379) (lf 1116991672963498036) (lf 50031738724379) (lf 50031738724379)) (node (lf 101716973740181) (lf 1026919677798449204) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104422855913029654) (lf 882780299124572168) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 3178761) (lf 7453250307880231714852) (lf 3178761) (lf 3178761))) (node (node (lf 53328528793629) (lf 1144037459110920203) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823216672815) (lf 918836583665827898) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025179297) (lf 882806691430170636) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506485) (lf 7305766433879904206896) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1188989885118226438) (lf 3473779) (lf 13556645962) (lf 1188989885118226438)) (node (lf 96768164659336) (lf 125357211287616) (lf 96768164659336) (lf 96768164659336)) (node (lf 127007486173379) (lf 8855419056655101018196) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175194343) (lf 7453277321781414592534) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456909) (lf 16107044875) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 1116978477548503068) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 1103503968053215306) (lf 16040845519) (lf 16040845519)) (node (lf 17114800375) (lf 7305793443383040573466) (lf 17114800375) (lf 17114800375))) (node (node (lf 6862900449933387776138) (lf 102263910105146) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11437512784544503578646) (lf 954865381221548086) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16644776148) (lf 118756383326216) (lf 16644776148) (lf 16644776148)) (node (lf 3195157) (lf 8191264186018032074788) (lf 3195157) (lf 3195157))) (node (node (lf 1008911880453079196) (lf 10469572636) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1581121) (lf 954868679756546112) (lf 1581121) (lf 1581121)) (node (lf 1859779) (lf 118756651761676) (lf 1859779) (lf 1859779)) (node (lf 3375425) (lf 999903583229689918) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 14899675230) (lf 1138823)) (node (lf 29140078338053) (lf 131952938975276) (lf 29140078338053) (lf 29140078338053)) (node (lf 4765294659) (lf 9371972915721065496640) (lf 4765294659) (lf 4765294659)) (node (lf 13208400238163494748198) (lf 7010483405318030360596) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 95118293082253) (lf 3359103) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 136353133035596) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175202411205714526218) (lf 9372063007504822370404) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 202317723467824) (lf 8191264178321450680342) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14161240211) (lf 1026906486276390940) (lf 14161240211) (lf 14161240211)) (node (lf 16174686381) (lf 9371810775139363586092) (lf 16174686381) (lf 16174686381)) (node (lf 14295916739) (lf 84671522357256) (lf 14295916739) (lf 14295916739)) (node (lf 2089087) (lf 792721500716531744) (lf 2089087) (lf 2089087))) (node (node (lf 103914386137229) (lf 125351037042699) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911276715) (lf 136347495497782) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034767) (lf 7305604284502109274124) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293473) (lf 8191264187117543702566) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 118760007204926) (lf 1409392645)) (node (lf 15369281669) (lf 12482723894) (lf 15369281669) (lf 15369281669)) (node (lf 55531042021443) (lf 1035944469373550664) (lf 55531042021443) (lf 55531042021443)) (node (lf 15906463915) (lf 7453277320681902964756) (lf 15906463915) (lf 15906463915))) (node (node (lf 1187979) (lf 12080734260) (lf 1187979) (lf 1187979)) (node (lf 130304007577765) (lf 126458870415456) (lf 130304007577765) (lf 130304007577765)) (node (lf 1495239061920104516) (lf 1103492969715548186) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007251) (lf 87971265249306) (lf 2007251) (lf 2007251))) (node (node (lf 954848892909928580) (lf 98959670804491) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12148170899) (lf 8855446056262632734764) (lf 12148170899) (lf 12148170899)) (node (lf 1098997070630109332) (lf 909828288926007304) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3195139) (lf 891800692518862880) (lf 3195139) (lf 3195139))) (node (node (lf 6375858207) (lf 1117009265149542484) (lf 6375858207) (lf 6375858207)) (node (lf 12685058221) (lf 1117018059967332406) (lf 12685058221) (lf 12685058221)) (node (lf 1144037465621479582) (lf 90169349013516) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3457325) (lf 104465013653546) (lf 3457325) (lf 3457325)))) (node (node (node (lf 73735) (lf 3539303) (lf 8191264204709729747014) (lf 73735)) (node (lf 1035923583015338118) (lf 119859250413626) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026937276495052932) (lf 1117018059967332424) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175177901) (lf 6272586621870053474326) (lf 16175177901) (lf 16175177901))) (node (node (lf 1140957193) (lf 14630469643) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 8043591149838238384156) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 104461457031230) (lf 7449747535) (lf 7449747535)) (node (lf 2007221) (lf 8191120065332397817882) (lf 2007221) (lf 2007221))) (node (node (lf 85231410240267290920763402) (lf 9060286518) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 103916265447589) (lf 7822338320538517733428) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120901717) (lf 891787498379329544) (lf 8120901717) (lf 8120901717)) (node (lf 3293449) (lf 96768029491236) (lf 3293449) (lf 3293449))) (node (node (lf 10625756950164884652048) (lf 1117018061242564708) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691405471) (lf 1080966172667084858) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101264032) (lf 12349177868) (lf 15101264032) (lf 15101264032)) (node (lf 3424567) (lf 7453376415266868084784) (lf 3424567) (lf 3424567)))) (node (node (node (lf 106507) (lf 3375481) (lf 14898937936) (lf 106507)) (node (lf 1400875) (lf 139650862661696) (lf 1400875) (lf 1400875)) (node (lf 126457663250566) (lf 9150611997831264501844) (lf 126457663250566) (lf 126457663250566)) (node (lf 140203907735783) (lf 909828289865531414) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 792721505079361672) (lf 16643981323) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 35737416622125) (lf 8043735265026314502172) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192783) (lf 958544) (lf 62128917192783) (lf 62128917192783)) (node (lf 2039929) (lf 108861986488346) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 1080966172666970123) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711688377) (lf 1116994970222805046) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 6272559594774731063308) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 118758262374436) (lf 3277079) (lf 3277079))) (node (node (lf 2617548835) (lf 125354795368476) (lf 2617548835) (lf 2617548835)) (node (lf 175926222913568) (lf 1116998268757803072) (lf 175926222913568) (lf 175926222913568)) (node (lf 1603345245797105700) (lf 6272568606372032331796) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3506497) (lf 107764488208452) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204363) (lf 3473749) (lf 107764890763326) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 102266661453876) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13624713411) (lf 9372026958916594040896) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941383) (lf 720657309608706068) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112710479093893) (lf 3473791) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351106279510458404) (lf 125358553464916) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 120410282221763) (lf 9127763976) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507124990128) (lf 10066984982) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 46732801187861) (lf 94561624227851) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460881) (lf 1008900880974020652) (lf 12953460881) (lf 12953460881)) (node (lf 981901281160872082) (lf 7453223270889304653832) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1720444884563509310) (lf 891813892027105312) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 846763051944411276) (lf 139647037456456) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 855787295844221098) (lf 1035944469373550646) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6376087631) (lf 84671790792716) (lf 6376087631) (lf 6376087631)) (node (lf 3162407) (lf 118758396592166) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 891820483728162884) (lf 4630683653)) (node (lf 125906229436549) (lf 14227767350) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042086981) (lf 1008926169741606984) (lf 55531042086981) (lf 55531042086981)) (node (lf 15235375275) (lf 12349243412) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695889) (lf 12483354682) (lf 1695889) (lf 1695889)) (node (lf 130303739076749) (lf 126459138850916) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 1103492970118201376) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023603) (lf 7305649328194964455450) (lf 2023603) (lf 2023603))) (node (node (lf 954862087519248516) (lf 98965106786356) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1482805) (lf 981883680853508148) (lf 1482805) (lf 1482805)) (node (lf 6376071191) (lf 1071957875511640072) (lf 6376071191) (lf 6376071191)) (node (lf 3293443) (lf 111061412429856) (lf 3293443) (lf 3293443))) (node (node (lf 14966595743) (lf 1117012562409111563) (lf 14966595743) (lf 14966595743)) (node (lf 1564735) (lf 1144050653250650166) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 7453250294686092181516) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 108863060230186) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122439) (lf 3408241) (lf 999907975236288582) (lf 1122439)) (node (lf 12416589991) (lf 131953878499386) (lf 12416589991) (lf 12416589991)) (node (lf 56629748359235) (lf 1144050653250650184) (lf 56629748359235) (lf 56629748359235)) (node (lf 1957999) (lf 7453205264187376533526) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 15033524320) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 9150449837458353291292) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 1103490773510832196) (lf 6375989319) (lf 6375989319)) (node (lf 991351) (lf 96767358402586) (lf 991351) (lf 991351))) (node (node (lf 87421711769747) (lf 119856096297014) (lf 87421711769747) (lf 87421711769747)) (node (lf 9002857885867424759972) (lf 9371900851529957670964) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287332425) (lf 909801896888844296) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293453) (lf 7305793448880598712356) (lf 3293453) (lf 3293453))) (node (node (lf 123705863954589) (lf 1117024658312331376) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200551866543) (lf 8043735281518988918842) (lf 140200551866543) (lf 140200551866543)) (node (lf 6913024067) (lf 7453367388276404027404) (lf 6913024067) (lf 6913024067)) (node (lf 3440955) (lf 111062486171696) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1155211) (lf 3473785) (lf 130856782774366) (lf 1155211)) (node (lf 10994466657705893576714) (lf 15033172040) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 40136939708425) (lf 8412724223781565628506) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 7305766419586253045782) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 17046790270) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 864785690750533676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192777) (lf 16443490398) (lf 62128917192777) (lf 62128917192777)) (node (lf 206716307144792) (lf 8781559990880253329434) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 15944730714125) (lf 918839882200645643) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 1008911876090232886) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224209946) (lf 81373255860236) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244315) (lf 891813892429758502) (lf 3244315) (lf 3244315))) (node (node (lf 11208532131) (lf 139648446742556) (lf 11208532131) (lf 11208532131)) (node (lf 106115691389105) (lf 8265060184905422045248) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307497435301) (lf 6051225691885624573972) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342661) (lf 1071964475802632260) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p34063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfda8fdc17903d547e614982fea2d745ac05a51f785aa450a406c88710190c7618e80d2a3eb03d40f651f3881207aa8f8c36b0ead47be141800702ad47b60178092a3d746843d54b1781de1a8a3b6c76d01690df61be90a496131d8c05a4aff96122c5c1e58afea28b4514125486b911a21ac35851e9883a14cc22951e780ae479a238c41d08e101be02b806ea3cf00cc034517381be0b3c3ab514d80ae458a3bcc3f106091d5e02b8757106e1e941248007000645323abc0570eae1de48b9516ba2d609323f5c8590fd5479607f81ad00f60dfc1b5815723aa45b43bf5155801602d48aa8736a3c720dc3d751e1820e46ba8efc8370f0545a68b480b4a3bb1d9405a515786fe02d48ab8156a3b70b9c34d51d9a34607528ebd1a10eb9475607f8142a3a7143c2ca857ca3a31654646427d80f609f28e1c6c92385473e1e283f2a39b226c3eec88d0fb9472e42c87aca393023c8e3c7af106e1d7a8c6c07f01de0ad48c651c58df6222e3868879111a222a3a4c74910414676367919ca3871b6c37d51c1913620be446882ea37f45b43d5487b90fa21ea8dec76b0169206e446881aa1cb0cb41a247a78f4e439417f518983f61fbe8c491428fb71fbc3ed51bb83ce103a8dcc32d06871b3c1a151b78dca167438f51b583860fb28d9c33107960e128b3c0ed22cd46c62d08b348e8303ac3a0513b8176030489d51af80c2071c0a251ad880203c40f5519d865a46728d5c27f016a45543d451a9910a1e9a8d3c3ef0609469643a87a2a3471e4c8d0c8750ea5465602d9194a33f16fc0ec519d868644641c2519b91321f6a8ccc0cf07d945be3d4916f0601465e02190bca32b00c4034475b910e1d6a89fd13f06014296358870d214a21a28c9c74d0e3d42c636490b0a323424c42151478d62451c421518fa19e17da8c6c04b0149462e03d805b03f645f48c4c27f230f1e848c2c8870f5145ae8b587a2a307079c209518180b645f28b4c763110a1d623a0c07f0082029239ac79f0f4a1cd43a0874f100a45a23b3c767016945a68b4806c900702d4236876710ea200a8bfc79f22fb07ec125517b838e45e6030814aa2ef064c0f5517581fe1da28b9c0690002050a8b8c08f05fe1d6c8b7c8870f7d1da63b480b4a2db21d43ba516b90ea1d9a3b4c7690eee050a3e2c7410f8945a6002846ca2cf01fc0c9913a8ee722143b9473980b21ce28b2c0590066037c8b1c069227b02d489e874ea2c321643c0515f85de0fb28aec1ad0285456e442879ea2b3139c2de4801910a20028abc77d22ab221c3b251538f1e075a0b9c08102e545461f682e508251ce607f80b50ec61d9439a87390f1e1df40eb859502b1453e0838144a29b050c034914b8ee622143a751498f221dbe443876ea28f226443451458f4a02d43a0876aa28707ec124514185fe44fe05a87bd227b22143b1513b8092029289cc0bb017a0fb289bc89f10c71a4c3a3c74710c543be3a6871c82ef02040bb50958db642521f3c4eb0ba10f961f380cd07c91f662b284ff21dd1d2e3a587d8a23344643ed51358412082c3635133a24a1712898c6ef0e0b1b441bb87048e931d2444050b18e9a42c2897c099099944b636e86f8a1631b6c38f47438e86222c8585103a2061f6a895c8790f9322343e4512985ea0fca893c6e908ca152a88ec0d10b75225e38685c9223a222a3a6c8970e9a2226444870ca24b443c41d51238da21c123f7c74d0fdd448641f87490fee0fd288fc6e70e3d20763f787d391321f4a3a2c81d0e8a223e447870ca23b223441d47cb8f960fd43a287f2a237225c88cc8990f8d445e1a282058e1a08143e5511583a6444e1fa91118fe2443e3a1888b0e19443636883770e0d21b643686b0a2171e1c884c87d1039441e377872aa20b20cc42087e2905b22644165103913221da381c6d10e0544063a287d706dd43fe358883110fa21b240cc54b1032209644c8824a1fb21f43e550fb864a0c4406950f98d6a42aa87bc2eb052143d632c8449098943ce32784a3098943c638d8691112e226442e50ef8df2171441ec87b10fa20f2876c6e707920db2875c6cd0aaa142429250e98022009c22942ab84020aac14850e787b20e8285bc425216d439644287bca1c70eb41d250e189d607242da50df87661c5286ec0bf019e07b286dc4811ab943660328470a1af03c4039477790b21dda86ac3ab06660d7a869c0c5019600aa868c6cb0bf6433e3868847040b21f444742038406081436350cd80ca139423850cb8dde16ca864c0f1218f06ec0f550c58d361a8c17390c389de034a860c10d0a3d42fe0df85b48e131bc438450bd81e207d602f807283df07d405d81ee8e171b4438550bb8da21bbc38350b981ea0c9a85bc08509ca12aa2dbc065083a11ca2d9c5b7019e16ca85ac70d07e6222c44687f0a16708fc115802aa15f197485750b18d921c32857c6b7215b0eec38a50ab876a1c52854c57b214f1c3441690a591322222851c2070521428636486fb0bee427e43c8845911a211284ec29f21371c343db88651121426632e8714a12f188c84450958df61c7443b90939132225a848c11702e11bf636486e10df9423e28b85190055423617d8696a1170cc41e08382a113081c1748256a10f1654287857aa10b156427c9080a1070bec14f46f98d921be2631c4fb09fe318a840c465091d) (ReplayFast.packedGroup 6 0x16c07e87ef02f634640708031016a45f4005806d099e182c20a845f08e63cd21e9c2d100f607ec1bf82830f52221c3f387bf0eca1eac43a87a3035e016c0308d091c3a03841f880b522fa1de41e984cf0c161a3433187171ca21a2c05e80cd1f960512716c2d100c234947648f0f01c206bc1bf83f1240638b4905c1070291480e0bd877d03a947e60709194a3df03b403f80a7014a07ac86b865d23ab0ecc16151cb81da01fc3f78179014e02940f5865d23930ecc38a86b50c8d45c60a5815ca1af03b403f80a7014a197480dc2bd0e293f2e07c801106fe01ec168807f05061fbc3d48179110e02943df91f880e705740398edb1ef63e9403c81af06fe0b6c0fd82830f5e20dc3c18f811b921ef47a78f1501b205f486b82991eaa099c7e54f4f80c2482a3dec07901f2041c0ab817f1c6d01ce0ae82d10f7a406c769807902963c4c07283f11f0236fc0be8f4f00e63eb27a7c02d008a3d3c14d917080e701848e48107028a02ec03951c99b7e38cc01b8f131da605f4072807922e20a6c1338f4ea0370b4403d81fb02963e0480d8d991d660a5c8cfc27f0f52221c3df8f94a03707ec168901b1ba63c8406d829702fa435a8c4c0f9020e1fbc8c3d18702fa05ec6be51879b5605fc70e501b83f6406c14b829522ff099c6da501b85a201ec1bf82830f52221c3df87ab10ea1e6c7ca8dab01b6435c0bf901b0086387286bc07b06fe0a0c3d788370ebe1fbc000808e9f2b0b447ca501b82f236ac0bf8e1d020e04d419f835b1e1600e410d4f979e4205ec71e4f9581ca0fc417f4f81808203ac03080729e9709fc3d487af110e20dc3df875f05fe023c1f791fa9ccf0a5c14a8db4829701840dd814a8fdf01ec0d7837f244e055a3decf791d921ef478783f101ca0dfc16887ef1f011df603d87950f22216444387ad0efa47ba3f7c07b04ce3d2c0fc82950f4e0a0a3dec0610376051400887bc8503472414047bd80c2435a180c3b3213105760ae830120591e967ad82671fd11dd602090bc86030c0476d8f7b1f4a39bc3b5c07906fe0b6c0fd82830f5613ce43a87751d2d0c06168859f1cce1fbc7698e6b1b7e01e40d7836b06023d3c1338fac8603036c02d81f7053600e412487a50f3e20dc442876b0ebe1ef405a8093060213cc7e047ef9d320dac0fd807b00b60b447ca8d99052e1fba7cac36b03f601ec02d82d106fe48aa733c2d11ef23b247338db900f606bc1bf80ff052e0a043d788370f06055c0be817f1e1e465c7164f938cba131274dc04103e93a5e0d7805b06d647522cfc04100be03ac039415d82ba40b2282c715076607aa23cc1ad01c21d4c43a879303ae429c843447180b611c423c874f0c1622148bf447180d200d4238901a849f480c26a85c30ec622143c7881703b60bec282415d82ba3e62125c05700d10576127807f00b60b6c2cf921706d6396c7378d0d1cd601e40d780e106fe07ec14187ab0f521ebc43a8887106e1d4c3cd87a30eca1e443df87e70f06092c05a860b099e05742ba8f931d2e3e5472f83f10ef20f4c17f868d0cca1c5c14982951d36398c345804b017a033405285b902f2467a7cac1af01da06fc7ca83ef03d601e40bc819302ae03f46fd4f9581c20b6c17f829322ce46546fd4f93a4063a520aec07902ba056c07c800101fa05e46fd8049026a0cfc1ad8e63052a086a2cfc2db0b3e345476d8e5b01c206cc3ab459f85b6016c03c922d035e0b6c90e8fa4860706fc2e781ec849f472c8c3824f23123dec7bc8d251d9236e4168807b06fe015c07081af005e0a5c14087ab0f521ebc43a8887106e1d4c3b287bf0ebe02d48f6808f02f205f4787859f1f2e0c0c1f781ef0b9e3e547c9848d00d50c0e168830309e63e4a2cfc0e100ae0b442cf518986d6486c72d424fa39646248e58079035e093c7bd8f791a4a399c6dc82d106fe015c14b82810f5621d43ba91d4849f06bc03c805b05b648846968fa51cde37241bf81fb01fe035c01782830f561ea443a88870e761e8c3b2800b049e02d47ebc41508d2182c2678fd7245f019423c522185b6016c03c9221245b0dfc0fd922b85061eac43a87a3228548a60df85bca4430b6c0d7921da44239aa2cfc59f0169472e7c38fd11dda3ecc6a18e811bb6016c167807903f603840d6802f052e09fc3d587a910ea221c3a987650f7e01b405a830109ea40aa8c3d21d230e46267648edb1b323b4c02d82db00ee0a5c8c45187a43a01e40d791cb035e01e416d91871f4a39bc1bf81fb01fe0574913c781050548962e79223837e16ea8efd0dd0b75461e16d81af230e03fc8ef92219a5603843ab51df85b6016c0d7807906fe477a8c3c2db00b601e47358d8506fe450c14b91870501487e338872ea43b4874764836b1cb5487603c81af2436472e7bd8f791cce36e4168837f01fe0a5c0ae82810f03472c3c0521b80f2016c16d836b1cde34347358d8501c20dfc0fd802f05061eac43a875300d1477e8a1815d23be1e923f4c7a310ea1fa290cc6bd0e59485e7c0921586d639da407c7ed101d484e442877aa42301dc06d829b0072023a907c0fb0285483619690a4a41706ec0a252098376034a903c6e7214918c62758630a40b016c125520381d2135405a51e580b647928b4d1690125480618680d2a3ff0c3c06951fd85ca0fb2400c8010e9d219e43387fb0ff2)) (q (ReplayFast.packedGroup 6 0x10043d79197086d0b1600580d5058a3a6c68c42c5858a09bc06a8c9d2286439240bc0d107c50d066688714858b010406a81f480173e640fd807b00da0efc1a0800b050332f46d582971c59002e0fd805b059a01ec1408d03052e216c13f860b23c61d7c16287791a1a06b407f91bd08d6133c6aa922f082a1074005803b1a990b166818793058a3422140d197077e205c1338dd3052e07ec03d90d50501205e0fd881707de3c4c21bc1bd033e1c4c1d784370c893c4e1df87af03f6435440bc07b1e260a0414b8db4858b00dc04742c1858a1c4c16043419f3201b41a088171a32453e075914b809207d240bc1fb00f606f4076916703260a4c14083ef03d50d061a08f3e8eeb0b348b7827e86833e640368775068234da281c8170a05450e02580ed057a065405243419a1203b41a08293052a347c02580a5032a450a8a2c64f0e29450e64e80ed21c90d0620080fd068143de39382f307d50d060fd82cd04fe216c64d8c9d01da06f40f58179032a0d048728d1e868307ec16687ab234a0924375879b0ee2478c02d807b068143d6012811106c20902872c8990e29436e17980d2886f0bcc1f14341807a002c10d821d0246177c1a084370bea14348a350d587ea333c88850cd905a165c2bd50a3834a05ec018806888f303fc0d2874f242611e40ac5097809204fc09a80ad004a43d41205091a21e1f520fcc1f90066422613f91eb04953f2e2cb90a89f0f19441634f81807207e47bcc08f238e09fa789c07b052a07e41404f0f811e3b263ae91a1049538b688982809c3b1fe41fa4db9884610843634d2580960afc584c4c30151226602582bf0c9e02a23dec24b22961ef244ac17f1119224e41f85c491232054438414b8092052a446c0fd0fdd093e074824e8e7306c439c4281859a0a02443c07722d1221602d914490fb016c8b5473580ba1cd243ac1a722c91fbe16b87ee90e7069c907486d834e45ca432c07723d9216e16a918a90b3123486d406b80ae01aa2fcc6cb0bf1055e03c81568493016c124409380ee024a13fc07b04fd056603c815888db0174236408f80ee023a24bc07d092d056e03c815a849b016c126414380b2050a048c0770121215627e84b6868f1b3c1a343458d9e0d121a4c6cf069114ae366852a8a531b3429445278d9a149a141c07b0505126603e84988df71b2437d46ff8d921bfa292c6cd0a4917ee36585fa8beb1b2c2fa45f78d9617da429c87d10d9211e43e8852905321f4414480990fa20223ebc87d0fad210643e88468f6722343d9473b90ea1cea3cdc8750f351dc643a87708ff722145844733910a1cca3fcc7fb0ff11f963fd87e48fa31fec3e847bb8ff61eea3c6c7fb0f1920fe420883e90672104419482b908220aa410c84110412056420881490172104405478b90821e2a20dc8650835213e432885490272194409484990ca212239fc8990e7d1ffe44c884e8fdb1fb43ff4837906e216a3cec8370f391e5642c87948e6f221c39b4799910e1e62386c8950e1921c6449870c90df224438646b190e61ac2434c8710d611ff643786b08e7f21a4358441b8ffa106a005c73f00151cf639e800a8e771cec00547378e6e002a399c733001501a606f805700d11f9e1bf81af05ae0f423dfc05b23ed1ef607f805922b91d8e0d287628f6f1b3c87247af837a46b23d4c08321ed1c2636887088557020c15544ab810a12aa056c07f015902a603f80a88c071b4c30143638dae0d8a1b2c6d706c91e9e031909684af018c12b429181060a423d1c083214514de36a8536814f01fc05340a580fe0292055c07f0155051e03081468c031b4c30046098da61822302c6d30c09181e36986068a771b5429d45358daa14d229cc6d50a710d8636b836086cf1b5c1b3435f8dae0d7a383c6d10e0d1e7e040909082e302040b8416f810205ba0bac08102e911d6032847488ef019423b47838de21c0a3bdc6d721a91d9621290cc88bf011c85e415d80c642220a5c19323dd01b60ae806d1f0e3f447768fb3059e01e40fd814b1e4e039422f8ddb052e05f413f87af106e1d7c047802f00721e946a1445f9fa2052c7938eed1f6633547c08d430292198c72042818f4e09fa0a4c0e5034a07ec03c82cf00b603f40bd8031232a1d3c44287330ef61e7c005876302b245f48a185df0a260e0437590a480e7196438a406d82ba01cc03681491db63dec7d28dc900f206bc16d837f03f60a0c3d788370f061ef47a7876482930b440a581491d9236647698eb300ee0a5c0fd919e829306bc140814908be34aa034d1d900d10526168806103f646240a4428180f20b447bc8d251e1e36e41bf80e102fa00bc14b82808f2734240bf8d028ef306ec0a2c061229d01b60ae806d1db63dec7d28079035e0dfc16d81fb05061ebc41b8783028a1d9678a87630cc638da3b1c07901fa05ec0ab414580c206ec0a2801101f2472a036c07302ba01b47698f791a5606bc0a5845f9e260fc422f86631c651d4e2f7802a8cc7041c239c0610291117e070817b23b246521e9c2a303b71f3405ac8650f6d01b6039815d22e20184716806d1a2a3acc05a920b1c1902d61f881a901c2016c03d82d1232a1d3c3a9888510ea1d8c3c987c1016a076c3bc84f71df101b6030806d24160f4a036c2d100f607ec1bf82830f52221c3b287ab10ea1e8c3a9873b035e) (q (ReplayFast.packedGroup 6 0xb5c90991a91ef2001c1414f7b88060b94077914300960ad405483270caa1c527bcc37f035e055a7b9c1bd03d50f5e1eb80d29eab072c7194f4b85720aec38a4f15826e04fc085835e9d671a2c737c5e90c8d39ae33980d28f23075c048875b0f2139366dc84569c6f00bc0be806880db13bc03647fd89d648ba20dc41b0ff938ce17990c29b9313ac23b4d2d8bc6191a666c5e90c59332e32586468017002c8064437a346075a0a4c41d024313ac86c406d8e4e1f12005c06d0292002c7bd8edb1f4a372403c81211e2a069406c8ccb1a5a00bc21b8e3723c23dcc7374ccb9b923dec16a8edb1e2a05f406c886d04ce3d52436c2991f0104867d28edb1b92048469680d7005e10dc71b91e11cde06b47eb4437999a05fc07e802f01ae07ec03c82d500b6092c3a7875122b646a4399876f0f7e460413f82830dd6177c14c8381086d04867d282d51b92099c3d78f5502f20a647c080dd1fb9002e0a4806d1f32002c0908efc860b00bc1254121860a39346df802f02fa332c0d280e5077e01a4125874f0ea2484c3b7870d0fca048471991e11cd603fc436908b02ad048607e87630242399e19683829c9b0b3c0fd8de9005e3aca235c1fb00b6092c3a7915b0ff61ccc8c084cf082a11ac7a54305860a3f0a6bec0bd01760f8a182c1fb059e016c6be8f79060a340c686803723c23422182c0e5060a47846c2829702fa3e041338e62860b03940e683049afb07ec167805b1afa03fc03c80e51a060a5c0be8e4d04fd35f607282cf04ce399c6f4817d1f023dc2182d1871fbe0c1401b917e860b07348c381a500f203946be8e4b052e09fc3ba87ad230a1e5418291dc9fbf0a547c0803d1af93de60fd82cf1bd23ace072817d052e3de2005cf99059e0524036800b1da6366475981fb052e036c13f87ab23c646843af8fdf1a2a00bc03588650eea13ec77c4fdf84ce1ebc76081791f01002e0058fc2829305247ef504586861f243f883f29faf01e47b9c0ff05aa07ec02d824b0e9e456c3fd87331fae46020a4c1491f85396e2c885bc9c4f06f48bc414982923bf244cc33104930e140a5d19b111105260a580ed1cb63e640368149049111e686b874e849f107486c41498292478402480d5198e2264822824f02f202646788e991c4e11e4125806f006a120c82391e920b119ae20e8452849f0a4c8f08049034a035405d80bd03f6016c166807b015a12b412790971cc63dbc07f90db0e2e1c9c3358f72a12f0d6c84b5045a3c222641498cc7009203546768ceb1eda3a541ad909702f202640cb8479049600d438a90450bfe0904872c02908a9396e0058eb29c4f03948378e2700de33c423c4e27891a41c244cc1a501ca07ec02d82cd00f609fc42d8e270f56461430591a123ba01bc267846308ee41520a5cefd02963e6444c82489c4f0b3403d827f0eea1eac8c291a123ba13d40374899834a03940a48cf3198e3dc41ad8e2702f2065c44c824b006a1c546929046913303943aa879503aa0fbc1bc88991c1b1b4438a414999e20524727414b9f3207ec166859f00da0efc0058cb71a2a3acc0de840103d6052c0bc8e0d22f200c472d80fb198e47e43a7875123521dbc141919d024138b63fd91528f8b0bcc345478f804a090227bc127044600aa182c4f703ad09260058f9900da092471680bd017603ac6af91e11a1a03fc02480e5034a07ec02d82cd00f6453c8de87fb23c61f143c7827f05060a4c14a837b21b6347c1f1835b07de425c18281790d1e07646b285c321c9453e8f08d0d01fe06940fd82cd09aa135c6b08d650e4e436e1f683eb06f60ea41d2878106660cec0bc81349c5b01b47cc800b0492453c03f81a503f6016c7168e519ca2357a716cc9d00920394166807b237a478c13f8293052a02947168d1e9ca3133c26a84d309ae35846aa8d650396019486d4e4d834a1eb48c291610f2a47740ac81d7099e15d42cb85bf1ac2072c2da466b89ae1a3c8de88370cd51e5e2678e4b09aa135c7268e510396436a124c1a503f60b3412480eb1a12357c0bd80fd0f020dec05d80bd01ca069402d82cd00f60f8c1f683ef03aa1e3c3cb87fb0d1e13546b290e58e4e35823cbc0bb017a0b343cb878f0f8a469c86b42c5858a0f8a80dd17b1a193c4e10283428503191c2f185f10481092674d8d6280173e640fd807b00da0efc00580e104920a04124800b1f3201b478980bd01c207ec16690e520354576125802f1ba543960de80e1059a100486b874f049600bc6f450d783f646a486ac28321130dec1f14f138492002c7cc8f1300d9406e6e98297005e4222789c1fb037a3c4c6f44f4b8c1648bc6f14f1381c20b3403d8297005e3d2a124c2491e7d38b60cb90e48f03055c3c082829c4f0d6c84b8d4d857e406a124c00b1f320924036450d8406090221bc1210a1a048a124c1bd086e09246a64cd19a4a1c52124c04b198e07ec02d82cd00f6333c668814b21ae38f40bc82489a9b10dc7ac8cc781c20b3414a81f8886f03b40de840103d605e40c98195086e226465ec7150dae1b441bc443783f6016c166807b086e0a547138cc7049303f48fc80310e9e1d448ad91a90e661dbc12491810506177c09081230dd60e04286d1b90a1a1cfc3e3443781c207ec16681f904fe389c3d591a123f10b161798728801701b400580db058a36ac68180db1ba6) (ReplayFast.packedGroup 6 0x1d543ca85df1e42065c71e8ccf08e1065e17280ef009202940bc81d507de0c9c1f181cb032d1e5e03081c701a5177e234874f05aa07ec8d4827f05260a0c1bd87550f2a016c03d87fb01de01fc17283ff064e0f8c06381cb032e1e5c79f8cf108e1065e024913b032e02a40bc86550e2a32fc67785138b36075a234d1e7049600d4018846901de3d648c68e4f032e411c6798cd088f30b9416a8403037a11e48f3824b09e200c47ac8f7b231a064c65644f1a3ce11a61318f708283050477e4467880a1c520a0c0011f32002c0a080ef01ea119c6ed8f2702fa0b544368f5b04c63fa2233d09705aa07ec1bf81f9050510ce6da817d1e15106e0dd91f2828305040d7902c8283002c7cc800108ce0b540fd807b00b605040fc828306fe0e0466a8ddb005e092c3a787510eaa456c3fd875b0ede1e543df91810dd6106c72087791e4e05f404881d709e240aa20dd213083507e616a807b00b61eac8c291a1234a4774125806f2302133c01a802f08c6182c6ef85b71bc505060058f990002119c2198fe908660b540fc84691e4e33540a082f508e2390402480a502f2144c2ef8d548f03193c32345df85aa07ec8f3874f22b646a43df918105061bac1c0836f103a0fca289c06904c600cc7ad447185aa07ec03d805b01fa00c40bd824b0e9e1d5490987330f2a05640eb85131f4911a603082d503f601ec02d91671c8203f4018824b0e9e456c3fd87332302133c20a846908e24082219c2d503f601ec02d837f1f020a0c0bc87ab230a46348d091a523ba479c125806f2302133c01a84630c163d842db8f66883703f40bf873302b2024409185df08d2144c219841a8eaf07ec6e98779112a38f2233c2d503f6119c740837f1f020a0c0bc87ab2342479c1258e63005e1e02233c2d521b61d5c1b58fe901fe119c6aac2631eb5119e16a875706d607ec03d805b0066479c3a7915b0ff61ccc8c084cf082a119c305922f20411e068c68d8483f30a4c15a81f91eb500067cc800b00021e040ad4d1f8d061ca23d2c4d51df11e0616a81fb0f4a02ec07980ef01ea340c68c817d034a347c6868d3723c23d3c684837b01fa1e0268fc1a505ca0b540fd80ff0f020dec1f183ff1a6d1e966aa901b1a6e0b543d28d031aca34640be886d04c6347a6b2c3ff037a35868fd877c8f4b0ffc07f81ad05ca0b540fd807b0f4a34646b2878106f60f8c0e58d610e7213546af4d6587fe1e9403f81ad05aa07ec03d805b201a0a4c13f91851ca247723d2c1ad05ca06f43d2807f1ca135566aa8d6505aa09a47eb8f78a017178c3004fd782fa3c826b2c2d5080609a46b290c902f23de643682651eb135960de840305aa47ec436877d1ac93d3e0e382e507fe0f8a74dc64b1cbf19c43224d559d3645a268ac1a5035a397a3d6c1bd07c63d3c08883a48f4b0b540fd807b00b646f48f190d48efb06f420182e505aa07ec0d680ff020b42243c040019f320b540fd807b00b6002c08280f301de03d468a8d431a32340c84b8d5f06fe05f43be878105063de40eb8001230a1d648ee84f101210416005810502b734541348ee4820b3e6416a81fb00f6016c0058d550f4a425c3f58fd71936350c68c837f0fde1df4141810503ae1eb48c2916123ba2224866815a9faf0b54436826504d23d626b2c2651cc51fae04382d503f605e40be91871a323c9c021837f05061eac8b6879b1d2e397c8c48265026a3c2c19f80390532086a3d2c1fb0fce1e946a1889523ca34243bc8d0c8f4b0b5443687a505aa07ec1bf87ef050603e43d591a51e9e35923f3c08705aa07ec0bc817f1e96350c3c9837f05061eac3d6916d0fd63a5c3f390c71a193d2e8b282d503f60dfc14187ab0f5a46943f58d65219210243f38e3c9acb09a490b87be9aab3e6416a81fb00f6016c0058f4b1fae425c8058d431a0634641bf91e500fe1df41418d0d03ae1eb48c280610b7e45848ee815b099e15d42cb8d61039243840698d5505ce13846b2500b9f32002c8b281fb0fde479407c847304d239da7ebcf4b1f320b540fd800b1fae350c681837f0fde479414180fd1a1a1eb468481bb0fd6064c3f381ea9faf3d2c7cc81fb1fae376c3f791e501f23d3c6c24fd79e963e6400582691fae402c8a14fd7801609a47a58f991fae402e0c98fdd9fd207ec3f780fd1c793d2e0058f991fba453c8058c9d1a063d2c806500ba01645a61348dd2a017425c0bc82d503f601ec02d8741052609fc8c291dd201645961348fe8a017017c03f84cf01a607ec16a81790e820a4c13f87ab234a45940e482692016135480451658f7e09a490a515386261d028a7cfdd02f23e6416a81fb00f6016c8a18d431a060dfc0d7807f05061eac8c2916d23ba3a5c2678d0d00c248228a1cf9905aa07ec03d805b0016017c8a18ddb06fe06bc14187ab230a45b48ee8e97099e36140dd90c901a6230c20383a2a2870b540fd8741052609fc3d5916d062643241348fe91d2e39da86dc1af035a3a027eec17900160b9c7eb8fdd1a06403415d86449fbb3f748c390c3808607d27eec1791fb9425e0d781a51e4d40360bc8741014a3464024817b1a113f5e0058fd71fbf03340f54fdd860e1d027ebc3090812374c3a08d36860b035c18247e787de10243f38779242d3f2e0e583e29f4b015c7e587fa9f033de43a7824b0002000c3f74f7986fe)))) (q (q (ReplayFast.packedGroup 6 0x4409c50d58d9e2222866c6c10c0143261e290c78e1a1f941c3509785d60faa844c5150a690aae17682aaa0db159c7b0502d8da2357a815c4ef0d15406e212922ea01b1e340c24fe98d9a3f763a285269faf1b343a290ea9f871d142954fad99a21efa7d2c6530d45116e367886e88a3114400a845a9f3321bc3a386969f2f0dd41b34f81883e114a7bdc7030d76180a7bcc32b1edf1f441a14f6d902612e27b3c5990b8d3d8628a85369eb7224425d47438e8637ee43c8dfa9e9f0ccc1d24f4b903621142fa86ab0a49160e2d085829e83145429c4f3d878a0e1a79ac07700f60a82793c169033d3c86190869c9e170ec411a83669df70cac1e4836e9dcb0ec438a4ec18892181a740c7df21fa1eda73bc28b21c5398e2f186409ca31ae438a4e4f83ce1032725c83b0b8939060b4858c9c7b179c0154e338e261a6a713c50b106244242934dfb8db61be26f1c3210825377e11683649ba71a942fa4db5825e14e26d5c5e70bca00aa6c2c4fd112212e218ec5150b150c2e185831c9acb0eb438a467b8cf6034a6b0c1e503be034a6afc64b0e293556098836485430bec1504d43816a1f82696c11f030934ae2ab88009a3308d41af4d158946162a686c50f0b0134261df83f49a071ad43204cf1a3361e12677c28b0c8533b63f188330afd33463c6870c999f178c3014cbf8d9e2224196919b071132f636f8800995b0a2c1cf4c9d86361a7a584c32d071122563658888911b01f403b87ea90db20543658870903b0dc41b3480191161be23f7c31308151fae27e84b88fcf1c941d047bf80f201dc3d6c1d303051eae28585808f4b0bac1cd91b48f2f204c3c447938e2613123bec04d014d1de601b805901b21de443987598ee61d623bcc181011d1d5e2f486408ea711b4400806a8e67010405346198382043c0b745df8cba132a289c5870f3d050e0d9836b028513ce08481b9031205ba278c64d1a59137e0b78173022e162a23cc04d161111c636a871488d31acc38a4433837a07ca20dcccd0d150d062f8875285af15d42da4197832e135426f9054832f41b4269905682b7186430f86c682a30b9419341058ce21a6a058c655064d02be21484270d8d01be03d82d722ad002e1dc835e80030004057800b1a56038c7e0400b801601bc057c00102a2038c77c800102a2035c6f4800102a2038c06f80d5001602bc05881971e7502c6057800102a2038c06f8f990162002c79d81fb22ce0a4c15d82b904fe1eac8d287bf0ef2041490b8fe8820b102465e40af800205447cc800b02b6038c06f8f3b015e02c406a8403037a389c1a091fb05ca06f407e840303f6041220acdb908a50d060de84031ac237ea0adc00102a2038c06f8f3b0002054407180b101aa3e640ad800a8507101c38a41f9832a1c520adc1fb2056392c1bf80fd05061fbc3d5817922da3a5c74a841b20110546005815102b5065e201834082a3000406a8f99001605440fc8197082a340c06c8d191a6e47846b28d0c882b09a46e980dd20110d060de917683f3065c0fc87931a06036468c877d203507e613481f91ba6036479041f984d20b9420181bd03f243240cf83af07c507e60de840301aa47ec3be8e76832f065c06a81f91a32039c6af41f9837a100c7138d611a19065e0cb82691e42039c8044197832e05e43be819508060b9413487ad1ced065e134874105760ae41a0415183f205447cc80010162002c20a8663032d10561348fe903f602c41bf87ef050603e43d591a50f7e11cc90a41f982a2046c7cc80010162035400581f90fd610548b48d02882b002c7cc800101aa02c40a8811b03f2105469b80d52295105606a900d05720aec1348c9d0e2907e60bc8f4b03f234da0a8cf990016000406a80b102a23f747cc81fb0016000406a80b102a209a46a1888d1a1107e620d8269032f07ec6a18d0d06fe3a5c8df828282a3065c7cb81971a6e05e43f381512192454c3ab8dda82a307ec0a88dd30e820a4c13f87ab1fd213cc73b4197832e09a4684817b1a31065e0bc841b04d205466a1876b1a19050633c8728800300047e140b38d76448a037c2691f5900067cc800b000205040378ee505ca0b541ff82631d82479c059874f0346435a059c2e505aa01ec02d91e70e9e1fec86b87a503963bea037c197036206940d182e505aa07ec03d805b00de02cc6d58f3d005e092c3a7915b23524604141860b06f605441f687330e4e10547a086110ffa3cd2059c06f03f2065c0d182e505aa100c219406f83f2065c0d681b103460b9416a84690166100c86b874f00de11c4077807f05ca120c74c879708f233cc7bd44799ede13ac7b344719eda33b47bd40b381de01fc0d881a50166068c17282d51a2a3cf403087971c6613ac7a08f3b1e6a18442418735230111a60d281a305ca0b548f3874f21ae100c79041f9832e068c17282d507fe435c3a784f0832f065c23481f888d71d3c26a87fa83f307e41df82f51ba63c8471b8ccf216911a60cb81f905ca0b5420181bd0867435c3a7915c83f307ec16a81f905060dec17283ff1e9e11a413181fb05aa07e413f846b00f6016c238874f0eaa1fec86b879503963c2c21985131edd11ae16a807b00660a646c280ff08d511c68f3824b005e36d2234c3ff05ca06f41f1419788f20b5402d807b08d21d3c3fd81fb235209fc149828306f6) (ReplayFast.packedGroup 6 0x193c6c789d70daa1c541d8894f04820864761408b810a01fc041808113520234278808b1d9a2702045c9d71352030c060807f0046003c6fa8e03136e11641f689e3087e0f2c6ec4089850226f41fc89cd1d8a26a46fa89c11266229c042807f00ea003c0418021010213c44eb8ee5123a0ed40cf8131129e090410c8ebd1b623d647a6815302aa022c044827904f63812772c9a900fe02040468ecd829e3642762c08500fe3a9e32784c8939b0a044de88bd066226dc36689cd1d4e0214041864f0c8e17642f490a50dd6276a753c0850102141c28585911381277e1d8835e939b0fe414089bd139a3a9c4ef8eb986423aae32586a29d4f26a44db80850046003c04184fd09e2275c22c843f1fed3a9627d86909387176c36590a4937b0fe44e185931cbe395c4de4e5f810a02042c749c387f222f44e18e578dde448a71bc1a51c6d270e1fc80c5018603041f685bb13853896061802104ae2746378912293873fbc1e588fe937b27444de859d138527462ca85a113a134ae20c915492b713f48994905a24a171a469c7130c8d0a061fc86c91166234c7128e55120a0a044ad895f8dbe34aa4acc8790df10a0636a8df512be053c042807f001e020c0408ecd1b22023414c89591d7a193c77282809cab1b8471ac6c9238938c6849871c9b1f021404184f100fe008c007864f1b1d38be3258e5e9c5710fc2fa486990d220842924e259206237a6f9c6530e29234e6f988d3115a1b2403f8081076a067c08d81310e1a1f443db88b691a722f48ca88d29bf30c843514df38d9237cc6fc895b111237d4416895f1c2f053c8e94dff8c8e1924325868a9bf31b84364910f10f2156c37c4df38ac2371e3648cbc9b6719bc34e43f987f247244594da58d9234aa6d0c6551c25363e22b84ca9b03368470b837f1b0136262fb8d7990921f326bbc3b300fe020c18d922a9aeb0cac1a2491780fe02040cf43f987f2230a481c3b500fe02046fc43f987f20dc41da8ebb08121004481807f0106245c6e1829b1f4d245e1b883b51d76102420089030106245c7a84d738d921c3248bc08501060a4c00780211ca9240e149808500fe003c0418021122e0dfc6e38e551b650fe61b88293241e0214007808300420fe42048401115a35cc481801f001e04d403f814f06fe36246bc82971c6935ce2008409117a007c007813500fe020c0408d75029e38bc6c48d77053635ca6c4cdf31bea23626b9cd731c6238941b5825b1c5535d66c68e571d963b3c1b5829b1d8a096c75c49178526021400780830042240e6c78e551d4d0fe61b8837711f21b24042808307f2240c2788917043248ca1fcc01f001e0dc409a8293010a01fc0418021010236841fc8d751bfe22dc278824111ca0ffe10c8d8887f30dc400f800f026a368406180c100fe0dfc6d283ed07fe0fe47528e031ea53a960a788d89c0b124c24a91549bff0a5c14c81811d56098c7524d7580fe02046ba8297053238141318dfea01b40343864d8180fe02046c08e169c5f01fc0418dbd02fe38ba6e3c299052a371a919c20523713d4e06280c1010a020c04085910b1e1b042dd86490e4e103a6c7c07f01020a6414a8d8e9b6736cc14b8f529c27021403f84c89c07021404085a70b1d36860418e031b4205f40bf8e129b43380c03f80831aee05ec6d04df983ce06726fbc50b0a4d37d604280811b1535ce6fb8d73080237e26f9c8ad116e047c4694d739be635cc0be8df49bef37dc1bf8df2a4630d14770c7d110453aee03f808103393a9e03f80830102362475c82971d75395627882409b1714542c84d819b160dac6f98e5503023602700c14f1dc1362e03f80811d4e38040c08d8aa45b21bc3a38690a2030ecc03f80832201472604280830ca24722915c657058d218e431886ea44f21bc42485f49c0701fc04180811b1a3aa40c08e02a40721bc3a386949cbf02140418e5ea2030c4c1634e1780fe02046c9cd931b4b480c70b817f1b493ab6880889c9b27364c75652218a16429e853857c91071f44441521d8dae3b92124c32d0491486e1969116a42f16642be52158782444a907c01f0182051a3a4c7490a4d465636685612329366e0c0817b1b3544ee1d9913aa4171d1429252098ce21a7a703c6c91001220e44186fa9b27381c0c08d92a40705ec0be8d78a3f7013405451f78d9e443a8f9c88923360e0a8f7c20d041e1b1a8f6c82f1076171a8f5c07d09b61fea8f4c1c3073605ba8f2c6e30e39476607a91cb837a034a8e3c4bf0e29470607a91bf837e034a8dac4ed08ed46b617082a7234f080414851a1837a0b9420183e2934701140fa4995a2fe034c04083a4931b26544c6843d1345265621f84391329467e364919591161bf28c5c2fb216946268e0857ca30f192432784aaa30b013c09d51818c46095a0abc1ad01fe055a8bfc08305d6034a8bec64f0c8545de08a817684fb47ac13e517383f609f28b8c0530055070618c83b30cba026c163410f8382043c0a3501b89ca406a8b7c1c307360bac1f1516d87361ea23cbc08d097a1e5c0c2516b877e09dc1cf51698576459607780a88fe743f43f95161814606828aec46520c1456e2ed85f6a2af14242a98526a2a71ffc421514f8bb61cfa8a5c83f1141450e884889ca2770c4c20950e186ea0d8286dc3770e15435e116835e827f04240b74139827e)) (q (ReplayFast.packedGroup 6 0xeb40b748878cae1c52231c2cf03ee0a6c443809308c61d748d292049343007400686d50da6115a46ac5331361032e93b80cb11aa268423d89ac936326c493849ad80be26b46a989b18a663cc24d6c05f1942354c299924f0e2926860659274931b26344d0843b13612356065862f80be01946ae40cb8aa2032c93b862f00ca018c0308d59091211fc4d6856720be3e3474785cf1e6e037c0d388f50dbe1be443b9093104a152c28788d50b4e23ec7fb871e935b11fc244843100ca018400c800d1d92417c74785cf027604dc79b835b02f2037c0d389ad1ed1356693b801d001a3a246ac8ffc9d1349dc065862f2096173c7978e890a664134032848320853a2606f806500c20064006924f027604dc36b835b02f21c547988e8b09063a248318f5e9d17037c0308e8b1ec6418e0d389ac9e63007400684570cb2114a797c065003a00346ac8f2f09063cc2825c01d001a418c2418d592095418e032801d001a41046acc53308ae114c32c9270935b10dc8f340cba4ce032c4d689c9890649b24d6c62f0b96272402f855d1add032e31785cb1392019406589ad0ac6498c83240cba4ce356406580c700ca49ec83192690a693566317927700ca49f42e589c900ca017c4d685630ad2356293ec53320ca49ee31785cb0aba27226accd5924f341842469064a4ef019472487538ea6120c729462f8b7e156492e862f0b9615c402f8d66a4eb017c6b552738bc2180a938c019001a04ec09b925f8dae49127fbc2db23e118be317925d24be49b42ac8ff6a4db121483a525f8b96497c800905d88fe4132800c06520c13fde032905c8c5f4974729462b8c5e1aec3154fc9818e02e40f94fab805e458a764d00108fe3fda758cfab052e3f226d4c02f1d9202426cbcd971d6205fc6d44d97830205ec6cb525da4da123492e85cb00ca15c4832526f89461902936c55900ca497402f92671ab149ae32e80a3099949a628a85b4a4cf172c2b8526583ee2212931c5cb0ad149762e5925ca4c3007400686550ca6115292fc5330ae5497602f8483090215c46b752478de6491a7cec8791adb1f241a14d5b843217ea470c05f1a791d4e02f8d0a8007002400187529173018402f8d10916b017c68d45cb9ada356c2e588cb1f3a49742a880cb018e02e446d81f3118a15ac2da851509f223341ba88b511720cac3678905111e074c87e88e1115149361d7924ca4bb0ddc6add1231ab6405a92dc6530c0149662ed85f4a4af142489347fb91b61fec27c86551199411637291929f3b019402f90671f1f120c6b84e7b8cb61c526b6ce7b0b96232c7c7806500be35b424190629f1f356c38147fb91b613fc4764247a3ce1d3c12387fa9d4314242924e9186564112687c3f922b5172e6878d5b0b961c0a73dc8db0ab2232a6adc0cb018e495a687ce7b06ee172c0318d0f1f3a018475080c9018e22e41b58d5b2069343e2e58f8f1a1e01840328e91090a232a7c7ce7b06ee15042e58065018e018c7c780c911720dac8138d5b9d8a0faa687c06500c2017c6b68d0f0a82356a73dc5cb24b201840329013200a150473d52598196031c38392578dde16ea927c019001a04dc1dc813aa0ff031c05c81f3076a07b27d0cfa120ce184483f524b91261c7a2e5d24f0aa2032c06388db11f6492c45c925922461afc2dd85cb077e495a2e5c8db018e02e47f783cb117e0ea41d0840d029a07340f685cb02d220ec46a882f23a5496645c88db249e23ec2a888c50792495e88f889391262282925d24f11f61c0492552558792447c929c3f324a31fe4451524b80c6017c1ba8705116a231445c832b07921b9c38f889b11461f243fc834324960fca927c5511cae0dd492788da91c30d141a1811b0a7211244708219115e45861dd9160a49f22d43679132a49b05a40cd524b84260bd4137524988ca3ce2923c06500c619dc3175241a482115a922c3b90e29490e1d4840e91cf239c23288caa4830194031923f8bc218b26c0cd811c9548f631e863f0c4d221616788848e6b1cd4902523b875a0e8291cc2dd240948de276922ea46b17a43245233819e02fc0f9522b8cfe17a431351c9898246ee20f84aaa32b161c0bb5155875e1c527c0c42d0d8d3dbe08981469eb3113c02786069ea735842e94ecd9d9a1f8a7a6c14d07093b9651689f7023e2a7a766c8330af93b1637787029d870ea438a4ebd8cee39be37987289c4b145c22a4e058d5a0d1a6ecc43b0be936c638991ba9b2306f48bf4d818abe10f47a549e38e2606740cd804901510aae2f184f1055619024ebc4a3099527362f086009383205442549bd8c0618040298f80936f02344d4c86f102612f24a7c33702560d9242ac89110a924ce1dd865d01460b1a48ec3c907e9233e02680ac916702140418e6e914f102c17a869288b31b3c91943f99ede2132140c08900fe020c189822d058109ee116836684f3021404184f082a71bcc33e872a8117164c2e44089918622f4044808b1166240c45683f902a6053c13c81550e0d09e6040807f1b2202342b38d8f119d054e1fc8e2512060554383856702a5055606280c3010a020c35d86f10dde37fa0a9c01f001e04dc46c920f0186030404280811c06163c1f685cf1b01022e0448903117a0a041fc8933123a022c0a989c11bea363a0a9c903123a053c4998085001e020c010808109e2) (q (ReplayFast.packedGroup 6 0xe7a3fdc6c30c591dde2f1864d0c051d4e8c386428e6b0ccc1d583a08007000c39a473d95821cce54a843f154518be24180c68c2b178431345cb8b9635ac42c8d6e8b97272493c4437805e10da2dcc1172329152607587328a8b14542c64497838a04fa235c6c71b7211862f6802a886f035c78742bd83121e7a13ec4e70b1216e20ffc64f0bde128432041fd8776221a0e3c1c707d5050e0ff825681970a2c161408f8cc21c7444e87d7108e0db4356861480c7013405240618656429202ac611247100660c0808e801b003400c88b8803b1d743cd821c80330064006806109063a7a006c019003a11fc241800d2099007600687528037142c292400d936200342df8571001a16fc00c85470b9500364d8801b0032007400688db00aa1c042b3924111cd015647a80551362154400c806500c6239c2a385490c56197c37c887f10ee1d1c849871b11f6491c34888ec80ab26844d8801b00320074006827d057a236c02a845308aa23342b388e709f6178447692610d46180c233871506ae0de202ac0cb04fa0af445280e7034e006424189a10036018c02f84ad086e341469384c10986358c20c81431a5e015401e82631a41050e24182cf08ca15242a281fc80ab006420c805f0906327c0318d270196229407d801b00aa34bc2338263118a34840fb873d0eee050c85a4437806e44aa13ec019090626c413e89a1086e41fc3fd8714886f120c45a43698c9a115213ec05f116a173c2a38f8e83fb039c0d384d301f6017c02a827d0ed220341b4888503fa125c64d90a4881344942e643958b1205c213ec46123b906d60d380df006210da064c3f70b9a20fc3fb401b91c2006424190108033019480380191ab218ba00cc0cb0c5e006c00c408f8536023a00dc01b04fa229406484011f92173c032806300aa3e448308fdb20ce0b3c07191f9036a11aa064c27d00ca018c7c890611fb640a416780e3194102e617d83f6803702e443a801a8173102403280b9018f410c24490608173032405c801d001a4984193865d0cb61152058c2630c05006e05884090192031c05c801b03d61c541d783bb0522098c0328f6b1f7e379c14c88ae816310241ca80b110ea22a2058c0c901720aec05848a9818e02e40fc81ea90eb01944d08ce6872b02e4032800d014e45a405483bb0e2a1b5436989a1131a337a0abc1b31fed006600c80651e7100660ab82bd0c5e006406580df006222fc13e42bd8b7e469213ec06500c23a4a0abc0190c5e032c03080651d1e069c07d80df006226c412584370ea216fc3b781230a4215aa00cc62f0196037c06380b900ca018c0308019001a05e40c0817b02ae3e347478de51dea069c052816f05260dec15e918d05523da47de91e703ee0b5413e42bd8032031c0b7837b00c2019474780631f1a3f6445491f923e21d3c81191a923d245cc7de415780ca0184749806500c63e440658179057a06040328de7018e00640b881570c5e032c05c800d014e02941ca918d05521224032892b1b0613044888f6b1f7e01f443a4d838912412a495c06509aa134448884c10b124102488c06520b10e560d38019018e05bc06f8065115224ac488839509a24162495c0b9001a029c052865d00ca13046738714922301ec03e8fbb073647c481048a980ca006416782db05aa3f3c8f48fa2872b069c06f803100aa458a15ec17b00ca3bda0abc62f0196019405c806300c200341ca815702f205ec48884891152365c7638eef014e029426082af057a3bcc7688ebf00fa134472c887585aa21d2488c0651bca24ac77a48bf834e10da0abc62f0196055c1ca85bf01be00c403280611152092c3aa879503ae069c0d28e58915301944958de6872b055c2e985930bae1c4c31780cb0236031c00e8019001a021c0c088a9075e06641da81770b4e16242648395091224442298567117e231447a88fb078a42c2488c18101be019481e84b11b510e5603280611cc23a3a0abc3950c5e032c06f80310192031c032806300c2092c3a78773242624447c68e8f1dea05ec0ab90a31d2e0dec1f78d82872b019449583951bcd24468d288da872b032c0c0892b1222069c31780df0062031c0328063003226b48d28f8d1cc205bc1ca83911f7a408c16a91f09cc3018c0328f8d034e037c06480c700360ebc1dd83b505223ef416a91f11b070f8c81149ad834e037c21b4911819601940308e751d1e360c8d289109257031c05c8019001a06444d680a49223032403280610036060448883af07760a444958e69052e0a6473682631cc146962e1925c8eff060406c80908ee3048c3b8877ea25706043c850638d7a14da800c6c10a71235622490cd0a711d4e032805f1aba354c23d8d6a81971d4c032805f1aba032c3a98547117110de21b824a8ea71d4c24488d52001024e14d80928ea723543a9904aa0bf194c4e6504b80ca410a46ac47f01961d4c03085471d191d4e4d888d50ea6019472488d513613d8e33086129ebf19841e491e49e631bec89583449e5f151c7514ec9a086122c8324e8b88fe12148274ce799ce122466f49b180ca017c4d888591d1635646ab4e8b890a35aa4d8c9b11d9235624d8c05f1add032e4d88e8b01962722764c48320e93a2e0658d5913613a267fb8f909ab3019493c4ca1836647c24d8c0cb00ca017c6ae805f1ade017c2408d6a935b) (ReplayFast.packedGroup 6 0x180c2268e3ca2530efc89451dba3b61a8a292c83f105620843728524a4cf1b9c1e4859d23251496284859d0a49268610989a0a1ef1b3487b520b8d9a482a931c3af1c193e767ce86fca4c30c8c06951d9875e05a48ec525d843226ea927c1cd07ed26be3668563135d491e3688ec2a3ff0c8c8ff524183a628aa91cc6ef0e51486e37592078d96471225dc4bb138217e28fcc6dd0df547ce02580aca3e30cac90351e98432479e1958342917f1b3445f4f8188563e0212cd2730c56096435051e5811a12ea8eec79b043547662c691c38d6e1c528d4cf790e1921b6046886c9eb702347ad51a58cbe0bd434e519583a60f2488951879af20d1a8c0c2f5058545ce4388205068a20848b1c6af0a51455e32f869aa29f20842954dfb9e9637ea895c51d02da1632892c6bf114944662848ebea2171b3c87bc5091fb92ede64b83c9176d43d621f8ea0a1cf16744824e1d9c3a228a860c2310585181e20f860691b7236c39650a58a1e4292858d0e3073e070c0b84993801a264a7cec32b1f39428e03c80770ac133c66968cf10f69425608f81852216455a83fc1d31569339e1d98ce6a097021484785350a6e107c094802aa0831b942d09192a07b033c1f550218ae214da6dac44b1b6940361d98e0c9fef042409a4b698d921b2c5b4446381b6118a7ecc6d51ac93f3e006899e933300344cc497d801a25f27e4c14f16113f0637490a49c9720bc7254fbf829a2c227dec02502ed3eee18b82ca9f471b9c1e4871c9f1b1b8437d4f6d804e005409d4f6982c206727b1c8a10e353cd608f8f0a9e1f44647334f0b8d9e486a77fc82110953bbe2168eee90f73a5c43d889c9de710c44e64eef883e18024c6c3d913193b6e2f08e609da716842bd4ed183a6061a764ccd1030d3b1e2ed92269d7f1d142944e978dc6198438d4e8b84ae09c2736c6d11ac939a62b5870a9cc709cc15382709cc31bc43134e59823e27fa292c5250a9611ec2e24e21a1821b1a6e2c11f13d937066ba87f307ed36f6274869e9b530c64165483d819a07ca37fc5cd107a1bfa6c1cb09223246e26acc55b197934be374873e9a0b10f48754ce786260b2a66fc6e9229d333e19691f299431b3c08f8fdc90f721ec8e14c9f8ade174264dc66123c927660dc80d29393443c43c91c293771b3408f89a09367119453846078462181a4d8c3c5233926be8878dfa927f003449f49a1840a0d224cdc2310c11265e1188602931f074c27f8408931b18f4397494b823e074c71049498dde1cb24a2c315059525061e591b3125f473438e492b8a4e1abc1a245618d9a047c80644f78ac228ca0d7c23309ed01be0d7806e820f041c87a401981ca0062493c6e31ec5032e32880ca812700e404949239d163b22155c7130555244617291d88b07143c2c1490d8d92425213ec1c504f90e560e283948eff00dc3bf48fb85e2460247ac3c9223d23b60e590f691c3194c66748cd86e23c2a439c05910e5219606b8864914b0ea4873480d866620323d1c64d1cc516e60e285b88a27071428942e985d21e8a436d09b0545060e32581830c9a274c4368651125e086445248a980960902452c07700f6229449740038c22000a43bc1690b1d20462c686c507491ed603c807b161112e627782ed01a50af627e85c4830721b4367889110da21dc0c1864d00ee01f425d82bd1256234215ec07d00ee21dc25d8431111a1ed4328807900f612e42eb853b0a6a06fc8b38515057a366431b8d8c830721b44088183115201e403d88cd12d21944326832d11da350c1c448cd91c21944326887700fa01dc44684bb0f6a174425c892b124e116c05a8f34830721dc367807900fa01dc32688cd11c212ec2e985d1039a12e4495890d19a2060a476c07700f6248c4628986919b23d443b48a990ee1b3c03e807711da1ed4328864d11f621bc7b686cf10de1ed42e884b910ee13ec03e8077016a204c25d88a912561b3c466888f10f62442495c43f11c524468e189b491f701e403e807700f6174c47d86330c6a36fc0c58ed291f723ec2e981e50ca21a34389807700f61ca439786bf07be0c9c49583a5122237143478dbc925701e403e839b0c6e3bfc3478eda91f701e403e88fb0e521cbc35f892b073618dc77c492b8e2601dc03d83a51b8224460c585d291f701f403d86330c6a3f02408c86d10ee204447ac8e70f6923b643b88e7911a2386409845a91b71afc1cf48cd80ee01ec49a88c513b1204643688110ba1231610c82a2902312e440888c50c9a238a462c8770d9e01f403b88bf887e3d6a408c07900ee01ec328864d124e26cc10c82a30f721e2c2e981cd03ce060c48644b98aa221dc03e80770ace193445f8651119a13ec21d84b9102221ec42088c4919b371c4cd48c58bea17ec35282190df224c245fc07d00ee265c4ea84fb09721bfc43d88108f6b21dc03e807700f61944326892d138a086415187b50f621ee487e882d102a12ec218843f135e22fc29c811b069122fe03c807d0a0e14542c089ba9173079c2e948b582d21512457d1230c52189c275824f04b61812454c567132e10fc4c748778c9a21dc32789a490ef22a43288876915301ec03b8219114b0a8c443c7bb110b1b3c38648778c9e2492436c8771282192c4a5864d129201f403b84fb10da12e243bc64f128921d6378870490b31af4381480d8756))))) (q (q (q (ReplayFast.packedGroup 6 0x2aca5e1c6f50d8d2dee5e183cb16f52dde1e483c516ed4f761e28383239a1c829edc7d711394f66085810d0d8d4f5e0df819a9e1f46e41e28f0ea7ab0cb41958b70a7a707cc0cc53d18bc6265e3288996a79f0f1464d53cd89f63e62408c4f9279d181e28e858c87af0eec2f186510516190c30383d702d2204447683a287af4f341eb53cf8872157c82453cd8ca20a2c1dd80a304620b22303c6d327950f5e14585e30ca2191c32184e90c0e12aa1eac3d507ad4f2e32890dea7930eec04b8319058d4f1e2ab8a68a747007c9d153c58aae157458d53c38aae157453d53c182c216f29dfcaa50aaa2a1a9dec7f907ee4eee0e685d6a77305a42c853b783be062484b53b5817a02ec1f553b3817a0b9417793aca76310bc97a53af883a11d29d6c273134609b29d5c2e507d54ea69c6835ea74f0f241f953a58d9632f29ccc43f27314e8e007813b122d1cfe287873ea7430dcc206539fa4a21c729cec0bf0b791d361e4874d19354e6e1d783e102c20e829ccc43d18594e5621f9394a72f16ac3975395887a3092976c3df25da0e7a6acc6c91ab14e4e08d92f6a2d745ac1f949058d9624121fcc3f90bed17b636085eb8a2e4b52230c5eb08c1094e2f682528d5f110c29c457d8d5e15f29c7c11b271d4e46365821926de223a98ec59326394dbe42090fd06920d0c08d86ad26de14e29c7c4310a750f4e19583d2a71b088c119802aa7170fac17982ef0c554e2632a84cc8f671ecc3f8538786e20d829c2c59915614e0e36591a88cef19dc34d5321829a4c8214fc277053d4b6e32a91549c634b6c069485d9c6221729c0c84d108a1fe442f83f326821a4a8c4c6e50a1e16848c4871ea6ff1b2c8c54c658b4231929bec94926ba16d26c0c55f1b01202e405884aa6f7154c87a51eda3da421a9bcc6a70af94dde27e8408a6eb0efc8c55373a3ee1fc29b8d10f0fe202e29b7c4310bf14db647a911b23cd0f4e10c83d2a6d7046c88b53698d96443a9b3c59f04dd4c7e27f910f1076217c348865f2472156498f4867a21e24143f88d088d2f219c34b5365875e0ccc09890e0a6c70bec84687f507e54b2e17d918b221e0efc42f92cb220d360627f8d80a6c30bb4883535f8fe60d129aed10709de25229adc5af0936163a9acc4e70b694d5e014851e9b1705a46c54d098b2634244a4535582d24c029a9cdb908a94d461ba8e56896f13ec25b534f833606749a6c04902754d2e2ac8a7aa693155453f524f8ff2493a3fac7470fe922be2f088aea68f197c2c9923892bf1b244af5345822611ca901c2fb24054d0e1b98e56a407480c85a93418cbe0efc883533f8b3a44ca8abc89b22ad4cf611a8604a67702ec84b49c98d922722431c2fb10c5480e17d9202a67310e47eb51578dca16748ab533786ee378a99ac593077e2522999d313266301340cf532f8ad63b12996c43924154cae109927aa653096c31653278d7e448a84bc3a5212e0e82992c2fb0d253c4e1098f12a64702fc2dd53218236066a98fc5930b894c7632f872884a7094c316531b82364c4a98cc5930e514c5e3298608a62b10e487553138336067c07680a8a623004c0148452a61f011c13752178a16485a986c2370c110f4e1e98342a6171b8436e8b9e8fd31b9c38e43d18fd20f42047c6e7011d232e00688caa613020400b92fca60f4bd41cf4c7398e6154c2ad8aa498e731cc2ab930698e731cc2ae8c32a60f15546274e4ba3a61654725530589ce13a491c53038ab2288a980c3af25e20e8497fc1bd03354bf61d083a301064bd297dc08101060e8a85fc4ef217d3aee05b80c103e63aea97cc55d14fd4bde1959116a5eb0ce419d802aa24b449497452f387b21032978c19b033e03b40f952ef877e1cb2976c2ed0e554bae2da84ef0e55452631d86c68247048c8a481d6a5d30f6439652e78da60ce42f386c6a5cb096c891517580b245d2971c4ff0ab21712970c59d0dca4b7e3a6871aa5bb0ebc6f9c6d31be54b6e0f1840ea5b30ca41a152d78d7a14b43815253a4a61c72769c889105a3b4a96ac62d0c524b4e27690d8a5a33e8c1e492529da7143c76952cf8cb211244e652cd8da619648aa52cb8cbe1a4a964c5e10c09444688883f6a58f00ac19c846aa58b119449352c38432434293cc8890dc619848499276931b0ea44c69278a1430bec10c8e909adb428443c86ad1ad90fe635483f8a58306240b852bf88924af632c8600a577195c6b24cd18d9e334295cc5710a694ade32a84490c01445e36791169c0b43f470252b5843249ea959c5ed0d8d4ac6077869ea55f012407780a4a55b07d413a52ab8daa195476152a98d860e7a84fd09f0df14a9e28a85351ec2107c952c05108a94a8e08d8d748f5b02343d652a18bce0894301529f8eca18aa94ec0e524c94a6e08d8f60a533145494bc053009e14e294ac6531ddd4a4e1e490b4a523194c34d4df98caa37e264ec65719394a3e10c928d87923a428e2c6dd23894a2e32a869aa513195470650ff8dd643fa41bc6cd221d201641b8804a2af455c38d5287887e482a942c05308ad4a0e285920aa50310fc75f527f8da63b0a93ec6bf0d86189a93dc32b0d9e3c4a93cc3d911b548c6918852aa29f453c42551738d9a45ca88cc11f0d9a446293bc59d0e3549d62a88ec4a4e3176c36e90a0a4db0cac375873ea4d30c8c3514e3d8c12) (ReplayFast.packedGroup 6 0xda601380110c9e0da2a43c331070952160e2816ea90707248bc4d8d80f601e46c65481804e1152a3fc029004e0cf46dc4f7f9efe0dac7f347ed808e07d23b0c7ed0ec151f61dd86511c1951ee515859d146951e6021813aa8ef03c40f95475a2f211cc05d801103e922163e88884a8e729dc55e81d313fd5176326945c84d7167c13551d58cae475239dc7130d451446288873a9adb169c2c643f99ada1a941fc4d6d9ada1beaa38c053048102ce1ba8235264e0d7c38980b30c0551be1d58364a8db139c255546b82623d829e2d3c5143151a63278e0c914f19848ad9141108a0efc42f88a6a8cf423c29a546584ee399a8c8c31301950f3e254858a81d306dc1e780e8a283326c8c8915a89ab21d41bb815d04d903a607484d52281518e1d9831b081d5186029940a90cf3b142a88866a8bf18448034ead8dce3ab488f477f8c9e45520acc0fd034a0562107c291041e19023acc77f0eb221caa2ec5e30c85513ea2787f0a8b719c432148079036201aa2cc11b1e81515e2f48ceea8ab4944a004e418d7e1af40b48e41075e1f9aa29c3c123453d362c683311e9951462488640a89f1f748d1544d823e35d28d1c32d0709075606f81d5234601aaa25c11f222d512608f852aa88f4f6c8764d239a46184469a47498e921be2a22c33107820db2a21c6d50d8e14bc1b24cad875a32b2a08ccef05164aa2677c65119dd23b60e588ed1d860fb200cc037003150162c994049363192c4d845df8146177a4cdc65b13353b0632c8ec081970eb4065409381b6024a4ebc64f13ad3f0e1d5941096d31b3c5b440618d9e0182123c05b048d118e02e84628ed301643b4473980f21ce2457c6f1115d0c663668fc286130c6418480d2a87b01448748136a8471bbc39482f31291503e1189272a1af0edc86b46898de61a2439553d38ca619da9afc11f0f6d4bce1db8714a55b16b42e9524585f64e046ad512d842617ea7ddc1e913313ebe364888b225919ee33c867a9b53102c4cfc2e7238126661ee83db01a525f61ed872b05ce36c24b5c5a70ba51b6e1d492f28b834d7ca0041678b32447a089c0971b5100363698653248a194c0b3800d0776028c1188fba801b059c32986d322aa50e4351869b05ea197c2e0800d0892044a006c97d133200344cf896b0db63e0e1e292528b83194c80541138ca6059c0898da10d460c8c2b785d10bae077c862411382ce4c3432992a12872044c22492dd0c12180410986c10a7204a426585c10055132e03f80850995044e46586530226402a73cc081010a1642491c9231add1c860c887148227059ca1c930d0ca64a8408985e10bfa0de439080bd061e4ab2390c37904ae1c84191826c82bf128c2c8411382be194c950940f284650f41488c7302ce194c950930d287211149e986d31cf2044c0888bc29cf3194c95094390ae60de41f282571dd23ebc7f68e790ed63e0a0afc6532542059c986940f287211149e9815f0c06007c9ff849d287a49a406953d3805650bc040807f016e03049e9544187820fcaa1fc2690b954c36329844d261950f6187943b8cea1a82a1cc6530da642aaa07c1670da64b6a984c3af0182030c1f5930882cf194c36990ad02cd4fa607580a8a5bb17942238600a52b42f40d04fcf8c12180c2f2845282cf059c7d2493f8ca6113c986472186f207d41384167861e0c8c190940f25ba194c2f186010c06111c22791fb0426089494a93ff0a2a129c0b3893f12fa00347e7872112d5059e6fa93e92816034c299860702ce06fc0cc540fa5ba503aa1bc0c10b754fee31086c693270ed40f381a092af0f1451b47cba5ea4fea2e0c93f12fa2664006899f12ae264c1e4936d06563e742e087caa7af113c9eb54358a2a14640bb53fba7f600aa41ec0bd107950ce0dc8176a86306840ce8109230950be028813a97d72fac610542d837a0662a15c02b02ca4bf2a14c4f9267d4fce11f93f2a84b0ee40d0819d024e5092a13c4490999501e14a83f29e1f111c28b8538936319bc3214721878a3c3c4d891b904ee05343e386430b1a424c32f85930e414a569ff9407252a0804a045425810200aaa11c5e30ca649cc33793ff0c864a7e174929ea843194c3014fbd9f7a0a42a0fc1770339502e042940aa83b072c1d04afd87920f1457e460782ce181aa0dc5bb0b1d506617082e70c85505e2f1865324e619bc8d68642a81f503c470541585c20a42a09c0530c0136ce3298db2a8230ccc1b0540f8ca6178c4de93fea81b070c0bb540b883e00aa6dec41f1b7a12aaa04c0d10521501e2f186530c86191c3399295a52a12aaa02c4db032d10ae21584aa8f971f2c1a153b18d8a1b0c9d8539d81764e729f9c3b927e5500e0af819b0376046277dc6e71df52fae5f583c1177d50061e283f4a7ff178c32987a30c8e08049fb53fda46e1a829fdc12902ca4c029f9d0b327da4fea5bbcb7727e54fee0938360a7f30f145b652f9883a4fb22adc55b25f13e3e8338f8f20ed4fde323867505214fd6093802aa7db0cd419b802aa7af0ee4223813127d94bc69eb92f0a7e72f341e58b84a7e3059c2c853ef878a1c7c8e68386a7db253c1b2833500554fae0988366a78f4f1c53a53e9a11e00ac0948536a7cf028c264492f878a24bc1c353e58b4228a2840c4fb21014f8e1e08a62a7c316742d08aa8a697154c9a553df8b2a)) (q (ReplayFast.packedGroup 6 0x19bc6e480c701c650fc74487bd090621f46a483231ea921f6325869b0cde372406387bd09061a8c43e836b1a4e097c69e487d8c961a6c3378dc9018e1ef42418d3d1196192c34d867323b61a8c3378dc9018e038ca1f8e8923821ef42418d1b034e039c269832304be431469381c51a2e0b6c03c846510f91ef6465864b0d3619cc8ed86a30cde3724071943f1d1247046b58f4501be4044a8090c51eaa07240e290331d3e3c0ca8182631eea00cc3de55038d460dac12f8f9aaa03192c93454ffa73a53dc2dd543f8c961a6c3378dc9018e50fca7d904d08fe35aaa7dc48308f6354aa1fc64b0d461a6c3378dc9018e09a4808847b1ff9038ea1f870a818f232c325869b0ce6476c35194fb0b9635740638e8901c64982a7ec5670b753a26007802304f2537422b40e3a0c253ec6ae80e30c961a8c0d181c903963a4c814900704be3a22a7dc64b0d4609a480354f98c7a1322a7bc64b0d46232c2d494f6a9eb128c31c94f4a9ef0c8c86254f5937a1142a79c59125ae15aaa78c0130052115a8b1c11f22c6445aa75c13129d553be36490b4a9db1fe48e754eb8772245aa74c085010602041d386c50b21539e32c94e6a2071bf4881908aa9cf112426554e58daa357aa71c00f0042538a48ec91d11e950963288714802f37d400b807f0046007c0078021026e509409d54e3862e0902a0dc0c501820214040941aa20b195c18b869c9167194445950ad8cba42b22c0d1050b010a067a78280a9c30dd44e854df8d96410291ac085010648d22e0c32d0b81537606280c11bea159c2da4d2b89b234aa888c1d32221384e32c8e129d631b3c85a4d979d6237426bdcd971af5536e1338602a9b3030c060808907c51fee35f87faa9af003c05b81f4a9ab021404086bd0b21203e1e591928933203c24c4dff818a030c04280831bfd534e2998456a86f0314a1b54d181060204a6747ef87661fbaa67c3a907453d3e041808107563d3a7cbc6f30bd23e5a71ec6591c79533601480270679532e32b8e0ca9930ec44a750018892400476052b38de64acaa42c591290a162a154c3ad05520b941d281c301a538c61dd8e30a5fb00ac0b692fca98f178c013828b067633bc27890e309d205b425554c585160eb406582c901de029a9cfc3b7045a0b0a8ebc3c5273e5002432d1d710c9530e867915aa98303c44d154bf943a28fc08f89e8a97b127432048838dc2220c8f349c1897a27042fd54bb8d5a0d0a718c3091c611bde37b8ab6a28f451c2fa5205859e48129f0ca3304322b0a9efc99f0d350f469f093df1579093616d836b07a20932a5cc6e7079643baa5bc64b020952d67c28e7d06d63fc28fac1b923e936a61ec935d1292441c1d48da8a9670ddc3f74da99b521b6aa58c5e9230319f4321488b8782422c1f9827723011bde44586f70da21c5475bc8750de617a433e93e91d6e190c3958255071e3f2aa57c3c1216952b636a90aca83b4f6401553d38b0a16d27c6c67d0bd23e32994c2f504d93e3637986289e971b2c867495987b2102a411c591092e162a37bc64f0ded0fe610c83f88def1bdc55a8a8f1f1a2a7421f895915764ca475088230fa24d445218a2b283a479a4acc6f7156a2a3c7c68a9d087e4ca436f8f4b12b14ca62a885571d8a2aea977c65f24593e367c6888a9f2f19f43134f8da5de2a3c3898f8d157229fc27d932900a2014c9e98f9714554f4e37b8ab5283a3dd2994c6f725de2a3c38786f308aa10742118db91f1a2ae453f84fb0e264f4c99494ad04263e5aa56ce57069a3dd2994cf8d157229fc27d86f7156a1bcc515941d1eea4ca472b541d8432194450853d38a663b12872c01321c94bbe7c686f7156a2a3c55c8a7f08764b2627d904c9f3b01240564f8d8c9619da37bc6f70bc219643008449153a49cc109823514563e349978aba9f1b155c7ce8a428def17844cb8a11151e4f4c55c8a7f09f63e343798fe10dee2aec72b887504be098c536862d25924d8c0a492ee8def2a3c9e98ab914fe13ec37b85710ab641d27c6c5e127a62ae4a0e8a6d0de61c14445cabb0d92222c7c654ab8aae4a0a7c6cf8d1485507617d8997142122be4579238a81f112429a499f89de267a9f4c67d24714de625188769bf710e46fd4f1789de139c3ab4ed9838a507275bc6f30cfa18a2757c0e301be3c5a711c3af074a0d3c19d813a93631c4c0ce412381f6069c091404180824fa240cc0510a691776750850910310e0e1e58331070510d632d940e843b194414583a3073e1b0c08a83950c8d024e36686cf144d00262f489b0800b0a6c00480050f421d6c3cc8093043a177421a92269c370424086858c983b19bc3ab4bc980f601e476c4b83983a2f241e58b829c331ea47e187a30481000e27080029c231664849882d26f21c6a705c9990e592476928891c9b4f159c3814d959b2a05fc0bd8da69b2b36540c08eae9af7382c6bd4e099c1205f470c4e0b9c3605f470547c39c4635fc0be8e108f3b06040bf8eb6803b00e414d801d01251d7e3ce875e83b307643ca87c2a953009409a54a780461152a52c64d0e29528e9ec8134a9430ed40ce549fa3de0a42a4ec1c30736137aa4dce5309063922a4cc1a703a900be01789aca92f15d40b85495a3de1ea2a49c455004e04d2a48c3730e15523e20c84d908d952360468a18a91705bca44c0112901) (q (ReplayFast.packedGroup 6 0x4b9637885e124e64b9496a51dda3ba1d72348c6610dc61a42aa3c65d1ac939ee3698e7aaa8b159c86d55398d9653f62ed90cf1bb1430677f85f49f570894a7e4f6385e209ca2a5c6e50a12152c4158f629bf7176c30947a18ac637ea3ccc65b07660c4c860475b88a2115c02684c88e6f0864687432f8bee35e4a9c411d80ee015c06b8faa800b07dc02d829b007201dc3d080050eb61e6439b921104360cbc08e91169c17551406985b11c1555162d78d1ea137023484d82a4aa8719f43ab86490ca20ba2aa0c6cb0d9a30d29efc4a31046147409b80510092275a42ec6470c820bb4345469190ba1a429a5d3df0d454d269a59349153954b6299952ca35701ec8d554d380a2534aa9fc0f503e554f6a6680aea653090c994553b848643b2108c28f042154e61968346a9770bbc12b52f986be1afc3834959a5f21cb23b0c3d925f24ba2304c4fd1f311106326860881230ea44ac403b807611043b080909ccb1b3c437870d10921f447324f71843221143e48e65a97617da714d1cb0d82057a6dbc3c5236d332e0d08199075e50d23acc341199518867148f0d1b6e39947b88f7509621d6230dc6210c3644d419e5537863e104a34cc6990e2954d643a95270c551ac62ed86e90d614e861d893a0aa671bcc2d586870e514be6206840b133e1caa2bec89b0fba20bc2be838480cb019497c553182de05d40e2858aaa5f0ee4706552d80a23db422b552b815e4362a94c013004a04daa93c2ef1f953f7e05e8fdeaa4b009401493111c7a115aa91cb4f169210fc5a55521825a049c230551f80a23932a8ec9f91542047c517551b809a3932a8cc6f30e590b16162872c97f30f041e58bf8aa2f0674024819aaa2b013c025819e9a5701f469541f1816e03040f850b1875a0a2ca6383d72161544e328900caa230ecca87c65708e154360848170aa1736bc2598f32aa1304240dc8170aa0f03b4053c049014d54169938360aa0702bc23a4e118dae448c1a686c69073166470888390b8d540632382c909d24722937c64b0ca20c9a84fc64f24dd17ee84f85faa9ff00a414882ed03fd53f66d58604a9f3194414583ad059153de338872aa237479c88d8fa2a9eb19bca2b54f38cae0c6c3514e6b8cea39aaa76c3b727da0d92a71c6050c121b0c3898364a8df112c29c54418776066aa1fcff11f620dfc775542d8cba53e416053fb804e005409a51bf810a139c8df4f519ea2372c6db82951b854fe6389840aa6b307149ac4ec9838a05da727c3b51c9d32966528ec8853b0a740edc1db06854f9e36b92f29aab0ee46aa4f1386563c4c3bb53e386de14fc88f539f8aae43d2896c3b90d7e1af4098853906ca10c489653878d7e4e1a960c1cb0b754a66328828b0c8d49864eb8443244300ac2f8828f239547ae09992990ecd472e25187809f7b06e47de8fc302124b028e0c3af08e13e9e36692209eaf19749f34a7785e6472a169c0e505a521f643e8a7707920f2c527440f876a103a7a8cf511f4e0a647ab4f5185360a5c7a85171838650b28a4c49d2287193c3ab50e3898247ea3b3c33328dd0b4e1698766a197109c29c4f958ca20b2a744c1ab23d5396617182568c3b187431286c68c37186c9fd4d678e464522236c61108d901ae06f806a9aa300540fa4be980be03cc0694be79b7245c25e3c29510b52ef61d781a097733a048d141d99f2a0fc40d481d897070e3c1dd87a897032e046a8848320912e0623d847f1acd2dd632b8317273d2dce5c18be907822ef2585cbb9182e0f045f34b07960e2e041e58bc6960f0f241e28b7295ff2e0c1e483c516e92bf657f8afd160e0f045854a7790fa4f8c53b4beb828609d243ec87d14992dde5bb8bea978b2dfc1e58bc492af0eb44ab481b90362a9a603ca0d13ca047c5004be181f61da25c8c5ab028104f6024813c96e3014409e4b6da9c60b225a0c41f08ad2cf60b5873492af438c0e1839e91db10ac25594cd0d8d21f64ab8a389037396451a47bd96822c1410c8bac8e37084c0654467878a0f245b84115822a05ba202c3c927f105565d08be10782301a063c8cb296e192c351869b23b619cc23387030e161af40aa91c1018e175c86585bb038a16440af92a704c61dda063c6d10c961c54465864b0d3619cc8ed86a308ce1c0c0aa91c10e161b6435d86bf0d7a031c32f82f50b2652dc36884050bae23b486585bb038a16440af863d137a0e9c3de87f111361c6c5cc8bf928822f6a3dec81b167a1ef443e8837187921f638d887d29da228a3decbef0aa61ef243ecb6d24aa2f02233c64b08ce402c063869b0cde197c2c994b7151221f438d889b26d22a0259ed36918951ef65f68bf321ea2fba233c64b0d3619cc8ed86a311963a2423381c524c1119e325869b1d1210c42a880c70cde197c2c994b708ce159ca7b8a8314f62a2453e86e90f79119ea5b84670b6521f637186e717251ef638d91430035119e325869b0ce61a8c0638593296e53cc31c863d0b0a53d4a7e81cb08ce448c35f83a71512294451d83cb1fe1119e3258e0d05ea52dc368870108ce1b1c1a58263062e1ddc5448a6524aa2e4458093911679031e32586a3287e031c071c0f30fd9031e43e80e30c961a6c3378dc9018e1ef42418d1081c7192c351869b0cde3724071943f1d1219cc8ed88cb296e0724a7f80d290fb232c325869b0d46) (ReplayFast.packedGroup 6 0x19142f4806ca6f334549bc86c129395796a3581312bc90e4e46582790bc645141c990f29897312c5c790a1163d527625191cb293a163a1c9d1cb089a0a3c1c995c2a73330ec9cc8c56879f232cae083cf005558d62d386c10d76162c31c96289e4f0ebc7935633944608645405221919611540af816d244158c61a086c6ac5f159cb16434191960d02b16c5a70ba158ae33e9456ac53169c39453a991964ea2b13c8cb04464e342f795c2ac4b4d643205623a64a4da442f562187be1a1439547f581721fd4992561f8b9e48e2b0ec64d0cfa3e5c3b28756ac3717bca3656198c9648224c6d2e90d7a26342c551218ae23d822e6d1210b993eae4658faa9cdf19f47375617a8660682b0ac6590999584e2218534a7eb232c09693f4a64f12747ab42dd87624c9c1af400385ba000ab08c64f2439581eb038360ac1f19542385183876a460ab06d5f906c957ee09895faac1704c4b038d54a93300cca4c554d887a176caa656098a1221a2adcc3332b71581e3628536ac0b04c429c50639b4e159c83154a58da65292b01c2130eed58062ba84aaabff1424afec5511fd157ee6aa95f98d8a14e2afbc6cf111d57d632d94acabe708d43bb55f18ca252b2af7c4311d8d501e1e094072115409e098853a9d0b409c74255ed8776028c32e82caabd710c480555e98dbe38d2af3c6350e5d57962e7924cabc704c41dc95e18a721b141b04f7f8bb611942fa9153124d39fe7bf8e7eabbf195c9f355dda13e1b0468a55db9d46151c8324e83a04e3a0aaecc6c52b82575e14783a4a66301449984e518ca2394473b55d58d963b1a3cfc5150f3d574e363839d293d1d861d483d925f61d8282ec99912b118be3178d6b20ba4182a7dc6410c8e0bb4a4f462f8c5e53ec6ae5341a6820fcaae8c67d115d573ea41917b1291235632c88d4ab9b1d943d155cb8cbe446a70fce1f202d3a6682c85471d31387e80385471cf936b638984cc82ff36b40bf817d1c3d36b66bf817b1b5951267c98740a0ab053c65f49d9810227623bccf451bda1de4729503fa09e419423d90749617512408f8b0a8967379482a84b3207d366603b807d1b3145d603c91748b0b1614273842a89a3170c2685189829e46221f4c0c11e9e0fa276fcf191b9605f476f550b875a0e7a79fd50b1e7d572636586cd18ed571e847853897970f2c5e555c5882e200a813d0270a8e14fc8125027a04e150481a480380ba138440155c38d8e570628e851b005556fe39585bc8d2b03d42018326857b13f434a865f1d8a48e42a88593057956f62eb81bf0ba156ee2ab8fae9f0f4a642748cee9d130eb41458f8684f70edc13d45038aae2a8a25cc0830971134626880e71d12140a08ac1c307320452001c0d7000532362d08c8cab730f64a0ec3a9073d017e02f8043283956de80c945f1f0956d67e183e4ab6717bc25486488b4b129c2d255b193f6047c51855af947e155c5254fc59f8a37b414b8fe0ab5b0f9497a90968b4b16942c7499f8e56267c396424b8062037c12555ab8ab62a1aad4c3d9081d569e9fc8fbb0825569635184c901de56728a7c6c50a2e14649c68d549c5710fc8a78e2a9c3b387464d55a38a7a14fc73f55a18d961c32acfc6bf0d8618a2acec4c900c61312403c55521d6201c247559b8ba6566605f80cf03d5565e2ed8dd8ab2b164c2e85593a81e1b047605591829a513aac7c6e9138556361dd89fcab17084c22c51c58d9247125edc40517b5562633e87568f3b1e746d7817b1b3d529e00794a6a89f513c1fa414b829e052aac3c1bd0589561603f82c0803f007c09a450587761c4438980f10a093cc636f8f30ab071a043ab50e9829e142c766cecd290d0886110822f00552dc68748b70ab032a6c08f8a28aaff2a944fe811f1465055e06f81568297052c8d9557d8782521aabdc4a3099155e655c8a7303a627eaa00d3d506893b860bd940096173b841a34b07960e2c2aabbc3c5234555d61e591b6aae70f2c88f55438bd2550a292c5550a4949de3729276843b0eb410e54b3876652ca75bc7131d6d044e1da8112aad71ad4ab555098cba4f9a757c0e11d5d475618d91d482b305ec0ac545b8c96516a984c0232611541e0c99506a8570624a84500b8c9a402a60ec64b1839363603b8d8c90d31b3443453f7875e50aa9e1c64b27ed4efe3788628820f00440835309801e4c22865d3c3277d09663298258989310748654c3f9892167461f55718eca1322ab7c2e904e52fae5f5827296cf1b243678b66a6b316249ac5467826a04e40289088a37b01640d991bc9a9f013c01591850482111ca3344c1809a107c26084549a970fec38a4b819a962e04242848108fa353a6a5d0651a96122c2438d569a9740fc2468d4aaadb159c2e8556b8d761b0ca815569825e04a423050c18bb6155c8605567a3560e22064c1d30191421640590849dff176c9bd8eff1c5555961f28ff0a49716749254f998d963e62ab1c7d706d955862ce9550aabf19748aa531da21e13fc41d922d263a17122c3c6c50d7a4ba42c388a4aabb1984916555b876a0c7caacc1e30825203e2ce880e828316bc0a055578de249cc12d923ea18343047505555876a11c28efc1bf23bd554e1dd94caaaa3074c48e52518dca0f148e792510e3d553e2b38536aa9b43046824f6f9ede051429b554b829e429aaa4d4310595)))) (q (q (ReplayFast.packedGroup 6 0x10fc5ec837e8c1f441c3d48585804a4d5a1c0cbd307022f42291c5230af73e5c7c690b72a85148e3a485231acd10ae35e842b0b0a347a291c2890a0e148c21f95d52416155c62d4495984e30a42ed886f1092456c10984950c1e2d2224ac37506ce4be408d95fc885b55f45c54381887e1ff21bfd5d518850a26aa08289092242dc1bf86d10dde4c14255842d0d8e0ca424a8381184a2f3c6158c23184e30a428585db0cda2c643998bed065e18cc91c8593171243fc2bd432f8e2a48741da8b4915c2086408f832e8e67218c9a390a88cdb12ac21686d10ca24f9c4764495a7d219f4a9a91068703232c98284ab085a005401486ef0da20214aa08381092a30c45e88c39186a30dc2ed8579163619b43898633220e48e41df85930e662fbc4cc88ed06e62ba418f8c33082613f40e688968e67462c61c466d963630d4aa086430e2a197c4318bef076a487457180ad169609041ffc08d029e0ffa2bcc6d10ca24f9c38a83bb0cd91256aa084951882310c9ca8ec6892b2f645404381a60a12ac01486d104ee18f431b910724721c543d4859307760edc24a437f86fe30b46118da50dc22e221bfc289216e3e5c14490b71f5e359c1bf84512a82142c2bc8bd718ba316462a87330dba176c7788fb90702451a2bcc50b09225504291843f10aa5754626928321521544aca437f8c7a18dc6b384510a4610fc6718ef12086414c1bf82e91f1618445ea814f16461c521bfc43f19c620140a78e510e290a26144849306fe2b6c0008c251856308c58c8c290a1615e45f68ec5132315446138c232a8221bc7ee88490236456c109821906ee2d241d883668af3309caa0910f10de217c424932522b6197c10982190c9219146298b488003124c56d8faf092655045408bd917a230e458d8cbb17de232c61b89910dde2224437919b1092456c109821906ee2d2c4ef83b106520cd44ac8b8b077e52ec3758385000215e44e14cbb892630dc17d92030e1a443caea84b50f76217c15293250426086432f8b4b0c921914629c3750d861c4c1af4bd9887e2d4693a928295d71a0c91c4ae991961c4c82e831f2b4d2b6e368865127ce191c38a85d9077619b46128bcf1846309c6148b490a160cb4ac7466daa8219b46208c31272a142456d466daa8219b45748bd1186e2d2c444832d0a1e34ba574c50b087e2b6eaea8b5115d6047c75f47fdabaa2f52336d54117a630d46298b4f0a16183e1968fc086ff0a242498749092611441bf8fae892717a433e864886ff55042918d670e2e142c21f8fb9199e3bc48238493100a0dfc1c0901f0e4e192482985d90bde0b648a387fd2086183c336948e900b10fc5ec90c117a91d2661691c518510df662b91c518a50a2613b828902a60df436886ef220e25248f786850c6a18ec2c982910e2a1b1c9f383bb0652125624a8c25179e2d2482a8ae0892b3ebcaa084950e9233fc285843f2baa552c5ea474995c62bac444850919bd125656d8ae886fb0a240a9837d08db30b461195bb18510df6144837d02a63ebc0a984512a8211b4291849517a2053c7788efd095e3c0a24ac43f1de2053c3a4446d88a2148c6b382e90e2e10fc80f9047199e3e2c249849505b62c8c679863520a63724821861108da19b6402866c964757548688b2315d608641dc8b508e933b1c5ea4523986a315cadd8c5286fb09dc328837d0a4630945e7814f197e32ec9798b488a470df432895891f5e1944ac4827708a2148c67c83b70e91148e5e9814f197e32ec9798b4e86fb1944ac495410a4630946168bcf1846309c5708c290a160eec36e85db0e2a32ec1be8cdc9f5f31046188c43272a5752291c6512b1239442288cf90a453946ac683bb15c656ec5754cf98ca2562467c8d679876471461b4cf98ca210fc679cce30e29148eaa08c5515d20eec38a86b319e6338c39584af25dd0a2613b83bf0512148c36886ef292a19449f3958919f230945e79055169133e6aa08d67188233e46184d67aa822b6c67c8cff97a241545a54cf9887e2224aea919b17aa399c5a84adb97a641545a7452385120bac1df82772a8233e456d8291041a33fc291905099ff4acc38795888a470bac14885f1041a1144aa08cff0c821c3ca4f86d90e4a333c9cc852317162f4461a8c370662176c8524523887e394462985231f5d33fe3938d67197633cc2bb8cfe95b755041df8cf90ca22b6c1db95890e9241466208c3118862e0e21f95d48e9355045c1874920aa2f423a4c50b023e4a0462b8c530dba1d2267ccc25179e053c8634adb88a250946798ce3095e33e2144c2eb05121c3c328949f05221bcc3778725004a00a48d7847515b53946285843f0e91333e82890470aee3bc23a4cc570aae1d225c1cb5516962d44a9190c1169d2b6e865856f15ab576c83d428985d611441448291041e083439396411acd0a261df82772a820a2472886d10e2a4f9c5c18adb199e2b52728c4511ca21ad432087272c8333cc65d8cff19c615dc6209395186139461448e50ac7f10fc7634e518e2a2e0cac6895f15c51d661d68e50812b232c0af816d1a2a128c325839b0eb219147aa809509914aa614592a9253158f631f83a49eb3113c7ac8538a4c3232c930844b13ad233e05688cf009214e2b1dc63707455066a0c963981de0c9ab1bc75b21e501b6036839b02bd01b632784a32396) (ReplayFast.packedGroup 6 0x3554613864899771c8c1798523058931061bb8cba95cb2b944f74b1da72a310233dd52906c90c961928b1d0cf64e5a697c3d925d64ba2048c3d906e234bc04886db167a0c7c0f64d67a9a2358618f8bf09a9f34bc4c6c5a7131934be1ec87352b720ccc1b880910db6435c1868fbc9a3f03bc05548cb9196576267fc8cb2b8d12e646584b893b3232c4ec4cf991964172679c8cb2b85338e46595c08ec3232c3b04cdf9196453a4cfc8cb133d0886465822099bb232cad64cbb919636a262cc8cb2ad131564658e0a98a7232c9a54c459196353a621c8cb23fd30ee46591be986b232ca924c3391963d4a230c8cb08c130c646595209857232c7354be791962f9a613c8cb28c129de4658a768553232c1544c23919638c25fac8cb25f92fce4658daa97e3232c9004bd991964c1a184c8cb06112666465899897af232c7dd467b919619ea5eac8cb27ed2f4e46593b08f97232c3e54bd19196502a5e7c8cb27e50f5646583d4972b232c9f64b8d91964f5a5c4c8cb27192d4e46592f496a3232c9634b4f919638f25a6c8cb209511ae465846a9693232c6c84b25919645fa4cac8cb1329244646589108617232c1854b23919635820d7c8cb035d2c864658f54963b232c87d4b1b9196431258cc8cb2165034e46580d28057232c0154aed9196423a574c6570ced2b4e1d78d5e800329ec000954115a6223c87e89ef1446047c6ba8a3a95cb047c5114ad3a6a22b4a000cad300021b44540877f2a8229e4438882124ea43d2571c34119dd2b4e5698a8695c347a45cb474998ba30b49cc8749189d2b762d38d1495b731745fb918b164d2b6619986d70de654cca958f9695a7155c36f954110011ace6e38c568283232c1da86710c9638bc6af86b3028253dc4cc893d864a1a7a285c671243e1ca435e86bb0b1a45bca2d42eb8ce2169cb149635243e1af4a2d916f1ad90006000850b05d630d4251864f2b1230dc49e95d492bf0bec88842eb92be4cbc175495f8002257c285499194120becb19846d1475257eb16855112bd137e26f858e92b3223c884937a8a47232c0678f528a1729ec175927515025504447910921ea29e2175ca510002142c1758523187625642d38c7312bf142449e920a92b32e5c1988c3b0a121bb44e18e6f18b524f621890f291db55f4845814d04ee38a21ffc3f304ee0bd449942eb87fe142c4769541111e44241758c2d26f6313a175d54105d523b6285954111da0004aa08c2d111e4424b16855121e923b672a888f22124e7c5c4485581de1322285c50b1869201632e900c8e9313f48244733876a4a22000d4b7000119b62b785d68af30c5c32a92088a17257c62b442d876a51a2197c64f230100062bc913100010b3613b8642852b45dc0cd40018af21b440009541052a30c45e88c39186a2fbc9a88b4b059a2b8c8568b1b05f608642368b8a859b053c444919b28a62e2a14ac579000255045288295059a0cbc6208c4517e22d342168b1c88db0f04748442d8432218c437865f0c9e10b2197c32f18aa2c942688b52865f142c197846d161a2d14268c2191cc911b69658a08870f193cac4432f97e62c845a7873310c62224248865f2336441c1df88ed1ccd0b36aa082950da242b41668b4d1e6a2b92166ca850da2550414a90ad0a160b344f7814f1112552c8cd866c859b12b4aa0832f029e142c43788892a961d1c416919b0b261eac91c89490cbe0efc916869323460e1c1668b45127a1344889432f8da211b214ac805052a31145f88b1d171a0f048c542958a16215414a8bf5172a0cc41e0864f24be2bb40a790e92afa164c3ef93e918b2176c1974295852a142c444919b0e920a54285860f1112466c5698add10c61ccc845865f092223b613b864f0c890a56285886f111221243a3919b11da053caa585932472252432f83bf0d260e141c386ad0bee0a5458048ed8c1e2b6242acc5517e64b2c59048058da21ff632e92f28e93053caa5866da66a521a307c64f24bd15e65438523aa82432c65e44958c9e0dfa236d0ad15b110b605a8849210617dc13b85d90c850ffeaf48c3a8703197405182c886ff1b5c38a42eb98e632f2107c2eb041e10aca4a437d9d36586ca2d432f8dd6214a000d4b700010a26465895907ba417418495588003550400082890da20df41c0837f1856308c6138c290bb60ffc5f6842d065e544c58c442d8e260df4612850b09290ffe4658c25029a020443788891f4e21243a3919b0b26456c91c89490426197c1df940d264a468c008802702122c64a768b4886ff0a24377837f07fe1c145f743ff86fe00041c0814d2a8222248cd842c86ff0004144837d150210fc1bf8a81087e2d44144438180020a241be8381179d0df637786d127d217a42dc81c522ee1b1a144c001051219f42f486f30e521cac0e585b9281a45dc01386c728da1c3c320428988da359c1be843f2baa310ca558c5a80030a2436085230856000433e9543277d0006144852308561b042838001184a30a46118bcf2a820ffc5f695131d8a264458c43ff98561254444919b0e261904323865f04ee218c58c93e707762d247e48ae08003148c1c0828908561adc2839541000219b46188c39186a30dc2ed857916361d245f7860f16361a1431a91a705221c5490e8013076a2d2c05683ff15c51d26aea9203095e1cca336c5231502)) (q (ReplayFast.packedGroup 6 0x89c18495a90db60f641da86d50e2a2d542eb8387025e09a48b494a102c234bc35e86bf0de614d4a0e95ab02ba4ebc6f790650c6a35bc7cf800320f90e1e29d81a106d301348b443098daa0c243bf8b5486130f640f381e303ba0c240c49125114a533c35f84b90e550c2629b86bd1a5d089e037803307b2534462082268577058418442278066000436a877f00de00cc1ec94d1076a000436a871505760da411395a903425284094812f0a6614bc0b08341070e1afca0e85710c6a4e5c6b3438787b25344974872b0d8e19f43198dc917a50da61ec94d1076a1b5438a82272b5203bc8b489e323f604bc0b0853917e21af415fc6830e550aee019806f05760c4cad442bb80de089e0f38570806701bc898803283ab100c4cf403380de0ed400086d50e2a193c01941a5a9b2266206ed40d02ee16b4396403bac2e067a019c00100de0da411382bb02f214842b895ab00661af436285150a2e10ac29881a50af611d483a9065209e41c46f784af082e037401d41a5800256ac2b8812f02521b5405480bb017e051ca9585b515a900ce1b4800100de089c15d95ab0ae204bc09883ef257243945a6947120ea41c47bb82bf02f2063ca83859f1e0a3d1c6b781a50066075215dc3b50ae23d8429b853b0a32145c22a8387009a585a113c36900de0ed400086d50e2a0fbc0bc83f9025e089c35e86630ae256ac95c90751d4643945a6907105760afe6f784b114f10aeea83859f057e3d1c6b794991eed089e00082bb0a2a089a15dc00107f204a41b4806f08f214bcad582bb09c25284a0685b90e591386270872d217e1caa270c40120290aee000852f00de0ed436a871507de05e4a83859f057e0aec207917b1ade3ddc75194991e8d11e60008227844e0da42b8852287f30da4000847900020da4890836900021acc03783b507f2067c0d0948928650fe611380010daa0274270422780020da409883f9044e11e635e902087f315c4a354227800204c403783b507f2067c0d081b9286645dc11394c887f300040378131076a1b5438a82bf10390da603783b500021b5438a81e707f211e435e8369025225ac0f388b90b5a1c940bb8db1294203bc4f1494382ee52821b4c1e7076a264c29c91fb117225ac05e80bb017e0da223cc943076a1b5438a81e708f204a4097899112de14bc2eb496f92060d041da871512fa527c36394cd12dd26462d396290c660c724b7c9030682079c45c85ab0b5a1d4c8bb8727294245a46d84943876a04c49c3847992060ed436a871512fa250c2d585a708f1250e3948683186511e62d6836887f3000403783b5128501be5328a8507f2000436a806f08f21dfc4b78a8117261b2c5118b1f132229e258fcb1f171e312c10c832b077e343c883867d18992e4e03783f926ca00025aad2a71b1511e623c83f8968b1bbc6d34ae182d21d621fcc06f12de0fe4ad586fb95024e9454346b38ae214ea1fcc0010daa1dfc00086b30aa22a0436586fb14462b841fc8a088df704c4b05853b0a6e014c71246b38df61acc3678b4515c32c9c44790fd15c12d163678cbc95b304c47e146fb8df6000435986cb06662b646aa8213274a530c62d496f80de00041d789438daa5092037c06f150225bc5a28943161a086422c8bc092df25bc542499189fa480c504496f80de29444a189911445250eaf880008a471b5429b8535025e1386a3f845488f31bbc6d3800080df01bc00086d502620ee438a847915021b2c270859325e216e429181310a6e154453f8a7912b62a12291d4eb077204c46da86af172a4382270c6ef12920a541624479877204c42b3954f2c1614ec28b805308aa130cab685b9033d0e1e998845485c7128c1c3406f80de56ac1714381a54e0c72171cdc7150d08e61dd838081ff0b148b8872c81c309c4070826c81c709c4071826c81c303cc0fa40d5a99a54aa037c0010472035408d894308f2148c2d385ad025205dc0a3812f0b5605e41bc8ff11cfa3bac02c8a6501fe25bc05e868903ea372469e9007133a40642708b5502ba0b8c7d88fcd01c201ba5aad4b51f0a517c5c9499d85ce3d8a4b7c5bf02f22c8c0698f2507e23f345f480ef1a7a00bc6eb494392de26744a1832d1e611bee6e38b5481ab11e42918001047216fc0bc852106f2520c06a86bd0a6e173c79286fb01ce404206ac23908f20de46c8872b0d0a03526c8c081010650fc4b740d588f208e4000852306f2520c2d685ab0b7e05e42908b2301a6035437dce3f1cfa3fc47928a6502460fc45288a23147600f423644798df6148c2d6952707c602f423c46fb84720de21b4c6d50e2a245c1b48b23286a066a291c2390df6546439791b506f2405c80385471cfa483c29191788df732ec11c83790df532ee0608523819a148a37dd3b307c511e617293ac852b070c97f42399502000436a8131077253ac38a8239052a169c2d68cdf06d314dc29c85cf0342066c261804d290205da14ac0010e5a1cbc35f86d90cbe44b46aa8849108a21fc42f822d0df62fdc62e9325164d08e600083690b4e16b436a83b90e2a53ac09883e3017a08e466f85370a72173c23c81a0847353ac1dc813119be08b429b83650b9e0a52113d4eb02621b548568239044e4d4c67f436980021b541dc871529d604c466f85390ca21b541dc871529d6193c1b490e50f5232ec39486bf0d76) (q (ReplayFast.packedGroup 6 0x9c00a813699e73c541b341ed817a03340f64c518dae3d3c1998cf2987f43645c04905920a30fc2ca8c50a40b2a2453d8a7d0d9a4102901c2732976102a900c35b0a72312435e86c108ea096c96a51ffa02234f42448ffca3df268c0fa813306cd373e6e78f1d1c6e3b8a8b3d1672a6e02928dfc53321f7110c87d51af8ab22aea7eecfdd2751469e0fb80052409466632c8470a0fb41f47f1868f20e9460669e90110906401a8bfcbc106c145c66e491b524713fe68bd94830e5934e669c8ff8a00703448cc4d399a7211fc8015165817e11da8acc05129a6009c09b505da0ba0d9a8a7c6cd10de212421e85f50d56482a403c4fb0872201a715c5db1c551bde37b8abc9dc355dc77087b68547084c151512d85e21caa5b6c657010601fc5b682c6852b2f5414a802aa24b310c34f51118de63bac36350ff8b1207148ac50fb9fba0d82406c27707050a7e3bd880d04260a7a6e2d5e329d6111c5e74cdd9b8a29a25f9c12f02522fca14ac165052a33727abd26b17a23d5a879d5b1154530f60008c3ca1d32294b0250e1a482279a866c235171909ae10982c3059605741354ec188e645e408894028e873b04a7387432001431e6e485d2a18b195c1db8470a0ff27dc83f8a6ea18311d421385349fbb1b147ee493d8caa24f20d2c3d9034922d6af288b4986b008461a4b4f9cfa2d3a5c6cb8d04553bae35f8eea845753ac1154b19a9d62c6285fc3ad25511a5617286949cfb179473e4d9980f23662859c6c92b911abe28b86ae9c331b949f1451184023862081c1030a214296a808642a11f1b2c4474d2b80ba34aa154c07f0551118e01c84628d631b2c3584c35802630d20ecc0e503b141ee6fa926097eb53a45fa4f558ca253122abc55715910936367926c836706cc1264bd9a5f62f625e7cbcf1ea941c67fe900708f64042466c3710bc208d499e88cd20bb014478a4b8da9d62e324a2c65d01362512775c6c51dd635b282acb2303352a2e21e843b151517ae35e85ea88c31bcc2304d4f8d8a146428b8b8906c52f7621e843b17b911862308d4ea0a70ee49f543e981860fa2828c23300a20d9a825c6f32c5a169c2b783331e9e47ac62d912b08c1411e36286af1fb940865e08b8906cd404e19986d71c9a547c11987669fbb0cd45e0946f17293f361ef89949f93561c3964fc186e20ec436285191f7b145c9d44fbb862609d27dcc1e713260424a504fb187be1a2211fc32717d508ae09895fb0a7208fc1154faf9c620ad615a91649f4f118462d4da98cb236a2703cac5148a0f245374c7f8b3a31fa6b3c87d1fd92ed60b58b730b1e1b1476c4b7382d6164257fcaff16e51a9e1bc8bea85df381c35386e10dba4c2c5ce92871769050e190827504e6050c17882ef1acd3d8e0e5840c8b5316a46214f539eaa08cc1118f529eab0ee40058367025a2e527a9c3b927ea2e541b04b6b83c22daa33dc3350cf53cd61db865716ea08b418b815d26ce0b2a798c11f246108ae1158aec963304c4787960b0a6e146458c4eeb8b4e3baa778d39d0ba53bae08a872c9dbf111c19a8bc09d9b15746e34ec78da601ca0b1c0dd02c6169c1624ebf8c0e382a753cb890ecd36ae05e8255275917f636985fd1b553a6e1dd8e7a9d2302fc1934e7d888a4af2735d45d09e21a0c2554e51a7b204da71ec09b099138c6025804f034138a62f0923f083a4b52712c5191c15386e671858a9c1708dc112802a9ae74614a1786048e8717942f38bc08d53381c3a186a896d716a42e946a99ae61aa436e87d106862daa6efc673237536d61e890129b6327e40e98ab69b5714b43634da988924334a074da5a46e1a6a550c3211f49155e2ab8aa09b230c5c0654c8d802202a263fcc8d18fd362ea8b80a92941359e9fc869c9aab3d04a458544904714544114d4f95da1b1a697c0bb2645337e02681a0994b192c337869a98b71b5428a86c6978304cc5e04c4d8b7607142c84c4b898a546c2644819903214da620cc530bad308e029930e97f316f42e94bf18aae289a5edc557154d2f4e0848174978304ac0154b998a1e1684aa547f3a3721fcc8e748038832200a5c9c4ef18452e3e094802a96f30eb4a084b4d83d254da58fc109026d2b5632f8213223515f61e581670b32053c2be480f8dce203a4c8c6550d4525f63378f2092df053c2878ecc920b168461f48a5a9d6337a40ec13129d6337c29b440f83ce103a3abc9c9000239545cc47358cfe1a04069472588a2115c20f8ea6880b10145bc840517f22f02272c67f245613943ab440597b60f042028b988b6b043c39a452383a6023465244e18d96489a1fcd48919fd000e338864b000653da000d4b700010df6338864b29ee487c35f86bb2c4a0e82107c6d515a5000e107837c800328ec00083f908f21bbc29185b500062a043658a2314fe0cac444882d06ee1d845288e1714fa14545119117023621d429c84e115051bee1bb87608b6b00045a284788a470fe49a1847889c310c4aea40919a9e0242258c64f08e10fe61fc8ec508f357a454344179c36519a1fcca6500022a041fc85670aa2000c20b8a7e885719446b2441783a61b2c482933522250fe62a886fa8007000c4f74387823251bc015430985f63b7a183c307062a034a113d0b917d501be32893e680670edc6ef4003844e3b1401980010daa1dfc000806f0066) (ReplayFast.packedGroup 6 0x9c72880cd1d1630943788bea984b156c2b884792c2630920bac233046a02440ba476b8ab615c43b541759b46009c66c86af015a05d26d1c0271ac533661f285ef03de1b5c1aa8da30d8e16cc36c887d07a23cac66c919328e5384e43e8e129d17033405d83269ca305c484b4bcf821e47841d0417590fa0f940f78175179e364c4f689ef13f627dc31182fb1f3136c66d88a709b9f024436b836706be1dec36286bf0d860f946e78f1520ba010c728864b29f6448c23c857318e61d9443e901d1a8e11fc8124e519b9e4174220836701221dec1f281ef0ad64d2443e901d1e5241fc70993df15160c0c8174e138b660f4481a4753aa821d4a6ebc4790ae631cc311902e9b9f02441af83670ef60cd45e08da307ca21f42d983d11fdd36d623b9409170136ae55d8aa515862b2477f8a969b4712a44114d6f8d8632ec5ca4c85a3a232126b1c4a92909349e87b8aa4997712843c04c918bde1922644d15b158531f66448df718f11dae7cf8fc71d463c143b5903698d316cc6da4bcf940627945028a11141e15f450d4b4d934607d4021836696773a3423d8e92932b26541d84b2b887610f459543ed83960fb253fc62f1172172a53cc451243d26569078456917314cca1e466ba05e122480e45e78aee358a288c5cb0cd60ec2252c45114fd0ec653c83b10916121c6b543b19aa612348264371804e115a0d7d4c1243902460488371035e0ec4288836681230dc40d78091076204b48cb953703e906be5e781af076251a21b9c1cb197506be0488bcf06e62cec25280b3035d12968c181e707620d9c7d78992835f02440968127179e179c59d856708a20dcc727918305ca240c0f383b111720d5415a819d03860d048918e5713a21af43d283ed17022d340d78995094a10ba45cc3731c9e460c0f3877b001654bc8b489b1038645dc8fe85a711712cee0488bcf06e6179c2b58b3b2bc52f3e2f3809107621b5c1b8857103ce240c8c1856f0262578c0d09051215646fc8b445e7a922024463485e706e231f42228e13179d31f66348c9100a60ec404885e706e231f4a75813121f5324604885e707620dc41b381271922384c5a74c91876231a41b890510122582c63ec4570ebf483c23c45e798d202442f3823518d202443bb85e7903a114210fc039053648443af821e8bcb1814a7185e70bca4fd2634c091204e432c53c847894ff29e43a4c7570e9129e68279075091235ba4efc6d71abd02461b880908edb583c22a430da856175a181ca8514f213f453f42dd9a220dac69342818d8a145c5e0836481230c0c1d8809123de0c7c078841281230c0c1d894e506060ec416e809120a21db44ef8367050201941864aef8eae2c9c62b8c2d15de1b2c4364c2fa1a22b0a3b6c2dd0606024414083b10446414433d841d230211e2186c5330b9611e2048c76d05ba0c0c1d8809113be0d9c13a827105021b1419a847902660c3433d82570e7a30ba048c3b104460244901809104e6088c119900b0eda0b7418183b11b560a047e0867b185e12443b284a91f2e18bc3ab8c57188e317c3658ed2985f17a436b842f0c3a18946d18333293e1922048c2dd01221d9490f4091863e0c3411182330eda0b7418183b10dae0a047e0867b0bde10bc6178b81282a0ccc0488bc2985f17bc21783b108de034c29a857103c23d8c2e9476d845a3eea16ec30307620b744e880b31cae2cec10991ff0ed930962d9862307a241ca3b6ca8515062a044538a88893312643b646238c462ae427d8a8e97031d946344b3b8762448c38586bf0a660d82491c55b202923368d88b3a8ab7156cad5473d8eca18ba33dcb9522fd188e27c84ff1529156e2ad91ae86070ec436b83710606188c4ef83670d7e1b0c0218e508c470c0c1b883b10a230994a60841286070ec436b8d5f06060dc413a862306e2084c11a8233044608b417685112a822a0ca618a8085db114422b841f0c9e07fc01385ef0c8e0bb433d451186e20c0c3118233045a144439e8b808a231d9423a91b52ad6009c3208649026e14449fc473d84460c0c1b883b1192215ba311c30306e209d443a83b1119a0dc41198223045a1cf431184788e7b17a42288457083e193c3c080272b0619ee14881371f85188e1168223046621d4865856f07622334181837117021d9433d82731702188c827907d0e7919ee2f483710762193c3c084c72b060a448b38fc286070dc41d88313061a0c0c33d905d13be1dec1b386c3282a3c5400a85a51d1621d42b790cb124611e22d2c76525a61922181c371246246341198235063e0dc41d8887522461c2c72b86bd0d7e58441b08451026e009c08484750b4a0c0c2c6862f202e30948088ffd096a375a3a9ca8515062a24330917a8b4b0dc473483b122461afc1b08233026e04249d08281063e0c84189830d044621d472b86bb2c22009c3a983d50b4a0efc23a823508a246341f78c7d2409309661785a1184931f669e8c7d1b9d2dae52685a114811d4ea0a900307da1f145b58752a46315bc86590149c6f11445e88780992321d49014c7d88fe3ce477b8e371bcd31a68da86489023318c6348c7d102232428bdca51147652e454445b5a2f616d2913c6430c8a02141a0521f8c5e11e290ed19706cd0b761b982dc8e471c8c37a405180a2115a6d1c6232369035e06b80df1b45483e20e85caa413)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c19b847307ca16fc0bc867f164621f40dacd491e5a3a1c0da8e42921b24345ed4b97972e2dda5fdc3e51acd2e6e00b8091026253845c5d0cb0ade26761f2887d206d1c260b4851b095216422fbc0d1207905d61cf86350e2902ce00b80b315b239a40ba442997de2d344ce41758166005c56c8bfa8167005c048870902ea02cc214452b80824a52214c64b0bde10a432090d70a563cd2214c015004e00a43259227282a1a7a0bac0b303fe05d2212c5db0c26454c2fb4319a46648920bac31902ea10a400b8425005202cc5c5431982ea10a400b8425016602442378318971719043288db4863300540138023005219046488651052202f4066831882eb00540138023005202cc00b80910bde05d43208c910ca20a4405e80cd01a20c660548b8b0b760f3a0bac017083e578c9a480b30bde304c7308017083e578c2548881063208b40ba431991be024401383e500822e6c5ca8319023600ea5cad029172a40ca440c8df2bc600540138029012218bc138822d0ea60c640bb931a86335504440887110420c62609c41f1826005a612cddd206612d480f4c13abc611e42b4847c8167005c04880b30e133aec7a940b38166005c60984ed08ee1074af1856b0e11304e00b80b3083a578c5fdc57318e64052212c085084a3d4a2efc64f0996177c7a98be38bde2ecea7f8cba81671254059476b97c6304c1e08bb281671dac059801717f61144098950497f7578c7344bef817a02fc3454be585ce0c9a3b5c091002e15c440e8c730ed611f4af98450933b26743458e9117d51dae1f2876a971707cca0f4b1d8dce1c74ab1889c890f0f947a88afd1d0e40a42a3903888fb40fc23e904d0902410a18cc5ef1fd20c646fb8507085e12a458e447d890e11f48304881aa8230dc61c8c3d17de1d345c546f9a1a232522b1cd492066120c814452b884a49f20aacb0716ee05542b1843d0a56207c41088491102374c37c4b7b97f6309463b4b6f97ca325460a8c97279e324a2b1cb770ac605560aa8b7b078a0f245b7427184ea39641384b9b97361012630c4a90a3610ba612c439087a319a5fdc43b087a31825eecdf51b4640825cbd3c72b5e0f245ed48c3960e2ddc9388afe915b193c26647078b7a175214bd21b159504367db8fd3052e3772083cabb03a629d200bc10d002e06bc2eb8017169a01c43838cf3045a005c5a680bb012201c438388c319e6097411a8213017e4ed436b81070ade538489184770d7e0d8490494d31abe21f44568e7f172e2a145448a8122822a0a5cbd011172b11ec80f48c386663f0c45ecb1f212d041e08381468e0f154400b8b4d01224ed4086856728ea1c1c3bd825d1b8e52d45254707802e2d3408680b7035e1c1c1af836104462f04095852f044d1c1e00b8b4d0d8a02dc0388b95066e04340d782278ba6358c9ce4017844e1c2c36b8d5f002e0ccc0488fc30ef608cc08682270ace04dc084909721ae0334a708706915b29245238a4522822932113c01706663f0c3bd8233046a024411388ad026e48240288109212e033c86c90cb1a7211e2456c0171f863d3c3bd8223044e08cc57685350ebe2f023cbca19152e2b344fe84fb0f2d089e113856e8f431e8451e4753819a1c1e7458bea844f005c11384788afb1d5c5fb8b970792317a113cfc30a6647fa00bc2270122030405b81eb07ca309400b808110fa230c4568e0111b1089e113875306c21afc38382270afa02441f288bc8ea715f43a9823520ba11023a9c57d2412089c028870b0ea522f643e90cb1fd91d4e23c83b1044f2dcc3a98c6929c21b5c6af80911fbe089a3a9c75306ce0d8436286bf0d86384463447538afa31a405991590dae357c63494e1016615f43a98c6929c222f25cdcb0715fe3d2c5cd48bd917a04325cdc5db0bea565c21e8bdd17360f045fd4c698afa15ba61fcdc716ed15f62be8b738dae50922bec57d2c0e15f40868091025630fc29a844318d22dcc66c95992452174266cc10d0afa175a634cedf1a3130fe3628fbc8887110c7ee457d821a15442b3857d06ce578410982350862371c617457d8dae357c299857d11bf08d422048bda18e41c22bec091021a159c2a8887d1b8e2b345618a7507d34dfc50c410d812207bc0868f4f07d2309400b88bd11be23fc46188ad0afa2362612c07f010221f46c988ac96e74a9c41149ef817a095a335c0d11d210bb63358d4682eb2d342cf80f31f29043603781750ad61c2c0ba856b1b9e08cc17688b906c204dc086810902be31cc63448b986662e54a7f8d6e85db05d473482ec8ed710147f647498d96463a176cdcf046602b411a822302ea0bb404881ef0ae631cc3a488b9172a00ac1b081090ed637547918ee902fa27ba3b5cc730ae61dac84b80bb019e268c61f476b8ed62bbe0048c1d0cde4a7a45cc0270bde04dc7e195b5117212a4709476b932a09949fe903e8e9305d463985731b9e08d4119822305da1d240488dcf046a05d41198aef16e604dc08483550ae626541118091169a097405e80bb276a1dac84b829096e73f0cada887d1bad2bbe083847282eb53940ba48b98c964f0c32041759b9e088c119867b0bde009c57682350426024436b817506663f0c36388b9169a02ec69783cf1ca122e601385ef15da30942548b73079e16ec27584ef085e07fcad988b904ee1c2c53f8aee984b) (ReplayFast.packedGroup 6 0x56c17785330a6217549ce882302be4a9a0adc479276a02fc05d815b129e06cc2a8852f036a30fc5ca41b5817e089c86c41b3a1121c1a0adc56f2412436423e4065828a046c305837b212e053458f950d021241ec03284310a66056c3cb875e82b71d5c0ad855d1f3e3a8c7a38fe307e206ca0adc55d206d0196af4875f05da0b4454b843b25922b32019c3090122002c1ba80330a5620742a88039114a0ee41a5891705ba10c40bc85bf0dae17a40db83e500ca084c119825b069a056c31586c70d0219fc36c90551646097408781b480cb02440058375036e11e4019803907720d2c48b82dd06ca1afc243806507ca21f42b144878bd2245c00a804d25aa068412a82e91646169491541b78122002c1ba80330a5600e445283b90696245c16e86d7066622d43b385b5044608cc131825b052a056c31586af083e1a0433f93331646058424385bd036e1d5c2be8c5718be537c623452b85ba114430780328697002c1ba8033026204b42b78091132a0b6a16ec2dd061300cc1dc8b7285bb002c0488375006643a447f82dba1661d5c45942d1976e30520bac3b7284900ce03782d1007257a4005837501221d7c01983e516ee0b742b14033801600e401983331e9e0eac16895e906ea024436b834b0ece0b6c119826304b614b40ad862b0cfe0c240ba41b7836e158a184d3b5271629dc05281c306110d2e36b81330a6614c40ad85ca85a300e4019800b06ea0d2c23c82d106b60d3c1ac852a86970d2c1998f4f0bd208b40658cef05160c544ab8734869700ccaf4803900160dd4048875f00160ccc1d585e906ea02441d8862f24021d94a21861f0c4a1924137828d05ea42e42e9859315a2292c92a8a7485db309454b40338122002c1ba8b270dae00cc1a5847910fa0f9458382ec80672b6c019800b06ea11e459385e911fe11443278bb30eb615bc3b285ca964f002c1d5837508f21b5c4f78b07a28a1142184c9fd159a29d41848a1895b7002c2ab83e786ea23fc23c42dd883a0524acd90d885b71b5c29b85cb0d7a1b141f3952a85a317a429c86bd0a2e4b5412d960d0e26139486c862e836f3e3c5b58e99036e501416e807d293600c4757914d05b60b447be42ed8ade432c17649ef80160dd447f415b883a1d940ad914308a914ae2f480910dae0ec431794430a5e1d940ad862510461904324826f0ca20b84295832691ff15bc1d8475f8afa317462b8bf726fe2c9a252cacd231629d21c0cac3087a2a9201cc00b06ea0244252859f04d2099c1308381077200e42b9813121d2117c0d0403982f20cfc40e8c731eee37bc7f18f9f0072484414d81f723b90e062b8875f11fe1b5c1d583330ece253c02181f5017639442b891451a5e0e0247fc8ff07560ccc3b3804303ea2c7c99d4107820e27f24cec5370d7a17b2478c3b911f6013401d44a580160dd42b8809100160dd4252875f8ab62672252c00b06ea15c4252800b06ea23c44f790e529121d7c7a78bc11d4d27be1d88478894b002c1ba8091094a23fe639857313391296005837518e615cc25288f18dae23ae1d59144902320445bd904891cb15c440e48cda36a1a6a461cc2b224922e65a084c89103430c13845fb808e49a40fa41bb83763dba2efcdc92b3611da177ce4d05de11422abd20900a114ae85c8ef082ab0f9408d81551729140e29991970bad10a6afc836284eb353c29c40b3816609d2177c4570d762eca005c00b0756024443e956484bb2c1c2fd8b76835f15548a7410d8e821332059d2af099900be7668b7680171b5c6af800a802f233401d400b80160ccc7e18017179e024405993b71e9e3d4c2df8709021a06bc01785f706e62fe2086c01700163f0c093877b04663d3c1a08f530e1209741998091016608d486b8ad90dae0efc1cf828d021a38343bf81af0c6e11448918beb0d7a0c9c8b2842e821b002c00b8ad92461002e048825d002e10a40058213046a21f408685031ea5043600b842906c204c4086800b046a383432784510446435c12e85ef1b6a318400b842906c204c4059810d001608d4706864f08a2097411190d70bde36d40d7870b0aa222020d7cb4d035e3bc2086c01708520d840988127001608cc11a82230426435c04883e504ba14ac7a990d3010601fc05b80c10186363c6ff83270d82230c73c85bd05de0432295c1270dea04c400582352166024408d823304261b5c0118db91f02589c2ef82ef10e222244378821212621245b7852b22b6155a295d15b18f9140e47888ff11d645044724429802e09743618dff1ea6005428189ef045a22e41aa84292b6614ac8d6956e8a07005c12e86c31bfe3d4c00a80e1866a0382177c2ef172e140a486cac90cc22b42281c5570a062f6c330890c93df0d5411688fb866e00ec45c9313119b02a405d817681c309c407089ef169910a612e8091085122ce2be8ada84bb005c12e809101660ccc7e193b715b25384336402f82f20e840c7802e890f4ed49c580a91ed1043608688cd2071097600b825d06c204c4a708091219615bc5fd402f9a623c6c738802f1b99097619b83350d8a005c048847304ba3d4c06080c5122e39e41aa85bd090e030c05b9235116623ec193826c890f031406180b7010a01fc041927d1d6622cc937848684bb53840488b9b04ba31245c5425d973602cc00b809106ce1fec12e927d05e2)) (q (ReplayFast.packedGroup 6 0x1417682ee808301bc1dc8917002e1d9c119931302ca2e2411a822304260ccc00286d70e2a0dd417690e9103a10c420f8be70846000c0008041044e173c0d08087159a2a5c56184fb138101061cd87230c91005e03783b9122e00141ba8041044608d411982672626005c1fc80010ade1442020c06f0772245c002837506ca1afc19b80dd00764c4c9998041002a1794874847514f10d661ac8acc836f06dc54b4359800215c42ad8c6320e90bbe2b782ee8157095ca5d912c80df01bc05542ef800211448658b7b209d02ae17780aa869f0d6c3bb40ab86ea0bb405580dbabe602b68598a9715922a94b1f8ac2815702b408d80ab01220dd417680db061b07bc53a8a19152e27f42918aba81b702b41ad8777026604ac1a780ab01220dd417680050dae036c6fa96350b4e0a5c1e7828f0422097c7a88a1881b71b5c00280ad06b21c541ad8777026604ac1a780ab06ea0bb4048852b1e9e00641a0828f0c6e2f0457680db06130c242e8830d0fcd14ae5e98acd0a560fa656183f107d102b617683752be602ac0488acd143229d454b8ac313fa0bec365808d216a372c1f882630ecd02ae8f98d1f0e8202ac056826f017a004c12b452b962a2b7c6008c0d179a053c0468d9e8a172aec4fe83f1222913ce0de872c82c7058c6b640db8ece0ccc7a786d701b512863658ac2888f111c46f447d85221ea406680d10d0a11f224ac91711f500e660a80391809121e1f8918a88fb56fc3984467982a4f1c60d8c011c563012217c1730386071439643f194c20f0452543e79eaa0124a7c43038c460c0a176d5f305d90d5e27785d2869710e421e8af2821b192c3388e2f026604ac1a086410122142c25385b1224902ce08680b2827f37d409f43098a66177c21742ff8b4e380c3038f53005200541e74297852a0a5a175c6f30cfa17a4314867d0de639bca93872a8007192c002867101221b5c1758d5f25160eac1ac80030d7a1aec29c945b0c824394a0a8dbc85df52dc00242ed800a371c2ae800085bb1b7c90342db809a005a14bc5a72c6a14546d1858d22220a5c279896a852f3d046aa90e508aa033474582571845000e33880030e510a562d3963515ba527490c42818de619f4019425d8b4e44ac1e74227abce0e7a10dc5e91c4102be2f786f30cfa02bc313414b9c8205a446586c680cb096c7c64005abe60194aef800480cb0244005806502960dd45bb800515de471457f414b800a577c0a5405580aa292a0a5c00b06ea089c032814b000a29845258ac314322bbc10d8ac8844f052c002806500160dd412e822d076e2dd4862950904ee11e4140855d044d0a061408a450f4228fa140c64b0d9201544d78a5484bb00140328aef04ba293414b8ac484bb00140a586df0c961b24a7791a521dd052e00295df000a192c92f825d0122002c1ba8adf182a01945e68c21170a00145778c1b0d96052c60683310dce1b2c386919313861f942c985071e99097604889c9182e2e1c3709206844f29348818a62843f1dac2338bc48437176c365910f0e1a1fc43f294070e9106de5619539159106d6a4d8d0a827f0d0462d40db929e04cc140963080330e9400c950c80cb00141d589de800b57cc0024055a21e1c343f887e5111500fe2c9865f2bb900e660d963f180100ce2f4917d05d218a2017c39f07d600661cf81c30749001601c8005077205e400583750066024419f80190b3e09a41338261027e00bc23c81a1033e1d9c1b281df03ca0f948bb81f5008e43a44eb887d1eba407c7e98f891bba0a6c0fb8b2b043d00be2cf812d03ea02fc09681310e4a04fc16d84770ade11f200cc0050772002c1ba803301221b5c00c8479122e00bc113822304660d340db82950dea36e2017c00521d20f9c0054019800a002c1ba803301220d6c098812d024e11e400c8051186a114421184a103fe1e045f7815d04de3d5c5f24019800a04c44f7400580160dd40198091067e019423c81b50b3e09a413382610ece0f9400c8047275e21f40fa90291eba336c6ee8fd31f122fbc0fb800500aa40ea00cc3e5005e3d7466d8e431bba3f4c7c4901f007e0a6c06d81f7059e086c3cd875d0f82006488982fe836b02440058375006601940da822704660972168c3570929097611386d706ae0d3437a8db9228a1152113c4790ece06de1f2887d275e158a0dac00b06ea11e4032800b06ea024431781b50ece480447f41b587ca00bc0aacd49203e1224819406580160dd401980910dae0d6c1a7835900ca010c0fa80b7017602fc23c81550aae14c44a783411785055623b847d02aa253c1a086f52885055645e815480cb002c1ac83750066019436b8479228a29fc0d9c15d02b755ac5c0406580160dd4019835b04de0d640488b730dae11e48a28a7f22ca406c5f2832701a20b84648922e806700e400583750066099c13080650772167c0ad81a106ca245c0ef81e50e6a567a0add197026219b2032c00b00660984133826900720dd4048859f00ca04fe1db8f9480cb17a436b80650ece04fc36286bf066a0cdcacf87fb0d02527c0ad804717a210743c0845482b717a496a8023002a358c0fa8cff273a327a09fc7670b3e1b5c1b28713027e011c17781f5133a03c429685d3273a368cabd8454827f17a45c585eb0a7101962cf86d70086465c1a7835903ea02ec9da8065027e) (q (ReplayFast.packedGroup 6 0x44a4065434f85f618221a6d09121d90d062ed82190e910cde325897c866b176c962432f8a6e2064a498534842317c4108402180260082186c5e9065d0c262f78cba860b145cb09428987660a2217fc6cb228d0bbe001861a8207016408142ed8006143204ac6d3072501b604a806d26f100860108faa835b06b48ba42db8dca492a154c0ef05510b4620b8f608577192c34d42b58516087446d40c385163d5409883e7002200547a082ab0d86030c73b42aba5323e1c255429f8daa4f2a14bc28b217e533c5bc84e9057509ee6bc8d5a84bb53347c0423f97a2386a11acea5096e197ca2842338bc619343238ddf28b908b63608bf30a71089e64682268457079c1da8d8a844f079c7dc8942844711945a5421b87520f641be41b783d230aa0b9c593224d058e251909f2532217427780cf09bd05461d6828b2149052e4328304827f10142328afe82633d5402694f8825b128c84f8bef2b3904ae2968bc2824f18bc00040e38b0a44d2070c3e70ecd036e05986448187255c0b840b38d0a1a0c069404b80960ad2057cb8d1b8a2c64115834d0bf900661ed8688801709dc24884f0800b128c1554003800a4d44001800500160ccc1d58f4f0dae02cc00c8c31025a052c36b800b00060014379833301663d3c00c8c310d8e049c098851f00160ccc00186d7015d0066002800302562ba400280b30032000c37980e101c604ac061800b02a210d4199822d07560bb4a94920901b604fc4a28049163e2fd49ad8fcc8187000c21a86f301c2030a0a8c3e1167904fe06d81338cba1332095c09105da000c00286f30166006407080e32a52046c00585e90cfa314484f80490619038e001904b0015038600583331e9e000c8f5812b1f4d030e00580030de6404a00cc00b066602cc00c80030dae001437992090435006636b800300163d3c1d58333000a02cc099812b08c20a3c00c40b3800600140058fc300ca1d9a056c03b05b64cca005c00500060244175400380060dd472b800480071b5c00588eb0016183c002800302a2002a001c00b0dae1ff400180ad0ae2248a056c2ed01c6024409f80e301221b5c14b80ad0446002c071800305da02440008a7501c2030c059812b06ba2f045668a19088653fc2ef82fb0c5e1d041328fdb1faa11ec7e240b39a9e411c05940c3816e030c4d1823e81c302ec4d1875281671abc8bc8173070d02b60718003015a04cc00080e100161c4c0598533275e140c2e540e3801608d43a1800301220bb42b790cb19a6038a001c6d700060edc84c800a8007002c16887770006024400582ed027e0546338928a827f42cc071c0e31599005e2fd826e80071ddc04882ed002e29d400184a10a15038e50c848714e900e60a8872e802f0244176877714ea0fa4566400b802e002c09f803901c60ccc00b90d70ef63f0c176823502362b64048816308ce349c85993c5159a0bec43780b526ea0a7a0b1c6d715a504de8c0800081c7005c00595f302c6038c176813682c7005c0058039002e0bfc36b83b90e2a19440b1812d0c9a038c0db80e181c20d7a0dbc2ed04264d44113416387720d841b382330929038e01c83b9002e024482981312bc653ac8668005045a0d84a4488f102c6395c4728039802e00e4005406f921a2b3201cd35101220bb400b806f0666435c3bd8fc3023647cc186801700de1dec11982231e9e097417780171cae01bc19983ab002e3f0c00c82770ef6435c08d823504260bb404886d704f6357c85981b70072038c43786f9167202d4841427b84f60bbe00b800a84f71b5c0378333002e1dec1198f4f04462bb47e183ab02560d04363867b003208d417680911abe0d6438a8637061109d6232842480df005c037800a836f2dec9cc413f802e395a071c87110de208442485f90d56176c2948c7881bb13fc27d8af081b711440008c730ad22042056c36308521afc19a80e280df036c00b80ad06aa0cd419b806f01b902b603780db066e1b1417680ad1dd6521404284a917121ddc09bd3511b5502b600b827b01b60cd435f847d026e01bc056413791be0436735841f09e101be06d8337066a1afc362801700de2f741a883530852038e05580e280df005c72b806f01b60d541a98133002e0382037c2ed01b60cd436186bf0d8a005c13d847d021a04dc10984a100dd04de36b83670e2653ec32184290d0646ea086c4471cd5037609b804304e1036e9a882ed01b6037400b90d705da024436b95f3036e046c7ce812b026604fc377810d052e0c320dbd5f301ba005c1b18f410a2a368c119845481bb0374af980ad802e0bb472b80ac81bb0374099812b002e435c36b81b721761bbc29785670d8e0d0406094d926f906deaf982ed036e000206ec01706c608d41098e5701ba08d410982ed044f42cc037c88f108201ba06ec01705da2b0c61787490862176c4ed8274807342cc01c406f99122b22020cd951c1235fa00bc2ed06ea01bc00b813100820bbc0024041869e005e03783b916e601bc00b837505da037411a80411b550376037801706ea0bb406e4017802e01bc1dc80050122089c3b3816306c9089e0378017000a169c30383b9122e088c11983ce82c7169c30386c50d7e058a00bc06f06ea0bb400b8227046a23946d5422785da0dd4037801701bb01043bb8daa80830dd4472401786ea005c3b382350082) (ReplayFast.packedGroup 6 0x134e167829b00ee0174269913f09f6118a128cb3b1d3d00be1288209005d1be62a98a2a8a631b2c298425b84b61dda22bc52d08ad1bd600994a88dc315d42d943fd87fa174a36fc64f2b391b6e02294208d674e1456846158f4642dc30a444d876a3b1a135c26b114d0f5e109932882a3113422041318cb6178c1eb828b088205448e581308d631b9c1b693db223d1a66a2a8db68b530ed4a52453d8bd230743b28e608a3b573476d44ab8a7a3cba01dc6bd0e061af46d392330a3a145c28a86c50d821b5429692d52a56189c01d923325aa07bc26684ab0c8e1c541dd83af05d100ee17886bd1b4e48cc36286d52a5607bc28c85150e26067c01d81b928ee18bc0008635005d147642c852d20150ace3fc87d10fca3b82025c0850ca63bbc02584ab017e033c294404b9f4a0c84159804b07d21a8413e86531dde021475f8317056614748d686d300060ef434c945c8a3b0acc02583e90d4209f43298eef010a44ac70542b38ca6508431c869a8097194c2f186030ca63bbc042804b0b1a1474705404b864216243bb86531be61a6c31c82b30c7a021492d841f00a6000c1d38c5300960ef47058199025226f21d3cb53074d0fa604286531f4a1a6c8ed84e90c72496c30191bb00a616a42c483e90ba516a62d4858d044a338a354d1ad0d391a86329810486fb06840ce810928f102b67b085370a761464056429798b214e2100cd371a7615dc689404f80060de2022c0450d620ebc6f982971c6207940ef80830c96357c36f8c2b1a05011635883af1be6080400188a9009e3c9c14b8045002a1b6c5b49471075e084c7189515039a45b41be86a10cde48dc31786b318e6443c354883b188e317c7b38c4e8d43080414b80450006192c36d82770d423c8417a826328e2084c8ff8b69221e42743f88b0d16024e9c59446df8c9618f434d46db8da22b4c358c201052246b4a1d42978402000c1204163875a0f6414b82b4825b193c0b1812c8d5739dc36192988d13228c6db4683887e458a2c2d10f10e2217c40a823481ab035486c40a5898e1e4c7c9819b0149080e2c282028d0331fc642467b837a06fc4a44675957a290c1e48a6c8cdb568c74246419292441c2d680b285ab0b54a9545eb834217ac0cf437180220dc2172c2e5220d18c62aa8a0c8c5711dc23a80bf1aa1189628684748c47015c02e8d348c3f2a242328aca8c3737248da87288c1f1f443584609a7c228622fec4ef0c6117ee0128011048117e6879881b0cc2547216ac4eb0ba507ee0fd82d5235517c61dd954882ff01046bd847b02fe3ad40bf8d9b1c1d037657380dd15f117be3bc8e9e8bd706e4a9f422184420b022f2c6d12159177e23288068bbb406c9d784c48bab15544448863104a197c98c92568b7b10c410984408b6b194c950930d1cfa00aa1b3c11f1c4e0d9a2d8c5e3257d15f618295931c4a503a2b4c5e3213d05ce366886310e2197c41581728ac716742ad455faad64ebc300455b8b8a452c74b45578cc243c2298c6cd0d9e2d72295cbd1099114a63258c2b0d35148e24886468a23228c8db44e1a4161aac27040f7813603da286d3fb1891142e0a791a28a07461c8ad44cba7f61aba25bc7130825128609793310a7109d610c827486eb10f41ba449d8d9649e224ac43b210a565a243c5db05fd119e228862e86eb11943748ea10bba207c2c9884f06ea1ca2230c5090dd221a2223c55f0dc611942ce85dc82e748e428481728887167496f44299a2a427c8e5815f1a5e071425c4425943e279c5cc8a2886cb0864961938f06c9105e10c8364809f013c12044058e6a18a21b2c6cb06c90dd632f8dfa850b0a141ba43f9801e008c22b84ca87db020cac243e981ea27621f3c1df03ca193c0ca84c9010a127446143cf81b21e421d5c87d1fe10dd6251864f2c6d0a163848be283ab193c1d791c307550696051864f19ce0ed4142943081130ed432784692aaa02243b081d503490d964478e050e9106960ee81e3034a193c1da90f906ca102a0d2c64f076a43e4234837519f1022636d80890c9e0ed420690f903490ee68a8840c8327131c0c985388737197488083b508d20c0435c839b21f242bc0519161294204241dc940d213e1c9c68a439b876a0f649cd92ed25d22e4c39541a587b20f741cd809906ea06921cdc3b5073606821dcc4690e5a07140bb858909910a160f181dd062624cc142932701a50a5e14b8e888757128c9dc439ba9420424a1789d702ed0e4e3db932123450a3e1478bd4844f08ac1138176870f0a2c9e443758c9e02cca5e4367829e485a1b2d00314ee2d248be43639b7618446f34361a05218447c4435385ea2642184c8ed213e1f9432f8352855309dca5840a1875a0a2c06594f9061201fc0508b5317b217dc154435f8652084c1a8403f9f4600fc47a428f851e2f621aed41b00d9070632e8d8f21be1ae435a81c0864b197425191450d6e1ad42c58591213e071471e8c2a836f15e46bb83b31abe327435c86b5036e19d40e0946307da174a188c3112c32078420183248623174c3389619255a16ac49e831101a501b62519299217e1b0403641c1851632b47c381c107a90aae14594570d0200ba0dbc1e1036d05c6199828b1cee0aac4ab802702e10d6e027878f0269084619c821086b3124413b864686ab424c3e98e1886a7228c7d14351995a)))) (q (q (ReplayFast.packedGroup 6 0x57e26b844702be16c4516415f946a1b2c26d8a2f09724aac21295ef02bd136e337853c884b1b2c21244d7888e1b5439995530efe2bbc25cca2114460c2c51284b9146a195436a8a2f08ca135c3bf85dd143e0f141f2902889af18940f790e11e7112e632a88b72bd228cc2b38c412ad90c2e256830b145602c4af484b914650c2e51a9303144612b41858a2d09f21c9416d865f077e012c3d144af8bc64ada052c4af144e28ac511856b014a111eaf48a32814b149445092770cbe1e0c5178447087a0292257ca270df21b9438b947b145628c42578a2d144613fc3ec855b1466126c51744af94621c5ca3d8a271456360451143e99456289436584f926064cfa185ca250be60c2c5168a252bd228cc36587830aa20fa45138567145650a451143e9abd228cc51283e9145a57a451987830aa21c5c36584ae89730fa45178a2d144a1b2ca7e8a2287d328b43788a2307d2289421d8fd68937288c378849b144a12e46d38093144e1d1498a44b99446126c5128a2b09f24c0c24f95d11469127e392865f0a39126e73e865925c90f9e2b384b90dca56542ab42f1abd228cc89883e705e257a4519849b0aa2159c511914f144d126eaf48a330da2288444a849b21260bec5009547143e127c51a93cf09731e0c517449fabd23b14519449b8d964ef438643e99b4e289a1f3d5e914661bbc3818a2b2bd228cc37786cb0aa24c7451143a79456279c5108551131d057e4eb85151e8201240af42f185e228bc5a2875c85e3288c5129597109221fc17891f914650bc63778a210c162894acb884510be0bc451886710e06159c27b42f189f642341788a00861754e451742f1945e4f44a9c8a2c859713ec1658a210f3613ec3488a2f086a28b4365843b0ca217a42c242cb90ea52cc51783bf0d210a9e3648cbd0aba288a143c28709b6138c82d4287a0ae137483442838e521194a8e4105a826180a058cfa5062e041407a80b10ca61b4c14185e3228a09e4001925b261a4a441f384450a520a1c1de81bd03720a9a082c5e301621b4c8a282790ca6174c7d28003062e496c986929106420c8c2228105018e14a4590800d038a0a1c1de82a78c7a0e9a058c0b11f4904ae54b948d13f902c61f480b08017053c00540b184f21e8c3398c43183a1e8c32985e30eee191c1538265235a000c05886730ca6178c30085b7230219c4ade8777008a194c2f186010256159c5b887291c7d04ae3bb86530bc6180402982790da615bc96e8b5302550b1e32586a928b90ab6a0b8db2850f1954ad2409b8e221ae41d240118946195426480110caa026c8aa959d0caa026c38a80ef0e75026e32a84c90d6e4ee40088655162e5672008c655075a0bc40088bb5062e0a1c16582c3013612e434f4287802219541d687151be654241788287055a1322143c3170d720eb45b68655058e542c04d8b210d39004617883ad0caa162424d80110e2a0eb435c83171db248ec1d28b2501360a1a008c2f1093e126c2c48085075a1954012801106762fd476c83a5164a0c2c04d82cb271200446f9876c85e3397c0364287875a195416382cb27120a1c61342df8cc64d14760422da57e1124a73822c83531b942ce85090aa61b3487390f7267e21c496f91930352039c41584d705be2f842a6423d955a2a6caa68aaa8417167c86181988413167c1be415d82ba0bc412b8025041608241ca816f11a60e7a114c2310261063e2f19299045208f4a6384a9005501260248109031e04d233cca1d0caa4a2c36888b70f4228d438a86790ec219ec95647a18dda264417a928b0cbe122c1908a20813f154404f479b879228723aec67d0eb91dee2f08601049e555a3aec8af145a288c0d7c1af144d1bf6a5b8a3089ef28bc51392390b264da4413875d1445027e515809f1ab228ca04fc093144e027c257c509145628d4a3d92e112b64a1c32f8a31014b4a44516409f8da228ac0498e5710ce029450f8093144e22dc0e690e1013e0ebc5148715249a05a47b6934f2a2e009471186370ef502965158093144e2224887909310f202946db932f1469027e51586f9013d029627b86fc813f21c44198821250637dc218811b0b2a474c8439133029a12442578199144a027c04c80a48dfb28cc37e8a1c8f2f330c433424180a611520cfc3bb0146067c11c402980520054120476d8eda4a123c9cd231a7d1e4617a865f24a51e3e1098d0e8e63562c3bb46dda6561dda245c3c924a5037e36e873080af3e6c83c861120c100d602b848b01be44f401a4771989a16ca07ec3bb284901ae07e817b0ee21d8a01ac03500d5131ea2484c68f031bbc91c8fcb0e550e6e37583c90cc2494a180d6031105077632e839b060244040f181dd0d6a02cc84f419f833e09dc7df477b99c64fc401541f38cf607ca3bcc2130ed70bec94647679cfa382c5a7476198861cea3afc6f10add1d762aa92568eaf2c9425c95be80174d7c3e3882d23361eac0058b088b7b45cc2de89ba87270eec367888922261c348cd81cd07250ffe3ab811b0f6e1f1c3e4919b0fe20ffc733475781460eec8b0819f039a56421c9c7d107251d4e159870c870f0e1c1ea47498d9a1c323a1d60323cd0e0e0e69376859b197c16683828e631bac3718bbe8e532b9453d472784c61c2a336c66d1d051c962ce889324ed1c8e54c8acf09fa2af2383c533285d) (ReplayFast.packedGroup 6 0x6c45068215109620846824215887a49642fa8a150bb21a9435686f11f2e21d4730862d1436281c501865f04860f24a23871c8363000400b8a170d9e159c0af8a1514060cac0d888430f8e496421892a30a7506c637485db0ffe0cd450d80390e7e283a00bc64b0002005c26d8a15119a11948038e0d06ee06c450d86ef1d8a369c2a88375141906c65038a030dd20f241bc40178cae06c400b83bb08d2369a00bc5f3002e159c19f832f0d7a369a0d8d4f3002e44142f9845100022a2c36892bb0ce221f41f2901e802f0c5c4c8400180022a041798a8515420bcc5428001150252dc5448a650006029451d80170cbe4a42000c4b90002299417994f31509000600180a509360fbc2f9800115120bcc54288c90426000c0528219042a28246c8910514a221f432f8a3b065a1b9c8eb81b124a603943ba93dc85e711e4135ca3b073609ac8988a8884d70e6c1bb88751506122c504865105e60ecc189826b1501122e1cd887515060244052832b0d9e1cdc7898a808737299451d84d51512000c05286cf07361d34541439b94ca000c0528a3b09aa2a241e484d715024284504839b05ea122ca2b8ad50195122e3058a650006029451d84d515120f2426b8a81214228241cd86e706562324528848b223606c49ee8bc70d61122e378865109ca17a4368865f01aa39821cdc65107921b9c1cd848b07e62a0c32f87f10bd2515c32187dd101a294226bd3d114121de43bb44d59476000c05286cf1e260002161c6cf1d62116438682f504261f94a3282c2852b178414a40178ca61b9c195911b1f46122c109889d05ea4c5c3eb953b002d12e600180a51412086424dd27b1475119e25187711a290d8e1e587e885fb443c44d87f1111e1f5c1e4929307ea0bf41b144578de21c042af918084f313fc2b1413184f204c2210c42108ad070614f81c0822304442394021804a0082223c67f229110961b88e36847f397c11f43e98d9e219a1f3c1d30d310e9e1d7839e86f338cc3c886a286c70cac7d188f524f643b427181ab24c90d66163877686932ebc64783c918210c2e3a388131092376421d85d904690bce1898799046213520fdc14f0b023cf20d8cfa311361f74abe81b1211622743eb848b288a475c07285a303f50a96378864d09ca1dea14ac6f11c521812102c86d06b23d6a0c7c88704320bec15286cf040a0d240c093708263063c09841eb9ca6122472240e981d21a4a0f0c6f12246194c82f9557083a4b9201cc5a71cde00e209bccdd144103d61b18df0807325ac70185a701ea1cb439786bd1ada06e405980f50b4e1cb435e858b20362524001803903c203c41bc813681eb00e407a81eb017a079407883a72c5e45c4000829508cd07ae0de81e11c06169c0f58a7705e613a41f383e283d7169c91c800303c20de4b1486bd1ada043c2c5901b1c3d03d60f08e0301ea0c2c8d081bd12220fa4b148e4103d50fa60de81e10b4e13a41f3c87703d50c2e07a85a70e5a1cbc35e82e70b1613a4185403983c2169c05883e701ea00e473d83ad23421cbc1738e9b2b320c2a01ccbe500710f9e0f085a707ce163c2c586bd0e5a45bc27843e78b4e0f9c0f0872f2c521af46b6916f28b90f9e70184e90d0a2c8c14a85e30c660c2c07883a72c5e26f21d3c00303c21a9a185ce030b4e276453b92191ad9078670185a7061625ac0f08bd703d2034c342872e861725ac06785a7131a079c25384de85e31c6c1a142cb81662b8a153c6cf10e107fe00180a482e751fc95240a5813e001415391311465027e2238095812a288c04f8a2d0cb2001437786fd014a11244e69171145e11947628da7045a33a41d340a5814a28bc5138093012a288c0028a210dfa3b142a881ff059617940b98a008597025404f8a2d0cb238349e883bc83ff025400286ef0da21bf4aa385d51401029604f849b1459027e04f8004812b001404a8a2d013f027c1788a30813f52dc0024095800a1bf4002868d054e28cc37780951b4e126c511830322e245745174095812a0a9c24d8a32812b28941538a33145e02540028e5706ee288404f8ec4812b00147628567144e177c5114005814a28c451a8a23088e001451584ff012a28bc378947b09361b9451683e921e2197c32785e909ca06be73081ff21b1025651a8a23014a28c40028a2b09fe4c0c2b14005888e288c00280a5146228d42b38095145a057c51781af0d7a14d42188f7e835f111c05280050ace057c50e8a2f146228d48868a2107924eec70e415f8de2369a04ac005088e159c51180a5146228d445b83e70afa13ec5124005812a28b45138005144a10fc0528a31144611449644095814a28c40498a3502be28bc33080951442218c9e88a00812b28d404a855102be28bc37190db1c6a28ca0afca3502be288443a89c91465057e21a8a01014a057c5184095800a28940498a35014a28c404a8a23059628040d78a2f10ea288417d93cc835f28d40528a31012600145128a2309f6289c21c82cb140226dc4f386610d22218c1df8a2106ee393c734415f85f6024c51a929314390256519919f143900160498a350dca00145198bf1100100165118005035e28b2002ca271446126c5178465014a28c451a86610cb215542af900720ca1c0470687770a964f9404a8004814b28d40af830b014a57a433c8a3282bf057c185c30b1449)) (q (ReplayFast.packedGroup 6 0xe41ee822684f75004052426b85620e8a075d19703ea03ac0ce41f19d7607c20e8c3430149073e0158ebb02690726abf8e14835f144c40c8ff70a6d06b61ea83a082234d1408886c682fb09ec8f4416f8b964ebc1d8412d8a1a4362080c911133d03e60fa80470a71029e2d684f32559023617382e480bb19eca3b405993ca281c0e98a10806b014c17640078b3a04b427e85bf0dca12b40d786650cce01744ad9193101e225c1e68889233621c440a81d1111a1c5c33085590f1601640bc837b006a02340be8f010c323a748de876923c6001c080827f071100d625684bd1bd600d42a48d6880b312b40bc837b1a5e01642dd84e709d6029c0be84bd086200d4ae284b30a92355a053c0a701f2186477c88031de903e674a88031d1d029e2a087691dea03e40b74059895a07140e480a71cba01645f08769030a001c080808d2acd029e0bc817b02fa06b46fe80a71b0d017609684ad09fa06bc33386650b7e1c5c13585b30aea0b1c0e881cf00ba4b042dd8cd7038a07241e58cb9035a32c202ec4e709d633ac672807d00ba106424c42c78e2e16fc135812d09fa05e48ef8cc084d704b427e859d19e906be2ce86e50e2e16fc93b92df114220fc2e48cf502f234bc67d84ef0b76071465c817b02fa32bc0538ca8825b0bcc135859d0dca04b416d85e9088e0b1c36581af25bd0b1e179812d05b609ac22385e9058e2a0427f85590e4a06be32f81ae85b70b6c1638abf0d962e64556412d85e61b44135864f058e1a340bc87170b7e128c183812d0d821b0c35d8d1508ce34bc27786df0992312c32282af08e10c1e25186d10c9e17a4378830708510bce135864f05b60b1c6ac87170b7e2b242f482f3094610a435b86bd060f1b1428a8c4a85e735642ce82f310762b0c3658b9925c6311a179cd59105e4da470b8c8285b70b1c24e823515010b1e13582c7079635642ce82f309fe08d42ac87250b8a197c41d882f1c2e0b6c2b4851d174d0b6e2b48baa858f09e415c82da84f31564000426b84f20f9c13542798b3a28f4ab9889b26d22a42135c27904d60b1c5f684ff0ab2127a163c87504d509e66ac8a9684d7167413c8c2910f609ac616427989fe08d42ac82db07962e7211ec6f10c2908d62ac82788363052c11086f114ba28dc11a8a5f0006029410a81b114b5085611e80af14c6052c11086f114ba28dc11a8a5f000602942ed82150cbe441434e8f21140a0bd49478a4e842b052c11080af042a1bc452e8a5914c61b6493b889d108e184c156c465000108f60a582210de2297411a8a5f00060294329865714b60d045024221855a296c11e814b0442136c52f42218d9608842a8821514b202bc531933f057313fc00042ad847a085452c814b0bc20ae452982ad14be000c05286cf10ea265c527834f14090ab6156823c857308f49678221042a15aa11ec14b14ba08d452f823d14a6195415c82c7060e296c73e8da50e0a00044f5821514b2293c0f781d324910c1e0578a630dc6085452c86cb08850b1e11e8a5314ba0ae411082150ad608d452f814b2aa6281432a952f014a02bc53186e3045a000413a8a5a8573297411a8a5f0cbe08f49458a52847b297411a8a5f042a296411e865f00020d6424a8a5a847b085452c823d050b13e4000423d842a29640578a63044215443924235842a29640578a630b3a02bc53182210aa2085452c800109fe156a110c14b0442436c5274221946e085452c80af14c6000c05286cf24cd08561108a5b042a000c0528001046a10c42248a55054e208487542358442402c52d4221842a000c05280010296088410c841721a2046c218843d14aa159c29d42218036052a10aca530002088452d843b0006029410a814b10de4b0c50280170ca20c2c52f42218002294c10a80af14c602c42f1864d14be13ec437955d10261d1c52e8ef3046902be10a80af296e297a057c001015e295444791091a0a43acaf58a5a815f00040578a590072295c0a585670006174428780a50b260884529823d14b60d9400d423d8ace36a2110ca5709f621bc854922d0922197c3d18a5b06ca0c2c3288a04842b1b3c0ff40af815e27ac2df814b042a293c0f781d30f2d0856898814a815f52dc000855914be052c377931d02961bbc36586cd0d9e296c52a80af014906c63bb8213296e2a841638a632b96293a0a5ca611caa28da00dc01b0cba052c80686d12a8e0f94368865d0e2a3adc36895470072179437783bf000217cc3678ec51b4e154411e870d229e1f9452a850b13e1052e00d814b1cae52cc36895470755052e00d94b30da2551c32e84ad0e2a06c410a887d1a92052c6ee82af057235347db8fd3198e3d7210ac00103621b44aa3833f0be61bbc883894926ba03542d686ef0da2551c32e8da707f218bc183837128fe1d6c260863d044106c632e86d12a8e52cc38a84ad0002167c133826928ea0984ab881b110fa50b488341b19eba40a47e98ddd1d0e3e2423181a3034e1414796401b802e285c10a845d0362210c3ff801b142a176c49391711435006e0d8884d0fa2212c41080010be60cfc0af8a0d0c62280c6ba843d262a006c6038a0b050a283a0d8c0010da206c450a887502be281c5068631140610f4284832b25063cc42fa8a0f13ca176401c932d1436282c184877f140906c60009259087a06c450642158002) (q (ReplayFast.packedGroup 6 0x245436582a31b0a2462151c8f7053b1b4495d4235816a08d40c2427d816a0eb40c881dd046b241c0a087e50d11077603c807b0f7e1e148cd8f3d1181064604d88c6830b194447b86d1016a026c03c8077032224244c28d6527ce25a449d87b50fc61e2c69681851301064632888f71cda194447b80b50322241c52c93e712721b3c03c807710e215843c58973030b061408d906c832301e403d8f3d233643540ff4141816a026c03c807b120e3cf448440f588b60a8a05ac8f70136077405a83af060d02d607a82c728fa01e403e807700f60f940a080b5124225ec4a983c91dda3ecc6ed8191205a25dc17d8fd105c258e205ad47d058e03d40a083e50da201e403e807700f608d449a89670782521c7768ddb0fc2064405a82a11abe278211ac2c701ea05041f2807d078a335403c807b2191050603c8969131626144aa91b30fca228caba40f580f203d42c9827d028225a44aa91b3239a55ca0a0c00304fa03d42c9807900f6050449c8235126d0506a3e80f50b2609f414e8141118201e403d93ef1b061b8c3738213043223a431b927312c10a7603c807b053a248213ec2c711f9050616380f504fa01e403d8141131625ec1f2896707823b3a0a0c2c701ea09f40a0896900f201ec1f2895507963b3a0a0c2c701ea09f403c807b02820f944a983c91d9d050603c807b078a0f9476740f5858e23f446082c7028201ec07a80790dca4fbc03d83e512aa0f2c7da4141858e51f40a082e50b3a23f20a0c0f5058e0b9c0a0807b1f6d0b9e16383e482831c644c5897b0782259a07ad47d028218fc31e82e9277e0ba480d80f4828318dc0a086d10e410506184863d06120b1ca3e807900ee01ec31b863f028236747848f010d36506476e868f13c226244bb86e527dd050603c8f03061218fc31b947d058e05041858359138a1b2c173414182821a6c2ce89e08283170c27e832f0282262c4bf8599213e260a197c925126a427c2cc8928828301dc03d8140861701e403b807b06150c2603c807b1dae0c2476a430b930a273c52c892d138e3cf46a182a0861301ec03c8cb3058e1b4400182e71b1a01e403d85c31d52060c0fc42e780f201ec4c289cf21922962172c07900ee01ec4c289cf14b224b44978f3d0dc61f8447480b509b60a844e342c7a8fa01d403c807b058e4c1417282e7129248e431c863d1dae35f453b8ea91b1a01e403d86330ce2506476a8ecb0b86261449682fb138d0b9e163947d05ca2f2498286ef0da218f488381cb27a65252172c2c726b22524a1181c307c50b1e001947d0da20b94163807900fa3bf2163c191058d0b9637786d100fa01dc03d8dbf1b320b944a491070b7218d431d94fa85cb01dc03e807b1b7e45bc6cc42db9cee0a2c19d83a307c20b2a151c00312750776a3e809b000602940ee81c0853b247c11ac6e727dd07761d7807700f6231c45888c10f6a1f8405a88c5054205c647180b111dd050615087b30171026e0a0809b21b6159c46890db0aa202440b888ab076a07060c18e0c82e304f43c390fd2212029408f892a827b01e403b8d2d0149026e173829d1236026c498807900ee01ec19f8183027a0ea44bc87b50fc21f8c05a88130f16231469689d5136a07741518440827b026c498871500ee01ec36b870f0daa1c44369894d136a275416d87b91189026e14e891b00ee01ec1d9829f0ca226d416d87e3046a25e40e0828b02e21c5436b809b194e25340b6813d023e32aa0b8c9a7123601e403e8077137e1eac41a878d1a5a25340b880e10bb2178c10989d5087e12ea16dc29d123601e403b878b1a5a0dfc4a6429d80ea01e403d829d05ca000c4a693cb0d6a0b6c7c38651070d0b96498807700f616a44ea8003129a0f4c4b2429d85ce25940a0840f05ea01dc03d832b062624c414e82190b52275211ac7b505cd05060a088dd11ee436c2a8807911ae0004287859523a620c44149127065d06b674087b4828305040d688dd046a000c368830905ca42ac45543098752060c23880a511a201e403b9094846b000c184830b14b225ec4b68235065f21d4474430b85e60292184ceb913c2271c4bb896300f201ec19883cb07161f9428840f591d20c2403b807b1b8618f407a430980fa01dc6f443078da21c54172c003030506b6001894d05ca246c4e5830703aa269c0c181ad11ce27720d6c169076a01d403c807d00ee01ec76191d90d7232d465b8ca309ce06b431e92b0860f0c1c4ea8003129a25e43da919b11290c1e172891b28722774001894d0d9e272c03e807705e625e40ea8d85134d0bce03c807b197d0b9617282e780062532172c07900ee1b3c17289310e1a21c42b0878d0f7620544da818503ba5162172c6cf214626d44488141139601f403b951113ba1fac4d3807900f60d7416dccbf12f1050603c807700060b6c898894d05ca25e43da87e10fc602d4409878b0282246c6968185030626d408d8f4103ba1b5486f893083bb10c403e807700f623144ea91e50892269a0a0c003129a0b944bc87b50fc2204c05a807700f60b9c4ea88c5126207740a089a7111a2772173c3b500061b4c16342e580060ea41ec858705ca246c0b493b91c820e8c31e872a85cb253403c8077030611c484a89b485b744c44e542c783061c52158cb530749007e007801e84ff55345ab843b2b2e202c84042279c9e) (ReplayFast.packedGroup 6 0x462c1098609077e11040a88445051d01f603b864f238101de00180a50d9e23e44fe807d154a04145668107159204c4561818f2b42530c50c87f90fa2084c03b8350826301f42d88aa4820f01f45528107259e2b0a083c105159a000c03e8aa513fa02941f788f9031e568450c87d1075a58ac03b82aa820b01f455286d50006029436792bb143212bc561870d0fa2026e8f48a4a80fb27f400180a500fa2b0c92e883714321fc4a25835f137501f600180a5023e16f2036c3ef000602940368ad100722aec0b8814b00fa026c552817503aa15b4082409b80da2b4403e809b158600e428a8571281d01f60368ad100722aec54b81710296026c5618003014a0fbc367810702620cec027807d075e05a40ba86a1269e0e0c5664131954a01b4568803915760fbc00180a518e615b4082806d15a205c40a58039000602941f793552726292a083c06d15a205c40a5809b158604c450c864d0bc600e400188f90a2a3d643508acd05f6060c5a98c5b0ae24a6c08341839e1e1c249fd410780da2b440b8814b00720fbc00180a51c82292c0838dc082eb00e4639417181362b0c085c0030e62029204dc06d15a200e455d8003014a1b3c04d8a9702162564552410b813601b45688039000602942f98515021615c429b811b1e162d540a5410b80da2b4401c857113fa026c0368ad100722aec00180a51ec20b440d7811b28ce3344768810b025639dc78581b0813701b456880390006029404d817103620cb49b5912082e300e42b885150be623e484483051032488204dc06d15a200e455d8003014a0fbc55282e318e615b456485090bb61ba404d814b03aa04164fe81ef0272252a04dc6cf241901ee08d819e80db000c0528105158601ec566817113fa063c50c809b02961b3c47c806d152e223c8848683154a14549b78213018505c6082807b159a026c0a58003014a2b8450c86090ed6292a082c6d30136052c08295470136052c098810580f62b3450c82fb020a0fcc0afc3c9149504160019373014901ee04d814b000602941f786cf11f2004454b815f01622aec0b88a190e1a1fe43c6810513fa04ac083807b0f5a061c1df814d2afe14540258590820b194c1d781690e12178c08286db056105c604d814b002204c40afc09b0296004454b8003014a1b3c561815f14320eb457089fd111e4424341950f1549057e5618003014a050610c80b5816a03d68f38a4a816b000c44280a481371c5c00180a5013602d407a8acd001a04f6304845881eb286400180a505f61fcc10987770c1102d604d8a19078a000c05283ef0d9e129404d8a190006029405a851501ea4e4456140f5800602944fe82b3114602c46db8aba816b27f400180a507de2a94abf925d0b822b0c058810681370f1400180a5065a02d407a8aa50136195c00180a507760b0a07ac0b50daa07f400180a50d9e1d4c4fe40b58006029456680b513fa0acc45193cf159210d4070d5a1158502d61e280030726029204dd44b13f901f609c81ef020e072203dca75020e0fd203cc713098626c40d081090e0d01de3628329068a046c357946f16a501d609c86d52945001eaf4819100ea001c458407580ee000c03a80a511ba1b3c7d64077917623dc03b807900fa01d403d809b05421ee43c58d2d11a2057c47485670f62424c7af8ec511f9026e45d817100ee01ec1e9407d8006026c04f403f8fb6473a003c0b500fa001c00180f501c200fc48789131202421c0c188350fca1ed47ec8906807f001c46b809b118e00fc07a88f711ba01e403e87bf03a61e143c5882d0fee34242bf40f591ee001c03c807d01c2159c2e8859301ea20d42bf88d681eb00fc001818311ee1b446b287e5015e1ed405240e180f201f407087870f0a43f44168d0d0006001c05a890f128e26ac08f8d7512b9038600180b5115604f4468403f91fa4f4400388d7007e23dc368942500f201f42c188350fca143c04d807b076e0eb407081fb042a25d2070c93b0f6a25a201fc03f1066038201fc007016a00fc48740e18ca223dc3f18e6d028100fe03c807d0b05001e0ff80e1007e001c4bd83ad067e070447b40e191ee1bbc19f803f0da2060c6b2822080eb02d4455403f816a00fc00182f3120100fe00388f70da201d401f80e1139e41b408d81ad02ea2542070c03911b900fe03a807900ee00fc0018039014a33c454e403f800e01e403b89b901c21f8c3c58d2d007d038600387b5007d01d60c887bf0f0a466c3da81fe807f000c4a84007816a026c38b81850b7e00fc4848075131203841ae800712d1038601f809b00ea26240c2897f111a204c07a4075813602d401f8909030a09f432888f70da201e403b8471228a26044bf807512d203844c388e1047633c449d40e180fa01dc45f4075807e026c47b86d1030a09f48a2897f0ca211c44c080b5121201e403e8077026253d44c388e9087e176c2b084bb1276084c070403f830a23dc03c807b00ea1efc3c2878d23363cf401f82352b420a8c0ee829d12e907760c28075046a04c40ee42a392ee04c44e94235807e01e403d818500ea1efc3c2919b1e7a09f42df871711ee0d74a658976807f01e403d818500ea1efc3c2919b1e7a424c3c488130f1a1c5c2df807d00ee1facad0823506ba00fc4a9423592e204c44d24075830a02d403a807d00ee08d403681311216))))) (q (q (q (ReplayFast.packedGroup 6 0x36412587550f2a075c2e1806d1d3d01be0d5818101b2092c3aa879503ae1d3c3b9803700d221cc2cd83c7023901b60878f0280cb001c0d5818101b2092c3aa879503ae1d3c909803700d21d8c0ac83c30b2e453202ac3f30ff23ac43a48124809f166c8a64045814a4f540e8401998d60cb41bd82dd18e20ddc43a8c6d1a1e1cdc1098b31062652cc89d81bd1cae457c136400d8dce2502005c6cf134100260058ac3000602940048731036100260058ac30c9a002493f8a748017002453a8003014a1b3c2f9800d15a20064525800b02960ea41ec82b50c1246a2005ca4b003227f40068ad100162b34022867d1cde1bcc39583bf00aa013c54b4055801a2b4402286f30cfa1cac1df8e6f0b2600644fe8003014a0c34171914304ee2ac42488e67029e33b2027c593000602940278abb007225bc558404f8d9e13f444b8f0b2b4205ec3f29486808b292c5648003014a0cac00c89fd001229d439b8a190766194400180a5065611c4552944d0a12183a00cc003014a01140d8832d001229d41da800d15a217cc47c8019009e18240448a9700aa2b242818b830236556c55280ad044e15c202ac019008a002453a800d15a223e42f4867d1cde1bcc395955b133217f42739542809f00640048a75001a2b4447c8651009e39bc3798f170511013e0048a750ca252b4552800311f22b245c181a5152d00665258003014a01140068ad1001229d447c804f14321944a568aa5034a2a5c21f8019159249642ed88430a12093200cc65100321bcc032857b02263152027ca4b0006029402281b1065a0034568800914ea002c56691e90e6e1f343e38ac91026466c33e8e6f0de61cac1df84012346399c0a68277061a52c42498a970e1e26c4248825d010e51b43f58039157501160068ad1001229d42f98003014a23e41ec8a4b065601143048d0f02a62b22022c3d9076a058c14588db16f2025c1d181c50165003600180a5001a19442f9860901690036525800700162b3438b80090006029436788f326d2217c44d800d0bd22b240378e97193655741a080e8801b4da444d95a10fca00340d882cd06c5003600185f3001229d4006821323221822006c00327060292005c003014a011450c800b02822b0a005c00b1576003454b800109f2178c0068a97001229d400180a50d9e265c92d9439086204ac4d44045801253cc53a400d80162aec0048a750006029447c800d0426011430483b306360c942bc80cb2bda583c5588ad1036227f45528c7306cd0116b01800d801a01142578ac2808b002453a800d0daa4f2c50c8003014a0cdc1a08ac8801b000c052800d03620cb40048a750002002c3258aa50ae631cc0228be3009e2c2c4fe83b51be61c54664928519c1013e218900b07010116005800914ea31cc552800d03622aec00180a511f20ecc1928579034a2ac4568836713f900360048a7500162aec190821b15a200443598ab114964aac639800d0006479c052400d8f8e1f3c849883f02ce171c1df81cd2485002e0048a7511f2002c18880b11586192c00180a5066e1a6c0008ac9036e037c32f82751431002e0588ac3001229d40018a97296e2b4419b8ac90642000452595971086466c00582130c12032c8ea880d0361002e0588ac3152e000c0048a75066e2b240009597109a1f44a5b8ad10dc6176c0528a4b065610ec17f864b001646e40d8400b801229d41d484710a122a92004c06d000602941f786cf00122a5c006814b008a2b34447870d21fa1eec027800b0eee084c1a183292162286417d84a52106426c1df8277074e27f2005c00b1591013e0368009001a052c0228acd00060294367870d0f760154561804f0bd242dc3bb84f12532084c13b9083143101562f48003014a1b3c0368009008a2b3438687bb111e43f4006814b07de17cc02790b72532286430484a52106063c1a183bf04ee27f419483a6809f001c3058003014a1b3c7cb8ad105fa292a022c00d029601b40048003014a1b3c0228c1d0cde53d485b8a19111e43f412c809b15850116564800d0296000c05286cf111e43f40228d91042603d2022c06d00120114005ca9700162b0a022ca190c962a5c00180a50d9e178c3bb925b042610c41198205008a27f2006c00d0006029408584590c12194410986cf009e563402a404f8006042c03680a5158611643048651156256840a782b3197e0aa4568400d80122a5c0858ac31592002ea9c8a868013000c05280090362116400481b10016084c1f8806d156227f40a78003014a0cb45dc8385023655fc3f2900101c1002e004800b07e206c400180a507de1b3c1ff84a51431002e00481b100da2ac400180a5009e01dc00689fd095e002c5524077809e00243388358809f00240d8864f00060294561804f15a215e430491b90f9a19dc424915b1591013e00481b100da2ac41e2804f231227f2027c00903620f1400180a507fe04f2004c00307de01dc1d7807d159a37cc004828b008a18246af804f1989002603b807d159a0024564810522fa516c051815f15a1041635a92da8147197c3388ad10dc60d4c929407d80ee0ebc327806d1562000c052807d154a04140838a1927a2028c499823915860bd4a18924f2b41041e367918b054e0efc41983a3073e053436185230f55041603b83af0006029436788f904ee0a2c50c82fb213a) (ReplayFast.packedGroup 6 0x30494b82ec80ab030485581e700f1002602a800901422aa4256808b21b615440008875155a1254555870500ca1bbc55940a18116436c2b3800900024ce454d407da0e20002004c08b001210b45464065811600445548aaf151a13f42b18725155a197c11e405594d601540ff40618d9e028202ac08b001201945078061156601f45558a4100220cac55782fb0186084c805805508da09dc05792cd0219018607e8065141e0864071808b09b62ab40308a4081fb0194507808b1556030c520801104261dac55740e3955e1dac520409f84ce1dda039c0c10efd019606080fd0011006606080fc801713ec00040098006019404f8a6b0016283caf48019001201cc5558011155e27cc520800715663b142b38a9b0206266a005c06514d657a40048073155600445578003013e1b3c17d800b151a4f34000400babd20064004807315560a4c46c89f30006038c54d95812bfe27cc00180192bd2002446c807315560a4c07195810cb2019404f800b1ef5038e2b38449281e564c29d85190dea3112039c0650006027c52092b500e62abc0018065013e57a400c8017001101ce0018065013e29ac52095e9001201f403940b9887a0002039c007156501be060842a80330064045801100de01f4555406f93e62904032806f156601cc1e8891c81430184051408babd2002200ccaaf003201ce0328a6a80332aa400c800300e62b5c5a181d314fa13fc2ac85cd07822cfa039caa913e629f427f81d30d9e15642044019955227cc07180b90116006403280032ac22d1a00cc00316ca01945a38ab314fa006427f8b611d8a08a42a8807315f5022e4f980e301720194050801914d6074c04587c923ce084c061c77715550286071832b0d9e27cc03280a10186178c326822920161ddc58784310426223c10290fd17fa0d1c224811f14d1030e367919481431c5c07189f300ca028460486812aa102864f980e30142038c367919513e5028638b832b00ca56843e891e92896479c5878a6904260284061408b8fe220ec1fa83bf07922acc53e8aaf129213fc04540e393e62e8c0018b3f00ca2df45d481d30d9e038c5d29115111e257c9b483bf21fa2c0c3f88cad07ee0ca417a82f081c71b3c114895f160502e64f980b92bd2322a05cc065017257a460640b980062d9c05c80e3079257a488a8c8081c757a45d540b994fa02e45d18bab03a613fc2b286fe817329f455981ff065602e4af48c831902074c27f869705ea0bec59a962b01961e3c56440b9860202e43f887c90e8502e664081d3045202e459a40c98182551a032d5e90012436c03285671536142486d855103fe32844f9406580ca2aa438b85b321b615ac2ce8001000621d41bb8aad08ca189480240c18da21b54865856f19f902c61e4832b0a120d143e387cf06aa208429340a3a21e1c3444d80a280c31b2c887889b0faa1b8c2ed80611df6150c47a409d85f63e0a003c6cf0e9a001a04bc3392bad01fe14583af0ca201fc1648e89062a08bc04b86ab010a0b6a04bc28b075e194403f82c9045e3a2418a8081016101fe1d7807f012e027416d80b182ca0584165407385f60322025c0e301550046063801080570d8481d40119f4a0c8400193d10da600ac470826322465354025801100e616d430383bc80973e94470826322461aec92d802b046e194c95081071f4a23843508321021500ae7d286530096078447082632246099435088cd005602c48028457120900ae7d286530056012e3938f7a8057012c7d283210d424eac0e180c107ca0c3c0e3845d0646194c950810f127e4b745768b53005607d400081190a6618ba025cfa50096098c470404b81621c2c2b58fa522461aeca1082130ca625240f0832100060bd49e880b1257e012c18e8ff1014a00041e8887d0c3e1b3c4d9936d238228f44f4909b1405043e058856a82174f441f2804b27fd041e895823e820b071458d410388624462051cfa311ea138c1e4832b0ff21f443a583f307ea479c87680e50356028a07ac5b9033103a632c9426800f001c17e40e1800e06a206fc0071c5902d6003929c815b001c16940a7800e040a051c00724c9026e0038246812b16ac3ab40899796307a043c5f7258101f638b94b7003101de10c8d8923cd01be53581d3155101b60e181c5129101a65c88da11322029c6214065a2622aca00ccaaf00320194036800300d21b2c44790fd16b61b44328947d1aca2bdc5ef95810f6d01b600c806d00ca01a4001806f2b0251f44f9406f94fa10f48b9406d80320fbc001809480d32acc001806900da2bec17d8ab3000629f421e86cb0da24e0492c8b631d6e45149e68b5880db2acc0348a0f14fa10f49228ab280d3000c5ad806d16610066032806914fa000c00c8c03168e2c3c21e82191ab621343e891e716f900662f98ab300de1bbc001801916b501a60348c0b00062d945d4832b21b6154453e806518de10f443a8c870bb61bacb04406980ca01a453580650be62acc377806f0033006437d8bde80df29f443a954d155901a653e8003168e436c43a855116c6201413f406594fa2abc559806500d22aa2036c2fb1ee2588c3f8934080d31b2c98f4065968a2aca02ac1db2105013e00381ab0302036412587550f2a075c21b803700d2015417b804e80ab00dc0c081ab00d2092c3a8876f00aa06040d5806f00ca)) (q (ReplayFast.packedGroup 6 0x220aac16b001104de2548008826716bc004413182da0022093c1690011045628d8008805f081c017405d801e0172089c00f03e504360c3822a821707140ae4107a18614e2081c4ab1d2614fc83240ff8876000207ec16f000103de86185390ad502ae08580aa81cf003c04540dfabd255fa06dc5150011032e7a0800881830a5c07140998b16002202ac5450011007686d80010e2655140f380550412007204ad131244901a621c800080a3065c26c828680970b6406f403f8aaa000201cd10f0e1a11643f887e5280d00a601f957680473fec7fa85771dc500762e98567001e47fc31780030e021d9409084eb084e3db40de80a5033e035400e881b297e008c0aa83c906ee3372011c1cb022a396a00ec333075e4ee47b693c10335003e000804b003a18bc025900b001e008c00e80391b9216ac09080030eca00a40e384928073008c00e804b000218bc6e48e5704be3e3200ec0230b5616b4a6b801d011a2fa200ec01d1cae008c6e482611f19007672b82670b3e012c0008069003a00e47628567001e0004595804b141610e42208a9e803b0074025904c803b3b142b3800f0002012c2cf8e5704ce01a401185cf00a200e400e8fd51cae099c2cf80011bc23d9482180e71cae0984ae78f8b04a2069c269401d965611ec6f38f6b1fb612d400e81f704c23e42034c05300d211ec6f38f6b05363f6a034cfd51bc20a6c7b240539fc23dd414d8dec80a33d14799847b1e71012e76280390ace4c4422880c11d8a008c2b380390292003c377870500a2108c228804b1cae1934a6d405188a200440008453008e44c4029404b8022014c0004039801e012c05e80390dbe014401c804b017a3b142b38d8f001e1bbc00181072c4219041ed83bc80a300e4000800f0c9e133426287410e7900e60258ec50ace008c2e785ab0002000c01c80510e2608243178dc91f6206da028c0390002131426687650b3e18ba01cc6ef1d8a008c02580bd012a159c6c785cf0b5616b401c800300f201448e480da80a33b1401185cf000601e493180550096159c01c86ef0992107c3428051021a06b2025cec50ace363c01185cf0b5616b401c86ef0006034c025809900d201e493184c9083e01440cc81ad22ee16e42f180e280a3014438385e3025501a6327912e80973b1400185670096363c01185ad0b56034c007864f000201a4065873d0989032e09c8431029206d47728c0725860292034c59f00e222e4266404b9d8a008c0008567001e1bbc008804b0292395c382809f00a7000c09c81b521e6301c052809325963372025c659004600040079615139a1d046e4862e8047008c80580231cae3b143778705002248e432f872d0ace003c2e981cd0d2a3f2422f804b04b6308c13781310bfe0e34061404b8022000400192cd0cb2111409c92e50abe06d48798c070fea04da011c6ef0e0a3b14a1186ef0e5a159c72b802317223af48b8806908a2049ca6b8c3300a5008e377872d1d8a159c00780390046174c34a845f01664fa402540b3984609bc210817a80473b1491c86ef0ace000c05985d303ca3f241d793a3004502ce37780b327d2186a059ce570dde1cb409380538f5e174a011c67b0165006e0d083af01fd003e762800f0036099c72b401b803645c4a99962b036d006e0078103001e00e437785670322000400d862f08a2014c1b8865d0a55006e118800f80360c54762801b001e1bbc06285ab057e032c2e983fd07765662007c0010ace03dc007802329ae436407e84530c5d03f632e93d107f103de04686ef01a6040495640cba84648e4377872d0186197473d80cb01a629dc95640cba47213b406582691cad032e2b384510385006e377801b058203dc04a8aeb07da006c37782c101ee025439680cb16924ab204ac0390b5a025207bc01b1d8a03dc0e081331d8a006c07b81c10ca2266c0788567000202fc14980390dde000c2df81130be203f421781b7027205fc05d80bd07c62e544f8834b1faa076479941c180e2159c0e084510cb63f3a0e0c65d27a222e207bcec50ace02fc00d82c10382071c0e1845101ee50b4b0f41c78dde06dc0ac839704de1e9c88341c38c5e0002065c0d3164a4d8200dcec50036159c2cf81c108a20004065862f2a6645c20e0c0390dde10d4025826e819700042cf84510c5e032c0db41bd83d6342a0dbc6ef000603520d7c001002a0484317401b9d8a0a4c06495ed27a21bbc00180a504423c2c052856700363b920d4c50f035106b60cc8ec90b72553c1b841a993d227dc4fc832b0dda121a086d2390b56441c0e5864d28ba2c946be838f1c190306377864d28fa00e4931847d021901ee109807a809703040254035818200d2088c0c102210696060953c82e703040b9419f81820b520c8c0c10405035606080d4831f0304b18418781824f2a0c2c0c12a05060e06090aa82f703041764175818245120b8c0c103f9059e06095d280bf030402f41638182557a0afc0c11a950566060952a82a7030417741518182357a0a5c0c10c39051e060947e828b0304a4f4141818242b209ec0c103f104c60608414825703049ec412581824aea08ec0c116a104660609154822703046b2410f818211aa085c0c12269041e06091c6820703046a640fd8182437a071c0c10d8d030e0608714815f4e4405240a1828a051c28c853880cb) (q (ReplayFast.packedGroup 6 0x9760008a6c84b70004538425980023062128c00114710936891808a84970004503424980022c42123c001162508fe0008b7e847b159c04541579f363d1474f8157206508ee3c1808a84730004335400f801e27c211bc0010631081e0008206846b00042194233859e34aa09ec4c30279080615689f880a7014c2f741fb829208020f6c001077617ac7ca40d78002035a0f1c0b922e5074e9d790c08307418c045400f801e060c0008a69153a558451f418380060294000808b001e2a9c5348a9d03a60fa2007c08b001e050c0a7cba100062d7c195881b222d050e000808b14d2050c00881ff147e018454f4143800602945518a3f0002001c5344015849e1d9486c8015084e42f40c1809881231e743e140239cae022a010cc350041004e04589d1119a401a000c08b0002436c009856a8003022c1bb80010b3e008a000c08b2a260002047c9d10115008e045808f13a208ba000c02300023ae450b40018116008c04788750122551434680010e0a11243778303014a285450d86cf2ab90006045808f0862436caa28551142a284c50882ad057207ec0004023804637e4045808f0046112404880a510ea10c4aa2808b0d9e395c0a192c3156a2afc93c8ac482871b3c56090cf1ab5025601285fb04e1008e04590db01220294367802310ea023caa2823321ba117c04a913102860c0c0f1808b011e117c011954503da21d48918beb0d7e101c20191f5074201540d8821b029e3c020a1c08b10ea050a119c08b21b6024405286cf0046023c43a93af0a6655142a8823504664cdc190873a846b44c404542338606078c11982ad044e2b1c55b895b152508ce7238de503023cda0f1c9f913f627fc93c89f480170a140058b36811f022c011809106ee21d43828e570d7a1aec14f808f03c612dc20892470c0214e489c835b0dea22020f1c08b0e0a1af418f810701161c1435e85390116078c1fd829f06ee21d401180910dea09c4706864d06b5078e045808f053e1c1435d86bd10ea0ddc0118091081a1c4c29c86010dea0d6c138408f81160ddc43a80232a8a437404741939eca3dd40e28f6a83071d9486c815f004e060a0c8c21b20ed008e04583770045056e0ad8d53038a35720afc1e1199e06440af415b8322067c8214023811608cc1da8e572246274435e802300e6056c1dc8193203601f20adc08b04662744067808f88ee01f2011c08b0466448c35e8539025e0ed423489d11cae008c206841322d252843d2815b00f9008e045823322461af429c8e5721b655148cb81e30dc201f43b281890046023a119c08b06ee022c4e8955b0fda08be9d782148457280c10c8a4480f3068403c836884530eb41d7805884434ebc1108fe4844f2adc111c59d159508860c88fea843716842ca8abc842b06b480342099d26067c74f4207831207ba102c2c5035e205c16b42038e16022a09bc081026d08063b281c683fb05341244029a4a200a42c985a1029a0152057c6cb2082036c05741fb9012423a0fccb53031d078e06d818903c601540b581eb187507de06d81690ee207ce0b481c683d7033488e41e98aa602e427041e782d2132201cc6cf0071045e08b817683b754c40b541d98c7205aa0e5c2ad000106e61569060835f0b5c15f86e0811f14bc0c4808f0131008e0118191040106b60e58d3c830f1b0c35f862909da1fea004c1270011060e0dc949682bf3c0c83b857720dd04ee7a18f3b0aee3ad208ac2fb0ff21eec08a4137810a05aa08ad16b2105037e13c8e4a812f0ebc09380db09420ebc09380df012e2e3c989410d8d821b0cb1e816a81bf045409b816a81af0ebc75d812701b605ac04b84a1026e1f2a047c1d92011012e093816c803b0424a4b4013811655141bb8003011e004c38286bb1c7e04e46b9955b089a04240864013aa8a003c43a83770006023c2df80df02f2079c1da89030412460c727955b02be00741b982df23fa04342288d6102ca1e940ad84cf06ae188c0098e391e3a34cc7398fff1f524d340d380d70095004e0018183027646149a68013005a52ec7c281871a521e4c68e8d010532216a0c3c1ad1e3e26b473a41839a0e06b471d40dfaa8a0ddc001808f015304e471f408f9d7202a400181db01be52fc007881b10ea54741bb85f921e6023c1df83cb0fde06c460383a9248e102c17a869310be218442287c9108e060c3268ee48307176c92c91e9124e02e4111408f8152000c0ed818301be21d4a8e90f3001e206c2fc86e3297e0ddc0f4871d113e1d1c34982f5011e090c9d64183800602a40ed818306ee21d400781af075206c40c380a4835f000c40d951d0dc6378c209840d0bf243cc17a83bf226e1c720c3c0a903b6060c0078eb90006206ca5f83cb0d9e21d4a8e86e30bf243ba0c1c0a903b6000c06f40a983ce174c08d81830116000c0c3899306ee556c00e859f015247ec0d741e19ae2179c68b41dd9e8a3ce40cf8d1a83b7551404541d9a01e15dc77341d78bd2038a0eac00303a30184052414386ee050a0e5c19f202107262b7875f224506fe0df82d6838f036c04c4001891e00020e2c47b0001070627a8000837b120400041b58a0200020d6c47f0001067e2418000832f12140004191891200020bfc48d000105de2ba851e82df15d40bb40098b1a00220b6c58f001105ae2c8800882d3128c004415d894e) (ReplayFast.packedGroup 6 0x940e1403b84760b3c18c8551039a32942f4803b028201cc14081750c9e06540f384c90922027410d91ec807708ec167856b003200ec08982eb012a02dc04b403b802608ec2b58ca50bd20b3c18c8003011e0a6401d80d50c4e106c13081c30a5a52240a9403b839a08ec2a8808f059e32942b580a3003217a414c82d3012e02a40a68207031600ec29c824f0c4e197c41c872319ee1022054c3af047615ac8e082cf244608942f483a107461b1431a84a1056242f401240a38032000c0528abd014602a41e48bad0f7a3992054c249051209fc10c80ff21a1028e00180a50d9e444c12480af04fd02760018abd014a0a6406a8a59043e4f54313841b0cbe090c58e8b05176208fc372809c812b0c3416b8e6e811f0a940094087814a087c8ce8a5880fb0a642f4840480d303b409e806280cf08246884037855a0c72018c68709d60ad2010c0e7035e0aaa005c00b006d004e010808f0022004c001947522f211cc04a80cd062e2faa017c1e1033e416483385771ded00963b2824f0047057c0b64021802645e40678473049a0a6417b80cd0d16009412b86bb00422fac18482711cc60adc3214021a8ea004e0478021042a004c0118231002206cc23b823904e5008610180210ad6004c008859f01d200c2011c77700270084009808f004600bc0548a42805f000c05282030dca14c42a8832b005e019c0ea825b0bb60974145850908c221ac21f91570caa09d2033c00300fa0292017c02f00d2000c052826300ce2ae2034c003014a1c5c3308007203209740f580f2805f000c05280a304b5004e0098023011e00840438069005e2924523849d148501a612d8263093a0972017c0210026023c0118717000602941e480691fe2164c11385a1060e0a1c3e280db00aa0264adb8391005d021e01080230006021c05240138006029401180210026021e522807d84da2ad4033c59d00d1004e0338003014a008c047802100fa2adc52185db055a01dc0098a1080fb3c9438b80f31b92021c03e90071fe20c74107813e81e7167480b407d9b920ab48034067811e0084167847703de008c38b822500fa40440ad806708be03cc0e2830300e60b8a0adc021011e0b3c23b821480fb080c001952d00f903ce23b824d1d561af4191853908621fb40d682348047008c0794143836e193c0f340f383fe008455e80f3055a2b1452685db00ee286c0098acf05724042009c657002503ce011808f159503860e5880b24b102a60708a3e80d30cac1e4936d24aa0f5c3584037965a0ae4597403186064042010c1c901e6039c010862b08ee0c1c1108d308043080c11e8003004202a4073881b01e616fc01b8069000a0a0c69a8fe700620b4418d8f1f135a047c0a1406981520084101823d00060a0c73a4037840608f40018021015203cc1418021040608f407385bf1cea167c0338fe71ba20b4401b831b046a3c7c0c081a713e201a41e740a98006080c11e8021015103ce0018203047a008409c80e71c7e009e40d94bf07920bfc0524021804208bc0e48027218e01f2013c021040640440f281df0b9e0724126815b0d7a1d9423a84770366026401380d1275a057c0b782e70231008610181c90c56167ca6b823d01ce000c01080f304b20ebc1be81e520220714017830712224eb2079c0e70fda0b447f8402184060724315859f047a039c001828f0fda117c05e80f306fa0eec1d782e1027e365c0108290851f0724315807c8393080c11e81c8838b3f940e28fe684b3039c14382e31fe108be101823d039208ba129c253062a0ae464c83c9177500be143802f2975094e12c82b9051d07ae0f5902a846b3fcc3f68d34844b0b4411a40998eca372404c41bd81be0c52081c2870205065e067949682ff065c112817f037a35020cbcd452046065c81742259a8e067c81241038cda0b940818fa081bb037414282b915e90086a788225004108a614c8252840b48bc2db85170a6900060008228836f0004102408b836e022a046c08d0115006e000801a827f000409f431d800236c2008c011011501b6036808a81130004044431b80023dca043c001010d0c66000883c839f00040e741f1800207c202ec00100ba022a152c2a501150a5614a808a802f005c045431580020d2202cc00100b100ee04580010075044e0458001022500be000802e862700043c0808a862300046be430f800219d2186c67b01150c2e0008e0685d70004175430980023a2a183c0010bed087e000821e860b00045f24301a2e2022a17fc00119b90bf6000907e85ef573c04542f380025662178c00121710af615e808a85df0004abc42edaaae022a173c00124dd0b1600082c4818f031c04542e580022bfa171c00110f90b860008afc85bf537404542dd9b4e022a16dc00128e50b66000947685ab00043e542d380024c22168c00127690b3e0009232859b000497842cba6ba022a164d30501150b1e00093008587000475d42c1a5ae022a15fc001212d0ad691c808a8563398404542ab9292022a154cec501150a9e7bd808a8547441c04542a180020ef214fc70301150a76380808a85331bc404542978dde022a147c00118210a2e0008a68851300045ff428780020f9213fc001181d09f6000832684f300041f1427780020faa0f7c00103dd09d60008a6684db00045374265800227b2131c00114e5)))) (q (q (ReplayFast.packedGroup 6 0x7c001829700360354a5b82ef063a0ae40dc403da7a2002a00fc00b000a52dc073822d007a0c0c00f403d807a002c00294b72bea08b4073804114b2017652183c1060628449b18ab8808300f400580052bea08b40208a3d296e2a5415c81b114160f049b14041807a002c00294b72bea05e40ff8041149206c401c8a1680830a14154855100821b3c0d883c1295e4854899889901ca0be42cd87388083280c22d91f705f61d1c41d82bc807b094400586dd03fd007e00282971ff23a7a005c0030016029200dc0d1019e09e4165400b800a002c7cb80050062022a005c00500060a5c18082a9007a007c020805f0386006402e807d0b3e012ca6b801b0a5e04a4097818f067a0834a5b80e7209a3d44005401b800a0a5c29c80f50035017e00294b701ce010417b8003052e05cc0a382c1048211540558c23008e013404681ed05e209f4188830302ae35aa020c005296e039c14b804102820b04225805f02f602ac137808d04fa0c240778142803f00f400282a905ee154418094b701ce0a5c00f8041058202ac02f81ef03ba06c417e831d05de0cb403382ad1a1e03840d38d5d1f220ae40e081b50136290a02fc00501ce0a5c2cf87ed0176050a020c0050602070c2cf88ac803f0014154830101ce000c14b80410a6614bc00f93fb0dea070c02f80f7008602f405d8ff7062606dc0ec4041800a000c14b804101b6032c05581472912115487281db18460cf404680e30c720c4a020c00501ce07bc01e8301052e06dc05d806d00821df404881a8808352dc07381ef0386167c02080dd209900f60028301296e039c14b8431038601742cf88ad007a06dc05d806d0416430c04880dd1e8a00de01b9060807b001415484310602070c0738003052e036c06580f7008602f405d8313058a00f424b81d900e900f62188005052e039c15483010386036c07b80bd0b3e22b4025807d0032051401e8f51142500f607f8f51141500a606d87650052071a017d0771ae2067c833402b8dc2086c017402989d61d943b84005850e00a42df800505c60b3c911802b0b3a40e2015c005005216fc0f782cf24460b8c00a828708ee40e42ca822300aa071c1568189031a054481180cb018612fc3914005807a00a42df802b0dc234bc06d80050fda03da002c03d010a00ac01485bf010e164c00182870386077429982e30362001481986cf014e411416d40a78006001437080db1a5e029c054816b2882438a054c6cf03f9029e69794370332068487f871309920414181408780060694090402b805216fc143802b01b60b8c053402b805602a4171860b00520a1c056807d0b3e012c04b8086815b02b40ee40a980520a1c3b281c705c616fc053402b807a0214001802b034a11d2015c03d00520a1c05485390056077417180ada066170c81c402b810a0a1c03e87ed0b3e012c04b80bd017e3aac20d82e30056021e7e980871eb902a604280290b7e0a1c29981c300fa03dc025859f012e02f405f8eab08360b8c0158fd30326021e7c48ddd19b6469a01ec0290b7e0a7c35e82990a6e074c33180fd00fa025c86180bd017e34bc755868b020500a6171803d005208f40198182805300f41438087000608dc01480a4810f00540dd808703a619b40bf8d2f0fd9021e00a853501b60b3c37082050cd900f60ff8045007a00a652c8287157a1b9412e8029010e029e10d9038810f2af419f8a5900aa0534043944f23461f7c3f287d711461c7438f84e300b606ac05a94451485011611e85d6807b097452c93d50b260cfc2908abd0dca00a438f889b11461f243fc82b3008a09ec1fa803d01ca048c7568a42813f1b847a48f3f013d02667a8805881134b6408a405b80b61984524865f0575016e02d80030e2e001202dc0890c22016c2ed832b0d9e1b8c30580a70e320dac04c886b104e153a04cc5070a1e0264749948320cd029e19586e323ee1f5444d836f014e150c38f40a780b6176c36791f081130cac367834d0111028e05c85db007e1182044c05b0146176c19586cf0cc21b8c30587170cbe0ab430b885110ae21ac3a585070a1e0db438c80890132031c8334089877e091c5bc808881474ad402dc05b04da016c330801104c5016e19586cf0dc602a430680af1df657dc429805b0a86495202dc0a30dc619a405495f721fa479c10b805b0c1a09140578efb06561b3c42983c92226069c05380ac815f1b3c84840a986561b3c1a640a38cc2197c0518011220a284a051cac127a2285a04fc59518c9004e04f8012813b0bb4009409784c2004a042c29d002501f6134801280d3097c009404b84ce004a019c015232e03f2013c29919990056047823b0532000c01981ef05e6039c16e85cf02720054114804b08be11441b885e902ea193c313862d0cbe090c03481e70992107c0bb80e3065201f4a5f8027163a206a03ece5300fa342a034c45100d20134157842480fb067c724404b80260a6411d803303de0bcc2e78015038609846664033803200ca01dcf891bba3d748d38fd28067004c11d82990076173c019808103ca077c16e85e90e6a01f404b862704c209543b28b230c92012c237815f022e059a040c081010a535c01140978bd2000c14c873500fa189c17481a50b4900ce01d81e503be0a6416e808f08a2363c04b873500e600ca04bc14108a100be0179076812b) (ReplayFast.packedGroup 6 0x71a012c08f0001008e00580150a72000414c80650bfe027200fc00b002a14e400082990012008ca4494a7004217a40ee862d00d2007a011c01300020a6416e8009052a01a47a8809700b20772010c0010532002c023810f0002025c3fd401f8026000414c82dd013100765a981d6802b004c0008299053e000c29980151fee010c0e180150006004c9fd876521b204840e380cf0039006e6528000802b000414c80150bd204aa00ac00105320a7c00180130a6604d40218015025a070a00ac013000604d402180010006004c14c829f27f614cc16e81c30eca00c4090815f0051004e0048005075e004c0cd8129003d004e000829905ba00141d7801b019e0b0c00980090016059400a81870732025c01081af003e14e40d0804d023a11bc011401f80020a6414f8003000a005400d8187012e0ce416e83af025e14cc0e7846f0385006e000829905ba004c002801b003e05940b080150732008200fc01b0002001414c82dd002601cc1d791c1053e00240cd9517033a03ac29981c3004a0b5c05d83e104d6278a00dc001000a0a6416e8013075e0a7c00486e10036066ca8b80eb0a66025200dc005029a059400a839900020a6416e80130dc20014107807304360c0c81880df061d00560008299053e00141d782dd0586002400580c10a66337c08740018012011400a807d002a012c2cf801f08ee006c002802f063a0ab47b58de71fb60a6c02c80011f2900be00a804b0b3e007c23b80091e723c647868daf1986025c78882ad234d007e00a800b017e1fb4083401b802a006c9d78013000a083c1d791c10012167c3f681a11362025c05d80bf0a66198c0a682d705522fbc168866d003e086c7d0401b800a0ebc16180130016005429a8539010a03dc02180eb021202ec00d80210732063a00dc00b0a6a005407b80bb002602fc16b8539008600141d780eb029a025c315804b0006012403e820f17de0b4400d8fa1145e1b3c01d801f84a606f200dc21b00250056002801501fa021400d81850eca4ebc23a91b51b92057c1ce8c908037005400d86e10045006e0e180fd010a007c001800b000a02ac019802f003602ec1f0803d0546087418280b2806703f40e1853300120774042801f0016001446a844f1e1e4b9c1818037000a0ebc16182d48037007c07e8085001602ac0e18003002a00bc16b80bf007a00cc00d403d8a66002400291c1075e01e40d08d2504dd00be00f80fd010a3fe4033802f00660c0c2a390608067070c0048003014a10c40ee8005019201cc02c92c305f9007e002820f0066002400f81dc8067000c312401f802a52dc3708005041e0c7410d82ad20cd005600a81c72036001402a81310026002c09b8009038600bc0ee80fd010a14cc18e82ad006600f400f94b703e60c0a01ece531aae013c6f24033883e002c002804d03f1007e00a81c7203600240ee801305b6070c017859d0862007c24881f713ea000c05286cf000a2a3c1818f5b024a016200fc01502ba071a00ac01300120054275813309de077416d831d055a016c8354015802600540fb80c700350056005801502d6004ca5b8169003500560028015075a1c4c009800b026e04c40aa8391072a16ec151810b052e52dc00d876700ca09bc42a8304802b004c002801502aa16eca5b84b10037372400481dd063a0ab41819060802b0014061800b02d60054960963a802b002c0b5901b000a030c0098009052e000c00a864d021a077407182fd063a01641948737014900563ac80048027035c00240098016001400a801300360ebc00f823d059e11dc0e185330066002409382cc8067001400d83af003e08f40f8800b059e02148e08013002a00cc08080ab04de01fc32680648067007c11e8013002a0b3c23b81bf0047086c017401f8016007a00dc00b0036007e0198536803708f40f7401381e2002c8cb80f88017001435e86c505820b7414f852f001600540f78185058e058416c81c28017006c00980db0d7a0b7400586e10a320b0436281c30eca05640cb80228037036c35e82dd00161b840028073041e0c0c0c840138d7a0a7c29780050b3e2ef400d86bd0026025c2f680cd019e002c03e8eab0d16036c16e86e10d8a056428b801f2c0201440d182c10096167c06e8193013e3e6c7f080570169006e35e829f0016036c16e859f0a5e000c28380a501221b3c0a6821b214d004e35e8013012e17b2009c07d1d56167c009801b003f167c1608dad0961006e35e829f0a5e332c3cf8003025a024416e80dd04024182009c6bd053e167c2978ccb0f3e0b04050804b00fa002c16e86c5000a034404b8277057e36b439d8091003d002e35e829f0a5e0b7416086c1296e3fe400d80130b3e012c04b807d0c5a00f4665800b0f3e02fc164809103ea00b426380dd1d3e3d147cd90611bda3f84729805320de03ec0d380d9063a0914119403d8d7a006c009809705820a7c025807d0b3e3fe4a5b852f05ba1b14002939b00da0f8404883a11b5a007e06e8e9f1f36014c1b5903280171af404b804b0016036c002802107be034c108807115d9006e35e86c5060200c40ac40138582070a005c6bd053e0b0416f8080800b002c00280e7003e000c01e82a12332004c52c94b700ba0972009c0050016587400280e7003e07bc14b80030036002c06a804100260772020c00501ce)) (q (ReplayFast.packedGroup 5 0x4c195800d014600042ed8007296e002403b800b02e22cca004c0010516002402d911b043205c4506400d80020294009832b000e52dc0078ac504da0c2c02d911b25a23e8c58e821305ea226c45182430f921fe41378d7507ea167c08d8ee5039a06640a6800d177a06c2009c00f148a004c0008a3e802702e400380a5002a0a4c32b8017000e02943678013221e455c5214015814a4b0c5014013a96e2932008cca5000d003e0088006801700040a7400780060014005801300020054007800b0006029400380190426193493d8a03147e0bec4dd87f313d204640d840198eee002a003c00b002a003c00180190002029474d8007297d0066005865b0006029411882a71d3615448858008802b002c00180a50dba2922009c0a50dba2932007c0010006002c04980a51e260942005c0010006024c052800f04da002c125870d04323de4128400b8002003c009800b0006024c0528251002a06c444492f708b2466c03d400f801e004c00580050006029400c81b105c60ffa00cc00f002b002c0b18012801f0004007800b000a000c04980a5002a06c41d7801900362b1495a8a4c8037001c447870d21fa08ac04440199426286c0308a02802b029422c822b000e00e450d40138002003c00580050006024c0528013002a00640038a448033006c51e83c921420064505401b8002001c4478a3f221200fc87a4015949a2b1400c92b51435004e052826d09a20064125400f800a000c0528acf14922b0403082628017000c00580050012029408f800f158a09b40588a44801f002408f81e2801727ec00289ff04ca000c052800713d10026000800e800b000415480e70ad5000600180130036033c0968001000a01a40134005800a01bc005800900020a6416e801b03ba07fc0e18431017600540098063004601647a8802505fa17a491e821902fa0444310400b803602ec00a800b01f1006e00d94d700020a640058015003e0014a3780030026132c00e401b8036002c00a801f0a72000414c92cf000a032401a801305ba00240ee82fd03fe016410c8f751ed6067c690401b8016005400f853900020a649678005019251bc14f80030026132c00d824f018a02fc11c8b530fda052c059401f802a000414c800b000a14e400f824f083a03140108e29089e2d4c0a5402180020a6400580150a72007c1278013006210740fd81490eca006c16e8009000a0dec290948908aa525c01680210276394c035821b1e0d0086000829905ba0c0a00fc00b0026001400f806f119d007e002806f0016005429c800105320b740028023003e020c012948900423e5c2f4922b051a48f42dd81670056) (q (ReplayFast.packedGroup 1 0x2afc0738717000e07a437b4013800e2afc0038a47002607440044013800e2b2a000c001173d00360008c748017000463d4009800e004412d4007814a) (ReplayFast.packedGroup 0 0x1800f0022004c00280070016003400480a500c20002009c0070026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34063 : (runProg 6 (evenMask 217) (s34063,get4 s34063 0) p34063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h52 h54 h61 h64 h76 h84 h91 h100 h104 h107 h110 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34063 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R (R Z7749 u28 28) u104 104),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R Z4768 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1638,Z5606,Z1638,Z1638⟩,⟨(R Z2607 u116 116),Z7055,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3863,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1047 u53 53),(R (R (R Z4843 u12 12) u76 76) u100 100),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1823,Z5821,Z1823,Z1823⟩,⟨(R u117 Z2864 117),Z7259,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u1 Z401 1),Z4059,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1205 u20 20),(R (R Z5210 u91 91) u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2049,(R Z6721 u28 28),Z2049,Z2049⟩,⟨Z3107,(R Z7389 u104 104),Z3107,Z3107⟩⟩,⟨⟨Z663,Z4431,Z663,Z663⟩,⟨Z1464,(R Z5437 u91 91),Z1464,Z1464⟩,⟨(R (R Z2320 u46 46) u61 61),Z6901,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3446,(R Z7591 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,Z7776,(R u65 Z29 65)⟩,⟨(R u84 Z891 84),(R (R Z4786 u12 12) u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1694 65),Z5652,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,Z7078,Z2657,Z2657⟩⟩,⟨⟨Z292,Z3885,Z292,Z292⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4863 u12 12) u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u117 Z1903 117),(R (R Z6022 u52 52) u116 116),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7287,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R Z461 u12 12),Z4199,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1226 84),(R Z5252 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2136,(R (R Z6804 u52 52) u116 116),Z2136,Z2136⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7447 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z704 u110 110),Z4514,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1496 u125 125),(R Z5472 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u43 Z2413 43),Z6934,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3500,(R (R Z7630 u52 52) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,Z7800,(R u65 Z62 65)⟩,⟨Z915,(R (R (R Z4805 u12 12) u76 76) u91 91),Z915,Z915⟩,⟨Z1734,(R Z5681 u100 100),Z1734,Z1734⟩,⟨(R (R u117 Z2766 117) u125 125),Z7139,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z3995 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1123,(R (R Z4891 u12 12) u76 76),Z1123,Z1123⟩,⟨Z1957,(R Z6329 u104 104),Z1957,Z1957⟩,⟨(R u121 Z2961 121),Z7314,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,(R Z4267 u100 100),Z493,Z493⟩,⟨Z1296,(R Z5320 u91 91),Z1296,Z1296⟩,⟨(R u43 Z2198 43),Z6849,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3326,Z7478,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z742 71),Z4644,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1554,(R Z5509 u100 100),Z1554,Z1554⟩,⟨Z2461,(R Z6977 u104 104),Z2461,Z2461⟩,⟨Z3547,(R Z7673 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3828,(R (R (R Z7825 u52 52) u104 104) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1004 84),(R (R Z4824 u12 12) u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u43 Z1770 43),Z5715,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2830,Z7208,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4026 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z4991 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),Z6614,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),(R Z7353 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z628,(R Z4347 u91 91),Z628,Z628⟩,⟨Z1337,Z5391,Z1337,Z1337⟩,⟨Z2254,Z6871,Z2254,Z2254⟩,⟨Z3380,Z7540,Z3380,Z3380⟩⟩,⟨⟨Z794,Z4727,Z794,Z794⟩,⟨Z1595,Z5550,Z1595,Z1595⟩,⟨(R u121 Z2535 121),(R (R Z7014 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3594,(R (R (R Z7725 u52 52) u104 104) u116 116),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3654,(R (R Z7754 u28 28) u104 104),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1649,Z5626,Z1649,Z1649⟩,⟨(R Z2612 u116 116),Z7060,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z263,Z3873,Z263,Z263⟩,⟨(R u117 Z1056 117),(R (R (R Z4848 u12 12) u76 76) u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1831,Z5830,Z1831,Z1831⟩,⟨Z2869,Z7265,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z418 65),Z4071,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1210,Z5222,Z1210,Z1210⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6742,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R Z3121 u116 116),Z7396,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z679,Z4459,Z679,Z679⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5443 u91 91) u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2336,Z6918,Z2336,Z2336⟩,⟨Z3455,(R (R Z7603 u52 52) u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,(R (R Z7780 u52 52) u116 116),(R u65 Z33 65)⟩,⟨Z897,(R (R Z4791 u12 12) u76 76),Z897,Z897⟩,⟨(R u65 Z1701 65),(R Z5658 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2661 u116 116),(R (R Z7093 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z296,(R (R Z3974 u12 12) u76 76),Z296,Z296⟩,⟨Z1105,(R (R Z4876 u12 12) u76 76),Z1105,Z1105⟩,⟨(R u117 Z1914 117),(R Z6081 u104 104),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2941 57),Z7295,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z473,Z4223,Z473,Z473⟩,⟨Z1235,(R Z5257 u100 100),Z1235,Z1235⟩,⟨(R Z2161 u46 46),(R Z6819 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7457,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4548,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1530 126),(R Z5485 u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2431,Z6939,Z2431,Z2431⟩,⟨Z3519,(R Z7644 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3780,(R Z7808 u104 104),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),(R (R (R Z4810 u12 12) u76 76) u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1755,(R Z5686 u100 100),Z1755,Z1755⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7156 u52 52) u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4001 u12 12) u76 76) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1127,(R (R Z4896 u12 12) u76 76),Z1127,Z1127⟩,⟨(R (R Z1974 u104 104) u110 110),Z6386,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7326,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4291,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5352 u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u43 Z2209 43),(R (R Z6854 u52 52) u116 116),(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨Z3337,(R (R Z7486 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z749 71),Z4666,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1560,Z5516,Z1560,Z1560⟩,⟨(R (R Z2478 u46 46) u64 64),Z6986,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3564,(R Z7690 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3833,Z7831,(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1013 84),(R (R Z4828 u12 12) u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1777,Z5750,Z1777,Z1777⟩,⟨Z2842,Z7231,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4031 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R Z4996 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),(R (R Z6645 u52 52) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7358 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z635,Z4371,Z635,Z635⟩,⟨Z1355,Z5406,Z1355,Z1355⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6875 u104 104),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3386,(R Z7547 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z804,(R (R (R Z4736 u12 12) u76 76) u91 91),Z804,Z804⟩,⟨Z1603,Z5580,Z1603,Z1603⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7025 u52 52) u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3609,(R Z7735 u28 28),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),(R u65 Z21 65)⟩,⟨Z859,(R (R Z4777 u12 12) u76 76),Z859,Z859⟩,⟨(R Z1657 u128 128),Z5633,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2632,(R (R Z7066 u52 52) u116 116),Z2632,Z2632⟩⟩,⟨⟨Z269,Z3877,Z269,Z269⟩,⟨Z1070,(R (R Z4853 u12 12) u76 76),Z1070,Z1070⟩,⟨Z1871,Z5850,Z1871,Z1871⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7275,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4094,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1217,Z5240,Z1217,Z1217⟩,⟨(R u57 (R u43 Z2097 43) 57),(R (R Z6762 u52 52) u116 116),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u126 Z3206 126),(R (R Z7421 u52 52) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z686,(R Z4476 u100 100),Z686,Z686⟩,⟨Z1476,(R (R Z5448 u91 91) u100 100),Z1476,Z1476⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6922 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3470,(R (R Z7616 u52 52) u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R Z7788 u104 104),(R u1 Z37 1)⟩,⟨(R u84 Z903 84),(R (R Z4796 u12 12) u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1712,(R Z5664 u100 100),Z1712,Z1712⟩,⟨Z2665,Z7109,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z3983 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1112,(R (R Z4881 u12 12) u76 76),Z1112,Z1112⟩,⟨Z1928,(R Z6213 u104 104),Z1928,Z1928⟩,⟨(R (R u57 Z2948 57) u61 61),Z7300,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z485,Z4247,Z485,Z485⟩,⟨(R u57 Z1248 57),Z5269,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,(R Z6839 u28 28),Z2171,Z2171⟩,⟨(R Z3263 u125 125),(R Z7463 u104 104),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z720 7),Z4566,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1539 126),(R Z5491 u91 91),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2443,(R Z6949 u28 28),Z2443,Z2443⟩,⟨Z3527,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3786,(R (R Z7815 u52 52) u116 116),(R u65 Z70 65)⟩,⟨(R u84 Z944 84),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1759 u100 100),(R Z5692 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7162,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4011 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R (R Z4903 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),(R Z6546 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7336,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z611,Z4311,Z611,Z611⟩,⟨Z1319,(R Z5358 u100 100),Z1319,Z1319⟩,⟨Z2242,Z6859,Z2242,Z2242⟩,⟨Z3352,(R (R Z7510 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z773,Z4672,Z773,Z773⟩,⟨Z1574,(R Z5522 u100 100),Z1574,Z1574⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6994 u28 28),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3570,Z7699,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3840,(R (R Z7838 u52 52) u116 116),(R u84 Z179 84)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4833 u12 12) u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5766,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u117 Z2853 117),(R Z7248 u28 28),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4040 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),Z5005,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2032,(R (R Z6665 u52 52) u116 116),Z2032,Z2032⟩,⟨(R u121 Z3046 121),(R (R Z7375 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z647,Z4379,Z647,Z647⟩,⟨(R u84 Z1431 84),(R Z5424 u91 91),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R Z6881 u52 52) u116 116),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3415,(R (R Z7555 u52 52) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z808,(R (R Z4741 u12 12) u76 76),Z808,Z808⟩,⟨Z1614,(R Z5590 u100 100),Z1614,Z1614⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7036 u52 52) u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3615,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u65 Z25 65)⟩,⟨Z882,(R (R Z4782 u12 12) u76 76),Z882,Z882⟩,⟨(R u1 Z1672 1),Z5644,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,Z7074,Z2651,Z2651⟩⟩,⟨⟨Z288,Z3881,Z288,Z288⟩,⟨Z1082,(R (R Z4858 u12 12) u76 76),Z1082,Z1082⟩,⟨(R Z1897 u53 53),Z5867,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2908,(R (R Z7281 u52 52) u116 116),Z2908,Z2908⟩⟩,⟨⟨Z436,Z4111,Z436,Z436⟩,⟨Z1222,(R Z5247 u100 100),Z1222,Z1222⟩,⟨(R u121 Z2119 121),Z6787,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3231,(R (R Z7442 u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R Z700 u110 110),(R Z4506 u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1485,(R (R Z5453 u91 91) u100 100),Z1485,Z1485⟩,⟨Z2404,Z6926,Z2404,Z2404⟩,⟨Z3489,(R (R Z7621 u52 52) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R (R Z7794 u52 52) u116 116),(R u1 Z41 1)⟩,⟨Z907,(R (R (R Z4800 u12 12) u76 76) u91 91),Z907,Z907⟩,⟨Z1723,(R Z5669 u100 100),Z1723,Z1723⟩,⟨(R u117 Z2757 117),(R Z7129 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z3990 u12 12) u76 76) u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1116,(R (R Z4886 u12 12) u76 76),Z1116,Z1116⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6273 u104 104),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z7308,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z489 u76 76),Z4259,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1279 121),Z5301,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2187 u110 110),(R Z6844 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3320,(R (R Z7472 u52 52) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z733 71),Z4587,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1545 126),(R Z5498 u91 91),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2451,Z6965,Z2451,Z2451⟩,⟨Z3533,(R (R Z7665 u52 52) u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R (R Z7821 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z997 84),(R (R Z4819 u12 12) u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1763,(R Z5699 u100 100),Z1763,Z1763⟩,⟨(R u126 Z2815 126),Z7181,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4020 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R (R Z4954 u91 91) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),Z6589,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,(R (R Z7341 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z621,(R Z4328 u91 91),Z621,Z621⟩,⟨Z1326,Z5365,Z1326,Z1326⟩,⟨(R u43 Z2247 43),Z6865,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3372,(R Z7525 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z782,Z4691,Z782,Z782⟩,⟨Z1583,(R Z5530 u100 100),Z1583,Z1583⟩,⟨Z2507,Z7001,Z2507,Z2507⟩,⟨Z3579,(R Z7713 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3859,(R (R (R Z7848 u52 52) u104 104) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1025,(R (R (R Z4838 u12 12) u76 76) u100 100),Z1025,Z1025⟩,⟨(R Z1817 u107 107),Z5781,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2859,(R Z7253 u28 28),Z2859,Z2859⟩⟩,⟨⟨Z387,(R (R Z4044 u12 12) u76 76),Z387,Z387⟩,⟨Z1191,Z5039,Z1191,Z1191⟩,⟨Z2041,(R (R (R Z6682 u52 52) u104 104) u116 116),Z2041,Z2041⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7383 u104 104),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z652,Z4415,Z652,Z652⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R Z5431 u91 91) u100 100),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2313,Z6892,Z2313,Z2313⟩,⟨Z3428,Z7572,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4746 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1633,(R Z5597 u100 100),Z1633,Z1633⟩,⟨(R Z2585 u54 54),Z7044,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3619,(R Z7744 u28 28),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R Z7750 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4769 u12 12) u76 76) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1640,Z5609,Z1640,Z1640⟩,⟨(R Z2608 u116 116),Z7056,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3864,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1049 u53 53),(R (R (R Z4844 u12 12) u76 76) u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1825,Z5826,Z1825,Z1825⟩,⟨(R u117 Z2865 117),Z7261,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u1 Z402 1),Z4060,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1206,(R Z5214 u91 91),Z1206,Z1206⟩,⟨Z2052,Z6725,Z2052,Z2052⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R (R Z7390 u52 52) u104 104) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4439,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5438 u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),Z6910,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3447,(R Z7593 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3715,(R Z7777 u104 104),(R u65 Z30 65)⟩,⟨(R u84 Z892 84),(R (R (R Z4787 u12 12) u76 76) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1695 65),(R Z5653 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,(R (R Z7080 u52 52) u116 116),Z2658,Z2658⟩⟩,⟨⟨Z293,Z3886,Z293,Z293⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4865 u12 12) u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u117 Z1905 117),Z6038,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z7288 u52 52) u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R Z462 u12 12),Z4203,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1227 84),(R Z5253 u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2151,(R Z6808 u28 28),Z2151,Z2151⟩,⟨Z3255,(R Z7449 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z705,Z4530,Z705,Z705⟩,⟨(R Z1497 u125 125),(R Z5481 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u43 Z2418 43),(R Z6936 u28 28),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3501,Z7636,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3775,(R (R Z7801 u52 52) u116 116),(R u65 Z63 65)⟩,⟨Z917,(R (R (R Z4806 u12 12) u76 76) u91 91),Z917,Z917⟩,⟨Z1743,(R Z5682 u100 100),Z1743,Z1743⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z7143 u52 52) u116 116),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z3996 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1124,(R (R Z4892 u12 12) u76 76),Z1124,Z1124⟩,⟨Z1969,(R (R Z6341 u52 52) u116 116),Z1969,Z1969⟩,⟨(R u121 Z2962 121),(R (R Z7318 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4268 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5332,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u43 Z2202 43),Z6850,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3331,(R Z7480 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u71 Z745 71),Z4648,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1555,Z5511,Z1555,Z1555⟩,⟨Z2463,(R (R Z6980 u52 52) u116 116),Z2463,Z2463⟩,⟨Z3548,(R (R Z7676 u52 52) u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3829,Z7827,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z4825 u12 12) u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1771,Z5736,Z1771,Z1771⟩,⟨Z2831,Z7209,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4027 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),(R Z4992 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),(R (R Z6622 u52 52) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),(R Z7354 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z629,(R Z4359 u91 91),Z629,Z629⟩,⟨Z1338,Z5392,Z1338,Z1338⟩,⟨Z2256,(R (R Z6872 u52 52) u116 116),Z2256,Z2256⟩,⟨Z3382,(R Z7541 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z798,Z4732,Z798,Z798⟩,⟨(R Z1600 u91 91),Z5571,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7016,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3595,(R (R Z7728 u52 52) u116 116),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3658,(R Z7756 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R (R Z4773 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1654 u128 128),Z5629,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2613,Z7061,Z2613,Z2613⟩⟩,⟨⟨Z266,Z3874,Z266,Z266⟩,⟨(R u117 Z1058 117),(R (R Z4849 u12 12) u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1833,Z5835,Z1833,Z1833⟩,⟨Z2876,(R Z7267 u104 104),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z421 65),Z4079,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1212,Z5234,Z1212,Z1212⟩,⟨(R u57 Z2089 57),(R (R Z6746 u52 52) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7405,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z680,Z4467,Z680,Z680⟩,⟨(R Z1473 u61 61),(R (R Z5444 u91 91) u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6919,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3456,(R (R Z7610 u52 52) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R Z7782 u104 104),(R u65 Z34 65)⟩,⟨Z899,(R (R Z4792 u12 12) u76 76),Z899,Z899⟩,⟨(R u65 Z1703 65),(R Z5660 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2662 u116 116),Z7095,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z297,(R (R Z3975 u12 12) u76 76),Z297,Z297⟩,⟨Z1107,(R (R Z4877 u12 12) u76 76),Z1107,Z1107⟩,⟨Z1919,Z6122,Z1919,Z1919⟩,⟨(R u57 Z2945 57),Z7296,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z476,Z4226,Z476,Z476⟩,⟨(R u57 Z1239 57),Z5258,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2162 u46 46),Z6823,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7458,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4559,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1533 126),(R Z5486 u91 91),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2435,Z6940,Z2435,Z2435⟩,⟨Z3521,(R Z7645 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3782,(R Z7809 u104 104),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4811 u12 12) u76 76) u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1756,(R Z5687 u100 100),Z1756,Z1756⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7158 u104 104),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4002 u12 12) u76 76) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1128,(R (R Z4897 u12 12) u76 76),Z1128,Z1128⟩,⟨(R Z1975 u110 110),Z6469,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7332,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4303,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1315,(R Z5353 u100 100),Z1315,Z1315⟩,⟨(R u43 Z2210 43),Z6856,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3339,Z7495,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z751 71),Z4667,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1566,Z5518,Z1566,Z1566⟩,⟨(R Z2479 u64 64),(R (R Z6990 u52 52) u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3566,(R Z7691 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3835,(R (R Z7832 u52 52) u116 116),(R Z163 u12 12)⟩,⟨(R u84 Z1017 84),(R (R Z4830 u12 12) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u43 Z1782 43),Z5762,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R Z2849 u53 53),Z7232,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4032 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R Z4997 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),(R Z6653 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z641,(R Z4374 u100 100),Z641,Z641⟩,⟨Z1358,Z5411,Z1358,Z1358⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z6876 u52 52) u104 104) u116 116),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3388,(R (R Z7550 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4737 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1604 u91 91),Z5586,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u121 Z2547 121),(R Z7028 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,(R (R Z7736 u28 28) u104 104),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R Z7763 u28 28),(R u65 Z22 65)⟩,⟨Z864,(R (R Z4778 u12 12) u76 76),Z864,Z864⟩,⟨(R Z1658 u128 128),Z5637,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2634 u52 52),Z7070,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z270,Z3878,Z270,Z270⟩,⟨Z1076,(R (R Z4854 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1873,Z5855,Z1873,Z1873⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7276 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4095,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1219 84),Z5244,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2100 57),(R Z6769 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3208 126),Z7428,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z689,(R Z4486 u100 100),Z689,Z689⟩,⟨Z1478,(R (R Z5449 u91 91) u100 100),Z1478,Z1478⟩,⟨Z2401,Z6923,Z2401,Z2401⟩,⟨Z3471,(R Z7618 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R (R (R Z7789 u52 52) u104 104) u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z904 84),(R (R Z4797 u12 12) u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1717,(R Z5665 u100 100),Z1717,Z1717⟩,⟨(R u117 Z2748 117),Z7112,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3984 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1113,(R (R Z4882 u12 12) u76 76),Z1113,Z1113⟩,⟨Z1931,Z6245,Z1931,Z1931⟩,⟨(R u121 Z2949 121),Z7301,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z486,Z4248,Z486,Z486⟩,⟨(R u121 Z1268 121),Z5276,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2177,(R Z6840 u28 28),Z2177,Z2177⟩,⟨Z3317,(R (R Z7466 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z722 7),Z4567,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1541 126),(R Z5493 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2448 u107 107),Z6950,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3528,Z7654,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3787,(R (R Z7817 u52 52) u116 116),(R u65 Z71 65)⟩,⟨(R u84 Z947 84),(R (R Z4815 u12 12) u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1760 u100 100),(R Z5693 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2809 126),(R (R (R Z7165 u52 52) u104 104) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4012 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R Z4925 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),(R Z6553 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7337,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z615,(R Z4315 u91 91),Z615,Z615⟩,⟨Z1320,(R Z5360 u100 100),Z1320,Z1320⟩,⟨(R u43 Z2243 43),(R (R Z6861 u52 52) u116 116),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3353,Z7513,Z3353,Z3353⟩⟩,⟨⟨Z774,Z4683,Z774,Z774⟩,⟨Z1577,(R Z5526 u100 100),Z1577,Z1577⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6995 u28 28),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3572,(R (R Z7703 u52 52) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3841,(R Z7843 u104 104),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4835 u12 12) u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1814 u100 100),Z5772,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u117 Z2854 117),(R Z7249 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4041 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z5006,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2033,(R (R Z6666 u52 52) u116 116),Z2033,Z2033⟩,⟨(R u121 Z3055 121),Z7377,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z649,Z4383,Z649,Z649⟩,⟨Z1433,(R Z5425 u91 91),Z1433,Z1433⟩,⟨(R (R Z2294 u76 76) u100 100),Z6884,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3422,Z7556,Z3422,Z3422⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4743 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5592 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z7037,Z2560,Z2560⟩,⟨Z3616,(R Z7741 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,Z7770,(R u65 Z26 65)⟩,⟨(R Z885 u20 20),(R (R Z4783 u12 12) u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1680,Z5645,Z1680,Z1680⟩,⟨Z2652,Z7075,Z2652,Z2652⟩⟩,⟨⟨Z289,Z3882,Z289,Z289⟩,⟨Z1088,(R (R Z4860 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1899,Z6005,Z1899,Z1899⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z7282,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z440,Z4115,Z440,Z440⟩,⟨Z1223,(R Z5248 u100 100),Z1223,Z1223⟩,⟨(R u121 Z2126 121),(R (R Z6791 u52 52) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7444 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z701 u110 110),(R Z4507 u100 100),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1487,(R Z5454 u91 91),Z1487,Z1487⟩,⟨(R u43 Z2406 43),(R Z6927 u104 104),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3491,(R (R (R Z7625 u52 52) u104 104) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R (R Z7796 u52 52) u116 116),(R u1 Z42 1)⟩,⟨Z908,(R (R (R (R Z4801 u12 12) u76 76) u91 91) u100 100),Z908,Z908⟩,⟨Z1724,(R Z5670 u100 100),Z1724,Z1724⟩,⟨(R u117 Z2758 117),(R Z7130 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z3991 u12 12) u76 76) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1118,(R (R Z4887 u12 12) u76 76),Z1118,Z1118⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z6286 u52 52) u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z7309,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z490 u76 76),Z4263,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 Z1280 121),Z5312,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2188 u110 110),(R Z6845 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3321,(R Z7474 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z736 71),Z4623,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1546 126),(R Z5500 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2452 u107 107),(R (R Z6969 u52 52) u116 116),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3534,Z7667,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,Z7822,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z4820 u12 12) u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1764 u100 100),(R Z5700 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2816 126),Z7182,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4022 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R Z4967 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),(R (R Z6593 u52 52) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),Z7347,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z623,(R Z4332 u91 91),Z623,Z623⟩,⟨Z1328,Z5374,Z1328,Z1328⟩,⟨(R u43 Z2248 43),Z6866,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3373,Z7533,Z3373,Z3373⟩⟩,⟨⟨(R Z783 u12 12),Z4704,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1588,(R Z5531 u100 100),Z1588,Z1588⟩,⟨(R u57 Z2509 57),Z7003,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,(R (R Z7716 u52 52) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3860,(R (R Z7849 u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1028,(R (R (R Z4839 u12 12) u76 76) u100 100),Z1028,Z1028⟩,⟨Z1819,Z5782,Z1819,Z1819⟩,⟨Z2860,(R Z7254 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4046 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1197,Z5200,Z1197,Z1197⟩,⟨Z2042,(R Z6685 u104 104),Z2042,Z2042⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7385,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z653,Z4419,Z653,Z653⟩,⟨Z1447,(R Z5433 u91 91),Z1447,Z1447⟩,⟨(R (R Z2316 u46 46) u61 61),Z6894,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3441,Z7582,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4748 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1634,Z5598,Z1634,Z1634⟩,⟨(R (R Z2586 u52 52) u54 54),Z7047,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3620,(R Z7745 u28 28),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R Z7751 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R Z4770 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1643,Z5615,Z1643,Z1643⟩,⟨(R Z2610 u116 116),Z7057,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3866,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1053 117),(R (R (R Z4846 u12 12) u76 76) u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1827,Z5827,Z1827,Z1827⟩,⟨(R u117 Z2866 117),Z7262,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4064 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1207 u20 20),(R Z5215 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2054,(R (R Z6729 u52 52) u116 116),Z2054,Z2054⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7393 u52 52) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4443,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5441 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2332,Z6911,Z2332,Z2332⟩,⟨Z3451,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,Z7778,(R u65 Z31 65)⟩,⟨(R u84 Z894 84),(R (R Z4788 u12 12) u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1698 65),(R Z5655 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,Z7083,Z2659,Z2659⟩⟩,⟨⟨Z294,(R (R Z3895 u12 12) u76 76),Z294,Z294⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4866 u12 12) u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u117 Z1909 117),Z6041,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2939 57),Z7293,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z466 u12 12),Z4211,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1228,(R Z5255 u100 100),Z1228,Z1228⟩,⟨(R Z2157 u46 46),Z6812,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3256,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z707 7),Z4531,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1498 u125 125),(R Z5482 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2429,Z6937,Z2429,Z2429⟩,⟨Z3505,Z7637,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3776,(R Z7803 u104 104),(R u65 Z64 65)⟩,⟨Z932,(R (R (R Z4807 u12 12) u76 76) u91 91),Z932,Z932⟩,⟨Z1744,(R Z5684 u100 100),Z1744,Z1744⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z7150 u52 52) u116 116),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z3998 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1125,(R (R Z4893 u12 12) u76 76),Z1125,Z1125⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6362 u28 28),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u121 Z2963 121),Z7320,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4271,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5340 u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u43 Z2204 43),(R Z6851 u104 104),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3333,(R (R (R Z7481 u52 52) u104 104) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z746 71),Z4651,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1557,Z5514,Z1557,Z1557⟩,⟨(R (R Z2475 u46 46) u64 64),Z6981,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3550,(R (R (R Z7680 u52 52) u104 104) u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R (R Z7828 u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u43 Z1773 43),Z5737,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2833,(R (R Z7213 u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4028 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R Z4994 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),(R Z6633 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7356 u28 28),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z631,(R Z4363 u91 91),Z631,Z631⟩,⟨Z1339,Z5394,Z1339,Z1339⟩,⟨Z2259,Z6873,Z2259,Z2259⟩,⟨Z3384,(R (R Z7544 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z799,(R (R Z4734 u12 12) u76 76),Z799,Z799⟩,⟨(R Z1601 u91 91),Z5575,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u121 Z2541 121),(R Z7017 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,(R Z7733 u28 28),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R (R Z4774 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1655 u128 128),Z5630,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2626,Z7062,Z2626,Z2626⟩⟩,⟨⟨Z267,Z3875,Z267,Z267⟩,⟨(R u117 Z1064 117),(R (R Z4851 u12 12) u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1836,Z5842,Z1836,Z1836⟩,⟨Z2878,(R (R Z7270 u52 52) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z422 65),Z4083,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1213 84),(R Z5235 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2091 57),Z6758,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z7409 u52 52) u116 116),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z681,(R Z4470 u100 100),Z681,Z681⟩,⟨Z1474,(R (R Z5446 u91 91) u100 100),Z1474,Z1474⟩,⟨(R (R Z2344 u110 110) u125 125),Z6920,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3458,(R Z7613 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R (R Z7785 u52 52) u116 116),Z35⟩,⟨(R u84 Z901 84),(R (R Z4793 u12 12) u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1704 65),(R Z5661 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2663 u116 116),Z7101,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z298,(R (R Z3976 u12 12) u76 76),Z298,Z298⟩,⟨Z1108,(R (R Z4878 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1924,Z6146,Z1924,Z1924⟩,⟨(R u57 Z2946 57),Z7298,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z483,Z4227,Z483,Z483⟩,⟨(R u57 Z1242 57),Z5261,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2164,Z6833,Z2164,Z2164⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7459 u52 52) u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4562,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1535 126),(R Z5488 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2437,(R Z6941 u104 104),Z2437,Z2437⟩,⟨Z3522,(R Z7646 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,(R (R (R Z7810 u52 52) u104 104) u116 116),(R u65 Z68 65)⟩,⟨(R Z942 u20 20),(R (R (R Z4812 u12 12) u76 76) u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1757,(R Z5688 u100 100),Z1757,Z1757⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7160,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4006 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R (R Z4901 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6509,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7333 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z599,Z4307,Z599,Z599⟩,⟨Z1316,(R Z5355 u100 100),Z1316,Z1316⟩,⟨(R u43 Z2212 43),Z6857,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3341,(R Z7502 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z758,Z4668,Z758,Z758⟩,⟨Z1569,Z5519,Z1569,Z1569⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6992 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3568,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3837,(R Z7834 u104 104),(R Z164 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z4831 u12 12) u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1788,Z5763,Z1788,Z1788⟩,⟨(R Z2851 u53 53),Z7241,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4038 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R Z4999 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),(R Z6654 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7364,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z644,(R Z4375 u100 100),Z644,Z644⟩,⟨(R Z1363 u28 28),(R (R Z5419 u91 91) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6878,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3390,(R Z7552 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4738 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1605 u91 91),(R Z5587 u100 100),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u121 Z2548 121),(R (R (R Z7029 u52 52) u104 104) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,(R Z7737 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R (R (R Z7764 u28 28) u52 52) u116 116),(R u65 Z23 65)⟩,⟨Z873,(R (R Z4779 u12 12) u76 76),Z873,Z873⟩,⟨Z1659,Z5641,Z1659,Z1659⟩,⟨(R Z2635 u52 52),(R Z7072 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z286,Z3879,Z286,Z286⟩,⟨Z1077,(R (R Z4856 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1876,Z5860,Z1876,Z1876⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7278 u104 104),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4099,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),Z5245,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2115 121),Z6773,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),Z7438,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z692,(R Z4490 u100 100),Z692,Z692⟩,⟨Z1481,(R (R Z5451 u91 91) u100 100),Z1481,Z1481⟩,⟨(R u43 Z2402 43),Z6924,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3472,Z7619,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,Z7791,(R u1 Z39 1)⟩,⟨(R u84 Z905 84),(R (R Z4798 u12 12) u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1718,(R Z5666 u100 100),Z1718,Z1718⟩,⟨(R u117 Z2749 117),Z7119,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3986 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,(R (R Z4883 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1937,Z6246,Z1937,Z1937⟩,⟨(R u121 Z2951 121),(R Z7302 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4251,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1270 121),Z5290,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2183 u110 110),(R Z6841 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3318,Z7468,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z723 7),Z4583,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1542 126),(R Z5494 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2449 u107 107),Z6953,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3530,Z7657,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z88,Z3789,(R Z7818 u104 104),Z88⟩,⟨(R u84 Z950 84),(R (R Z4816 u12 12) u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1761 u100 100),(R Z5695 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2812 126),Z7173,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z334,(R (R Z4018 u12 12) u76 76),Z334,Z334⟩,⟨(R u7 Z1141 7),(R Z4940 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),Z6577,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7338 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z618,(R Z4319 u91 91),Z618,Z618⟩,⟨Z1322,(R Z5361 u100 100),Z1322,Z1322⟩,⟨(R u43 Z2244 43),Z6863,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3355,Z7516,Z3355,Z3355⟩⟩,⟨⟨(R Z779 u12 12),Z4687,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1581,(R Z5527 u100 100),Z1581,Z1581⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6997 u28 28),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3574,(R (R Z7710 u52 52) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z194,Z3854,(R (R (R Z7844 u52 52) u104 104) u116 116),Z194⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4836 u12 12) u76 76),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5774,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u117 Z2855 117),(R Z7250 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4042 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,Z5009,Z1182,Z1182⟩,⟨Z2036,(R Z6677 u104 104),Z2036,Z2036⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7378 u104 104),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z650,Z4399,Z650,Z650⟩,⟨(R u84 Z1435 84),(R Z5426 u91 91),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2295,Z6885,Z2295,Z2295⟩,⟨Z3425,(R (R (R Z7559 u52 52) u104 104) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4744 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5595 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7038,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3617,(R Z7742 u28 28),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,Z7772,(R u65 Z27 65)⟩,⟨(R Z887 u20 20),(R (R (R Z4784 u12 12) u76 76) u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1689 65),Z5646,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2655,Z7076,Z2655,Z2655⟩⟩,⟨⟨Z290,Z3883,Z290,Z290⟩,⟨(R Z1097 u30 30),(R (R Z4861 u12 12) u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u117 Z1900 117),Z6006,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7284 u104 104),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z446,Z4116,Z446,Z446⟩,⟨Z1224,(R Z5250 u100 100),Z1224,Z1224⟩,⟨(R u121 Z2128 121),(R Z6796 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7445 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z702 u110 110),(R Z4508 u100 100),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1490,(R Z5459 u91 91),Z1490,Z1490⟩,⟨(R u43 Z2407 43),Z6929,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3495,Z7627,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,Z7797,(R u1 Z43 1)⟩,⟨Z909,(R (R (R Z4802 u12 12) u76 76) u91 91),Z909,Z909⟩,⟨Z1726,(R Z5671 u100 100),Z1726,Z1726⟩,⟨(R u117 Z2761 117),(R Z7131 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z3992 u12 12) u76 76) u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1119,(R (R Z4888 u12 12) u76 76),Z1119,Z1119⟩,⟨(R (R Z1950 u46 46) u54 54),Z6325,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),(R Z7310 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z491,(R Z4265 u100 100),Z491,Z491⟩,⟨(R Z1282 u91 91),(R (R Z5315 u91 91) u100 100),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u43 Z2194 43),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3323,Z7476,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z739 71),Z4624,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1547,(R Z5502 u91 91),Z1547,Z1547⟩,⟨(R Z2453 u107 107),Z6971,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3545,(R Z7668 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3826,(R Z7823 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z4821 u12 12) u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1765,(R Z5705 u100 100),Z1765,Z1765⟩,⟨(R u126 Z2818 126),(R Z7183 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4023 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R Z4979 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),(R (R Z6594 u52 52) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z7350,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z625,(R Z4339 u91 91),Z625,Z625⟩,⟨Z1331,Z5376,Z1331,Z1331⟩,⟨(R u43 Z2250 43),(R (R Z6867 u52 52) u116 116),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3375,(R (R Z7537 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z787,Z4723,Z787,Z787⟩,⟨Z1589,Z5532,Z1589,Z1589⟩,⟨(R u57 Z2515 57),(R (R Z7007 u52 52) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3591,(R Z7718 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3861,(R (R Z7851 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R (R (R Z4841 u12 12) u76 76) u100 100),Z1044,Z1044⟩,⟨Z1820,Z5786,Z1820,Z1820⟩,⟨(R u117 Z2862 117),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4047 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1202,(R Z5208 u91 91),Z1202,Z1202⟩,⟨Z2044,(R (R Z6694 u52 52) u116 116),Z2044,Z2044⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7386 u52 52) u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z654,(R Z4422 u100 100),Z654,Z654⟩,⟨Z1459,(R Z5435 u91 91),Z1459,Z1459⟩,⟨(R (R Z2318 u46 46) u61 61),Z6895,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3443,(R (R Z7586 u52 52) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4749 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1635,Z5600,Z1635,Z1635⟩,⟨Z2596,(R Z7048 u104 104),Z2596,Z2596⟩,⟨Z3627,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3627,Z3627⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3653,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z4771 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1646,Z5616,Z1646,Z1646⟩,⟨Z2611,Z7059,Z2611,Z2611⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨Z1054,(R (R (R Z4847 u12 12) u76 76) u100 100),Z1054,Z1054⟩,⟨Z1829,Z5829,Z1829,Z1829⟩,⟨Z2868,(R (R Z7263 u52 52) u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z415 65),Z4067,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1209 84),(R Z5221 u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2083,(R Z6738 u28 28),Z2083,Z2083⟩,⟨(R Z3120 u128 128),(R (R Z7395 u52 52) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4447,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5442 u91 91),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2334,(R Z6912 u104 104),Z2334,Z2334⟩,⟨Z3454,Z7599,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,Z7779,(R u65 Z32 65)⟩,⟨Z895,(R (R Z4789 u12 12) u76 76),Z895,Z895⟩,⟨(R u65 Z1700 65),(R Z5657 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2660 u116 116),Z7089,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z295,Z3966,Z295,Z295⟩,⟨Z1103,(R (R Z4867 u12 12) u76 76),Z1103,Z1103⟩,⟨(R u117 Z1911 117),Z6054,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2940 57),Z7294,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z472,Z4215,Z472,Z472⟩,⟨Z1232,(R Z5256 u100 100),Z1232,Z1232⟩,⟨(R Z2159 u46 46),(R (R Z6816 u52 52) u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3257,Z7455,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z710 7),Z4547,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1499 u125 125),(R Z5483 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2430,Z6938,Z2430,Z2430⟩,⟨Z3517,(R (R Z7641 u52 52) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3778,(R (R Z7806 u52 52) u116 116),(R u65 Z65 65)⟩,⟨Z935,(R (R (R Z4808 u12 12) u76 76) u91 91),Z935,Z935⟩,⟨Z1746,(R Z5685 u100 100),Z1746,Z1746⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7153 u104 104),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z3999 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1126,(R (R Z4895 u12 12) u76 76),Z1126,Z1126⟩,⟨(R (R Z1972 u104 104) u110 110),Z6377,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7325,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4283,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1312 u28 28),Z5344,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u43 Z2207 43),Z6852,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3335,(R (R Z7484 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z748 71),Z4663,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1558,Z5515,Z1558,Z1558⟩,⟨(R (R Z2477 u46 46) u64 64),Z6983,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3563,(R (R Z7683 u52 52) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3832,(R (R Z7830 u52 52) u116 116),Z141⟩,⟨(R u84 Z1010 84),(R (R Z4827 u12 12) u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u43 Z1776 43),Z5741,(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨Z2834,Z7221,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4030 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),(R Z4995 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R Z6634 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3031 57),(R (R Z7357 u28 28) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z632,(R Z4367 u91 91),Z632,Z632⟩,⟨Z1340,Z5395,Z1340,Z1340⟩,⟨Z2280,(R Z6874 u104 104),Z2280,Z2280⟩,⟨Z3385,Z7546,Z3385,Z3385⟩⟩,⟨⟨Z800,(R (R Z4735 u12 12) u76 76),Z800,Z800⟩,⟨(R Z1602 u91 91),Z5576,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u121 Z2542 121),(R (R Z7020 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3608,(R Z7734 u28 28),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R (R Z7760 u28 28) u104 104),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R (R Z4776 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1656 u128 128),Z5632,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2630,(R Z7063 u104 104),Z2630,Z2630⟩⟩,⟨⟨Z268,Z3876,Z268,Z268⟩,⟨(R u117 Z1067 117),(R (R Z4852 u12 12) u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1839 u52 52),Z5846,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2888,(R Z7273 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z424 65),Z4091,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1215 84),Z5239,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6761,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u126 Z3204 126),Z7417,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z683,(R Z4475 u100 100),Z683,Z683⟩,⟨Z1475,(R (R Z5447 u91 91) u100 100),Z1475,Z1475⟩,⟨(R (R Z2345 u110 110) u125 125),Z6921,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3469,Z7615,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R Z7787 u104 104),(R u1 Z36 1)⟩,⟨(R u84 Z902 84),(R (R Z4794 u12 12) u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1706,(R Z5662 u100 100),Z1706,Z1706⟩,⟨(R Z2664 u116 116),Z7107,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3982 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1110,(R (R Z4880 u12 12) u76 76),Z1110,Z1110⟩,⟨Z1925,(R Z6149 u104 104),Z1925,Z1925⟩,⟨(R u57 Z2947 57),Z7299,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z484,Z4243,Z484,Z484⟩,⟨(R u57 Z1245 57),Z5265,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2166,(R (R Z6837 u52 52) u116 116),Z2166,Z2166⟩,⟨(R (R Z3261 u125 125) u128 128),Z7461,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4563,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1536 126),(R Z5489 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2441,(R (R Z6944 u52 52) u116 116),Z2441,Z2441⟩,⟨Z3524,(R Z7648 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3784,(R (R Z7813 u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z943,(R (R Z4813 u12 12) u76 76),Z943,Z943⟩,⟨Z1758,(R Z5691 u100 100),Z1758,Z1758⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z7161 u52 52) u116 116),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4008 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R (R Z4902 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,(R Z6545 u28 28),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7334,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z609,Z4308,Z609,Z609⟩,⟨Z1317,(R Z5357 u100 100),Z1317,Z1317⟩,⟨(R u43 Z2215 43),(R Z6858 u104 104),(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨Z3351,Z7506,Z3351,Z3351⟩⟩,⟨⟨Z762,Z4671,Z762,Z762⟩,⟨Z1571,(R Z5521 u100 100),Z1571,Z1571⟩,⟨Z2487,(R Z6993 u28 28),Z2487,Z2487⟩,⟨Z3569,Z7698,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3839,(R (R (R Z7835 u52 52) u104 104) u116 116),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4832 u12 12) u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1803,Z5765,Z1803,Z1803⟩,⟨(R u117 Z2852 117),Z7242,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4039 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R Z5000 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),Z6662,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3045 121),Z7370,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z646,(R Z4376 u100 100),Z646,Z646⟩,⟨(R Z1364 u28 28),(R Z5421 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R Z6879 u52 52) u116 116),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3413,Z7554,Z3413,Z3413⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4739 u12 12) u76 76) u100 100),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1606,(R Z5588 u100 100),Z1606,Z1606⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7032 u52 52) u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3614,(R Z7738 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R (R (R Z7766 u28 28) u52 52) u116 116),(R u65 Z24 65)⟩,⟨Z881,(R (R Z4781 u12 12) u76 76),Z881,Z881⟩,⟨(R u1 Z1663 1),Z5642,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2637 u52 52),Z7073,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z287,Z3880,Z287,Z287⟩,⟨Z1079,(R (R Z4857 u12 12) u76 76),Z1079,Z1079⟩,⟨(R Z1894 u53 53),Z5862,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7280,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4100,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1221 84),Z5246,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2117 121),(R (R Z6777 u52 52) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3211,(R Z7439 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z695,(R Z4491 u100 100),Z695,Z695⟩,⟨Z1484,(R (R Z5452 u91 91) u100 100),Z1484,Z1484⟩,⟨Z2403,Z6925,Z2403,Z2403⟩,⟨Z3473,Z7620,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R (R Z7792 u52 52) u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z906 84),(R (R (R Z4799 u12 12) u76 76) u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1720,(R Z5667 u100 100),Z1720,Z1720⟩,⟨(R u117 Z2755 117),Z7122,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z3988 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1115,(R (R Z4884 u12 12) u76 76),Z1115,Z1115⟩,⟨(R (R Z1945 u46 46) u54 54),Z6270,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),(R (R Z7305 u52 52) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4255 u91 91),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1271 121),Z5295,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2185 u110 110),(R Z6842 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3319,(R Z7469 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z725 7),Z4584,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1544 126),(R Z5497 u91 91),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2450 u107 107),(R (R Z6957 u52 52) u116 116),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3531,(R (R Z7658 u52 52) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3792,Z7820,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u91 91),(R (R Z4818 u12 12) u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1762 u100 100),(R Z5696 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2813 126),Z7176,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4019 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z4944,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),(R Z6581 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7340,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z620,(R (R Z4322 u91 91) u100 100),Z620,Z620⟩,⟨Z1325,Z5363,Z1325,Z1325⟩,⟨(R u43 Z2245 43),(R Z6864 u104 104),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3357,(R (R Z7520 u52 52) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z780 u12 12),Z4688,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1582,(R Z5529 u100 100),Z1582,Z1582⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z6999 u28 28) u52 52) u116 116),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3575,Z7712,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3858,(R (R (R Z7846 u52 52) u104 104) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R (R Z4837 u12 12) u76 76),Z1023,Z1023⟩,⟨(R (R Z1816 u100 100) u107 107),Z5777,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2856,(R Z7251 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4043 u12 12) u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1184,Z5013,Z1184,Z1184⟩,⟨Z2038,(R (R (R Z6681 u52 52) u104 104) u116 116),Z2038,Z2038⟩,⟨Z3071,(R (R Z7381 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z651,Z4411,Z651,Z651⟩,⟨(R u84 Z1438 84),(R Z5429 u91 91),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2310,Z6889,Z2310,Z2310⟩,⟨Z3427,(R (R Z7562 u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4745 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5596 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2582 u52 52) u54 54),Z7041,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3618,(R (R Z7743 u28 28) u104 104),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3712,(R (R Z7774 u52 52) u116 116),(R u65 Z28 65)⟩,⟨Z889,(R (R Z4785 u12 12) u76 76),Z889,Z889⟩,⟨(R u65 Z1692 65),Z5651,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2656,(R Z7077 u104 104),Z2656,Z2656⟩⟩,⟨⟨Z291,Z3884,Z291,Z291⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4862 u12 12) u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1902,(R (R Z6021 u52 52) u116 116),Z1902,Z1902⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R (R Z7285 u52 52) u104 104) u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z459,(R Z4195 u91 91),Z459,Z459⟩,⟨(R u84 Z1225 84),(R Z5251 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2131 u107 107),Z6800,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7446 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z703 u110 110),(R Z4510 u100 100),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1495 u125 125),(R Z5468 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u43 Z2412 43),(R (R Z6930 u52 52) u116 116),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3498,(R (R Z7628 u52 52) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R Z7798 u104 104),(R u1 Z44 1)⟩,⟨Z910,(R (R (R Z4803 u12 12) u76 76) u91 91),Z910,Z910⟩,⟨Z1729,(R Z5680 u100 100),Z1729,Z1729⟩,⟨(R u117 Z2764 117),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z3994 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1121,(R (R Z4889 u12 12) u76 76),Z1121,Z1121⟩,⟨Z1956,Z6326,Z1956,Z1956⟩,⟨(R u121 Z2957 121),Z7313,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4266 u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1288,(R Z5319 u91 91),Z1288,Z1288⟩,⟨(R u43 Z2196 43),(R Z6847 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3325,(R (R Z7477 u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z740 71),Z4643,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1553,(R Z5508 u91 91),Z1553,Z1553⟩,⟨Z2454,Z6976,Z2454,Z2454⟩,⟨Z3546,(R (R Z7671 u52 52) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3827,(R Z7824 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1001 84),(R (R Z4823 u12 12) u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1768,(R Z5707 u100 100),Z1768,Z1768⟩,⟨Z2825,Z7196,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4024 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),Z4989,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),Z6602,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R (R Z7351 u52 52) u116 116),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z626,(R Z4340 u91 91),Z626,Z626⟩,⟨Z1336,Z5381,Z1336,Z1336⟩,⟨Z2253,(R Z6869 u104 104),Z2253,Z2253⟩,⟨Z3378,Z7539,Z3378,Z3378⟩⟩,⟨⟨Z788,Z4724,Z788,Z788⟩,⟨Z1594,Z5543,Z1594,Z1594⟩,⟨(R u57 Z2521 57),Z7010,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3593,(R (R Z7721 u52 52) u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3862,(R (R Z7852 u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1046 u53 53),(R (R (R Z4842 u12 12) u76 76) u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1822,Z5817,Z1822,Z1822⟩,⟨(R u117 Z2863 117),Z7258,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4048 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u20 20),(R Z5209 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2047,(R (R Z6702 u52 52) u116 116),Z2047,Z2047⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7387,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z657,Z4427,Z657,Z657⟩,⟨Z1461,(R Z5436 u91 91),Z1461,Z1461⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6899 u52 52) u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3445,(R Z7590 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4750 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1637,Z5601,Z1637,Z1637⟩,⟨Z2605,Z7054,Z2605,Z2605⟩,⟨Z3641,(R Z7747 u28 28),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34063 ok34063)
