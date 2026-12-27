import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s37504 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116992772475125814) (lf 972886383511928902) (lf 155653)) (node (lf 15100813457) (lf 1035927976967716918) (lf 15100813457) (lf 15100813457)) (node (lf 1035941177349128326) (lf 1130494776001740822) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927759) (lf 8191246156226359771144) (lf 7449927759) (lf 7449927759))) (node (node (lf 1663115) (lf 119856096428122) (lf 118754235842640) (lf 1663115)) (node (lf 32438747504683) (lf 1035947767908483136) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 1130507971215212582) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 8191210129628363997196) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 9150404810258172526636) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 9150666041026793046100) (lf 12148170915) (lf 12148170915)) (node (lf 51683154083914) (lf 134703328591940) (lf 51683154083914) (lf 51683154083914)) (node (lf 3244303) (lf 8781397861293667696666) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 1026943872423198772) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592303) (lf 138001058430984) (lf 4362592303) (lf 4362592303)) (node (lf 55531914428452) (lf 828747002958528520) (lf 55531914428452) (lf 55531914428452)) (node (lf 3277151) (lf 882796791798988838) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335431) (lf 131950724382778) (lf 1071978769453793374) (lf 1335431)) (node (lf 15235113123) (lf 981896874993221690) (lf 15235113123) (lf 15235113123)) (node (lf 7046995977) (lf 1130493676758532122) (lf 7046995977) (lf 7046995977)) (node (lf 62129789796400) (lf 6124985642184786214924) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 7527046286980775231620) (lf 1080990363735162982) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055082509) (lf 954875276960628812) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 1130512369530224682) (lf 1728595) (lf 1728595)) (node (lf 2105595) (lf 6272613642368306118676) (lf 2105595) (lf 2105595))) (node (node (lf 12147990677) (lf 9150503889449974857772) (lf 12147990677) (lf 12147990677)) (node (lf 9002857884217955877012) (lf 136347495776342) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101305037) (lf 134704670638160) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 891797395594592282) (lf 3244315) (lf 3244315))) (node (node (lf 18143888187405) (lf 918834384642457654) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 1130485979237498892) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 7453223270889304653832) (lf 131407143526599) (lf 131407143526599)) (node (lf 123155772432412) (lf 8781442906086034505770) (lf 123155772432412) (lf 123155772432412)))) (node (node (node (lf 2483200005) (lf 136348770959424) (lf 1071961172301447230) (lf 2483200005)) (node (lf 125906229502117) (lf 1035947767908483130) (lf 125906229502117) (lf 125906229502117)) (node (lf 113813212455107) (lf 1130496975696117792) (lf 113813212455107) (lf 113813212455107)) (node (lf 679987) (lf 828747003226963980) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 123155771768860) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488437388) (lf 1026932872340865100) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48384216432660) (lf 134701986414640) (lf 48384216432660) (lf 48384216432660)) (node (lf 7986864191) (lf 7969876226739257507860) (lf 7986864191) (lf 7986864191))) (node (node (lf 12282159251) (lf 1035951071141085228) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 1080989269927788644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269275294) (lf 5534653800828964536328) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260711) (lf 999887084515360800) (lf 3260711) (lf 3260711))) (node (node (lf 8117414157133615890572) (lf 1035927976698970166) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 134699570298892) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 7453250292487068925960) (lf 66528037642343) (lf 66528037642343)) (node (lf 1116987273641295879) (lf 93465468338218) (lf 1116987273641295879) (lf 1116987273641295879)))) (node (node (node (lf 1122439) (lf 1117009265149542484) (lf 999906876395864132) (lf 1122439)) (node (lf 12416508069) (lf 131948912394298) (lf 12416508069) (lf 12416508069)) (node (lf 42336164282380) (lf 138001058660388) (lf 42336164282380) (lf 42336164282380)) (node (lf 9224480056518695862450) (lf 7305658327697637818380) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 792721505079361672) (lf 9150566931048665137180) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11215908654132681342992) (lf 8855419056655101018196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 4353854988144777773126) (lf 134706147819630) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3260675) (lf 1071957876451164182) (lf 3260675) (lf 3260675))) (node (node (lf 14564139157) (lf 98963160514612) (lf 14564139157) (lf 14564139157)) (node (lf 32439015923739) (lf 1103458883646619656) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181475939) (lf 8191020976244990836744) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 7453250308979743342630) (lf 3162439) (lf 3162439))) (node (node (lf 10671579287) (lf 981884780365398070) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276495052932) (lf 138001058529300) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175177933) (lf 7231979435594699227144) (lf 16175177933) (lf 16175177933)) (node (lf 1116991672963498036) (lf 891817192172601406) (lf 1116991672963498036) (lf 1116991672963498036))))) (node (node (node (node (lf 286731) (lf 112159514787898) (lf 111063023091786) (lf 286731)) (node (lf 2885984291) (lf 1116992771199942710) (lf 2885984291) (lf 2885984291)) (node (lf 4765294601) (lf 1130507970141470742) (lf 4765294601) (lf 4765294601)) (node (lf 131957436235982) (lf 8191264170624869285896) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 42334217805837) (lf 125359359090788) (lf 1071975465952804952) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 125359358771264) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 137999850012710) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 999876089399083020) (lf 2039929) (lf 2039929))) (node (node (lf 46731190509573) (lf 981879282807029804) (lf 46731190509573) (lf 46731190509573)) (node (lf 819754100241744018) (lf 1080983764853276758) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122610245066907) (lf 138001997496390) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178773) (lf 855785094605422618) (lf 3178773) (lf 3178773))) (node (node (lf 120407194837147) (lf 1117015864970772532) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341807) (lf 1103490769484300296) (lf 4228341807) (lf 4228341807)) (node (lf 1099008066820260004) (lf 7453178234893030866952) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3252619) (lf 909818389563260966) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 112159514787904) (lf 882809985938522174) (lf 1597579)) (node (lf 55528894341157) (lf 112157300195386) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047159817) (lf 138001058578458) (lf 7047159817) (lf 7047159817)) (node (lf 141303419363505) (lf 7010429357724455305228) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 81605370723245044590002182) (lf 1117024657037197319) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26391299260428) (lf 9150539935839179931724) (lf 26391299260428) (lf 26391299260428)) (node (lf 6107619411) (lf 1130525563669954602) (lf 6107619411) (lf 6107619411)) (node (lf 2105589) (lf 7305631310497920057364) (lf 2105589) (lf 2105589))) (node (node (lf 14295670933) (lf 8412670155297269645356) (lf 14295670933) (lf 14295670933)) (node (lf 34638307680279) (lf 123159932911706) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832738461) (lf 134706147213392) (lf 14832738461) (lf 14832738461)) (node (lf 3178785) (lf 8191327230915257237530) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397517) (lf 123157516599350) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570650179) (lf 1130491476795719692) (lf 5570650179) (lf 5570650179)) (node (lf 135805726941351) (lf 7231871349203642138632) (lf 135805726941351) (lf 135805726941351)) (node (lf 1080949681804935196) (lf 999900283755282474) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 13221568645) (lf 123158993657932) (lf 8781650082664010203198) (lf 13221568645)) (node (lf 1368103) (lf 125359358771258) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 1130511269347491872) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007267) (lf 7453178237092054122508) (lf 2007267) (lf 2007267))) (node (node (lf 2214731785) (lf 85769021030428) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 9150621000632472748108) (lf 7449485359) (lf 7449485359)) (node (lf 119311307415701) (lf 138001461477438) (lf 119311307415701) (lf 119311307415701)) (node (lf 7919747134) (lf 999880487445594132) (lf 7919747134) (lf 7919747134))) (node (node (lf 14563860629) (lf 9150611975841031946284) (lf 14563860629) (lf 14563860629)) (node (lf 12416639157) (lf 136354475212906) (lf 12416639157) (lf 12416639157)) (node (lf 141302345490649) (lf 6272523563778688778248) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195179) (lf 7010528450110397169700) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 7822338321638029361206) (lf 4228128799) (lf 4228128799)) (node (lf 6778691653) (lf 137998105378828) (lf 6778691653) (lf 6778691653)) (node (lf 7584161893) (lf 7010555456314998652936) (lf 7584161893) (lf 7584161893)) (node (lf 98965375156276) (lf 1071950177185366058) (lf 98965375156276) (lf 98965375156276)))) (node (node (node (lf 1122313) (lf 15033524310) (lf 972886377069412422) (lf 1122313)) (node (lf 12416508041) (lf 123158993141824) (lf 12416508041) (lf 12416508041)) (node (lf 130305886822541) (lf 1103490771363348516) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007221) (lf 7010528436916257636364) (lf 2007221) (lf 2007221))) (node (node (lf 5570207763) (lf 1117015863360159772) (lf 5570207763) (lf 5570207763)) (node (lf 16174686381) (lf 123159530258516) (lf 16174686381) (lf 16174686381)) (node (lf 66526426882133) (lf 1130514569895690302) (lf 66526426882133) (lf 66526426882133)) (node (lf 3350935) (lf 8191327228716233981974) (lf 3350935) (lf 3350935))) (node (node (lf 14564139145) (lf 1116991671687970868) (lf 14564139145) (lf 14564139145)) (node (lf 32438948806682) (lf 1130485978969063432) (lf 32438948806682) (lf 32438948806682)) (node (lf 15504023779) (lf 828744803935240200) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 8781442903887011250214) (lf 3293511) (lf 3293511))) (node (node (lf 14966579351) (lf 1116992771199778870) (lf 14966579351) (lf 14966579351)) (node (lf 5839052867) (lf 1103490770289606676) (lf 5839052867) (lf 5839052867)) (node (lf 15906480301) (lf 8191210127429340741640) (lf 15906480301) (lf 15906480301)) (node (lf 918834388870463542) (lf 999903583229689918) (lf 918834388870463542) (lf 918834388870463542))))) (node (node (node (node (lf 548899) (lf 119855827861562) (lf 118759604551760) (lf 548899)) (node (lf 3422904355) (lf 119852807749690) (lf 3422904355) (lf 3422904355)) (node (lf 7047159879) (lf 137998776270870) (lf 7047159879) (lf 7047159879)) (node (lf 131957436235982) (lf 74773770665992) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 81000834017453136398098442) (lf 131956428857456) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 94569476931722) (lf 125351439925312) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040714443) (lf 137999850209318) (lf 16040714443) (lf 16040714443)) (node (lf 8121139288) (lf 6272586620770541846548) (lf 8121139288) (lf 8121139288))) (node (node (lf 10182981046450943836164) (lf 954857684640202796) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3557064724) (lf 15033253974) (lf 3557064724) (lf 3557064724)) (node (lf 9224371956933029609626) (lf 138001997692998) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162391) (lf 999900282681540634) (lf 3162391) (lf 3162391))) (node (node (lf 8043492070650799079562) (lf 9150611980239078457396) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564830) (lf 134699301863432) (lf 1564830) (lf 1564830)) (node (lf 1892455) (lf 828750301493461000) (lf 1892455) (lf 1892455)) (node (lf 810733704162213916) (lf 91266445082662) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 7158066364012550996100) (lf 15032909835) (lf 891817185193279550) (lf 7158066364012550996100)) (node (lf 12148056227) (lf 1035944469373550650) (lf 12148056227) (lf 12148056227)) (node (lf 58829979623499) (lf 1130514567479771162) (lf 58829979623499) (lf 58829979623499)) (node (lf 1153054011731837104) (lf 666609716033650700) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1695889) (lf 819740897981153308) (lf 1695889) (lf 1695889)) (node (lf 103915728511141) (lf 1080976068271849548) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569923) (lf 138001058758704) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 828753600833699860) (lf 2007277) (lf 2007277))) (node (node (lf 117110136283269) (lf 123156845740076) (lf 117110136283269) (lf 117110136283269)) (node (lf 531458844581576742) (lf 9150612001129799385178) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 6376054815) (lf 134704670769240) (lf 6376054815) (lf 6376054815)) (node (lf 3326241) (lf 882806692772347936) (lf 3326241) (lf 3326241))) (node (node (lf 103914386186381) (lf 1080963973643714614) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161584323) (lf 1130496974353940492) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846502) (lf 7969741112153366380552) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 954857688331354156) (lf 855777393057972266) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 11074183301) (lf 1117004867103031372) (lf 7969885260326791331908) (lf 11074183301)) (node (lf 10847144912192639614982) (lf 136354475212858) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 981897982089117834) (lf 1103500666699710496) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023651) (lf 7010483400919983849484) (lf 2023651) (lf 2023651))) (node (node (lf 5436088337) (lf 954848888681562140) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 123159530094676) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 138001998348358) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018081) (lf 828753600967917590) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416376969) (lf 9150666019036560490540) (lf 12416376969) (lf 12416376969)) (node (lf 16711622839) (lf 9150621013826612281444) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564942040) (lf 630578719991365640) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178801) (lf 972878685588357156) (lf 3178801) (lf 3178801))) (node (node (lf 6375596059) (lf 8486421108292781178934) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 1103469879568367636) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076801067) (lf 882806691161735176) (lf 61030076801067) (lf 61030076801067)) (node (lf 98965375336500) (lf 972878686393663536) (lf 98965375336500) (lf 98965375336500)))) (node (node (node (lf 1138699) (lf 9329000534) (lf 8191327255104513048646) (lf 1138699)) (node (lf 12416589961) (lf 1026937269984591936) (lf 12416589961) (lf 12416589961)) (node (lf 1062970472097464460) (lf 137999715794980) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8121147479) (lf 882806691430170636) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 1035913683316555804) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 1026937270387376212) (lf 1466419) (lf 1466419)) (node (lf 15101272277) (lf 138001460822078) (lf 15101272277) (lf 15101272277)) (node (lf 3293449) (lf 7010483408616565243930) (lf 3293449) (lf 3293449))) (node (node (lf 972878684649324680) (lf 8486457135990288580660) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 103915929829532) (lf 1130493675550572552) (lf 103915929829532) (lf 103915929829532)) (node (lf 15504007331) (lf 7453160220494521352200) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 909828290939273254) (lf 3244363) (lf 3244363))) (node (node (lf 35736342732817) (lf 1026943872557416502) (lf 35736342732817) (lf 35736342732817)) (node (lf 56630687883331) (lf 1103500665894404116) (lf 56630687883331) (lf 56630687883331)) (node (lf 7584211051) (lf 7453367386077380771848) (lf 7584211051) (lf 7584211051)) (node (lf 100064886964278) (lf 909834889216999492) (lf 100064886964278) (lf 100064886964278))))) (node (node (node (node (lf 1204357) (lf 126453166161978) (lf 999917876880851032) (lf 1204357)) (node (lf 12013838499) (lf 7114063930) (lf 12013838499) (lf 12013838499)) (node (lf 7047094341) (lf 137998776467478) (lf 7047094341) (lf 7047094341)) (node (lf 62129856913457) (lf 8781650052977196253192) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6346382602072256233604) (lf 1080989264223535204) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 1117019159478976576) (lf 1417261) (lf 1417261)) (node (lf 1071978770998051014) (lf 138001058709546) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9445854497302812229816) (lf 7305604288900155785236) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 99516339626131) (lf 8043699245025388494892) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915996881045) (lf 1080989262411497558) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832853205) (lf 1130525565817438282) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 8781505947684724785178) (lf 3293463) (lf 3293463))) (node (node (lf 1286173) (lf 1080962874132480052) (lf 1286173) (lf 1286173)) (node (lf 35738289045536) (lf 137997836943368) (lf 35738289045536) (lf 35738289045536)) (node (lf 61029808365607) (lf 720650714149552136) (lf 61029808365607) (lf 61029808365607)) (node (lf 918820095219302428) (lf 828759099868315690) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 2483101701) (lf 126453166161984) (lf 909831585313407038) (lf 2483101701)) (node (lf 15369347237) (lf 15033090106) (lf 15369347237) (lf 15369347237)) (node (lf 99739700883462732043010058) (lf 1130534358689366042) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 8781316788803793485836) (lf 974931) (lf 974931))) (node (node (lf 1695879) (lf 9150404801462079504412) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488486564) (lf 1026943874033811532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 46734814781461) (lf 134701986218032) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941693) (lf 7231979442191768993812) (lf 1941693) (lf 1941693))) (node (node (lf 10256632915856606773254) (lf 1116987273641639980) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107859607) (lf 1117012562409242714) (lf 101717107859607) (lf 101717107859607)) (node (lf 123160269373646) (lf 1130534363252768862) (lf 123160269373646) (lf 123160269373646)) (node (lf 3309861) (lf 1071957877122252832) (lf 3309861) (lf 3309861))) (node (node (lf 8117288054694580748428) (lf 100061330014262) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235342531) (lf 1103489670241091596) (lf 15235342531) (lf 15235342531)) (node (lf 9076870067985174806694) (lf 6494019600652427411464) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1026915282369413164) (lf 882798992432857130) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 73735) (lf 1026937272601968724) (lf 972885277557784644) (lf 73735)) (node (lf 15503646887) (lf 1117018059967332410) (lf 15503646887) (lf 15503646887)) (node (lf 42336231399437) (lf 1130534359092019232) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056371) (lf 7969714092754625363980) (lf 2056371) (lf 2056371))) (node (node (lf 11879456909) (lf 85769021210652) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446959) (lf 1080980466318360660) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232641470487) (lf 134704671424600) (lf 52232641470487) (lf 52232641470487)) (node (lf 3187075) (lf 909828289865531414) (lf 3187075) (lf 3187075))) (node (node (lf 12416458901) (lf 8855256909476329340980) (lf 12416458901) (lf 12416458901)) (node (lf 2039993) (lf 1080990361923174502) (lf 2039993) (lf 2039993)) (node (lf 1153045214564909216) (lf 5682263782215928414216) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3309873) (lf 8781505953182282924068) (lf 3309873) (lf 3309873))) (node (node (lf 10805829787) (lf 8412670160794827784246) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182341) (lf 1130494775867523092) (lf 125908377182341) (lf 125908377182341)) (node (lf 60480320978986) (lf 972878683709308936) (lf 60480320978986) (lf 60480320978986)) (node (lf 1035926879670681652) (lf 8781541988576371720240) (lf 1035926879670681652) (lf 1035926879670681652)))) (node (node (node (lf 614411) (lf 123159933182042) (lf 1071965570348154950) (lf 614411)) (node (lf 101166211170440) (lf 1117009263874179136) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465227) (lf 1130534359360454692) (lf 5436465227) (lf 5436465227)) (node (lf 974903) (lf 999900281742016524) (lf 974903) (lf 974903))) (node (node (lf 14161207443) (lf 9150666010240467468316) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 8855473099850629562452) (lf 3557187603) (lf 3557187603)) (node (lf 1794139) (lf 1130514570298343492) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 7969714100451206758426) (lf 3260685) (lf 3260685))) (node (node (lf 50031738724379) (lf 1116991671688151092) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592315) (lf 1130496974085505032) (lf 4362592315) (lf 4362592315)) (node (lf 57731139264549) (lf 675614717875765256) (lf 57731139264549) (lf 57731139264549)) (node (lf 3178833) (lf 101166210678822) (lf 3178833) (lf 3178833))) (node (node (lf 10805829789) (lf 8486529194683838267446) (lf 10805829789) (lf 10805829789)) (node (lf 113263053914246) (lf 1130534358286712852) (lf 113263053914246) (lf 113263053914246)) (node (lf 7584211023) (lf 882780300735184904) (lf 7584211023) (lf 7584211023)) (node (lf 1035927978913873974) (lf 107764488405060) (lf 1035927978913873974) (lf 1035927978913873974)))))) (node (node (node (node (node (lf 286725) (lf 4295442443) (lf 999907981276201030) (lf 286725)) (node (lf 1008894837821505680) (lf 8855473083357955145782) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5436399685) (lf 1130496975025029142) (lf 5436399685) (lf 5436399685)) (node (lf 7449927727) (lf 891787499989942280) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 1080983766665396314) (lf 122052770775120) (lf 1155085)) (node (lf 58827831877675) (lf 119853881704512) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1103490771497566246) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 8781505939988143390732) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004465171) (lf 94562295431212) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170899) (lf 123159932780630) (lf 12148170899) (lf 12148170899)) (node (lf 51683154083866) (lf 1130534361507938372) (lf 51683154083866) (lf 51683154083866)) (node (lf 3260687) (lf 6494019610548032061466) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897477251082) (lf 1035951071677956148) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592287) (lf 1103486371437723656) (lf 4362592287) (lf 4362592287)) (node (lf 57181383196708) (lf 7010456377123196321800) (lf 57181383196708) (lf 57181383196708)) (node (lf 3318163) (lf 7453376409769309945894) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 136347495383047) (lf 130854232637544) (lf 1597575)) (node (lf 8338730055520019054755) (lf 123158993141818) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047159889) (lf 1130494776270176282) (lf 7047159889) (lf 7047159889)) (node (lf 62129789599792) (lf 6272559594774731063308) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 385035) (lf 1117019160754192486) (lf 385035) (lf 385035)) (node (lf 26391299309604) (lf 8043735291414593568844) (lf 26391299309604) (lf 26391299309604)) (node (lf 5839167571) (lf 1130514568553513002) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 828750302298767380) (lf 2056429) (lf 2056429))) (node (node (lf 14295474325) (lf 954857684774584364) (lf 14295474325) (lf 14295474325)) (node (lf 9002857885867424645268) (lf 1117024657037197398) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101304989) (lf 138003608223824) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 8781541976481743814682) (lf 3277083) (lf 3277083))) (node (node (lf 15944663597068) (lf 954863182198292534) (lf 15944663597068) (lf 15944663597068)) (node (lf 4765294659) (lf 1103466580496564236) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526567) (lf 6272640657369000624136) (lf 131407143526567) (lf 131407143526567)) (node (lf 1026906486276390940) (lf 855785095679164458) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 4630814725) (lf 954875280517398604) (lf 8191327250706466537534) (lf 4630814725)) (node (lf 125905692565637) (lf 119853881704506) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416455883) (lf 1130500274231050272) (lf 120410416455883) (lf 120410416455883)) (node (lf 64877763379250) (lf 7010456379322219577356) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 2214731789) (lf 85769020981276) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 8855464088253328293964) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530437) (lf 138000521297968) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986733119) (lf 891794095449096212) (lf 7986733119) (lf 7986733119))) (node (node (lf 12282224791) (lf 1117015864433901612) (lf 12282224791) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 1117018066946818148) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610177917086) (lf 5682227753418909384712) (lf 122610177917086) (lf 122610177917086)) (node (lf 3309863) (lf 87967910199328) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 100062672191542) (lf 1302559) (lf 1302559)) (node (lf 46734412128323) (lf 137998105182220) (lf 46734412128323) (lf 46734412128323)) (node (lf 7584161895) (lf 765686708812726280) (lf 7584161895) (lf 7584161895)) (node (lf 1116987274916986924) (lf 1071950177185169450) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1237127) (lf 119856096297046) (lf 1071964470836527172) (lf 1237127)) (node (lf 11208532105) (lf 136347495776314) (lf 11208532105) (lf 11208532105)) (node (lf 43985633050636) (lf 1130507971080994852) (lf 43985633050636) (lf 43985633050636)) (node (lf 2040053) (lf 8781397853597086302220) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 1026943870812586012) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 9150566961834990714964) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 4353854987594686316566) (lf 138004682702958) (lf 4353854987594686316566) (lf 4353854987594686316566)) (node (lf 3293443) (lf 891795194960723990) (lf 3293443) (lf 3293443))) (node (node (lf 12416458889) (lf 1116991671687921716) (lf 12416458889) (lf 12416458889)) (node (lf 34088820293674) (lf 1130480481410842632) (lf 34088820293674) (lf 34088820293674)) (node (lf 7181492323) (lf 666607518621007880) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 8781415882289246978086) (lf 3211591) (lf 3211591))) (node (node (lf 12819095707) (lf 123157516828726) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 1103486372243030036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177901) (lf 7305766411889671651336) (lf 16175177901) (lf 16175177901)) (node (lf 100064886734902) (lf 909831590682116158) (lf 100064886734902) (lf 100064886734902))))) (node (node (node (node (lf 548875) (lf 116557561364538) (lf 972888582535184458) (lf 548875)) (node (lf 2886000675) (lf 9150666024534118629430) (lf 2886000675) (lf 2886000675)) (node (lf 5973352519) (lf 1130511268676403222) (lf 5973352519) (lf 5973352519)) (node (lf 16108085478) (lf 909801898499457032) (lf 16108085478) (lf 16108085478))) (node (node (lf 80999653353768227677749252) (lf 126458870718566) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 126458870415424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 1103500667102363686) (lf 7449862223) (lf 7449862223)) (node (lf 66528440295513) (lf 76972793921548) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 46732801187861) (lf 123156845510700) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 1117012562409111638) (lf 1482805) (lf 1482805)) (node (lf 122610245001371) (lf 1103500669249847366) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 882806692369694746) (lf 3195157) (lf 3195157))) (node (node (lf 120407060603027) (lf 8486529193584326639668) (lf 120407060603027) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 1130512367248523272) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1099004218327990436) (lf 693629114774667272) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3187075) (lf 909818391173873702) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 116557561364544) (lf 7969876249829001691198) (lf 1335443)) (node (lf 55528894275589) (lf 1117004865827602490) (lf 55528894275589) (lf 55528894275589)) (node (lf 1663051) (lf 1130507970409906202) (lf 1663051) (lf 1663051)) (node (lf 140753663541484) (lf 7231790286609372577804) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1187979) (lf 1117024658312331376) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 981896874993303628) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 134701583761450) (lf 14698586323) (lf 14698586323)) (node (lf 2105581) (lf 7453205263087864905748) (lf 2105581) (lf 2105581))) (node (node (lf 99516339626117) (lf 8486457131592242069548) (lf 99516339626117) (lf 99516339626117)) (node (lf 30239992635415) (lf 1080987070501879898) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 138004682096720) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 972862188887408666) (lf 3211553) (lf 3211553))) (node (node (lf 103914654638235) (lf 1026920777309962294) (lf 103914654638235) (lf 103914654638235)) (node (lf 6644392003) (lf 1103472078054785036) (lf 6644392003) (lf 6644392003)) (node (lf 131407143297191) (lf 7305658325498614562824) (lf 131407143297191) (lf 131407143297191)) (node (lf 1116978478823964700) (lf 7231979454286396899370) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 10000375941) (lf 1026932874555457612) (lf 1071961172301643838) (lf 10000375941)) (node (lf 30239724199971) (lf 126458870415418) (lf 30239724199971) (lf 30239724199971)) (node (lf 927853687049044106) (lf 1130512368859136032) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007251) (lf 7969687071156861091852) (lf 2007251) (lf 2007251))) (node (node (lf 3288473609) (lf 1116978477548437532) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 1117004865827848268) (lf 3154468903) (lf 3154468903)) (node (lf 121510330671253) (lf 134703329247300) (lf 121510330671253) (lf 121510330671253)) (node (lf 7919616062) (lf 81370840432660) (lf 7919616062) (lf 7919616062))) (node (node (lf 10805764233) (lf 8855473077860397006892) (lf 10805764233) (lf 10805764233)) (node (lf 12416639157) (lf 1117024664016584816) (lf 12416639157) (lf 12416639157)) (node (lf 123710025179297) (lf 6493884492663606050824) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244331) (lf 7305676355290286866468) (lf 3244331) (lf 3244331))) (node (node (lf 6375612447) (lf 918834385313693750) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 1130534357749841932) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121032805) (lf 7453277314084833198088) (lf 8121032805) (lf 8121032805)) (node (lf 918833289358835764) (lf 882806693846089776) (lf 918833289358835764) (lf 918833289358835764)))) (node (node (node (lf 1188959098322862084) (lf 125353654517846) (lf 999907975236288582) (lf 1188959098322862084)) (node (lf 12416589989) (lf 1117004865827602496) (lf 12416589989) (lf 12416589989)) (node (lf 1062970472097464516) (lf 1130512369127571492) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023543) (lf 7305676342096147333132) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 8486529180390187106332) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 1080987070099226708) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120901719) (lf 138001460625470) (lf 8120901719) (lf 8120901719)) (node (lf 3178761) (lf 6125039693076896153626) (lf 3178761) (lf 3178761))) (node (node (lf 828750302433935496) (lf 918833287144243252) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12685058221) (lf 1130488177992351752) (lf 12685058221) (lf 12685058221)) (node (lf 15369789635) (lf 7010438362724686807048) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 855785095410728998) (lf 3342663) (lf 3342663))) (node (node (lf 14966841503) (lf 1008926175512969270) (lf 14966841503) (lf 14966841503)) (node (lf 6912794691) (lf 1130512368053829652) (lf 6912794691) (lf 6912794691)) (node (lf 1080994217999302828) (lf 855758702970912776) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 954863185621057590) (lf 104465953521726) (lf 954863185621057590) (lf 954863185621057590))))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856096297018) (lf 122058139484240) (lf 77978150488493595035746308)) (node (lf 6644129827) (lf 15032909882) (lf 6644129827) (lf 6644129827)) (node (lf 5973270537) (lf 1103500666028621846) (lf 5973270537) (lf 5973270537)) (node (lf 16040902862) (lf 8191327221019652587528) (lf 16040902862) (lf 16040902862))) (node (node (lf 95118293049477) (lf 136354475335800) (lf 95118293049477) (lf 95118293049477)) (node (lf 11544125578) (lf 1117018059967332416) (lf 11544125578) (lf 11544125578)) (node (lf 14966972615) (lf 1103512761730449446) (lf 14966972615) (lf 14966972615)) (node (lf 8121024600) (lf 828747003763834900) (lf 8121024600) (lf 8121024600))) (node (node (lf 10537312403) (lf 981879282807078956) (lf 10537312403) (lf 10537312403)) (node (lf 103915996995749) (lf 131956428636246) (lf 103915996995749) (lf 103915996995749)) (node (lf 9224362949183415074970) (lf 1103512763877933126) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211543) (lf 7231979445490303877146) (lf 3211543) (lf 3211543))) (node (node (lf 981871590655615114) (lf 1035926877456089140) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819284126) (lf 137997836746760) (lf 12819284126) (lf 12819284126)) (node (lf 61029942616135) (lf 7305631303900850290696) (lf 61029942616135) (lf 61029942616135)) (node (lf 819740903416971292) (lf 1071947978161913894) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1089541) (lf 15033524288) (lf 7969885257028256448574) (lf 1089541)) (node (lf 15369281699) (lf 1080980466318344250) (lf 15369281699) (lf 15369281699)) (node (lf 58829174300739) (lf 137999044706330) (lf 58829174300739) (lf 58829174300739)) (node (lf 140753663541424) (lf 7969660049559096819724) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1302667) (lf 819740898383806492) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 1117004865827684428) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 1130507971886301232) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 101165002522644) (lf 2007261) (lf 2007261))) (node (node (lf 7822230220957683957892) (lf 1026915279752052780) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 531458844581576726) (lf 1035947768177016922) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 12913148743045081579550) (lf 1103512765085892696) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178789) (lf 891813892027105312) (lf 3178789) (lf 3178789))) (node (node (lf 88521223348365) (lf 1116992771199549494) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 1130500272888872972) (lf 15235326147) (lf 15235326147)) (node (lf 1071983720075411622) (lf 8191102041038283653128) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 94567328825388) (lf 7969849217236121141290) (lf 94567328825388) (lf 94567328825388)))) (node (node (node (lf 13221666949) (lf 981901276328181844) (lf 891820485338775620) (lf 13221666949)) (node (lf 10847144912193109417990) (lf 1035953265466703930) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1679437) (lf 1130525562998865952) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 7231844329804901122060) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 9150539909450900865052) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 1026937269984608340) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834291348) (lf 138002266783818) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17248952545) (lf 6494019608349008805910) (lf 17248952545) (lf 17248952545))) (node (node (lf 14563860617) (lf 8043600170231632674868) (lf 14563860617) (lf 14563860617)) (node (lf 1515701) (lf 1080989262411546724) (lf 1515701) (lf 1515701)) (node (lf 1013431976714764448) (lf 8190984947447971807240) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211569) (lf 101166076461092) (lf 3211569) (lf 3211569))) (node (node (lf 4228112407) (lf 918834386655871030) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 1130491477332590612) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 891813890416492552) (lf 61030076604459) (lf 61030076604459)) (node (lf 981883684142137396) (lf 999900284157935664) (lf 981883684142137396) (lf 981883684142137396)))) (node (node (node (lf 106507) (lf 131950724382806) (lf 972886378143219782) (lf 106507)) (node (lf 828759099600830600) (lf 1035944469373550656) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8707854107422429315212) (lf 1103500666968145956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147447) (lf 909828289194442764) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 8855473069064303984668) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 8855464092651374805076) (lf 3691421747) (lf 3691421747)) (node (lf 16711885013) (lf 1130534361105285182) (lf 16711885013) (lf 16711885013)) (node (lf 3178765) (lf 7231844337501482516506) (lf 3178765) (lf 3178765))) (node (node (lf 972878685320413320) (lf 9150539922645040398388) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1564735) (lf 1103473177297993736) (lf 1564735) (lf 1564735)) (node (lf 1035953273856082082) (lf 675614716265152520) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260747) (lf 101166210482214) (lf 3260747) (lf 3260747))) (node (node (lf 10625612834976808796176) (lf 1035951071812173878) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630687948871) (lf 1130525562193559572) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856929871) (lf 882780299124572168) (lf 62129856929871) (lf 62129856929871)) (node (lf 981884783653765174) (lf 107764488208452) (lf 981884783653765174) (lf 981884783653765174))))) (node (node (node (node (lf 1335429) (lf 7114014727) (lf 118759604682840) (lf 1335429)) (node (lf 15235063971) (lf 131948912050234) (lf 15235063971) (lf 15235063971)) (node (lf 5436383241) (lf 1130534358420930582) (lf 5436383241) (lf 5436383241)) (node (lf 62129856716849) (lf 5534689831825006821388) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7526974222789667537028) (lf 1117018059967332359) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131685) (lf 131948912394304) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965263) (lf 1130507971483648042) (lf 7583965263) (lf 7583965263)) (node (lf 1121531563521802424) (lf 7453178241490100633620) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 117108525670547) (lf 8412634126500250615852) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 1117018059967332438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853197) (lf 134703731245130) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 882790194729222170) (lf 3326231) (lf 3326231))) (node (node (lf 18143888236565) (lf 1116991671688314932) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362584112) (lf 1103512759717183496) (lf 4362584112) (lf 4362584112)) (node (lf 65428391780391) (lf 6272631650169745866760) (lf 65428391780391) (lf 65428391780391)) (node (lf 954848892238331932) (lf 7010555475006696325162) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 4630585349) (lf 7114063879) (lf 972881979022901310) (lf 4630585349)) (node (lf 12148056197) (lf 136347495612474) (lf 12148056197) (lf 12148056197)) (node (lf 99740291179273090748661770) (lf 1103472079396962336) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 5682272791614206427148) (lf 974899) (lf 974899))) (node (node (lf 1695903) (lf 85766202408988) (lf 1695903) (lf 1695903)) (node (lf 8707655931444491223180) (lf 1035951073288568908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48384216547396) (lf 138000521101360) (lf 48384216547396) (lf 48384216547396)) (node (lf 1810621) (lf 8191210134026410508308) (lf 1810621) (lf 1810621))) (node (node (lf 10256777031044682629126) (lf 1008926174841880620) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642742935) (lf 9150666044325327929434) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008928926708908190) (lf 134706147213416) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162407) (lf 7231979448788838760480) (lf 3162407) (lf 3162407))) (node (node (lf 8117414157133615939732) (lf 981884780365217846) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14161633475) (lf 1103490769752735756) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243941) (lf 828755799051681800) (lf 62129454243941) (lf 62129454243941)) (node (lf 1035922481624170540) (lf 7453376411968333201450) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 188423) (lf 1035944471856726100) (lf 999906875724660804) (lf 188423)) (node (lf 127005875298467) (lf 126450951569466) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388872717) (lf 1130494776941264932) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 7010501415318493364236) (lf 1859795) (lf 1859795))) (node (node (lf 10805715081) (lf 1080949679992782876) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446957) (lf 1117009263874195540) (lf 62126769446957) (lf 62126769446957)) (node (lf 47834326425623) (lf 138003608961118) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195139) (lf 101165136740374) (lf 3195139) (lf 3195139))) (node (node (lf 14563942549) (lf 9150404814656219037748) (lf 14563942549) (lf 14563942549)) (node (lf 34638576115755) (lf 1117019159479009382) (lf 34638576115755) (lf 34638576115755)) (node (lf 1153045214430691488) (lf 5903624711100845686792) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3244351) (lf 90166933454884) (lf 3244351) (lf 3244351))) (node (node (lf 10805829783) (lf 8486457137089800208438) (lf 10805829783) (lf 10805829783)) (node (lf 1026937276964839618) (lf 1130496974890811412) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 60480320782378) (lf 999900281473581064) (lf 60480320782378) (lf 60480320782378)) (node (lf 98965375500340) (lf 96764003221552) (lf 98965375500340) (lf 98965375500340)))) (node (node (node (lf 1155211) (lf 1026940571136852058) (lf 111057654382666) (lf 1155211)) (node (lf 101166882275464) (lf 15033090112) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436465223) (lf 1130496976098770982) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 101164465848332) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 1008905284120641580) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 9150621005030519259220) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905995) (lf 134703328395332) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293453) (lf 828753601236353050) (lf 3293453) (lf 3293453))) (node (node (lf 50031738740763) (lf 981883681927544884) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356211759) (lf 1103478674856214536) (lf 35738356211759) (lf 35738356211759)) (node (lf 57731139018789) (lf 5903651732698609958920) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244369) (lf 1071957877524906022) (lf 3244369) (lf 3244369))) (node (node (lf 15100813471) (lf 1026920777712959542) (lf 15100813471) (lf 15100813471)) (node (lf 1035941177349128326) (lf 1130488178931875862) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960551) (lf 7453376393276635529224) (lf 7449960551) (lf 7449960551)) (node (lf 1035927979182309430) (lf 1071964475802632260) (lf 1035927979182309430) (lf 1035927979182309430)))))) (node (node (node (node (node (lf 548869) (lf 9328656442) (lf 108864000032838) (lf 548869)) (node (lf 1335331) (lf 9150620988537844842550) (lf 1335331) (lf 1335331)) (node (lf 5973270597) (lf 1130500273559961622) (lf 5973270597) (lf 5973270597)) (node (lf 110620845065368920025317422) (lf 8781541966586139164680) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 42334217707533) (lf 1117012563684425818) (lf 999917871512141912) (lf 42334217707533)) (node (lf 58827831894059) (lf 1080983764853276736) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 1130512369261789222) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 8781541968785162420236) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801122323) (lf 918828887084318764) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388643) (lf 1026940568519524438) (lf 12282388643) (lf 12282388643)) (node (lf 50033282596890) (lf 1130514570432561222) (lf 50033282596890) (lf 50033282596890)) (node (lf 3293455) (lf 7010528444612839030810) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897410068490) (lf 123157382774836) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576148527) (lf 1130507969201946632) (lf 34638576148527) (lf 34638576148527)) (node (lf 125909316706469) (lf 7231817306008113594376) (lf 125909316706469) (lf 125909316706469)) (node (lf 3285391) (lf 891803991053746214) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 136347495383051) (lf 7305793463174249873470) (lf 1204363)) (node (lf 1351717) (lf 1026932871938015290) (lf 1351717) (lf 1351717)) (node (lf 5973352457) (lf 1130496975293464602) (lf 5973352457) (lf 5973352457)) (node (lf 62129386946608) (lf 6493920523659648335884) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 385055) (lf 131950724382826) (lf 385055) (lf 385055)) (node (lf 26391299309580) (lf 954875278302806092) (lf 26391299309580) (lf 26391299309580)) (node (lf 6107603027) (lf 138000118448170) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 7010483405318030360596) (lf 2056413) (lf 2056413))) (node (node (lf 12147925125) (lf 8043735273822407524396) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 1026943874973335642) (lf 1499191) (lf 1499191)) (node (lf 14832804045) (lf 16442523728) (lf 14832804045) (lf 14832804045)) (node (lf 3293467) (lf 999883785980477466) (lf 3293467) (lf 3293467))) (node (node (lf 17594132365324) (lf 100061329965110) (lf 17594132365324) (lf 17594132365324)) (node (lf 5033730115) (lf 1130488178260787212) (lf 5033730115) (lf 5033730115)) (node (lf 127008828350631) (lf 828753600028393480) (lf 127008828350631) (lf 127008828350631)) (node (lf 1035913685531148316) (lf 891813892698193962) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 9463472261) (lf 112159514869836) (lf 972881980096708670) (lf 9463472261)) (node (lf 125906229436549) (lf 1080983764853276730) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410282221763) (lf 138001058627616) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023669) (lf 7231817308207136849932) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 1116978477548388380) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 9150611993433217990732) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 1103512762401538096) (lf 117112149942421) (lf 117112149942421)) (node (lf 7449862207) (lf 891794097059708948) (lf 7449862207) (lf 7449862207))) (node (node (lf 819742003734659206) (lf 8486529189186280128556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 126458870448230) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025212121) (lf 5903588682303826657288) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326247) (lf 8191327234213792120864) (lf 3326247) (lf 3326247))) (node (node (lf 2214846491) (lf 1080963973643763766) (lf 2214846491) (lf 2214846491)) (node (lf 5704884293) (lf 1130525561656688652) (lf 5704884293) (lf 5704884293)) (node (lf 8121032807) (lf 8191120055436793167880) (lf 8121032807) (lf 8121032807)) (node (lf 819754097556504628) (lf 8191327239711350259754) (lf 819754097556504628) (lf 819754097556504628)))) (node (node (node (lf 1368199) (lf 15033491542) (lf 909835983359918150) (lf 1368199)) (node (lf 12416589991) (lf 1117024657037197370) (lf 12416589991) (lf 12416589991)) (node (lf 112713566560397) (lf 1103489671851704356) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007269) (lf 6494019602851450667020) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 1035951070067343388) (lf 1543675923) (lf 1543675923)) (node (lf 91882494649641645491191824) (lf 1026943874570682452) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1777753) (lf 1130511271360757822) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 891795196571336726) (lf 3318163) (lf 3318163))) (node (node (lf 14563942537) (lf 123157382430772) (lf 14563942537) (lf 14563942537)) (node (lf 34088820293658) (lf 1130484879457419272) (lf 34088820293658) (lf 34088820293658)) (node (lf 6913024067) (lf 5682272789415183171592) (lf 6913024067) (lf 6913024067)) (node (lf 3227975) (lf 828759099599880230) (lf 3227975) (lf 3227975))) (node (node (lf 14966579355) (lf 1026920777310191670) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276964839556) (lf 1130507970007253012) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906676941) (lf 7453340364479616499720) (lf 15906676941) (lf 15906676941)) (node (lf 100059853537291) (lf 104465953325118) (lf 100059853537291) (lf 100059853537291))))) (node (node (node (node (lf 286739) (lf 9328836666) (lf 999910180299456586) (lf 286739)) (node (lf 3422871587) (lf 116553870213178) (lf 3422871587) (lf 3422871587)) (node (lf 7047094343) (lf 1130512368188047382) (lf 7047094343) (lf 7047094343)) (node (lf 131957436235982) (lf 972852292208951304) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 81000833945388945089052676) (lf 15033524330) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267570048622602) (lf 131956428636224) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 1130525563401519142) (lf 13893198023) (lf 13893198023)) (node (lf 66528373178456) (lf 5682272796012252938260) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 46732801122309) (lf 94565114003500) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557179428) (lf 125359358771286) (lf 3557179428) (lf 3557179428)) (node (lf 9224371956933029675210) (lf 1130525565549002822) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227925) (lf 101165405175834) (lf 3227925) (lf 3227925))) (node (node (lf 120407194820755) (lf 1026919678201331764) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819284126) (lf 1103492968507588616) (lf 12819284126) (lf 12819284126)) (node (lf 9003074083391570215076) (lf 8191047997842755108872) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3219847) (lf 8781559997477323096102) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 9328836672) (lf 882809987549134910) (lf 1597587)) (node (lf 10773132750418740527108) (lf 123159530078266) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829174317131) (lf 1130511268944838682) (lf 58829174317131) (lf 58829174317131)) (node (lf 1153054011731837104) (lf 7305577262904345001996) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1187975) (lf 9150359765465805717532) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 123158993223756) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 138000118644778) (lf 14295916739) (lf 14295916739)) (node (lf 2105565) (lf 7969714097152671875092) (lf 2105565) (lf 2105565))) (node (node (lf 117108525670533) (lf 8855392013067104190508) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307581975) (lf 1117015867520909402) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087639) (lf 1103503968992739416) (lf 6376087639) (lf 6376087639)) (node (lf 3244321) (lf 828753601639006240) (lf 3244321) (lf 3244321))) (node (node (lf 86322065875085) (lf 1035927976698921014) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 1130493675819008012) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 7453232278088559411208) (lf 135805189808295) (lf 135805189808295)) (node (lf 94567328596012) (lf 7305766430581369323562) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 11074117765) (lf 112159515033676) (lf 7453376426261984362564) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 15033253946) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 981897982156300426) (lf 1130514567882424352) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007219) (lf 6272613637970259607564) (lf 2007219) (lf 2007219))) (node (node (lf 5435957257) (lf 1008918477186629660) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 9150666036628746534988) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406084) (lf 138001864130628) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7382745150) (lf 5903651740395191353366) (lf 7382745150) (lf 7382745150))) (node (node (lf 12416458903) (lf 9150620983040286703660) (lf 12416458903) (lf 12416458903)) (node (lf 1515703) (lf 1035953265735155812) (lf 1515703) (lf 1515703)) (node (lf 141302345490593) (lf 7010393326728413020168) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260715) (lf 7010555471708161441828) (lf 3260715) (lf 3260715))) (node (node (lf 2080595991) (lf 8043699250522946633782) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 1130485979774369812) (lf 117111747289283) (lf 117111747289283)) (node (lf 8121098345) (lf 792708306576998408) (lf 8121098345) (lf 8121098345)) (node (lf 954862086109429812) (lf 891813893100847152) (lf 954862086109429812) (lf 954862086109429812)))) (node (node (node (lf 1122437) (lf 126452897726550) (lf 108858631127110) (lf 1122437)) (node (lf 11879620745) (lf 116554004594752) (lf 11879620745) (lf 11879620745)) (node (lf 990904631520952460) (lf 1130514568150859812) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 991351) (lf 7453250294686092181516) (lf 991351) (lf 991351))) (node (node (lf 3422773267) (lf 8855464061865049227292) (lf 3422773267) (lf 3422773267)) (node (lf 16174686353) (lf 1117015867118256212) (lf 16174686353) (lf 16174686353)) (node (lf 8120901717) (lf 1103500668712976446) (lf 8120901717) (lf 8120901717)) (node (lf 3211529) (lf 6272613645666841002010) (lf 3211529) (lf 3211529))) (node (node (lf 972865490509791368) (lf 9150503893848021368884) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12685058205) (lf 1130491476527284232) (lf 12685058205) (lf 12685058205)) (node (lf 15369789603) (lf 7231799291609604079624) (lf 15369789603) (lf 15369789603)) (node (lf 3162443) (lf 882806693175001126) (lf 3162443) (lf 3162443))) (node (node (lf 8191210140627843104918) (lf 8486484158687564480566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5839118407) (lf 1130514567077117972) (lf 5839118407) (lf 5839118407)) (node (lf 1957999) (lf 8781505937789120135176) (lf 1957999) (lf 1957999)) (node (lf 954863185889493046) (lf 1071961177267748926) (lf 954863185889493046) (lf 954863185889493046))))) (node (node (node (node (lf 1106053) (lf 15033524282) (lf 12348883024) (lf 1106053)) (node (lf 11208532131) (lf 125351036977210) (lf 11208532131) (lf 11208532131)) (node (lf 7047012361) (lf 1130525562327777302) (lf 7047012361) (lf 7047012361)) (node (lf 1974385) (lf 972852293282758664) (lf 1974385) (lf 1974385))) (node (node (lf 112711552835717) (lf 136354475368568) (lf 112711552835717) (lf 112711552835717)) (node (lf 94569476931722) (lf 126450951569472) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040714439) (lf 1130534359494672422) (lf 16040714439) (lf 16040714439)) (node (lf 1153058410315284696) (lf 7010456383720266088468) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12147925139) (lf 94565114052652) (lf 12147925139) (lf 12147925139)) (node (lf 103915996995733) (lf 136354475212886) (lf 103915996995733) (lf 103915996995733)) (node (lf 9224371956382669815962) (lf 1130534361642156102) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227927) (lf 7305766421785276301338) (lf 3227927) (lf 3227927))) (node (node (lf 981870491076804746) (lf 8855473082258443518004) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12819284126) (lf 1130525561388253192) (lf 12819284126) (lf 12819284126)) (node (lf 61029942616103) (lf 720650712538939400) (lf 61029942616103) (lf 61029942616103)) (node (lf 85771235573788) (lf 8191327237512327004198) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 872488965) (lf 125353654517824) (lf 8191246185913173721150) (lf 872488965)) (node (lf 125905692565667) (lf 1117009263874179130) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 1130525562596212762) (lf 58829979639883) (lf 58829979639883)) (node (lf 140753663525040) (lf 8191020978444014092300) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1695883) (lf 7527091322972686172188) (lf 1695883) (lf 1695883)) (node (lf 103915728511117) (lf 1008926176989364300) (lf 103915728511117) (lf 103915728511117)) (node (lf 981901281160872082) (lf 1130512369932877872) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007229) (lf 972878684514615316) (lf 2007229) (lf 2007229))) (node (node (lf 1237015) (lf 94565114232876) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 8855473103149164445786) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195727) (lf 1130534362850115672) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195173) (lf 101165807829024) (lf 3195173) (lf 3195173))) (node (node (lf 121506840682645) (lf 918834384642506806) (lf 121506840682645) (lf 121506840682645)) (node (lf 13624729795) (lf 138001058463756) (lf 13624729795) (lf 13624729795)) (node (lf 1108012517094375590) (lf 747672311913824264) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 981879286095626284) (lf 855777394668585002) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 13221798021) (lf 123159530078215) (lf 909834882237677636) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 125351439925306) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 134700912672800) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 7305631306099873546252) (lf 2023603) (lf 2023603))) (node (node (lf 9731940489) (lf 123155771998236) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 1035944469373567060) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 16443179088) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303889133792) (lf 7453250300183650320406) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 14564139159) (lf 1008906384169156660) (lf 14564139159) (lf 14564139159)) (node (lf 16711622837) (lf 1117018059967381604) (lf 16711622837) (lf 16711622837)) (node (lf 9445746397716005191840) (lf 630578721601978376) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244337) (lf 7231979450987862016036) (lf 3244337) (lf 3244337))) (node (node (lf 6375596055) (lf 9150503894947532996662) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 1103472078591655956) (lf 117111747289221) (lf 117111747289221)) (node (lf 58830516477995) (lf 909828288926007304) (lf 58830516477995) (lf 58830516477995)) (node (lf 123157383045172) (lf 101166881767472) (lf 123157383045172) (lf 123157383045172)))) (node (node (node (lf 221195) (lf 136348502523990) (lf 999907975907491910) (lf 221195)) (node (lf 101166882275492) (lf 116555346772032) (lf 101166882275492) (lf 101166882275492)) (node (lf 1062970472097415308) (lf 1130525563267301412) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 974951) (lf 101164465651724) (lf 974951) (lf 974951))) (node (node (lf 10403111059) (lf 9150620974244193681436) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 9150611997831264501844) (lf 3959857203) (lf 3959857203)) (node (lf 16711950553) (lf 1103490773510832196) (lf 16711950553) (lf 16711950553)) (node (lf 3195149) (lf 7305631313796454940698) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 123157382610996) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 1130494775062216712) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876069) (lf 7969669054559328321544) (lf 1876069) (lf 1876069)) (node (lf 3293515) (lf 972878685722574886) (lf 3293515) (lf 3293515))) (node (node (lf 1297054836638056464) (lf 1080987068085960758) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 98531217821735768159698950) (lf 134700107366420) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856929839) (lf 7969876220142187741192) (lf 62129856929839) (lf 62129856929839)) (node (lf 123157517262902) (lf 972885284000301124) (lf 123157517262902) (lf 123157517262902))))) (node (node (node (node (lf 1597573) (lf 7114014731) (lf 1071975470918910040) (lf 1597573)) (node (lf 11476983971) (lf 136347495432250) (lf 11476983971) (lf 11476983971)) (node (lf 7047159877) (lf 1103469879971020826) (lf 7047159877) (lf 7047159877)) (node (lf 62129454063665) (lf 5903624713299868942348) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7527046280383705464964) (lf 1117018061242564708) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 136347495776320) (lf 26941055131661) (lf 26941055131661)) (node (lf 7583965261) (lf 1103489672254357546) (lf 7583965261) (lf 7583965261)) (node (lf 1153058410180837560) (lf 7969687075554907602964) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 117110136283283) (lf 8486421102795223040044) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 1080990361923141718) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832853149) (lf 138002266128458) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 882790196339834906) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236557) (lf 9150666023434607001652) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362584096) (lf 1130534357481406472) (lf 4362584096) (lf 4362584096)) (node (lf 61029808136231) (lf 6493992579054663139336) (lf 61029808136231) (lf 61029808136231)) (node (lf 85771235803164) (lf 7305703380186586021930) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 1409392645) (lf 9329000512) (lf 999903577189777470) (lf 1409392645)) (node (lf 15369412773) (lf 123159932780602) (lf 15369412773) (lf 15369412773)) (node (lf 99740291233317385855918090) (lf 1130493677161185312) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811091) (lf 6125012663782550487052) (lf 811091) (lf 811091))) (node (node (lf 927828394321723526) (lf 918820090991296540) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 8707709976289488486540) (lf 1117015866581385292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48384216547348) (lf 1103500667773452336) (lf 48384216547348) (lf 48384216547348)) (node (lf 9445858999802391134396) (lf 7453367392674450538516) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 84023517546408279781031942) (lf 9150566939844758159404) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 1035953273654001764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160269373598) (lf 138004682096744) (lf 123160269373598) (lf 123160269373598)) (node (lf 3211559) (lf 891800692518862880) (lf 3211559) (lf 3211559))) (node (node (lf 8117414157133615939724) (lf 123157516648502) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15235375299) (lf 1130512367516958732) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 7010528434717234380808) (lf 66527500755045) (lf 66527500755045)) (node (lf 94567328989228) (lf 891806190077001770) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 319495) (lf 116557561544788) (lf 107759119499332) (lf 319495)) (node (lf 1035927981061849222) (lf 1080990361923141690) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 43985633099844) (lf 1130496975964553252) (lf 43985633099844) (lf 43985633099844)) (node (lf 1859763) (lf 738667310071709708) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 1116978477548617756) (lf 11879456905) (lf 11879456905)) (node (lf 62125695672337) (lf 1008926177526235220) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641372183) (lf 16443179112) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 972878684648833046) (lf 3227907) (lf 3227907))) (node (node (lf 12416360585) (lf 98960341942324) (lf 12416360585) (lf 12416360585)) (node (lf 34638576115739) (lf 9150666050922397696102) (lf 34638576115739) (lf 34638576115739)) (node (lf 1859683) (lf 7305577260705321746440) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 828755801064947750) (lf 3277119) (lf 3277119))) (node (node (lf 12819112095) (lf 8855392018564662329398) (lf 12819112095) (lf 12819112095)) (node (lf 954875284410613892) (lf 1103478675661520916) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 58830449360938) (lf 101164197412872) (lf 58830449360938) (lf 58830449360938)) (node (lf 1080962875944468532) (lf 8191327243009885143088) (lf 1080962875944468532) (lf 1080962875944468532)))) (node (node (node (lf 1269899) (lf 1035947770123173978) (lf 1071967769371410506) (lf 1269899)) (node (lf 101166882259080) (lf 136347495612480) (lf 101166882259080) (lf 101166882259080)) (node (lf 6376005711) (lf 1130500274633703462) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 7231979437793722482700) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 810742498040643628) (lf 14161240211) (lf 14161240211)) (node (lf 3959840787) (lf 1080980466318524500) (lf 3959840787) (lf 3959840787)) (node (lf 52232909840411) (lf 138001863278660) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 7010510430214329516058) (lf 3162383) (lf 3162383))) (node (node (lf 50031738707987) (lf 8855419039062914973748) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356211743) (lf 1130500272620437512) (lf 35738356211743) (lf 35738356211743)) (node (lf 57181383442500) (lf 6125012661583527231496) (lf 57181383442500) (lf 57181383442500)) (node (lf 3260753) (lf 7231979452087373643814) (lf 3260753) (lf 3260753))) (node (node (lf 10805813393) (lf 8855464076158700388406) (lf 10805813393) (lf 10805813393)) (node (lf 126457193447558) (lf 1130491477466808342) (lf 126457193447558) (lf 126457193447558)) (node (lf 61030076833871) (lf 891787498379329544) (lf 61030076833871) (lf 61030076833871)) (node (lf 100064887128118) (lf 909835988728627270) (lf 100064887128118) (lf 100064887128118)))))) (node (node (node (node (node (lf 548871) (lf 112155286781959) (lf 1071965575314260038) (lf 548871)) (node (lf 2617548835) (lf 1080963973644107830) (lf 2617548835) (lf 2617548835)) (node (lf 7047012421) (lf 138001058545686) (lf 7047012421) (lf 7047012421)) (node (lf 132507192058063) (lf 909801896888844296) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 42333143932933) (lf 125359358771207) (lf 8781650096957661364312) (lf 42333143932933)) (node (lf 58827831861283) (lf 1117012562409111616) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989319) (lf 1130514568285077542) (lf 6375989319) (lf 6375989319)) (node (lf 136356019617974) (lf 909804097522712588) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 29139004465157) (lf 954857684640153644) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282388627) (lf 1035947767908483158) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 134703462613062) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 7010555466210603302938) (lf 3326223) (lf 3326223))) (node (node (lf 87421711769747) (lf 1080987067951743028) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341815) (lf 1103489669972656136) (lf 4228341815) (lf 4228341815)) (node (lf 1099008066820260036) (lf 7305604282303086018568) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342703) (lf 8781541983078813581350) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1335435) (lf 136348770959418) (lf 7453367415764194721854) (lf 1335435)) (node (lf 55528894275619) (lf 1035940071326974010) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047094281) (lf 1130500273828397082) (lf 7047094281) (lf 7047094281)) (node (lf 132507192107185) (lf 828743704692031500) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 647215) (lf 136348770959466) (lf 647215) (lf 647215)) (node (lf 24741830492172) (lf 8855392030659290234956) (lf 24741830492172) (lf 24741830492172)) (node (lf 5704933395) (lf 1130522265135022122) (lf 5704933395) (lf 5704933395)) (node (lf 2056381) (lf 7231844334202947633172) (lf 2056381) (lf 2056381))) (node (node (lf 14295408773) (lf 1008922876306948140) (lf 14295408773) (lf 14295408773)) (node (lf 34638307680295) (lf 1035951074228093018) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832803997) (lf 16845176912) (lf 14832803997) (lf 14832803997)) (node (lf 3326235) (lf 84669375315994) (lf 3326235) (lf 3326235))) (node (node (lf 88521223397525) (lf 981884780365168694) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 1103469879031496716) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941383) (lf 7010510420318724866056) (lf 135805726941383) (lf 135805726941383)) (node (lf 85771235967004) (lf 972878685991010346) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 10000343173) (lf 981896878281670732) (lf 8781623061066245931070) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 1117012562409111610) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410416439491) (lf 1130507970812559392) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056437) (lf 7305604284502109274124) (lf 2056437) (lf 2056437))) (node (node (lf 5435957261) (lf 981870486714056732) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 8855473095452583051340) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237829) (lf 1130534360165761072) (lf 121510599237829) (lf 121510599237829)) (node (lf 7919747166) (lf 909808493958610964) (lf 7919747166) (lf 7919747166))) (node (node (lf 10134659209) (lf 8855464070661142249516) (lf 10134659209) (lf 10134659209)) (node (lf 9076653868811560468630) (lf 1080990369439416422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025212065) (lf 6051162634893771505672) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162411) (lf 828755800930730020) (lf 3162411) (lf 3162411))) (node (node (lf 2214846487) (lf 1116992771199598646) (lf 2214846487) (lf 2214846487)) (node (lf 6778626117) (lf 134699570495500) (lf 6778626117) (lf 6778626117)) (node (lf 66528037642341) (lf 8781415865796572561416) (lf 66528037642341) (lf 66528037642341)) (node (lf 98965375107124) (lf 972870984980430890) (lf 98965375107124) (lf 98965375107124)))) (node (node (node (lf 1630343) (lf 15033090059) (lf 8781560015069509140550) (lf 1630343)) (node (lf 11879637129) (lf 954875276826345536) (lf 11879637129) (lf 11879637129)) (node (lf 121509793800333) (lf 1130511269615927332) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007253) (lf 828755799320117260) (lf 2007253) (lf 2007253))) (node (node (lf 1812111379) (lf 1080987066341130268) (lf 1812111379) (lf 1812111379)) (node (lf 11216124835161333678096) (lf 1035951073825439828) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5973401685) (lf 1130512370872401982) (lf 5973401685) (lf 5973401685)) (node (lf 3326211) (lf 82470352060438) (lf 3326211) (lf 3326211))) (node (node (lf 14564139169) (lf 98963160563764) (lf 14564139169) (lf 14564139169)) (node (lf 34088820228122) (lf 1103464381204840456) (lf 34088820228122) (lf 34088820228122)) (node (lf 6913024035) (lf 6272568599774962565128) (lf 6913024035) (lf 6913024035)) (node (lf 3260743) (lf 7305703377987562766374) (lf 3260743) (lf 3260743))) (node (node (lf 12819095703) (lf 1035927976699150390) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 1103489670777962516) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 855758701360300040) (lf 15906676909) (lf 15906676909)) (node (lf 100064886784054) (lf 972881985465417790) (lf 100064886784054) (lf 100064886784054))))) (node (node (node (node (lf 548883) (lf 119852807700487) (lf 111063023288394) (lf 548883)) (node (lf 6644097059) (lf 5771886650) (lf 6644097059) (lf 6644097059)) (node (lf 5436399625) (lf 1130514567211335702) (lf 5436399625) (lf 5436399625)) (node (lf 16108085454) (lf 999873890375827464) (lf 16108085454) (lf 16108085454))) (node (node (lf 81000834017446539126980612) (lf 131956428636167) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 136354475212864) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 134701315325990) (lf 14966972619) (lf 14966972619)) (node (lf 8121139304) (lf 6125012668180596998164) (lf 8121139304) (lf 8121139304))) (node (node (lf 10182836931262867980292) (lf 1116987273641410604) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557179412) (lf 126458870415446) (lf 3557179412) (lf 3557179412)) (node (lf 9224371956933029675162) (lf 134703462809670) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293461) (lf 972878684917268506) (lf 3293461) (lf 3293461))) (node (node (lf 711654513434574986) (lf 8855464075059188760628) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1564854) (lf 1130514566271811592) (lf 1564854) (lf 1564854)) (node (lf 1099008066820014244) (lf 693629116385280008) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 136348770959367) (lf 999890383050244134) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1597603) (lf 119856096297024) (lf 8781532989073698357310) (lf 1597603)) (node (lf 10773348923200854310916) (lf 1026937269984591930) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 50032947060803) (lf 1130512368456482842) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507124990128) (lf 7453151215494289850380) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1302673) (lf 9150395794262824747036) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 1026932871938097228) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 1130534359763107882) (lf 14295916691) (lf 14295916691)) (node (lf 2105533) (lf 8781370836397368541204) (lf 2105533) (lf 2105533))) (node (node (lf 117110136348821) (lf 9150539918246993887276) (lf 117110136348821) (lf 117110136348821)) (node (lf 65425170161687) (lf 8855464095949909688410) (lf 65425170161687) (lf 65425170161687)) (node (lf 6376054863) (lf 1130525566756962392) (lf 6376054863) (lf 6376054863)) (node (lf 3277089) (lf 7305703374689027883040) (lf 3277089) (lf 3277089))) (node (node (lf 103914386186389) (lf 100062672142390) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624713411) (lf 1130494775330652172) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846534) (lf 747672310303211528) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 94567328645164) (lf 7453340383171314171946) (lf 94567328645164) (lf 94567328645164)))) (node (node (node (lf 13221601413) (lf 1080976070084001868) (lf 891820483728162884) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 131956428636218) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981896882577490058) (lf 137999447359520) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056439) (lf 828750301761896460) (lf 2056439) (lf 2056439))) (node (node (lf 3288604689) (lf 9150503880653881835548) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 981901273039814740) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406036) (lf 134703463465030) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17249018097) (lf 828750302432985110) (lf 17249018097) (lf 17249018097))) (node (node (lf 14563942551) (lf 1116987273641803820) (lf 14563942551) (lf 14563942551)) (node (lf 16711622839) (lf 8855473108646722584676) (lf 16711622839) (lf 16711622839)) (node (lf 123709890961569) (lf 7453115184498247565320) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309867) (lf 101166076264484) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 8412634131997808754742) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 1130488178797658132) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076801099) (lf 855785093397463048) (lf 61030076801099) (lf 61030076801099)) (node (lf 954862086377865268) (lf 101166881570864) (lf 954862086377865268) (lf 954862086377865268)))) (node (node (node (lf 1187977) (lf 126450683002891) (lf 1071965570347958342) (lf 1187977)) (node (lf 12416491657) (lf 123159530078272) (lf 12416491657) (lf 12416491657)) (node (lf 1062962225558880396) (lf 134701180911652) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147495) (lf 7010555458514021908492) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 9150611967044938924060) (lf 5570256915) (lf 5570256915)) (node (lf 131953275011216) (lf 8486529211176512684116) (lf 131953275011216) (lf 131953275011216)) (node (lf 136904298930389) (lf 1130525565012131902) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227913) (lf 828750302701420570) (lf 3227913) (lf 3227913))) (node (node (lf 972878685320429716) (lf 1008922876843819060) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12684992669) (lf 1103472077786349576) (lf 12684992669) (lf 12684992669)) (node (lf 15504007363) (lf 7305586267904576503816) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 891813892429758502) (lf 3195211) (lf 3195211))) (node (node (lf 1318945) (lf 9150566945342316298294) (lf 1318945) (lf 1318945)) (node (lf 6912925767) (lf 137998642053140) (lf 6912925767) (lf 6912925767)) (node (lf 62129856929895) (lf 7305793433487435923464) (lf 62129856929895) (lf 62129856929895)) (node (lf 100064618528822) (lf 891820490707484740) (lf 100064618528822) (lf 100064618528822))))) (node (node (node (node (lf 1138821) (lf 125353654517818) (lf 130854232637520) (lf 1138821)) (node (lf 11476967587) (lf 126450682822714) (lf 11476967587) (lf 11476967587)) (node (lf 5973352517) (lf 134700241584150) (lf 5973352517) (lf 5973352517)) (node (lf 62129856913489) (lf 999873891047030792) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112711552966797) (lf 1035953267949748324) (lf 112711552966797) (lf 112711552966797)) (node (lf 11476942986) (lf 1080990361923141696) (lf 11476942986) (lf 11476942986)) (node (lf 16040845519) (lf 1130500274902138922) (lf 16040845519) (lf 16040845519)) (node (lf 1153058410315284664) (lf 7231817312605183361044) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14295408787) (lf 1116987273641459756) (lf 14295408787) (lf 14295408787)) (node (lf 101716973625493) (lf 1035953265466703958) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101305051) (lf 138002265931850) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 8191210137324945391642) (lf 3277079) (lf 3277079))) (node (node (lf 981871590588432522) (lf 9150620987438333214772) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356162593) (lf 134699302060040) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273252903) (lf 8191075019440519381000) (lf 57731273252903) (lf 57731273252903)) (node (lf 85771235622940) (lf 8781650069469870669862) (lf 85771235622940) (lf 85771235622940)))) (node (node (node (lf 1409359877) (lf 126452897726528) (lf 891817186803892286) (lf 1409359877)) (node (lf 12148121765) (lf 119852807929914) (lf 12148121765) (lf 12148121765)) (node (lf 58829979607107) (lf 137999044902938) (lf 58829979607107) (lf 58829979607107)) (node (lf 974947) (lf 666609717644263436) (lf 974947) (lf 974947))) (node (node (lf 1302663) (lf 8486322014807327686684) (lf 1302663) (lf 1302663)) (node (lf 6936768500368374268044) (lf 9150566957436944203852) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1744981) (lf 1130514568956166192) (lf 1744981) (lf 1744981)) (node (lf 1941725) (lf 1071957876316946452) (lf 1941725) (lf 1941725))) (node (node (lf 47832447049751) (lf 1080958476085805100) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091735) (lf 1080983764853407834) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025195679) (lf 138003608305758) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227941) (lf 999900283084193824) (lf 3227941) (lf 3227941))) (node (node (lf 6936696433977169445004) (lf 954863182198341686) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161600707) (lf 1130507969470382092) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720617126) (lf 8781397851398063046664) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 123156846174252) (lf 8781505956480817807402) (lf 123156846174252) (lf 123156846174252)))) (node (node (node (lf 1105927) (lf 123159530528852) (lf 909834883848290372) (lf 1105927)) (node (lf 12282290339) (lf 1080989262411497530) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921869) (lf 137999447556128) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056419) (lf 7453205258689818394636) (lf 2056419) (lf 2056419))) (node (node (lf 10805715085) (lf 1026906483659030556) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 116555346788436) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 16845832272) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 891813891356016662) (lf 3162371) (lf 3162371))) (node (node (lf 10805747849) (lf 8486322028001467220020) (lf 10805747849) (lf 10805747849)) (node (lf 16711622837) (lf 9150666049822886068324) (lf 16711622837) (lf 16711622837)) (node (lf 1153045214564941984) (lf 5534689829625983565832) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260721) (lf 855774094523088932) (lf 3260721) (lf 3260721))) (node (node (lf 6375858207) (lf 1008922876978036790) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 1130493676355878932) (lf 125907840311429) (lf 125907840311429)) (node (lf 60480320979018) (lf 101164197216264) (lf 60480320979018) (lf 60480320979018)) (node (lf 1026919680415924276) (lf 1071957878195994672) (lf 1026919680415924276) (lf 1026919680415924276)))) (node (node (node (lf 352267) (lf 136348770959446) (lf 8781650087062056714310) (lf 352267)) (node (lf 96768164659336) (lf 1080980466318344256) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695823) (lf 134701181108260) (lf 1695823) (lf 1695823)) (node (lf 974935) (lf 972878683977744396) (lf 974935) (lf 974935))) (node (node (lf 12013723795) (lf 1116978477548781596) (lf 12013723795) (lf 12013723795)) (node (lf 3557187619) (lf 1035944469642133588) (lf 3557187619) (lf 3557187619)) (node (lf 136354476007636) (lf 1130512371275055172) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244301) (lf 7453205266386399789082) (lf 3244301) (lf 3244301))) (node (node (lf 50029725442067) (lf 98963160743988) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244527) (lf 1103475376321282056) (lf 35738356244527) (lf 35738356244527)) (node (lf 57731139264581) (lf 8191029983444245594120) (lf 57731139264581) (lf 57731139264581)) (node (lf 3342667) (lf 999900283486847014) (lf 3342667) (lf 3342667))) (node (node (lf 1297071879269629968) (lf 1117015865104990262) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 127007486173379) (lf 137998642249748) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584211047) (lf 8191237149027105013768) (lf 7584211047) (lf 7584211047)) (node (lf 1026920779927552054) (lf 999906881764573252) (lf 1026920779927552054) (lf 1026920779927552054))))) (node (node (node (node (lf 1204359) (lf 9329000506) (lf 122058139566174) (lf 1204359)) (node (lf 12013887651) (lf 954875276826345530) (lf 12013887651) (lf 12013887651)) (node (lf 5973254153) (lf 1130491477735243802) (lf 5973254153) (lf 5973254153)) (node (lf 62129789796432) (lf 6051198665889813790732) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 7527046286980976582794) (lf 126453166194790) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 24741897609229) (lf 1117024657037197376) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716465226540220432) (lf 1103490771766001706) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2056411) (lf 8781343814799604269076) (lf 2056411) (lf 2056411))) (node (node (lf 10537312389) (lf 8855355984270085161004) (lf 10537312389) (lf 10537312389)) (node (lf 9002839869819446395028) (lf 1117019159478976598) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101305045) (lf 1130534361910591562) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 891797393983979546) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 100059853570102) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362469408) (lf 1130484879725854732) (lf 4362469408) (lf 4362469408)) (node (lf 4353927054535982596166) (lf 7010501413119470108680) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 981870490002604060) (lf 7453277332776530870314) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 2483134469) (lf 131950724382784) (lf 104460584615998) (lf 2483134469)) (node (lf 15369281669) (lf 1026940568519524410) (lf 15369281669) (lf 15369281669)) (node (lf 99740291233317385788735498) (lf 1130494776672829472) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 6272586616372495335436) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 981870486714007580) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 8486529206778466173004) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 46734747664404) (lf 1130525564072607792) (lf 46734747664404) (lf 46734747664404)) (node (lf 7986864223) (lf 882786896194338836) (lf 7986864223) (lf 7986864223))) (node (node (lf 10671546515) (lf 1026943871886327852) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651925158) (lf 125359358820452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008928926708908190) (lf 5460866824533992112136) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227943) (lf 891800694129475616) (lf 3227943) (lf 3227943))) (node (node (lf 8117414155484147122316) (lf 1026920777310011446) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8338874188302428700867) (lf 1130514566540247052) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7047274597) (lf 7305676339897124077576) (lf 7047274597) (lf 7047274597)) (node (lf 1080958477897957420) (lf 8781541985277836836906) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 581639) (lf 1080980468130512980) (lf 972885278631592004) (lf 581639)) (node (lf 11879637157) (lf 1117019159478976570) (lf 11879637157) (lf 11879637157)) (node (lf 43985633099788) (lf 1130500274499485732) (lf 43985633099788) (lf 43985633099788)) (node (lf 1728691) (lf 828753600296828940) (lf 1728691) (lf 1728691))) (node (node (lf 11879587985) (lf 1008926173768138780) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446929) (lf 981901274113589332) (lf 62126769446929) (lf 62126769446929)) (node (lf 65426780905495) (lf 16845832296) (lf 65426780905495) (lf 65426780905495)) (node (lf 3252619) (lf 999900282413105174) (lf 3252619) (lf 3252619))) (node (node (lf 14563844233) (lf 123157382381620) (lf 14563844233) (lf 14563844233)) (node (lf 34638576050203) (lf 1117024657037197418) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 666607517010395144) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 7305676356389798494246) (lf 3350935) (lf 3350935))) (node (node (lf 14966595743) (lf 9150539923744552026166) (lf 14966595743) (lf 14966595743)) (node (lf 1026932878448541828) (lf 1130500273425743892) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175177957) (lf 1071957875511640072) (lf 16175177957) (lf 16175177957)) (node (lf 1116991671687872523) (lf 882809992917844030) (lf 1116991671687872523) (lf 1116991671687872523)))) (node (node (node (lf 1400971) (lf 1035947770391609434) (lf 999917870841004112) (lf 1400971)) (node (lf 1400875) (lf 123159932780608) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 138001058676774) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 855760900383555596) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 9150395803058917769260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 1117009263874359380) (lf 12282405043) (lf 12282405043)) (node (lf 50033349713947) (lf 1130525565414785092) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 7305658335394219212826) (lf 3211535) (lf 3211535))) (node (node (lf 85231410240267290920763402) (lf 9150566944242804670516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592311) (lf 134702523547656) (lf 4362592311) (lf 4362592311)) (node (lf 57181383442468) (lf 6272586614173472079880) (lf 57181383442468) (lf 57181383442468)) (node (lf 3342673) (lf 8191210143922015158310) (lf 3342673) (lf 3342673))) (node (node (lf 15100813469) (lf 9150611981338590085174) (lf 15100813469) (lf 15100813469)) (node (lf 126457663250566) (lf 1130493676490096662) (lf 126457663250566) (lf 126457663250566)) (node (lf 7449960527) (lf 7969885227341442498568) (lf 7449960527) (lf 7449960527)) (node (lf 1080963975456096310) (lf 108863999836230) (lf 1080963975456096310) (lf 1080963975456096310)))))))
set_option maxRecDepth 524288 in
private def p37504 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32d2890c07d224144ae34f85428db344ac36c4bd78c36186469346d98dbe459c5eb871d071e0e4419d81eb19620b3c03b8bb5053a031466d8c070916016c05486fd0db21d448b95197a19a34328b3cbd722ce44dc8a251958e2a04e28c9c0eb0eb14646035800102710b9617280a8a31f1bd48bcc78d0ea52f5e5eb826117ae01ec10e86df0722070c0f581e703c60e3c1928263180e45e4658518da30e02a28bcd18122f11d663ac80a8a3171e2438a4a97953617ec54b51898d461a8431651878e2a46163c48700a2f32e0402d82c9019630a48bc80eb0eb31c0c372d0bd02710b9638282e50dca1d628c1c5d3181d460603a807718492f5e5eb8390a2fb45f463041b380f606cc888517d853632628bbc78b0e212f5e35386a300f6087415c86df015e070c0f581e703c607748a28077059e45dc62f8bff184230f463a80cf091645fc03d8199033602640258bd6a2ef1b7c03d821d228a0b3c03b81dd03ce07ac0e191771886301465f848b22f645f45be517f80b6452a8bec269196145ee02d80390192445e03580a9222e1baa8bbc6df00f608748a281dd03ce07ac0e1829b0e3a45dc06780d3189d45de167807722ee1d4436c86fd22f3301c66d805b091602a28bbc2cf22e70b8c8b8c61b19ad451638e8c98a1fb1e143914c6798ce2dc42048c6a843b087414b46dfa1fa1b7a87fc59107e91c7619a838e8dbf44ac64a9145198e45cc1c890ff0e3a0ab465782cb00ee01740f58d39221e02a438086df0e7e45c28b9d145198e442c62c80c9173a0e440f3838f0cb2193c1388342a28b45cc63c8c95040e1c7403d90ff0d4e1a8c16b82b9052e00ac8a28c3900ea45dc8ba80cf221631628bbc71d00f60a5c010916308ee443c05e81eb1a7145d6162805d01521c0436f838f0e7e0c9412651738e3a43fc15782b3195e331c03b82c30722070c0f581e703ba34e460d8c59221e016c06780a90e021b7c39f90fd192a45c6892916f864a0e3a87ed0fd071d45b60d4914ea2d701ac01b8bf8a2931e2c39d471d8e3a44a605983908e3b2f2c87f91672216316406180730d4e1a8c38e8caf057e0e440f581e703c634e460d8c39033a016c8879129229202a4165825f192945a63c6871e8e3b2f2c87f916722163164061912900e60a6434f82ab052e31e4015802f007e451461c819d01161bcc36c871d072202ec0f581e708a234e460d8d1f01d613f40c051678d4e1a8c15e82c122cb01fc8af5163815e0e428b0c2c122bf085c14b515d8d3e43342328d151a06100c695515b891e150a8acc71f22af1e3437f50ffa1fe338a8aac17f228f451c38e515383e602a48a8d1170e51453e34f914d80fa064a889d113033a01ec5e550ffa26e32bc8858c5921fe331c1c78325066e0cd460d8c9500b6082c165826b04e2093463c8b9d0e7600e406491438db21bac035510b83ba0e4287fd137195e43fc14d8c79053a2f2c026807b05861a7c62c912904de2e748a68199013202bc8858193064a0cdc19a8c3918363254075820b2285453602c80cf22520b0c03b839103d634e4887914b8152452637e91478db21ca40fa514583c6441a8a1c05d02724506126913f8e2e1e143a0513d827201ac388878b0dd544ee39591398f1a1c2a87fd0ff071d44de03f8292a173020485c51358e32082c12691338dca1d0a898c5610bad44be3a180a90dca1c12890c69f224144b619b838ea257070c1c8512983861a7c0e281c71872306c893c07d22414496105824ca247150c69c512181ea065a88fd1151a554476170911b815244663a891178f161bf288ac69f01a60b843a886d90dfa02a423c847b2219444e0cc819b033a2fe45e5911180960262887c69f090e120c886cd15219a347a885c0af072943fe87f86a10c9e191c1a78696a1ff0dcc87f910b129a34f435186a10b8618ac4a8510b8cae193c12c85b0a21319d436451078d3e441603e8196a207124c2a151018cda1a3a87fc66d0d9143f619a8ce2a1f7195c32785b0a1f319e436450f78c2643d605d8390a1e7173434650f18cda1b2a874c66921d143be16b839aa1db128c25e50eb8cf60fbc27050e985fe0c72873c1eb0721439633186cf0d2d1a5633186cf0d29438e33183510d35438610c8030a1bf07f409181baa1bb12a428150db8cf21b2a86cc0fb0cc1435e3318694a1ab1984015802d0ae50cc633c837f0661434e27390d1894612ea867c019005a0f72224c3b508914336040848d076a1142865d0cb219a16ec2e38ac8a19b2b342de8ac6a1972b1456185c1157d43268648e0d081a37fa34ec6d10d3943268608e11082237f2863c2e3218b1cec3c58750a187124c0f4853aa183108c2058e02a17f019c1fc50bd8f0a1c5a10dc0b5017200c210cc2190436198285dc067091a0fe285cc48f08a142de31590b5892e02f2859c52108e142c6340869aa15f11e424f50ad8a4211d2855c6630d391126040848d089142a65c784fd172914f6334823d0b1d14e629e80bb0a71429e294836f0d79429629486bca14710c42804291843a0a42850c4310bb5427e29086bca13b197c329834d04b20d0a282c4310a09426e57584e9162542663398690a12f12b42578030a12b1a4431d830ca12717cc2fa80a8a0930bec1ba83629eff412481a859d1efd424610e825ca11f13ac53d508d89d6278a845c49d1579) (ReplayFast.packedGroup 6 0x48fe5db80731966326c161828b041608246408c6304c23322486c29719352076890881d246248b435386590c9e1a8c1a38341043a098415c890c903b48b435386590c9e1a8c48689c3068e0d0410e881c9387270c91f50f78c36298248ad23b0e160a0487b8c2b245a0874921890d922a2432921c6a70d460ae41308c28a463270c50c522d8d4e1a8c03f807b057a1ef287bd23b185643dc50c837f246226ba87bd23b1856196432789c3152b0d3419f4a5580ba449412691a71849207613082b88e170a04385922505021c2c1c782810e161964327839103ce20748ee8342903b0e440f58c3503ce2fec0e180b32216307c12f826721ee08746108b6b0dbe30948c0848b059e45ea385c70b103a30ac1bc870b103a30ac54a89c305d21964327922d04b20cfc52a8c36a45b182c8f28c38952b2074615870b122b0de448a481d8e1619643279121103a09941a38a9513870e1c1bc89c2952b207416b8cf10736295632b864704d61a8c2c482650c9e245454882e9153616ec9168a94903b448432c864f06821c2c40e89c3070e332240ec70b06f23322385c6590c9e24341748a61143248ec385912114aa0d0440e4a5594c2191c32c86570c9e1a8c132826b068e16244d78a5506fe33c42dd8a5b245b16c42da8753892a183a385c6470cae1a8c615837f135e30a4135834f186e162453185c714a90a0614092250e160a063a982810c8e195c351922d185630a41358c210b12295411489610692490650c923f86fe26ba916c6590c9e4484916912105ae19643278265068e26bc50c923d86fe0e6a3a9c2810c8e196432b864f0d4648ec3a99121247a48fc6598a1906fe26bc1a3834904c2258462f85890452295291fca190d421a8c16d863514c148f689086590c9e48b61a08a19103b26bc1bf8cc88ea730a4613923b18560b1c140881d103e206c14c8293184a0a6c9168c2116d609840658c23186e082c147874b0e921e243c6873f0ea644948d2837f0b2216541738c390c2a182a91dd2250e1548e6664826104ca318c14d8cb2a46f47a4674523599d21214679523380fa0a4a917c1e307291c2e8ee8c2885fb081414a42818cb2193c17e837305020da417d82f50e1644841bc922f0d4e191c32c896713860d2418d470b853244dc612428185021c2c1c38379246630a4916826104d62dac6118c37184e016406591250e761e2c3a882e70c3a30ca919cc211852191c32b86a30b12270c1a4896704522a42918c34d18511c2e1c3912106e6196432783790e1648be9178261068e270a917d1210cb2193c917470ba2421964327870b245f0d044e1470ba2421c2c4e1522983b245b2385c6470cb2195c32786a3068e0d3c12c8a9d0b122a543368a910b7a1a3a17ec36506ce0bf417d82f505021c2c914922516d630a4916c27104de309c14d8c20a4530a646158b8524522edc8908c0901aa46f40d48c47038e06b45f2805b02721c4438b878b0f0a1c243a0922d224a0104640826318c548a614f829d18c609b4659470ba45230ac9178c4703b245b45db80c10e1548be064870aa2430784890470ba456016414c806b0dd61bb43c5878d0e761c2c8928c81245a2edc14f829d18c6097c659522d80fa1a7c0d68be5021e06640c98195015e006404c41ad80fa1a7c0d6522b80fa1a7c01a8037176e2f940d6c0f3035a0652914c05900ee48941c881c303ce07ac0ee8bfb186a307c06481390e2e1e1438180a9244f121c241847d23d230c2912c1e30721488e17d838706c906ce06b81b2a4430bd41b2521f984a174c61850a9a1522daa90ec6a10d46125c90dc6350c1d48561c791dd242a196432791ada35a0d0a90cc6570c9e16d4309521785860b1463d521585ae43dc8f75213874e004a87bc38f04b243da8fac487090647d2908c0d52379444605780b322212e7e9089213173e066c5d25213834206745e7521197a6307c0cf8ba8a41f0bd418651e3a3c62fec0e28bfca3ff1e2c3a34bada3fe2eb45d8520d806a01aa905c69f19464334650517580fe0a5c1029174a413082c2ce8254a40f461489252058f121cfa901c1391805480606580c516c547fe150829d18b947f639691fb8f121bba8fcc05d23bd47de34f8485091247d664390cd190947ce02d80a9230e04f28f8c69f09ba150c64651efa35a1b648cfd1dd233d47b606980a8a3d702ec1ca51e98d3e433468451e7819e032c5b651e5952a17dc54b51e3838e073460f51798e9245e417151e18c3216545ac4bad85362eb2503ca070bee28028efc03700d547761a6838ea3b7321c2ce8d04a3b31e3437a511ba2360b8a8ebcc850b2632428eac59d0b2a34428e9cd09238e348a8e8c04d0131473e1928394a39b01dc02e820b234a0a2c39e91cb8f1a1d228c2d1850e7d472602e91a4a38f124c89551c5838a0674054808d23871bf43c586f2a383103c65251bf818a0a8417151bd80f6011404c51bb8be2296a479c69f166a29740bc88f2a3731a9c352814b236f051c0dd51b58d4e1a940228047037d46ce24284891a091ba605486e90e0d46c638080a8a35f1e243b251ad83ce0e428d5c05d00be32128d4c24f234f081414b51a58416093a8d1c24d01d61b963728740a3430a0c52e519f8cb2193c1a1838ea33b0e9c26e83f4a33700ac14b5199a2da310a8b9c69f090a12248b3ccb7219a)) (q (ReplayFast.packedGroup 6 0xb341308c7522f64a34947cd19219a33fe2288d0d075e102467f528d817612042428d0d1a724a2e2d58612a513174c68c42158dca07640f181c3017602cc02c869f042a48a46408c3f18ba47d49438c7b24660a5c14c802b005e06542288199190e01e4944878d0dea022c5d7925d18fa0e5c163911ca5131bfc39580a906f607ca943c6e523ea31740f18c812452070c02c8077059a445a8fac035006e2ebc0d68bd898bb1a7c8fa421581760854401c48b08fa121c88787618c2616ac684421583b2078c02c88030ec21e2c3758215007231749438c4698bb085401c88030ec21e2c375925103b2016462e8c41250f0324035528385aa32ba62ec8030eca1e2438081d9038601640348077059a4a2405480c923ce0994621421590061d943c4870103b2078c0e18059042a098462e8c63187a01dc1669286842b200c3b287890e0249440ec81e30386326410a80772512318a10ad25119320c940ba8193017602dc35086a3042a097412f928319a6174c90d91a6a51301641668c45250f03240545285872e0b9a941c0bb0d3e195c32790cd247e16ba939c6a118af1a8c31a48038d3e200c62b8c6704c2334c8668cdf99be10546684c67817602cc034869f18da433422883af18cd31769288c9904c2317262bc6ef00b2078c192880321fe494462b91c1241543fe05d80b701661a7c67490cd08a2339c01783a109ba43fc12e4c5780ee200c37781d903861a7c166917b189a433462b84151895200e92886ef02ea064c0ec81e3038601e440185d31936310416a8c9904c220768bd8c5c90070c943778059100620742c8919d234e16ac635826119a1469e63c826119c5207605d80b704ba184c10a8c78900701e492886ef03b2078c0e180bb103a184c03c925100b216448ce85ab19ce312c4018ca0903b33cc62c8caf10070b348bd46efa242079460a81e318121b94600881d0176184c2d58c0d082a3062372c1d903ca078c89081c300b2200c3728bfd1812305406482d124de1bbc93980a90e021e2439f87e58166449412691a718051bbe89081e30dca302416881d917fa032440186590c9e09241a38059180a0e5c3f289148dcb076403486e50dde03248f38c428ddf200c0e186ef25030b4489e52778166449412691a7188144f602c86f10f061d0c126800d000644f2372c80303ca070c05980590dde0b4437292770de21e0c3a19125049a46468d38ca88de30164378871923211b9637782d1100607640e18059019203045d481ad24ba2f4c62080e50dca449293fc48b221d49de93f9276a30b4614129527f900644840f186590c9e09241a381d903ca1a94350852d0aae278a93bc6ef100644840f186590c9e09241a3869f24fa26ea377c80303c607640e180b300b21a7c9158c47019201ac37586ef0f161e24388872d24ed49f634f8379134d49ee62690cd189549e63978717038602cc02c869f24ef04e4071819524eb06640fa526d98820aac61e5269838602cc02c869f027207cc071926c900749a44015151815245440fb480383b2078c890805917fa302406482d124ea49941cb8915070e200a48ad12103b22ff40f18c09072e079460a926f038602a437e878b0ea20b9c30a8914a4eb448493a8ba1006a079460a926f03c6302416881d917fa03240e1805924e6445a8a1d1430df949d689081e5182a49bc0f18c0905a207645fe80c90386016493980a90dfa1e2c37581ad23be2f32939c07700e6300c938d25d174149be34f8483090e303c8668c0ca4d307640f180b300b21a7c196922b188e032403586eb0dda1e2c3c686fd0e221bd493480a3058a0b2c6598c9b2466497414b8299176e00ac045926d83320652934c1e303b2311c06481e519de070c02c869f24d22f94072813b09ba339c8668ce900f249ae24180a8a4d3078c0ec8c470192079467781c300b206b45db80730152499e241847d090e48da932ccb3065a3012931c0eb039a01dc1af832d02fe49348c58720a2af004c05491570db51d3e3c1874ea4c3079c19f516598be459464b525fa4be30e2155c2170555497e1af8cae8ed71d7c3b5525d80f60ab4149525ba38602a292cc78d24af1bfc054515986be02a48ac817ea45303240608c3f24522eba92ac0e701ca308c8908c00a4a7325c1af8cb2a4a301fc10e42ab80fe0aac14a524f86be05fa926c0eb0271492e1af8288a49301dc1445247a20e03cc0e0524386f20e6a91dc0590192071c0f9813923161cb23a6c7850e9948b63a791d18f061bea159c07b01b20acc8e846e98dd21dfa588c7830dc5245689080bb03ca183c60a881d8d8a306a3a3c70501511c2e615912118110a0617a830e83271a7c140870b247648b448a9121103a32cc604805b0326311c06781c7162202ec0f28cef0e8e326c14b821d005e320422882c519d201e4241911b0c2a183c9224747819e01dc161874719e6183c30986150b22446c8e68487190216ac673474789161d1a588d121103a30240c98c47038e016c659922d0d3e065c015802d052e326c5888cf30e8e11dc242845119d11d1e1618077019e1d1a588cc090d4a1a8491f8497092a33bc2ab8ce709ba2c4291fc6a10d46486a3a3d2432235064e916881d19661a7c0ec8197032645b401580f303322edc5f28073018a00f404586f30f161d1c14b923ea48b33cc921c61b19d5) (q (ReplayFast.packedGroup 6 0x8543a08c2b04a22574486813524f249541cc8059234649f4679891324ca032c94049138176183c30980b30d3e195c32785b5219a33a427e8a1115060ba414989130506326a93ec215185601d448681350386016434f82d309164a54932927d049e1d0c3c187050ed202a494380c119d22edc27e925d15064a6e2e98c9aa52b0b4c02c80cb01521bf4380878b0f121d4439f82e7049e18542f7859123c94a0616280bb0c26183c2c88615049e431686282e68e83094410a910b0e82307a8cfc29718810e661288215233e49e41cc8c2b2216307a93cc1df03d6311a1ccc13504a2467c92a895d017602cc3a091a307320b1416582d324f249921ccc90d00b24a0412787430f061da49438ce909060e62943c0bb01661a7c866845119ce0e8426e848707e94a0605d85910c2633cc93ec59519e10e6603a81c300b21c1405480cb0731468e48681c300b2468c05d80b3058a0b2c1698cb324f3326c679927905251d064ae82510176442c1c783250e820b1416582d31886310462c913724f30ba4307474180b2070c3a0525599de442c629519f92ba094409a82150cb2193c1b983471386467c8fb922924a949a60e180bb0d3e49a412987430f061c1405484350bfe346469c90cd243149a605d9268a4ab0cb416881c30176016492a87830e86094c934c5910bf6184c69c525580b21c6492651d180ea0b44059805906be05e46548297052649741028299178a09340608035011647443a15229865a0b440e1805903be1d063a0924ca42f082c1af920d85320a223a0c7170f0a1d0493b51f7986a077c60f519f865a49f41bc918d8a5a26924aec251026a085405d80b30d3e19643278c23187e442c0ef8347190232344ae8bd909fa321c8668451190a00bc26e829718f60d7c8aac37f13492f661bf927c92bb094461f81df191a04d48858c810cb2193c1a38215184602ec059869f12ba31ec14b802f08a2321c27e89bb8d3e26ec1c38a1092bb094461f81df191a442c640821518461a7c1af8a11100714b450747218d8a3202128c251026a467a18bc0591005094638881c3062e0944064928084a30c5c10a82510192070c02c8c23190203ac926915524761c545d7819903361e245ec875b2222463463d82cd070b0d7c1c54317842a094406481c30e42308c6408075065245545d783850332066c5ec91110532463463d82cd06be0c5c1598c5b04120a243a4878d0e5607da18bc2151846320463d835f17b231fc35386a305720c5c187895ca31b0a6402c925d055e31f462d82c700720b8403591fb0ea90e168aa8baf042a308c12880c9038602cc0f986e50e5e0e141af878518f61d5c149925d05320b8463e5155842a308c03a82510192070c059819d03e61b94397835f0f0a31ec37c8293053200d404546e581d601d48aa425184a20c941c787210dc92436059820504162432390c32d0e2333ac05d80b7081e106c6738ce50ddf0eb41fc46e584a20c941c7837f190109460648135042a070c02c86e504a2308c03a924d0e221c5c3c587850dd61c0c37780a90e42317662d8803807201aa390c0c9015e02cc02c806b006600d45d782b3013231f415792168de300d48c646ef81761a7c32c86570c9e47dc62e8c95191a184c0f58347190249f44e18435190e43342da4251819208540e191950dde309c1288c2105561c846124251819208540e180bb00b2081c89e86f105a61e0c61c874304a11bbe0e191950dde032402c924d0e221e2c3758803241a2eca8cac0c9058a44f2401c0590386493438b87850e821c443c586eb019202ec401913d00d60b4c001803922ca094612885910c2546360ce808aa2cb32bc1558c789007070c0648721859644f2372c6e50d4e1a940f78215037a1bbe02c81c30dde4934388878b0dd61c5c3c287410192070c05d8059227a01ac16282cb05a6000c01c916504a249742c88613195d1bbe0648215038644f416282cb184e497461246e5842a066406481350386016434f8c2300ea03ac92687170e2a1e143c487030e4205fc0c086e5190e4334642840f19111b9603a81c30cb2193c27e8c8d03d60d1c64089c306ee10d40544215838602ec059869f03c607940ec86e50dde085440192291902323461f91f5250e31ec9198297053200ac017819508a206646438079231a0e5c63e927924ba1e145d786f9011546368fa922903e648ec39792550f0a2f6437c81ad01162eba401c6ef03b2079405d925124d2219c401918c90cf1a94350807700f2482c26e855710cd46369349251042a1bbc0ec81e503c6070c02c918d19363104064929b01521c0494a87890002465294dd25101761a9435082d5195e184c2d58557194213741c48a38a52b07649288c4101924a628c6d295042a1bbc0f181c300b24a6c000922b02720b348c6529f80b2445a94ec2cd058632ca94dd2690dde05d40c981d903ca078c0e180bb00b21a943509295253202a416682cf050a33cc30985ab0aae339c26e8a38a53301648a15297975206b45e9529583b24a4e0649291819a313a934d251042a1bbc0ec81e503c6070c02c8cef18a632a40648077059a4a4405486fd0e021e2c3c487290e2a49a41cb8cdb04ca32fa948c1e50d3e4a3468c90cd1a1a11ec69142158dde1b940ec81e503c6070c05d80b30d3e08546468cef18a649446548cdb00ee) (ReplayFast.packedGroup 6 0x46448c082e514362a6c2ff925f19e546461cb8cf3232211fc2428489246d464610a813524a246040e180592235302e8d98d150902347a481c6fd01510e2e1cb835f1205094694e82c7193504d609a8c91084e322209acc0b01760e2c3098591026a076c128821500b2465c61a8c5300ea03248c892558176184c34f86570c9e16d469190cd08f234628c8c1c301521c043c4873f01661d6c8d29190a32f302c05d838b0c26164409a81db042a070c05980590d3e465c60f80c9244e48a414b802f040a11443ad8079186148a68c08c2523a3082c3ad5197981602ec1c586130b2204d40ed81c300b21a7c03a9197233e4a443ad8483090e49ea8cfc0b3040a082c8cf519780ea302c05d838b0c2616440e180b300b21a7c32b864f019216d41f390cd232e0814001820b052e482c2419116a32f1d6c23e918d8906345a897c0a9072e446688c82e6a1270d7c51e4c0b81760e2c307813503ce02cc60582d1058a0b2c64d87e51965302e05d838b0c1e04d40f380b319020b341638c7b18fa1f961748292871704d40f3838b0de31bc416982d519011bc664a82d119e50e2e1c5813503b6079c1288215038602cc02c86f1192a30e462c8cf31a72443c03a80a90dfa1e2c39987e5195e0a5c1498205042e0a6463c80390eb608bc2df8d3c8fcb085461c80750386016488780a90dfe1e343a4871f017602bc059869f06be082c14482992226060c390c4fd1a3e43342288d15075e102468146f1871604d40f38251042a1a7c3788c8d19de30d43908ca906be1f942428489121b465c68c47e58e4232a41058215186a01d40e180bb0166016434f80a90dfe1e343a4828f0ba64a3a390c215186a01d40e180bb016e02cc02c869f052e00bc10284511a3212143ad85910b3a0fec68646f1871604d40f386f10fca1c8460581e70d8a2432605c48b0386016403a81e70eb616743628591017602dc0598ce719360a5c01784008fcb04d40f382150d8a30aa378c13503ce076c378848b042a070c03b87e5184630ac60f8c2704160e5c94a46f189160e2c10a80bb01661a7c37881931846302c90f90cd08a230bc60cc3af081230b2605c215038602ec05b80b300b20a5c92e802f040a2e94039875b0b2216741fd8c2e8de3122c1c5813503b6070c02c807501521bf43c586eb0fca1bc418b926c8de3122c1c581c300b201d405487e50dfa1e2c379813503ce1b1403a80b319360a4c92e82990de22eda3f2c38b026a1a7c0f3848b0386016403a80a90dfe1e343b787e5219a1b144aecceb1227103c67347e580ea122c34f86c519d213f42e98a43087e1d061b085fd8d7e17f2193c3270c850e662e98a42871704d40ed9292826b094409a8215038602cc02c8bfb1802305403a839924de0e2c6018297005e1d0460d82d30fca1d6c06580c124e230123f2c0bb016e16442ce840118191d0609a821517f6094460a80b301760e2c6018c01052649bc1cc807503860164309860f0b221d043ad82c505d230123add12f049d0e2e09a8251182a49bc6008399042a2fec03a81c301760164165838b1836184c2c8824f0e861e0c38280a90e830334608438b826a30041658251182a49bc10a8bfb00ea070c02c869f0716303c27e85d314861afc36283611812442c5fe80c901521bfc3c6876f087e17f61d483ab0c850e2e05d80b30d3e43342288c0d075e10246054251826a07a46008399042a2fec03a81eb18120b440ef8bfd019219643278347038602ec02c869f0cae09444e18bd90716306c3098591049e16d46088743219a1e0c607870508f202a21c5c399042a2fec03a82d10192070c02c838b0e861e0c38280a9086a11fc24491e9181d0e2e168824f0b2a3062128c13503d230041cc821517f601d40f58c0905a2077c5fe80c90cb2193c1a381c30176016434f8251049e16442fe8613180a306c2ce8c0d219a303c24280a90dfa1bfc3c5878d0de61d241c58c0306be174c14745fd873208545fd807517fa032460481c300b248c49408c1b0bfa4a521ccc0b3040a082c14b8c0284a3016409a81e903d6302410a8bfb1802077c5fe80c904a201d416886590c9e0d1c0e180bb0e861cec3c1878b0e0a1d441cc926505ce48c430a90930c1e306a1ccc1e9026a077c5fe80c9042a2fec03a8c0103d6302416881c300b21d0c3c1870501521cfc3c4874b0df602ec34f86570c9e0e2c601820b06be0a3c2ff8c1b0c2616d460890cd08f2303a1c5c21503d22fec03a81df17fa0324059829324ba0a643788ba084a301d416881c3017602cc34f87e50e861cfc3c187890e0a1d6c054838b06be300c14b802f08a2303c23c8c10826b1964327813504a225741cc874106e60d1c8c6925524520cb48e880eb065a0b4405d80b300b2244c1af927d04a609342c882050c260a5c943c6c5195d49f60e187430f061c6409e852d137549a634f8485091249ea8e8ccbf137647444cf525584a225741cc8741065a04d432c864f06e60d1c8c682d100b2032c8629255245249a469c5229a4524632934c07505a21a7c93e8ca906be269c93489aea4fb070c05d80b30d3e0a5c149802f0532114488e84851a31495602c82d1065a032c862918d00ea08540e180b312261b1488f925f23470a6414950c58176184c30785910c2a4314129518d842a30cc2138c3692271a7c8c689a68e83)))) (q (q (ReplayFast.packedGroup 6 0x4d49289181038602ec02c869f01521bfc3c6871f0e924444866928b221e493c0bf800d01d60a3c8c18c1aa49f319c2e8910f0dfa1e2c39481eb03860d7c0fa8c46a21f1c043c487150dfa1e2c39481eb026a494464d910f188144466068ca119ce03ac92745d18ba24a3c888832f865e3162888c13524a21b648b780a702ee05e40cc8213042a460405d80b700b2066c0ce927908fe12148f48bed177e3414159911118da0a6401c820905121d2c3c486dd00260fe61d083f8a4f3443491dc4791a5548363c486dca2df482c2428cae8ba3319c0f481eb026a49448b785d122ff43fc93d45d198ce07ac0f4916f02f2066436c8213042a04d49289181038602bc05980590d3e02a437e86ff0e021e2c3c687890e521c7c3a4876f0e2a207488f90cd0ba2316493c8c4d1892174c21d828d08a6022414c809f175117460bb8179033207a40f586d90426085409a92512302070c02c819b033a45fc91c924d09520c940fb920d247617442e9832919d148ee4e18710a41b0c94679910d13861754194517f979a2e84159923aa23f0664625819b033a2fac5de82b322224834635481d842a04d492891810386016405487010f121c5437e878b0e52084c64d8c41180632bc88f82b3103945be0cc86d90426085409a92512302070c05d928b189630346508ce7033a0b345de82b322f631aa633c6d9042a04d4928918103860164940928d252207b494a86df059e02a438087890e2a319c8b78c1498cf319c09a92510db24a0410a929103da4a5436f82cf251a46040e1869f09fa4a848668c4d22fe303a950c6d9042a04d492891810386312c8bf8c0c98cf085409a925123021b6494681c300b24a0494881ed252a1b7c16780a90dfe1e343a4869f033205e463392a11a19319e0bc8199042a04d4928918104261b6494681c300b24a0494881ed252a1b7c16780a90e021e2438a86ff0f1a1d2434f84fd25464334626819b033a2fb45df82b318ce4442951c177038630342969238a52b04d410a81ed0e3a1b6405d928b19a14a4609a86d9251a494494082152302070c02c869f03ce4a0c1af82cd01524a5437f878d0e3e1d24947817f001a0a3c9488d0d1a72433494452918db24a42946c0bb0d3e4a8c93f8d0d251a4792951d28b1a1a11f46845295833204d492886d92502079c94182cd06be08548c081c300b21a7c05486ff0f1a1d2494792951a1a34e4950cc53219a066c0ce8d1917e62f142e9911105320a3294ad283252313f4362910d8d3e4432947c6d9026a02ec688d28b1a22109c68452838d3e339c67790cd09fa33a2940d20b09fa32a293ec5d319d149ee64d82cf19e545be8b7924c98cf0a646335271817602bc05986a50d3e1a8c04c809f003a013c228846a98cf085409a925123020a24146820918f2174c633526fa36632ba936cc4103362f6a922d251238148ee6018ba117fe4444906c209241948e602c813aa46f04d492882152437064c90f8c38887f174c21f51a78d8a347a8cbc35d0c85443e10a813524a230940e18059221d447e09a92511882085461281c300b22ec40ce86c51952443e0f48c03249a1b941ba81f2a1ff0b349414721882a349a36cc415081e349a109c1350176084c3908cb30db24a2c661841519691c8610980bb0d421a8c39091732436331a390c13524a2084c64b82cd042a309c1af9181038602ec02c869f01521bfc3c687490e4232d48668cb72516331c2e98a4304230a3c36084ff04213126166835f001e00440c28437051d1c8610984151985084e05d86a10d46486c88f8215026a49448c081c300b21b6412890ff042604d492886d904a2447c10a910f065e1c8460f8c4106be312450c432f890a0cba390c1df223e04d436c925104a2084c88782152302070c02c80a90dfa1e2c3a886c51952336c130872118e9443e10a813524a246040e1805918b232bc0ef8d39221e02a437e878b0ea2469c390c29b05c1084e09a92510db2094488f82152302070c05d80b300b21a7c8cb82131872316492f81db03be306c69c80eb221e02a437f878d0e3e1c840c2421380b2085409a911f0db249441289197042648e4624c5d3017602cc34f86c5246e077c62690cd08a2312c1d78409189148de05d80b30d3e4a3a197c69f24d2122c91b4329865e0ca43214213a302064c10992399882077c8d9c6c51951084e0e1869f06be1b04362821323661d243c686ff015249a491bc48903be24328f2d0cd1a3146ce35086a3051a0b6c3168a6084271a7c521848509fe02a437f878d0e920a3c108c2130422190a8cbd2512302070c87fd279188e30ac6798c9b19de076c9338c09015203ac37f878d0e3e1dbc87f85d309fa10fc1d4818507561afe35f83610c8543fe0e1926701521c043c487650d3e33a487f90cd064a339c8c8c4dd23e5447e09a80bb24e6183c36c9191223e0e5c922511fa4e604d405d860f0db246448cb925104a208548c081c300b2447c10a813524a246040e180590bf244728cbc0bb0c1e491416d80bb0c1e04d49288215232e2864918925f04b247928cbc0bb0c1e04d492885f1195e0a6c8d35191826a02ec939860f0db2494410a869f2322465c5428a1b15360a0c6578c2519361b140be8179070e32a40f4923b1805465e92883972472326a8c8c13524a202ec939860f0db2094410a81c300b2) (ReplayFast.packedGroup 6 0x195c2dc927f03a201d402c86a10d4602a437e878b0de61de488f910f24ba025c318914511e6127c644859d1a1145162f885f7237605e44784cf38dbe33ca8a1d1c1250133f60be912d19fa4944943512d819603040668ca5197649745e14cfd82fa0dcc378821d24fe074403a805901521bf43c586f30d8a33f288fc035011d443e5e1840f177933f604080750d3e32bc1498297053200bc10b844f18f2114c8ae8039011e2f2a10ec17d09fa347c10e8ca3059e49fc0e8807500b233f405480c9189a442c88f4cfd82fa13f468f821d19460b3c0e8813500b21c043c487150e7e469c6748395064a443c67e8c8699ff0534669421d82fa13f468f927f03a201d48968cff043944b606580c1196e49745df511f8d8a33a2888c59b0b32190a10ec05900fe087414b8c87004200bc10282d30eb616441fd91daa21f01648924cff816a05f427e8d1f24fe074403a8059043a0a5c643821705a631b40548039228505f634f817d221e0204866849119fd443e0be8d23026a443c8888ca9223e073c8b7511f8c2616440be8d1908f2033403a8059081e34349458c8d05964742888c60f026a1a84351807f05260a5c01080bd05d618d2887c17d1a4612542078d0c99fb0cec9269182865f032c0608bb2842b102467e417d826a1a9434f86a302fa0854040832e842b0854896417d82fa085427e86a50d4212542488d0519d244448c184dd1472442c2ab4cdf8722326a10ac1350d4a1a7c351821501021244197c44d08a2008c8874215842a0b3466f84fd03a201d402c91831a2e033423e80a90e021e2439f832f0c2616442078d052516321c196820b04a90e2e14e838a99bf018c09a86a50d3e1a8c10a82cd19be0204248844d08a2443e05e83af228a11d266fc4fd03a201d402c8d17019a11f405487010f121cfc66f86130b22103c682928b234a321a66fc4fd065f345c24a840f1a09085627e81d100ea0cbc887821524150cbe651807f043a0a5c0ee820519bd05f60bd817d065e04d488f916f872233ba8a3c61505cd0cbe351832f01021a7c248844d0d4a11441d78475004604d405e914581b248fa197c32f225b13f409a839119d1447e03a835f195201fc10e910f052e323468c8205042e0b4463a80391a46016406684790eb602a42c886ff0c261e3424a86db24263432888cce9225a334a197c4fd02f601d41af832f250201fc10e8297040a337c887c07f052e00bc34f849108a1337e02c8d051a2e321c24a80cd08fa0b44383c6130bfb16443ad432f86be085627e869f03ba02042488451005e103c109c297194907762078d16826b085410980cd1866084c066813501761a7c19781dd03be17f48f48cdf0ec21c1c8878cef1a3234e41af8398a21f1c1c66f8213019a17f48f4832f03ba1a7c8878a4322221b1493e5111817604d410980cd0bfa1d84695510f865e077410980cd0e0e0d7c6754707817604d410980cd0bfa1d8419781df03ba49443834cdf8426033405d85fd23d20cbc0ef81dd026a4a0c3b08c6725220cbc27e8213019a077c691481d9a72137460d47119a561b1469146e5a522347a2fec21306c30334390432fa526084e09a821501761a7c36c8213185e4334945923684271b6410a813524a246040e180bb00b20cbc10981db03ba077c927928d01521bfc3c6871f0e921dbc372928b0d3e1b94866870707f2447c075818506be0d846778ce90bfa10fa1fccc1b07f233ca372cc0d1942339c1fcc0eb06be0612109c32f0db2085409a92512302070c05d80590d3e0fe40f581e9249e4a3c1099111219a1c4440e871f0f1a1bfc0549147246a0d7c52186e50bfe316240ec181030603ac1af8c088e2302ec09a86d903d6493c10a92512302070c02c916f221e02a2109d28f07f207ac19786d90d3e066440e82130e22433491a835f148617fc93c47119a2a302c23f91e88427066440e928f017604d436c83f903d6493c0f4832f042608549289181038602bc02c869f01521bfc3c6871f0e921dbc94a8cdf219a447c075818506be1c4288fcc09181e312421f4cdf99ce0d7c88f481da51e02ec09a86d907f207ac92781e924a245bc40e43f9826a49441fc928f01761b6492786df059e45121fcd28f026a084c36c928d065e085492891810386016405492890e3a1b7c66f92a10d3e433410a813524a246040e1805901521bfc3c6876f065e0fe421f8cd287f302ec05b83f8a54304d49288c98a5131bfc3c6876f0e921c7c8c081c30d3e4a240c18181001e1c1c1af8ce719e6433421f8ce8a513070c05780b30d3e066438392952512339c62390cd033606746748be5176e174c025843d08a6026a944c69f06be447c52190cd0d8a4a2294acc5919e6444c1af8299030a00341444707a4de326a2e8c70701510cbe36c8213042a04d49289181038602ec02c869f065e07740ef9283249e4a0494680a90dfe1e343a4928f0ba24334633927b25231b1468c527b86be08462e98210a307305427e8c0e98cf34e427e910c8ba30994668432f8db204d40e180bb0d3e319c0f581e90ba2493c8c1927b22224334945923506be451c372832ea28f306c2428c0ea22307a40f586d9042a04d492891810386312c8a39110a4f74944650928b22dd493e92782cd059e339c9458cf2a49f494464d8ca1251643fa8c1c5d118ce07a40f586d9042a)) (q (ReplayFast.packedGroup 6 0x4d434f85430926244a35fc78d0edd0fe6007813507f211dc23d847f08f2317488643f9801e04d434f83f90a851136040844c8bfb0d7c40943f9801e124c24b86f107f2103c64243f980ea073c02c80a90dfe1e343b787490dfa1e2c379848f092602d40bb840f2382341467b843d0872174c0029216801f103c1d4800f084e33c21d4c69f08fa11e4486400f801e103c1d486f125864b1c34f90cd00ea073c02c80a90dfe1e343b78177084a17f435f92cd039e01d40bb86ff0f1a1c7c95d83f9029e34d22fec06700ea073c02c83a1002217f41fd46bf8dfe1e343b7817700ea4b2c94343a9826a1a7c90c860f0c26019c866859107560ea435f81cf02ee01d409a80590d3e0b4405486ff0f1a1dbc2138d1d195a10e422b835f1792204c06c80bc87530ea435fc42719210eae03f829305d602f21d4c011039e01d402c82d10eb5003e207817700ea016434f80b508ee4b046778ce703a2433424a8ce90de233cc05486fd0dfe1e2c3c686f30e3e1dbc21f8005001e0ea41d5818525921afc64d52c9a4ba0a4c5db829908ae023a21fc43f0872326c22b925d176d4b0623b840f02ee01d402c869f039e4b0437880a90dfe1e343b792c3219a4b1496492cb259b10fc94852cb8d8a3464654843924ba115c5e252c9881e01640bb92c108ee01d40e786f101524b0c96387010f121cfc05c83a100220ff42c8824ea58b1bfc3c687490e3e073c03a910d250e312496252c7991a1b1464a52c58dfe1e343b7871f039e11dc05880b502ee01d4886928708720d7c229845508ae060c6818bcb0332013c04d52c39a1a1b1468a52c1839e11dc05a8075092212546828c8505a202a437e86ff0f161e34379871f0e921dbc67b8439000a312490bcca124ba0a4c5de8299011d33de16880b1016a01d4229845508ae33dc5de925d009e328490b809ca57f31ec92e8baea57b337c64a52bb8d421a942ab81770d3e424c94352b98b2e33c2936cbb724ba326a0aac0b90cb2193c936814502aa0cfa936c1cf016a01d401580e301e20a5c0c2818106be49b20eec0a9230e04ea0bbc1770d3e04d40ee8542a3c705d40e291e3188e0cec1ca52b781b24a9a95ad10b19d54ace34f92b1810211428a2c6150bee28a20eec13503ba05dc2499145026a0774207839119d54abe51485f714c128a68dd8a5c944f186c88d43618d4a1a8c041845708e228a42fd8a2683bb05dc09a81dd019a0d8495552ad8ba626ba955c52b23a54aa62498d08a54f019405e48f39a2e34ac2e988f2a54b2f0c92e8ca4a54732bc92e8bca86c30d840ee42118e920842479c3e70cae193c4798c88842b020434f848f08a20ebc10a41dd8d3e05dc09a915b03b94a86040869f08a20ebc011844d0d4602f406c90ac83bb05dc09a869f03ba11dc2a15111872e286262ec6570c9e184c8e385b483bb317416681cf02ee01d409a80590d3e02a437f878d0e920774950821122214a860ee8177026a1a7c949d1c10a854a3602c85fca3d3073c03a91e8a513016438351c18926125c68a41dd98ba0b3403a81cf00b202a437f878d0e9247040ee821186be0b3403a8210a48b1b0432151d1a3b647428e0c177081e04d434f854319fb125c6954c5d82ee317434f813522b531760bb813524f24a240bb81350d3e31749289245251931ae09a912a98bb33f40bb81350d3e470462e8c6b2223440c6824c6b82ee073c03a911109fe31aa888c1350d3e440c6424c6b85aa0164054807f026a1a7c14982970532081410b91030e021e2439f86fd0f161ccc16a805918d600e4116824f049a0bcc8884c5d85aa073c03a805901524a4c03f86fd0f161bac02c8297042e3172949c07f00b2167414b928f840a1d6a8e0c1350d3e4704946d103194133f60bb927919f94a268e38c0a99fb04d434f8cfd22063452943c6fd0f161bac18b9164a27b0cb489e527da4fa341423c8d08a4fb120423d8d16a4f70b1c1688c7ca35301646428ca100fe46a293cc69f026a484a91bc69f2427125c2a151e981d60cb48f9516f841645762ce875a843b1a84351861b0c6217ec5304177843a05dc34f90cd1a1a103c6914177843a05dc0668d22a23f164c52d510f991a34e432b864f1a1a23ce2dc859b8b3a296a0bbc21d1a3205dc677817d826a0e420bbc17d043a34e4242807500b2073c16a80a90dfe1e343a4817724a249ec654417782fa087469c848500ea073c02c82d501521bfc3c68749191a05dc65485d306be082c1474177843a32340be8d39090a01d40e7805905aa02a427f8177197e0c9e19386191a6d16662e78642885f19fc321432780fe0b5405487010f121cfc88d8299052a08143ad824d0b361664193417780fe1bfc3c686db0dfa1e2c379821d00ea016492e8293052e2f1414c8205006a447c045842f02ee004a10ec17d043a23cc887915d19d61c7466b51438c3a34f2896c6c51a5523ce89688f301920334675910b189d23ce0be927f00ea0744479912d19e60b3c02c80a90e021e2439f869f043a43348a1915d8d3e433409a840f228b0e4467351439a120b3c09a8059191233ac105859d072a0c9412a512d82fa0874887c6c50d3e433468a8cfd881e34aa66fc5971a7923ce09a8cfd11e6494466f48f3a28605f467e8cf3043a04d489688f307221bc2479c69f01020a5c017844f08a60a4c14c864f219a) (q (ReplayFast.packedGroup 6 0x24323b7d173198d182623b923e801f05f40768ceb0c121dbc076800f02ee0d7c34f8a430d421a8c31891e31a551826304925101da32923b7c0ed1a0601d402c876f001e1824928825101521bfc3c687490e3e312467580ed001e05dc03a869f06be204c0c28183001a039c0cc828905320a7414d8bef178631c491f805101620262624d251194918260768d0300ea016430486f101521bf437f878b0f1a1bac38f8c4919d603b4681807502ee0d7c0c280011a2301640354c6b852a0a6488d460981da340c03a8059001e312494e80a90e021e2439f86fd0f161d44635910b0ede05dc6448ceb0416449494683250c122f648a34d03839e33aa635cc49001e4a74076807500b23224675820b039e0fe43ad4c498ede03b46448ca519d60b4403f82970526073c1028299240d1dbe0078cbb01db03b423d847f08f20ea493c910c85fb0d7c19689a685cf1a7c8b340ed801e03b48f7800f0d421a8c0768631081e05dc09a869f18d64614173925123ca0bf4362918c85fb03b4173925122fe01d402c8177081e003c35086a30c6231ac8f281cf01521bfc3c6876f0e921c7c0ba869f18910b9e8c281350d3e344407686f118d6003c35086a30c62103c0bb807500b20b9c6798c8123ca186c927807f0b22446c3ad829905f90b9e07686f100ea016405486fd0f161d44635800f0d421a8c31881770d3e340c30d8a4506f20b9a681c0ed02ee103c00786a10d4618c4635917500ce461420d86ef1a054616635800f0d421a8c0768631081e05dc8d4925122fe47940e79184a3cb1a7c6798ce71936186c86691e4a30b01d402c80a90dfe1e343b787490e3e494400786a10d4603b4318840f02ee05d434f928909264612944c69f1a2a328430d835f148946a6635800f0d421a8c0768631081e05dc8ba849319ee1a7c0bb840f01da003c35086a30c6231ac8ba90cd0de202d403a8059235233cc674861b166e446c2e98299242f0a4c64d51a982ee103c076800f0d421a8c3189175092602d48d482970526081414c92c7240f01d402c80a90e021e2439f8177223a09341928bd8a35301d402c80a90dfe1e343b787490e3e003c35086a301da18c4207817702ea1a7c8c2c3990d8a31268868caf24be3124522849d087145d632b864f1a2a16e49274c6b801e03b42078cb3196a331c8ba8c6b242d45d60078493242d03b6207800f026a03b41ca9175247e0cd48c25175801e4a2491f8135072a0c9403a8059092e12546428d0d058a07448ba80a9240e3282076c40f001e05dc03a80590d3e4a6c8d49251247e094424b8491092a33dc6828d0d19ce03b465051a9801e1a843518635081e4a6c8d4860ea543109c65651a982ee01d402c80b5092e125467b8c8519ce0b4405486fd0e021e2c3c487510e7e46a42c8860b0c2a446c173829917b20a4c1929125194146a66428059234a46a294dc00f251332d424a923ea50f17c4599524f8c361d82926ccc7242f1b1465f51e599d2174c59b51e38be22912896ccbf09ba30123b0c69f166e17ec59a46df8b2210fe31a860a801f04d40079251087e11dc36f912d0ec249fc8f18cf3090a1c828f1d27f02ee04d49558398a25b1b7c23b8481090e1c8634f8d231a2e4a8429f46df88ee1a7c23d847f08f20ea4886853f25164a84682443f801e04d421f86df039e4ad48f146df887e003c9288075026a0164390912d072a0c9419d92170ec21b7c8f28ca4a42f01d402c8ca5242e479616780a90e021e2438a8059249a3042896c721087e003c9288177249e1d84675912d23c9493e954910b242e33ac3628398a42f34ac885c4951a111c8621f87208e3b125c69140ed86be03b221fc00f026a1a7c38e843f039e478c8858d118a8633da21fc17d0e3a003c09a840f087e34448f28cef238e339a8f2d25102ee04d434f918d8a860e6634f8d0d195234e4866835f0732346221fc07500b21c74007840f249e02a437f878d0ede49440bb869f23ca463464d8cf319ce433421f8ce8a3cb1c74688800ea31b1c74007925100ca05dc0ba81350d3e463406f80bd10261b1492f518d8a561b1495d474188ae211a38ec00f24a204d43a0837322160e5438e91e3064a0cec20791850dbe01d402c8c99059e02a438087890e2a49346035185892a334269ac69f1479349e26e813a8e83103c3a081cf19ee124c6734741881e003c9288d2722fe05dc03a80590d3e02a437f878d0ede34d464d8ce719e643342498ce919de10fe2e9843f0e82290a69ac00f24a2349c8bf807500b202a420781770d3e1a8435192c50d8a34d41af8a430be218ac5224d359952124c6504d27801e49440bb807500b21a7c24b8491092a33dc2078ce719423434682835f059a03b652180a90baa1b0c37f878d0e3e03b40c24cf7839e0744677400f826a0e440074bc9a30a02a2077c2cb2249003e00780ef19d52a0634f807f2536220243eccf319021a7c32b864f07ce16742dc887d10fe02f2077c00f026a1a7c07784770a861a7c540927f1a72122424291e525852a0623b869f243243348c68d2281df03bc0078c6b02ee1a7c32b864f0926125c67e92a9191216e42ce8a4106f22a02077c1cf00ea003c0778711026a486430780670756322465282d104164a22077c00f17921c42076c0ef01da190a5e4c00f092a1c8468443f98b2e349a007c3f9001e) (ReplayFast.packedGroup 6 0x4484197914721fe244c34f81350426150a5e1c39703e5244e681869f00fa04d40cb80e322420f9c605800f03260164489807901521c043c4871512ba2f0c2e9881d02752f0e02c8d27195125768858c1a922701646518c0f1a3201dc26e81dc90df32dc64b85d3198d1b6600786d916662f0c109c40f04251b6601c80bf0de21b6434f807d026a065c071802b22420cbc6388543017e1bc401c86d900fa4484197869f026a065c01580e318e20f9c605805910de02a438087890e2a2f3405f80390de21b64890886f0d3e01f409a819701c60cbc1f38c0b122625749198299225921be32783e70cae16e403c8d1f181e34648ed84dd10dd44b61f3864f0cae16e402c9173223a446c2ce91bb06ea2f224aeccb724ca3014896807923e5244e36c807d22420cbc34f8135032e00ac0718c7107ce302c02c895d24de244c03b91d098e30a5c63840bf807202fc91f5117a27a303227dc4fb0c852fae643913d181d2f0e00781350d3e150c599432f826a03240659199065d25761d3848100f249ec34f807d026a065c071912100b202a437e86ff0e021e2c3c687890dd61b6c38a873f12ba2f0c5e6cc0123e204ea5e1c69f00fa04d40cb80f301c6448402c820b002600dc5e6832d2249257634f807d026a065c0798bdb23f231ea36cc00f082a30da05fc039001e04d402c869f016a11dc24b849517862ccc05f8197005603cc14b82510db234145f58079006e445a128d29d04a2325a05fc00f092a30cc2078c2e8073003c0c9869f017e00e467991350ba633a4866895ca26b00e41fc4c5d80b2306c6578c9503a60cb489a91668e2f1a7c03e8135032e038c890800f0326016403c84850ba631ec601832d02721c5c3c28703015203240608c4122da2ec2489c00f16661a7c03e8135032e038c8908059195e34e48b3807724fe1c5c3c28703122602a201cc039026a1a7c2a180bf007204d462e8388a2e71a7c03e8135032e038c890800f1666306c40e8c95065a47cc489c0c90182244a62ec6a70d4a1a7c62e4d03801e486a01cc0391a06084e05a800f032604d434f8cfd091e30cc68b81970ba600ac1094d03817e1c4401cc0bf081e340c01c9251001e064c93791730ba62436362890ca2e7109c69e4039801e103c6818b33017e1bc401c4d03816a003c0c981352382471c2478d030ba6341201cc0cd08ee02d409a80590d3e00e489081970056038c14b8c71085643349058c85181a01dc196875898e311dc007819300b231c403b80a90e021e2438a91670ba6321c51b8c0ea2cf016460d8a37192931c623b80b500b231c463d8c0300f20cb40549187240500e60668477016a003c0c980590d3e30bc61c90cd243e30c4155925d052601e46108ba5053202a401c84572386023a8a3c1d31836303c885c5d3180528de1968138922731648b68bca875332bc2ce8c7a8713003c61c86c5186902fe00781350d4e1a9434f8913001e04d435386a50d3e0e248a38389017e003c09a8cdf221628dc90c9167238e0ea251bca370c1d459e1c4860f0c26164405f8bc3001e04d402c86590c9e486403391c707562ccc4dd83472242308c1689228a217183c1f38a372431337e352869f0d4601f403d8081174a11c43a08c30946f04d417692a6871302fc5e1800f026a1a7c05a84770922125c599910b081e30cc38e8d172242065c03c8c1101c6137451b838919bd442e00784971666125423b80b5178601646818077059a02a437e878b0dd6442a66fc38723e530561688c7a817f003c09a86a70d4a1a7c05f8913985633ac03e914f032e007c0798c15092a244a05fcbc3001e04d435386a50d3e337c05f91479866317603e914f032e007c0798c15982a02f205fcbc319be003c09a86a70d4a1a7c20780bf251630bc03e914f032e4a9c0798c14817f1a7c5e18cdf24324334207860f017e0b3403b800f026a016462e8b33075202a437e878b0ef2451c2138d1ca28f18545e1800f032610c48574bc3801e04d406480c1019a313c5e1916d1865337e00784971666125423b80b5017e0b3403b813500b21a7c05486fd0e021e2c3c486eb0e2a442c2078c330e3a44840cb8cdf1821442e007813500b21a7c617819701e6477c5f54cdf81c6349a3b2c32d232102fe00781350d4e1a9434f80bf24a23294612807d229e065c0798765254e305606c80df03811d960078c2500fa12542078d0287f3003c09a869f1856326c03e8c14817f04d405f92190c1e019c1d592a1194902fe05f800f016a124424b849519be340c6388b3305a201e423b800f00b202a438087890eca103c619871d07f244848ce8c109a07003c09a869f185e30546504cdf801e04d434f8c23182a31ea638c00f026a1a7c6188ca3182b466c0cb4b3383a6075c60a91211869003e0be800e8e433204679869f0cae193c2dc8ce70b3a2cca0bbcc9519be345205fc0c1019a4a92007c13502ee003c06580c1019a02fc34f8cbb19d634ac952835f0d8a290c69185d31a2e123c3904811a2d21d8a05fc00f019a030406580bf02ee04d434f8cbb19d62f0c952835f00f6204405e8c7104ca335a638c49522161a7c32b864f19120fe42da8a40842b0e5c50840ed8a8633ba007c00f01da04d434f82151a12433468b848323a5085600780ed0902121c68b82151a4526ee5ec89ba98930e5c4dd490d8d3e))))) (q (q (q (ReplayFast.packedGroup 6 0x31ec601806101ba0cb40768495017a01ec3fe87f302ab11c421887e881db300c34f8033194232a426e84fd13c100e60aa803924361b6407691c707ce0abc06e80630bfa33a49418cf3150202f22fed1c707ce486c2fe890d06be037403185d3103e02f22fec35f238e0f9c06e80630d3e319c40980bc81db0abc06e869f0bfa33a4673887d09fa03b22fec64f0cae16e406e806306be17f46438d051a3e167440c80bc8bfb1a7c2a1835f0bfa174c362910e8bfb193c32b85b91a2a34e427e85fc8db300e40aa82af02961b6238bc5d3255d1b660aa803908ee00ec8c086d9238e46ac38b8c871a0a0cbc8b78d1e8e2f193c01c86572302055415786d9238e16e4295803b0e2e32046738cf30b3a174c3908a5b02f246e44784717a35611dc058869f06be219c38b8a430ba6316406880a90dfe1e3438f8749252a060a433c8f323a51c5e1af864f0cae16e48d584770e2e174c1088a5b0f1a1bfc05480d1187e1674625471788ee02c464a8c590416034405486ff0f1a1c7c3a482890532444c0bf80e7028e2fe236cc49907ce1b6435086a50aae11dc01d871719de323469c8c531a460e6402e80d124b2084238bc69f09fa1c4467985d316511c4634f90928db31b9467445fd8d3e0d7c36292bd14810abe007869f0cae193c5ba8b85171e2e741af85d3148642a48e385b90b362e2a01cc15500c6003c01c80df055e486405e91c702962dac007869f215217f45c242af8072003c157814b16d50abe24b8039001e33fc157814b17290abe01c815502960aba228c5b50c150e26138833e855f13f424b800f0d4a1a7c3508b8506be28f40a785508073018c01d800f0d4a1a8435182af032630c45b58c33183e03740688039243202f48e3807b19be155c238843110910abe0aa82af071248621fcc0d10eb50e2635086a5238e155c1f38063001e0e24854928301ba0d7c40a80bc87131a8435291c70aae018c007869f1a6a0d7c5c280dd10f202f2157c1550076125c01c82af065e0b9c62980d10e390cbe68b80d118990b9e1af86a10d4a155c27e8d34855f33ac0688c468427003c5b680d1172505560078b7904e2326201dc03b059a0b2c640403b982a326a01cc4952356125c23b9181001e02a401c803b02aa05f65b582711851055623b8495235602a438087890e7e125c09a8c8119ce4ae48d24135864a003c4dd90a904e2334c05fc4fd19b500ee23b8495235602a438087890e7e02d401d8a55184500ee23b8495235602a438087890e7e125c32c864f00760cfc8928c81190e3234035c4fd137500ee23b8495235602a438087890e7e1bfc3c6871f092e003c01d835f00d609c41268b7480d700341058185190e13f4646403b801e09c45c240398e061e143c086ff0f1a1c7c23b8c9b194630946508ca909fa14cc26a8155194d00ce24b9218801f05f4007813500b21a7c01c803318561c2c03e9121032e0cbc015802d01c600ec67490cd08a2339c23b8491091e0fe414b917f19de01dc0ea82e7015100ee00780330e1630ac01c832f2456064c03c803b1902494464d82510ba633cc035929f03aa4874677406b88ee12049458ce6807701e400780330e1630ac34f807d026a065c0798be5229e066401c832f245647e4376878d0dea00ec0e38c4719d645b45db8457011900ee01c80331966003c615869f00fa04d40cb80f317ca0cbc8fc86eb0f161bf4162807900b202a423b848301d900ce01c800f026a1a7c019803b24a2094415782130d3e4334040842b001e04d4035910d185e065c0168451091e2432035c69f010204d402c806b017e065c197802d01c6114423b848f05ce02a403b8073180632a45d8916d10cd0b9e02c87010f121c542078c111a4e348a035c00f224201aa157c491247d00ee34f8033001e04d401d8213a2b62cca01dc03924f61a7c01990cd0856003c01d82e7185e32140659121222d00ee019803b0d3e020409a8213032e00b4228840f091e1c42109c03b017f003c035c06b18324aca035c48f071100ee34f90cd001e04d424892b3005a0ebc8838c2d081230ba019c00f032602fc01992511a0644848a380bf00664944681869f00fa04d40cb80f300720cbc87f805900762fb4651803700ee4a64054847724fe150c68c403b817e00cc9288d030d3e01f409a819701e600e419790ff00b201e401d80a908ee120c24291228077003c0c9925100b21bf43c586eb0076174c8ef8bda80771bf43c586eb00b245aa019c213017e00e400781350d3e1bc401991210076074c5999103181900ee01c80bf04261bc4019832f22422fac05f86f10072084c01991210cb2193c1a3803b00d603c6242923a80d748cc03c869f00fa04d40cb80e3065e448402c80a90dfa1c043c587890dd61c548b380f1055e47d403542af80f2016405487010f121cfc37e878b0ea21bcc14c800f03260b8c88e85ef17b21d6c12984310006081c196808f17fe0abc5d040f180b2301451b8c7c80771a7c03e8135032e038c890871718b900ce00781351872340c6138c31185e308c03c84850066471c5994033819601fc007819300b202a437e87010f161e24375873f00662fec1968bc9049a17bc1028c6a8067032c007803301e247e45e7403380ce01fc0078059062e01ac61080330076085c01883ad1859084e05f8039001e064c36c92511a06) (ReplayFast.packedGroup 6 0x7a40ed80bb0c2616440e1925518a60fe469147118d421a942ab869f250227ac1c38a3c8bab2f146298d2309f7067422b88bc86c31a843528557001e1a7c8548a3c86b71a7c4d789a70862268217ec03303d21a8435281db0aae1964327833f04e2003c854871116f105f60be82af801e0cba0bec64f006602ec90c86570b7219640be8c871a3e476c17e80bb2432347c0f4929082fb00cc05d92190de2193c32b85b9181646ac03a81c301661a9c352865906b60d1c1b081df09f605f413f82ab24ba0a4c14b81bd0532081415785d5190a300461f92bf18b60e9c075819d007e030c009871d011517561968c0d17fa2e842ce80c30eb50abe15791d723aa0abe34f89ad13da05e445b417d8c9e195c2dc817d055e321463d8c9106be174c88f44fb8c9e195c2dc86a70d4a1a7c64a8c1b1a2a0cb469e8597135a27b492f817924ba06f445b43618cb2193c1ad8347006602ec90c881c86b7193c01980bb243219640f483ab04e20cfc05fc0bf13750bf61a38c0f065a26b41bc89c0855f0cb41ad835f180505f6157803986be4ab2019c033001e05f2019c0330d421a8c17e8cf300720f9c8e390fb250633ac3158cf10c2e1d8201cc03904fe0bf493682ab18c600fc640805d006648d467480750de201fc14b820519ce0e9c1b08c0901d6073400986db0f1a1bfc05480c719d50d860078b85007201fc2ea829685fb01d4019803900fe0a4c14c925d055609fc32c864f039e0d841f391c705fa13ec1a390fb0db2243468f46d98d421a8c31586a508e21b64390887d0b320cb43b08c890c2e324243ec8b10bf6281a390cc95065a1a7c69592a318ce115c4e642fd801e0bf45c744fb80720d848e3925d0d4e1a9432c864f04e20cfc0a3814b037e2e7c09a874085fb003c5ce848516ea017417e4361839e01d401986f100724974352869f0cb2195c32786a3181616e427d834710fa14ac2388361190e303c68f91db1a2e2efc19689ed1402274406391e90d8712a485143618d461a9492e847100fe0aac1498299052e01d40e786c30c9e195c2dc91ab040a09fc39088b306c209c463f4361865a30445d0838706c122ce92e827f116223c495f88b3191122c634f88b113d923c62ce8d09177a22ce22b85fb13a522c6500843113a11c8603a8c1b1a564a8c8b28d1501d61c8243ec0330dca00cc03a81cf0c9e13ec32c8347103b166c32786570b721a7c40e8c95190a323464884fd0b2627b240ec69f10fa27b44f091d5103a345243ec4fd09fe34e48ea8a01135a173c433c35d24891b0e60591ab0d8513ee3278033181646ac01c807f052e00ac010829305324974155865909f61b0a3a0c8b106f222ca1d5c00f173a03b63628b94806700e403f829724ba003c35286590c9e1a8c23880ed092e12540198c35185e30ac6188b6b184630cc5d285d508ae0d1c5fd832d09ba272a019c03901da125424b86a30d4a4974238807f052e09fc007869f00662e146748ceb24da33bc67385d508ae13f460484dd155503b603f829700420eac307403380ea03b401c807f05260a6414b925d055646ac019927d0d8617543a08c87181e341468b8bbf1a320b4419680eb0ecb137406391f28e8300cc3278659068e46ac03a925d00fe0a5c102829305320aac36c80eb00d6348c6868c75178a1c861d3803f08ae031c04780130e3b483437b46d98d461a94238869f230630445d0845714420e1c4e646c3801e0bf45c745d58056008432c864f09f709c419f814485fb003c5ba8b9316e22d8c168803f08ae031c0bbd25b011d00e632b864f007203b490d81cf19ee33a46408c9b19e6471c2e985b919ce1c842ce817b14b503b60bb8c2b01da2cca0bbccf701db471c0194039801e00e4076921b05fa05dc197869f09f6347c36291031a3113ee1af83e70cb2193c1a3869f09f617543618a4312ba174c1968c948d870f9c27d869f0a8616622fec271180d175632c864f068e124c2cdc9bb0b3313f48c1832d191913ee1af869f134e26bc27e85d3252634e20bbc00f02ee0cbe1978b8482ef193c07686570b720bf490d865900720d1c1af8177190e303c68f91db065a26b20bbc2fd01da486c32c864f00720d1c1af81770c9e195c2dc835b192a0ea62e9924086b70cb46068c1b12ba166a0bbc64f0cae16e44d789ad0ba605da17ec0ed243619643278039068e1a7c64d8ca318f6300c657832d055e440c8d942af995e1a7c32b864f194216e41d489ad13da28040aac35d09fe1b042cc40ed8cb2193c01c8347001e1a9435180ed032630ac6188b6b184630945fd8c3300c2037419682af092a02f403d815519bd0abe6118bfb065a064c2ea869f006630bc61a84dd134a2784361835b09f503b601c80ed05fa019c1f38495238e196432783470d4a1a7c35182af01ba02f403d84710bfa33a49418ceb0e822eda2fec69f06be1f8c409881f1012460c218832d190d0bf632c864f068e00ec8c08033055e0bf4197c27119910bf6019921906be0bf44dd9183065e321c6828d19065a13744d2432fa30613f46468d0d065a269426b81651a5d0bf623b91ab0d4a1a842ab8d3523060bf40758c871a0a3464197876485fb11dc27e9183191a314c38e80eb065a03443ac42af8cb2193c1a3800f0d3e2dd45b48b8521520bf2076c6590c9e0d1c00786a50d3e1a8c5bc8c9b1946)) (q (ReplayFast.packedGroup 6 0x49ec0e780750cae193c351817d026a060c030821500f6035405e84930c6246ac2dc838b06be114417e86ff0f1a1c7c3a48399001a082c0c2821119290e6614785d318b20e5c8a18a1a871732bc6208ca5072e0a2630d8a96842b00cc03586a702fa1a9435182bd037a0e641c5803300d61a9c0be86a5037a0e641af86a3057a085409a869f0a86082c02e835f24f6073c03a849305121e3437f836108a323cc684428986be01d43a4821105120a745e543998d3e32bc6208bb1072e067446388bb02aa23220c1c00f173a2de45b685d306be444209ac0330baa04d406d927b03060b9c646417da4f61a7c4378c7d192e494c663881b14862864362837f042232fc3c6873d238e482465a406b80661a9c351806b00fe0a4c14b8021042e0b040be80d70db202f424a86570c9e1a84351863508a105f6035807f05260a64019927b039e01d40be8c87196e313402e8397019e182488e417d806601ac0be80bb247d05f635186a700fe0a4c14b821705820814010829924f6073c03a800f0c1205f424b80bd01aa1bc45be417d8d4249ec0e780750d4a1a7c37786f101aa02f424a855723560e6461f817d19190e6603a81cf24f60e6438087890e7e1a8435186df049d1bc60078b7516da479c02e839722391bbe352869f0d4232fc27e855714fe0de451e406b80d61b6605d86d90c1d0e2e61f838b175d1b66350803318ad175601982ae80d700cc03585d5001e17f65c7816319a51756651835f196e1a7c62683972426166e34f8a11100634622ccc703015113ee32c864f197e06ce27e83fb137605441a341358d4e1a9435182bd037a04d41af81b3042a13f4629838b1789085634f8a1112120e5c14e8ba883671a7c6218bb3197e067427e88be826b1a7c64b8bb1188232a40ce839709fa231a06dc00f0d3e2de45be8b6d21520d7c10a406b80661a9c34f86a300d604d463d835f036613ec24b853f0b32036c15c826f18fd166663e8c7b19121a9c35286a3057a11c45d78457053a241227dcc7b06be166464641b3826a31ec1af803318fa1a7c61f8397142213f49098c8c826b00cc0358135246e06ca17ec47923d9036e06d81ff237906ce02e927b039e0bf427d835f0416166469184790365166635286a109fa05942a88d348367036c03a8cbf01a602a437f878d0e3e1d241448299237a06cc0cc8bf301ce05fa27dcca907f313f40b183fa85fb1a9c352869f0d460af423882fd06be13ec1fc8cbb1a460a7427e890889f71a9c35182bd0d3e2ecc5e284fd12122eb413783fb8cb2193c19f89ba87f31a7c22b890514420a7427e8cbe85fb1a9c35182bd0d3e19643278c97176232a465284fd08ae24645108bad070e09bc19f89cc826b00cc035927b0d3e04d4909818381aa01740e78075055e0d7c10583990dfe1e3438f874905120a648de82fd0332060c0bf80eb23050e661b08cbb189e348c067926a86c311e405480d301a2310a17ec0d50d4e1a948db91bc855f1a8435285570d3e325c6208ca902fb0e5c27e8a7e826b1a9c01986a50d3e1a8c23881bd24261a9434f86a10aae04d41af85d509fa28f209ac6a10d4a155c64b8bb11882329422b839714d101ae93d81cf00ea003c5ba8b9316f22df402e80d308f20d7c10580a90dfe1e3438f874905120a6414e829b16c62dc403d804d00d606cc06b8b650132039c0cc817e80d70d7c34f921306c100ce01980b3038601ac6158c31184601e402e82d1026a486c61c82ab24ba0a4c2428c21174a0a6401f817d02ee030c36291f682fb115c619413598460b4402e8c3100f2070c05d80b30c2630cc2c8847902fa497414b8ba5040a04d20becc31186611e405d86130b22308c0e182af018e03445d28c1f03f205f2157c2d100ba48a2035c06b055d05f605d85fd0c1d04d6063875a80d701ac0078b8f04e2334a035c033016604d414b802f0c9e01ac0be80bb016e195c2d883fa83b71a84351862b1a562f2c69e8457219504d601981db0cb2193c09a834700d61bc417e438980ba498a17ec6570c9e1a84351862b0b620bf41af87170cae193c2d886a10d4618ac64a8c1b1a7a0cb44d685c313610bf66578c7b0b32165465641db8cb2193c09a834700d605f41f381db04fe49741f386570c9e16c436c41dba4de0d7c2cd869f135e269c2e98c66826b00cc0f481db00d61bc40be83e703861a9c35286a307560e241cc925d08e206f409a82fc873301d4388835f05ce34e41cc8c531a4612142e9821101a21e3437f881b01510e2632c864f071101ae0be803300d6347468b80bb016e10643778cf880d700cc05d860f01661f9403542fd93760d6c0bc874080d71964327806b068e00cc05d86130b22183c0be8075038600ec1fc81df09f616641af82fd1802322461f805b01d611e406880a90dfe1e3438f817f033217f6174927085fb003c17e832d0bfa2da238ec55b0a710bf605d80b70d4a1a8c17e459983be01d40e18ca5188231ec601847901a201741968bc889f71a9c35286a308e206f42cc835f06b61c741968c89187e13ec5d7471d97fa304427d8ba08b3332946208c7b1762300c22b819d065a22d21fcc6590c9e01ac1a3817d07ce00cc05d80b70d4a1a8c4dd92810b320d7c17ec35b0dde11aa035c0330176183c05987e5006607a40ed817d07ce01d401d82fd0e2201ac646820b00ba) (q (ReplayFast.packedGroup 6 0x36c0199251001e05540be813504c22e0209ac00f16fa1a9c34f86a316e20ae409a417d801e48748544155801e2df45c786a10d462e74318832681e300cc928800f16f209a464c40db8066099c00782651701011e0238033001e02fe5c282691991011e350817d006649443518047196e3134651839706be28642cd921d0512347a023c0bf006605f435380db039e494412886470cae1a8c149815506be011c13482630572162410680f10306035435386a50d4601ec04e91bd08d606ec1d6812307c1060e019925102fa02fc0aa835f0d4a1a7c35184710306203c40d8431100d060e019925102fa1a8406d82630c8e09a43278697017e05541af81cf04a246040ed818304b206cc1d4914319ad083635386470d460ae4350864f0d2e460432b8c0b0b5e08340ed80d5237a1a9c35281bb0d3e1a840af871c83b7195c32386a30b121a9423881db228a060a0aac6a10d4618c434f8c97195e310465283970c362a6c542815514350a4e15782e706be32fc62983970715060e0c18211188603145d44211819e030c5d9420d80be33420c1c0a90dfa1e2c37981831886317c5d9819d007e0a7c0454183975a446a023c6a50d3e1a8c0238045236a01245cf8473117e230c21888bc817f00cc0be86a101b61a8c91f8497087e096413480be81b749440078b7d01b648740c1417d8066003c1068033001e05f4149803324a2460413381cf24a245fc007869f173a2de424285d306be290c40d82110f1a1bfc10980a8852700cc01c8267001e2e4c5c5840d173108361338b8482fb099c5c74039892a4a2a019c0330072003c5b58163185100ce01c8c2300ba30c403c8033185649ec6138193183e07241cb80cf02fa083490d8c3900fe121405486fd0f161d4488e9285053217bc9478294841b033c6158397184601740c9820d090210d46178c49064a43148e3420d80f20a4c06781c900ba44ba0bec033007230ac611927b184e307c0678c3100f2072402e8c35244e02a437e878b0ef20e5c60f80cf1862064c352869f0d4230cc2ab8a7f086242bc30e8c36807300e4106817c86bb081c0698479058a0174383420d9992003c0b18b8482fb00e40198ce9188e05f491a8cf31966033c0e28c81058a017403a86570c9e1a84351862d0b6233c41ae859523c213fc3ad8bc90b9e083433c864286bb33cc65986570c9e1a84351862d0b6233c430c876082fb33246598c47019e3204162805d001e2e140be849704de318c10382e50c2a44ac05986130b22093c39d878b0ea20b8c14c829b242d0b9624b860e8527125c30a860e82fb311c0e280751966033c02e82c519de120c05487030f0a1e0427e85ed0a6601ae33b86c88073003c01c85fd00d600cc35086a3007218c493d81cf00ea1964327817d06ba0a4c19f83fb05ca270c63f8cd708620174069861b05fa1bf43c58779215d0b968b88a1b070e2712149c039001e0a4c0b18b74852700cc035803905261a84351863103be05f41ae83ab0cae193c2d891c723aa0b921d5c6570c9e16c45eb8a9686bb0d74658435b86f20d6a1d4c35f075105f60be8ce2870b02a430d911886bb1a843518631001e191c32b864f16fa31f465d826f18be16c42c48cc30b2a185c5148b4f0ec20d743608579065313fc3214327801e2de45c9835f0ba643da149c06b0dca00e40358033052649343628c8d0cae193c35086a30c5a16c469b86190b2a2a5c172c37914510a4e0078b9d07f234e20bec00f02c62e7209ac29b121100e6035803324f6073c03a86590c9e05f40598039190e32dc68f8c4d00ba0e5c06791a71a3207a41a38c0f24620cb44cf835f0bfe17c465191a305c900e60be80b30d4200cc03586590c9e1a8c09a81e9068e00e41498329187e31645fe832d064e270c1bc862d0be226c2194c2990cb2193c1a389bb09fe49ec0e78075070a0e5c0679231086a11442e783ab18020ca41934451992a0eae02e911c870b1964327834718fa331c932832713860de42f8927313610c9e4dd84ff064e48c201cc6590c9e0d1c93d81b3070a30fc6208c5917fa0cb401c4385937613fc0e78075072e033c918843512ba016c05487030f0a1d741c285d30b9e31ec19691e9133e19dc8cb4385839e3254657832d070906ce4379253248104d6019800f026a06cc27d8b7c87171a7c5088a1909fa174c69c417d806601ac93d81cf00ea1a7c0be8c87196e31341cb80cf0716469c68c854308ee0eaa1c5ccb7189a0e5c68f86a10d46328c1af8a19051317c43188a1a82fb00cc035927b039e01d40be838b03660a2461f8c5900ba49a403f8293189e0a640698a26864f173c433899e851349ec34f8397064e150c64a86570c9e1a8435184930c6232242dc8288864f033c1cb81cf00ea0c9c24283ab80ba01fc149829922390c9e1cb81cf00ea1a7c2a1805d00fe33f41498299222906ce019806b0756114419381b319190c9e34f83970baa0c9c54185f123122a12193c0cf036613fc242805d039e01d419345d5819e017493d81cf00ea34e493f84fd01520fec6248701064a1e2439f826f049a081c63c445198b21b14629438ba4f6073c03a800f0d3e2df463e876f198e06cc65f838b0a850e6602e824e87170174621807f09260a5c65d8cb5040a03448ae421580fe1a9c3519161052506ce32c864f036505f6350803300d6) (ReplayFast.packedGroup 6 0x1b5c00940ef80ba03ba200c52721bd0ffe331869c87fb198c85840a180f6028204ec07b01390fee3328588863f19a418f43218cd20c821fcc08108950eae040844e84bb019412e429780fe0a5a148c07f05210a5603f82948753199c267438b8d3e143a1b0c69f0a210d7634f851286b71a7c286414580c6051204dc07b0135026603d8098813f01ec04f43478cca161a197c6650b1d0c9e332858a864719942c6431d8cce134a18dc66709990bf633384d085cf19a418e42e18cd20c8a157c66906350a26331869684a3198c34d424f8cc61a620c8c07d0321063e03e818e832b01f40ca421d8d3e145210ac06707f9084e03383fe807710ac01d42118d021a52106c3b5217507ce0329090801f003c5c741db801e2df20dcc00f170906de06591f883671b4c31a41ad83721aec0db419786d6064e2f482b88307060c0ce819b1c5d060e72b819f1d5505de16380cf072e0b8206dc077039e0d7c06d817e82ab17a4235413580ce100206dc0db051d03c62a581df0a81036e3a6872281533dc41968ed8807700cc1c780330cb2193c01d91ac808f1d7c3bb403ba3ba00ce0d98cd3006606cc6644033808e00cc0ec914f034e45b403c81750cb2193c89081b30682064c01d820d137610d421880a924a20944603805b03a6036c1318bad18c22f845da8041018a05da06dc03b036632c2054c03302ea1964327912103660d040c9804703b245b435286a301e211c409a404783663324019803b036605f403c81750cb2193c8908341032626ec21a804724a2098c12880a904a232c462281d300b6033c1cb917d223902a603c912117fa3014109839703b5011e01981750cb2193c89081b30682064c01d89bb086a01e403e80db01e249ec0aa80470306070c0cb8cb1035a31148af80cf072e4474054899f0e020a0c3c48bdb0e2a03b20d6c0330d4a1a8c0d68470832f44845fe8c05019e24520c1d12102ea064c93d80f101b626ec21a807d0d3e065c0718c0703a604e48c38182836700ec0199121001e06cc5c78ce9196e303c134826f24f6016c6438c6d065a081c12687430f061bec0f981d922da453c5df819900e60314150803f011507ce019803b0366003c5c78269190e09bc636820719d249ec8908c0f00b60cb4126873b0f161d4432c864f068e32dc0ba8193189a033c1cb899f05c20a0c14c9233194506ce0d9826904de058c89080db00f205d4023870b1902311c6598cf118c6071c16280cf040e07cc88380bb03ca33bc933875b0b2216543098cf283e7081c162807902ea064c07180f317ca01040f9875b049e10cc14941f380f216542cb8cf319ce12541ae8cea808f448406d86590c9e0d1c0d9807902ea064c93d89bb086a10dc218821303a60a2405781f3188630fc61e832d233e49dc3a187830e0a1b8c05480c5252e039402341f383a649ec89080db042206b410e80cf072e02a488e86fd05321e2c8de8729033207ca108c211042a0abc1cb8bad22390abe5d98c5f192e0a7c01f81768513448406d927b042601f434f819701c603cc1448c3f187a2f4c196820700820934149c01316221d0a144c69f00fa065c079914f0332074c93d912101b60874067839722a5087606d8c7d17be317c9328207228203b2109d12117fa30145ff81c9019e0e5c88e8299053648cc60141b3801e2e145be820d058e06ca106c07903b2453c0d3819922da44840078b7d16d248045b18b65058e016c0e9803d041a022c37a878d0dfe0bf45c9420d801e0a6414e923316f1076e928805f1076303401c895c836701e4890800f16fa479c5b48b6d00b6074c1cb81b303ca2e5424191508367003c8908b6900b601e434f914f033207cc39787850e0602a423b84830a862e520c1c07906c202a465d80cf189d03b607281388077003c01d826504ce2e02023c041002500ee019912100fa003c34f86590c9e0d1c02381d9032e00ac14b803b065e01f434f81d9032e00ac14b80df22da05d40c9912101da03c40c186a50d4611c40d940ed84e203b20c1c69f00fa065c071801f02ea064c89086a50d4602f42388477092e125459981351946303c68b8bbf1a32341403b8764826b04d44dd40f181e2301a0bec00f170103b64dd800f0d4a1a8c5ba8b8f16d20cb4218847101d9011e007832f006605d489086590c9e0d1c0c9804704e2060c92e86a50d4611c40be415582aa26ea0c1c033008e09c40c141b399a626ec4ae843101da0cb463d85d31929060e01991210cb2193c1a3803b19a626ec89080db02ea064c35286a300f210d42188c99180e074c07880ed08e206b463f91250e861e0c3828719015204e40728bd301a22fba0bec9bb19a605562188c0701e203b209ac43101d903c61968c7e81db0d6c4da40db80b60174600404782ea064c890807d001e2dd45c78b6d16d20b440e4832d008e2e742e98b79052e00ac88381e501d9011e03c805d001e2e4c109847901521c043c4873f008e0954102820b052e2de2023c00f0b22184c24a8b990b2e2e2a019c00f0066011c5b58269185102fe17a8642808f00cc00780bf008e00cc92886a70d421a8c06d80f106be04d413482630572334c0aa8635243a05f435086a30c6a077c3278657238e16bc6718cd7043a28a20beccc310de331c65d861714c105561af869f1962336c27e89090536318209ac0f106be)))) (q (q (ReplayFast.packedGroup 6 0x43aa319c2c50b3516262e9881e8a1302c430940e781ce067c0c0417f8a124412000c35f053a16240bf8001001a18ca2c4c72521fa1d3c37c85890006022a0c2c4fd030918ce1618912827b0734075813c8c5f016c0ea87468c0b0ef4330425585960952288c2ad0521134631786ab0c650b762ce80790ba6082c2cd83990a221d1416e84d10c092f8624883bd07f12f7e21585d697b705e42814bd9811206925ebc4ad07bd2f4e341834f049d2f3e31e8580979b0f245e5c5610af92f262918556978b0d2c4844bbf8cda1a3225cc63d097216025dec569068d2ede2df8bb58abe15f25d9c3fb068e01543f24bb18be244c25d7c031212e045c1d44bad809e0282120c07b00fe179c12082be975308dc1704ba58bf6207a5d0c283114d2e7e11482a2973b0a847334b99893a187a5cac08100fa14741b04b938d020a225c7c52d10f12e2e05a80b3010201f4329854104392e1627a824e96c714845b14b8185f62df61c389ca96f30e1c4794b75879612ea5b8c5df0d792db6294847096d717b43644b69870e1b225b2cea31d2606747134b638bc22a12521ca3713da0d7c5214b338ce61a3a594c239056d2c46179830e955708a49074a4380f601f452189ec95370a7c14d8e6e952f396c14e8f4c950b020403d8470950715842bf4a3780fe28dc541819d033e3a82541ca3700f601fc711819b1c992a060598081072a00ca534c65d0641298621885d694ab020403e851914a9296e14184311f5e3b541968f6094ab12ac1ae4a4394860cb47468ecd034238ea513c36b144d290e03d807d1dd63a3c0d08e3c947b178c15e4a3780f601fc03e8e3f1dda06847484a2986ea1fa2510c2fb1441289e11b82be93db01ec03e89e193da2784752819f1ca127b64f68ef0944305e41b24a1b8be23c6250cc07b00fa148c0ff81bc942314ac1bc90f0940f009405981449403129425e49ed9d2a068472149e18336067471449d3833e39624e8c04f013927362fd910893970a0c1b1421f843e088433049c580ba081c21949c39e76067478941d785a2075c8d849bb824a0b8206fc0df03be02f24dac495042526c62b08580935f115c22a8e2a934f0b6c1cd49a5853649222d3c61b0ba6169a4d0c03508ae0232489c29d011648b4924472f8b560972147c1cd01d605fa0bdc03f1225001e24285d3059e031c22b808d0de647fc269843b087a001c008872f02f60a3a4cfc51d037d257621a86ec83bb016c0ee491984120a7c92449158d0a1982489c4570542023c8c782e2921b078407a8144903b123440e490985fe0db417349058112118a481c6370d8d23ce14185f11f6d23c629480970381232627a83fe918f157c2bf48c389ea148c2aa48bf86aa0b9a45ec3571177048417348b5846e0aba459c51f0d7922c6079818e90fb17c4364486f8cb60d1a433c3c1098120ee24b8610903b0ed409a481b8d9e1af2407c229054d201e31f858087cb177c31a43db87b600741f24803809e11943f2c3af07b91e3686b865107f51e2e32e83228f1312ac17e436786f20d9a3c3c09708e91e1611e831e8f0719b43a147818da61af23bfc6d30ab51de629586c68eef0bcc1bf83328edf196c1fd834700aa0ec41ee476d85fe0c7a3b2c3d306451d8627484bc8ebf15b4018475d8d721abc315475b8cda1a423a8c4bd0c721a423a6c56d0ad600c23a4c6710d211d0e27286908e8304bc190473f82460ea239dc10b03451ce617a83688e6f01743b491af22661cd68d8800907311cbe03c848509f51c8e35c86bb08d51c8628d835c8e3f013c04d471d889a4ac41d790ac8e33148c0e04717808a026a38ac1e101ea063a388c5e908e51566058860e8aa7156435685528e1b03ec0c742198cc20864018856b048d1c2e1a681448e0f074c19681388d2b063c8a680fd06b5169e14d82090d2916862d085a70cc11c1629386bc8e070ee41db86608e0301dc16691588dff0db415746fd8a4211aa077c32d01ca03bc89f8138815302a47f146fb8bfa0f7237ac65105111bc617f82ae8daf030436b46ef83d642d2373c05507b91b960fa808d23b21caa371c5fd07c11b8624981348dbf124c10944ff89fe1bda36ed1fd03e91b6e1d686d9892642fa36bc0351a211b0609d90bd087d1a8e17a83628d3b0eb485f469b875a0f7234cc2fb06c91a5e16285950c32431c1cc42bb892a0eb409a42b785761ae415b4695858645e414546478116182637b91fb1a2117fe1d683e08bfb0ecc1d886608bab0bcc18645cf8d9e42aa1a2c4a5078a12ea19ec33d0caa0d122cdc05d0eb5163e02e8bc88b1b030c8e2458b838e45ea06dc2cd01b5162603b924a8b0f120c8ce4533a11e2a3a076c1c701d914560e392388a27071c8ca451185964732287c425218105fe03a817e849b0174126408f80e6023a145c0770515060603a8180830b01d40c2408b80e6022a21dc07908750fd602f83f484ab017412a425380ba094a09ec05b027904ee02d813a8273016c09c443980f210e221ec07908790236039808c812301cc048428f80ee0a3a146c077051910de3c484368a1b1e2439b44ff8f121c3227dc78b120510ce3c5843289a71e2c3b644d18ebe1e1a267c75f0efd13363c1873888a31e1439744358f1a10d2227c78d0e69004e373801288971b8c009443f8dc2004a21bc6dd002510d636d80128867) (q (ReplayFast.packedGroup 6 0x59c0308d95038e01946d785b7016e00842788549183e1af415a834d052a0e346e180ef1bcd144e0e380611c0e120403c80651b5e039402b80cf058a1d64192832d17fe379a087c0b900460fe420980ad014a2fe40b3803b01ca007c032806100ae114c23285150a2614ec6d78d95038e06840618c49014f1bdc8ec918b021e04ec05383e918cd14ee01d803d014a104c5fc8167018e2fb40e386e48a27029400f80610a25145603080730a2735442068d5483bb071c06781dc87d702dc1c88032821f1c4c0879256862f039427d8709181906de3968729231613ec087c3ed027502b662080a5803e00ec01b841317f2059c05683eb019202940878d11081e10240328f81006e039405c80b70dd61bb48bb84d32272309428a86dd1f1e0fa41f6845308ca14ec7c484f90871043e08780c9082a103c204803701ca015c82e8f5b1a22081c37586ed0e1e45dc232851520f60fa403c8434821f015c087840f082a09ac7ed410f838e032407281b7058a1bac8fd9177229214541f783ed0e6902962078415014a3a2c20a840f00ca3e4411280c9006e043a052c0c9082a103c01b80e500ca015c18b8f91014a3d6a18bc0c9081e02e405b8e5d062e1bac8bb8c250a823a22087cd11034200dc07280570dd61bb48bb913901da043c195830c814b01cc05243eb881e10547a140a5840e029418b83e912b90296103807301820c5c37591772292271409d83eb014a0e62056c4f10812103c20a81670a263f6c82e840f082a02b403280151f223d0c627819903423a2c401809904d641ec1568f5b00f212042c58fc08a27032c20a840f006e059c07280651a221bac8bb8f911e861c1c289903f064a2ffa25ac4b50cc131ae0d0819b1c95319e01e807301ca071c62380c30dee1bcc8c5843709f6092c09c470f815a008c00a83df013a1b742ba82990e1e1336266822e98bb008c00a846718b930be810900d0ba63ea2612c1d509ba04ea00fcc2500ce308c00f8c2f18491b760568023002a026c1ee81990db9007e0b3801e81170a840454c6383aa04e2630c2db073d3086610841b084241b262fc26b07f531662108cf498af12dc1ee401f984a007c0338f3d00ce109c79f46dd896e044200fcc57184a109c00f803b019200dc36e806700c63b9262bc01f184a00ec0318067189e3b8a00fc03b016e019c00f81990336315c0c78f1e98af00ec0cc8c25084e316462b4c5d898e0f7262dc51b08e1316600f80b7031d315e0cd80671e41162e165858a8dbb071c36e4c53838e07d2627c037038e032436e4c4d816e007c0d8818e988f06846234c4b80ee082c21a4c49807a311e061808c988b06a40b64c2580c2019c6fe8c250a1e37fa614c023002a147c6144c25807601840338dd302ce01840338dfd1b2603440318d6f038e31148c5872d184a07d2622c06100ce018c6b780e500ca36ac05b805701da1c1c19283931bc5309605b806700c2007c0cc819b18491b960d086e489ff00f406184fe9887196c17e47378a4a0f4c008c86f05f9002e2cb82c5019e1cdc1fa800b002218ca620c06700c2310c6208dee988730446fc84031c2131066fe84191c0530462068c108dbb1b746884c3f8542023a610cc21209d30f62ef8bbc986b059c0e046e98dd2127a618c283209130ae2fb859e984f17dc1bf91088d27172c34948758d2621d25fcc06118562fe46138dd697f330ac2078bf8985701840338dd31847308c7ff441380ce0184615850f082630bc6fe44138822104c7084c2b985630d46174c2b80ce01848648e14807730ac01d8c309873082c2cd4c3784520c4261ac415081e4202619c2cb239130c66168c2f80ce3052616c40f082a104c8404c2b8076019c03090c91c06019c03090c91c2a019c03090c908163842614c52107b930960c78d8698370a8488d4bf38bc61af22dbc023002a199c33283e080772fcc6128c1b0b6e01840b08ddc801f00ec00745b780c210342db4c1b984a306c5f94c2597e6019c0b08c251ffe309e20a9014984b019c2078c23884e4012610c42720a5307e011801507c217941ee4c1b80ce01840b08dd2983318ec1874c15982a10942139072982b41a4214906c97e7019c0308bf31aba3b0c2138ec497e72fcc20784151d952fce0308bf31abd30462038df2981f15a41fd47478cd21d1a2dbc1611bad163603a858c8b6716dc32885b2981b044425b84f6981700dc68844ff834213fa604cc091dea067c72a4c098342066c7234c078cda1b1a3c3c5e90f0d301610386329807129425d4c01826605aa5ffc0b707252ff65fe8d5b1a7e06746ac4bfd97fa35140cf8d7a97fb06840cd8d4297f708a42c144ff811a13fc0884bf980ce01846e9840d1bb92fce03380611ac610346ae4bef80ce018c0308d79081a35ba5f6c06700c236642068d9297d7177c1a34be5881e103470b486d8bce1af241bc60f0b6d1be61ac86f90ff2018c03380652032400c76f8f7709ae0944340886d0b2e407a3fcc0b9016e150237cc35909e613944898beb106e1be43fc483797d6244c05b80b90a822f941c98fe9106e0fbc432483786fe20da5f5c0b900ce019434082890b6e1b3c3074be580ce400a489c0b700ca018c478c39106791fbe1bf90da8fd70dbc478478b81ca07723a3c36d21491d163c582ae8df31fbc37c87ea8e4b15a42da46f98946) (ReplayFast.packedGroup 6 0x19c469b4cfd8d0a33f228ac52d0a293a3e0ba85049d1b16d42d88e8b892a42fa035c5f100d53a262f283d3177939762f885d70c6e1b22695c2db1a55396e2e68bbe9cb30b6c3114e578ad20c9a3b5c3ef0ed539561e985e51c5139461d783aa8a0312a42804e4d8b9a172c5a94e4b87a6391e2f283469c871adc3154e3d845226c22b8c6850ae21982025c04b01b2026271dc52d1629152629385488b73196c32985b89c5315b41a34011824600422dcc25b0b7137fe35786309b9b108c20e8411209d370e2758b0c9b6b15b411983fa9b5f30643484d998ada08d41fd4d95841a16ca6c9c5df183d33ae2ef8cea9af71b3c2894d798bbe307c1d54d6f89522b6a6b1c4a51617128c5854c6780ba319a5e4c1ff1791357e2bb8642900f201c1864d5d879212ea6adc05507c135662968b0c9aab067c2304d51879612fa6a2c6450c9216ba69ec5210aa134e632a865d0b5d34de27586909a6b0bb431a4d2f8ac617ec6164d2b873e34ac154475f865e0fec1eb875e9a5706841884d278d0a0d0a68fc569198f1a146634d1d81ca077268cc2291389345e3678d029a2b2c444f84d0d83de0e7a4abd09912ad342627690989a0b0bb405e4cff8d0a33fa681c68319ff0d3c1444cfd84b22a5267cc04d014133de2f68c848c0b0eec3024cf3981e16cc12f84d0997f4404188830f0af632fa678c5630bf6175a677c4910eb933ae367862a99d32dac3154ce7892202f2671c4a1097d337e04482a699b702242304cd385e632d2668c39b06fe275a664c2e9057119be3378690998f09642da4ca985d232a2661c3cb0f9b042c3e64cbf8c8212fa65dc4e50ff132de1de8572996b08941864cb384fa079c1604cb19d3e3abc0ce8e388f9b1f3425f4caf82161d425bac4a316e912361da848d07f132b62488612995308e415c4ca789462c12652c34d04e914062968500994719dc29686ca99431a0c8714c9b8922134264cc4f30751325e278831a992b13c42aa4c9182020a021b1c37906c532360f7839c991319041864c8785d20b02642c67906fe1b22640c1f9017931fe2518b0898fb05e439c4c7582160a0260fc3bd18e908861108c1e95b313ac56c4c7b8b82440263cc4e7164106460f080f5032131d61d7834698e315a46274c6d8abe16ec2be4c6b8216317625284be989b313457e4c4f8d0216ba626c5f715ed312e2f885fb15f1092e1748630845f08bc1254c498a5a2c3a623c5a909a131062968fe89037198c40d4c3f8da6155a3b0c4a30ec130b61f7859e98570f248694c2989ca093a60fc21707f5305627487489823042c5884c0d821612f25ffc24306452fe631f830e97e718f425d4bef91f2042c5804bed8bee44225e2c22506212a5e085830e93a7171459e49c582160c424aec3790739230e11c832e917b0f244d848bb8b922f32449c10b098121d60ec820290cb0ba431a47f9897a1f36320830e85bb0b0c16e4001858e00023c3c1e902891c060e78700803f033c00f40238186008a3b5c67518551cf654d8a968e6b0f1c5db41d780ba075a077c1d301dd1ca601f8c3e8e3701746254717882a30420c2c1d103091c3e0ff88c28e13178431a458780be161a37cc36d1175022e06c808a8dcb14a43c346dd86da22f2361c5bb118d03b602d80ec8d1b1a7c0ca802d229a02ec95881e3006505fe0f2817e84830dac120464782422f122dbc44d07f212ac1d782fc8b1701d403b87388a93048c17e453b86b242aa28ac6770d8d144e1ac82888a1f19742da425584160952286c051026512de1e589b0882731ac4e98ef887d7147c1d443578a5a1b0a195c5c90b8617345a84317881e308215ac5690b5d08be11790c8849708bc708850f1c2908be6168c14820f2bec1e58ac8806b00d4083417f81fa05fa107c20705a209320f3c0d50e2d06de255838a821f079445841098ae200c2083c0c10c8d02b610f8296814f0d5c14440a58a460dbc3698bf28147079c1c9408b855a018e027809880c30bcc321401f8342022a009c06300c2004c00f8bef1ae5015e37b850d045d007e00f801300c6103c20a8ee68077149417e4023807a1b92010c73d0731004e00f803b17f2104c05280ad021e0084206806500c236d401d801f17f2104c05280ad021e00840b38bed015a008c00a8413014e13c41ee803b003e2fe4052810f0042307c614847109ea10341f585b709ca018443a83ef09ba137c26d80130146015c03c80751c1236242a48c4d0d79015e06881c708f6039402b8759065618cc1078642814700ec00f8bf908260294056810f004203440e3840d08f6039402b80a300f206dc3ac81f7065a0e6a051c0611c15004e00f803b01ca104c2728bf9014a02b40878021081a029c27a8023002a13c41ee887507d203440e3805701460b1416982b50e361cc407681f50496004c084810706a61f3215ac01f01a2114c206847b099e188424f40a7803e219426e84df003e00ec5fc8413014a02b40878021081a139437c868d112500860b380e500ca018402b8023002a0084039803d1c0e36bc6ca8481074e071c0d080c3014e114c1ee84b709e213cc08883170e1245dc219824b01d9029e01e807301ca071c06180a7188d00860b380e500ca01847038daf1b2a354424083a7038e144c6e6802102761c6c3b583f50b2e3842010c06107d6137470787f918ba))) (q (ReplayFast.packedGroup 6 0x1bec12e804900a609e476286e117c218a430991a7017644ec08f46e1a39218ac35781c102ce08bc40e86e12275474e8a2839aa3931d748ad411fa20a047c0b3814d1d991a962ef86ad0c6a1a947a8c23f04da3d428a9c6850b693d461ee83ad09ee08ba352c2ed13a247242ef86a50cca0fec32e86510ada1bec14a8049033239de27b834d1d8a39dc8a98fa7053e3d428e4c5df0d5a18d42ef91c907ba15ac1fd91d1844a46568e6875b232a26228e6ced50baa27da8e4c2ed13a2177c1c7851d0d5a433c0cc801b047e012414a8c0f04ba469c13c91cd0c2602ec88291c9023d4736356919ca393059c0a68ec51d9b0e24617c75b2325038603780e093ef3b344fb49ef985e27ba8e3c52702463a828e2c65d0ca245aa679c5df0c5233ca8d3c62b092e184a89ec6d303fe1e0438c81bd227a1a7c08991a7017611362268032a38715b47a340b7a20a02dc01851c1852e0afa8dec12303fe13c42aa81ad02fe0ea28ddc9cb164146e617882e6835f014c0d783dd07620d72536c4ed14d9076e90a81daa36f0a6c1cd51b587a212b417e51b385361a8a7a3c5df07f52e767cc8b9d1e8d3f467d38fd1053a39da8d6cfdf1fee1b147fd51ab8a12134239ec73d1f3639a41508f48a34702048d14c9b9b26326c958436586f20d9289ac18b226944f635e924703793f162a083609f2b364c1fc4f298a1218b2774c055068d047e00c811f2279085e10b82948713410c7748f951e520e247e251a985060a8a8d3c1e3220946961418738a3470ebc018519f89da28b22c6c4570b1946762ef862a93df291c1c389eea337039409d5173a2e623fa8ccc989241e29428cbd2b300654656186920f05e626ca8c9ce3b165930be8a28e3b185e2a728c8c65b06b9442e057910a868b29ac543834514f1449633b91248eef19e43bb517f85060a9a7eed17f122d3d167a29043072e3f726b7c51d1add46367f390190d8a40726b7c4b30316462479d835c961735bc58551898a3a44ec1c583f90316086a8c3cd6f16162b8a8c2ca35241e25ca8c1c6851f52198224cd145093146061d6916ca2ff271c50e8b81153945f63c3816aa2f712ac89d517994f20de451a5175868603e4330517392c60a0c4cd5075a0ea2f948415171881a109c6e9516f87f61974157432187f619742b5856d0642046608c8030a2db0c0418180309f530c147d448f18c2602ec10d814111e13f1e29c84ab22d93ea618380309e233ea47bb8edf1e220e247f44f2b9f8e41141af8f2aa2db14e428e835d0312150424b84d0a2cf1b1c366867514be0de454c4499943a0e1c4e341f9806207e48b38498a2d746b419f41f9806202f40fc81870375459e29c916583160d728b0ca630bf6297a110c5df04420a5a8afc187022607e40d65159a2b21b228aec527212e00c408d83a88f03148c3c0515b838206fc0fc9104a2b332141bc89a8a2ab025c5b651539bb200d473b515182420b828a7c65f067d45361bc9154a28f07fc2a951438cea281256ecc8522861b22568cad10a5a2b727f1cfe309fa3c224dbca0d070e26da8a2c37f22870de44d949e98cda27a261ac527186a0ea2640c1fd190145060de815b037d1c462948710a27b44140d6513b8a3a0d6a89cc37917d944d6259838aa25f08e415f404d809a0272859d0b30e3a110485c512d89d625da56bc4ed09d62b5a536c4eb14d92b3e27684eb159d2656291911e8b7b16f42e38994a257186c37451258cea2c7a891c25706854486329873ea23f07fc2ad511d875a085288cc5bf16b9445e137816c98ff129463f5115a18a0aba616c5ef1859444e4a88229133943062f890c0a2232c845ba8aca93d319dc33c89e8a21f17c428a510d8b924302885c0b10a85441e4d88afe9adf12946b751038b7617bc86050ff844a2a0a87dc5630bb143de30e911aa1d7196c2568e8c821315bc08450e3845215fa86fc3cd05f9432e2678730a1930d3413c50c784524296188830d020218fc85282fca18b08c411d803093cb1d244f250c19506188414d908ea17717b42ec50b58a561b2a858c175037542be2948c889207240c2ec4cff8d9e33fa854c35904a142961e08580a127048c64c50918ac2190a644c5e11035306660c86ca8a073224281508f8ac21762827c4910c0a4ac2806c5bf118d10be17984a9085d3f6e38181349f830f2c5e54faf86a61be27c8c48f08993e3e11e83269f1304ac12283209f031aac2894f618be232127adc65505113d362f78f4385b6188279fc52d1625117e215845e9e7b17c43634f3b891e0fe2790c3c521a5256684c89589e3f177c6074f198bda14ac6034f138bbe0cba77cc3c51dcd3bd60dd81bf01ae0272778c5f10c3d3bb600d802f07b93bae02482769dcf1a4431c84ba922b199448a4ee58862117248ac56912293b8e762875a9db308fc19742dda016407424282dc939b2bfc4e68afa9dab2624276896e9d9b13b44eb4ec59d9a13b47624ecd95a213ac5764ecba17e16ca762c4e716290b7680c901d1dba40047ba8fd11f4e402c0ea82dc8803149c091840113a206fa761c5630bde1762757c60f0b5d3aae2e689989d4b02c44e84ea38d560fea750c07d00f606fa088c111227607d274fc3d3075e0fe274ac26105113a4e02d91929d230d641fe4e79a01a3fdc22c8e789a6f1a1412c85690b6133c62188cf08ce3) (q (ReplayFast.packedGroup 6 0x14e410a81f909ee1d6c8c98f451fb903860c3800f079e199464d90cd2172413c1c884f7231a09c411740b78bbe0fec070822501de02da0d5c311029b13043e740ef844a1d6c76a920f233d038e8c98fdd228a410a070c00f0442177c6da83cf00620fec14a80ef01c612cc0c587211006110c07040e38d5e038c2298199029a13dc762853903560b747d3901920163c3c24181d109fa06043938047087210f41d385d320023a2c80e42dd84d618d20d5c11301ea06ac585414d99de4ac2077c00f0442177c6da83cf0062044c29480ef0966062c3908803037d03be00782210bbe36d41e7803102260fec14a852909ee3b1429c8baf01de0d340a089d102e20854131826d11e20b72077c5390226038c2948199071e2db40dd80ef029a052c6ec8fe71f4e40648058f0f2022016406684830e0103be1c78c4502e23f9c7d38edd1d6a098c0778f74988b0e3c29c82611d992ece329865501fd2db608980f5176605bc0d48b6c976709bc6228b6c975f044c4018c9b037e09b413580f502e108862ef83d71db1038604091a322be02f464082ed01c1003e2ef800f06de088465449ef8ad2274634282591d19245606a809c8dc315ac1e88346843305940e041f985da07e2000c0c5000102e619783fb0ad60f72007c5df017206cc00740b78fc2483c413400f8bbe08640078c3d07a216a405c8db5016e1b843c0c01322b91b8635291c6816f003c10c8c3d07a216a405c85df1b6a130c37086071f2a02dc7e39188816f086437086071f2a17b461e800f0992130c27285df01720f442d48db50d4a15a42938665238e3bd49128033016e03ec33089150cd61a448ac8a8e8dc302e426842198172177c0d980b90bbe36d410c86a58d5e18d210cc6650bbe003c29380b9238e004c31a86a10b52425c352832f068e0bf432e865102360862352c00f238e004c2d483d122ba02e400783d10cca177c29386350d4216a45d984e5098613240e08165186a09ec13e8065044a16146c9866b0d4916a62ef83d91db102e600785df017230f4607856907a2097c2d4852722423a322d4c6e10d5e02e41768c3d13a2003c29391bd017230f400784c909861b842ef8c0f04d6097c136823305da27441ec83d10ad244dc0cc8e8d0caa1a141c780130b5206ac0a780ff043600c40788a551e222e3c4344779a44a0cf2370c5df0172303c136826b02fa097c1198c3d001e0f641e88569226e149c3328781238e1af43148cf30b623b2c6ca8067092619ac342915d22f61394348838f232627bc7f440b985da177c370877913a2003c2938e2901711de6197834704be09ac8e240b98dc244dc00780b90eba048c3bc40b987b20f442ef80b5017202ec7d48391175e0f441ec821b069a0504489475d8c261d72489c33d04be0fec32e865106811de61ec83d1226e0bb48e3834d042a244c7d48779175f15b4119825704451de629383d913a207048e383d10bbe19945d78031212e05946b7817d1af21af40fcc62903f11b86176800f0a4e1de411f809d0dc238a636991bc985f171441c46e1801e149c2ef8011001e0f443bc801304d609b4119823f02461b84272915d140e05c2370c00f07a208543bc826b04da30bc26186e0985f177c332800f0ef208fc119826d04d605f400983d10b0a1a1c6c986af234e097c1c79137033219848c4830901f603dc6178f109b27471c2008031212e43623bcc2ed001e149c2ef832f07f6274432d856d04ba048c3bc83a90d5e13948de85df07f615b412e865b05da0cbc4e8800f07b20f443bc86af234e46243ad9193224a2a3c8a286ca8ef3149c09183a9186a07040b28278801f177c3bc81b31d8a003a5d9d1ab0139003e2ef800f0ef218d4332876f1c523b6419783470ad62ecc32b86510cba0a541a689131b26044c018807b1fa1364e1a689130d5e1ab477a8ea1043205040c3839106812ece11281b323292c2e88b816e8ef3177c007832f04d6097c1a386510cba45ac2ef800f1db20bb404e832f04d609b41a3856b044a38a461e91950da61de4089821b132b184c315477983fe16a60d68345921a05aa08fc0b30a81003e08f85df001e06ca0d7c66d224900562d48660801f047c00784e50ef1003e08f82ed13a200540078523219e0f042ef834d122626541ee80290ad6364c1fd822504da0d140d78b0a868b07fc1a2499583fe005c0248053068b05ac0d681431cee441200ac5230bbe199489e400f823e433c2ef876f0cca005411f8585046609b412f83dd17660c2400783ad068a19823bcc6d313290d1633585230d0e16cc2f681ff0ef230fa00ac2ed13a20b5c08f85df0cca0fec32b865d0ca21bec00b80150092014c0ff81ad121a05b473b84e50eb6474c1a24e778a46062405e8535187d2c2e3ad9185161612ea08fc11f1ea239dc8d5811f1cee27448cc8233052e0d347628fd189ee3f443ad8942a333177c31a86a10cca0fec32e86510df601241a6827c9cef047c17689d1226e39da7a8c5df181e15a412c9153047e1a6a73bcf510bbe066433283fb0cae197432886fb009239da08fc11f23a219942ef8c0f07f6195c32e86510ada1bec024825d04ed047e08f8225047e09b413591cd07ba0eb427b86e1a036400420a8dd88d4b1a448cc411f8d4a44dc17689d1071e433c2ef876f0332199460783fb0cae1974328856b0ada) (ReplayFast.packedGroup 6 0x826dcc07d06be35f46b2832d0fee17243ff481180fe01f46bf8d671b8a161c40881849b371efc4528283104135266a48d9b054236e26bcd0191af237ec453501d816a02cc2a14e0586be378a6fdc07f1b7e02046fd85d31c0a227405a88950c1e2d8c428904f078e37ba6bcc07d1b0e01fc6df80811bf602d4059868106b235e280cd01920ca0d6480e50658b7e2272827c029002e21441f1843114aa221280ec07d1b0e01fc6df80811bf602d4059901d1af30a2435686d10d9e183c2a083611c0a35e42e98880a03b02d401386830c2609746d5ce050b2a36aa80cc8a306b2374a805c0b50c1e08443094fdd80fe36fc0408dfb1c0a174c4538c71113d1d7e2f2875e9fa31abc35c8864994b09641748ca4988708dc47847598a4a0f4c621875899e700b4258872119e60d6a5d8c47108562ec25ffc5e707b22ffa7e3c2bf1f4f036404d4f958ada08d43ac4f8d86d608dc15c410385f2040c1874f8b9c8615427c2cb971f0a3492647c40f0836323a7c4c6a90d6218d2647cc8f1a1d3e162078d0e8b7b16f44c585c1131d3e0e06680cb1971347631f830c991f340402a8eee96d32da47c1806d1f0a3bbc333866507c20ebc66e827102c609a40a88d0f1a36330462a8c8f182e01e424082c51a393e165b48d01082e34927c1cf83084a2da46924f8396d22e5a7b3c46507c53d1633286630cd2264408588ee9e2309741394f0f8cc6199c7624ed58cd2198c3338ed50cca250c1148b429de701242ff4eef8cca199c2ff4edd8cca198c3338af50b922c0276cc225241d2da633186670cd22da44bc8adb0216237433184e50d661aa4333911f1d892da627686650cce172c56940df81be18aa1c2c0d307091c1633c8b6881230b5c04845078cce0dbc38243bb8776141c9584ecd84723ad62f383fa9cc314941e9831a81bf125c06f4c2d8b8630b2002cf851f0e3d9c0028e609d5b0bdc1874e77859e0b2c1618f68837b1adc35c81bc9c2713c418e411181ca071c0884915808a245216ec5e705b9376673b8dd91c253a8e2f2832e9d3b149c17e4e9986921bc273bc1a11c25394e7f085971ed5094e1688252942f194c8a749c1942e0e1c4e04e4f84b209d2722c6d109de435a60ecba71f1641942ce907c974f2e9c7c185931f192e9e2cb859520cd2e8e5d38c1d03422e8a5d3c19f03362e9a720ce41033e066c7294e419c8a06847794e299c5238b2719ce331d3a06747564e299d52067474c4e139c9e066c7204dd9833e3bba6ccc38713c1365644e87c304521f8202bc03f0542015c394475788a21d5a6c9c02907bd35e670084fd1bf533be28f8cee9adf063c64dc019193533ce0f2818e99df13c42ad438585920e1264dc02d07bd321e017802d061217f238dc3af1e75008638d8020923f04a4170491d8d562ef2269c4d312421bd448d891d0d9e172448f491d89a6248437a891b06aa0a2434085bf12391bd61aa823d0eea0abc35c86af0dea0fea3bac6550cba3a8c14444d389a6171448e443d86a610f2269c77509a524268b68031022a0b9a3bac23d1e3e173448f46f3847a15a415785d18d720fea269c5cb123510f62ef823d1b6a14f41fd831f0766014c08a8030852704bc484428d8cb60e2c1ae83bd1e750a2e13f86a283b3092413a40918ac20a4c2bf408f8b3a1654802404783b2063a003c3a70902017c03c81cd0ba2495c02391cb23b210e49248179012100162e982c9090a115c003829d000a000c21d828b0e9e1dd2003c457053a174c16480d3090a001c04786f323fe134c1468179087910fe1d28043087d06de28c81b6988b091c13b413b8ece42f409d4baf869a0cf239fc5270e7d2e162f68c0696db102482e4b0b8cba19441a14293a11e089413f82b8841f081c149820e803f00f400f4711812e1c42478c36d22a122d629390928fe3177c76c476586da3e223acc5e50ec91ca606287288e1f1b4438747278a3a44d2380c5e71b3111be34186d106a22e12236c05b0eb1110e23786b708d90e260e3919a85bb08e460741f986d622d20d8c36b0d79044e02983dc81eb13c41f540118176183a007c5df001e0db411e835322dd003e2ef800f00220dbc04b8239190d004600785290022044c00980f4830f0de436441138bbe1b4c3158c3d195a11aa07ac5df001e14a40088b63044236d41e780310bbe1b4c31a82ed0c5607fc0898c3f216e125c0c3813f1766184c607856904be3a32071c07b010211ca070c07d01020d7205bd08520e210547094011801e14a42ef80b707a6004205bc013001e08842ef8db5016e0d1c32d865d0ad603840d88031043602cc2a08b9481c3177c05b83470ad6197432d8db5001e0884294847500f600c40898ec501c6044c2ef852908ea0cbc07a81a909ee2c2a05bc00f0442177c6da83cf016e196c32e80e10362468c018807d0e4106c62948113226a062c07f835d027e110c2a040e1816e15a42ef8db50332038405980b50722184c29f84f71d8a06c41a6918c836302cc05a853f00fa0a54503825d07122e3c3f887b3101a2e0443840e19d8a0382077c141068503862ef800f016e16141e7875f0226197432d80e101c703fc0a0853909ee0e3c3ad80e281c3177c00780b70b0a0f3c3af85690ca2197432b865b044214a46da866501ea038423881b103521af4077834d244a0d02077c38f0226)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c36787678bbe18b209dc0b50c26009c12e813b1b551d8e05a861311421fec44f85f106fe37b2287c0b518e2183c2ef86cf0a1d02de05b813b113d161e03f807d1b7e38146c3413b8b2e04ea287c5690d0216d474a8c0e89bf137c28785870ec6281c040807f00fa0de43b3876905f619e437a873d04de098c76c828901521f6c34083a305061f4c3ec8f050ac60ca239ec07b00fe1cf23b4c07b00fe1ff41418e691f360a847a4826f1f451d9e28785870ec60de419b87670746435c0b482888ecf020403e901d0f6a0d647f18fe88ec702d403d807f0d561abc36886cf057a183c63883790ec616243db476380fe366c450833b114916261bc807f11e622322c3c5870da220522c3c50f0fc6009c1ac82890d020dfc12e8e531031143e402883d0fce0bec19b8b7d0f5d137e19b84398f86210445388011862209a19bc07b00fe2ca20a5cf690b2e3f62010c02102960cdc44e85bf114610e426bc0b3072910e603f880100f621041bf843904ce098c15b873d0f8510e667b85b287eb19542874337866e1b3c059807b004e01f41ac828921560594340815302be06b41ca825d07ea16fc3d288191b321fea1fac07b00fa06b43fb87a31486205a1d1c08100fa194c5c5835f8a2e0d7219bc33707460d6434083ff06bd0e8e34084f506bd0cde00b807d016600a419b82890d5e02d436880810d5a15041b086ab21522a1403d816502be45041fa83df07450fd642585c9109d0e8e3d080b30726020403d807d13c2413c5c78e78866f05a4854414b8296345c3418d030da20cdc1afc88b112216ec444414b913a052c45585bb11461a1419bc25901cd052e01080b500fe229c4209129104e0de419b834905fe07e43e18283029609644518613067717ec7db414b80f601f419e864702950cde03e807f104e01ec00b8027066e09bc131824704da0cf42f182bd06de052e3d5814b028e278219bc07b00fe0cdc17482b6866f01fc3e18d9505063d2209ec2631739030e22c8850804304f401080b50166020403f8337114620641c8883906f2379468b86110186227a19bc13d004235e42c983370b760cec413884106f2442219dcd1701660e4405a8611107e20841bc8dec866f02d4059889d102e0e4441a83791bda345c308413d804204f46bc428f816a184a09dc0b50c2604ea12ac35f100a05661bf87e28277009c12e80811b5a01fc09d8db70b26227a09ec02704ba02cc1ca80b70ffa227c40f8597070e369a05bca07004e097405a807f0c2602dc061813b0b2e1fec1c388188277368c2e98db6818736f42e98dec816f009c12e80811bca35c46d68ba7065a1fea010c0b3004202dc3428394816f008405980b70186039e05a8836816f02dc01083731af202cc1ca8d1710ee137c26e86ca818709641ca40b79af200a400b80b70186407452a840707c235b2061c021016a02cc040802500fa05142a085430676145c8c89152816f0084040807f00fa02dc6bf8dc11ace371427e80e6816f02dc01080b3004a030c0a28081066e3752061c02101ce02d40598025018610c40a28685066e0cec2d9860f21ca229a073c0b3004a051405a808100fa1a1419b833b0b66454c307865b043a439444240c39af20e9c24080210b2202cc01280c301ce10e43b89205080e0514192833b04aa36a2073c07d080e361427e8df6818735e40108591018613e401085911af202cc0148025002e01f41ef813b0ed244cc073413b874e12042c880b5016600941fa8145066e0cec2d9860f16c62e3c6ed40e7828a0c9419d82551afa13f46d940c3874e12040598029004a005c21c8771240a10440a283e1064a0cec52a82551b6213cc44240b78b2235e4040807b0052005c03e8d651a8235dc6b884fd090e07441d380b708721dc43b991af21fa0fd407384d5080e355c6ba8d6d09920f8205bc0811ae201ec6a084571ae500866bc8021196a281c06180b7081a35ca061d01d14aa00a400b8e18816f32d42c48a0720ca074c2c8805f010201ec038807f00fa04ec7048d531b1a3714240835f059a02dc3b191af22d246c414780c3033e365c0ac8d60816f020470483a7090200a400b83f509ae101c05b8df709e60f8209dc1d30d0216440408029002e01fc03e848709ba04ec6c48dc106be0b3409e83f5074637c41f08e4510d104f6040807f1b8201ec6a7848700be01c43b191af239646c448c80c51b4209ac6e5413b8b2201ec03e85870ec645a409e813b1a860d7c0758184827b161c3b390bd09ba01fc03e8d7f01d604f41c38810827716442c391af090e074c02f807100fa0b3409d91b1018e362a832c591010201f46f28d8320ca35ac09d8de8a0cb1a040148017023e391470cc3e10e2d047e05a811e8277073407584dd0276161a2c4c681016a02cc040807b00fe01f414486ab0d5a1abc36886cf0c1e15042d983611b3e097c15e85891b7a37b46e486191b3516266dd808100fa413c5c78e091b1a38641af8588a09f45344164dbb80fe36ea6cfc0ab00f601fc13e82bf05dd32d6340834f1b710086827834d209e16446bc880110820dfc1a987e105e632d41a9807f1b7a01ec6cf8d95056e0ba44138a0704ca0082827cdfb20331a146dc4dfb900221041bf8dce9b7309642da865d067d0086040807b00fa36e46a68de51b0635ac6d38d9f074e03ac165820b007e) (ReplayFast.packedGroup 6 0x1444185c710f50cee2528d508653001441a85c7107d074600288170b8e20820acc5cb0009052e00287bf0b8e1ee209dc5e10c55039e05a80b3010201f47e240c38cee138205bc07b00fe1aac35782be800b001405a8029217d02a62f490a6800f0ba47e880e6800b02dc00280a9108202cc1c880b7000a0d2417f81f9000e02a43e188a3104e02d403f8379114e184c141833a81530bfc1a486831a06328489483410d5e05248744005800e02dc059802704ba0e340028827100a20641aa81591ca5001605b8007000a01a40548841027620e2054c007004e097405b800500d202cc03e838d029604ec40082fb06ea07441a988010cfa02cc05b838d000e009c12e8a07000a01a4040807d04f209ec0548225047a08dc16b889d0f86157c19488850c86128415485810e42030a09dc0b3071a009c12e80b50156020403f807d06aa09e413d8439046e074417786cf05120e8c2a18613183a04ec7bf84fd053b04f43da414b816602dc1c68007004e0974002806911461fec1aa837504f20a7411b87bb0506227a003c0b7000a01a405a80b3010201f40a583550d02001c144825907261aac35686af0da21b3c2a08d9f0c1e0d8411b84d7103e20f43de85891149135e40a80b3072610e414e82830f6a328c3d9443982b20e1c3f3429d80fe10547d6414b800a01a405b814b00f601fc21c823704820adc44e82e90b9222aa0a5c82706920bfc12c81f904f609e43e182d7044a46a445340b7800a02dc0a58840850f158c0bd42558ac617bc0bdc2830bb1052e00280b70fc201ec03f825502960ba40bd88268297052c0028069002e009c143868504b21c9412390c8850f001405b87c3000a02dc45188a70ac6209c14190bb0b0d09560a58005016e01a405a80ab00fe22ac12a87c305de0b6c14388a3114e18342f784df1f410a1e00b80270d0a09643928c4484ab001405b88ab02960a1c44e85bb1146096434283f504aa0dcc54a4255800a02dc12a8826850f179c11c8337181e135a12ac7e100f601fc1cd920f05ae089415b414b800a02dc420814b115620040598827071a0dd414390ef06ea1f8403e829d04aa3c1a14ec07b00fe0b6c0bd87c2850f001405b88411002209c1ba80b3071a052c45587e100f60a1c14e82db0c3a00d473f429d80f601fc7cd85d51cde2a6c01a428790820dd4877414b800a02dc420814b104e200417487c31742412212ac7e102f2221452a8c1110c1052e00280b70fc2200442080b300f601fc413838d029605ee76c82b682970dd43f087c319a61cf2073c07b00fe28f205bc35902f6052c059807d072602dc40287e7070e3c2205bc17b140e01a40738681016d039e059817b0726052c034802700fa097413c822501ce07440acc37902b1074678a85971df9039e07387d882f7052c05a807d0d06340c1a78d17225236e4368860f106622442e18819113e0de450d414b80d202cc1ac8391029605ec3418d171b7220fc2e1883882f720140598391016a281c3f380b7070e0e8c2a1882d188220ba0a5c0b306b20e4403480b502961f1c1bc817b140e02dc1d185430fa231043e9417b81660d641c886831a2e36e43ee85c30fb1052e0348029002e052c6818ca10d561ab42798a8507ba00820a5c0b306b20e4405a808100fe009c50380b70d020e8c12e86130a8609e411280e702762e9c12a85d51efe13f43f940e78baa1fea05bc0b3015601ec012801700fa094414484f509e61ab4357914104063002043c6af0511008620a8c20800f1a0487280e6800b0a1c05b8007004202d405980871a06345c368854111160cdc04087b7016a02cc1c880050c1a01ec03f814b0ec607442c982d51b7e3ef47ce8e6b1f76098c30b80c702f63d2a0e8c07f1f7e10347e1414b8b86366a09ec81305062202002c07d010202d4306807b00e201fc4458ba7027639dc002814b027a017c2cb84811e02398c7cb8f93018a0a740e890f6827b01ec038807d1f0e3c8c742907720de0174062829d03a2120c87b400580fe04ec0408ba700f601f42ca8593000a3bfa09dc50f0b2a164c7af408780420a1c19b80b7000e01fc45388a30f86021c4138283069a04ea043c021050e0cdc3e188a7104e0a0c09e808704c236ea09ec07b00fe09a409e476380fe36f4131873c8b0f209c42080b300fe0e442fd83791f6d143e7df85971ec50a1e05b8007004201fc14388a71146135c17487c3104e0a0c287826704e204ea287c0b500fe36fc2c986131b8d137e141882689af0a1c45185c311550a1e055807b00fe340c68b86ab0d5e44bc177413b9eba165c7d240b7800e347c0104007804202d400380b7027609b41338f1f0c1e16ca09dc56901660e3476680ab05de3c7c135850f1bf502de26b8021000e0a1c05a8613027602dc7ee428780f601fc26f85e71d9a08e41388651057e1abc144828689bf09b413880ab05de177c1fd865121ca0a1e059838d004e09744008841104e228c1ba8e52850b3024714400789ae001a0c0c6551d5d021e03d807f1a92021c6a3829b1a95021e14e829f1b39001e010808100f601c403f807d09be1d8c3c78801114e210450388270b0e0dd46c18dbd1a9a37946e48d6b050a0a0c14380c509020e9c0e680eb000e16648ab843121fa021c0c047638042137c3b1850f027620e23b1c02109be02d428786130276)) (q (ReplayFast.packedGroup 6 0x142e5815880e304bc0384173a41e20520acc0050ce221aa0a6c1730e1605b20a5c25904f504f63dd87a50fb220640bc91a4810b00142e6867110e501c61b685271d41001e05980ab0296001c52a8813105e02140da8393110609040c188810f6a0bbc1c68a0700e102160038a55000a143c003814b047a1d22003c14b010a1d8c00340eb82423a82003c005000e1ebc1bb87b6800f00140a58007029a03ac16b813d054e0d4c00281d1065202240ac43298f661e6c3ca87a7213246a43c982250eda04043b0879c83a3210c42688090b1246a482482250fd21db408087611089056600283530166020403e82a50652145c1c8836106ba48f429586530cbe07448788c07067e0de412c8ba507460562194c2a9044a0a94040807d07c63a643b686bb02020d7419484a1097a215a1f1c1d107360dd440a41d18ffa0a0c3f1413d8296001c0a680eb05ae211c3cf8089027a0a920a6c36d0242286439e887881d70014040807d01d60a9c1bb81d10f3e05343ca4377810201f43da814d0f590a9e4158c151059074604280eb000a020403e81d10a2e0d8429587da83a3001c423808903a10a761a5876c83a3052c409807b00fe04f482482a70fe608940e840eb81d61ab414e40eb81d608940a5807b00fe1edc419888d102a0a0c82487f503a30d2c5ce41bd82be09f2075c14b000e021407587bd0f62134c25b83e50f7103ae0038849111a20543d0808922fd0216003814b000a074412081830b9a06f2038c283010201ec038807f00fa0b6c0428a291f3502161418f9f1e063b4c7328f9b085a0734075808506ee0dd423641bd907e20843ff88a518621efa0d5c3751395060e055824105de01ec03f834b0c8e060c42787a91b361efc0448e6683070d2c17f800500fe17040c181ab037a0b6c1d182831f310e8e3798818837b090437987ba83571bcc44f41838de620e20a6c51714220d82003c183029a040400381ab036b052c1c985e5047a1da2003c07b00fa1e8c3c881ad000e135a0d5c51b0745060e0028183035606d43b884e910e6171c43541b5810201ec2f28c5a83570014276885283071e8c5b18878829b020403d814d0f46214c4338442829b0014209808100fa1c84250814d0bca12f43b8414d810201ec62d414b810201ec012801700fa052c0808183036a04cc0de87510a3a0d7432d81ab02990e8e03e808106ba196c3298005016a00a485f860f0b5e17142e688a0829b00140a683a30502202c274880c87471e3c3e7414d800a0e8c3ee814d0b8e0f041a387d6835702d401490bf002e0094099851d00fa020403d81bd06ba196c00287a303562e5429587730ca616bc2f68c07000906ae00b8025026601ec03e851d01020d7432d81bd020200a41e083e307f608940d584e50efe0ca23b9c34702b300140ac85c5112d1da600283931106303c2e0887e8ea31f4c0a581010ed106d60028a550a1e29540a581010fa606d45e2874994aa001478f85c510fd06d652a87508307052c0c181ff036a0a7607388788307052c0808025002e04cc52a87690fa5052e0c1829d029629543a4800482971dcc0a581ef000a020403e81ff0da6145c1b0854b00fa02041ae84a106c214ac52a87c90f2e1f3c3eb87d10f960f2c27484ba8f2f005c52a802907c61f9c4158835105a20a43cb83cb09d2042c76047e7873e0b5c3edcb8509a11f2603e808106ba196c325869f0bbe0fec1f286bd05620dc23b9ca55000a1dcc42f8c1510e51d26194874910d11cf603d807d133d0ca642b84e910d1074600285cb0b9a22620a5c08100f6316c3d180b30156005c01385e50bd2052c12381d106520bbc1c883790e791e8e28d8b6301cd1e462f08b63016602ac040807b08e214a4101429d853a21e43a880b501661b4c278851f0a86154214ec7d310a60a743cf810b0ed30a04409429d853a060a3a8c00508271734441429d83fe21e20c1c00500f601f40d681830f3e28dc20983931106170443f85691d9a0a72209c183000a104c287c5cb10f5104e0c187d3000a143c20984eb10c5104e03d807d035a1e7c20984f110f1143e03d807d035a1e7c440850f10a5060e03d807d035a00143d187690ea21e443ed8a370f92060a3c7c4e90fa1143e085850e8ea301ec03e81ad000a1e3c3a887a50f6619ba19bc2e9066d1ece52a879b09d21e723a8c00514aa1d442e2885a8ea3001408587510a1e13a4438478f800a01ec03e81ad1e3e08943c7800514aa1e9c42e8caf111a139428b877e8f1f01ec03e81ad14aa1e3c287810b1bb20d342ea87ec8ed301ec03e81ad14aa00143b48a55000a28dc0c187b30fee042c3f347f7800a1f6c3e4c5d30f9219b436483790f8d1ece00287b314aa1f3c3b087d08f67295400287b30fcf172c42c47b38ec232fc43547a394aa01ec03e81ad016a1dcc3ee88a50f52217c51b81830216174c3078cb08f1f29543b4c7690f351dce2e680048873179421c4771800a217c2e388588ed330543ce476380f601fc2f18a268b0f0a0c2c3460d80f601fc513458990120a0c4264587810201ec03f807d011239b471f843102f2207a26bc79f0f6a04f451b4413882638ca0c1c08100f601f40c184d71dee0684724450f89ae28dc05a807b00fa174c6588311044a3c7c30944d7810201ec03e81831d3510e629283d301c50e8e6d780048727) (q (ReplayFast.packedGroup 6 0x6ca416c51f063920ae84b82fc87970f2c23148298d3e1984259c4b310511c860ff85230e4120a6258803088cf119c38f4821a1362d2a3aacb01112626720bbc32d02ee0b1c0068754903f02c405785408e1b0dac5d441e383c61c3240cc4550bad205e8318fb90ba6415a409c4eb09da248a047d023011e3de2064c94d12a216ec4a44037806e032468847b38f664002408c6b70d56447a406c6d30a4218d423880d900c5168e32f84ad095e43142d1480b8caa19742d8406388e2018c2354809919e238446e835711ed20162788c9107d51ffe35786b910ca0dbc46288cb11ba23e41bc867710fa23da3fec2e90ff91a5e35d86b90d2d1ff635783e48e531ca48c791be8ff7005c6c945a58ad216923fbc17924451fd617483e48fe718641cd47ed93da1eaa3f4c02d003a04ca1c9d0cf07251f9e0d08462831f1c3486a818e8fc71aec35c828d06451f7664d87d2859b0b441668f5c8fb7066c4ae47d986f248823ebc6550c9a196432f80ac8fa71dc41ae47d181f60652270c4a909c1030e25480c289c314b427047cf893a2ad23e5c117024e00c20acc40d02b1073e2228cf28003073c000443b88aa10ea3b1c6490ec51f2629290de8f8f0d4c62147c580f64ada37ec5e10df907860f0912686430db419047bf980e459a3dec30722e91eee2f191c08f73048c61a47b78bce32a2383c20d08e1014602890e0801b462c902800d0e0d1ed602783af08ca0f7a3d9c40d203503160628c1a8a17142c85c47638ca2197432b87628f631b4c69e47af8782434a2dcc5b913091e8e3328b708f2b1a0460782610e490b962b482e50b5d16e62dc899b06b21e542dc899b0f3f1b44144479592ee16e44cd87950f3e2664340860b13261b7c2fb85c307de41e239fc4f10e7d16e63cf85b88f43040485847958f3e1e8c368899b0b7326644b3879505b623f488089990b72171c3d0479592ce0e6c3ca89668f5b0de465147a78d0215a46078e951d191e8e4bb87ad0f4e1e7c4cc861f0bee264c3d1899b09ea1a0486b47ad8f3e1ea4755899a8f5313d41ac83fe8f4719dc3d487a30aa11ea64b3851712f61e5465189768f4f1ea429087a712d51ea63cf89990aa2139427a8e5b13351e9e3cf849d13311e96332886c8f471e7c4cc84e521e51e8616e898c8f3f1e744cd912d0eb51e7627a81b48f373d4461e473d8cce1cf23cbc6d30a42155a3cac37912c11e4e3c98b5d0bf62d7a3c9c5f10bee2d6a154c089055117062fb85c081bf037c31a47918a4a0c6a3c7c2af0caa093a3bfcd1d0afd1dce1e484c08c530f241e38aa68c4f18a431386bc84971b3c125406780ce46023b8c18f032a07941ad475f805600bc776875f07c11b8e02986e281af035c04f4769815602cc101418386a6147c09483a90cbe12b425781828ec71c0c10a4761a29a26e2195c32b0ec2172c2e28b4e8ec30cac5ab8575065644623a8c02f05291d261a988f087570ef41d547418bc21b4c84f473d8da622ca01dc3d500750d2e17f834b024a0c7a390c36f03751bc61fd86b90de11c2e1b582371d311a5e23a8471075e4ac2032c08100ca339a317c6530cbe0d022e0c5bb0c3d16e64c985c113310b2e249853e840b0b2c10241b18cd206c22d2c5e70645168e1b687408b130f0421587108a7f07ac2a0453b8d5a13a6355846a877717a48aa42538cba194419f4135819e04d2107c0e5065a083a126c32d01da44fc12940099c6e00242c48d3e826b0b248d84009877638c412684e91c6e00242068e2c801314fc70e81c71c6e1a5c29d8e27001209bc71c81351c3d09361268e208ae313e42a1450f8b4a16b433040158b460052182c3050b7215c21ccc47f05aa46c209ac53f1c3a12541cc8591026a0eb43854399858a033c103839922661c8471a847d0c5e01e428747218db61c2e71584191c6d13a62748e1a8e0b1adc31a4697819e032c70e853f1a7d166e28f82fc8b13109c718443b88f20e9421d424d84d2389a006c00d049914fe0b18e26877738941388e268417123c1dd420580ee30e2004c6190b2a081403b80091c461a5c14c9136840b0b1402e859b223608141058299052a388a29dc4790a1f083471744e982a2389a26bc5e305d23e32269cdd916c9134626889bf070e2852268c37f06f226aa262c9c106fe0de44d64241848226f41c38a12898729e4465810b12d110b6294846a882726bc75f43e387c63b1c22c8e3087c7116c22a8e2e8747041c5a8438d809e1994333838c8727014c099438d875e3d9a1bbc3770b2a165c68943779926164c6414337809e3bba194cf85081a109c5c44309875e0f82153c1fb0aa509061bc837f1351074629f80e7017906d6367853a8307431418f4159881e100c6fc413d883241a2042c4f50a71001e707841520d500160ac80850bbe02d4002823d06a6060a002c007000a0564042868908722d8c7714007810a001405a8007027a184c0da84d105ae0e6c1bf85c50ff504f6003800502b204f40424173a132108c482413d802e00a461e83dd1e3e089454080b5004a009c5038309217e04f432981d11d9617b41208311212a05cc08084e507d509063e287050f8d074612f8c46827b15a433287250cc2098413184c5098605c2003c159005227bc0028159010a1a240078337000e171409e889e836b30bc0024183a2de3c7c357899482b3) (ReplayFast.packedGroup 6 0x140c141738b9617340b987170eb613ac16e8b188e2f1c5c0b985cd0b96204c3ad84eb1632202c0b988130b9617343ad84eb16323a24211841d156224dc48288da9017202c39f86e1095e21d2405c4f110211c5e0b985cd0e2e1d6a3a4c23d0e911c5e2758b1282e705cc0d9817305ba264a010c0210e2e37bc20c8dfc87b345c46eb84151ffd05ce4098173101630f41ec85df062f1b840028db50e8505ce40588130ad2392c3ad84eb0d1230f41e0800f02960c5c84688d502e62ab246bc1e50a81202e40988d111ae229440548d78b96234421184eb083a1394405893312f6172c557890511ad234684c85cb02962792409c81311a217340a589dd15b24262468ca6d11a208f44ac874911a125664688a6d047a23441a98a6d1cae303c2f290cf1dda1ae435b83c1055e0b8432f810100a6130425f888d094a26bc5674837847a20da468c8d10296204c2e684ed12b123462768a6d212a089454d8e56902729b416e875b09ca1a245368aa7187a0f040078ec512f613ac409842311a224145504aa789da29b461e8a9b87823b9a540c5170fa529b63ad85cb09d613b456947098da61c22491c3530cd23ebc1b681210cb2248a52bc3c515851bc65c08a56821304242d8425b8ad2001437083471d1a096c3784a5581620bba3dbc7fd0f6d290e2e2892a947b0f3c72347838ad21c941d68e8c866b09f419a82768de30f443c1414b8b9a052a0a6c1752349014629385e50e6e3a8c08d8050829717140a6814b0ce22c7214ec34b069a001411e829d0de2289e08a874c829705340a580050d0a096469b87250ab2004424a80bc935b08f474c4233847e08cc0184875800a303c6da823f00611d0e43f87428f3743a435d80128f0715a41ec89ac8a6f145c29b47438f9603d2336c51f0176125c42982030aad14de29b855687d700641ec8051144d05360a58783029a177c37085a9000a36d443f866d0f361d0c1f5479b800a1f2a028c6e10cca00141a3865b0cae1944028414d82961e0c36987f502961e0c344800f0f361b4c8ce8a3d0bbe18d4135826d04be0b5c4f7823f10ea184c05d8a43029a2faa521c14b000a1944077874c947b052c3c186d307ca052c2ef87830d12003c3cd89ef10ea0b5c344800f0bbe1b4c4ca80bb065e02e4024814d8726433c3ad84e514da34340a6479b8d0a30f42b482590f360f3c7464a3792be0de44b24a298e3e03648d548759b6a00141a482ff047a14f41fd831f0ad6047408947838296177c6da8689001e00141a68a290dc216a443f87cb111200c40a080ff0f0605bc0b8806f10e928a63448ee2944f001419783fb14370f643a64a15800a2852437c3d310de398250ac0310e9a0f3c5f54a11800a1b841e98737068e15b43e549c1827617844e0880c8297172c0a589ed8b8a27b24f7c13b0bc232b440649d38b96274a4f6c671162d27062f68bde937f145c35e49bd9ab22c924dcc7891ade06da4d7c7d301e60d72352c6b90d4926b6333887f113126ae1ad86b30cc1267e35c8dfe82631b4c721411d826204724cdc3ad1d150f5629283d507520c6c1e687ca87ab1494256887f0f960f5418e49998a8207941ae413b8da604ea382c7050aa125ee36980050bc21ec406f896080a3014417e468b80aa3baa0a5c75b12f6264c34584e502960dcc36986c90d9617b42958f8a83670ba40d949938eb6202e2e58dc282970d3412c8685000a2a546dc833d101612540a180bd113a01bc0a5498d81e606524bdc5cb12f5216e251885a823b04740184985895214b45ed40ef860e03ba4bdc5cd0ce22c624bbc011072125ae12b823104f10d2e11d834a92470c0c49148b3873a07bc459496789e21b4c28f855492c31b4c498c5210ab5248e29181ff0e3202943a0891522fa30fa484c5e306de332247ec52b21b522ce85a8554914b1b4c44f45a38b460ea2048c5f1012106c629081b083c3148c0ff81bb03c205ba10fc21f0529060e2788182840713c4101445b914a116c22b84551ce1116e7f8845b1ce5229673a900908b23fca450c9b1107921e61b78878913f149c278911e9057036404f4013802620aa414c013105112ce00984b280a3004c02845a38026168a3e5c0130f95037e00980de913b004c68241838026060a3afc0130ebd042600981089133004c8c1474d80261d320e8c01303a110f6009843c912f004c484489180263202190c0130641223600991a29117004c8b6488980263ea2377c0130ddd220600990b6817b004c05e4031802600c243fc013212d06c62f481b08e7305d413f873890f708a43bf48798bd2025c15f409181221882125c5e3049521ce2728c0290e3418482b84fd1e3921b6009911490d717848564791879a1e4208cc01302560462434c5631859219e32f83ea8f1314643c448658cbe0bf2283c5e70a0d218e1ba91b72091217e1b782b890bb0dbc04b85e90581216e6af84ba90b304bc1b68e9d0cbe0b9a42bc6d30c61214e28f8550909f004c862484d82b238445b6906c90971e4c825431789d624c20acc31702b2380a39bc5e50e6d2126293831c908f412c81c85d31f6921160f392110a420552421c6af037520fe2e48a64907b39345aa85c916bd0e1623f838490730f841ee88378bca303a09ec407027920d682f907308064202417c0d3105d20ce03a8e92905f034479741b38bc6)))) (q (q (ReplayFast.packedGroup 6 0x27f6365857f0abe0c824f3c63d0abe12f4573457f8afe27f436590db0cee279a54dc5391535279e33a89e69563098c1fa4aaf85d2178c6594a67880640b24e4c40d080e40a24dfcaff139628d23b2c69f137d1cd626884c514ee0dd62af857d0e6a0f243b289c906ea299a556c4990f263fb2553c6d10f1d219e43382e6954b15fc2e486290b012a862688a770b052a6e7f589fd1fd12a5626884c5118e29de26285bf09a102be05782ee94e70bbc7884a719ac612f2536c1cf0a36039c01849fd93fa2442529d19314a529865718a611551295e0a58bbe9443282c47c8b3b14422992529c9e90d95290e2608adb11a62b8c4c28a34944b1e4c84349fd864216ec4de49cf92a22d7c53289479702282a056c0ad056d246e51289cf15822e0448d46f18de2251a49fc9f114922cfc5bc893e8de31bc44fe4a3d94ae2bca519cae5078a2ae2518caf1078a2b02378c6f116a528be4a485c912a128a641f8a58941323bc5988a590fee27fa4c5c98b141127e64fc8a08941b3b6c7f2832d1ee5274e1ed8020883f13f47054413883e274c214841d084637ca142c285141a102420d9030850b40a46f0840f204906761428bfd081239040048a29033a3a5a1f1c3e308263af2514cea708123aa220fc9d31452107c20b8e10945337e4212905c879b00b41f0407180e20f3442c403b80e204bc01d484d909a253a095ca1502560f6a50fd1370445274e4e98a1f0832106c70a4a1f9c1a10848404a158a4e14a41ed4a119d1618aa506cde30806379a4fcc8f714c61fdc59c49db93b636924f6c26707e927964f285950b2e401a4f2cf6f0b263dea4eed08b1695276e7b7840f1ee527662ef916e93a7417c82c84271be926e602983e093272bfc1e28aca91cb2b5c472498b91ee298c5108b388e8b130457f43cf8bca0f3c3a2497b8d0a2a524b8c5ef0b3d21364978bcd12910086010884c92d7170c2e489f9128a2e0452947fd8ffa25ac21384191ba125ae6ee841b1ff12566591852d16750f661ec8940879b132401dc3cd0075255e26e90069283377480a840f200924de32e83be926746844a54929945e0a0c494492d80d62b6a491c283125d2446589852d16550e560f5839491d72fb457b48e598f22bfa3fed0151bae10847f947db87921eee5f9857c814f1a0405340938246024a3c2c7d90fb60a02175c2eb01361eea3acc75907a63e54121801287af0d4c3c2437d86060c0419183cf07ae00c2199c2dd0ff904de1be81370665227e05582ee90931abc44f409383fe148c1b781c101261fac39f84f117ae212201dc03b05cd04b6096811b0e990bae2f182eb0fae0ae246dc9dd13b644e44d148d596a6309c5a648d1922229dc5398255141914f62ef853c91870f4c751403b8cbe00ea45bc6471245222e1a4896a89c319dc270475f804e1d7a0e7c51b039d21d62b58a3c8f9312b43e4420f80ba083a3afc01b0ebd21be2138c8e887f01e421f486d90da250a434c67b10d121b6276892690bb0f147908c031609204e1e38aa490230a5c43c480b817626e23c0c2ef04f912be32f84af095a213c18f476587920f1c50f40c580e60312339c67313b91c6611d805305c11c5e32f87c900751bfe2348718825701c4095411d823a213c170403b8602047401d888a8d130d4c44586888dc31104757469182e64402344c897005621b2339cafd125a2e0451945c59aaa14122d4c1570ab5168e2f2886e887b28bc4ec8af1125230c4538432198922c9a095c12f0b450466095823b04620462095c36d0dfe0b84095888a82330db408c888b05cd0c5e47d85b91702257a0d5c5ed027505ce2e683170b8a05cc0d58005168e0c840c18af88643173418b85c502e606ac344832b06422b1c2768ef8864317340a585c5140608f475183d31a122be218bc173035610f400283170b52177c11e83211e8e19743b245a982e606ac21e814b062e248c4c9443d8296135c11b82e903e60d4c13a4317887a0c5c38b81aa887b0c5c0d58993000a177c37085a9111610f218bc1ab000a0c5c1f5c23d1e8e197421e4317862e17142e5817315de2afc27683c50976128c58b4317862e05cc4f743178bc2264c0d58005044236d450a8303087906ae2e285cd02e6052c0d58a030ce61a442758b1c80a30f4c02841ab83560c5c45281ab062e149c0b980051326177c37083eb102213946da8780862f06ac18b88130da61fd4405481382e6274c40987fd8bc60ba43fe88c3047228a416048138bc60f4c46143178356202c40985df0a3e0fac18b4813901617140b9881310ba107421188e51282241455d485d82e6204684c88109027177c50881aa902317140a589f2901705cc2e589ec835706ac0b985cb0b9a17144058b4f15f2179c11c84ed065e0f0457c84bb09462c72405c1ab02e61a24405881310222172409c6d30b8a172c43a88130fea2bba43ac5c50b961fd44c548138da61fd427685c50b9632bc475480b835605cc405881310bb0dbc2f185c50b962bbc174823910ba0b0404980b890271a24408c00f09da2342405c5c502e6260c0b985c515ce05cc0a585c509da426440541ab82e6052c2e2881109da25c45218a3113b62bdc53982f3035520462e28173029620444ab85c50b9a05cc0a5909913b6280c84a8ee7044a0f0478948118b8a172c0a5909913f1202e65788b68e2f) (q (ReplayFast.packedGroup 6 0x8dc03981b1158e26341c783fd0fae056c0af8149010a065c15f827903da1f141fb83d88ab3244425385c91379129e6f5903f081e40da220cde9206a103c81e443380ce08dc03981f906021ff4220878f0d560a5c219444180ce08dc38681f900e61ff43708237014e1aac3eb8432836313d455340b786021c3411b815f15dd02b626884df098a29dc1e48bb480e7019c11b891f0cd201cc0fc8659015a06c43fe80b70d12073c3488a0909321c34080874113f211041e4843c888324b458040ad80ce08dc55780670e1a040411b891f071e0f6c1758691037202b4116c32b0f26182c83140ad83f20c0432a86590cbe08dc3fe866906161644056822d1ea902b622080ac889f057c2d4422d85323e9c14b8e7d1f5600fc104822d0e66113c8a486ed18661b5c7be82671bc111060f3827c88673f1c15c407380ce07e403987fd06022b1c11b891f0e1a04041c782eb079f1a4417d43a18656212a17dc4f71d8a14e48c9904285d7134426f88130ee501ce0338237123e07e4180838f0ffa1a44175849900e506f62f68ab480e70f6c03981b995a62b5c57a407393ba40a2033c067037a23244ec81bd00ce0e3c3fe866900e62d8c3a085e10d121a7c019869108821c7424c9211037104762e585bf15a639f4564894d011223d2039c067023a15fc1ed869109321ff40508067023a0e3c569902d1cfa0014344802f07420a547d58073044a26c44a78acb011223da170c9b1137d01ce348807309320e3c18582af1eaa0bc42bc803f053e08243e887c1120208b433c87330c86129c21941bd8ffa06f434882e10dea08f41e78499055e1a2417888a7104e272c3e142e591d62bf2170c06711921a44033849905f60474348849905c208941728aff18562c82172ca83117a172433942e185c20abc08082f10fa20f2425f863d0afa20f441f82b5939628ba0dec067023a0e3c3fe80a10aee1bd411e82e1055e19541808691052a12640de860b0f263a0c7db8f59053e44244a641bd9cae303c08983ad0d561adc15a82e50ab20bbc0de8550903729645ab8a9322722d422bbc067119215dc2bfc4d10d220bea2bbc0670aee15fc1ff86910f2612648848aba9027126427684de8aff15dc3fe80a100ce04741fe869109320e3c1ed8ad31cfa15fc11288a10b0515fe672866905c20abc7aa81010cbe0bc432a821f0fa23eac25f829f0c7a28bc2be457780ce047427284f50d222b4c4df8bcb0b9220fc4a38a2e823b13c408e44df936e0de41bf89a2887b358c25f411d8252219a033c11d09be1bd42bb80670b9e43942f084e50c9e1954340881b117e0abc28d8101044a204c21e84bd1402329a033c4df0dea15fc378806707fa182c1c7891b13f915fe3fe84df0aee1bd403383fd13fa0894118857e8ffb08ec4dd4067823a137c37a88970de215dc033860b071e1ff448dc217127d225e08e84df0aee019c37a87fd044a08c411d857f958e4034262857e8ffb137c08e857700ce0b8415786e182be0c0457740678dea1a0405386ab0d5a2a1403382310476225c563856f0dc214ec2ff8c4f0ab2018a370c56f219a1b82033c2e1055e04940af865d04fa012c17780b11d5e019c23a457789be1bd408e838f0ffa089410b8577036a0ff4305885d959e2a948068561168915de26f86f513ce15dc8728655117e057c34086530d9e139408e84d107b60e3c48d885c93cf137c2bb84e50ffa047487286810caa22fc08082251025246e142820d136a390c4d74813a01a279c57383c90b0115de26f84e50ffa085c11286f5023a0e3c409860b0aee2b3a409c38f023a137c37a87fd044a13944098af3014e1ab4340823b04620f6c5198005112e00b4578885d887a217448d4a33946640b2579c11d0ffa0894272857695e32bc425887d295e315bc24684471d5d204e2688577954a18f42b088130b9215dc25d86729027160c3ed88128ffb137c15786550ffa09421bac37509a12bbe12e82788ffb0b840af84df0dea04743fe4acf927e1bc23fec3db0ff927f6157865504a115fe2bf863713f90dd61ba84c495771a443c98a99190a28124dfd11115fd0bee52c89ff16aa0bec4df44df89be08ec11e8231044a047434884991576262c563ca6d039e009444b498b9316282445e8aec9577137c11882950d22126408e823d071e0f6c55d8ec5125340ac4948fb293270f6c84590291f6224a64c98ad315ae24a2561c3db158e40ac3498a3289bf2b0c15783010cba0bc41708125022a040408e838f09be3d1c3488499052a1f445678a6d131626fc3b9886d13ee2e045284acf87b6028456b8f551cfa40ac5678faa95af0f141e48ac495a70f1c1e48aa889bf2b0c157830105e20b840928115023a0e3c348849915ae273c14a8ad314da20dc1e7898b0f26182c44b8fb709be1f0a56bc499071e273c14a87d115a629b44c588bb14112b4e050908b1eae40ec73f8fb1159f0a7c4364ac793ee426c2e68b3295870abc17882e102020474272869109321f448768abe95832e045aa4abf947646ec49c4abb823a13da4dfca59139625223e8c9bf125d04761c78129123e0b9c118865f0caa0c0c3488abb09321fb408e87c9157233e43e8819fa32614e478b8ebb1d02067c46e8ca311c12aee27983a90d5a093a55cc7c90a321f4c22385b68fdb1da43f649d9847a276255ac9e90d91) (ReplayFast.packedGroup 6 0x29c094838f1d8a13dc35c8c0f020203aa033c0270d5e019c03880270d5e019c05386f5025202b41ed836b071e087c0af90aa843f0a141098215016200bc53940719eb60c7a033c027071e0dac1b686bb0d4e1ae43348067063e197c32a83030d22087c24c8071181e06c417e8bad03c207b63e98771033d0786728871b101616da0d8c993139d019e013838f0d721a4424c8071181e019a038c6910c161e4c820908b153e3214505406782020e3c0948ec509ee0bac1ed8ac3037240aa013c067004e22dc0384121836228aa08cc70304363f6a038c067004e01c450c811880e30c0401380670cd20ec437a86d103c212c43b2807102421c3417385eb0caa1114127913b03da152c37f41218242019a038c0710dbe44ea0f0c3b1004e019c09084f503c10ec618083878c161a441c78aac86eb3eac7aa829f1cf90c0603386f9071e009c10c80670a461d243e3812111e228640ff8119037624340b5826307ea1d441d6869109323fac41e8a29145e0a0c7d584191f61086636880a683f3183c01d40eb85d63f9a042c629147900ee03f838f114e1f0c41388ab093223ca013c067010a046400b803b01d61adc348860d0a521ab48e380050102009c1ee88950dea0c040538375043106c653589d5124230c45654085810a06c40fc87d709ad06c603380850602003c01d869109320e3c1c383c1075a0ec4219840122c22edc0d84401a09616fc1dcc1b114bd0e1e01782950d220e3c42c853d0602126421982379d8a13dc815812f1f6506c64a68b5b17022812097c3c9080902de5da8bcb16b50216017803b00ce02dc1c3823710ea02141e081b1025e100421685c90b7e2d644a58a5d1702280a0d8c4c509a216fc1dc4085807602dc0338387010a06c2200c4010de106c61c78875005e08dc0d884698de210047f641b190b200bc11b8751071e04bc1dd83c9205a3eac2df85c912662d62097c38f1fd902160338859016e21d41c386910932131426884df0abe021433d81b1094643b40978642885b160c11288f0880b2bfc4918a34880317c454888d513f50ef620283bb9896313211bc23710210ee62688bb509890e1e01d80b7106e019c348838f070e12641d88071075a1c4442c8ec509ee273c21985c920890ec669c86f8870f15bc2948c4f014e01c41d684e8868b0f2457f42e585ca23443398f6111b504be08091b8816f04bc05b83b9075a3e3c033885900e200bc01d87350f8e08661c7829504320d1437885c312d62d321a2c5c90b7e2d1a10cd02d2096211c51883c9189904be05b83ad00ce216401d838f0d22086476284f7025d08661fb83b9003a00a405386810d5a16c43e3812111e2224477a8263068904be24c89dd207502de033874900ce0e3c05b803304320ec43348a1507b604bc38685eb0d7a22d436a4219816e019c37c81ed8cbe24da05bc03b077a02dc62786f500ce0ebc42c838f032e134426f84c514ee0f2482983ef010902de03383af077a02da0d8c4e5043209420cbc1971392409420c9030832f40dc533903e816f21647c784f7032d00ee033803b00e206c429480eb02320eb442c80b70bc211aa05bc691076e0eb41c7860b085a1aac05380b68363019c01d8071071e07b408c802700fe005c0128a070e5e03ac35b86ad0a3a183434881b1014e229c44288510f86209c52d880083db019c01d8071092a0e1c0f690e50d02184a0f6c691076e12640f68a52870f1d4c01d40b7893207b417d407181020ed408c403b8bda0e3c03380b70a520e1c01980710bc2322423883bb085a01ec1e0803b023221d434884990df223c41788225080211a487c89f688d340cc81d840d2089100634884e5080110ce52c89ff15822522200c4990afe0ecc3e843bf8b7e3faa1d9c4c1097212ea038c387016e019c1df86f50c16029c1fe86ab00e210b438c83e100ce02dc1c383bf0c161a0405386ab085a0ff403886f5071e0ec41d98eaf0b6a125c89d88f104c610042ac8fe8880b2b44366440189a2137c6158084877f0e3c1c3803300ce02dc29486d50e8e182c1df84690df2048432f86550cba0c0c8ad913b092e3aba1dfc0670df2048432f865d1d420efc08c4387816e019c09e8387215e193c872438780ce020408c802f052e04f426b8691075e21641c784990df21d2417887d10afe0f2481689c9204904f6248860e816f019c05b813d0603439410cc6550db907b628e913b06ba125c46b41b18436184a09ec0b70dea04f403387fd0df2197c32e8301060622d41ed83bf0436183a095c0b10c2102de09e838f00ce1be43a4865f0cba1a4424c80b7025606c205bc067027a02dc3488499071e1be432e87c706021a4432f81210e9200cc33481b107b61fec50a84010c4e24340ad827b02d609743038890836321641df81b9023200148164197825601ca0c0c583103502de36a806711e21f1c3a486f9071e04f40198669016e28542f586bc82b7245410c40b78c16216405b413d80ce1be432a813d21ca12445f081810c1504f6033808102320ebc0398067010204641d7885909ed02de55889d2810b1d841c3914d141d001e003842717ca3802039c0851b9a01cc82e840b20a5021641a813d20b210348284073882e1014836406780ce07e432e8ecd00ce07e432a807304a2019c0fc80b70ffa019c21985e90c1a1a2438681f90602))) (q (ReplayFast.packedGroup 6 0x5c5b180b8806b01c44648015004e0e3c1b5836d0d761ae410f803500ce4844036806f014e0f6c05940a7a15a0c240314067802601c44648035004e0db41b58015043e0e3c35786b900960a144f783da809726d43154035804e004c00a80711192087c35786b9006a012c13681bd0c59012e01386af0d760db41c78013002a01c4464836b043e1a4401a921100961ae418f82f10fae019c384880d041a27b2033c691071e06e41ed857f0fa240b41ba893913d2139c42d404b82be055c4b0855503720f6c0878e7d2056270c46e804789ce234a01ac027071e004c00a807111920db41b5821f0d22164435386af0d7219a401a83130096085c142820d1422029c37e8029076e0fdc13d81b901d6168444e8e7d1bc23eac8138f7d205e070c0608485040900d6013838f0026005403888c90d760db41b5821f008e1abc35c831f1a6a09e418187d7006a04ec406806703f6019201ac27d05ae1a441c781b907b603ac73e8de106ea3ae401a891703420e7a023c36b06da1a9c35786b90cd20c5418c812504f2029c14283db008e20e2053c5ad0e062842038c02700e21bd400a86af014e02b400990e50cd61ae46744071804e0dac00a836d0d22004c08e8121071e087c21980710306089411d82171316073c1f0823683070dac18f82f10fa230ac55f411d802a004c013838f0d7604fc08e83eb01ce0f3a08ec11d004e0dac00a813f03050476013836b06da005418c813f024a0c54038838f0de61a44219811d1072073c17d41838d2210cc4e683b907922eda09fc691093101c6013836b002601c40908015043e0f6c1c786910afe047689b823680e3009c1b6801506d61ae418c8125014202e4038815f07b60e3c3489137093206e4494837510d901c6038802706da0dac09280a1002a0e3c1ed824101671a442bf81b9023a02da038c02706320c540808015071e0dac37982790d220f6c1488499037237848168fab085213042024015802601c4055801516c6060a055c4f30b9d005603880270d7204a4009836d0d5e00540558171063d02ae1c787170d2212643f64015804e004c094812100e21f241b686a70cd2005434380ab095e1c5c18f8661046215ca055ca070ed205aa00ac0270d7204a403887c900260e3c1b686a70d5e19a434884990fda12bc38b831f109e18ac303801504f62274159813f0d2e063407f4071802604a409080270d760dac1b686af0d7201c43fd84af03060ea42798c9b175a0e3c34881e1093207b2038c12900e2093c18e80ab0166281c101816b02e309b431a4121847a3d1c32e831e81d734d404f404b847a08ec1ed83e1008f0ebc406403b8c0a00c2009c0130076009c35784f5215500ee1c3869100260864013836b06da00ec112823d0476011c090804b07820f840e780eb13f1012e013836b0026086401d8225047a011c090804b0e45048634881b9036215fa025c01304320e3c3488499041a065a023c02706d6004c10c81830d2202d40fc403b80260864013869109320dac1c7836d0d761abc35c8c0f05ca00ec1e0804700960c7c32f82f106061f4c4fc8a0917960ad4514404b87b60f041b689b9039e27e45048bcb0b922882023c3db075e1ed44dc83e1063e0064024865f00ce07ec023820d028a05c42a58441071625644fc8bb1141100ee01386b9181e004c10c82e50d2212641b5836d0d760b9c025831f0cbe0bc418187d313f228243e88bcd117600ec47c404b85ce009c35c8c0f00260864172869109320dac1c7836d0d76012c90884730372409c73e812108ae40a2025c21906d60db435c8c0f0e4606e413e8de12052012c89b842706ea2132173c2e7004e1ae435d836d06d6004c10c8c0f05ca4844175831f05e21a4424c838f08ea06e42469025205215fc3e889c908161f6a175c02705ce004c35d86af089d0b9e00982190d2212641c7820d05090b960098129063e197c07a424f90ca0c7a038c4af05f9019e8be85568077172c41f85c914161fdc59d4013804e0dac35d86af0d72019c1128319046208f411d803b150a004c053824f00e20bac17382e50766139485542eb871e182c23442e780e20f24172424f90fe3262009c02706d6019c11e8691044a004c4e784330b9206c454183448027009c1b58067047a08c435d86b900762a1411d8319044a004c1e08691168606c62c180eb1079067e52c8283129103ae4d8857e80e3134426f83c9154100ee0138067047608f41188319044a0e3c1b5836d19f20a54038860b10ba009c1b6836b00ce089411e8319046208ec67c8071152a1aec357803b0ff60f7c64d887f15720e3c54d403b8c161a4417e80130ca60a2401d407186d60a54348838f06da1aec35780a7093206c43f6887f002607841ef8c9b0ee22ae40cf4067804e1aec35c8067150a01c418f865d06fa009c038831f05e2019c35d86b9150a1c5c127860b0caa1a441c786af01d60a241d040eb893229dc61480ea849f1a441b586af0d72029c60789cf086612642e487d1179a2d2210fc49909a2204c3494071871e01c409486910c16087c37a8ec509ee1e4c24c9046843f01c401381290202019c1b680ad043e0f044dc81cf077a12fc25284a318fe2c1c6368b04843f019c013836b06da1aec35c821f242211d210fc02700e204a41b580ad071e087a075c4d10fb6137a038c0270d5e) (q (ReplayFast.packedGroup 6 0x1e0039074843321d43e58736842f15a443a89d0841f09642b48d370ea6454a101c763223a0d1a071ca1b01c507b634182890d562ef460786a10ad2198c12c87250f7a0eb411941e1911a11c20edc8f702162bfa0e7cafb021623d20e6c92f021622b20decbcb0b12175a0d8c60b1449067e4ce85bb132d04ae09582ee832f13cc1fe418f89e632820c6c2591a4d01fe03f807b0579061e05d8612830701241f040cb81a6032c6eb418185021e84910416d85ae1c220adc3db1ff1055e04484311d0d051e2af90e28283157c3b5400d865a0032055c359015504be2568790825b1a340c74129816219b2092c041041d048634f89aa823b0734419400d85a2003208ac5f717310426164912a81bb3c7c727825904f2037417740ef872605b205fc4a3017d038e32d812d1d3903062fd8286816f0d7c38d838a8167057c0ad40af84fa02e4024832e815b1b4c3b240a795520224497408781760fe2038c115024a00c2010c1e70041019e8a1867d0cfe2c7a01ac5c90fb5004e0098353006900ee0778108806b019c17f82591a4e25ec0a18390802b013c8e0401380260d5437a80150cd2019c17f8683006a04a41a581151a06094435086ad02be1b8c445803a806b004c033868306aa021c8744013802602b401a80670e160d2408e8015014e0404038823104760c644f78ec5158e02ca038c0a7020202b401a80670e160bfc1a4811d002a3a6405780711d8a045409280b314da095c0ab8651143d02ce5388aec80e3019c3858015024a01c2057c067014e02b400a80350e1604747a382210ada27bc89b8ec509ee04541f5829d14da06548948146814f02b400a803500ce1c2c1a490e90eda0484118823b032e01c4053814114d9029e35d86af0bc218ac284809900c6124434b40718d76178403881b1014d02b6033870b002a00d41a481bc806b0474033870b006a06040568067023a1c2c17f8349015e0a5440d87930c160cac05b812f1f9102b603380ad023a1e4c38582ff002a02cc0e78115024a0a7406080310f8621047a188aa8183095c2b68a1e8167019c74c86a70d7206040568101023a1c2c08a829d01c6194419183c1087a03040598b00830304a4056c0670e160d2408e876d006b089411e8793006a02b40d78186828f3cac413410f913a18d2073c2b30c69038e08e834b05fe0054334823d0bca0a74071874d114e1f0c45188411e9a22aa071c1e1064502b652f8a590d86299201dc6ab0a76038c01d4015802a004e1a9864700250286341879e80a7098c19e401586a6004c00a86830dea014c17f8669014202b4118823b08de039c3568d0281cf039c259810f105102b602983530026005434182ff01423a640ab86af0d76095c5e9834b029206341a040a18026093c8744015823a014c1a980130e160d2c0508015033e0f6c0dc8181022a051c1128231042e02b40c18a81096212cc10d8005114e184c40b418383723b14170821e828f060408a8101023a00541a9801300a6067c0dc834b0d3e0bfc3348e990d76051c12b818d03060d0438a828d1052198467188608307095c35d81b907b608b432989af01c200c4223875c828f0d4c0098e990d7604740298015033e06e41ed822d0302055c32989af01c2060c19e8715028e050c1c58273091e22720c1c6bb0305060608e835300261c2c0298015033e06e41a580a121d21db435d82250462060410b8197015a076c0a087d283b712cc8948a16815b20740f680ac833f0d2c34f82ff0cd208f44d683d7022a08dc11186fa802b014c1a9801305fe04a41eb801482332b6c1f78afa815b2b14477894916362d440cf808907de39aa029c3530026014c3418251015a08c41a9801300a6094c142811506961bd41ed82ff0d0619a40af814906860d0412f81db02320082056c3530026014c1278e9880a7094c080835300261c2c08e828500a608f40564053823a0a141a980130e16094c0808053015b09d40568a43016e16fc21188f5159224144a6405386a6004c74c86b9050a094c10180530a79080e1a980131d321ae408e82850e16080c129810104320f04191834b144d08663c9829111ca10f410c42918f2629c410c8744850b04a41294275815a06bc1e38ac915962acc2df8d2e84a70d4c00990e90d5e340c1a980130eda08f408e8275044a06e4129427586a6004c3b6811d0e16080c11e823b046208943cd83c104a707b4056424f8d5e340a0c0c32b03020e8c463881a846f1ae43f1832300fa1d32111c6530caa194415786b90d760c8c4d78eed1119087e56288ef1292337c0cfc19f16a900562558519002a1e2210ccafb0ac62982102c49d1199080e45387ab104e1f0c4288587110907e630b85d683db16044d8855f16b500d654f8a93006a2a62029c053017107862fe84b4837b04a487486af0a4a0a4c2f0862b0a1232b4031407185da01c20d8c09901b201c20cbc25f0d49063689484b3030505060a080ef0ef22eca0abc2ff068649840ab4183a44a439c1c5415785fe0e4419f414b89da2b62057c25704ea02bc89b839104a6088a08ec06702964402087ccb7135d03ae2fb8f428183234453a40b387763d0c4839139125502b65aa8ac516a233c459840718a12215a033c353002500d654e9103122d009e1d4865321d500560f087dc8027004c01386b9002a01c401a823d07d6) (ReplayFast.packedGroup 6 0x1dec8c581b1984a266c7b7415585fe3dca09dc1b1007904460a98f74807b00f47ba8f7702223db436d830082230c7c01ecf7705f607bc19686db092642fc1db803d0b3604ea01ec493217e0edc36f8023007a044404dc9990a7100f601e8493217e0edc00e80b1065a1b6c27b87891d3a430c04d816b06a6397a088c6ad172500f636f8493217e02c419686db00461f2409d84f70d0208f424990bf003a235c0aa40239ee6008c7b684030079008e088832d1d620c4c72f820d00460684796816513b50c4e02780b108ca026c08883af07ba1ed427884f3001e1a444ee8f72822308341a240c7865a3ac40d08023863a0cb4758802301ca3b447b9808d9ef2054c2118f74807b08347b7402386263dcc063832d1d6200f40118da5011a3dc430489a0811b008c10689da804713941a583c11ee6031c1968eb10092059479681531da20d4c7b7808d1ee20ebc0e3803d004604442298c56811b031c01e8457011a13fc37b918b0712136c25d435382ca3cb40a98ed1038e3dcc1968eb1041a3dc422b802286973dcc1a4c2ff1ed90d161808f7486870594796433f8d9e2e4a181c0cf17850bc676880e5184906c626a84dd05e23dd209dcf7301620c0c1d6831d00920f841ee911d041a3a2c16e86d90bca148409d8a851ef6018c7bc8db5119205cc7bb81b10c2e2562181cf731eda0cfc1a1830303863db47b9832d1d6208347b8807908f211540b28f2d02a603440118ed11cbe016c422819918a6452c39587310d7e133c21d849f0bea18540088f7a86870cfc7b68f730686106c0b28da486870cfc7b68f731e5a0c0c10682f11eda3dcc7b8845508f201e4068832d1d6202c402d81c70046397c03d88450332314c8a5872b0e621afc26780bd0876127c24a85f51ef50cfe7b6831f863e3dca196cf73065a0c2219dc4251ee90cb60af831c863f105c7ba431d9b4a3dcc2138f7886030c047b743158bbe33ac367849717262652184c3091ee90c4e7ba8f730613108c7bc430388363692180c4111ef10bfe20c8f7885fb3dcc30e8f7881633dcc05882fb1ef2106434e8f6c85f73dcc7b7840d1ef10bc60a98ed085cf2fdc5fa86bc837b15840de42538c16408a0dfc739037d06c625991650061052e11c8ea305ba06c4766865111861fd40098513029613943ad84e5078202e43ff825305ce0f04148886915fd094e58090d11645052e11c88c31d460b740098253029605cc05c87ff0b860bb42738b00829708e446182dd1d463b342ae825300260bc40a584ed09d631ec56a42f191ca02e43ff82ed0cf60fbc27389711601094e88e801304a60f040b980b90ffe170c3aa4253802641cc34882f10ffd06c62f3866504ea1af428d82531d9a19443fa86910a2608e446182dd03610bc605c83ef05d90a161bc82848363464c76284f70a7206c2176ca3b15b631d44bc42eb89420d748c342e795b6224c4bc42e597de2672170c09706de179c11c870123810b4628f8e12817302e452f42b788623972117d20f044a0e6c35182d704fe0b42083cc91191a1faa05cc0b9241e2a641bc86a3044a0b9416b827f0536253411782b706de21e4168808305722b245ae8b5b0bce2d4417081070ac22bec1e5861d0af90b969218a9885c32a641bc822f06de149c153c95d03de0602117c8f50f0a2a620edc44d0d79073e0d786c882672fe42ec40b98026265a039d02112ae3b82012c01300031a4401280010da6154435b863504d60ffa000c6d30aa2145c29188530f6200042ba81b900e602e44678ab718d62aa205cc0730da6214c3d880010aea06e401282250aa2148c05c9107096e076a06bc8b90216277a05cd107179e3542039c0010da6154428b88530f6225fc4b6897300e60cea000c0250da6154429187b10aa607bc0008991115e25b40398bd9047223fa039c7b112da1b4c4298973078a154428b897f094a148c45785b908621712000c6d310a6154428b85230f6201cc00083c1187a02e406b81cf0266042c1e288ce82672aa467881da81af2f1401240b995c60f1455b4001804a1b4c2a885170a46214c0008ae311c2042c5e240018da6214c01285510a461ec42a981ef0bda2f1426180b90216129446781db086214141cf839d0bb6000423040b98a46130c0f79179073901ce0dc88ef166231ac57a40258da6154435b88530f62009478980b9181e0aec0994025836a1b4c2a885230f62154c11782e901ae214c1ed851700e612542248025054e2272117c6d30e0904ce024822e804b005c01287ab10a21f84430813302160f8a07fc65b0cba03fa168c5e310bd067e0cf8990857b1a4450542b589f214e2159c0311112448a157d00f08ae39ea0e6c1cd11fd0a763408f8084871a046bd419786b2065a11ac243046a00c2149c0e518c50a4627290d0851b231492188ca850f017c03c84812361005602a8014850b17c472e86cd09fa1f6213ac6571d9909ce106911d08d5094e332825282ab110c391815503760262128c4f3116a194c1284257884e10346f1401980320f32129c5e5213d093e2458489200508f63568288800f2b6c571852d000d029e4698119080a029c735423b833a234a102c20511cd08de2f3856d046a0c8a118c65b17fe21fa116c51f09e21d0c43f83d10635088e291812307a6384a10fc11d09c5086e908882b19f209f210cce550431))))) (q (q (q (ReplayFast.packedGroup 6 0x9427880650bbe005c328834700360f7434884f5230e0eb41e084e5013e01640034017802e00842ef86d318be18d2010c02500ca177c2788017013e00041a390cf00260fec27a800f0a1a05ac0c8823904360194000869109a6202200bc02509ea003c01284f100ca15a42ae84f509ca027c0008017004206440b58013069a1a448c38067013202c40308c0d13bd005e01281610cae0194332865d09e2005c37d85690ec60eac04f807102e6377480284091ff101c60128161020213c403284f509ca461c25e8ae315fe2aa408c84311ff9008601284f100ca005c32b86650cba1bec2b48763075613d404f80010d2202e4010819d047623dc47088cf012e10c41e2904c802f1fc401284f5001e009427a806500aa1a44027856b09e2044c04f80010bbe005c0b58191015e0b5c269828c802f0194348804f004a13c41e085690ec615b42ae85df09ea139402c80010da6155c35d8017069a026419982950162224c053401b9dd20fea00bc01d002e006c122807114d20fea012c0590049027e02c80650002177c33286d3013e0fec78986570cba194402486fb016f147c64a40b192da25cc7908978813f177c36981708133237445788e1085e22e202cc0590bbe1b4c04c809f001e173c3c6821104d602c204fc6d30bbe026402c809f016d026604c80b50a8502de3698001030e04c42ad409fa2160194199809f0bbe1b4c6da805900263e440008f1f187a08443488139013207ac0f48033016e037c1b8873c81bf0e4c0b740b7847e004c137822d01dd016605b86d30bbe18ac24b806509de01644ca40b78da6151403285df0c6a0ba4315849700261994909800f03d60dc40ed40b1830e18b204cd10b1101019600087970bbe01946758315092e02c43094065801e019478f85df0da6037c08480b70442026206bc0d712b5037e03280010da61e5c2ef8f1f0a4211c4247899480cb00043cb8b630a42177c33286d301be1a9c073847110d642cc1d7820b0a16123c2c280550a6e1c24440899505ae01948b1889906e21a4424c831913c20a32073c5df0da6039a06fc0010f2e177c33286d3015a039c8594065856209d43d2400180ca153c36985df0c6a0004135826d02fa1e8c15587b700260dc403286d30a962f22032c0650002177c369802501be18d403d8081000a2d8c135869110a20abc80a40258bbe009209cc0050f861eac453885102ae2212012c6d3004a18aa032c5df0da633ac27a900b01be0092000c5df0da6000427a878c8003004c369919d02aa07ec10081ff0da604e4000816502ce053c278806502fa0dc43d1406580ca02de369814a80cb0004272869123863c7c4da85df0da60f9413c8f1315de244c3b780650782489405b82eb000f12ec00341559e3e177c3698155051e037a0aac6d3233904ee2b583228273153c2a380008223243c1bc8916811f2794047410981b23ca206ec5f10379033650585bb13fd031e2538257206210546f340b18ad20d1c34e8794812f0fbc46e40918216238a046c52906de025c0df8878811700bc00e824680f316f40cf40598d022ef460782890f2a015434d403f94de022c03c803f124e01644eb8d1715d6024468182dd0d561abc0468ae4812301e402c89d71a2e2bac1a7808b15ce17dc129405981622b9c048807906b200fc4938059051102c603c868106b2144c8728aeb007e249c16e8ae501161aac357808c812301e43678c2715d502360488ae8811729bc04583791459022e009896f00f2022c04689d7069e0e6c36482d70c7619d41868ae7044a393a046d0f9011701e401f89270bda092c3f98aea807f29bc03c808b15d61b3c009896f007e275c1bf86790baa48f4364822905ae17b43b38ae481170b6c668803f95d201e468b8a2d05060a6442a8aeb05b600fc5768013069e25bc9078b9f1d86089457280dd15cd00fe16d828302e61884151868f0c4a17cc2fa86370c7631842ee82a506d200fc2c640798d222bb202cc68313ae19d4537837f184e2bac5b5824a807b394c7f540239ee60d240458da51ee60cec17d83ad217e3a2c01e8f2d029e3dcc17d84931eee3b440ea808b1b4a03347bd80bb00b2008c7b88079065a3ac404686eb23f645dc1cc8293239e3daa046c08b1b4a03341968c0b1d61022e7b98309068600f61968eb1016200f40e58f73018e034472f81551eda022c229871f033207d4396918b011a3dbc08882f0811b031c72f81551eda02c40458453009e02741d683df05ba4472045cf730116016c02c8ed1011a3692045c03d1ee603440118f710906072c03c832d1d62022c8a5819903363bec0848f6f0222276c768813b0f1504260638e5f02aa3db40588467004600f4295869d01761a52045c0c71cbe05547b6803d1ee603440118f710906072c0848ed10222266c7bd82c9059e3d947ae823d011618540cc849f219607d2088cf731ede276c20581108213031c72f81551eda00f47b980d1039604247b281390c2a08f47bd81b123161cb40fa81f70332022c166839a83630cb475880e502aa3db40d8803c847b031c72f80b1059e3d7415682ee82730cb475880e502aa3db401e8f7301a2008c7b884830396127c3bd877d2316114409c8c2503ee0c947b7837b0d3a47ac7b54109865a3ac407281551eda00f47b980d100463dc424181cb00f204247bd82fd093e) (ReplayFast.packedGroup 6 0x2e1c5bb857b0ba62d52045c08b0d62083435980d9052a1c1a06cc6650cce0f6c03480d9084e0bac67d40d9851e3492045c0691f0a109c024c4151a0d005e33286490c8a199c33482990092022c1368d5b04be3a3410a801701b231645c440d9880e10545c34049853e0124041c27119a9012614f808300920a6406c8b91055b341c20a8d24853f020c0248299051a0ca406cc0d90d661ac4106833708d60274415801d0db21aa43318667179213dc209428d8d661ac448a828d041a0a5619b846a851b09c46678271081a3372024c6b30cca199c3588bc1051a2ee41ed870708e22eec1d7840f07c201245b0428d88322f1a041c29f01060a6435986650cce1ac414a82ad03c21c1c1ed82cf05d60a345c342eb884210645c842cf8cca199c35986b101060a6414f8295055a078438383db0cc609c4166c2af1995078635986650cce1ac46838419084e33d40f08b88855b0a5404186b30cca198c33386b11a1e1c1c1ed82af1a010a56156841508120a5468042ad855a0aee5cb82b184e23372156c0830d66199433386b1080e103467d8b9103c30f6c00c875f03c10a56333875f05290a7e04186b30cca199c35882ad07b6006438382b1057610543af829f03c301240f0429f96ee0a7c5b742ad81061acc35882ad059a1c1c158840705750b3633286630cce06e40b982bb98ee0a7c65542b198d20a7c64f42af8d2206e2156cc65053e3272155ca650be2298a152c41919950a8e305879319c10a5e2fd8296853b2d342f88b4e852f17dc5a942939a4a2e5c7c282bb051f106c680428d884e33ea0eecb73171216745cd410986f204c2074c37f066204241cd87ef190a0b4c067852f0495018633a855f00c23214588837f0eee1fbc1ce923d01d2180c30084d903b902be2b080ae80eb309c03a41e98da617b40c340318ac600c20eac1d509ba07a2145c0d303b50906276803e846b159c2b280c7899a07ea05fca590452258a033cd17071e1b3c2898651017e3d1c13685df1a2e019c02580010482031a05fc6cf07c900c633d80be802b15ac38085e7046a00c400a832e84eb230c27b423f990a1fbc245837f05e60e6c1ce85d50662033c0e5823e84d72c3c3d4825b8d2202e210cc69114f21ea401f411983920b1c08c8451043104ee1e8813a84af3d0c53c40e7800200fa03ac07501cd094e03a86c0849701d48a5413580ea04d2092c0750249091e03a929e848b01d41c2424380ea455a11fc0751809077603a81dc847b01d4374423b80ea11b2110c0750c65075e03a81d6843701d421a421980ea1662108c07509f5080603a91b083f701d422541f780ea10da0f6c0750b1d07a603a91f283b701d488d41d1a3d614fa0dfcb930d56303a0dec013241e25fa0dac20d1ffd06c60d88fd70c3a405a0d8c6170c323f3a0cfd01f0b2e400a0cec8f90be223da046c1010119066e4b688af011223fa03ac69103361ea403a407783d6074203ac83100ea01dc1b380068337004c3ef858b1049064629c8321203d061e2f0863080a709bc029417f9f9a3f841cb8f3282fb0854017825c82e30804677416f87820404416416b8026044a0b0c1ff10921cfc09181bb02fe451a0abc013014d05562e380b882970f1c4034141a442066c1404139858608244d2413785d21c22098c39b241e0b5c112828b0571039e1bf923d073a0b7c073411983920c0a04fc439013d045621c821882271a444ce410f8d0a096a084c67f026d03be2ef8db5052e1eda073c2f3190a1fbc2ea83310916072c60240ab93e60dfc54540a78b7202ac4c385f1014d02ae0558d1712ca255405880df99ee092a058c5b901be261c05889810be2443447d40b18d2226243ea80b1062e2554070c34f03d902c6058898281bf02c44c1869104862622058c5b911f6030400340afa262187c22a857c815725d43388988814f25d433b8a370d9101c61bf86790d9201962f885b880b308a4695400780b201c40038a51233e004c84a895e800f001c03880131a2e257c2ea89a8800f293c0538071000e0194485823906b23d4a032ca13014e01940758a4a814f170c0328a4a80e3001c11280a7149e01c42e685c314a2292c3408f81181d029e1128059000e3c7c52580a714a2467c33740a7800e08947a386511af501c61128a4f00e2292c0038691181e0a74528407180e2089452685ef14263b0c7a1861f04fe242c24e8879144501c60388059007e029c2738a38814f016401f88c10216089402c803f000e029c1e083c51d46288a053c059098200fa04fc5250eb1016602c8a51013e029c84c89a8814f0164528809f14ad01660cb80070156016204fc09f14a213940038065036a016602c8a4e813f13ac51c4007800e026652886711471001e5248099000e0d4467f8a4f0b92065c1fe803f09ca1f6a003ca490132345c5278a4b000e28e204cc06514960d64120838f077d01c6009895e80cf1a0436782890bbe30f43ca83ad0f4d019634080651af6293a032ce9109ca13cc01f8065006a2922032ce9109e600fc51c835917261aac3d78bbc80b3205452585c30432045451140258d9e1fd2010c379153d006e27887e8802f2e5c68784091a01001e2e481408003001c28b80010bbe1b4c2ab85350c6a265400b8f1f187a038412f86db0ca61c9200bc0070da6177c28b80010aae14d429b810e800f)) (q (ReplayFast.packedGroup 6 0x1e6114880680c3011403080ef1675018602282dd0172291c89c8a86808b24f45238b39002625fc17a89cb06f22a1a00bc049002e2cec022800f166101165238a8706f20124022893d020e01fa022c045148d005e024801716620b842f28b39127a291c0308c0f044a06f200bc5c9009201e400b407f802625fa03cc0dd1671018612a80b880931a4402488e100f201843c28a4680931ea402440798026012434887a912fd018602486910f522a1a02bc05703490156030823e8093004c053800714fe1e1446f4047947e019c522404580262aac4bf4017802625fc43d893c801306e400480490c92191400b805504d216c200bc009002e1aa43588631008a19943318d450656343c2058d24808b002400b86a90d6218b4022804902a6002402486650c9219143318046808b002402486650c92191433180450106011e698832b0b6209a466c4045808a00246a280170d621aa431680490cca198c333832b1a76305c6608d251a1e0b2423f805b0c36034c2018d0107b605942298c55038e08f2022c04500921b6c10681690d621acc23586650cc6199c1664045808a011a02ac0550012005c35486b10c621acc33286630cce0cac40e8d3b19823494680846b0c360212023c0470012005c35486b10c62191435986490c9a192c6998cbd0aa234b46908d0b0c3624441068120808f00241f38d45008a34cc6098d2d1a6213742c9826a808b012435986a90cc6199c27b81650aad00260dc80490d661ad435486b102d205740048bf105ce104420e8be900aa2f9a004c1b9008a1ac400b86b500120d3415c827f02c6198c3338669008e25cc4ef821905e60d8c51a40478372012402286b1002e1ad400482c1069a09a406a807f053205440b481db02c61acc33286a90cc6199c32580cd18a232f46098c8b02ee33b4377922f0aaa0e2c5a191871ab901161378048801301240dc815d02d2076c0b180170cca198c3338009125e01140668d311f1228ba022c6b30d522f545f8855b01b100260ed80490372057435986b5001248440dd834d02c6005c0228bd517ba2f440458397245e2f8a022c1db009206e40ae86b30d6a002490881bb069a011406a809d02d2058c2f686630cce011c045807901b203344b08edd04ae2c0203cd22f03b9011e639817318ee2da44b084e71db9002602481b902ba05a40ed81630d661ad4331866703820734004807918762eac63981a1008e2da203cc6b5009206e40ae81db0d6607040b1807902d2073433186670cd208a41a68973115e25a45d1922f019a0772004c01717aa2f741508008839b198c3338669125e07345f884e71271076e0f081b882c706e4024816303b507860b1804883bb005c6768cbd072e31420edcf1903b63c3c3ad41db8372012435986a902d215520dcc0490cca199c66a8cdd083210346658ef3199d05ce7878c72819b139c5b440c98d222c52024c0490107005c7c440498092005c13b86650cce020c0648b871722356c1d68b89081a2e5a064c083172210645cb40838106032467d82eb1a49032604182ad0cca199c02480170d1617fa041c86f0092033202ac6670cca0f6c35986b100a901e633286630cce3d1457a4055866e1c1a024c049002e1994331866900aa32e4692807902e60774041822916ae0b6c5494083802e012402a8d2503b6098435a86b10192078415c4055809206e40ed805503c21994331866903e601e40b980b904820d342ea8082848305cc33486650cc601e400b822916ae187430b860b198907ce00b8cc118ee0a6c655405583b6012402a81e1869a07ca02ac1b9002e01547c180490d6a1ac415c80c9198231dc6558f850526207469d85a71a350326332866302e603220edc1b9002e09f2045c6650cc619a40458a92837301241308cdd0cc605cc151405580aa09845bf405580922e5c0b986630cca005c5bd8b910c3a2d5c454866900f2034c35a86b104fa2dbc0dc911304520b0415c838d03e62e3419a833908f22e0c5b382c703a6076a024c0550092078412085ab1a4a34ec12f8c7704c2337212fc61b05921994333841b1a020f6c19b84530e522f1a120c0491f0907860248b9680ab012400b8cc08093005c0248b7b084e32e2024c1e100aa186430e8d290b56012202ac05503c10776637826119a90156332866705d610542138d0719f617fc2d583db066e015469484531782077463741e18cca199c5c8861d05d610345c38b8907b60cdc2ff85ab08a62d8402a8b9b16de0776164872882ab16ec0aa41b996de15ec5c340d98cce090476a40cd802e09da045c22912d1020e33286630199012e3488b00802f022c00b80d90096125434e808305d62e1a041c27119aa005c0258271092a1a7415280d88097012c06c808b0cca192432286630b6a0cac17480831712341c136828d03c1020e06c808b081a020c5c8404b8116012a06cc08b0575005e04580170097099c1328b7e802f036433286a90cc61ac40dc8271002e012c1958cdc802f036400b86650cc60774195837705d202e42e5894483bb0ac40dcc1b9011605cc5cb41b981b2022c35986630d6202e40dc827303b9036632486450b6203646a241b981161994331866703710366358808b0d661994331866704ce097c5cd8b9716de05cc06c870703730f6c0dc8b8681b305cc045820d171a199433183370a22) (q (ReplayFast.packedGroup 6 0xc2c0cc82e501ea0b440b083c119b610c406a43b9955603621d9c23d059e008407a8ca302c10ec614b82b90f0a08f205fc1b70d9618ec05f80d487533d8406a43a3837a042c0f941098a46001c1988523075204241d1829b86f20aea084c0130a520ab412082a5241e0bd435d86b706c6490c084829b05610e8e365863907450eae05682cf134e06e21d4c52305d60cc21d1d0a301a90e86863811287330204199439385b61724312438d80260a3a1c5c01305910e261ab80d4870f328c0dc438582c21cfa1bec25b05fa44221bdc01300110d4e1a9900886ef08f401080130572041c089437582461cfc06a872109423a3c0b0437189ce43b21b5c17506690d9e1e480d886c30f24868435f939603521aec113093a0ab21adce17083e363a1aac5610b022f2c2e4830886a7404c27e8f0c869f324411e434ba21e03521a2c34508ba092a1a4c32d025902fe06c85610b02272c05f4345900e0ab40db890503490d0e13585bf16310cee0b0832d07510ce612d85bf01b10cde207901486570ab443d82b082db0ab400083c701b102de00481b7016e044c19089a6816f02dc190839c816f029c00080d90da605b415681ef016e0f1c13b8c3f0aa621cc194416d814e0cac089879703de05b41cf420f836e0194107419589f2065200bc38b002d0cd61b0801686670d7400b421d843a005a0c4c189002d0cc628e8016865b146400b43298a2e005a111c69f002d075624381d481ff03fc12d4077892e01da017c2230125007600e802e830f1b4c0c3427380ce003a129c05b04a500261958113051e0a341bc83290bda178c1398017014e00241cd82d7133d09ce139828e86570354146832d065621f2196c379051d0cae33b82c880a3014406e410f821e096a194c28f059219dc364832186f20a32139c37919460b22107c0d5051a2e0413e831301aa0c8406a8313041e09ca190c06521f6096a18fce8904b50c760008098863302940c0405180a2172406c40e986fe03a41ce431789e20f5218ac2fd0c160cac83c4293821206f2139d08f01b1095e17a82f30459092e15682290561062e0c580168303029c1b785e30576042400340d581aa09cc00985b904960604149424b84e61e14125416f84520c440b7880681ab095c125827306f20e6c00980d50b7108be10b80d88303092c1bc822f0301036634880d885571a4415540bf8d2202fa0cdc6910335035e34880d6833b1a440ce40218d220082088c6910221025e348809685cb1a4417242ed8d220bb2189c69122e50c263489112860b1a445f743038d222772180c691107d0bfe34887fe85fb1a443c942fb8d22130a178c69115b90bae3488e3a85cf1a4443b42dd8d222102167c69116450b363488a3a85931a444bc42c18d22287215dc691151d0ae63488a9e85631a4449042ad8d2225b2152c69114d50a8e3488acc85431a4455e429f8d22233a14ec69111d10a5e34888f8852b1a4445642938d2223da147c69112d10a36348896284fb1a444ad42778d2225ca139c691153909c634889c684df1a4449742658d222542130c6911285097e348891684af1a444a742518d222d2a125c69114c509063488a2a847f1a44487423d8d222992116c691136507ce3488a3483c31a4441341dd8d22208a0edc6911201073634888ca837b1a4446241b98d2224e20dbc69111fd069634888ae83431a4446e41918d22234a0c0c69114c62d7c4d3839d129e07bc1b781310d6e06020bbc69112a217c44a7406580ca044a0b9c727002d058e14b829c82c312ac00b4119819e04620a8c789002d04b61ad8016825706dc00b41218a4e13c40b040ff967a019c5a340d981b22a4a06fc6d319dd036652c80d911de004c3c2899081b32c6c52c867715260de436585310a5e2a4c1bc86770332226c1ce839b0d92033c164824a81ab46cc90740d390c6483a066cff71fe213f478540c181fe1d3205ccd8509fa37c2056ca7b0f5202b2046d20f0502089404640ad8d2229f2004c0090159029600480a48163002409640a98012143a04ec0090609022e0048c86810b0024054408380121af2038c0090cc1018686380a6805f00bc014822c8093146c00b4047a4860a6c1b140258d060a2200bc017010629fa00bc013004a011c4a980171a061b44053404780260094023807112f9011e00b80df002e0094009879d0161009602380550049011e00b80471a2e011c0248025002e063c5708c2b1611012601285c9008e0094042806105b6005c237804917962b7c8698b02809301241e083c707922a8c3728924810b005c1a882510091018600b8025008e11bc1a8839f0736189431080d107020e0c36285f70bf207b4011877f0456091c29c8fd304ce376a012c061004a020c00b806700ea2caa041c7a9002d0186592802506fe005c02488fd0e1d00960128047802e1ea44f5404586f208ba012c01708de011c0228017165624ec0128b24808f01140248b2512760b843e78615002e0b741a7860b202a405c2e19286808b01140308047164a0b6c00b8083000a170c1cd837901c22902041c2db0532005c1a78fd5113e038409590230bee0642023c045165e220c00b80e1166a011c0608b3680c311bc00b40459a2e005e348804500c22cc459d85c9002e2adc1e38082808b01142f182e90c6a1b4c596408397962ce203fc2290295) (ReplayFast.packedGroup 6 0x45677880d482130efc06c410787ce041c19c4027804e03642e48115021104e638480c8822b045409b82b902d61e1414b4115853a0aec00987850011042618082e90e12001a081c77f044e08ac04681030485025e00290b50255009e1f3809704b6009c083c373027e0d3480c402787ce025c12d8005020e3fac08a81090a4a05a40ae8026822b09a4084cdeb081e40fa083c0d9071e09641c885b30022035487f8ca4812f0fbc04b82cd07161e1405640dd82020b4206bc005054209442f8829d0d8e14ac1758261008e022422f40d397960f1c15040b785d60ad480940af855a092c403404982c20122052c32d02c24292043c1150009019617e860b04b6001409785a3042a036419c831521120fbc20585c1059d012e13282a301120a5a024c32d06a1011e0b0834880870bac3634021865a0584043400f80260c22002c00f000a0084025816b060a0dc4167403185fe0a4a010c0050042004c14782fb05020b02010c00f000a00840188043008e004c0324047808e0de4366852b008b004c05b404381aa01142f8810b062201241bc838103ba2a5c3e681031d5a04cc31f80430bae0e9421f81fb21fa1d3c48c863b0e760614363408d85be07c41cf40498d9218ec54b404581aa06f40ce829f06f21f641428e5d0d9a05d4024842b07950086010803183e6004c10c800503221e1413b402181aa00142f8802103ba06f4009828d152e0e8c4e287cd0206190417b80310266010c1e181f70c461d2c09c4031897e0c3c31f88188043001401081cd18ea0e32010c00501aa0de443e86770342004c17640058026035404680450062042400282ad04820ac41b7801586f20a9a002c00501b200842f885c9015d0016010808d008a00c40848005055a090415882850fb205d42f3818f079e307c19940058be20424052800506f2397436482b70d9a10ac31d852b06d60d92002c005047e08e400a40a58be22e62046c0450062008416e821904be0a941608013051e483c11280d50be202345cc80158bce17c41b78eb5065e303c2ae801507821efc0fc81b4811b03642e48fc0808b011401882a50042042416080d50be20a0c85085d90bb6240c31f842b0a560dac1b440458042003c01882db07360de412082db07360de424e82ab1cb100c60098031008a0234004404581aa00c401080a501a6011406b8561045d035e01880210be205ea069c0d504aa096a052c0d5001e04440bb81cf006209bc00981b705ea011410b81b901b2128c33b909080630b040078021008a00c411f82ab014a085c06c83011e85029615582c11e86170c12d403185c20364007802101aa0c0406e4021801e05ac00782b9047a008405282a30502483c11281bb0061029611e82f5020e0d8c90791b704c9011609f800f014a011412b80d703ea076c06982bc83b7011412b80a5027e035c0ff835f03b507fe12b813f00ea07d61af825e81af04fc00780d7057209c433c81c58d92061e2f880d481af04fc052804506de042415340d381a60992052c045001e08f416080750459011e009828c808b0e34007801302260ea413e400f8026003c05380a5001e035c022920f05ea011c13040d7801e001a022c00f000e01141eb80a4808b00fc007c0a50026035c13b800f04de07cc02283de801f035c009827700020364007807881af0294007801301ae02fe14683790012000405f852b016d035e05280d7001e18541bc81c50fb205d40fa810b07a6061a0fac4bf18ba128431c8329216a005a0e2c00101b218540cc920f0452061e17a895d24861f641b180cf038a0b0c171875703e9035e00781b3047e000406b40a58576000406c8013051e0b0410c800f014a04fc13886a30cf209fc36485ed0742000406c82250452097c1748909030e073466182a4814b000406c82c100260a3c10c800f18ea0a0490781cd020208a40ff825f0fd60d3405283db199906d6295817281cf000415d40d780f20362007c00f043206d415d400f8026035c00781f304ee011413781f301ce0ee2007c0d70792003c06c40d787ba035c1b383c1055d0f4e0de83d305ea011a1b3c1b501ad0abe00980a7053a098468c89c501b2089478941b580020d9a06bc3dd002609bc13b803f0002036443d8c3701ae00041e0834d055e101c20c81b50df90f76009800907ba07cc1efc78503210f5e00980090502004c00485e307ad0f7600980090bc60f5414083d782160de4098c2ff02610f560d9800687a7483c1d18310810f021c1e743518ee20cca018c04b059e20845ba90d101b20f0472b80d50062096a0fcc43103f23b92168c3c105a1063e2f3876e81c30d441e98ddd1282340c35686ab06a2063c106901508363fe434e83ad223a02d407043d39a061ab43558351031e001419b83d31ba6375c10684191ba20eb4070911c87a7001468186ad0d560d440c78421084e3fcc7ff83ad042a0834070c3d308e2013c07085fe87a71b9c60783da866f0cdc20a840d1bad0cde19b8ddc879f0ccc79d801681af035c02a82fa879b08a413043cb8a560cd21e2cfdf08123f821dfcbcb01a903ce793908309fa41ea043c0f30ee2021c45843bd9c0e13f470743a1936203521b6c013074106ee06a81bb06da0dbc0898265047a0bd401089ca83770ae408081ff0a4606ec0ba823d00421a6415e87d90c8e044a172c2a30202)))) (q (q (ReplayFast.packedGroup 6 0x13600d8031000a0cb40b0812b06661c6c2a44045800a006c0b0800f008a0f442a44045800a006c19681610062011419d8051031605cc199848f01e206b402680f5103d0146002800f00360cb40b0804904650116002801b065a0584022804980fa0e62022c005023608cc0074033859e0e241514031810e003a017c005001e170c18f401b801e006c16686770a5a1b1c18e82aa8037003c1bc87ad05920eac0528273034100563c28006801f003c00d80070026483c053400f81b2003c01885c90036005406482511946004c01783cd014d005600d8015053a004c0538785013100c600a801b006100be00982230631003e00d800f01b2034c06a402782c2016200dc01b0366009c0b480d90222003c00a837900fe0902013c01b000a2294009801b0da6001428f8015005e009c166867709e222ca017c015001e05b405f40278036005400787850212178c098401b8026006c00a80d9008a00cc1bc802f004e029414a4045802a003c06c81b706ba0e4c0894033801e036411f824106020f1c5fd401b800a0024049801500f2005400780d90f0a090418083c7077d00561608013051e005403581cc802b001400a80930575005606c825f0582004c555828e801f003c00a801b00630de4003400f803600cc175800f015a14cc0614015802a004c02280330036019401880070f5a0682022c01b014d00ce00d81570036001c00d829b003600cc33b80c88067025c0ba922080630294003401b806200cc00d403186f600c2019c045002a01840328079069600ae3c282cc803700c400280130012006c02280d902c2011c06a842b22620164155401b80620014295804900360dcc0198013067600240808c18803700c40028049008a149406c80130012006c0b0833b063604041e080d517960a04180401b802a01140328079002a00c402280d90a5600240308065000a1724024801b005617a4292877f011a0894028849b150a24c402a86af04fe0afc0c9809505ae018a032c0ad039a26141604063873604fc4448cfd00c90156018801501b20114004800f00c601e463e82cd0cee12a486e80550d960e0410f4063839a31f4160405180620114004805100c300141a783b280a303642e48114809313c4002401b800a04bc3e48013003500ce87a81eb0ae100ae0228005001e152c09786d90056193c32b803312ee16bc18a402b800a00c42f48525002a2a1418b802b0a9604bc36c852b008a003c06a8315009202744f480508093077c2a680d9000a17b409491310ae210ac0244051813a04fc36540338066123c8cb4045826e00c6009803100a20a3c164816900890146018800509e2005429280d901aa01442f086d3186e1ec40b880630202082c07a405180620364114800506aa03741884031836e097c00a82950f0a08fa00ac031002a0dea018c0d50062005406c80130626083c0d5908e8063055c00ac02f002a0c2c00280d901aa00c40c0805106ed00c606c800706f200c45558386806300140b08549078238f41304015802a00be0908004802b0b0406c80151556097a00ac533015a0c2c00784e1044602140c086d4801f02bc017800f00c20dbc01882bb000a149c00a40af800a003c0498060805f001c0078061000a00bc1ba824080c30364018806104521dfc203880680c3003c002812104c100c60188013001206da018c013001e0014090800f051a0a3c1bc8005059203642938060801f004c007800900620734160806b800a02b44c2816100b20aea018c00f001201ac2f18031001e00243c2800f07aa01ae00780d900d6004c00480790f0a08f416680550cee08b405782ab0d9102be06c837307020e0c057825907ce0fd467e40a582820e7203cc1a1052e06f433b8379038901ae00280ad039a0b044c2816105760dec02cc8050009003e00780d9000a01ac03c80c500b202b40e682b9054a004c147887b0452029415486190a290166009805906f206f202cc0d90642016408380d4818b044403540af80be096c0aa83f307e2040a03cc06b001e036403c825f07020e0c00982b104be185400281b702960f1c057839f03de037c13040af8562017c0578463068a120406240af80be11ec145407980d6003c06c8005015e068414f8013034a08a4052830d00f21404296835705f20bdc22c850301b6203a057c00f01b204e40ae8013015d057600780d90026101c195413981b20f1c06c8905081a0efa035c06b001e042608480d9000a04e405681cd054a19dc65180890d9614ac1e380470856118209cc0d9000a0114064801309e205bc164404581b2001433b8ca30d960cb40b0852b218e0112084c00504be06e41ce867703de1b2c130852b12cd01ae007806a804f001408482cf1946009a084c005134e02b4651832d02c2431c1c6406b81b2035408481b900d60992084c107134e21f433b80ac820f001415182cf06ae009e196816106d9003e06c8005004e041c084813901aa0574167800f02d6328c052415d8b92430209cc1b90cee05dc3644109820e009c084825f03720e6c33b82d70d9207a41304109804e041c06a80d902121584002852500262704030cca302c20182084c0ad07360b5c09c410782ba100c083810882bb0574083802701b205a443d80d50ac22704130416980260c84147415d820e009c06c815d04ca21ec0b5415d820e) (q (ReplayFast.packedGroup 6 0x439400040479a060002022cca10001010e3ba800080830ff4000403989ea000201bc683000100c63408000805f1b3c000401f8512000200bc4f30001003e1ac80008017005c199848f0a7d000e000800301c2002c7ff800f1f9e00e40178023058a000c192801f0062054c0af8edb00a63acc07281d521ce404a005c00100060c940178023003e00c427a820d2012003c7e782c50072002c6eb815302be059476d80531d663cd407282cb038e08ec241901280170004001806901c1000e0178023006201040a9815f02ca3b6c7598f3500061644126838f1fc9000e00080310082054c76d81651e6a071c80a800f1f9e00e401b802f004613d4023821320123ffc2408597001601240014041801e00bc13d400f800200bc00f803109e609b46eb9015001e10847f9911d075a001c6ad403788ee3f3c01b91eb1fc900de01c802f00460b1402e80310082084410086eb001a3b6c0a98149029e375c75980371e69010601881d303923b6c0a78f34807300c406580cf02ca3cd2001c02f00460b14018822103da000c506824702a6375a017c01f04c6375c0178259202a003c21080391fe6405c34e86db23d6404c3628fe4805f000413180e104c605f4007401f8002007c19f8d17008a0004018802f02a63b6c0af8eb301ca3d3c02081651e6a071c00f8d17067e13d40118207008e40240218fff074e04941298fe5009313740e89012808700040118031005e054c00f90151a2e0cfc27a89b50426405c8f58595141a27ca017c04304f1007e00f824904f200bc8048f4f003e081c02e803102a6057c0b28edb1d663cd40e3804101ca01247ff83a7024a086c1298fe50e2613740769013064a0e52024c0010092405401881531db6057c75980e51e9e0104036806f005e402400f820700ba13cc02581bf0bfe3fcc177857b074a0a64063404b800200c427989b50ec6447480b832700663fca024c1d9003d00be106801f049200bc023c001006208347ff84f3202a0cdc0238597080e054c0af816500da39d41358ff31db63acc79a87e507da0fa42298c66805f04f42d9401f80460004021801f037e405413380311e9e13d40178ff30af6101c7ff803903622d02017c0010d020964018806d09e6335c009808b1071007e000804304ce3f3c01881651e6a033c0a98edb038e057c759805b202a3d3c02283251a0603b4356871323164764396801f1cea011c8048049223a3ffc2408287026a0b1c80b8fe5107648940174049808e1ab43558fcf0062059479a80cf02a63b6c0e3846b24ea079a023c001006213cc401820d1fe6101c7ff40458002405401884f302fa3ffc2038ff30ebe0972021c0011bae00c427980e1202a003c210817d1fe61a040df83db0bfe144c02786ab0d5a1c1a018c00107fa00c4808911d1fe6107480a403382c60f241dd4031a0223ffc2089014805f0d4c19a402b807e1ea40004027812200fa010c6750cee09aa00ec159084e10642068dee8037006c00e8021004e10841de8d8a804f415427e8f1a8043109c20c80b8803b007421384191bed0076707842120b5006e1ad8871083603ca00acffb202e100c803400f866e308a004c1970001001e000868117261e0c48e400593c6309c58940018026006c004800f000e00042ba800501aa005422982e1013e0ec4080802f0be20c440998281061e188410482c1037a18ec43e839700ad005606a801b0012001c0028015015a0a941608357004d00560038005001e006c00085e7002a08f4166824105560d2c24e867705e2088c30f85c3021d005600d80070012003c00085e706f23b64607837c800f0014003808105ba0b9c08f81e10f5a011a003c0130036003c077801b0012007400780050daa0c0c00a800706760bac15a8d2320fe141c2998033069600ac0d04007803a003c0028123022e00c41e884cb00420c0c36a801b001e179c17582b5032a348c792808305fe05e40034031800a049c00781170e9a040400d80090bce2f141914015803a003c00d85e7000a00c409d8015099208dc3e5401586061b5400d800f0bce001402183c1098e0114111808305fe006c00480150575011636a801b001e179c17582b51a463b2404182ff016e059c7a087e70541010e0078005003605442d281af05fa010a018c01b0472003a00ec01b001e00147ca82311cc208e413a401b8026003c00d801d010e0a9200ec01b001e039c06a801b04be0ae400280ad0cee0a3c79e83570a5604ac0a682c08037003c002801b065a058401880450092000400e804d06ba014424e8265052e012c17281a302ea0f3a028c031001e0124000800500360584026805106b901360188049000a006c0b0804d055a014602c8240809b01540188049000a006c0b08045009a0224028819a80ab003c0248001008a0a5414b81871cb1014602c823e809b0124002801b02c20cb423183c1192d0126053801b0062003c002832d02c201248da83cf02ea1f6400340498062011400d8049001e177c00281010622089409d80210009012601883030062032406a80450cee035a022c01b008a0014007832d02c20124026818b01c6174400d804d031200c4002805100c2048c002832d02a20704752805480c3006c002800f02c209cc0268045034e06a419d81650f7207f43c04055801e001474f8541008d0146002801b0709) (ReplayFast.packedGroup 5 0xbc00f86ad008a1e1c0a280bb07b2006e106869d00360cd2022c009008200f4018801f0d42005c01780f701f202a40388569003201ac02b8064807b00bc0be83d8805f00240a98040805b083401680f900321b6400d821c801b0854109802d01760512004c009005e003402586ab0ad20d1c01e86db0d5a083401886a1008a010434e80b507ee08cc02c833507ce1394270403d80120034022800704c60f62006c009008a08e4017806300ea0034020801700aa13940098203042a0edc00186b70d72179402e80b3014e08142548c0d007d003603a8041008a0594131826d005e008c001806708fa01fc03c83ef007a3b5c417800d03ad01e6022822500c6004c03c407f808a01d4131822500c6002402a801323d618440478079814e17544f9406780ce0e5480f840d2005019e0208009008a01d40b2826304da015403180791076023c54580ab00ce05fa03cc04500ea098c01180631fd2067c055407587b20024022823900aa05f41098a5504f501160208009008a0cbc0318017078200bc02084e521a200fa022c009005e010427286ab003e194419383c1002e4344015402f815a00240178051044a018c00989750baa278a017c26b001201540318b1313c617dc2e1837f1fd60114811400980c60016004802f00ea09ac00280ac80eb018c017807f00120104010801309ca01d40538079168e00d459e407987de0d840418b41110e34542e185f701d6043408285d5046a167a03ac075151100be03f804100c6139401780ad06c22a22017c07f0012004c04383c9005e01e413585bf179616e203cc291008100be020807f010e0f2403c800909ca434413585bf02b6021c020807f0792002427290d104d616fc5e581470092193c0178935010a224c46c408780c627c40318013014e0dfc02486530c2a018c03c80090fde2c3407f8d151ab20fbc013833100ba0e3c7f0407f80c601e401f406182fe100c0304075808213941b0400980821394031804f001200fc0418013014e01d403f408393ea00d44f84075807e042c1798083006a01d45444083911e2a340748b1280ff004c0538cbb008101e600b804080d73fe47f784151ba1019e2068fea80cb0f146e7406380720102030cfdf1f960e5c79840418082000a022d1eb0c2101060208045223a0184211840b200901860208045223a1eca022c045008201847fa84032002084c36f849523d64632030c0450082105c2058fef042647ac2058fef092a124c8d6405d841a1b7c096405981fa03ec038405789be0f24268400181c20002012c02500010156033800080a306fc000404f867e0002026c0a10001012e5c980008093))) (q (ReplayFast.packedGroup 4 0x1b7c0a9801d02ca001401b80491076000c247847701760ad43178341175e014c1338043004a1ab419980b1033200647eb8f3902323fb2001c041000a00dc40f8003023e02f4078853f0386050c0f2862f06822ebc00e8307002201b413382b3004a1ab404d83af002a006c0308244802300141928ddf1b22373c6b48d8108fe034416a811c8013002400280370092182a004c00500820c94008801f02a6014c1318165004643d4109808f000609ac0398009049e0b4c06881ed0396071c76f401f80020012008c0050022000416b80050082054c133833d06e643d4109808f07362a2a008c005006e012402080110032377c7eb902102a6057c0b28ee11d6e3ce407280cf004a408c356801f042a0edc02e81b11e7d007e0028ee120420c94803807303aa02b416c8342803b016c02f8ed680373f5420c8fca803300440208005006e012400b84e502c600cc1dd80350f7612ec25183428023001401b8041008e000402186ab02a601b40af83fb068244a491280c0801b1ab442140099e663cdc26e8ece800b0024020803900aa0012004c0090022003401783d8802300f40208017005e0024003801b0b6600440a280030032007200dc009008200c400f86ad121a00f40038017005e00b43c381450176006a01ec009014600f40188009121a) (q (ReplayFast.packedGroup 3 0xc020800702a6057c0b28005008e09640069225175d001e0018007009e01040098017002200ac00a800911da042c4c740098082005c01583c90082000c0a980170012001c0028037008e0964036806f213a06343568b0b175e3a34663807703c60ed42ff80cd00150056001804f0082005c008802b000e13943b98b40802301040018017000e139400980a7007e00d401387f8800f014413180068013000c002800904b2001a004c04102ca057c00b800900fa00a403d808109a6060c22d84430f3100260018005006e0964036803a8007001400180690001000e0028001001214ac001837300421b2a001c0410012) (ReplayFast.packedGroup 0 0x1e001402680050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37504 : (runProg 6 (evenMask 217) (s37504,get4 s37504 0) p37504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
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
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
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
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h48 h54 h58 h61 h63 h64 h76 h84 h87 h93 h96 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37504 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4364,(R Z7750 u28 28),(R u1 Z5 1)⟩,⟨(R u76 Z802 76),(R Z5499 u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1817 u107 107),Z6184,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2842 63),Z6866,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4636 u117 117),(R (R Z7844 u104 104) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1025,(R Z5627 u96 96),Z1025,Z1025⟩,⟨(R u7 Z1990 7),Z6416,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),Z7006,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,Z5220,Z440,Z440⟩,⟨(R u121 Z1270 121),Z5786,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6622 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3385,Z7331,Z3385,Z3385⟩⟩,⟨⟨Z621,(R Z5397 u48 48),Z621,Z621⟩,⟨(R u63 Z1562 63),(R Z5992 u28 28),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6769 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z3754,(R Z7607 u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4412 u93 93),(R Z7767 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R Z5534 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1834 36),Z6240,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6888,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z298,Z4700,Z298,Z298⟩,⟨Z1088,(R Z5708 u107 107),Z1088,Z1088⟩,⟨Z2083,Z6468,Z2083,Z2083⟩,⟨(R u126 Z3195 126),Z7070,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z478 76),Z5266,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1339,(R (R Z5812 u107 107) u117 117),Z1339,Z1339⟩,⟨(R u126 Z2388 126),(R Z6674 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,(R Z7381 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z663,(R Z5420 u93 93),Z663,Z663⟩,⟨Z1659,Z6036,Z1659,Z1659⟩,⟨Z2651,Z6800,Z2651,Z2651⟩,⟨(R Z4096 u48 48),Z7642,(R Z4096 u48 48),(R Z4096 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4464 u96 96),(R Z7790 u104 104),(R u1 Z43 1)⟩,⟨Z908,(R Z5561 u93 93),Z908,Z908⟩,⟨Z1898,Z6304,Z1898,Z1898⟩,⟨(R u57 Z2947 57),(R Z6922 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4972 u48 48) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1128,(R Z5739 u117 117),Z1128,Z1128⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6526 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u63 Z3229 63),Z7148,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u76 Z522 76),(R Z5293 u48 48),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1390,(R Z5840 u48 48),Z1390,Z1390⟩,⟨(R (R Z2452 u107 107) u127 127),Z6714,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3503,(R Z7480 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z704,(R Z5438 u96 96),Z704,Z704⟩,⟨Z1712,(R Z6082 u104 104),Z1712,Z1712⟩,⟨Z2671,Z6823,Z2671,Z2671⟩,⟨Z4245,(R (R Z7680 u104 104) u116 116),Z4245,Z4245⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4584,(R Z7815 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z998 84),(R (R Z5581 u93 93) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6364 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2964 121),Z6964,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z386 u104 104),Z5034,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1203 u20 20),Z5765,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2210 u171 171),(R Z6566 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3323,(R Z7256 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5336 u93 93) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1464,Z5954,Z1464,Z1464⟩,⟨(R u57 Z2512 57),Z6745,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,Z7572,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z742 71),(R Z5473 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1762 u100 100),(R Z6132 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2812 126),Z6848,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4308,(R Z7734 u28 28),Z4308,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4380 u93 93),(R (R Z7754 u28 28) u104 104),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z5504 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1822 36),Z6200,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6871,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z267,(R Z4652 u48 48),(R Z7851 u116 116),Z267⟩,⟨Z1044,(R (R Z5632 u48 48) u96 96),Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R Z6432 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,(R Z7028 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z458,(R Z5227 u93 93),Z458,Z458⟩,⟨(R Z1282 u93 93),(R Z5793 u107 107),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2334,(R Z6636 u104 104),Z2334,Z2334⟩,⟨Z3412,(R Z7353 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z629,(R Z5401 u48 48),Z629,Z629⟩,⟨(R u63 Z1568 63),Z6002,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2608 u116 116),Z6773,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3854,(R Z7618 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4428 u96 96),(R Z7771 u104 104),(R u65 Z30 65)⟩,⟨Z882,(R (R Z5538 u93 93) u117 117),Z882,Z882⟩,⟨(R u36 Z1838 36),(R Z6256 u28 28),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2913,Z6892,Z2913,Z2913⟩⟩,⟨⟨(R u7 Z317 7),Z4721,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5715,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2095 57),Z6484,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3200 126),Z7075,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z482 76),Z5271,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1353,(R (R Z5819 u48 48) u117 117),Z1353,Z1353⟩,⟨(R u126 Z2394 126),(R Z6686 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3469,Z7392,Z3469,Z3469⟩⟩,⟨⟨Z680,(R (R Z5424 u48 48) u93 93),Z680,Z680⟩,⟨(R u1 Z1677 1),Z6044,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2657,Z6810,Z2657,Z2657⟩,⟨Z4112,(R Z7649 u28 28),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4528 u48 48),Z7795,(R u65 Z65 65)⟩,⟨Z917,(R (R Z5566 u48 48) u93 93),Z917,Z917⟩,⟨Z1919,Z6320,Z1919,Z1919⟩,⟨(R u121 Z2951 121),Z6926,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4987 u96 96) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),Z5745,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2177,(R Z6536 u28 28),Z2177,Z2177⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7164 u104 104),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z576 76),Z5301,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u84 Z1422 84),(R (R Z5848 u48 48) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2486,Z6719,Z2486,Z2486⟩,⟨Z3519,Z7503,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),Z5454,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1726 36),(R Z6096 u116 116),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u36 Z2678 36),Z6830,(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨(R Z4264 u96 96),(R Z7687 u116 116),(R Z4264 u96 96),(R Z4264 u96 96)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4596 u48 48) u107 107),(R Z7823 u104 104),Z141⟩,⟨(R u84 Z1004 84),(R (R Z5601 u48 48) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1969,Z6374,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6973,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z5040 u48 48),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1221 84),(R (R Z5770 u48 48) u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2245,Z6580,Z2245,Z2245⟩,⟨Z3328,Z7287,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z592 76),(R Z5350 u96 96),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5964,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2535 121),(R Z6754 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,Z7587,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z749 71),(R Z5479 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1767 36),Z6142,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u126 Z2818 126),Z6853,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4328,(R Z7738 u28 28),Z4328,Z4328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4390 u93 93),(R (R Z7759 u28 28) u104 104),(R u1 Z17 1)⟩,⟨(R u1 Z828 1),(R (R Z5513 u93 93) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1826 36),(R Z6216 u104 104),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R Z2876 u87 87) u127 127),(R (R Z6876 u104 104) u116 116),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z271,(R Z4664 u48 48),Z271,Z271⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z5639 u96 96) u117 117),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u71 Z2019 71),(R Z6444 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7056,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z462 u12 12),(R Z5237 u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5798 u48 48) u107 107) u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2345,(R Z6648 u116 116),Z2345,Z2345⟩,⟨Z3422,(R Z7359 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z647,Z5406,Z647,Z647⟩,⟨(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127),(R Z6010 u104 104),(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127)⟩,⟨Z2613,(R Z6783 u28 28),Z2613,Z2613⟩,⟨Z4060,(R (R Z7625 u104 104) u116 116),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4443 u48 48) u96 96),(R Z7777 u104 104),(R u65 Z34 65)⟩,⟨(R u84 Z892 84),(R Z5546 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1879,Z6272,Z1879,Z1879⟩,⟨(R Z2928 u104 104),(R Z6896 u104 104),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4952 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1113,(R Z5722 u107 107),Z1113,Z1113⟩,⟨(R u121 Z2126 121),(R Z6496 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),(R Z7097 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z486,(R (R Z5278 u48 48) u107 107),Z486,Z486⟩,⟨(R (R Z1363 u28 28) u155 155),Z5826,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u63 Z2420 63),(R Z6694 u116 116),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3475,(R Z7445 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z686,(R Z5428 u93 93),Z686,Z686⟩,⟨(R u65 Z1694 65),Z6056,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2661 u116 116),Z6814,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4216,(R Z7655 u104 104),Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4548,Z7799,(R u65 Z69 65)⟩,⟨(R Z941 u20 20),(R (R Z5570 u48 48) u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1923 u117 117),Z6334,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2955 121),Z6937,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z5012 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),(R (R Z5754 u48 48) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,(R Z6544 u28 28),Z2187,Z2187⟩,⟨(R u126 Z3302 126),(R Z7217 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z580 76),Z5310,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1430 76),Z5855,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2501 u104 104),(R Z6726 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3545,(R Z7527 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z720 7),Z5459,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,Z6110,Z1746,Z1746⟩,⟨Z2732,(R Z6840 u28 28),Z2732,Z2732⟩,⟨(R Z4280 u107 107),(R Z7693 u28 28),(R Z4280 u107 107),(R Z4280 u107 107)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4608 u107 107) u117 117),Z7827,Z194⟩,⟨(R u84 Z1013 84),(R Z5611 u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1974 u104 104),(R Z6384 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z3021 57),(R Z6993 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5047 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R Z5775 u117 117),Z1235,Z1235⟩,⟨(R u76 Z2281 76),(R Z6596 u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3357,Z7298,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z596 76),Z5377,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1547 u93 93) u96 96),Z5976,(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨(R u121 Z2548 121),Z6758,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,(R Z7591 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z772,(R Z5488 u48 48),Z772,Z772⟩,⟨Z1779,Z6154,Z1779,Z1779⟩,⟨(R u63 Z2827 63),Z6857,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨(R Z4336 u107 107),(R Z7742 u28 28),(R Z4336 u107 107),(R Z4336 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4404 u93 93),(R Z7763 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5517 u93 93) u96 96) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1830 36),(R Z6228 u116 116),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2885,Z6882,Z2885,Z2885⟩⟩,⟨⟨Z294,Z4684,Z294,Z294⟩,⟨Z1076,(R Z5645 u96 96),Z1076,Z1076⟩,⟨(R Z2024 u104 104),(R Z6456 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3120,Z7061,Z3120,Z3120⟩⟩,⟨⟨Z472,Z5260,Z472,Z472⟩,⟨Z1331,(R Z5804 u107 107),Z1331,Z1331⟩,⟨(R u126 Z2380 126),Z6664,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3428,Z7369,Z3428,Z3428⟩⟩,⟨⟨Z652,(R Z5412 u117 117),Z652,Z652⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z6024 u116 116),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨Z2626,(R Z6791 u116 116),Z2626,Z2626⟩,⟨Z4080,(R Z7633 u28 28),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4452 u96 96),(R Z7785 u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z903 84),(R (R (R Z5552 u48 48) u93 93) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1893,Z6292,Z1893,Z1893⟩,⟨(R u57 Z2940 57),Z6900,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4964,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1124,(R Z5732 u48 48),Z1124,Z1124⟩,⟨Z2145,(R Z6514 u104 104),Z2145,Z2145⟩,⟨(R u126 Z3208 126),Z7137,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z5283 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1375,(R Z5833 u117 117),Z1375,Z1375⟩,⟨(R (R Z2448 u107 107) u127 127),Z6708,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3495,(R Z7452 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z700,(R (R Z5434 u96 96) u107 107),Z700,Z700⟩,⟨(R u65 Z1701 65),Z6070,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2665,Z6818,Z2665,Z2665⟩,⟨Z4232,(R Z7665 u116 116),Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4568,(R Z7808 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),(R Z5575 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1931,Z6348,Z1931,Z1931⟩,⟨(R u121 Z2960 121),Z6942,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5025 u107 107) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1191,(R Z5758 u107 107),Z1191,Z1191⟩,⟨Z2202,(R Z6554 u28 28),Z2202,Z2202⟩,⟨Z3318,(R Z7251 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z584 76),Z5324,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5863 u117 117),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2505 u104 104),Z6732,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3550,Z7538,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z733 71),Z5467,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1758,Z6120,Z1758,Z1758⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6844 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4296,Z7717,Z4296,Z4296⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4624 u48 48),(R Z7832 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5615 u96 96),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1981 7),Z6400,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6998 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z428 65),Z5054,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),Z5780,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2295,Z6608,Z2295,Z2295⟩,⟨Z3376,Z7303,Z3376,Z3376⟩⟩,⟨⟨Z609,(R Z5388 u107 107),Z609,Z609⟩,⟨(R u63 Z1557 63),Z5984,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2564,(R Z6762 u116 116),Z2564,Z2564⟩,⟨Z3689,(R (R Z7595 u28 28) u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u76 Z785 76),Z5494,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6168,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u63 Z2833 63),(R Z6861 u116 116),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z4350,(R (R Z7746 u28 28) u116 116),Z4350,Z4350⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4371 u93 93) u96 96),(R Z7751 u28 28),(R u1 Z6 1)⟩,⟨(R Z808 u96 96),Z5500,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u36 Z1819 36),Z6188,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u63 Z2843 63),(R Z6867 u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z247,Z4640,(R (R Z7846 u104 104) u116 116),Z247⟩,⟨Z1032,(R (R Z5628 u96 96) u117 117),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z6422,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),Z7008,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z446,(R (R Z5222 u93 93) u96 96),Z446,Z446⟩,⟨(R u121 Z1271 121),(R (R Z5789 u48 48) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6628,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3386,Z7332,Z3386,Z3386⟩⟩,⟨⟨Z623,(R Z5398 u48 48),Z623,Z623⟩,⟨(R u63 Z1563 63),Z5994,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6770,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z3756,Z7612,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4413 u93 93),(R (R Z7768 u28 28) u116 116),(R u65 Z27 65)⟩,⟨Z859,(R (R Z5535 u48 48) u93 93),Z859,Z859⟩,⟨(R u36 Z1835 36),Z6244,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z6889,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z309 7),Z4704,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5709,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2086 57),Z6472,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3197 126),(R Z7072 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z5268 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1340,(R Z5814 u107 107),Z1340,Z1340⟩,⟨(R u126 Z2390 126),(R Z6680 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,Z7382,Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5421 u93 93),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1663 1),Z6038,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2652,Z6806,Z2652,Z2652⟩,⟨Z4100,(R Z7643 u28 28),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4516,Z7791,(R u1 Z45 1)⟩,⟨Z909,(R (R Z5562 u93 93) u117 117),Z909,Z909⟩,⟨Z1899,Z6308,Z1899,Z1899⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6923,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4975 u93 93) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),Z5740,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2164,(R Z6528 u116 116),Z2164,Z2164⟩,⟨(R u63 Z3230 63),(R Z7153 u104 104),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u76 Z525 76),(R Z5296 u48 48),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1391,(R Z5841 u48 48),Z1391,Z1391⟩,⟨(R (R Z2453 u107 107) u127 127),Z6715,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3505,(R (R Z7481 u104 104) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z705,(R (R Z5439 u96 96) u117 117),Z705,Z705⟩,⟨Z1717,(R Z6084 u104 104),Z1717,Z1717⟩,⟨(R u36 Z2672 36),(R Z6824 u104 104),(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z4248,(R Z7681 u104 104),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4592 u107 107),(R Z7817 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z999 84),(R (R Z5582 u93 93) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6368,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6970,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,(R Z5036 u48 48),Z387,Z387⟩,⟨(R Z1205 u20 20),Z5766,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2215 u171 171),(R Z6568 u28 28),(R Z2215 u171 171),(R Z2215 u171 171)⟩,⟨Z3325,(R Z7273 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z589 76),(R Z5338 u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5956,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2518 57),(R Z6746 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,Z7577,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5474 u48 48) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,Z6134,Z1763,Z1763⟩,⟨(R u126 Z2813 126),Z6849,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4316 u93 93),(R Z7735 u28 28),(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4384 u93 93),(R Z7755 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),Z5506,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1823 36),Z6204,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6872 u116 116),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z268,(R Z4656 u48 48),Z268,Z268⟩,⟨Z1046,(R (R Z5633 u48 48) u96 96),Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z6434,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3079,(R (R Z7029 u104 104) u116 116),Z3079,Z3079⟩⟩,⟨⟨Z459,(R (R Z5228 u48 48) u93 93),Z459,Z459⟩,⟨Z1288,(R Z5794 u107 107),Z1288,Z1288⟩,⟨Z2336,Z6638,Z2336,Z2336⟩,⟨Z3413,(R Z7354 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z632,Z5403,Z632,Z632⟩,⟨Z1574,Z6004,Z1574,Z1574⟩,⟨(R Z2610 u116 116),(R Z6774 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3866,(R Z7621 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4432 u96 96),Z7772,(R u65 Z31 65)⟩,⟨Z884,(R Z5540 u93 93),Z884,Z884⟩,⟨Z1871,Z6260,Z1871,Z1871⟩,⟨(R (R Z2925 u104 104) u116 116),Z6893,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4724,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,(R Z5717 u107 107),Z1103,Z1103⟩,⟨(R u121 Z2115 121),(R Z6486 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3201 126),Z7076,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z483,Z5272,Z483,Z483⟩,⟨Z1355,(R Z5820 u48 48),Z1355,Z1355⟩,⟨Z2401,(R Z6688 u104 104),Z2401,Z2401⟩,⟨Z3470,(R Z7393 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z681,(R Z5425 u93 93),Z681,Z681⟩,⟨(R u1 Z1678 1),Z6046,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2658,Z6811,Z2658,Z2658⟩,⟨Z4116,Z7652,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4532,(R Z7796 u116 116),(R u65 Z66 65)⟩,⟨Z928,(R (R Z5567 u48 48) u93 93),Z928,Z928⟩,⟨(R Z1920 u117 117),Z6324,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2952 121),Z6928,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4989 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R Z5748 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2180,(R Z6538 u28 28),Z2180,Z2180⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R Z7165 u104 104) u116 116),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z577 76),Z5304,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u76 Z1423 76),(R Z5850 u48 48),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2487,Z6720,Z2487,Z2487⟩,⟨Z3521,Z7505,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z714 7),(R Z5455 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,Z6100,Z1729,Z1729⟩,⟨(R u36 Z2680 36),Z6833,(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z4272,(R Z7689 u28 28),Z4272,Z4272⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4600 u107 107),(R Z7824 u104 104),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1007 84),(R Z5606 u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1971 u104 104),Z6376,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3018,Z6975,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),Z5042,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,(R Z5771 u48 48),Z1224,Z1224⟩,⟨(R u36 Z2250 36),(R Z6584 u104 104),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3351,Z7294,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z593 76),(R Z5369 u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1544 126),Z5968,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2541 121),Z6755,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,(R Z7588 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z751 71),(R Z5481 u48 48),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1768 36),Z6144,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R Z2821 u117 117),(R Z6854 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4330,(R (R Z7739 u28 28) u116 116),Z4330,Z4330⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4392 u93 93),(R (R Z7760 u28 28) u104 104),(R u1 Z18 1)⟩,⟨(R u1 Z830 1),(R (R (R Z5514 u48 48) u93 93) u96 96),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1827 36),Z6218,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6878,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z290,(R Z4666 u48 48),Z290,Z290⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5641 u96 96),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2021 71),Z6446,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7058 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z467 76),(R Z5239 u96 96),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1319,(R (R Z5799 u48 48) u107 107),Z1319,Z1319⟩,⟨Z2346,Z6650,Z2346,Z2346⟩,⟨Z3424,Z7362,Z3424,Z3424⟩⟩,⟨⟨(R Z649 u93 93),(R Z5408 u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R Z6012 u104 104),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨Z2619,Z6786,Z2619,Z2619⟩,⟨Z4064,(R Z7626 u104 104),Z4064,Z4064⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4444 u48 48) u96 96),Z7778,Z35⟩,⟨(R u84 Z894 84),(R Z5548 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1883,(R Z6276 u104 104),Z1883,Z1883⟩,⟨(R (R Z2929 u104 104) u116 116),Z6897,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4953 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,(R Z5723 u107 107),Z1114,Z1114⟩,⟨(R u121 Z2128 121),Z6500,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),(R (R Z7132 u28 28) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z491,(R Z5279 u107 107),Z491,Z491⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5828 u117 117),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R Z2423 u48 48),Z6698,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3488,(R Z7446 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z689,(R Z5429 u93 93),Z689,Z689⟩,⟨(R u65 Z1695 65),Z6060,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2662 u116 116),Z6815,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R Z4220 u107 107),Z7656,(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4560,(R Z7801 u116 116),(R u65 Z70 65)⟩,⟨(R Z942 u20 20),(R Z5572 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1924,Z6340,Z1924,Z1924⟩,⟨(R u121 Z2956 121),Z6938,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z344 7),Z5019,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R Z5755 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2188,(R Z6548 u28 28),Z2188,Z2188⟩,⟨(R u126 Z3304 126),Z7227,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u76 Z581 76),Z5319,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5857 u117 117),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R Z2502 u104 104),Z6728,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3546,(R (R Z7529 u28 28) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z722 7),(R Z5460 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,Z6112,Z1755,Z1755⟩,⟨Z2735,(R Z6841 u28 28),Z2735,Z2735⟩,⟨Z4284,(R Z7694 u28 28),Z4284,Z4284⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4612 u107 107),(R Z7828 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5612 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1975,Z6386,Z1975,Z1975⟩,⟨(R u57 Z3022 57),(R Z6995 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z418 65),Z5048,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),Z5776,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2284 76),Z6600,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3372,Z7299,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z598 76),Z5380,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1553,Z5978,Z1553,Z1553⟩,⟨(R Z2556 u117 117),(R Z6759 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3666,(R (R Z7592 u28 28) u104 104),Z3666,Z3666⟩⟩,⟨⟨(R Z779 u12 12),(R Z5489 u48 48),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1782,Z6160,Z1782,Z1782⟩,⟨Z2828,(R Z6858 u104 104),Z2828,Z2828⟩,⟨Z4340,(R (R Z7743 u28 28) u104 104),Z4340,Z4340⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4405 u93 93) u117 117),(R (R Z7764 u28 28) u116 116),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R (R Z5518 u93 93) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1831 36),Z6232,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2888,Z6884,Z2888,Z2888⟩⟩,⟨⟨Z295,Z4685,Z295,Z295⟩,⟨Z1077,(R (R Z5647 u96 96) u117 117),Z1077,Z1077⟩,⟨(R u36 Z2036 36),Z6460,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z3121 u116 116),Z7062,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z473,Z5262,Z473,Z473⟩,⟨Z1336,(R Z5805 u107 107),Z1336,Z1336⟩,⟨(R u126 Z2382 126),(R Z6666 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3430,(R Z7372 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z653,(R Z5413 u117 117),Z653,Z653⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6026,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2631,Z6794,Z2631,Z2631⟩,⟨Z4084,Z7634,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4453 u96 96) u117 117),(R Z7787 u104 104),(R u1 Z39 1)⟩,⟨(R u84 Z904 84),(R (R Z5557 u93 93) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1894,Z6294,Z1894,Z1894⟩,⟨(R u57 Z2941 57),Z6901,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4966 u93 93) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1125,(R Z5733 u48 48),Z1125,Z1125⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6516 u104 104),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3209 126),Z7142,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z5285 u48 48),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1384,Z5835,Z1384,Z1384⟩,⟨(R Z2449 u107 107),(R Z6710 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3498,Z7453,Z3498,Z3498⟩⟩,⟨⟨Z701,(R Z5435 u96 96),Z701,Z701⟩,⟨(R u65 Z1703 65),Z6074,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2667,(R Z6819 u28 28),Z2667,Z2667⟩,⟨Z4236,Z7667,Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4572,(R Z7809 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R (R Z5577 u93 93) u117 117),Z958,Z958⟩,⟨Z1937,Z6352,Z1937,Z1937⟩,⟨(R u121 Z2961 121),Z6950,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z5026 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1197,(R Z5759 u107 107),Z1197,Z1197⟩,⟨Z2204,(R Z6560 u28 28),Z2204,Z2204⟩,⟨Z3319,(R (R Z7252 u28 28) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z585 76),Z5325,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1458,(R Z5864 u117 117),Z1458,Z1458⟩,⟨(R Z2506 u104 104),Z6733,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3609,(R (R Z7559 u104 104) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z736 71),Z5468,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1759 u100 100),Z6124,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6845 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨(R Z4300 u117 117),(R (R Z7725 u104 104) u116 116),(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4628,(R (R Z7835 u104 104) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5618 u48 48) u96 96) u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1984 7),Z6404,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),(R (R Z6999 u28 28) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5201 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z5781,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2306,(R Z6610 u104 104),Z2306,Z2306⟩,⟨Z3378,(R Z7322 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z615,(R Z5393 u117 117),Z615,Z615⟩,⟨Z1558,Z5986,Z1558,Z1558⟩,⟨Z2576,Z6764,Z2576,Z2576⟩,⟨Z3691,(R Z7596 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u76 Z791 76),(R Z5495 u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1814 u100 100),Z6172,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2836 63),Z6863,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4352,(R Z7747 u28 28),Z4352,Z4352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4372 u93 93) u96 96),(R (R Z7752 u28 28) u116 116),(R u1 Z7 1)⟩,⟨Z811,Z5501,Z811,Z811⟩,⟨(R u36 Z1820 36),Z6192,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2848,Z6868,Z2848,Z2848⟩⟩,⟨⟨Z263,Z4644,(R Z7849 u116 116),Z263⟩,⟨Z1038,(R Z5629 u96 96),Z1038,Z1038⟩,⟨(R u7 Z1993 7),Z6424,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),Z7021,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z450,(R Z5224 u93 93),Z450,Z450⟩,⟨(R u121 Z1276 121),(R Z5790 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6632,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3388,Z7334,Z3388,Z3388⟩⟩,⟨⟨Z625,(R (R Z5399 u48 48) u117 117),Z625,Z625⟩,⟨Z1564,Z5996,Z1564,Z1564⟩,⟨Z2596,Z6771,Z2596,Z2596⟩,⟨Z3823,(R Z7613 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4415 u93 93),Z7769,(R u65 Z28 65)⟩,⟨Z864,(R Z5536 u93 93),Z864,Z864⟩,⟨(R u36 Z1836 36),Z6248,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z6890,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4712 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5713 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2089 57),(R Z6476 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),Z7073,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z480 76),Z5269,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1341,(R Z5817 u48 48),Z1341,Z1341⟩,⟨(R u126 Z2391 126),(R (R Z6682 u104 104) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3447,(R Z7389 u104 104),Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5422 u93 93) u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1666 1),Z6040,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2655,(R Z6808 u28 28),Z2655,Z2655⟩,⟨Z4104,(R Z7645 u28 28),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4520 u107 107),(R Z7792 u116 116),(R u65 Z62 65)⟩,⟨Z910,(R Z5563 u93 93),Z910,Z910⟩,⟨Z1902,(R Z6312 u28 28),Z1902,Z1902⟩,⟨(R u121 Z2949 121),Z6924,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4977 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z5741,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,Z6530,Z2171,Z2171⟩,⟨(R u63 Z3231 63),(R Z7156 u116 116),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z545 u107 107),Z5298,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1392,(R (R Z5843 u48 48) u117 117),Z1392,Z1392⟩,⟨Z2481,Z6716,Z2481,Z2481⟩,⟨Z3506,Z7483,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z707 7),(R Z5440 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1723 36),Z6092,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u36 Z2674 36),Z6826,(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z4256,Z7682,Z4256,Z4256⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4594 u48 48) u107 107),(R Z7821 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1001 84),(R Z5584 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1957,Z6370,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6971,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5037 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1206,(R Z5768 u48 48),Z1206,Z1206⟩,⟨Z2242,Z6572,Z2242,Z2242⟩,⟨Z3326,(R Z7276 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5345 u48 48) u96 96),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5960,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2521 57),Z6748,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3645,(R Z7578 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z746 71),(R Z5475 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1764 u100 100),Z6136,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2815 126),Z6850,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4319 u96 96),(R (R Z7736 u28 28) u104 104),(R Z4319 u96 96),(R Z4319 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4388 u93 93) u107 107),(R Z7756 u28 28),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),(R (R Z5511 u93 93) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1824 36),Z6208,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z6874 u104 104),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨Z269,(R (R Z4660 u48 48) u117 117),Z269,Z269⟩,⟨Z1047,(R (R Z5635 u48 48) u96 96),Z1047,Z1047⟩,⟨(R u71 Z2016 71),Z6440,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7037,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z460,(R (R Z5231 u93 93) u117 117),Z460,Z460⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5796 u48 48) u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2342,Z6644,Z2342,Z2342⟩,⟨Z3415,(R (R Z7357 u28 28) u104 104),Z3415,Z3415⟩⟩,⟨⟨Z638,(R Z5404 u117 117),Z638,Z638⟩,⟨(R (R (R Z1600 u87 87) u93 93) u96 96),Z6006,(R (R (R Z1600 u87 87) u93 93) u96 96),(R (R (R Z1600 u87 87) u93 93) u96 96)⟩,⟨Z2611,Z6776,Z2611,Z2611⟩,⟨Z3868,Z7622,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4436 u96 96) u107 107),(R Z7774 u116 116),(R u65 Z32 65)⟩,⟨(R Z885 u20 20),(R (R Z5544 u48 48) u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1874,Z6264,Z1874,Z1874⟩,⟨(R Z2926 u116 116),Z6894,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4935,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,(R (R Z5718 u48 48) u107 107),Z1105,Z1105⟩,⟨(R u121 Z2117 121),(R Z6488 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3202 126),Z7078,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z484,Z5274,Z484,Z484⟩,⟨Z1358,(R Z5821 u48 48),Z1358,Z1358⟩,⟨(R u63 Z2413 63),Z6690,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3471,(R Z7413 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z683,(R Z5426 u93 93),Z683,Z683⟩,⟨(R u65 Z1689 65),Z6048,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,Z6812,Z2659,Z2659⟩,⟨(R Z4200 u93 93),Z7653,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4540 u117 117),Z7797,(R u65 Z67 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5568 u48 48) u93 93) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1921 u117 117),Z6328,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2953 121),Z6934,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z5005 u48 48),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),Z5750,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2183,(R Z6540 u28 28),Z2183,Z2183⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7173,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z578 76),Z5305,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5853 u117 117),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2490,Z6722,Z2490,Z2490⟩,⟨Z3522,Z7513,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z716 7),Z5456,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,Z6104,Z1743,Z1743⟩,⟨(R u36 Z2683 36),(R Z6834 u104 104),(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z4274,(R Z7690 u28 28),Z4274,Z4274⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4602 u107 107),(R (R Z7825 u104 104) u116 116),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1008 84),(R (R Z5608 u96 96) u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1972 u104 104),Z6380,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6976,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z404 1),Z5044,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u84 Z1227 84),(R Z5772 u48 48),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u36 Z2256 36),Z6586,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3352,Z7295,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z594 76),Z5371,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 Z1545 126),Z5972,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2542 121),Z6756,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3661,(R Z7589 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z754,Z5483,Z754,Z754⟩,⟨(R u36 Z1770 36),Z6148,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2825,Z6855,Z2825,Z2825⟩,⟨Z4332,(R Z7740 u28 28),Z4332,Z4332⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4396 u48 48) u93 93),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R (R Z5515 u93 93) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1828 36),Z6224,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2878,(R Z6879 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z292,(R Z4668 u48 48),Z292,Z292⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5643 u96 96) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2022 71),Z6448,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3118 u116 116),Z7059,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z5243 u96 96) u117 117),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1320,(R (R Z5800 u48 48) u107 107),Z1320,Z1320⟩,⟨Z2347,Z6652,Z2347,Z2347⟩,⟨Z3425,Z7363,Z3425,Z3425⟩⟩,⟨⟨(R Z650 u93 93),Z5409,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z6020,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2620,(R Z6788 u104 104),Z2620,Z2620⟩,⟨(R Z4068 u93 93),Z7627,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4448 u96 96),Z7779,(R u1 Z36 1)⟩,⟨Z897,(R Z5549 u93 93),Z897,Z897⟩,⟨Z1885,Z6284,Z1885,Z1885⟩,⟨(R (R Z2930 u104 104) u116 116),Z6898,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4955,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1116,(R Z5725 u48 48),Z1116,Z1116⟩,⟨(R Z2131 u107 107),Z6508,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3206 126),(R Z7133 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z493,(R (R Z5281 u107 107) u117 117),Z493,Z493⟩,⟨Z1372,Z5829,Z1372,Z1372⟩,⟨Z2429,Z6700,Z2429,Z2429⟩,⟨Z3489,(R (R Z7448 u28 28) u104 104),Z3489,Z3489⟩⟩,⟨⟨Z691,(R Z5432 u96 96),Z691,Z691⟩,⟨(R u65 Z1698 65),(R Z6064 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2663 u116 116),(R Z6816 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4224,(R Z7658 u116 116),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4561 u48 48),(R Z7803 u104 104),(R u65 Z71 65)⟩,⟨Z943,(R (R Z5573 u93 93) u117 117),Z943,Z943⟩,⟨Z1925,(R Z6342 u116 116),Z1925,Z1925⟩,⟨(R u121 Z2957 121),Z6939,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5022 u48 48) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),(R Z5756 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,(R (R Z6550 u28 28) u104 104),Z2194,Z2194⟩,⟨(R (R Z3315 u96 96) u127 127),Z7232,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R u76 Z582 76),(R Z5320 u48 48),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u84 Z1435 84),(R Z5858 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2503,(R Z6729 u116 116),Z2503,Z2503⟩,⟨Z3547,Z7531,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z723 7),Z5462,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,Z6114,Z1756,Z1756⟩,⟨Z2738,(R Z6842 u28 28),Z2738,Z2738⟩,⟨(R Z4288 u48 48),(R (R Z7695 u28 28) u116 116),(R Z4288 u48 48),(R Z4288 u48 48)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4614 u107 107),(R Z7830 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5613 u96 96) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1976 u104 104),Z6392,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6996 u28 28) u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z424 65),Z5049,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z5777,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2287 76),Z6602,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3373,Z7300,Z3373,Z3373⟩⟩,⟨⟨Z599,(R (R Z5383 u48 48) u107 107),Z599,Z599⟩,⟨Z1554,Z5980,Z1554,Z1554⟩,⟨Z2560,Z6760,Z2560,Z2560⟩,⟨Z3668,(R Z7593 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5491 u48 48),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1791,(R Z6162 u116 116),Z1791,Z1791⟩,⟨Z2829,Z6859,Z2829,Z2829⟩,⟨(R Z4344 u48 48),(R Z7744 u28 28),(R Z4344 u48 48),(R Z4344 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4407 u93 93) u117 117),(R Z7765 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R (R Z5519 u93 93) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1832 36),Z6234,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2897,Z6886,Z2897,Z2897⟩⟩,⟨⟨Z296,Z4688,Z296,Z296⟩,⟨Z1079,(R (R Z5648 u96 96) u117 117),Z1079,Z1079⟩,⟨(R u36 Z2042 36),Z6462,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z3123 u116 116),Z7064,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z476,Z5263,Z476,Z476⟩,⟨Z1337,(R Z5808 u107 107),Z1337,Z1337⟩,⟨(R u126 Z2384 126),(R Z6668 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3441,(R Z7375 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z654,Z5415,Z654,Z654⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6028,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2632,Z6795,Z2632,Z2632⟩,⟨(R Z4088 u107 107),Z7636,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4456 u96 96) u117 117),(R Z7788 u104 104),(R u1 Z40 1)⟩,⟨(R u84 Z905 84),(R (R Z5559 u48 48) u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1895,Z6296,Z1895,Z1895⟩,⟨(R u57 Z2945 57),Z6919,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4968 u93 93),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1126,(R Z5736 u48 48),Z1126,Z1126⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6518,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3210 126),Z7146,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z519,Z5290,Z519,Z519⟩,⟨Z1388,(R Z5838 u48 48),Z1388,Z1388⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6712 u116 116),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3500,(R Z7469 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z702,(R (R Z5436 u48 48) u96 96),Z702,Z702⟩,⟨(R u65 Z1704 65),Z6076,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,Z6820,Z2668,Z2668⟩,⟨(R Z4240 u117 117),(R Z7668 u104 104),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4576 u117 117),(R (R Z7810 u104 104) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z969 u87 87),(R Z5578 u93 93),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6356,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2962 121),(R Z6954 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5027 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1198,(R Z5761 u48 48),Z1198,Z1198⟩,⟨Z2207,(R (R Z6562 u28 28) u116 116),Z2207,Z2207⟩,⟨Z3321,(R Z7253 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5327 u93 93) u96 96),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1459,Z5866,Z1459,Z1459⟩,⟨Z2507,Z6741,Z2507,Z2507⟩,⟨Z3610,(R Z7568 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z739 71),Z5470,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1760 u100 100),Z6126,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z6846 u28 28) u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4304,Z7727,Z4304,Z4304⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4630,(R Z7842 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5623 u96 96) u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1986 7),Z6408,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),Z7001,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5204 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1254 57),(R Z5783 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2310,(R Z6612 u104 104),Z2310,Z2310⟩,⟨Z3382,Z7323,Z3382,Z3382⟩⟩,⟨⟨Z618,Z5394,Z618,Z618⟩,⟨Z1559,Z5988,Z1559,Z1559⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6766,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z3692,Z7597,Z3692,Z3692⟩⟩,⟨⟨(R u76 Z795 76),Z5496,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6176,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2837,(R Z6864 u104 104),Z2837,Z2837⟩,⟨(R Z4356 u117 117),(R Z7748 u28 28),(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4377 u93 93),(R Z7753 u28 28),(R u1 Z11 1)⟩,⟨(R u1 Z814 1),(R Z5503 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1821 36),(R Z6196 u28 28),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2857,(R Z6869 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z265,(R Z4649 u48 48),Z7850,Z265⟩,⟨Z1041,(R Z5630 u96 96),Z1041,Z1041⟩,⟨(R u7 Z1995 7),Z6428,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7025 u116 116),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z457,(R Z5225 u93 93),Z457,Z457⟩,⟨(R u121 Z1277 121),(R Z5791 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,(R Z6634 u104 104),Z2332,Z2332⟩,⟨Z3390,Z7344,Z3390,Z3390⟩⟩,⟨⟨Z626,(R Z5400 u48 48),Z626,Z626⟩,⟨(R u63 Z1566 63),Z5998,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2607 u116 116),Z6772,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3825,Z7617,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4416 u93 93),Z7770,(R u65 Z29 65)⟩,⟨Z873,(R Z5537 u93 93),Z873,Z873⟩,⟨(R u36 Z1837 36),Z6252,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2908,(R Z6891 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z316 7),(R Z4716 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5714,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2093 57),Z6480,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3199 126),Z7074,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z5270 u48 48),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1352,(R Z5818 u48 48),Z1352,Z1352⟩,⟨(R u126 Z2393 126),(R (R Z6684 u104 104) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3449,(R (R Z7390 u104 104) u116 116),Z3449,Z3449⟩⟩,⟨⟨Z679,(R Z5423 u93 93),Z679,Z679⟩,⟨(R u1 Z1672 1),Z6042,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2656,Z6809,Z2656,Z2656⟩,⟨(R Z4108 u117 117),(R Z7648 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4524,Z7793,(R u65 Z63 65)⟩,⟨Z915,(R Z5564 u93 93),Z915,Z915⟩,⟨Z1908,Z6316,Z1908,Z1908⟩,⟨(R u121 Z2950 121),Z6925,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4983 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),Z5744,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2173,Z6532,Z2173,Z2173⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7158 u104 104),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z574 76),Z5300,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1393,(R Z5844 u48 48),Z1393,Z1393⟩,⟨Z2484,Z6717,Z2484,Z2484⟩,⟨Z3517,(R Z7502 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z710 7),(R Z5441 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1724 36),(R Z6094 u116 116),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2677,Z6828,Z2677,Z2677⟩,⟨(R Z4260 u93 93),(R Z7683 u116 116),(R Z4260 u93 93),(R Z4260 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4595 u48 48) u107 107),Z7822,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1002 84),(R Z5598 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1968,Z6372,Z1968,Z1968⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6972 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5039 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1207 u20 20),(R Z5769 u48 48),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u36 Z2244 36),Z6576,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3327,(R (R Z7285 u104 104) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5348 u96 96) u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5962,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2522 57),Z6752,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3647,Z7581,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z748 71),(R Z5476 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z6138,Z1765,Z1765⟩,⟨(R u126 Z2816 126),(R Z6851 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4320 u96 96),(R Z7737 u28 28),(R Z4320 u96 96),(R Z4320 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4389 u93 93),(R (R Z7757 u28 28) u116 116),(R u1 Z16 1)⟩,⟨(R u1 Z827 1),(R (R (R Z5512 u93 93) u96 96) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1825 36),Z6212,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z6875 u104 104),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z270,(R Z4661 u48 48),Z270,Z270⟩,⟨Z1049,(R (R Z5636 u48 48) u96 96),Z1049,Z1049⟩,⟨(R u71 Z2018 71),(R Z6442 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7055,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z461 u12 12),(R Z5233 u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5797 u48 48) u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2344,(R Z6646 u116 116),Z2344,Z2344⟩,⟨Z3418,(R Z7358 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R Z646 u93 93),Z5405,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127),Z6008,(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127)⟩,⟨(R Z2612 u116 116),(R Z6777 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3966,(R Z7624 u104 104),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4440 u96 96),Z7775,(R u65 Z33 65)⟩,⟨(R Z887 u20 20),(R Z5545 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1876,Z6268,Z1876,Z1876⟩,⟨(R (R Z2927 u104 104) u116 116),Z6895,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4950,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,(R Z5719 u107 107),Z1108,Z1108⟩,⟨(R u121 Z2119 121),Z6492,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3203 126),Z7081,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z485,Z5275,Z485,Z485⟩,⟨Z1360,Z5825,Z1360,Z1360⟩,⟨(R u63 Z2418 63),Z6692,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3472,Z7437,Z3472,Z3472⟩⟩,⟨⟨Z684,(R (R Z5427 u93 93) u117 117),Z684,Z684⟩,⟨(R u65 Z1692 65),Z6052,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2660 u116 116),(R Z6813 u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4204 u96 96),Z7654,(R Z4204 u96 96),(R Z4204 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4544,(R Z7798 u104 104),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),(R (R Z5569 u48 48) u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1922 u117 117),(R Z6332 u104 104),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2954 121),(R Z6936 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z342 7),Z5010,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R Z5753 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2185,(R Z6542 u28 28),Z2185,Z2185⟩,⟨(R u126 Z3301 126),(R Z7192 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z579 76),(R Z5308 u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u84 Z1429 84),Z5854,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2493,Z6725,Z2493,Z2493⟩,⟨Z3524,(R (R Z7526 u28 28) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),Z5458,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,Z6108,Z1744,Z1744⟩,⟨Z2731,(R Z6839 u28 28),Z2731,Z2731⟩,⟨Z4276,(R (R Z7692 u28 28) u104 104),Z4276,Z4276⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4603 u107 107),(R Z7826 u104 104),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1010 84),(R (R Z5610 u48 48) u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1973 u104 104),(R Z6382 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z3020 57),Z6983,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z405 1),Z5045,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5774,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2280,Z6592,Z2280,Z2280⟩,⟨Z3353,(R Z7297 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z595 76),(R Z5375 u48 48),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1546 126),Z5974,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2547 121),Z6757,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,(R Z7590 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z758,Z5486,Z758,Z758⟩,⟨(R u36 Z1773 36),(R Z6152 u104 104),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2826,Z6856,Z2826,Z2826⟩,⟨(R Z4334 u107 107),(R Z7741 u28 28),(R Z4334 u107 107),(R Z4334 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4400 u93 93),(R (R Z7762 u28 28) u104 104),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R (R Z5516 u93 93) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1829 36),(R Z6226 u116 116),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2884,(R Z6881 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z293,Z4676,Z293,Z293⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5644 u96 96),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2023 71),Z6452,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3119 u116 116),Z7060,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u76 Z470 76),(R Z5245 u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1328,(R Z5802 u107 107),Z1328,Z1328⟩,⟨(R u126 Z2377 126),(R Z6656 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,Z7367,Z3427,Z3427⟩⟩,⟨⟨(R Z651 u93 93),Z5410,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1614,(R Z6022 u116 116),Z1614,Z1614⟩,⟨Z2623,Z6790,Z2623,Z2623⟩,⟨(R Z4072 u96 96),Z7631,(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4450 u96 96),(R Z7780 u116 116),(R u1 Z37 1)⟩,⟨(R u84 Z901 84),(R (R Z5551 u93 93) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1888,(R Z6288 u116 116),Z1888,Z1888⟩,⟨(R u57 Z2939 57),(R Z6899 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4961,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1123,Z5730,Z1123,Z1123⟩,⟨Z2136,Z6512,Z2136,Z2136⟩,⟨(R u126 Z3207 126),(R Z7136 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z512,(R Z5282 u107 107),Z512,Z512⟩,⟨Z1373,(R Z5832 u117 117),Z1373,Z1373⟩,⟨Z2431,(R Z6704 u116 116),Z2431,Z2431⟩,⟨Z3491,(R Z7450 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z699,(R Z5433 u96 96),Z699,Z699⟩,⟨(R u65 Z1700 65),Z6068,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2664 u116 116),Z6817,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4228 u48 48),Z7659,(R Z4228 u48 48),(R Z4228 u48 48)⟩⟩⟩,⟨⟨⟨Z88,(R Z4564 u48 48),(R Z7806 u116 116),Z88⟩,⟨(R u84 Z945 84),(R Z5574 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1928,(R Z6344 u116 116),Z1928,Z1928⟩,⟨(R u121 Z2958 121),Z6940,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z5023 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R (R Z5757 u107 107) u117 117),Z1182,Z1182⟩,⟨Z2198,(R (R Z6552 u28 28) u104 104),Z2198,Z2198⟩,⟨Z3317,(R Z7250 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z583 76),Z5322,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u76 Z1436 76),Z5860,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2504 u104 104),Z6731,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3548,(R Z7534 u104 104),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z725 7),(R Z5466 u48 48),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,Z6116,Z1757,Z1757⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z6843 u28 28) u104 104),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4292,(R Z7696 u28 28),Z4292,Z4292⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4616 u107 107),Z7831,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5614 u96 96),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1977,(R Z6394 u116 116),Z1977,Z1977⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6997 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5052 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),(R Z5779 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6604,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3375,Z7301,Z3375,Z3375⟩⟩,⟨⟨Z606,(R (R Z5386 u107 107) u117 117),Z606,Z606⟩,⟨Z1555,Z5982,Z1555,Z1555⟩,⟨Z2563,Z6761,Z2563,Z2563⟩,⟨Z3670,(R Z7594 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z5492 u48 48),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1803,(R Z6164 u116 116),Z1803,Z1803⟩,⟨(R u63 Z2830 63),Z6860,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4348,(R Z7745 u28 28),Z4348,Z4348⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4408 u93 93) u117 117),(R (R Z7766 u28 28) u116 116),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z5532 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1833 36),Z6236,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z6887,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z297,(R Z4696 u117 117),Z297,Z297⟩,⟨Z1082,(R Z5650 u96 96),Z1082,Z1082⟩,⟨(R Z2054 u48 48),Z6466,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7067,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z477 76),Z5265,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1338,(R Z5809 u107 107),Z1338,Z1338⟩,⟨(R u126 Z2386 126),Z6672,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,(R Z7378 u104 104),Z3443,Z3443⟩⟩,⟨⟨Z657,(R (R Z5418 u93 93) u96 96),Z657,Z657⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6032,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2634 u179 179),Z6797,(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨Z4092,Z7637,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4460 u96 96),(R (R Z7789 u104 104) u116 116),(R u1 Z41 1)⟩,⟨(R u84 Z906 84),(R Z5560 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1897,Z6300,Z1897,Z1897⟩,⟨(R u57 Z2946 57),Z6920,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,(R Z4971 u93 93),Z334,Z334⟩,⟨Z1127,Z5738,Z1127,Z1127⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6524,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u63 Z3228 63),(R Z7147 u104 104),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u76 Z520 76),(R Z5292 u48 48),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1389,(R (R Z5839 u48 48) u117 117),Z1389,Z1389⟩,⟨(R Z2451 u127 127),Z6713,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3501,(R Z7472 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z703,(R Z5437 u96 96),Z703,Z703⟩,⟨Z1706,Z6080,Z1706,Z1706⟩,⟨(R u36 Z2669 36),Z6822,(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨Z4244,Z7672,Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4580,(R Z7813 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z997 84),(R Z5579 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6360,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2963 121),(R Z6961 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z5029 u48 48),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1202,(R Z5764 u117 117),Z1202,Z1202⟩,⟨Z2209,(R (R Z6564 u28 28) u116 116),Z2209,Z2209⟩,⟨Z3322,(R Z7254 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5333 u48 48) u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1461,(R Z5869 u117 117),Z1461,Z1461⟩,⟨(R u57 Z2509 57),(R Z6743 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,Z7571,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z740 71),Z5471,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1761 u100 100),Z6128,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2809 126),(R Z6847 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4307,(R Z7733 u28 28),Z4307,Z4307⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4632,(R Z7843 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R (R Z5625 u48 48) u96 96),Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R Z6412 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),(R Z7004 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z436,Z5206,Z436,Z436⟩,⟨(R u121 Z1265 121),(R Z5784 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2313,Z6620,Z2313,Z2313⟩,⟨Z3384,Z7325,Z3384,Z3384⟩⟩,⟨⟨Z620,Z5395,Z620,Z620⟩,⟨(R u63 Z1560 63),(R Z5990 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6767,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z3696,Z7602,Z3696,Z3696⟩⟩,⟨⟨(R u76 Z797 76),Z5497,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6180,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u63 Z2839 63),Z6865,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4360,(R (R Z7749 u28 28) u104 104),Z4360,Z4360⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37504 ok37504)
