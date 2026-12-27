import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s27631 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94568200896536) (lf 155653) (lf 155653)) (node (lf 12416508041) (lf 12482953274) (lf 12416508041) (lf 12416508041)) (node (lf 1053962173398212802) (lf 1130522265537675312) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 974931) (lf 1071978769453793374) (lf 974931) (lf 974931))) (node (node (lf 80999653353768227677749252) (lf 819740899860201500) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132504104607917) (lf 9150566957436944203852) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098997070630109332) (lf 7969669054559328321544) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3187075)) (node (node (lf 7822122132367603810436) (lf 981879282807259180) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 136902151184565) (lf 128657491050586) (lf 136902151184565) (lf 136902151184565)) (node (lf 12913153249393756454942) (lf 828753600833699860) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211591)) (node (node (lf 10537312397) (lf 119858847760436) (lf 10537312397) (lf 10537312397)) (node (lf 55530236715075) (lf 1130488178797658132) (lf 55530236715075) (lf 55530236715075)) (node (lf 16711999717) (lf 891813892295540772) (lf 16711999717) (lf 16711999717)) (lf 12080701492))) (node (node (node (lf 1597575) (lf 954846689523990552) (lf 1597575) (lf 1597575)) (node (lf 15772115117) (lf 8043735284817523802176) (lf 15772115117) (lf 15772115117)) (node (lf 130305886822541) (lf 1130511271360757822) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056403) (lf 8191327257303536304202) (lf 2056403) (lf 2056403))) (node (node (lf 385055) (lf 9150539909450900865052) (lf 385055) (lf 385055)) (node (lf 12282388643) (lf 1035944469373567060) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 8191102041038283653128) (lf 66526963769431) (lf 66526963769431)) (lf 3195149)) (node (node (lf 100065759912070) (lf 126455380754476) (lf 100065759912070) (lf 100065759912070)) (node (lf 1126004372998078618) (lf 128658162139236) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17248821471) (lf 7969732112650693017622) (lf 17248821471) (lf 17248821471)) (lf 3342687)) (node (node (lf 15033958552) (lf 864791188845625398) (lf 15033958552) (lf 15033958552)) (node (lf 125908377182341) (lf 1130507970141470742) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407546245323) (lf 891813892429758502) (lf 131407546245323) (lf 131407546245323)) (lf 112159246434380))) (node (node (node (lf 9463472261) (lf 8634031073187070640152) (lf 9463472261) (lf 9463472261)) (node (lf 11611185293) (lf 1080980466318344264) (lf 11611185293) (lf 11611185293)) (node (lf 14966972615) (lf 1130534361642156102) (lf 14966972615) (lf 14966972615)) (lf 7986667575)) (node (node (lf 14161191059) (lf 9150638988642703196188) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 8855464092651374805076) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297584173080) (lf 8191210127429340741640) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 3277079)) (node (node (lf 10268876937) (lf 954862082686779444) (lf 10268876937) (lf 10268876937)) (node (lf 105565935583406) (lf 1103473177297993736) (lf 105565935583406) (lf 105565935583406)) (node (lf 15772475619) (lf 1071957876451164182) (lf 15772475619) (lf 15772475619)) (lf 954846689523597323)) (node (node (lf 10773132750418740527108) (lf 9150539923744552026166) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 113263053914246) (lf 1130522264061280282) (lf 113263053914246) (lf 113263053914246)) (node (lf 62129856929895) (lf 972878686393663536) (lf 62129856929895) (lf 62129856929895)) (lf 126452897726550))) (node (node (node (lf 1122439) (lf 8855464059666025971736) (lf 1122439) (lf 1122439)) (node (lf 1564847) (lf 1053967664244621384) (lf 1564847) (lf 1564847)) (node (lf 14698586323) (lf 6124985639985762959368) (lf 14698586323) (lf 14698586323)) (lf 2056411)) (node (node (lf 86321931657363) (lf 100067101294636) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 1117015860944044118) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 828753600296828940) (lf 50033349713947) (lf 50033349713947)) (lf 3309863)) (node (node (lf 120409073885339) (lf 8265096207105371308084) (lf 120409073885339) (lf 120409073885339)) (node (lf 1153027620231119024) (lf 1103503963624030216) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892455) (lf 7010555466210603302938) (lf 1892455) (lf 1892455)) (lf 94567060389932)) (node (node (lf 125906229436549) (lf 126456051843126) (lf 125906229436549) (lf 125906229436549)) (node (lf 99739700883462732043010058) (lf 1130511269750145062) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 909831590682116158) (lf 1974385) (lf 1974385)) (lf 15435874315)))) (node (node (node (node (lf 286731) (lf 8043591147639215128600) (lf 286731) (lf 286731)) (node (lf 12416491657) (lf 123157785346106) (lf 12416491657) (lf 12416491657)) (node (lf 5167988748) (lf 134702926594110) (lf 5167988748) (lf 5167988748)) (node (lf 679987) (lf 7969885257028256448574) (lf 679987) (lf 679987))) (node (node (lf 81000834017453136196747268) (lf 7822257242551085383708) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3691421747) (lf 8634103159368411021388) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 6493947543058389352456) (lf 52232775721031) (lf 52232775721031)) (lf 3252619)) (node (node (lf 7822230220957885309060) (lf 11543429164) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526425) (lf 9150612004428334268512) (lf 12953526425) (lf 12953526425)) (node (lf 15034212570) (lf 882806691967041556) (lf 15034212570) (lf 15034212570)) (lf 3342663)) (node (node (lf 6375596059) (lf 123157382692916) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 1130507970007253012) (lf 55530505183301) (lf 55530505183301)) (node (lf 2040039) (lf 7231979450987862016036) (lf 2040039) (lf 2040039)) (lf 981886979388424203))) (node (node (node (lf 873787397950718084) (lf 1026904284635660312) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102266259734690) (lf 12885606464) (lf 102266259734690) (lf 102266259734690)) (node (lf 6375989323) (lf 1130522266477199422) (lf 6375989323) (lf 6375989323)) (lf 1728691)) (node (node (lf 1695919) (lf 1053928081825906716) (lf 1695919) (lf 1695919)) (node (lf 1482805) (lf 14227783764) (lf 1482805) (lf 1482805)) (node (lf 66526426882073) (lf 8781442887394336833544) (lf 66526426882073) (lf 66526426882073)) (lf 3162383)) (node (node (lf 48929945346069) (lf 136350985551916) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356244511) (lf 136354877866086) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843417) (lf 7969741119849947774998) (lf 1843417) (lf 1843417)) (lf 3309935)) (node (node (lf 6644097059) (lf 1008906378532159542) (lf 6644097059) (lf 6644097059)) (node (lf 1026937276495052932) (lf 1130514567211335702) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175177963) (lf 1071957877524906022) (lf 16175177963) (lf 16175177963)) (lf 116557292945492))) (node (node (node (lf 10000375941) (lf 1008889885857857560) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693858444) (lf 123151745466440) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16174932173) (lf 1103503968992739416) (lf 16174932173) (lf 16174932173)) (lf 136356019617974)) (node (node (lf 12013756563) (lf 136349911810076) (lf 12013756563) (lf 12013756563)) (node (lf 65425170161703) (lf 9150621005030519259220) (lf 65425170161703) (lf 65425170161703)) (node (lf 136903762026649) (lf 8191237149027105013768) (lf 136903762026649) (lf 136903762026649)) (lf 3195163)) (node (node (lf 119309428007061) (lf 1053941275965325364) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362584112) (lf 134702523547656) (lf 4362584112) (lf 4362584112)) (node (lf 15772442787) (lf 7305793441184017317910) (lf 15772442787) (lf 15772442787)) (lf 1080947482513244184)) (node (node (lf 15369281699) (lf 1116992771199778870) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177349128326) (lf 134702523777060) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110620845065368920025317422) (lf 7305766433879904206896) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1106006))) (node (node (node (lf 40133852209157) (lf 128653061865496) (lf 40133852209157) (lf 40133852209157)) (node (lf 1450033) (lf 15435874376) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 7231790284410349322248) (lf 14698569875) (lf 14698569875)) (lf 2105589)) (node (node (lf 117108525670547) (lf 1053936877918814252) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288719541) (lf 1117018059967332438) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245066955) (lf 972878683977744396) (lf 122610245066955) (lf 122610245066955)) (lf 3244337)) (node (node (lf 119859250954395) (lf 9150539922645040398388) (lf 119859250954395) (lf 119859250954395)) (node (lf 5033746499) (lf 1130488178260787212) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 882806692369694746) (lf 61029808136231) (lf 61029808136231)) (lf 98965106786356)) (node (node (lf 10846928735012479320070) (lf 136351656640566) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129206509478091) (lf 1103500667102363686) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194349) (lf 891820490707484740) (lf 16175194349) (lf 16175194349)) (lf 16643981319)))) (node (node (node (node (lf 548899) (lf 9150404799263056248856) (lf 548899) (lf 548899)) (node (lf 1450121) (lf 128655343566906) (lf 1450121) (lf 1450121)) (node (lf 15906480331) (lf 134703731900490) (lf 15906480331) (lf 15906480331)) (node (lf 2007267) (lf 8191327250706466537534) (lf 2007267) (lf 2007267))) (node (node (lf 112711552966797) (lf 1116978477548503068) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 9150621000632472748108) (lf 3959873587) (lf 3959873587)) (node (lf 4353854988144777773126) (lf 7305649318299359805448) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3318163)) (node (node (lf 84023517438318590189256710) (lf 119858310889516) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9150449853405433594008) (lf 128657893703776) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1843297) (lf 7305766418486741418004) (lf 1843297) (lf 1843297)) (lf 3260747)) (node (node (lf 12953297049) (lf 125356405981236) (lf 12953297049) (lf 12953297049)) (node (lf 97926090784102505085681668) (lf 1130522263658627092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2040049) (lf 7453376408669798318116) (lf 2040049) (lf 2040049)) (lf 12885426187))) (node (node (node (lf 2483101701) (lf 1116976278525247512) (lf 2483101701) (lf 2483101701)) (node (lf 128655344124066) (lf 126456722931776) (lf 128655344124066) (lf 128655344124066)) (node (lf 7449862223) (lf 1103500669115629636) (lf 7449862223) (lf 7449862223)) (lf 2007253)) (node (node (lf 3288473609) (lf 119857237147676) (lf 3288473609) (lf 3288473609)) (node (lf 3557064724) (lf 119860995244116) (lf 3557064724) (lf 3557064724)) (node (lf 66526426865737) (lf 909828288926007304) (lf 66526426865737) (lf 66526426865737)) (lf 3293455)) (node (node (lf 10268893333) (lf 8412535051706494795828) (lf 10268893333) (lf 10268893333)) (node (lf 11732417495893935505438) (lf 1103458883646619656) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6913040483) (lf 7969786155846221561878) (lf 6913040483) (lf 6913040483)) (lf 9060401163)) (node (node (lf 1368227) (lf 12214403126) (lf 1368227) (lf 1368227)) (node (lf 56629748359235) (lf 1130493676758532122) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175177957) (lf 7969876236634862157862) (lf 16175177957) (lf 16175177957)) (lf 1053958870097805396))) (node (node (node (lf 13221666949) (lf 10201251864) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 136347495612488) (lf 7449485359) (lf 7449485359)) (node (lf 16107815116) (lf 5534653800828964536328) (lf 16107815116) (lf 16107815116)) (lf 8121139288)) (node (node (lf 29139004465171) (lf 98967589650476) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015777091735) (lf 9150666041026793046100) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454554264) (lf 7969903241739952013320) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3326235)) (node (node (lf 7969822186296669536392) (lf 7822338320538517733428) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115691389105) (lf 1103489669972656136) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778798116) (lf 8191246163922941165590) (lf 6778798116) (lf 6778798116)) (lf 810733698323546123)) (node (node (lf 11611185285) (lf 119858981978166) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 1103500666968145956) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192090799) (lf 7305793455477668479024) (lf 132507192090799) (lf 132507192090799)) (lf 14630838362))) (node (node (node (lf 9740205143286557491204) (lf 94568469331996) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11215908654132681342992) (lf 16643981384) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48384216547396) (lf 5682272789415183171592) (lf 48384216547396) (lf 48384216547396)) (lf 17249018097)) (node (node (lf 99516071190661) (lf 9150503889449974857772) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526455) (lf 15704342614) (lf 12953526455) (lf 12953526455)) (node (lf 1126021967331868826) (lf 7969876222341210996748) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3277119)) (node (node (lf 15944730714125) (lf 1053941275965440052) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 134702523580428) (lf 15235326147) (lf 15235326147)) (node (lf 15504007367) (lf 7969849208440028119066) (lf 15504007367) (lf 15504007367)) (lf 98965106901044)) (node (node (lf 12282355879) (lf 12482838586) (lf 12282355879) (lf 12282355879)) (node (lf 120410416439491) (lf 134702523875376) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175194289) (lf 1071964475802632260) (lf 16175194289) (lf 16175194289)) (lf 702645110525100056)))) (node (node (node (node (lf 1335429) (lf 102264782405656) (lf 1335429) (lf 1335429)) (node (lf 12550791341) (lf 105558888218688) (lf 12550791341) (lf 12550791341)) (node (lf 130305886871693) (lf 134705074077790) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023651) (lf 8191246189211708604484) (lf 2023651) (lf 2023651))) (node (node (lf 112161730035853) (lf 112160655638556) (lf 112161730035853) (lf 112161730035853)) (node (lf 12550840499) (lf 136353133035596) (lf 12550840499) (lf 12550840499)) (node (lf 48934106603593) (lf 6494001586253917896712) (lf 48934106603593) (lf 48934106603593)) (lf 3260681)) (node (node (lf 100615582834835) (lf 8634103141776224976940) (lf 100615582834835) (lf 100615582834835)) (node (lf 34088820293658) (lf 8855473108646722584676) (lf 34088820293658) (lf 34088820293658)) (node (lf 6510329944) (lf 7010456384819777716246) (lf 6510329944) (lf 6510329944)) (lf 3342681)) (node (node (lf 12886179992) (lf 131953475846196) (lf 12886179992) (lf 12886179992)) (node (lf 125908377182403) (lf 1130494776001740822) (lf 125908377182403) (lf 125908377182403)) (node (lf 60480320979018) (lf 828759099599880230) (lf 60480320979018) (lf 60480320979018)) (lf 123154362794056))) (node (node (node (lf 4630618117) (lf 954846689658306584) (lf 4630618117) (lf 4630618117)) (node (lf 3221594124) (lf 13690830920) (lf 3221594124) (lf 3221594124)) (node (lf 1958095) (lf 1130514570432561222) (lf 1958095) (lf 1958095)) (lf 8121147479)) (node (node (lf 1812127763) (lf 9150611967044938924060) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296319124) (lf 9150593983432754987092) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287234073) (lf 7231979435594699227144) (lf 53332287234073) (lf 53332287234073)) (lf 3293461)) (node (node (lf 10268893321) (lf 8412553066105004310580) (lf 10268893321) (lf 10268893321)) (node (lf 106115691405487) (lf 1103464381204840456) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504023779) (lf 891813891356016662) (lf 15504023779) (lf 15504023779)) (lf 810731504870522904)) (node (node (lf 29140078338083) (lf 954863182332723254) (lf 29140078338083) (lf 29140078338083)) (node (lf 98530627489893313900199942) (lf 1130507970409906202) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676909) (lf 7969903258232626429990) (lf 15906676909) (lf 15906676909)) (lf 123154362794070))) (node (node (node (lf 73735) (lf 119856968712216) (lf 73735) (lf 73735)) (node (lf 1450159) (lf 1053965465221333064) (lf 1450159) (lf 1450159)) (node (lf 1728595) (lf 7969624018563054534664) (lf 1728595) (lf 1728595)) (lf 17249018041)) (node (node (lf 46732801187861) (lf 8264961094718503436332) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 1117012562409111638) (lf 135802505322663) (lf 135802505322663)) (node (lf 1794139) (lf 7969669056758351577100) (lf 1794139) (lf 1794139)) (lf 3162407)) (node (node (lf 85232590831888008332066826) (lf 9150503893848021368884) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17248559295) (lf 1103492968507588616) (lf 17248559295) (lf 17248559295)) (node (lf 15906676933) (lf 7305649328194964455450) (lf 15906676933) (lf 15906676933)) (lf 85770967367708)) (node (node (lf 15369281669) (lf 8634103147273783115830) (lf 15369281669) (lf 15369281669)) (node (lf 50033081294923) (lf 134702523793446) (lf 50033081294923) (lf 50033081294923)) (node (lf 1080995317913796782) (lf 7969903263730184568880) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 1117018060974129252))) (node (node (node (lf 221195) (lf 8633886960198017777692) (lf 221195) (lf 221195)) (node (lf 132503030849709) (lf 116561923440716) (lf 132503030849709) (lf 132503030849709)) (node (lf 48384216432660) (lf 7010438362724686807048) (lf 48384216432660) (lf 48384216432660)) (lf 17248952513)) (node (node (lf 117108525670533) (lf 8265096202707324796972) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 8634103167064992415834) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034775) (lf 8191327223218675843084) (lf 53332690034775) (lf 53332690034775)) (lf 3195205)) (node (node (lf 1946320908) (lf 8265123228703135580212) (lf 1946320908) (lf 1946320908)) (node (lf 14161633475) (lf 1130512367516958732) (lf 14161633475) (lf 14161633475)) (node (lf 16577781959) (lf 828753601907441700) (lf 16577781959) (lf 16577781959)) (lf 1026919677798285323)) (node (node (lf 8486322024707295297670) (lf 9150539925943575281722) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982156300482) (lf 1103490772168654896) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 17248952497) (lf 1071965575314260038) (lf 17248952497) (lf 17248952497)) (lf 7822194189957278826520))))) (node (node (node (node (node (lf 286725) (lf 6862999526919656341528) (lf 286725) (lf 286725)) (node (lf 1515687) (lf 8412697184591615311930) (lf 1515687) (lf 1515687)) (node (lf 1679437) (lf 1130525564072607792) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 7305793463174249873470) (lf 974899) (lf 974899))) (node (node (lf 81000833945388945089052676) (lf 8412535038512355262492) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174817457) (lf 119860458373196) (lf 16174817457) (lf 16174817457)) (node (lf 9002984002601856041108) (lf 8191029983444245594120) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195139)) (node (node (lf 7822230220957885309074) (lf 1053936877918928940) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416622745) (lf 131956025983066) (lf 12416622745) (lf 12416622745)) (node (lf 12913148743045081579550) (lf 7231871355800711905300) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3227975)) (node (node (lf 86321998758028) (lf 8412724202890844700724) (lf 86321998758028) (lf 86321998758028)) (node (lf 55530505150531) (lf 1130494775867523092) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892581) (lf 972878685588357156) (lf 1892581) (lf 1892581)) (lf 12080021515))) (node (node (node (lf 1335443) (lf 83568655663128) (lf 1335443) (lf 1335443)) (node (lf 12550791331) (lf 8412670166292385923136) (lf 12550791331) (lf 12550791331)) (node (lf 1062962225558880396) (lf 1130512370872401982) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2056371)) (node (node (lf 81605370723245044590002182) (lf 116558702215196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 1053958868151484500) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348761) (lf 7010555456314998652936) (lf 53332287348761) (lf 53332287348761)) (lf 3244301)) (node (node (lf 100065692762246) (lf 9150638997438796218412) (lf 100065692762246) (lf 100065692762246)) (node (lf 1564735) (lf 131956697071716) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 8191093041535610290198) (lf 1843423) (lf 1843423)) (lf 3162479)) (node (node (lf 1335331) (lf 105565330604086) (lf 1335331) (lf 1335331)) (node (lf 1026937276964839618) (lf 1103489670912180246) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040960235) (lf 909828290939273254) (lf 16040960235) (lf 16040960235)) (lf 112155958018059))) (node (node (node (lf 10000343173) (lf 9150539907251877609496) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 1117009263874179144) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 1103500669518282826) (lf 16040714439) (lf 16040714439)) (lf 16712130791)) (node (node (lf 10403111059) (lf 128653330300956) (lf 10403111059) (lf 10403111059)) (node (lf 34638307680295) (lf 9150611997831264501844) (lf 34638307680295) (lf 34638307680295)) (node (lf 103972048106303450790821912) (lf 8781505937789120135176) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3293463)) (node (node (lf 12416393365) (lf 98961818452020) (lf 12416393365) (lf 12416393365)) (node (lf 105565935550638) (lf 1130494775062216712) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504007363) (lf 7305766419586253045782) (lf 15504007363) (lf 15504007363)) (lf 83571944112152)) (node (node (lf 10773348923200854310916) (lf 116560447045686) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035941177349128326) (lf 1130525562596212762) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856929839) (lf 999900284157935664) (lf 62129856929839) (lf 62129856929839)) (lf 126450683002891))) (node (node (node (lf 1237127) (lf 125354526933016) (lf 1237127) (lf 1237127)) (node (lf 1958063) (lf 1080989262411497544) (lf 1958063) (lf 1958063)) (node (lf 14295916739) (lf 6493920521460625080328) (lf 14295916739) (lf 14295916739)) (lf 2056379)) (node (node (lf 99516071190675) (lf 9150422824656682041388) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076626847213796245654) (lf 15033172054) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51683154083914) (lf 7305658327697637818380) (lf 51683154083914) (lf 51683154083914)) (lf 3326247)) (node (node (lf 120409073868947) (lf 8412670159695316156468) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 1130525561388253192) (lf 1597507) (lf 1597507)) (node (lf 61029808365607) (lf 7305703371390492999706) (lf 61029808365607) (lf 61029808365607)) (lf 1053936877918584843)) (node (node (lf 8412526040113556504708) (lf 9150639002936354357302) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291179273090748661770) (lf 1103490771497566246) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 925806) (lf 972881985465417790) (lf 925806) (lf 925806)) (lf 15704580202)))) (node (node (node (node (lf 548875) (lf 8264952076524132401176) (lf 548875) (lf 548875)) (node (lf 1515685) (lf 9150611983537613340730) (lf 1515685) (lf 1515685)) (node (lf 42336164282380) (lf 138001461477438) (lf 42336164282380) (lf 42336164282380)) (node (lf 64877763379250) (lf 8191246185913173721150) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 95118293049477) (lf 9150422815860589019164) (lf 95118293049477) (lf 95118293049477)) (node (lf 3959857203) (lf 9150611993433217990732) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 828747002958528520) (lf 52232775720983) (lf 52232775720983)) (lf 3260675)) (node (node (lf 47830433718291) (lf 8265123224305089069100) (lf 47830433718291) (lf 47830433718291)) (node (lf 16711688377) (lf 125359358771296) (lf 16711688377) (lf 16711688377)) (node (lf 123160269373646) (lf 891813891221798932) (lf 123160269373646) (lf 123160269373646)) (lf 3162443)) (node (node (lf 4228112407) (lf 8486529193584326639668) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 1103490770289606676) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712081637) (lf 7305766427282834440228) (lf 16712081637) (lf 16712081637)) (lf 12482723851))) (node (node (node (lf 1089541) (lf 1035911484024619032) (lf 1089541) (lf 1089541)) (node (lf 128654538801314) (lf 119859653066816) (lf 128654538801314) (lf 128654538801314)) (node (lf 7449731147) (lf 1130525565012131902) (lf 7449731147) (lf 7449731147)) (lf 9224480056518695862450)) (node (node (lf 13825851526) (lf 10469687324) (lf 13825851526) (lf 13825851526)) (node (lf 3557179428) (lf 8412697198885266473044) (lf 3557179428) (lf 3557179428)) (node (lf 53332287332425) (lf 855785093397463048) (lf 53332287332425) (lf 53332287332425)) (lf 3211535)) (node (node (lf 48929945346057) (lf 819754093060210740) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356211759) (lf 131957099724906) (lf 35738356211759) (lf 35738356211759)) (node (lf 17248821465) (lf 8191102048734865047574) (lf 17248821465) (lf 17248821465)) (lf 3252619)) (node (node (lf 1351843) (lf 1026920777310076982) (lf 1351843) (lf 1351843)) (node (lf 1026937276964839556) (lf 1103500666028621846) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906726117) (lf 7231979452087373643814) (lf 15906726117) (lf 15906726117)) (lf 116554004594699))) (node (node (node (lf 11074117765) (lf 1035911484024733720) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 125351037157448) (lf 1433647) (lf 1433647)) (node (lf 16175079631) (lf 1103512765085892696) (lf 16175079631) (lf 16175079631)) (lf 2039929)) (node (node (lf 7748434236364146507923) (lf 8412526040109193527340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65425170161687) (lf 126458065109076) (lf 65425170161687) (lf 65425170161687)) (node (lf 136904298930329) (lf 7453376393276635529224) (lf 136904298930329) (lf 136904298930329)) (lf 3244315)) (node (node (lf 12416393353) (lf 1080962874132201524) (lf 12416393353) (lf 12416393353)) (node (lf 532542) (lf 138001058430984) (lf 532542) (lf 532542)) (node (lf 8634112179769926238370) (lf 7969876227838769135638) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1116976279532273688)) (node (node (lf 125905692565667) (lf 12214517814) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 1103489671851704356) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503521126143398363182) (lf 7453340386469849055280) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 704523))) (node (node (node (lf 9739988966106397196292) (lf 136349643374616) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 62126769446959) (lf 1117021358502264904) (lf 62126769446959) (lf 62126769446959)) (node (lf 981901281160872082) (lf 7305577260705321746440) (lf 981901281160872082) (lf 981901281160872082)) (lf 2105581)) (node (node (lf 117110136283283) (lf 1116987273641525292) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639157) (lf 15301640278) (lf 12416639157) (lf 12416639157)) (node (lf 122610245001371) (lf 999900281742016524) (lf 122610245001371) (lf 122610245001371)) (lf 3309873)) (node (node (lf 981886983818403986) (lf 116560312827956) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 13356277955) (lf 1130494775330652172) (lf 13356277955) (lf 13356277955)) (node (lf 531485236082262086) (lf 891813891624452122) (lf 531485236082262086) (lf 531485236082262086)) (lf 918833285130780683)) (node (node (lf 10847144907794593103878) (lf 864793387868880954) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410282221763) (lf 1130522264866586662) (lf 120410282221763) (lf 120410282221763)) (node (lf 17248952559) (lf 909834889216999492) (lf 17248952559) (lf 17248952559)) (lf 16643981323)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100065759117336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515657) (lf 9150666026733141884986) (lf 1515657) (lf 1515657)) (node (lf 13758980237) (lf 138002266783818) (lf 13758980237) (lf 13758980237)) (node (lf 2007251) (lf 8781623061066245931070) (lf 2007251) (lf 2007251))) (node (node (lf 94568470126724) (lf 10469572636) (lf 94568470126724) (lf 94568470126724)) (node (lf 3691405331) (lf 126457528238156) (lf 3691405331) (lf 3691405331)) (node (lf 4353854988144777773078) (lf 7453223270889304653832) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3178761)) (node (node (lf 84023517546404981246148614) (lf 8634085127377715462188) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 131956428636256) (lf 1531963) (lf 1531963)) (node (lf 6510329944) (lf 7969849205141493235732) (lf 6510329944) (lf 6510329944)) (lf 3293515)) (node (node (lf 15100780697) (lf 126455917625396) (lf 15100780697) (lf 15100780697)) (node (lf 97926681115943859833552900) (lf 1130534358286712852) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136355549855972) (lf 7969885242734605287460) (lf 136355549855972) (lf 136355549855972)) (lf 112159246352456))) (node (node (node (lf 4630585349) (lf 10201137176) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 128655746220096) (lf 1417261) (lf 1417261)) (node (lf 1695947) (lf 1103503967650562116) (lf 1695947) (lf 1695947)) (lf 2007221)) (node (node (lf 1204243) (lf 8412724189696705167388) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 8412724220483030745172) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972287513) (lf 972878683709308936) (lf 48933972287513) (lf 48933972287513)) (lf 3326223)) (node (node (lf 84122774184073) (lf 8633895980591412068404) (lf 84122774184073) (lf 84122774184073)) (node (lf 11732417495893667069982) (lf 1130480481410842632) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7181475939) (lf 8191147084731138834454) (lf 7181475939) (lf 7181475939)) (lf 702645113813434392)) (node (node (lf 1466531) (lf 918834385313693750) (lf 1466531) (lf 1466531)) (node (lf 47834058006599) (lf 1130494776270176282) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177933) (lf 7453376409769309945894) (lf 16175177933) (lf 16175177933)) (lf 14228185172))) (node (node (node (lf 13221798021) (lf 8265123213309972791320) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 704584) (lf 4228243495) (lf 4228243495)) (node (lf 131956429406412) (lf 5682227753418909384712) (lf 131956429406412) (lf 131956429406412)) (lf 991320)) (node (node (lf 29139004497941) (lf 819749695013699628) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505339063) (lf 131955623329876) (lf 135802505339063) (lf 135802505339063)) (node (lf 136354006204568) (lf 8191327221019652587528) (lf 136354006204568) (lf 136354006204568)) (lf 3178789)) (node (node (lf 1269787) (lf 918833285802065972) (lf 1269787) (lf 1269787)) (node (lf 12953575609) (lf 1130511267736879112) (lf 12953575609) (lf 12953575609)) (node (lf 55531914428452) (lf 7969903249436533407766) (lf 55531914428452) (lf 55531914428452)) (lf 918820090991050763)) (node (node (lf 15369347237) (lf 9150593966940080570422) (lf 15369347237) (lf 15369347237)) (node (lf 48383411142724) (lf 1130534359360454692) (lf 48383411142724) (lf 48383411142724)) (node (lf 131407411994831) (lf 7969876242132420296752) (lf 131407411994831) (lf 131407411994831)) (lf 14630469643))) (node (node (node (lf 10268778629) (lf 7527082315773431414812) (lf 10268778629) (lf 10268778629)) (node (lf 11216124826914795126800) (lf 8634031101774372962380) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48384216547348) (lf 6051207670890045292552) (lf 48384216547348) (lf 48384216547348)) (lf 17249018081)) (node (node (lf 117108257235077) (lf 112161729380396) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288719513) (lf 16107044950) (lf 106115288719513) (lf 106115288719513)) (node (lf 1126021967331803290) (lf 7453376395475658784780) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3309887)) (node (node (lf 1946370068) (lf 1080962874132316212) (lf 1946370068) (lf 1946370068)) (node (lf 13624729795) (lf 138001058463756) (lf 13624729795) (lf 13624729795)) (node (lf 16577847527) (lf 8191210137324945391642) (lf 16577847527) (lf 16577847527)) (lf 981883680853491723)) (node (node (lf 15503581351) (lf 954865381355978810) (lf 15503581351) (lf 15503581351)) (node (lf 129206509461699) (lf 1130507971886301232) (lf 129206509461699) (lf 129206509461699)) (node (lf 1974509) (lf 909835988728627270) (lf 1974509) (lf 1974509)) (lf 9150287705672744402968)))) (node (node (node (node (lf 1597573) (lf 7527136356769936703512) (lf 1597573) (lf 1597573)) (node (lf 15772016813) (lf 1008911876090298432) (lf 15772016813) (lf 15772016813)) (node (lf 15906480325) (lf 138003608961118) (lf 15906480325) (lf 15906480325)) (node (lf 2023635) (lf 8191327254005001420868) (lf 2023635) (lf 2023635))) (node (node (lf 918828892453707908) (lf 8043735265026314502172) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12148170915) (lf 981901273039814740) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 828753600028393480) (lf 66526426882133) (lf 66526426882133)) (lf 3293449)) (node (node (lf 819738705199775878) (lf 9150611975841031946284) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3959832602) (lf 9150621013826612281444) (lf 3959832602) (lf 3959832602)) (node (lf 794712) (lf 7305604289999667413014) (lf 794712) (lf 794712)) (lf 3211615)) (node (node (lf 15033663640) (lf 136351522422836) (lf 15033663640) (lf 15033663640)) (node (lf 125908377247941) (lf 1130500273559961622) (lf 125908377247941) (lf 125908377247941)) (node (lf 7382851682) (lf 7305703377987562766374) (lf 7382851682) (lf 7382851682)) (lf 128651921014856))) (node (node (node (lf 2483200005) (lf 8043735262827291246616) (lf 2483200005) (lf 2483200005)) (node (lf 3020193804) (lf 116554004594760) (lf 3020193804) (lf 3020193804)) (node (lf 13893198023) (lf 1103500669249847366) (lf 13893198023) (lf 13893198023)) (lf 8121147447)) (node (node (lf 10134659219) (lf 125354795368476) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 123159530176596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769369) (lf 7305766411889671651336) (lf 66526963769369) (lf 66526963769369)) (lf 3162391)) (node (node (lf 12416393367) (lf 8633913994989921583156) (lf 12416393367) (lf 12416393367)) (node (lf 106115691372719) (lf 1130485978969063432) (lf 106115691372719) (lf 106115691372719)) (node (lf 15772459235) (lf 909828289865531414) (lf 15772459235) (lf 15772459235)) (lf 864774700399067160)) (node (node (lf 55528894275619) (lf 8265096208204882935862) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 1130511268944838682) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906480301) (lf 8191327237512327004198) (lf 15906480301) (lf 15906480301)) (lf 123151745466379))) (node (node (node (lf 188423) (lf 9150593950447406153752) (lf 188423) (lf 188423)) (node (lf 12819243183) (lf 1117015860944044104) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 8190984947447971807240) (lf 5839167571) (lf 5839167571)) (lf 16711884985)) (node (node (lf 83417800140907063963435012) (lf 8633895976193365557292) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802505322647) (lf 14630469718) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909905995) (lf 8191029985643268849676) (lf 52232909905995) (lf 52232909905995)) (lf 3211559)) (node (node (lf 85232590957989897410068490) (lf 112162266251316) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526449) (lf 1130514566271811592) (lf 12953526449) (lf 12953526449)) (node (lf 15906676901) (lf 7969732114849716273178) (lf 15906676901) (lf 15906676901)) (lf 10470088732)) (node (node (lf 99517413499013) (lf 8855464076158700388406) (lf 99517413499013) (lf 99517413499013)) (node (lf 50032947060803) (lf 138001058676774) (lf 50032947060803) (lf 50032947060803)) (node (lf 1080995317913600174) (lf 8191327243009885143088) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 15301927012))) (node (node (node (lf 614411) (lf 9150395794262824747036) (lf 614411) (lf 614411)) (node (lf 12953460911) (lf 1080976068271849548) (lf 12953460911) (lf 12953460911)) (node (lf 117112149942421) (lf 7231799291609604079624) (lf 117112149942421) (lf 117112149942421)) (lf 17248821441)) (node (node (lf 117110136348821) (lf 8634031084182186917932) (lf 117110136348821) (lf 117110136348821)) (node (lf 136901614297241) (lf 125358956118106) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332690034719) (lf 828744804740546580) (lf 53332690034719) (lf 53332690034719)) (lf 3293509)) (node (node (lf 10537361557) (lf 8412697181293080428596) (lf 10537361557) (lf 10537361557)) (node (lf 15235375299) (lf 1130514566540247052) (lf 15235375299) (lf 15235375299)) (node (lf 15503777959) (lf 7305658340891777351716) (lf 15503777959) (lf 15503777959)) (lf 1053941275965161483)) (node (node (lf 11879637157) (lf 116560715481146) (lf 11879637157) (lf 11879637157)) (node (lf 1053955576194228418) (lf 1130512369932877872) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1974449) (lf 972888582535184458) (lf 1974449) (lf 1974449)) (lf 774702704563159064))))) (node (node (node (node (node (lf 548869) (lf 810731500642664472) (lf 548869) (lf 548869)) (node (lf 1368201) (lf 8634058113476532584506) (lf 1368201) (lf 1368201)) (node (lf 42336231399437) (lf 1103512762401538096) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 7969876249829001691198) (lf 811091) (lf 811091))) (node (node (lf 81000834017446539126980612) (lf 9150404801462079504412) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080969475564880044) (lf 9150593979034708475980) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1098995421161226388) (lf 8781325793804024987656) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3219847)) (node (node (lf 7822230218758660702340) (lf 1080958476085805100) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622837) (lf 136354072559706) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195727) (lf 7231916391796985692180) (lf 123710025195727) (lf 123710025195727)) (lf 3260743)) (node (node (lf 2080595991) (lf 8634085131775761973300) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021443) (lf 1103478675661520916) (lf 55531042021443) (lf 55531042021443)) (node (lf 16712081639) (lf 999900283352629284) (lf 16712081639) (lf 16712081639)) (lf 100064618414134))) (node (node (node (lf 1597587) (lf 981868287690866712) (lf 1597587) (lf 1597587)) (node (lf 15772115119) (lf 116561118134336) (lf 15772115119) (lf 15772115119)) (node (lf 1695823) (lf 1130514569895690302) (lf 1695823) (lf 1695823)) (lf 1859795)) (node (node (lf 1433735) (lf 1026906483659030556) (lf 1433735) (lf 1433735)) (node (lf 12550824099) (lf 1080980466318360660) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882121) (lf 7453277314084833198088) (lf 66526426882121) (lf 66526426882121)) (lf 3260685)) (node (node (lf 1253401) (lf 128654404042796) (lf 1253401) (lf 1253401)) (node (lf 35738356244535) (lf 136354743648356) (lf 35738356244535) (lf 35738356244535)) (node (lf 17248821471) (lf 828753600967917590) (lf 17248821471) (lf 17248821471)) (lf 3244399)) (node (node (lf 2617548835) (lf 100061330079798) (lf 2617548835) (lf 2617548835)) (node (lf 954875284410613892) (lf 1103490770423824406) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906726091) (lf 972878685722574886) (lf 15906726091) (lf 15906726091)) (lf 1053954470104891403))) (node (node (node (lf 11074084997) (lf 116558433779736) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 14227767368) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 1130525565817438282) (lf 16040845519) (lf 16040845519)) (lf 16712130743)) (node (node (lf 12013723795) (lf 9150666010240467468316) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680279) (lf 125358553464916) (lf 34638307680279) (lf 34638307680279)) (node (lf 136904298930389) (lf 7305793433487435923464) (lf 136904298930389) (lf 136904298930389)) (lf 3326231)) (node (node (lf 14563877013) (lf 1008905279020531764) (lf 14563877013) (lf 14563877013)) (node (lf 105015844192430) (lf 1103478674856214536) (lf 105015844192430) (lf 105015844192430)) (node (lf 15504007331) (lf 7969849206241004863510) (lf 15504007331) (lf 15504007331)) (lf 981868287690473483)) (node (node (lf 11611185315) (lf 1008906378532274230) (lf 11611185315) (lf 11611185315)) (node (lf 126457193447558) (lf 1130534358689366042) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129856897071) (lf 1071957878195994672) (lf 62129856897071) (lf 62129856897071)) (lf 131950455947350))) (node (node (node (lf 1368199) (lf 126454038577176) (lf 1368199) (lf 1368199)) (node (lf 12819226791) (lf 1117018059967332424) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 828743704423596040) (lf 14295916691) (lf 14295916691)) (lf 2105595)) (node (node (lf 117108257235091) (lf 94563771940908) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651826838) (lf 1053967664244621398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51683154083866) (lf 828759097855049740) (lf 51683154083866) (lf 51683154083866)) (lf 3178801)) (node (node (lf 102265051635858) (lf 8486457135990288580660) (lf 102265051635858) (lf 102265051635858)) (node (lf 4765294659) (lf 1130534357481406472) (lf 4765294659) (lf 4765294659)) (node (lf 65428391780423) (lf 7969786158045244817434) (lf 65428391780423) (lf 65428391780423)) (lf 1116987274648551468)) (node (node (lf 1368103) (lf 128655075131446) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 1130512369261789222) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584202800) (lf 999903583229689918) (lf 7584202800) (lf 7584202800)) (lf 15704342539)))) (node (node (node (node (lf 286739) (lf 9150395792063801491480) (lf 286739) (lf 286739)) (node (lf 1351817) (lf 125356808634426) (lf 1351817) (lf 1351817)) (node (lf 5167939596) (lf 134703329247300) (lf 5167939596) (lf 5167939596)) (node (lf 2023669) (lf 8781541996272953114686) (lf 2023669) (lf 2023669))) (node (node (lf 112710479093893) (lf 102265050841116) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557187619) (lf 125358016593996) (lf 3557187619) (lf 3557187619)) (node (lf 48934106488855) (lf 7305604282303086018568) (lf 48934106488855) (lf 48934106488855)) (lf 3285391)) (node (node (lf 47832447000599) (lf 8634058105779951190060) (lf 47832447000599) (lf 47832447000599)) (node (lf 136902151184537) (lf 126458870415456) (lf 136902151184537) (lf 136902151184537)) (node (lf 15034212558) (lf 972878684514615316) (lf 15034212558) (lf 15034212558)) (lf 3195211)) (node (node (lf 6375596055) (lf 8634103146174271488052) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 1130512368053829652) (lf 55531042086981) (lf 55531042086981)) (node (lf 1974501) (lf 7969849213937586257956) (lf 1974501) (lf 1974501)) (lf 105562176667712))) (node (node (node (lf 872488965) (lf 1053925882802536472) (lf 872488965) (lf 872488965)) (node (lf 128655344124076) (lf 123158187999296) (lf 128655344124076) (lf 128655344124076)) (node (lf 6375989319) (lf 1130534361105285182) (lf 6375989319) (lf 6375989319)) (lf 2040053)) (node (node (lf 1140957193) (lf 8412697168098940895260) (lf 1140957193) (lf 1140957193)) (node (lf 3557179412) (lf 8634058127770183745620) (lf 3557179412) (lf 3557179412)) (node (lf 66526963769429) (lf 882806691161735176) (lf 66526963769429) (lf 66526963769429)) (lf 3244303)) (node (node (lf 48929945329673) (lf 7822239241346715402292) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738356211743) (lf 136355146301546) (lf 35738356211743) (lf 35738356211743)) (node (lf 2105569) (lf 828759098526138390) (lf 2105569) (lf 2105569)) (lf 3187075)) (node (node (lf 12013838499) (lf 1035927976699035702) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 1130525562327777302) (lf 1630279) (lf 1630279)) (node (lf 15906726093) (lf 7969849215037097885734) (lf 15906726093) (lf 15906726093)) (lf 981901273039798283))) (node (node (node (lf 13221601413) (lf 1053925882802651160) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 128649974693960) (lf 3288719399) (lf 3288719399)) (node (lf 16175079629) (lf 1130534363252768862) (lf 16175079629) (lf 16175079629)) (lf 8121139288)) (node (node (lf 1220629) (lf 8633886968994110799916) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 9150639019429028773972) (lf 65424633159703) (lf 65424633159703)) (node (lf 136354476007636) (lf 7969885227341442498568) (lf 136354476007636) (lf 136354476007636)) (lf 3277083)) (node (node (lf 14563877001) (lf 1116991671688036404) (lf 14563877001) (lf 14563877001)) (node (lf 4362584112) (lf 1103486371437723656) (lf 4362584112) (lf 4362584112)) (node (lf 1876069) (lf 7453376400973216923670) (lf 1876069) (lf 1876069)) (lf 774704900767711243)) (node (node (lf 125906229436579) (lf 8634058111277509328950) (lf 125906229436579) (lf 125906229436579)) (node (lf 40136939708425) (lf 1103490771363348516) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503516619794991923246) (lf 7969849220534656024624) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1008926169741606923))) (node (node (node (lf 79791760533807327459983364) (lf 8633850931400998748188) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 62126769446957) (lf 15704342600) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 7969660047360073564168) (lf 1744981) (lf 1744981)) (lf 2007277)) (node (node (lf 99516339658901) (lf 11543314476) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107974297) (lf 15435874390) (lf 101717107974297) (lf 101717107974297)) (node (lf 120410684874907) (lf 1071957875780075532) (lf 120410684874907) (lf 120410684874907)) (lf 3162431)) (node (node (lf 119859250946194) (lf 1026919677798563892) (lf 119859250946194) (lf 119859250946194)) (node (lf 13624713411) (lf 1103478675124649996) (lf 13624713411) (lf 13624713411)) (node (lf 531485236082262054) (lf 972878684917268506) (lf 531485236082262054) (lf 531485236082262054)) (lf 954862086109429812)) (node (node (lf 10847144912193109417990) (lf 8633941019886220738618) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129206375243971) (lf 1130525563401519142) (lf 129206375243971) (lf 129206375243971)) (node (lf 1974511) (lf 972885284000301124) (lf 1974511) (lf 1974511)) (lf 6862891440528599253016)))) (node (node (node (node (lf 1106053) (lf 7822257240352062128152) (lf 1106053) (lf 1106053)) (node (lf 828759099600830600) (lf 131953878499386) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130305886871749) (lf 134704671424600) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007219) (lf 8781650082664010203198) (lf 2007219) (lf 2007219))) (node (node (lf 112160656171140) (lf 7822338307344378200092) (lf 112160656171140) (lf 112160656171140)) (node (lf 3959840803) (lf 9150639015030982262860) (lf 3959840803) (lf 3959840803)) (node (lf 1777753) (lf 7969732104954111623176) (lf 1777753) (lf 1777753)) (lf 3211529)) (node (node (lf 84023517546408279848181766) (lf 9150593961442522431532) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638576115739) (lf 136354475212896) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510329944) (lf 7969885233938512265236) (lf 6510329944) (lf 6510329944)) (lf 3178841)) (node (node (lf 15101075613) (lf 9150639001836842729524) (lf 15101075613) (lf 15101075613)) (node (lf 117111747289283) (lf 1130488178931875862) (lf 117111747289283) (lf 117111747289283)) (node (lf 1925227) (lf 8191246171619522560036) (lf 1925227) (lf 1925227)) (lf 9060401224))) (node (node (node (lf 1409392645) (lf 7822338305145354944536) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 136352327729216) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695943) (lf 1130525565414785092) (lf 1695943) (lf 1695943)) (lf 2023543)) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 8634085149367948017748) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426865689) (lf 999900281473581064) (lf 66526426865689) (lf 66526426865689)) (lf 3178773)) (node (node (lf 101715094462613) (lf 100067638165556) (lf 101715094462613) (lf 101715094462613)) (node (lf 11732412989545260630046) (lf 1103463281693196296) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6778806339) (lf 855785094336987158) (lf 6778806339) (lf 6778806339)) (lf 702645106632753163)) (node (node (lf 1859747) (lf 9150503894947532996662) (lf 1859747) (lf 1859747)) (node (lf 56630151028807) (lf 1130500273828397082) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175177901) (lf 7969885243834116915238) (lf 16175177901) (lf 16175177901)) (lf 119855827861590))) (node (node (node (lf 7231862348606289805445) (lf 8412697165899917639704) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468967) (lf 1117012562409111624) (lf 7449468967) (lf 7449468967)) (node (lf 16107962574) (lf 7305541231908302716936) (lf 16107962574) (lf 16107962574)) (lf 16712130745)) (node (node (lf 46731190542357) (lf 819749695953223724) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642841255) (lf 136353669906516) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354476007576) (lf 828744804203675660) (lf 136354476007576) (lf 136354476007576)) (lf 3195173)) (node (node (lf 50031738724379) (lf 8412634130898297126964) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575601) (lf 1103490769484300296) (lf 12953575601) (lf 12953575601)) (node (lf 6778552356) (lf 8191327228716233981974) (lf 6778552356) (lf 6778552356)) (lf 954848891969896476)) (node (node (lf 12148056197) (lf 123157516910646) (lf 12148056197) (lf 12148056197)) (node (lf 48383411126280) (lf 1103478676869480486) (lf 48383411126280) (lf 48383411126280)) (node (lf 131407411994799) (lf 7969885249331675054128) (lf 131407411994799) (lf 131407411994799)) (lf 1035951068658057312))) (node (node (node (lf 83572078723204) (lf 8043591149838238384156) (lf 83572078723204) (lf 83572078723204)) (node (lf 11216124835161333678096) (lf 8855392030659290234956) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 396363501956268052) (lf 6493929528659879837704) (lf 396363501956268052) (lf 396363501956268052)) (lf 17249018049)) (node (node (lf 117110136316053) (lf 954857684774584364) (lf 117110136316053) (lf 117110136316053)) (node (lf 136902151184567) (lf 16643981398) (lf 136902151184567) (lf 136902151184567)) (node (lf 1126020317460381850) (lf 8191246158425383026700) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3350935)) (node (node (lf 1946370060) (lf 1116991671688151092) (lf 1946370060) (lf 1946370060)) (node (lf 14161600707) (lf 1130507969470382092) (lf 14161600707) (lf 14161600707)) (node (lf 16040911047) (lf 7969885237237047148570) (lf 16040911047) (lf 16040911047)) (lf 1008905281637974068)) (node (node (lf 15503646887) (lf 8412670162993851039802) (lf 15503646887) (lf 15503646887)) (node (lf 129207314800843) (lf 1103489672657010736) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177905) (lf 972886383511928902) (lf 16175177905) (lf 16175177905)) (lf 85772107743256)))) (node (node (node (node (lf 1204359) (lf 105563317338136) (lf 1204359) (lf 1204359)) (node (lf 12550774947) (lf 12885491776) (lf 12550774947) (lf 12550774947)) (node (lf 13758931085) (lf 134706147819630) (lf 13758931085) (lf 13758931085)) (node (lf 2023603) (lf 7969903275824812474438) (lf 2023603) (lf 2023603))) (node (node (lf 253969) (lf 8412670146501176623132) (lf 253969) (lf 253969)) (node (lf 12148170899) (lf 1008922871206690900) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603545) (lf 7305658325498614562824) (lf 48934106603545) (lf 48934106603545)) (lf 3326217)) (node (node (lf 83573018345606) (lf 125355869110316) (lf 83573018345606) (lf 83573018345606)) (node (lf 12819325107) (lf 126459138850916) (lf 12819325107) (lf 12819325107)) (node (lf 15101321433) (lf 8191048005539336503318) (lf 15101321433) (lf 15101321433)) (lf 3277151)) (node (node (lf 123158188490904) (lf 8633913996089433210934) (lf 123158188490904) (lf 123158188490904)) (node (lf 117111747289221) (lf 134702523662358) (lf 117111747289221) (lf 117111747289221)) (node (lf 7382851658) (lf 855785095410728998) (lf 7382851658) (lf 7382851658)) (lf 136348502523976))) (node (node (node (lf 4630683653) (lf 8265096191712208519192) (lf 4630683653) (lf 4630683653)) (node (lf 11879686309) (lf 1008922871206674504) (lf 11879686309) (lf 11879686309)) (node (lf 14966972619) (lf 1103503967784779846) (lf 14966972619) (lf 14966972619)) (lf 7986798679)) (node (node (lf 10403094675) (lf 8634112140179386712092) (lf 10403094675) (lf 10403094675)) (node (lf 1098977826827436180) (lf 8486529211176512684116) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426767385) (lf 7453340364479616499720) (lf 66526426767385) (lf 66526426767385)) (lf 3211543)) (node (node (lf 14563877015) (lf 102266661453876) (lf 14563877015) (lf 14563877015)) (node (lf 105015911309487) (lf 1130488177992351752) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369789635) (lf 972878684648833046) (lf 15369789635) (lf 15369789635)) (lf 83571943997464)) (node (node (lf 55528894341157) (lf 8486457137089800208438) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 1130512368456482842) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8855504637150434525356) (lf 882806693846089776) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 125353386082390))) (node (node (node (lf 319495) (lf 123155503644696) (lf 319495) (lf 319495)) (node (lf 16040468655) (lf 15033172040) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 5534689829625983565832) (lf 6107603027) (lf 6107603027)) (lf 9445854497302812229816)) (node (node (lf 83418980732527781374738436) (lf 8855256905078282829868) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7010591510958326464662) (lf 1026943867054456918) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909905947) (lf 7305604284502109274124) (lf 52232909905947) (lf 52232909905947)) (lf 3227943)) (node (node (lf 102814874558611) (lf 954862082821095476) (lf 102814874558611) (lf 102814874558611)) (node (lf 17248559289) (lf 1103500665089097736) (lf 17248559289) (lf 17248559289)) (node (lf 15369543845) (lf 828753601236353050) (lf 15369543845) (lf 15369543845)) (lf 10469212171)) (node (node (lf 125906229502117) (lf 9150611981338590085174) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 1130507971215212582) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080995317645164718) (lf 882809992917844030) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 15301640203))) (node (node (node (lf 1155085) (lf 98966515908636) (lf 1155085) (lf 1155085)) (node (lf 12953460909) (lf 1117004865827684428) (lf 12953460909) (lf 12953460909)) (node (lf 119311307415701) (lf 7305586267904576503816) (lf 119311307415701) (lf 119311307415701)) (lf 1157561459784024256)) (node (node (lf 117110136283269) (lf 9150539918246993887276) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 126458467762266) (lf 12953526453) (lf 12953526453)) (node (lf 52232909938719) (lf 7010438369321756573716) (lf 52232909938719) (lf 52232909938719)) (lf 3342661)) (node (node (lf 10537361549) (lf 8634058110177997701172) (lf 10537361549) (lf 10537361549)) (node (lf 8338874188302428700867) (lf 1103500665357533196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 7305703376888051138596) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1116991672695062580)) (node (node (lf 1368229) (lf 1008908577555529786) (lf 1368229) (lf 1368229)) (node (lf 1053962173398221003) (lf 1130514568956166192) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 17248952497) (lf 999917876880851032) (lf 17248952497) (lf 17248952497)) (lf 8264916047727113371672))))) (node (node (node (node (node (lf 548871) (lf 810731501582188568) (lf 548871) (lf 548871)) (node (lf 1450149) (lf 119859250413626) (lf 1450149) (lf 1450149)) (node (lf 5167988804) (lf 1130534360165761072) (lf 5167988804) (lf 5167988804)) (node (lf 811059) (lf 7453376422963449479230) (lf 811059) (lf 811059))) (node (node (lf 81000834017453136398098442) (lf 100066027552796) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1466419) (lf 123158993305676) (lf 1466419) (lf 1466419)) (node (lf 1098997070629994644) (lf 6125012661583527231496) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3227907)) (node (node (lf 7822230220957683957892) (lf 1116987273641639980) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136901614280857) (lf 8634103170363527299168) (lf 136901614280857) (lf 136901614280857)) (node (lf 123160269373646) (lf 855785094202769428) (lf 123160269373646) (lf 123160269373646)) (lf 3293511)) (node (node (lf 4228112411) (lf 9150593965840568942644) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 1130500273425743892) (lf 46734412161093) (lf 46734412161093)) (node (lf 1974503) (lf 1071957877390688292) (lf 1974503) (lf 1974503)) (lf 954863185621057590))) (node (node (node (lf 1597603) (lf 1008889885857742872) (lf 1597603) (lf 1597603)) (node (lf 15772115107) (lf 1008911876090413120) (lf 15772115107) (lf 15772115107)) (node (lf 5302214727) (lf 1103500668712976446) (lf 5302214727) (lf 5302214727)) (lf 1859763)) (node (node (lf 1695879) (lf 1035913683047989276) (lf 1695879) (lf 1695879)) (node (lf 12550824083) (lf 1117009263874195540) (lf 12550824083) (lf 12550824083)) (node (lf 48934106505241) (lf 8191147077034557440008) (lf 48934106505241) (lf 48934106505241)) (lf 3293453)) (node (node (lf 13745439023113) (lf 131952938975276) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244527) (lf 128658296356966) (lf 35738356244527) (lf 35738356244527)) (node (lf 17248821465) (lf 7305658333195195957270) (lf 17248821465) (lf 17248821465)) (lf 3285391)) (node (node (lf 3422855203) (lf 981884780365283382) (lf 3422855203) (lf 3422855203)) (node (lf 1026932878448541828) (lf 1130512368188047382) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9224444023324234498250) (lf 999900283486847014) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 13690830859))) (node (node (node (lf 13221568645) (lf 981868287690981400) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 119852807929928) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101190349) (lf 1130534361910591562) (lf 15101190349) (lf 15101190349)) (lf 16577781943)) (node (node (lf 14161207443) (lf 131951865233436) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 8634112170965712289876) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622493337) (lf 7969876220142187741192) (lf 123709622493337) (lf 123709622493337)) (lf 3162395)) (node (node (lf 119307280490633) (lf 1035926877187407924) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581121) (lf 1130500272620437512) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 8191210135125922136086) (lf 15772442819) (lf 15772442819)) (lf 1008889888475185176)) (node (node (lf 12148056227) (lf 1026920777310191670) (lf 12148056227) (lf 12148056227)) (node (lf 126457663250566) (lf 1130494776941264932) (lf 126457663250566) (lf 126457663250566)) (node (lf 61030076833839) (lf 7231979457584931782704) (lf 61030076833839) (lf 61030076833839)) (lf 136348502523990))) (node (node (node (lf 1630343) (lf 9150638986443679940632) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 15301640264) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 7010429355525432049672) (lf 14698569923) (lf 14698569923)) (lf 2056429)) (node (node (lf 99516339626131) (lf 1008900880974020652) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 1080989262411497558) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033282596890) (lf 7305703363693911605260) (lf 50033282596890) (lf 50033282596890)) (lf 3211569)) (node (node (lf 119857237680274) (lf 8634031088580233429044) (lf 119857237680274) (lf 119857237680274)) (node (lf 5033730115) (lf 1130485979237498892) (lf 5033730115) (lf 5033730115)) (node (lf 65428391780391) (lf 855785094605422618) (lf 65428391780391) (lf 65428391780391)) (lf 11543085067)) (node (node (lf 56628540203047) (lf 131953610063926) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416455883) (lf 1130514568285077542) (lf 120410416455883) (lf 120410416455883)) (node (lf 925744) (lf 1071961177267748926) (lf 925744) (lf 925744)) (lf 16107044875)))) (node (node (node (node (lf 548883) (lf 98966247473176) (lf 548883) (lf 548883)) (node (lf 1515697) (lf 126456320278586) (lf 1515697) (lf 1515697)) (node (lf 13758980293) (lf 134703463465030) (lf 13758980293) (lf 13758980293)) (node (lf 2056437) (lf 7969903271426765963326) (lf 2056437) (lf 2056437))) (node (node (lf 112711552835717) (lf 1080949679992668188) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557187603) (lf 8634112166567665778764) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 7969687068957837836296) (lf 52232641372183) (lf 52232641372183)) (lf 3293443)) (node (node (lf 84022336846697872777953286) (lf 9150566939844758159404) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711622809) (lf 9150639026026098540640) (lf 16711622809) (lf 16711622809)) (node (lf 14967062734) (lf 1071957876316946452) (lf 14967062734) (lf 14967062734)) (lf 3244363)) (node (node (lf 6375858207) (lf 9150611980239078457396) (lf 6375858207) (lf 6375858207)) (node (lf 55531042021381) (lf 1130514567077117972) (lf 55531042021381) (lf 55531042021381)) (node (lf 2040037) (lf 7969876235535350530084) (lf 2040037) (lf 2040037)) (lf 1008911878707740736))) (node (node (node (lf 1409359877) (lf 1080947480969412632) (lf 1409359877) (lf 1409359877)) (node (lf 128655344107682) (lf 125357211287616) (lf 128655344107682) (lf 128655344107682)) (node (lf 7449731143) (lf 1103490773510832196) (lf 7449731143) (lf 7449731143)) (lf 2007269)) (node (node (lf 3288473613) (lf 8634058096983858167836) (lf 3288473613) (lf 3288473613)) (node (lf 29140413874196) (lf 8855419056655101018196) (lf 29140413874196) (lf 29140413874196)) (node (lf 53332287332377) (lf 891813890416492552) (lf 53332287332377) (lf 53332287332377)) (lf 3260687)) (node (node (lf 48380189523988) (lf 8264961099116549947444) (lf 48380189523988) (lf 48380189523988)) (node (lf 96111964126363120197550110) (lf 136355548954736) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859683) (lf 7305703369191469744150) (lf 1859683) (lf 1859683)) (lf 3219847)) (node (node (lf 15235063971) (lf 1053942375476953142) (lf 15235063971) (lf 15235063971)) (node (lf 47833655337027) (lf 1130534358420930582) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906726061) (lf 7305793449980110340134) (lf 15906726061) (lf 15906726061)) (lf 1035944471588290644))) (node (node (node (lf 11074183301) (lf 1116976278525362200) (lf 11074183301) (lf 11074183301)) (node (lf 4228259887) (lf 131948912230472) (lf 4228259887) (lf 4228259887)) (node (lf 15034073292) (lf 5460866824533992112136) (lf 15034073292) (lf 15034073292)) (lf 991350)) (node (node (lf 29138736029715) (lf 9150395803058917769260) (lf 29138736029715) (lf 29138736029715)) (node (lf 531458844581576726) (lf 128657088397396) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 123159866671256) (lf 8191246156226359771144) (lf 123159866671256) (lf 123159866671256)) (lf 3293467)) (node (node (lf 14564139161) (lf 12080185396) (lf 14564139161) (lf 14564139161)) (node (lf 532528) (lf 1130507969201946632) (lf 532528) (lf 532528)) (node (lf 6778798148) (lf 7969885235038023893014) (lf 6778798148) (lf 6778798148)) (lf 810733703893778460)) (node (node (lf 12148121765) (lf 9150566945342316298294) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964745) (lf 1130514568150859812) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192090831) (lf 8191210149419573297200) (lf 132507192090831) (lf 132507192090831)) (lf 14630469639))) (node (node (node (lf 9740205138888510980100) (lf 9150359765465805717532) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446929) (lf 16107044936) (lf 62126769446929) (lf 62126769446929)) (node (lf 48933972254741) (lf 8781316786604770230280) (lf 48933972254741) (lf 48933972254741)) (lf 140754267570412)) (node (node (lf 117108525703317) (lf 8633995055385167888428) (lf 117108525703317) (lf 117108525703317)) (node (lf 136901614297269) (lf 1117021358502264918) (lf 136901614297269) (lf 136901614297269)) (node (lf 1126021967331868874) (lf 7969849200743446724620) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3244351)) (node (node (lf 1286173) (lf 1035926877187522612) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 1130500272888872972) (lf 14161584323) (lf 14161584323)) (node (lf 16040911075) (lf 999900282681540634) (lf 16040911075) (lf 16040911075)) (lf 954862082686615563)) (node (node (lf 12282290339) (lf 1026922976333332538) (lf 12282290339) (lf 12282290339)) (node (lf 129207314784459) (lf 1130534359494672422) (lf 129207314784459) (lf 129207314784459)) (node (lf 17248952559) (lf 999906881764573252) (lf 17248952559) (lf 17248952559)) (lf 7822122132363240767512)))) (node (node (node (node (lf 1204357) (lf 837753099346460696) (lf 1204357) (lf 1204357)) (node (lf 11745468579) (lf 136351925076026) (lf 11745468579) (lf 11745468579)) (node (lf 112713566560397) (lf 138003206307928) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056439) (lf 7969885260326791331908) (lf 2056439) (lf 2056439))) (node (node (lf 112161729912964) (lf 8633995046589074866204) (lf 112161729912964) (lf 112161729912964)) (node (lf 12282405043) (lf 128656551526476) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 8781388844198808289288) (lf 53332287348821) (lf 53332287348821)) (lf 3227913)) (node (node (lf 84023517546408279781031942) (lf 123156845821996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4161232946) (lf 8634112179761805312100) (lf 4161232946) (lf 4161232946)) (node (lf 794718) (lf 828747003898052630) (lf 794718) (lf 794718)) (lf 3277145)) (node (node (lf 15101075609) (lf 128654940913716) (lf 15101075609) (lf 15101075609)) (node (lf 125907840311491) (lf 1130493676490096662) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076801099) (lf 8191327236412815376420) (lf 61030076801099) (lf 61030076801099)) (lf 119855827861576))) (node (node (node (lf 2483134469) (lf 112160387203096) (lf 2483134469) (lf 2483134469)) (node (lf 3221594148) (lf 1117004865827602504) (lf 3221594148) (lf 3221594148)) (node (lf 1827023) (lf 1130534361507938372) (lf 1827023) (lf 1827023)) (lf 8121147495)) (node (node (lf 1812111379) (lf 8634103132980131954716) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319140) (lf 8855446078252865290324) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526963769417) (lf 1071957875511640072) (lf 66526963769417) (lf 66526963769417)) (lf 3195157)) (node (node (lf 119307280507029) (lf 7822257255745224917044) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115691405495) (lf 1130484879457419272) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181492323) (lf 882806692101259286) (lf 7181492323) (lf 7181492323)) (lf 774702707851493400)) (node (node (lf 1351717) (lf 112162400469046) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 138001058578458) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676941) (lf 8191246172719034187814) (lf 15906676941) (lf 15906676941)) (lf 119852807929867))) (node (node (node (lf 1105927) (lf 8486484142194890063896) (lf 1105927) (lf 1105927)) (node (lf 7449600047) (lf 14630469704) (lf 7449600047) (lf 7449600047)) (node (lf 16107962572) (lf 7453115184498247565320) (lf 16107962572) (lf 16107962572)) (lf 17249018073)) (node (node (lf 46732801155093) (lf 8043600165833586163756) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642841239) (lf 1080983764853276758) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867454554264) (lf 7305586270103599759372) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3227941)) (node (node (lf 85231410240267290920763402) (lf 8633995059783214399540) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197744817) (lf 1130512367248523272) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789637) (lf 8781623039076013375510) (lf 15369789637) (lf 15369789637)) (lf 954848888546885643)) (node (node (lf 15369412773) (lf 8486529194683838267446) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 1130500274633703462) (lf 1663051) (lf 1663051)) (node (lf 1080995317913796814) (lf 8191246178216592326704) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1117015861950873696))) (node (node (node (lf 106507) (lf 8412526031313100505116) (lf 106507) (lf 106507)) (node (lf 11879702701) (lf 9150539935839179931724) (lf 11879702701) (lf 11879702701)) (node (lf 46734747664404) (lf 828744803935240200) (lf 46734747664404) (lf 46734747664404)) (lf 17248952545)) (node (node (lf 99516339626117) (lf 8043735273822407524396) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639129) (lf 123159932829786) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 7969903243938975268876) (lf 1826911) (lf 1826911)) (lf 3178821)) (node (node (lf 15944663597068) (lf 12080300084) (lf 15944663597068) (lf 15944663597068)) (node (lf 15235342531) (lf 1103490769752735756) (lf 15235342531) (lf 15235342531)) (node (lf 16040911015) (lf 8781623041275036631066) (lf 16040911015) (lf 16040911015)) (lf 1026919680147488820)) (node (node (lf 127005875298467) (lf 8634031091878768312378) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314768067) (lf 1130511270421233712) (lf 129207314768067) (lf 129207314768067)) (node (lf 2105585) (lf 999907981276201030) (lf 2105585) (lf 2105585)) (lf 774702703623634968)))) (node (node (node (node (lf 1335431) (lf 918817891968155672) (lf 1335431) (lf 1335431)) (node (lf 15772000419) (lf 112163071557696) (lf 15772000419) (lf 15772000419)) (node (lf 15906480269) (lf 138004682702958) (lf 15906480269) (lf 15906480269)) (node (lf 2056419) (lf 8191327255104513048646) (lf 2056419) (lf 2056419))) (node (node (lf 647185) (lf 8634031075386093895708) (lf 647185) (lf 647185)) (node (lf 12550856883) (lf 1026937269984608340) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348809) (lf 7453232278088559411208) (lf 53332287348809) (lf 53332287348809)) (lf 3178765)) (node (node (lf 819738705199775878) (lf 8634112148975479734316) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12819325083) (lf 9150639028225121796196) (lf 12819325083) (lf 12819325083)) (node (lf 15101321433) (lf 7305649325995941199894) (lf 15101321433) (lf 15101321433)) (lf 3318163)) (node (node (lf 15033958556) (lf 9150422830154240180278) (lf 15033958556) (lf 15033958556)) (node (lf 125907840311429) (lf 138001058545686) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181451338) (lf 882806693175001126) (lf 7181451338) (lf 7181451338)) (lf 1105992))) (node (node (node (lf 4630814725) (lf 8486457120597125791768) (lf 4630814725) (lf 4630814725)) (node (lf 11879686285) (lf 1053958868151468104) (lf 11879686285) (lf 11879686285)) (node (lf 16040714443) (lf 1130525565549002822) (lf 16040714443) (lf 16040714443)) (lf 7986798647)) (node (node (lf 12013707411) (lf 126454307012636) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296204436) (lf 8634103163766457532500) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103971162662587912732344344) (lf 7969849198544423469064) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3227927)) (node (node (lf 119307280507017) (lf 105565196386356) (lf 119307280507017) (lf 119307280507017)) (node (lf 105565935583414) (lf 1103472077786349576) (lf 105565935583414) (lf 105565935583414)) (node (lf 15369789603) (lf 999900282413105174) (lf 15369789603) (lf 15369789603)) (lf 954846692946640920)) (node (node (lf 55528894275589) (lf 8634031089679745056822) (lf 55528894275589) (lf 55528894275589)) (node (lf 127007486173379) (lf 1130514567479771162) (lf 127007486173379) (lf 127007486173379)) (node (lf 1957999) (lf 891813893100847152) (lf 1957999) (lf 1957999)) (lf 125351037157387))) (node (node (node (lf 581639) (lf 8486529178191163850776) (lf 581639) (lf 581639)) (node (lf 1433767) (lf 1035953265466703944) (lf 1433767) (lf 1433767)) (node (lf 6107619411) (lf 6051198663690790535176) (lf 6107619411) (lf 6107619411)) (lf 2056427)) (node (node (lf 83418980840614172431630340) (lf 9150404810258172526636) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 1053965465221333078) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 7969687071156861091852) (lf 52232909840411) (lf 52232909840411)) (lf 3260711)) (node (node (lf 120407060603027) (lf 8043735278220454035508) (lf 120407060603027) (lf 120407060603027)) (node (lf 17248559281) (lf 1130522262853320712) (lf 17248559281) (lf 17248559281)) (node (lf 9003074083391570215076) (lf 7969741122048971030554) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 918828887084204043)) (node (node (lf 125905692565637) (lf 125356540198966) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 1103489671985922086) (lf 58829979639883) (lf 58829979639883)) (node (lf 1076488969238724782) (lf 891817192172601406) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 15436144742))) (node (node (node (lf 42334217805837) (lf 7822239228152575868956) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686381) (lf 13690912844) (lf 16174686381) (lf 16174686381)) (node (lf 1098997070630109380) (lf 7453160220494521352200) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3162371)) (node (node (lf 6641530511650192507012) (lf 116559775957036) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288703129) (lf 9150639022727563657306) (lf 106115288703129) (lf 106115288703129)) (node (lf 105784551419033653416149022) (lf 7231799298206673846292) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162439)) (node (node (lf 86322065875085) (lf 9150566944242804670516) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 1130534357749841932) (lf 1613893) (lf 1613893)) (node (lf 16175128805) (lf 882806693040783396) (lf 16175128805) (lf 16175128805)) (lf 12080021511)) (node (node (lf 1450151) (lf 1026922976333447226) (lf 1450151) (lf 1450151)) (node (lf 1053962173263995074) (lf 1103500667773452336) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 974947) (lf 1071975470918910040) (lf 974947) (lf 974947)) (lf 9150359763266782461976))))))
set_option maxRecDepth 524288 in
private def p27631 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ac0518e43031a30aa0f2ceb70cca199c77f8ecf1e6a07941b08edd04160922767c6230c2e3b3a77fc6230c2e3cb4767c2e703e23b3a03acf33177201d477f8f2d868e3cb47284eff8cca3a947998bb900ea07941b082fd1dfd079632f866303c901d603a8f330c46185c0f882df05d63bfe728865f132e27b6145831a80eb3b3c03a8bb2933b0bc41b041e59e5a27b203acea51e6619940f2807506c20bc4184865f13ca3ccc5dc865f0cc60b1c3f18b951df2046a03ace511e6626740318bb31d4a2ed45dc82950c46185c79682df05ee3bfc058819900ea2cf277fcf2d05820174127865f1e720ca477f86e10e3e1ac479d87e501453cee21280aa9dff017432f86631dfd3ce602e865f0cc609c4374872b0dba3bfe77f81e8933b2ecc5dc86230c2e197c3318b9505ce0b1c796899c9e671bfc752c2951d4a3ccc32f8663124a09f41a04ea59ca2188c30b8ea517723cd413e8f2d041e3ce279ac65f12493cb632f8f2d064a28ca796c65f13c93a961078eb70cbe3a9413e89249d4b197c51986230c2e0b84728865f18160c944f24295852a39420fdc1fb05bd1c4e32f8663045e008c75242959e5a0c8c18d829505221c4c75b8f348e2708cc330865f0cc608bc1168019004e06ac0d880a904960964131840117622ecc5da8bc5177e08d402e81e900f610ac5b486e1012e1c7c201871307c60d9c20e8bba9e7307fc16f4f3784162eda79ac6230c2e197c4f282e104060b9a796c60f0c46197c18c8291051627944cb82eb05723cb43318bb91e663cd41a0416b8cc2198c05e817f02d53cd632f8bb705e20bf44994f3384b61bfa35bc6b70e5e1a52798c45d0c15392e7258b3c9e5f10e40554f2d817a3a922efc5df0b0e176a795c2690dfd3ca614582aa96f3198432f83fd16f2100c01680829e4f1cac36e4f25824e043a791c0b1015e2cca34bc72b0d2d3c5e02e8f16822f016c0518ee9022d3c86330848f0a1e2fb278fc52903413c7605880af1dca2cca78dc6631e3309841a04b798cc2197c73783fd08262de2734c0431cd13c5e017806a98732f9c2b48c389e2b1cbc3504eb39d6609ca789c6610cbe2ecc5df85691cde2ef2773cee70db93c462208ef49e1f0e242aa4f0d8146020c785c6a90e5a1a7a784c529089d3c1e057823504e53c1602080929dfb198c507407580c601d4020804303053b962198efc8d2310ac2178c388d031b6437086810d221a4c3838ee48e071ab4051468981461aa435686810d121a4c3818ee59dca01ba781c72b0e053c06370871f0e0d3bfe0d182309dfb198432f8ec09df70da424783bc8dff1bfc77186630cbe188c30b8261045a09041a0834504620bc400c801f05c6085403ac13900e93be601182309def2ff47378bfa9deb19842874ef39cde30fa37fc6ff1d853bc60358001021d3bbe04082710dcf1a8439786e69ddb10cc0554eeb8e561afa774c6bf1dcf1cac35646eb8d221baa772c00507753b8e1328ece9dc3060475746bb8e5a1aea758c06b01463ac43494ecf8cc6197c0d88230983f09847678c1e9d8f3b1c36c4edf830a043a76cced904823b0a76ec17d1da13b6e39686d89db33b0c76bced30dfd3b5639786c88dff199c331865f0492098437f471184921bfe0d582308d9b10f4287468d8e5a1bfa342c72f0d55001e0ac86c90d9a1a1434686ab0e22028c00383e09da7198c12d835506813b46331866102d13b3e331835306813b3605d811a8dbf1b0439386de9d97043c0358ec98d763b1e39686929d8b1cbc35b4ec38cc6197c75d4ec188260ff275fc6910dc13af637080a30d221ac275bc6630cc23ada75dc26104593ae67218c4c9d6f030c0b64eb584e23ace05186e51d631cb43544eaf8092024a756c6610cbe10b42148c411cde311a755c47d02093aa624a864c9d4f075c7364ea58cc619840b64ea38882143a750c9211d3f18dc3274e9d894a242274dc26706813a6625b864c9d2f18dc3264e918c663a42328c4a10ca13a5622d84729d2718f41db84909d230a5c15c4e8f89461452746c6450c5a19d417a865c9d1703b4183c62d05320c1c15c4e89860618c414c80f505713a1e3318321054a08aa2f4c5e90cdd3a1601180250a95124e32084a3021a124a741c26104513a0612f822a9cff126473ec45b08e139ee00b8025074939e667882351ba539de1908e75835639ce130822a9ce30ad405f80fe9c9f0dcc7274e6f88760dcc2004e6d8c660bf415b4e6b826202ec07f46ed8e5a1bb21e0c067078139a6030814100e9399e3828e658e4e1b022b8c3c30ae215e43154e6385320ada0d7c0a7005106b60d681af0c553986033843b0781397e0a784d69cbb04e40cc4e5b8272066a72cc061029a01d272bc0bb020139562918e53886e1152728c65f0cc62842727c43b07f13936296866e8a4314843374e4b96b6137c5b14e498332066c723c67b0cdd38fe1b68e3e9c8b10d4033836b0785390e29184370a15390603080749c7f103c21983f89c7b10d41e04e3b8c7612ec3284e3987ba138a71bc1b1045138d631086131c6716ec3374e3187ba139a717c63b0ca138b62318465005138ae3288603055538a613685e69c4f0a441928316944f06c412f81f8943713e422f84e29433286425084a51435286650c84b7144d389671289a5096e2712712c4a1094a26a2711c26d046d) (q (ReplayFast.packedGroup 6 0x3d6e2cb8be09e9b0f8420184509e87068c1198f42980f08f437f823d00f201645f981870bbe301c12b80a30d5e1ac4393871f0e3a1ca47a68bfb086a019c5f98c0704ae061c0438ef51806172e28085111eae17842e58561078d3d5e21a84549e9b08f42ef80871e723ba277bc6610cbe3bda7a1c07900b2028c356872b0dba021c75a81e90582281a774c3ad0c2e187c2be866117ae2f1c6034ee79806123c5cd4ecf8a6e166a5f5c43518452f860c38189185508f679c8ed30479137677380a2847b08f40438beb0db213747728c2289bb13745ee86610c3e185c1d68be097d708f45ee80870cc2187c30b843508722fac611423d810e08f42128eaa847b165c11e8ece9dcb019c7284ecf810e3aaa11ec4391eaa08f421a8c2c847b061c03c805901461abc393871d010e198430f8617075a15f411e850397da140c57e83b714ad08f60438661178e061c03c8059047a028a761c72f0e193aae33087d11ca309640554c3580b2028c354872d0d2601bc0018ebc985b02a404386610c3e185c32f8663188215f45808afd0b823d5c5814c1f97ba2f1c26e4b6b85922daa5f5c4dd17c315f45e3c56915f92de60518ee902212856330865f08011bc61648b7e8db3197c76742c3830e01e416140878b2e021a369c6611d462f92344c6ab0e5e1a0c354872d0da61a4c03c80590cbe198c11682310466006401181a303562f1c018801300d6070403780b7024a0aa41e783cd17062fac7558be0835301640d445978cc2390a11ec6ad0e561b74354872d0d263ce45f783231eaa016432f8663047a09640d28f4f046207a4092801f00460b04163811b175d158e1638eca862b093c1298bd6858702e41638116835315a475e40878bbe021c626865f0cc206a47378c3f085e01e479c8bed04aa15a42b182c31856061c18a4563810e06a40588f7d04b2300a18ac3150cbe19847378689187d0c5632f86611cde30fc1e68e3f186906a604381a901623d3460142c984b23d0a0d4c087188a06a461580870dfe198c12d8f7906810b0e02c865f0cc63ce41308ec317da08c41a28341046609540d182c1068e07a436c872d0dca09c47bb41a99e72021c5f685df189a10ac03c818700b2095c05186af0e4e1bc427081a9066a394416482c30b2e182a0d4c079030e095c18a85630351159e320860a810f3ce42ef808709ba159c756818900f2198432f8f7b0152092c130825908023d7c5ee8bf306da15a40588f751841137660f8c2c810f3ce42b386610cbe3dec0548401004e092c3318259045e021c7728b6e810f08cc2ef86170cbe19842b38e6f0c3e15f4200836d07fa1374756818900f2016433180a30d521cb43498c371dca021c5088a0f0b8228542268a0909f22802043c07900b2028c354872d0d3e197c33083fd0806055418a808716f22dac2b481a8986f01646208f5b186d3df632f86630462007c7764f7b8cbe19842b386630462009c7b0c43308011b2601680848acf159c12580a50bbe137c756818900f201641308f3904b230945f38bfd0162028c35586af0e5e1c9c36486f11ef60cd419882c1058e0d1c7b08c130276066408d816f0166055a7bdc5df1d5a01e40c485670496016426f825917fa02c479c8be7188e098461280a9014a137418a81a90ac20f1c61c41a981461ab439586dd1d7a07b40d482c90c15159e2ef84df188e3ab40c480790ace3dec7be4567816202b45fe8f4316f5158e2b385630c153df602c865f0cc63ce41188be7003e009c0d182551d7a15841e18c389ef7029c2ef84df188e3ab40c4807900b2197c3318f3904622f9c01181a3035609545e780a300621aa4356872d0e561a4c36e806b03d20494160811b068a3d841638c249ef30d4460d4f779da6300a5b7c0b1015a2dba7bac3cd0d113dce200802101553dc632f86630462007c0554f6f824a04727b6c01f014a08c27b5c2631e5d3da621a80aa9ecf198c32f82630462009c330843f0801177e21c865f04c6177a7b2c57b078d3d8e626848f175d1ace35980a29ec32eb426f8ba89ebf198432f8c23185639bc26f8c249ebb049c0884f5b80660f34037468980b21a22348c6911882109c6234f598d52028a7abc27f04593d567aa825504ae2f727aacbef04a630b2779cef318893af675e81ea9e9b083c60d4f359e6a1b82503c6610cc63d341928a069ea719845154f4f80b23d3a7a8c6970dd13d3e018806a847b08f45e94ef180b23ac20b5c02d005e2dac0b58b829d970164778871f0dc207a400680031d953bc602c869b0d863bc2756c4311d593b9e77381ec9e9b19844e84f4b97e60b1c5cd46cb9dd61b2a342c01301461a143414f4981763d1211ec1ab04793d1e05484549e8b018c08e432f830e01e419747098dea1c227a1c65f0cc608fc1164ecf84ba3b3a197c32f02ae1bcc38f86ce9e173c2c051423d8cbe198c11e822e9e831a5c3514f3f88be13e42724f3d84b60d0279dc25904613ce632f86631e653cd638f86a69e6706c412f82309e5b1c7c3474eff82860d82767c5f10bb53a9622e84b508e52e865dc8eb717410a5675b8bb683cb0a2c1564075852a3a9479981e500e92dd66058213169d07960f28eb71742016c5f986610cbe198c0b681691dba008c01280bd02de2dd45c48077015e00d404086a10e5e1aac11880a90496098c2008c2d184a) (ReplayFast.packedGroup 6 0x19843e78f230146068435785110e4e1c74280411d862a061c03c80870c46185c5b28bef189a018402e84df09ba1ac40a5820905820b9c5e98e5d034a05bc0f486e10e3e1b3c0ac80b3023905ae332824106c2177c109816b05e20d4409d8067024107ae02e81ea8d23199c32f86630e2208b2344cb5b0426304a2cbc0870b2e2d1a2e5c6af0145165e60184df0426137631186170cca0b7c1b086b0875b122c4e54351810e19845a18b3b1c960b1c4e842418cc6197c12c8231003e3da412042c988be38e2120c6630cbe0964118801f0db20844120429588b6182a120c16b035310dc055416b8c2e187c2be80870cc22d0c5b28b571c962f1a08bcf0b0109021e08b8ee3010e1bfc08b4087822e021c31186170cc6096c1a0834506a20a541714117810e198432f8663022e2ee40b680250592045c0b58f3917b905ae0438117174205ac0c68597185505ae0d4811717e6021c5d08bb90cc2198c0b680bd1712049c3948f170d261cb4354824d00f60164051842508521b4a08bcf390cc2045c043816b0d9a08f20b5c1a9062a197c33081171cde0f5c043866302d63bdc5de8be501623adc0b680bd16dd05ae0d481170cbe1984331816b02da00947b0416b862a3d9c1eb808700b22f145da8bb31e2610bc0588433142a0db45dd83cd186a1a0400481ea822f3ce408b85df0352021c3308f55075a3adc0b5818b047a3a8c5d3416b8352177c08b8f55075a1984331816d017a1ca475b8b7f0bbe3d540d48117075a3adc311861705ce05ac214842b0b9505ae389807b0cc2198c0b680bd01661ca475b805901461aa4356872d0e561a4c35f8b9309ba09040b58b9916d62e0a120c07b00b2028c356872b0dba1aa439686e50d3e08cc043807504e63ad42e08a071d7a07b41ee8003034a0b1c0428b9704822d9a26ec05917362e1c5f58bd6875b021c5e28bb5177e2ef45d9807b08560eb4788823c875b02c4043807500b2197c33180a30d521ab4396872b0d261b9436e83ad172a0b1c26e81e90b82068c34443ad8162021c32f8663075a008c05d822f170208cc78b8271024a04b41a38f1f17810eb6033808700b20eb47a7806b176200ac01981ab00520dac5dd43ad80ce3dba08bcf39010e045c11e843716d1045e0d485df1eaa2e34330866302da008c5c7850f0bbe3d540d48b8d1d6e1ca4330866302da008c05980bd171e0eb434880590f86028c356872b0d7e1bc42ef81a91eaa2e3475b87c30cc2198c0b680b30e520eb434881170e2608cc3ef47c38c2e0eb430f857d00f6311c5d48c451872123c3e147df875a185c30f857d00b21f7c75a85691dfa0c9426e411797fa3d2c5cd8ee700f6045a5c7c65f0cc602a41184b8d875a1a440438661178a2efc5d98b8d1c8608f25c6c56900f6021c5da80b100b23af40d28f3717612dbe5d38b6f17192dfe5f38ba9171e2dbe16381271d952da604386610a1e08f2394cedd16dd1bc65cc8b831e423d72164cf61184906a60d482590e5106a679c86f103520b240438ee517791bc636c81a90de20b2612c82c88fbf1984331816d01663adc043823d175e3d8c5f782c7022e02b45bf46f18c2e187c1d6857d010e2f145d9856904b21f7c05542c98cc2198c5e141a983fe021c21b80a90cc2197c33181a90de210d45de41a981523df4043823d0db23d5405486610cbe198c37884250152021c32f8663178a2ecc5df807b059208c45b481a3015a06a25c9c059175e2e4c5f78beb858e3c925bfcedd16fd2f0e0b68bad803a02aa5b5c12700d51f4634686928db310e436c4729810e198432f866317721bc677c816c847b062c0c78bad1d6e2f0a043c087047a02c42ef86610de23ce477487d117f610d41e38661047a02c437885df010e2dbc79c8ee917f610d42c3845508a2295c294841d18020f445fb46f183fe08f40568b6b0bbe1bc40438eab010e177c330861f0c2e10d42be8bc718591c3676a87008da7143c61546b1940e3d4a11ec23d0bbe3ab42e5842f0856165c330865f1de5172e3308eb887870bdc16f423d847a1bfc79c83c28a0701947b243c38a063d6c03c80590bbe3d5460380870cc2197c1e18c2317d62f740338e6f184a0f1c05186ab0e5e1c3432f86630ac23af40d18011045e0f8411984031d66178422843c38a063d6c03c80590bbe3d5405186b10e3e1ca435787270e3a021c1e18bef17ca1b4c03384350b962fb21e1c5031eb601e402c85df1eaa028c60380870cc2197c3318c1f186e02940548561188230fc58085c11d6608cc1e18027045d30fe35787270e3a1aa439686e50cc2188c30b865f0b2e30fc58085010b82144413a8347140e0b9c16f813b034131061e38c40986f028c354872d0dca197c33184dd1d7a0b040d18a07045e08cc1384c1f980e197c3318f428a07185c2ef861f075a15f404386610a06307a344c22f04663aca281c0870bbe185c30f83ad0afa3d6c03c80591eaa028c35787270e3a198461b86891dea140a344c0a908661a241b48be6986f021c2ef8f5b00f201647aa80a30d5a1cac36e86a90e5a1b94603865f0cc63d7c61b85e11d6609d41198a07045e0b040d181e8986f185c30f83ad0afa021c3308bc7010e0eb403c805901461aac397870d0d521cb43498661186e38fc62383691e993d7e2ef8f5b1eaa301c32f866301523d0e1188f430459))) (q (q (ReplayFast.packedGroup 6 0x398e33a866e821302f40b241038212005c0814e6184c20d0a725c46108fd38f62d4866e9bc319d4186865c9ba70dcc18a4dd18cc219ba6b9c6710cdd34ee03b83ab837a08ea1d1c3a300360eaa68ec6270abd34662308480998711842424ca383ba0af2626c2990579311e17f82be988b02440b0818298830e6c2424c3f83ae0aea61cc6770cdd30de14b82ba986b0e6c2af4c2d893611ca615c53b0b4d30961f784ee984705842784c1f80f201ec5e14c1b8c120c6a609c6790cdd302e2398c078c021932601c37f0a9d300607c848497fb14fc29e802897f711842774bf781f60af25f9c0ef090108e6136823897df03640bb4bed893619325f5c6390c992f9e318866e97cb01ec03b840897bb01ec5e34bd78c6a19325e9c27d06c12f3e03c807702e92f1e299859e97871174273470784c20c7c1a2400980ba1c1c7818ebf0e0600240f54bc1809a02521ddcbc1030a0eea5e0cbc11a3206346b94bc18316061c0c78d1c877706240c38d4680df0eec3e8806e97732ee4651825719512eee2a085a6977309441278cc2976f2ed46ea83d11ba12ed61e683cf1ba52ec60208094975f030c0b24ba98b76108a5d3c18b058e043a1adc0bd02f60592122c0a908a1090e1ad8ee1030201241228243033a2e043188e4c8c1f15243074ba18a3a2e7e21b850c8a1f1364287435b86b63b840c08049048a090c5c0863117350dde1bb83750c5508061008de097370d7c3374b99802e3d122fec1810bf92d0e1228b42972f06947a78ec703d12e5614b82b69727148c0d04b8f9e82020a2fec131033117d62fe85f50cdd2e36056802d00d52e26291819e970f16cc3374b83829e2d6a5c0c101021202fc15b4b7f86ca0ee25bdc5cf01552dd67a2802507810b6e3e783a885af0b6c16b862a96e711041e34b6f814605625b5c43516c51a2e0888e650d150b965b382e496d310d42274b678bee17cc3374b6585160c5a5b1c36b07812d7e01383a696b7196c2694b5782221aec35a4b5388de0372365c1110d9605620d6c1ad03c52d3e0928b4b808239025a3c0950792067a5a1c41f012d2cf62d6866e9677008c06282b903c52cde13380aa96670c8c1a54a278d2e01aa503c41d012d1f7e1b583a88f9f0dc41b7862a848f012c1238421012d1f0e13383428e5f0a24155472d849a1cae0578037046a1ca2172c4550792114216ec2dd0c3a0b92003c07b000d1ca603b8eee822f01dc08b457180ce15c2340c05f0d010b0e12982c28e4f10a477d47238cc639da364c0770d911c860438e4a80df0164037406b80b201aa038c05900e101b602c806c82af01e40ab41e980ba07a2042c0770109022603b808882b301e40ac415b80f2056a1ddc05f0775020603b808087c701ec1f143b980be0ee21dec05f077907b602e81ec8223016c088411380b6044a08ac05b0229043e02d810e87c301ec1f0408380ee020a343c72b0d0d1b5e39586d68e3f1cb47ac467f8e5a19fa38ec72d0e451c2e396870a8deb1bd439047198dea1c6237ec6f50df91c5e393871c8df31c9c38b46838e5e1a0a36ac72f0df11a3e39786d480271a3c009468b8d16004a343c68700251a0e34180128cff19fc00947138172016c76f4503886a140a388c04f1ce11bce0338e3c857718cc15d42bd8c660af20fcc06503f10c863318320890318c424044f18cc213c2279c66109e513d633084f489df1984277412380c6048a2afc62f0abd121e3188486890718c4241447f8c6211fa242c6310909169e32f85a6857318cc15c42bf8c660afa15bc633056d1976316865c878b019c1e243c780ce0f1a059c3d701651bc63198e628dcb0dcc73046e1808e396236ec065144d1b660438b628da7021c5af46d1810e2d6a367c08716ad1b360438b528d8f021c5a346c1810e2d0a35fc08716751ac60438b368d5f021c59e46ad810e2d3a353c5b70cdd1a8629e837c8d13018c0988ecc8c1f151c01445df8176047e031811e89c319f433744dd81623c5a1e4c41f1c99048603181208237018c09c811a86a314a422a431580ce0f2211ec65b09a9082638f86f28403368c1638d3a823b062c76540b39da601d2051c72d0d8d01d61008c1300ea080460540759e7204740a986230c2e3adc10082e100ea19942ef83610d620f7c34486610cc605b405980171da23b7403d860f0cce0d4426e831509c2108c7218e59048208f432e812503262e7c08786c10e4e1abc0518209015e2dca104cc031802122c71289c88403177c08e8eb7010e1a845ad8c2517fa2ea41008209062a016c5f38bcf058e06940f486e10e3e1a9c76e8ed116f605bc355c077015e08d401b80808d43084c35046a980263cb437046a1810e2d3c344c07b1da205ec0b78edd1d6e021c3308b4716763c8c5998b37049e016c0c580350d120204350872f0d56028c2148e4316c51a2611987128bbf0474330866302da008c32f86631e75138627086b089bb13745cf4597810e2d2a280c0bd005113861ee89b689bb0b1c5ed435180b601745cc411d9e7204745db808704262cf2120c0471c81047608e808716e904763308e43023905ae270860a823b021c344816b0bbe0904043811d0b2e0d445b1821318350d462158315030e188c30b84df09ba1ac4173813b042601e40438351033206840b781810a222cdc28080b70e42056437a86d086a3) (ReplayFast.packedGroup 6 0x18c63084551f861f041e78d3909161ee23e0c06700ca018c6fa8d3d1b4a37fc24785690b0e1f02630cc4f00ce021c8014c4f8db2019c0308c4f0b2e32bc6598b4909120f2c6568ce31c9a1ee2627cc4f18c231a40a1873c98d301845ae86d31f95318636c806700c601846308ccd1902123c3e44c618db2313c36880a700c2008463081431ffa2d9c50a807518c73cac3634c61814e02940338061003e114463186cf16aa14b46304c63814e114424483cb0f8a1d84664852d00c21b34052801f18c319bc62fc5bb18bb16b41154761814e02946538ce304161074124876118ba3dc43374c5d8cf638a43c64c4f8da21b64053806700ca018c03080570d62318c6358c65166a31746308c6d085a0634247824d079631a467190090f1a1ee463784510f8a100c20e826f04da313c08b820b006e317a637c06100ca31840338c6b0042005422685ed074e31bc2bf90068f73029c22a87b90bc212dc7ec87c6a013029c7238e00a00f15a43e046d18da2029c0338061041e401c6578cb316920f2c2fa8cad20021152803c6d1014e019c2fd84552007400c6fa8c0f07a240046f45003879a0f3c7f18ded2003338c7264e1998760f446174c3d891e1ee23eac20f1bd91b6636c8c3d0faa400470c4ff1837a0ac270cc3cd079e3f8c2968e189fc7329c6184e19879e0f34043866f19c6148c70d4c3d8faa400436c8523187935ee7f8845099c7029c20d8fe308a11cde1368736944f02c403380651af6338c0188235144e1b2261ec52d010e029c0338e1f187a0f448018e18a00b37f41078dda8db31f5480085230db13f462da866e876b09340d28235022e02141da86a31e4e07aa664c06700c22d745aa83cb16a1329e01080150c6218bc1d446d9814e019c0308cd3196a333c7e883cb1992082c36c866b0cf619dc107878d08a21f14653841d04da09243b046d980c2019c6678cd30796332436c8b61014e400e5b3866f08361142800c5290fa93ff600e80150c663ff27ffcf53003a00545f381049ffb18c408246d1814e01840108a15016702cc3684ffb814e17cc20884509fdb180c15647d59fda029c7e687d708aa161c3ea8ffb094a1ee27fdcfcd1d2e1f5a7f6c5111fd9304e60981a09ff319e47d64ff798263f9a7f6cfcd1fda144a7fac02d1d613fce2fb866e801712dc32940098012002c1de474b8ca61d2a7f8c58d074d3fbe1f785a69fdb12dc24f87c69fd713ac2854fe9829211f426b4fe7829e06827f0c0a700423f82796c36907c11f660c28f2c8efb117423847658eca1df40de87d89fcb06f42aa4fe3804200542d98559074d3f862d985a907f501be008800300dd3f7e144863e9fbb0e2c23c447588b611d27edc4950a293f662c887c49faf008400a855907513f562dc866e9fa7035c23c47478e8e125c25587948e8f1e6424c87b88e7b1cf43a387b909721e523a3c4a3094e1e6239ec7470e7a127c3a14fd180ce018c0308cd3190612346674fcd80c23f447e64d2b9b7612346954fd1814e14327e7cf850cdd3f3636c862d014e11546b98f85814e3e127e5c0a71c032d9c22a474f9bee15a470047338e9e1cca7e4c5b903ba3f1e68e82b69f8b18f47594fc3814e3e1a004c24d00111a0634081ea9f830a7c1904fbf86ca0f2c1dc48b3914a12844594fbd834a3eee12a81ea9f7311fc0824483803600840138e2d09053ede22183149f6b04f40d04fb3882e0db41fc470384a202bc381415b89be056a7d8c17d01251d561bd862a826304c47a2473f818e048a39cc3a1009e157a399c7330e7e036439c474f9f621d3c06b87549f630354069876c9f5f01fc0bc4fad8cc619ba7d5c64505f219727d4c38b1f4f14cc2a74fa58c0211ca7d1c2ed1d213e861c4854e9f3f15447cec5ff0c9d3e6e298854e9f33149c23f4f97853a03ac15e45998b8214dc2cc4f959be232dc1e68df89f27326c6cf83cd1b413e460e782be9f1f19d4264865c9f1b13dc28b4f8989f23e227c5c0d51ed118fe31f85370c153e260868d3e9f0f17b422a4f858be611527c1c4970a293e0631c8bec9eff0e342a74f7d87ba286a7bdc0d705593de631d864e87b70a241ed4f7785120ab21edc0d305590f661ec83db0d093dd62568c0a9e9b12bc7a64f6f819a060a7b4c45b093a11ca7b2c0d905593d8e0c18f5f819a0ab27aec3dd0b3d3d6e22e84af01ae11ca7acc1b71e5115be2b7862a86330a4418c4f558a6615427a9c6330cdd0c660aa83189e9b11742394ec99a1a35b40b88ce8821f3b240874f4b809a025a248c5ff0c0a12427a1c1b3036a18aa33fc05d034a19fa79bc42b06d215a41de4f2d81722de2792c07b08521c7a791c253031e1c0a790c1a503813c5e17f8f1381e20afa788c31f02c93c2e2ca822a882b10543374f0388fa3bf629484ce9df7110c1e34ef98bf63bde21a84509deb06ac1144045808a3902779c45d09c93bbe29985529dd309b41a44ee7824e04b46984ee589be0f82771c04f0209055e0c280b902ad289e51386a29dc33d040404b53807a2d4a76fc26101553b7623784be8d6f0f44237806d0d6e03725bcc05b16f13b4e2a18ecd8c8e18aa763c0c30245374e21d8dd29d7f0c7c7414ebd8c8a0bbc32e4eb980fe103275bc45b092e11ca759c5310c153ab629885509d570c1415c4ea381da0ae273bc1cf056d39c607a82ff0571)) (q (ReplayFast.packedGroup 6 0x3392042c057015a00241e683cf014e17ec2288455010a10742948dec810b14a46744057800200bc03585070d2a3c54349871d000200bc00483cf00c2165c05380a500ca018c00f8b5b01ba349469e8cd50a52113c22a8fc3080617842fd8d41010a34b4217856904a2015a06ecca700120f3c0308597014e0374030859700120004066806302a23f2c291874b1bf917260c6848f0221141e00483cd079e37b42948009079a01946cf869b0dd61a4c38e80a7014a019c030801f08aa3f0c2f085fb1f2a36f4217856904a209cc02bc5c904663c2a004c0a700ce01843678057181e002406ec5291c010026004800100c6019c02b8d39024e303c03086cf019a37d40a88fcb0a4603746fb405780120004053806300420054107873d0dae015c7738d7b00ce01843678b5b19ce02b401784030a0e1a540354507815a019c0318d2f00ca366c017801d1e2a020c105816f02e235f46b18507172e3c441638dc880af1b5c39e80010012019c03086cf16b6015a5c1c021002a2d5e2078e3f144f34641d240579706029c01080151af6103c20181270162329c017806700c21b3c03586930d2a1aec78a820b144e09345ab805717172d9c72a4b5780ce007c041808502e21b441198b571d7e356202bc06700ae33d4679818d1e492e0e058802f00ce018436780631a9e04b403586950d363c543758b5b19ae2e0c2018085046a082c68f4b8380c6019c0328d27049a029c010801508a20e9c2f0855d04e608d468f4b5b994e1cae05382e48daf1cf4653806700c21b3c3e04081846a0694126872b01020d1c35186d71e4e3c840f482a905820c42040c23501012d5e03380631a3e362c05a8ba68f8b1254329473d8e7a00223b0c20b05791cf605380a5003e1cf42f98c5f08a11d1e1c584991c2d1cce0cb819505fa1cca39ec74700ce018436787611c8e1cf23a3c0670ec2029c7c284550bee1d1a3e0c0a70d6214a47fb84548ec318c45c18e188e8f019c03086cf0cdd1cf603380610d9e1cf470c80a70e8e3fcc22a474780ce01843678e4c8e7b14a47f3450780ce007412682531e22372206ec48b0e8500260338061000232bc004806700c203746668b550d9e141c7f3835d1f9d141e030806701ba14a466642478a52066a06ec06100ce0374236846f096233141238fd700c2019c5aa86cf0cde0d740cf86730f8d091e06e806700c2018c63e81290e86064c3a340dd80c2019c0318c7d0252033400e87490e7a315406e8c8d02fa059a06ec06100ce018c63e8129019a1d2439e8c55092a02d45aa86cf014e00540c281110d7a3b5406e8095012616ec3ac87a90f6a121c0aa8fb31996056c3378507199d0376030806700c631f409480b5030a044435e8ec51daa1cf462a80a702de03740ac803d007633146488fb31996137c667824700c2019c5aa86cf014e19bc283c5250a0d1cf6030806700c631f405a8761191a06145ab873c8ec300d4030806700c631f405a8065193a00740b3816d02de037435a86bb174e0c7c65d4749892a34643d4473d806a05c406e46d98b6630e2004c00900c2019c0318c7d0a4614a4667848b19990b363128484801301840338caf0012018c63e82cd029e3332166c48b047b127c2528fcd0fad002603080670e7a08f46664001859a00243b080a70012115400080610b2e2d245b346b380ee093405786b28a4f14a411e40018002021c16680670db21d2429387c1181e19ba3e0c527010e019c3e08b8b0cdd1f0604381491ffd1d2616687490ec3053c11e47498002021c0338c0f1f951b6635882cc8da308d404246b18a523e12000c001001314a41664001800204941e686b1059a08f40438c0d1f9500061e686d9085a1ac416680a700ce019403080570e92063424787611b3e1b4422a8fc30bf63e546de85690162002400046d1891e12543a184cb0da11d8636c82cd0d620f343a480650ec20524681820f0e6234123b0c6d9059a1ac41e687490e97123c3a14749892a018c69b8cff0cb605243a546d18ca61f1a358c6d1059a1ac423e814916b51ac6166852900c21ac46538fca8e7706940f447378a4e19ba368c0610b2e329c16685291f95158e2b18caf07a237a22b1c3cf079632b21dac3cd1bd90b360318c4f010e1f0463082cd079a0f3c7f183b52002352a1dac6d9059a1b4462780870f8231841e683cf0ac6123c0c683cf079a3f8c04380a700ae2d9c22887c508061d845da80b10e6201a41058d8f05ca0ed467845639fc6029c03280631a5236c42478562859b1b643688c4f0f82318404380a700ce019403182cd1b6a349c5f183d1091636bc2b1cb670ac50b3662787c118c2021c0338063059a2e946a783d120023522166c6d90da2313c3e08c61010e029c03382cd176e37545fc8ce3091619bc2fb856388a21d843e242cd989e1f046308087014e0294033801f059a04ac61d8e4d19c62d9c1728ffb08a22ea462e42cd849a313c05886d9031a1f046308ecb0ac60b04166873709161d0c187864f0f8d1cde04380671a2a30ec7048c690cde050c1a9873b0be6029c22885bb0e6e1d22634c0a50cf60d0a630c087014e019c22a8c6118d230ec5b34c6998c2029c22a8087079a3f8c5b34731885a015c0c6848f0e620006058824d0e3e2de4349800100d5318639e87b9093e129418787d68f83313c36c80a700ce) (ReplayFast.packedGroup 6 0x22361eb8dd1178e19c433b888d164a30b445d488d914a2ba44468adc8eb73ccc1f383eb07ae1d6c5ee87b30f02340c4a589738356157a4a5c37f078215f464789731cfe252a6a5c64d1a9318e44bb475b87d637441eb87b30f021d6c69dc1ab0abe105c2fc4d21871639fa68fc31b09e211644cb8d211a3e19cc6724d1f9a3e265a696c3c10af9349e13e82489a43184c6e84d1f95e22c444618d0581b23ada681c231014a00a267fc0d91ee93346278862919a20c82678cce31f02339e5e38b24985b03646164ce599ca03644614ce595e230b45964ce3978e2baa66cc4ab092e293266bc0d91eed33461f38c3d8f3e3b7a446c4ad01b211ca3cfc0010f3d1f8e4cb87b3978e26423c0c39f0ed3077c2af475b8ed200a218dc3d702a61d6c18d8c83187a2b44446431b87ae0c6a3adc78107ce0f5c62787e30eb61ecc568c0d90b3e181c156478187ce1e0462748c5918a03645684c6f99062f1c4f68a0c927b31bc3f1431b932e167c303831b127933260298248998f06dc1584cc5978e2c2a653c0d9056132764cc8c8f8b32264a641c9ed14211da6000876898f72f1c5624c71978e28ba637cbc70fb531b61c58eee8bf317e42ae824898d718d44a48e99132931a606c817298c3127c5514c5f8956125c4a14c5d802e059262cc4ab095a125c5284c558956125c411498393062f1c4c24c4f843202aa61ec9ed13f52eb61308bad1e21258e4b18bc712cd30ae2c7867c977b2ef43264c1388e62f8e30482ac911b27b44464bdd84c6176a5e2c997177f167c3038533063624e25dec63b0c6a0b9c49a498f8b3e14cc4c74bb79c5e24d25dac4ab095a253259dc0bb16751ca605787288e0701dc3814bb387123e6a5d5c05d1e451b4601b86d08d670174359415b8312056a018c0311e412e9612d80aa8e4f017c393430d861a3e3a364c0ad0d911e9603c865f0cc201ec5df8e6f177a3ce45d98f67178a187c30b87a4974716ac6154b8381da3e8a5adc25f1c6d2a463e48096951f012c0f147e187fa0fec23087d786da12123eac3fd07f6009c1bc8c23045d1f2600c801b0f8f08ac05483fa80df15a403747c18c0a139a3dec16109e51ee603c89ec8f6b111413180aa8f5314dc2cf47a58ad215f43f04779837a3e7a3afc75f0e951d8e0b086be8ebf2f943af85b70f4d1d7e3ee8d3b0ebe16bc2dd87788ebf1d7c2d687628f430a7c16f477b81ae3da23b1cbdd0ec51de65ee87a48e972f943a5476b898a19723acc47f0c3619723a5c76b0b6e16b43bd8bdd0ef11d2631482e28d030a64190406f80de1a023a1c38d1d711cf632383c48e673ab42a88533151d1cc653485c114d91cae534838915251c76564838d1521175e01685d68dbf1b7c08a46f5827e2d2a36bc1a504a607a2367c043017604cc08046bf88c213c2358c62b0f9e19fe2a280288bb32dac6df41b183623a022ebc0ad1dc201aa293c43d1fd514662d6854707da169a11ec6771fa1053e2eb80a90bb1037634786da80af127425184a915710076144860a801315a47dd4001814e019403180610002002402b80dd0d7e053c00e83cf005e0f346948d4b16b6083c66c8d31015a08f42278fc30806355c2b4820b1a421b4479a8fbc847b053c06e8009000200741e78063079a352c6718bab00c21afc726401d80c6018435f80cd167232041e58c7b1706338c63f823d0a32320c244801d0f8e1486339866e803b018c0308c81003a12c425e87490e861ed426f819302ce31c228cc06300c22ce435f8520847b1ee4244823c829f018c03080dd0d7e015c0048529029e2ce43e0414f879a053c03180610d7e3f2a0a7c063194e2e8a06ec14f01ba149c02b450782fa025226ec6db03d1053e06e814f00ad037628c80090a0e0f3c1e68fe30002049c04380b5019a148c3588b8301ba19fc3a1848f09b91ac628c85230002141c0938009079a0f3c0328db11c361f543988bb48cff000406685190a46002428383cf079a3f8c0938087016a015c5c180dd09ba194c35844dd8012000401783cf00ae01946dd8cf91c42401403b836909ba1a4c33f820b1b2d1ac624786b08a33000428381270012015c36b8519091e1b3a28cc0090dae1bd428383cf0a311bd63eb8c3d1f991b5e2838009079e194a367c7c7061e1d0a283c507001212343e446b1861e1f1a283c50700c22d7436980090002029c35884550d9e19e47e746cf80c2002400085070d62067c053844f0d9e31640b784030dae143466946d7800200d405a8009091e17243c686bd1e2a020c057834e8d9f01845ae86d30e551ac605a8061003a0054288852319a60634216848f0b921d0c36281930dea1d6427f84d902ce323c0b884df18b23344353c4130129141e0308b5d0da6015c0048001019a04942838cc70d6206842968523090e334c24787a9070e0e2c3d086a70f791ac6066835d1f9e121c3994507824a01845ae86d319c6393467180a70a0d015e000806100ae1ac43678127025232ca367c6b10012018c0308c77079e34f2358c057024a01842cb80630d9e2e7435846cf80c2015c0008127169204942cb86b1814e1ac429485079826115202bc06100ae2d242cb80a71c02015c0048001019a018c03085290a4632cc0a88cb509121d0a06ecce3014e107422780859872114202bc057016202b400483cd00c2165c0428dbd16b6)))) (q (q (q (ReplayFast.packedGroup 6 0x3243b6478799ce2fac671450188fe12041b685008edb067c0b3852b017a12023adc3d7178e162e5858aeb14362bea10bc01702cd03260a986310cc600541eb8e4702ce02f4242839b082e03243e089388193059c05e848506fe18c43318b9b049206dc2aa8af915ca286c583401588c20fac1f384f1002a3db4064815f0b16340c10b80aa8b170e7460040c988c213c400a83eb18ba03241cd8485017a340c3b681b50abd0326064846109e200542c5467185e20b722c5c15307ae31ba064c58b07ce11842788015175a31740a983eb0cc20f5c3c2867101922f141cd847f090a131c3ad40c998ba2ebc79983d70f0e340c06480bd090212545de899a8f0f18c40da81ab1e8630d44c187b318d519c633986708eb702f407f467187ce11522c5c46109e2162c05e840f0909162e330863108c213c400a8c5d02a60fac1eb8d03036a06ac7a18c350c6a1e1433b86710f0e320c5e38b0b178e1d6c74c858a8eb727b43ad478787ae2f123c2c6311ba1162e4f689ee887f12dc2528ade80c71284717401587ce0f5c0b08163063e313c2308015087e0194031893d073611fc242849501fe052416e858b000238bc3c2458b80021e7221fc015127a0e6c23f8485099203fa18dc31b07ae1e1c0488a050b1622bc0b681831422064c21f87e3156231ec4bd8583153d25ee5528a1b156d1f8e1eb8cd0887f0244457816d030628440a18141032606441eb87e3087e25ec325867d13ea18bc2cb866e93eb2f1c4fa8cc492f70244457816d030603341eb8aab12f611742cf852f1a7525ee4bd8b04955702445554a119dc6041412480191e7522be0118025046202a4200443f887e22bc0c989f7160110fe21f8e6f160230b4508858f16592846596845d1e66148430b861f0afa28445908b2715e20a2c7e24c2d96020f5c6164aad819a0792501c15313d91f8e1eb8d7d0fc5263e012801b02091f8e3f1858f133522364c789948b170f5c2c5858d1119162e18d8787089a2ab42c58c9d0b1a280a64ec58d07ae11345568bc717bb1644592458b889a2ab42c583d713122f1c25689910afe2efe74b89928b17113455683d713362f1c2c58990955b22bc2c88b2c940b0c6c5024a0387ae280c49c4aab9272167c30387c102a63d8a4fbc9f710d1281610c8eed10ef008443b45218c5a1482501cbc713ea2c2c0c9886313ef035c75249f5895a193431c8aea92fb125c57448af991e2c42456c37f1f4d1e36331878c90ef029c20047e387ae1f8a3c3c31b0f0e0f5c43b88ad115e25f44fa89f7118e16742cf88a30b8217fc45f8581119235ec44949f78f82167c0aa86071eca27ea4facbc719ca1f040aa8a0c92fb0f5c4be859f160a2ac42ff864d0962295a4bec93912f716045ee4939978e2bea457c78710ee22bc461893b142122be18d8787115e21da456c3d70b1a24e45e388ad12f627d449d889c92f7163449c83d7178e22b445d83d7178e33c450648ad955622b43c78a02927322bc49c89f7113e24ee0aa89ec927322bc46183d719e22842457ca05115e2ab43c7c0d903c910fe21f82630f1d1f063e0859e90ef0c6c3c388770b1a0f5c4cb8583193921de1eb896312762f1c5df893912f6055443b493b927625f443c8cf182aa2f0a3c7c231004e10023c3c78707ae1e3c56a8acf1f3a167a3c7cd8b06361e1c67883d71a5a1e3c2cf85ff0c0e19342588f651125366e24d84b1149934b61eb8b2d0b3e232429786050c0e03646964d8b92d60f5c3c3899b1afb265c2cf85ff129e35ee258864c9ae70b846abc0c302cd34ee3038d2d855e11dc0db837f0abd347e2cf85ff0c99341627c8514926738bc4994cf18f0e0c6c1eb8d0519e231ea682c9970f1e2b3a454c49b115133965e388ba99a32ad45568a1b1545323e256865298ab3fb4327478788661e1a622c45d08ed30b65888a1b15e12f763d48afc8f0f1e1c5ee867308a92f763168fac974b230c5678d0515e12b7631686630c560c8432283428feb036406b87f4895f12bc62a478788921e1a559c4a1096e28ea3d8cb05165229c457a83b709f2387a3d7c981143625da3c7cb0108ba33923c6c62f16cd1e1e18d8787080200843318edf064218545b3417981b205e23c3c31b080200940b347758c5a35ca3b8c21908923dca1a6c6790502082c1b0431b869a0c6a3b6c1ab03be340a3adcbc714150d361f583e701220d343ad818309e211a43b682490356013c681475b869a0f9c1f5815f01221d6c124876d9eda39423adc1ab03a2340a2fcc62d1cc50d3604883e707d6058410e8c4509e20334060813108b2186c31286291c6a0c8419183590bf200540328067020a064c0a182e30f8615f41a6876d0f621e1c7ef87ae869b1d6c663824904d20d343c78eb70f191d6e3ba8eb70ee117e60148ba5009e092218dc31b09e2184c30d862508d233442fc875b159e0f9c5ee8f3307d60f5c1e0857d15a62a7e2ce894b8b822b2a446cc7b159d1d6e1f583d7159e374433b86710eb61e0469d8d028eb72f1c3ad8ac31566194631c86508eb72f1c54f456b876e15aa2fcc31b19a23ccc27884690c4a186c309845907ce0fac1eb8d1f0eb617e45ee888d0f02340c0d5855f06fe0f042be894b08ee39fc06c889292972bcc2cc8aec911b34b45e38b230b322c722fcc3eb0cc222343c08d030356157c20b85f90cdd) (ReplayFast.packedGroup 6 0x1e761eb8c710b6a1184278815314221d8c3ce46b18c8e1ac24f7c0cd0fb71254240479d87ae2f1c318829f0cc60f5c3ed88bb02e605d4066807d069e1e7424282690c8e3324358498d88c225ce029804f09091ece1eb87b282f316440bc48db927a08aa0bcc17915aa05e42c38e9f1595227e71781bd11b50c6e22e845b15b105e60bc831b0b661ea244cc38d0ef90fc6299801d11b10c6e2c8817907e2227c18d8b01132e2cb4461819313ed0c6e44f831b0b1a226249ec53f12e522665908997124a2cb444c8b10863716340bc889f16420c6c5808b2d16222a5c22e84ad0fad227e2c88179113e1f2621987c892330e2c238490390de22f445c48cd920622ea44fc58d113d22a61c384ab0ef91ebe0fa87ae913f0f5c4fa8ce6913312b40de8e2a87e316341f848978152009c11547c9889a0ff21f8c3f10f92265c06c8b211fe224923e4c58d02f20c6c1f88b011642265c54b845d01b20e3423b47c7960a2c54538845d095611ca1f8c58d0f921f1c18d83f117ba3d547d481bd11d921e645e89288f932a441f847c782f21ea621983fc8f3b2f1c3d48b1c8b3b035440743f193de16344c8417982f216742d985b10b6a06cc1f8879d14e6227c55e88fa8f3b0fc40bc859d0b622b1445e85b511fd0fc64b581798b3a16cc2d885b507ae06cc1f88179116e21e443688a9112d05e62d985b10b6a05e446680d91fe203643e34179951226340bc891887e30f5c5e3859d0b6216d42d981b311760fc449e879d02f301fc0bc43f18b3a16d42d981b307e216cc44c43f1927a1e742ce85b30b6203641f8479d8b3a1e7455587c896130a7c19b864505ea06c416f47c98b6616d4479479d8b6216d448e44ed8c8e198c4ab84ed0f923d0c3ce8028960f191417a82de927b0f5c2ce85b10f6516762c6859c91830a0c1b0459d927a16744b588c1159d288e1f38a228b3b16342ce4ae58c8e0b8a568c4ab092e294a55fc49b09622922481c8bd10e11676481859d07ce24f455f8a2311852afe481859d127a0f9c1eb8bc71176288e0b084f10c520c84130822b003e3b7a481c59d127a288c55f8ad112062b940de8ca695cb16444914add83621e82568c0d919fe302c24d844d15bd2afe51183d715a12a4606c8c549447265c4c889ef9f52253a4bec1f50785258e0de82aa9207164458f48ef92d6230647f8ac5117b06f47aa48a9837a0e3445488c10aa614c42c288bc9153154c30288a908e122760de872e8fab06f47f8865308de3bba3aac3790ea91f1e4778919071a11dc22d890287e33fc454641b38f8e1f2454881b10faa058405483f1035e13c40c18e870366186c08281310286064417183428b3b24f42c6859d12c62b3c1eb89ef0cf225f45e3889c93df0f5c5e3889d14461f540b080a906960c8c74349638b3a24f42c68963157e0f5c4f7496387ae16342ce8962957f23ec5398abd957a2afa4f7cbc713dd25f60b08fad0c2613c24abc29f066e0c823d7c6470f41167649e858d152206c43c383d70b221ebc4ab859d11822a5458f816103060e3427880cd08b211da2cecbc70b3e167445c852f0a6e16fc0b0897d1635255e2c689570ca525f62be861b09e11ebe49e87af0b2216341eb897d15ba248c54a8abd163d2b7606c866307ae1dd45e3891b1f5e2a2a4bec88d119a2f1c2c2897c957b06f403f823a8f5f16343d780d91816255e258849b07ae366c5e38a4a8f5f0f5c3d789968f8f008c01287c6919b23344c68957071a01fc2054ab781b225ea555c5331efd24f62c6893c953f19dc7d64a1188d2058c2784a0587ae2f1a4f7c59f0f5217fc55e85850c9e2b0a4c1c1b70aa925f64c687a9131525ee5f18476927b0f5c219893d189d22965f588a4927325f4584487788b61f5e1c684708f5f2f1c2cf896d0bfe2fb23cec663053e3b4a3c3c37308760fea3b6c28908be182a3adc7af1311195e00087988c6b103c219847f08c6118420044e190ce129c53543578afa164a10bc43308a90326321857c802b005406488770f3a0874048831d042e10cc716848501de18c4331866f1f3211543ba84d4863b38b423f848106da03a4014421786da11f4014815d0305032610e801510ee1e7471686310cc619bc10b839b1f32005410b831d06ae0324270431d843a21dc3ce8e2d0736195c23f40c98cc617e400a80c9042e087443b879d1c5a0e6c242847f092a18c418e86630bf20f5c58a8af514362c1221fc63b13950c7626a893901ca0c74014837b087d0d5e318866316cd085e331821d002a0f5c10b86350a420d5c24a87868c6b085c00a875a89c318c433184e0842f087400a8663042e14841ab84950ca62cb21abc8770f3a38b4318847f09020db401480e51c91085e3b686310cc619bc3eb867d0fae085c064821d002a21dc3ce86310cc619bc26a893906ae1354588831d043a21dc3ce8e2d0cc62cb431a802901ca12141bf8417049206dc2aa8b208c6b18c41bd862b0c6a3a6453649399c5a0c84153802906da051424247d7842e195e31886630cae19ba10bc0c9043a005443b879d1c5a11fc240836d005203943eb82170fc7146c58847d7854e086433185f915ba1624742479d80363d823b8c02901fe1f5a3b6c0150ee110fe5eb862a842f085c21f8a59097620b210bca6b161e127c57740c9843a005443b82171c5a005431886630cde)) (q (ReplayFast.packedGroup 6 0x2fb44aa4001800205fc14c8e8b01f60ae418081a082ff156c3b1817f1312300428b40018ab61d8c1d08399073615fc14c80fb057a07345eb80010f261e6c3cc879707ba286c3ca476388c21d8c0b084f5087a28122bfc55b073615fc22b4bbf81de3d2c0c1457f82fe2624627857f177d313e62784b7093e25d2627c94d0942250a616c45f092521c6438847e9817302c40284a31285302e25c849f100d156e2c7855a9803260427c8976814b0294115455b8ab603ec077817f1336302c25dc98909761284403455b890e13542c684850c523004243849502fe156c15e8c0b8ca6266a600c62f0cc619bc5f6c1910cf92efe5df899a97d72eb41904be38976128425b882297bb2ef44e24bd7975a00a45e2c15d0eb52ef65de84a9097a29225dec827094a21225d6c2a5054e00a24e2c9c50c992e967b08422961f096411549c58c7218ec4e2417f82fe2be6230876302c22b7627a8a91887a1432502c39b0a170db41fd417f940a05fc2858a57121b2b6c2d8c49f0a35142e2d8890d07360dfc28584f908be127c71c8a38921b29b424f8af08b630dfc4868d050a172a241cd8a7e82ff2a440bf850b160a2b6c0bc858190b2128c28d450b8a16125424380ef0b02125423f84590b62214425c8a528b6313e42518e39106d160657884a310d1142e285890d1a0a29fc1ee8af515e616642c08aec8a17198c2d88a99165a0f7450d8af482ff142c2db842302fe146a55ec58f16092a46542865295130f742034a85894212dc529490d921a144a539c4b90a3505fe24a847f090e1894314817f0e4630d2508c495090d281644b8b150cc616c45898b110b022c344f7c5c10bc516c62d8877492fb191c4be489780422b8a285c897087a142a44bc2a9112d255631785b71f59225e0058763112d236e7bc89d4912f236c1fe889707fd236e1cd85b71e8e236a0bac645053e0c840d8815d02e905e62648178919b0a24461c2af047601f47b7487988de194a204cb1110f210245d248b784da179243cc409185a06ce51181b290db06f47564409985a1d8c23084f102a610244aa88c306fe21b4466887890db21b47f288b6918730b42308485019a255420484f102a6230c46689231fe22c7a4e6c33715b9230e616876311852556616876312aa0dfc1cd8a97124a3ae44614955985a118423f84950812146c2c78b0e881330b4230895508120dfc5908fe51249255661683d712aa27341bf8407152d2736616846108112556230839b0811243627c8af092070db41ff47c9921a2be444e89cc8f8b1f1424340218c72193a005c0210f92002a0bcc0ef090d00860bc8631001619dc23084f114221d8c3318b870041002e2c8800a919b05cc06680d31a32132443440158b6a3eb2005c01500162c42459c89d13c5229625084b7149921e658f87a19fca248a005cb2d001629b200ac591002905d617387a105f63d1200ac1750f9205d400a87a88b1706f445240158b1600544c3817512fe0f5c50d897490e3121407784d48a8b06f449444ed8c8e1514315401582f216cc2c584ed002a21e22c5c58b11661634438899083ef189430d81f68eb739cc190458b916605d41eb81790b161d6a459c175116605e41ff836d06f21022459ca051165232e30488a4916705e4276858b8b6618c454f44ed82ea0f5c2c6858a881718dc31c8aec83ef07dc2be440988fe121424a80cd081505d60bc863107ae11843b184f102a605d47fc85b50b6613b4204887b12b22a44467440989da05e40ba86311ff216c43b183d708122f1c45c440989da05e40ba84090c623fe42da8928881305e40ba84ed117a1022452c2af14e6154a446c37f090910263188ff90b6616c42da891b151601fc54583d708111406069817689db05e43b184ed10fa13b40ba817908c213c43188ff90b6616c42da815307ae14042d9887192b614cc7d0894e8a03232c544895489db05d40bc84ed0c623fe42d885b50ec62332276c17502f2118427886311ff216cc2d88fe10b6a054c50883d710e2223427685330a0222f47d088ec911b18c47fc85b5117a3a82438ca8d152224723cec46108fe34643bbc36d00a20e9a3b8c0cd1eed14067bc89b688173fb432641758b1a05e43b1879d02ea1dc43bb840b12061184278844d02a627bc48a81bd08c21402205c1790ec61e740ba8771120605e42308763142213c401087770f3a05d41eb8871122a2a1403f840b0712296a438c46109e2054c4f7477782ea2c923b8c3d711191ac61bf8eee8a033bbc53982b082eb05e40ba850102f21d8c1eb8bc7114a125431a450187ae1184278815302e6033424084951a3d05d60bc87630f3a05d423084f11422008428087710eee125435847779c5606f4438477191662292280c17908c213c40a985008d631184358450182e603343e2848082eb05e43b1887d0f3a05e423084f10a0205d2358c8ad08fd140623084f102a628443188173019a1204242849506fe0e747178fa70cc61ddc4988e97053e1ac44c5417582a60f5c0ba8bc71195008621983fb004e008400d8771098e1402548c07f1513102c0bb8a7386fe033424248cb92aa01fc46549f7836e3d524fac49508fd1e762da81790c622a7c23084f102a61d8c3ce8461162a23244f7c173019a12043d9c4950a351e763d981790f3a05e423083d7178e277c7bb89ef1c5d) (ReplayFast.packedGroup 6 0xa4c492839f161219d4316800102c231641c78fad08b2189431485bd0eb606c420483e70f7a111422080c9164226444ef8fdf16390e3e0b08c590c521d6c2308663071d0e160de88cc85270a4c1cf8b09070a1c3c461877f16022bc44f28a0510d11dfe299877f106e117c3c188bd11c120de484889d13951dfe488889d13a11c3e584870f16022bc456784f91f051c3e299870f0b0206443bf845d1eb6214440987838512159a3bfcaa9138630b4422470f8a66160427c88bd1211160656d89d115620a56144864105290e1614982a9073e0004331816118b2186c31484610eb60e141c7cc6f032228ea1c2c1610eb6007c190862d0cea3eb42de8edf07ce1ef427b8675106e3f6c32e4293873e2c242c08977126a0a4c4c0845f03222122149c9770c82265c29987830efe13640b08c5908b218a4230875b12d6068c24b8471178e182c1c68385071e0a4c2cd868708561c3c1f04581873e0a641808a230572058406680fb0b022b6c75b8ab0924b0e7c58480011d160c04511892502c2142457d8aeb13be3e2443149259d8e047c01182a70eb5230e186861b18f520de1a983208b030e7c14c8e8b0602288c15c8153019a03ec79f8aa91e9a21421cfc39f0002230c2c08afb151a2c847be8aea8b03230c1cf8581176a20dc4d148f3871629e241bc837124a23cc2c88b2a91e70f7450d88bd12ed20de316895b106e29fc54b88f3037a3cfc3978eef02a626dc1bf829f0c8a05e45244bb59186268c7458837176a21a47be8850976b2ed45788cc587ba2f1a641c0fb057120de53f8837176b13e474749a38b020e7c4d14a1f83fa0b8a4d1c59116051606461839f143e16047148c828b030e7c2c089a312211606461839f143e3a2c461839f0b022ed4641c8f3124b24947be8908976b17845da815319061a022c0c58115b5287e50f8a2914563df45194c9d81ae304a641c3231dd1268e4d1898098e30dfc2a949a3917a2c02461c8c302a6198c637839f18e22ed44d14c7192123cfc4884bb59c522c0c79f8af2934728ac79f8a289187230c000866318de28bc5918e291239230e0d08e8b0cc631bc1cf8c7113460c8c0ba8321050e2ed40de88c298f703bc2648480976b2384484891108be190400e85331249268e3318c6f13460a7c32282fb02ea1c8c19e81b1050a0b8c09c821493470d2c4d18a2b14522ed45194c71933224fc468897718e2060c03e823898e303340778eb712d531be2d98774873f0e7c635c16118b2186c31484690eb6068400c81b114aa24b417d813105c5317656284ab092e292a62cc16115ba308a605c1611259182627286090555301e0de8bed8556181c2a849af81f63aaa2cdc5330b3525262c885bc91d326bc474889d12912f5e1c5877c976b14cc539c28908be159a524c6630eb6008c013846b1e8528ee00c80231769288e14c830117d921264bb880f126a300424941b397ae28ec2518820800300040d948279092292424e88268003000414c81610e460af407686f10d020d4c0d047618ec20ae23d8c2eb05711e6e1818ea282ff0bfc75140a7887a0ff2000c58f014e0a64753858f02fe00043d88abb0f62163c3cd47b18002163c0538a730b1e1ec45418b0514ae0e1c25b8a2291533b1438047b18b1e301c45487b11531301e3d88a7097db1c8c15b4a7395aa291425b8a731c5e21145c189c290931264259884897af127c25c8838976b041452a4abf809a060a502c45f09f2124a496ce610641236e2e08b0c8f8f2a1c5028af68367163c0d94063925a018c4ae41b3800206cc58a8ad5176a146a0d9c001014e06cc27b8517014e05843e3895711b51f1e3e38abf0002029c5eb81b297bb0d0c7434bd780022b5427b8513176b125c57a4abf8f8e2c5255cc43d07f51f1e3e38c8f157106ce0b081b309e52ae62c68a2d122e26a67148b128f8f00042c688ff144a38a456940a78f8e029c4d44a23980e11c24d4c0011352288c55c8b05153222a45384ab9895a38bc4e884ad1c5e1df44db83871361288e00089a90f371e6c58a49a995762b545598e2f13851f1e05389a900022b5414f8a230eb6006452a80cd0f8d295604b81829447054c5118a8114aa0e1c73f8ad894472f0c54c83dd1659281622e8e309353000425d8652930f0f743e0494d8c5e14e476647b1991e1e6e52e8af70f3612c43be479b950e0e1c52e4799872e157a3c6c78d129a261c25589688f1b1e343cbcbb5096e25023c6c945096225823b1c9bb096226a2053c0a7073f2e7c51187bc814f05fc4aa835d014e157431785b702fe0e7c3318191173639040d882148813007c11180aa80af102462c8be31086015c55340a5814a2f5a25dc40918b22acc56a440988122afc58a4409953a2ae42528a3c82ff25542c6867c814f000426684090b6e029c29e858d0abe05fc10587630976302c4c347638a1226246008dfc814f1e34053411d9a7a36946598dc11a1a378c12982c7024e02c408e440980021e340bf8763081231645f18aa7093e290a204c5090f1a255433e85b70b0600043b184cd06b21e5c73784090f611e5e211817d08aa02a474344098a120f5c68f84088f2b19343c9c63b0c6e27823b1c78d02fe255433e85b7014e009429e855f041607f42bf8bdd162915fe19b855b9e8a0b72053c5b7174a0234053893d17ad029e053845482ff))) (q (q (ReplayFast.packedGroup 6 0xa542b3823b0b010a56299898109da240414a88d689db06f463681bd0e5e269a20ac6150ce6198c2908299054e1874143862902c2308c27a84150832060c06681930a3e3b8c32e820f09da3ea447644ed89da0e2c4a781bd055d160622e85330efa0e2c472878311a5159e22e853317ae250c2b3892a8ad717042b544fb853221a447f44ed9cf2363a249c471071623a20fbcaef10ee2a520bac175071e0fc456a849303ee226454c449382c224b427d800102c21d6c0c98a3a871f000433189490a4105d60ba838e87e30654000438f95ea2b5422d891914e105d6000819502ea0e3c567877d071629b21c7c66318de05d41f8838f17ae29ba1f8c38f1f5223b47d4845d143a11cc0668e23036e06f415e894e871f198c6378ad311fe289471181b7037a25ac18282b682eb00040ca866318de0e3c0ba8323067a0fc451589111dd22c0a1c7cc0b160214cc605838f0b02124c22d8ada892711cc0668eab13010e3e3318c6f071e05d4191833d07e22abc47b8ee914410fc600081610eb6007c05583e70a0a1ef21c7cc0b156108de1c58a3683ef18fc56c401d8a660072064c5c10b35018e22380aa8003018c0008b0b0192018c000865115d505fe07d87b08193000403180c91649018e0bf82870532018c0fb898512c6244a0fbc06302fe18a40fb876d046e1254240847f01de0dfc1c7858b0ffa12f4473438f83ee05fc3148237092a1204077876d00c60a6440584bd128908de3b6806302fe0a7c4e241f7871e13b411b806302fe0a7c24981f711f22364485863b08ba0fc20fbc71703ed0e3e11b853300c605fc14f8299050e24bc4b0863b09263cc44bc406382fe18a406480630faa0e3c24a848101de229443384b914d50e3e0bf80630efe0e3c14f8287113e0aaa1c7c77f00c6032449187d502fe18a41c7477f80c605fc14c80c90efe26523eac06302fe0a7c14c82370faa12b444bc967137e227447d47d582fe0a7c11b80630f2f38bc4f2477f853e24ca2c5c1bd1ddd08ee143896280c7018c3b6853302fe0a7c14386290efe162c11d84a1096e23923bfc76d02fe0a7c14c80c9189e2eda031c0630eda05fc14f88bd0efe08ea031c76d02fe0a7c14c80c90f2e1f540314493892605fa3b6c0c9112e14cc0bf829f1166237c483864109261db448748b3912e08dc299817f050e18a42c5489782fe0a64466417f916605fc44b467f8a8619fa358c6b1090d22ce064817f162913b63298236873f13b401440a58902118c0524385872a12120bfc17f070a2294470417f870a238425b84a1116605fc4728495037a0ac477780cd073d238632983849167238445980c9189d23861c288b31a95236e17889cc91870bc4460c67911811dfe25084ad11e90e3e0de82b1055603343038c7109090e1646180c9071e0e144ab81530efd15fe4cd857f12510e3e06488c3071e054c064877f9e7e2bd21cfc37f090d0e3e46d8320870b230c06488b3119a0e3c0a98384871f13643bf839f037a241c22f838e8eff1814299877f15dd0e7e26c872f073d0e1606488b3118623341c285331eaa06f446f8a73120d0e16491838513c52336064899a918708dc0648af9160922ce3b0817e814b071c0ea80a48ec303ec3b047c1838e075401443df8e4605ec15c423b9c5e23820bfc17f191e08da0bfc3df046e000456788ef02fe08ec45943df846e1f0464783de8fab2edc71787d511c10f7e47f83df12d606f45598e2a87bf2ac41ef81531e7e2aa21efc723057a0f7c07688b3938638ec42247c1846e323c3e044fb82c213ea3e0c1610e4623fc56787c113860f7c434c8bd12d51f060b082c1125908de0648001046e2c922bfc89d13d108de06482371251124e3148c58846f032459680c9046e0cae45e899a846f032411b8b1484770a640bf84930afd08de0648869046e08ec5828299124a0bf415c423b853222ca11bc869046e0a64064823b065513ee39183df85d61bc2195cb05124a1ec211dc0c902c2236c3404237819224a4064886913d22cb446188db0d02054c14c816f0fd21fac51a8b05198a1f041ef8ef309f623341958925057a06dc11d82371dde02bc01c8f0c924b03340768f4d10d5236e19188cd869628d2461c299181515fe17481b10afd22ce0b087231cd921a60648ad4909322cc4ca48378e161a7a3e3c1d505791dfe1c785331e7e2bfa1c7c783071d1c5e0de8eef08de0ac2387c8bd11e918fe43b8a808b9716cc7d6439f93920e3e79f89ce85270bbc64140c981920a4c0008b0a81930a4c0648b10861b172c38b84fe81930a4c0648b09073e032414982991d160c0415c80cd01f62b8c42e8f69157503260648293061a2bdc6628a86861b0a4c186838e8927008c5e2438f8cc631bc516838f122d0e7e48b89d5113a26221c7c989162606f4711430d853226bc14c830d05de27dc15b430d8526032414c830d071e054c496438f8f8e2aea186c293122e0a4c3318c6f135228b20fbc89d137503260b082930c5a00040fb867514463eb41c78c590b7a189431483210eb60ce40d8801f01560f9c3de84450882032418641f782c20a4c3318c5918d618a463783210eb609845ee840907ce1ef4222844103ee0c362cd88db16250a4e1cf8b0900020a4c492870f15d62bec590899113be117c27c82890c7e2c74249864310c63e0c1868ac48e1f) (ReplayFast.packedGroup 6 0x39441b049af81ea0afa4d4c05303c5269e3e4802901c60ae24d1c64d0bfe15424cac0fb1d21261631284f109ea0dec55c48b3887a0fe238dc633116513fe27f81591daa1c6a4bfc65f0b5a17e24bcc1d712cd25c61748e9092cf0ba45ca496380a621324b0c225043200024aec18d091621024a4c42d1f7d097e12f80aa928b109c1b483b8836b08b411481b50b4d1ade01786b692870d64337494186ca0f2c2378390926710cc209809500360fe2497cda5058e378a2d0c5a107f50b3e14882ce86930c9c1a4492b85ee0b72492cde70ad2377a491c3d70b4d24660db8eac922b36842478da69227326c2b48cae8daf16e4166855e8d53069435486d6921f02445d447818b761e02485c5b718691b4605786d0826302ec09842fb8c8a19cc17d88ee810302b404043d980f60f62483c5691e6e3c040f6400380d6000c0f547d980f21f62480c63111f7134c60a48f780863902477c4cb0cb90e9602883a491d30a7415c48e7898e1202472c0d508e523866868cb3024e34f246fcb5b0af91cb66e08d8319d21cb46d2411982320b8a46cc6270c320b8246bc4b111a7126c529476587421d920afc46108ca05b2082c051020903860af80e10305201e4038a34919b00a40ae8bea84f3092413c823091670a5c76948a58f5201d244fc3b715e922661cc8463090903b607681a0912f0964116477d8efa2c1243bc1ab045d21a614c82b890cf030c08f484d86da00a2424c0a90451210605a8110905b0a04124426184c208c2411ca1500e920661bc83f890173d141714807942e0c944f4480588d2057c4028ab909e9201627784f107f6057c0d744af895e344a400c36b0f911ff65f18bbc8ff70b8c3fcc0c70c551fde2e882288fab039c01447c985360a74014476587321d923d0c2a10f411ef60268a068f6323ac48a84ab11f91e8615180288f0710dc227476581f61d923bfc4f915511d967cb82bd053600a23b0cc5f12ba127c4a047179c5a00a407484808c7f32cc2eb8ce88aff03b415f44af895e3512276c325103112be0938cbe836712bc0d944e190b213e442844158c8a0f7a1f8c0bf018218aa1efc2a305bd0e3e205864e863b0ce4055429387be0ada052c293014a12cc24c885085272aa442284a7148905fe276849b096a211a052ca53093a20ca00fc3f1003e05fc3b2801f092a02940bf831d053e0a4c31f8aef14d62654253886701de121c1bf87a085270a4c5c1832b89c22bba0bfc01f014a0c74195817f071e1052195c01f092a0294195863f12510e3e45e876086570e3c052832b0f06007a1c7c31d014a05fe14f817e863b007c000838f063a2cb40c9857e871f007c052838f0efe1c5c47f849b12111c5e3cd849b0e2e25da3cdc02115511dfe00f80a50efe24a43c1c4950c7d1dfe052801f063a1dfa2bfc57f093612d4426477f86560e3e5c186b1071d13b641d84a915350c7600f84950c7e0292188c31d06210e3e24a8001071e2e0c14a438f8ce63af2052c01f071e029420ace9d11d9029600f8495071e13b405284150ecb29b42528af0882b125420a80ef115a121a3b0c94f094a25da276c38f003e1d84000819309d91d861c7801f05321e6c358c6b10ec212c425e88388ec31ac452284b510451ac624d84a5148910563b08415149a12f442644158d6212f420a4761894a12a441688bd10091ac64d2889d128513b627686518ca2126c25a87fa8ca323d425487f889db13b427d457f954612a442044fb80423de44dc44ed893612d44268415917a201a1c7c38f082a13b427d4493882219ba20ac01f092a124c20a857f0c36187439784808aff000424a86730cba242447684a7061e200220ac493003e000447f81930829124e00086630a420e3c00f8495092615fc328872f090e0dfc7f289968aff125400086630a42194429984950e5e300c243449380020e3c00f84930afe064c18e457f892622f44a7849912ed124e4348896863b0c74426849910590e3e00f838f053200040c9872f05720c1414ac29502eb0a940ba4415882a1fec24c87f6882b12cc24e88e4863b12cc24e8a4c86232a8c42084a7147d0a96259849d14a50a565538843094e290a0bac8310932213a00fc001032a194c20a81750c6200042bf82950cee172c00f8629054a0a7c240847f01de03e41bf859103c60c446c1876509260c746fd85450d62248c0de89948d630f744bf858b121d15160b084f4803f05d414a857f082a1ac4596899b0a6615143b0800102f60c843ad801f08b91ac62c88294856308d42eb4295852a2cb40ba8295082a15fc4cd85450d62105414a82b08edb186c23f476198e2121a397c17b12590a562bf81750002198c29085bd052a1946314841b08fd0a5600086730afe3eac14a463f800216063398faa852b00040ba86630a4215fc2de829512590ac6066899b0a8a0ac22bfc1750002131420a8b2d000213142764567836e3bba27dc849124513b61958928852b05ec14a449391e206f44ac445d88963b7a20ac38f02e9029614c80fb014a0af21c7c2990ec10a5620d848682eb194c0ba423b8f820ada11bc38d046d05d60ba823b053e0a642bf423b871e08ec14f8299112e0a5422e84150f91117600086630a420a1c314816109ea10647b14295853e0a6414a441588ba124a14ac97108b6124a11dc001053e0a6414384fb082a)) (q (ReplayFast.packedGroup 6 0x296e025809291f3399c54044a38ffa296c2518830895712ac47c4e9985d63a4274bc62908c611943e08bf69d271ff44278a5109722b82747c4890916350a745c0910b762e9267ec1d31a052c6e71b857c96132a8c312890a92d3127c22f84f91d2524de0578b788dcf1b443738f068a7314e4681487598ce04ac67e47f58fea2c6c45180d312d520ee012801b020d20362ea8bba9013014c2ae87de83a301e426f8429061907160e281d10051200e43a883b01b220223f6c80d0fda200a406c0d301aa24da3f9c7f31612035406989688fe7210c3f980d9101931a66348ad4952f062c54b488985163dea3f6ce8b1112035c3f64e8b81b2034c40a4e87834a00140f44b878c622e1a320c64113d13a0607280f300510cce0c783329cf323d473c42e185460b820f4c25303d130b61f58c2c900b008c402401f8a9a007a71cc4271e5936be3088dae8f0b19e43c2406180c23b7a50ac0ad1429257609c81a0929304a44ae425f89122522032c06504bd20b62da882c974f06046de4b3b82f636fa3fdc2a30ff509e62da8278920f09544834805802e2012149c29905251ac600b8b3a852b1ac414a4a81830a2a02006ceeb1e4e00345d34c8f8866323a199c25706651d2630d87489b5f1864313861f1b5d17fe33a8e388bcb19342ff8fa08b8b09ac2e285e49cff16d45f342cf864a0b3a73cce51000139be26284808e7f3d1417d81228d131cfc34484809cc714e44854e6183ea19c2728c5bb1f5930e63178fd4953b116c47242cf8c8204341674a3d8b762f9a347c63118710a0633c82808be32ca459785c11659079e2db83eb072e108a02cc07700b202b47fa41c1887217c208ac0ad005a01ac34986bb0d1a01dc02c818d085a17242478eb1001e04540f383bc800b069402e8235006e01dc36d80051e2a1a3c34186ab01a20702176c2ed134e03c4748483d8b4e098c2ee48278cf63d4a0d9c1b3104e28f441e84a7153904be086812e9c7b085471dc26503f10bbe1778b949c730c04641c2b70c3a197247ac5ad1f5920062d58c82895723b4255849f11e9019e0338800931f01444c783a89c6f0ddc1e04e358032008c0804e2f80a20b6a715c67b1f591c0617f82b6813f1c0434a83b9013e01b250ec3251439386e05b86b69c3310a47724c53860603d4240862908c61194629471b860a39da1cfc2970e360e7a3c2c5b50f0937265fe81dd1a0536fe05e81669b7b012404a412f81a604ba6d8c2ef1d2136be1bb83c49b3719dc5bd4d8f8b5a3fba6c5c027045208bc13185189afb051c47b4d7b860615fa170c33712ae030c17882e096f7197c71e45d18ba22dea6a5c7c9057934ee1ce848485770a5c17680f1057534b60e78a9a92bf16ec12441fb852e259c17481fb06c1226e012801b01fd21d643a889b01a6257a43ac0d501ae21d268fc4331d8133ee335836098cb13e457948e191c2319467d812d18ed3196095812918c90a0614083609a2723042c94d078a8214ec2c94b078cea2f045834d058b6a16ec2284d038b72157a365c0b90d9533fe26a84808acf09241bf856683b7076c07e82bc99e319ac049842299cf02341ce842299cb198c5f34903882e240a671c0b5058e1aa2668c0571a19332604688cc998b0fa42d68bba8a4f147c29345e98bd617a2647c40f08a1320e29d855e86a317b421c835098e316bc1244c6f89d6390a636c43d015507a616381e884bb09747974c6b827a3c7a54bc2c70dbe2a5a2f8c5f108a91fe67a18230818b03143fc4573827a3d12006c00d03d1142e207850a8adf15cc2b7410989022fcc0844c5f856e3a440278100941f28c4507832513c120764ef8a2f064a2832276c81309da207258dc7f510891c7638e8b1a98b701240834b2b80a2041a43ec04d16551fd63fa859d10f931661c48eb89453270c4fd83251449280650089cb064a28a2629c7c10575313e00c8027075130d61768c368e4f049c683470d98a6137c62d415b8e4e1c340ad47758b6a1dd2166c39b059a242a616c02508ce308e0b284f48ed316e41d08768851f14fc0e5890a81a30a3c06882ac981718bc308860d0c5a164c0ff857c8d933d0436442759ea209d2089c0b50225300e30382aa97d71a3438a4be382c2255a5eecf9d0a9d2f5e03887d18fa225125e2c413086611425e0c1ff06c12ef60d28bb7849a07aa5dac51108a52ea620e8bc096bf062c42048d78c5a18c457a88d7155124e649c8c2f181a0f3c1098b5092730f2c1e88c0f04262d523d8c62d0c6212ea3c6c6330c5a18c43c6862f0f6206f449c8ac2965718bc31887de9613228406b887a928300f44a044e189c2217257fc2fd11812be61858bd285cf27dc1734ad985c61fec7a24ab380322d7a557c0b11e9d2a8e1cd847e9443111421e8bba8bb701642ed428d851a0ab22edc05b00be31f229aca211e9d0e0e02080968387014423f4011888a176a002c2350022001436d8f150d1e1b440e185350706153a54dc2eb17292a5e12981ec952b3a0c11588691746078a037c42f00dd2a3621a83c68bb7099c2ed4a87804603fa540c0b90221292605c815894773d0c1144a2b89b2059a511c55d135128867a88270942b00b40364a078c7618e44d2450b8866142a502c017004a0e9a4fbc0c31e89278e1b68ab8939b2d2c10a49c587de13d24dfc505137710cc27749b7863a) (ReplayFast.packedGroup 6 0x198c6a246418c7219020f0c76503c12be632f8ea8952b19d457c4805804a20121c2c463070928660d58a9485eb0bd458349f380ba338a354c05d0d510206016808091d30a5c62f44ff831213fa35bc12d1c3504260af81088a6b02c429a463d825a1ada2b5c63d0ad50ed61da8cb2802b19dc00a465785fa3dc432b481780a22e0240ac5df11d2047a0f5cf3b03d512d640a849b096a205a40ac815095227ca347c5b50d1d27f6107895e93473ccc10a41eb84fa287417e80fd03d509de124823184ee08c20f5cf3303d520d631482b3143107ae0e78e410429037606e81ea901b0e2c1c48834823304646968a248233160c08c47c78c561f3c23d83a48cff3a5c1c287d4887f18cc71787c705b5046621f8647052e07d417582df064627f408c89670f5e195c0db88d31345046614b864705d607d416f82e302321bc461a8f3d0266085208cc2eb1d22071c14b864703ea0b7c78d811905762e0c31982a30f8219fc40683750eb63a6c2be48d398a6234a4fec43f052e191c17581f505a20b7a21fca071c4a10fc74489fd0cae3b92744ce891dcb1934629c4a509622aa24fec43f0c9a129425889fd18a62aa2712ca070ca6129425e885093ff03d474849a3934619343018639062e27fa69dc1d500a20afa50cc3850c7527f650c8e25094a12dc71389fc910f0bdc3e082be8c770a6c17b8d3b0f91180632686010c76204c4e18ee5110d3a4e18187c91d253c5e17e862908ca118c11d4a25887e193a4fdc9fb1c4e2892749c9a7004608ea0f0c0fb17ee12140f08f749373047c2ef846509011d8e1818e9310d112b60ea8f1689431d8c25684a113713e1669a812b19553e0e0ae802882b702e40ad47d59ef607540e387d49ef70adc15f80f70f911f563ea87c9057138d614d8e348197057446680cb0a560d647da4f75839a38b26bdc1d71af53dce1cc829b05ed3dc60eb89ae9ed711947b54f6f83ae2a6a7b6c5b91c8d26360ca898c9ed707640e480289ecf0cec16e4eb18b723ac2059c0b300e93d8e27c8b0c889311240554ee78cc63b9a461c33711850b4616882e29ec338b431540b38166318a7adc04309090cf619e80aa85a30a5c1688f4501760ae217bc0fd05ed3d467a8848108fe0e547404f5188c638b4740839d090d070e0e184809e9f12f452947a18f420b7a0d6c461035935ce21a8e36931b040c686439f853e0cdc6b9895685ef03ac01442a38c8e07d417b81190c660aec1cf4119854604620d6c6310cc226340d647af866e0bc43d742bb83aa0aea7a1c0bd02013d061f68cf09e770a6417e8e769e6b03ec74b8480939b09f44e68d26943b0bf47c849eb940e29c2469c8d3148917562e985d50155268679a89a11e6a28744f54f3593e20c944d84ea19d422eea798cf43045d351673f86311a89314e2638c5294230dfc0668a108caf03d432b4a07940e193a797ce2d09013cb607a8c349e5709dc0554f239a3212042328f2182da060a760cd190902121c232846302da3b02788c4f90a2d3c3e26a84869d8322041d34b1b8c4a18a458d4e359c6a0af23cfc79f1d811ed63cf87b4901b1e7c40644698f3e11a274bc79f1d2d07163cf81c49d031e7c7404e9f8f3e3a7a176c79f05d9314e3cf8c529a971e7c6a54dc98f3e3722636c79f18d919fe3cf867e873f1e7c1cf45d18f3e1742664c79f1991258e3cf896284bb1e7c12e4b378f3e2cda5fec79f17f93c363cf8f6a9ddb1e7c77649b78f3e26da4d3c79f134d23363cf88cc909b1e7c426431d8f3e0c7238bc79f0e2d1f263cf87c88ecb1e7c3b240638f3e018a22ec79f08b91e863cf87a08f831e7c3e04bad8f3e2eb20d4c79f035102ae3cf80aa80531e7c0144e2d8f3e38b240fc38d103d3c2e72888f5003d3c063198b7a9ddf16ec2fc4ee78c661b6246fc54111bd3b9625a88e49dc718cc719487990f23152523c4df148d3b8631685928e730e8439c84849dbf11142864ed3948608dc5324ecd8c56183e3cf860e9d27038c11dc79f0475128e2518e92972f16bc337410f82f60662050c0ad172e3d3c050810e9d970e5423f47d58f3e03dc3ea40c5818a3d122b5c5370ad501be12a806e87230d941c84eb986aa0b72758c1dd04913aa62d688268817102c3264e719d960ae26a3c67917cd2fde07d8bf69a8b2dec0004d3181f612125fbcbf70c52121262cc5b917cd311e07d8486957f3ac46a3495f8122257a4d9c48f1a61269604e806c925f24bc69e491b81f6121431482b891ab14c41c5854e9173190c32e488d9d623512440c051157d195e7388c471d9a0a7424a84c711021f0428d865691030c247c88e710c520e140c88ecd0992220446a8a8b123622e44468eb891ab3b342648c471ce218a41c281b711aa3c3c54c48d59d9a1324538488186123e447388629070a06447488ea90c7218ec4e389a51366235462c88809d533aa4766c0f51ce23b2e3148480980307f41ab4a3b8b4e098c51d434581520d1240ccc01131113a6274843d10313b1e2d38f32901b20346df443f8c7210fa760ce2d0909375e246848b1bad3ac6758848f09163822758ce0b091a3842406c6610c5611a6234846700511c9e406883c8dbf1c9c6554059824e01620f4c18b058e1b7c0f44eab89162a02037c0ad00dd3a9e27c8a529d4b002c5fd4ea18dca15f274fc33f175a24b274ec67b06c1))))) (q (q (q (ReplayFast.packedGroup 6 0x326c6578cb70e8715a4534406f8e021d0c0958d3919aa01bc6a0474399d237d40378dfe8e0336940958d248aef2be40cd44ad87460ea428c802504c612b22b1c6e5078a0f1c77d8daf004a02a42d38101143233ea238c47105fa14a41748a8d08b7158c22d42e987e609d417e80bb05d20adc37882bf042a18745c0857b0aee012446f864b8b5e349a256c229020221a2174c1cf04ea02ec2a0865f05d2160c2c4829509a60bf42388af90746114421a845b140e29944488a4311d61d0c51b447184ea066a1f9c2fd04ea02ec1418207102e0adc15f88010c3a189c5c0801b07e6164c77e85fe87e707fc44c427585fa09d44b3870105360fcc33c832a87e712b413a89670e021f2417e86f1017611c410a86dd03e707cc1f980ab068a33ea300c6750b12223a238c0bb095a09d438087c9032e11c213ac0bb04ea19e478043f38baa07cc5dd83f30155056e2b4815a88e3115c0e0851884eb065c13a81d70b2612b405d84571d260fc62ea851884eb0bf413a425584c608a205dc25501760bf442f432b8506161c44742ff80a20ea212ac255008a02ee17f82550176164414a86d30c660caa08acd3d1bea0454674432b8be6392217fc25501761644269425585fe09541068141057d095617f80bb0cf20a0c2c3825512ce0adc14d888e84ab02ec25681cf012607f42c88197099a12ec14182ff024a0d1c2f085ed04a9045608a8dfc8623379469f82c71b4d0a3e77d837c817702ec195896708e20c441f8847101760c441474471832e0cac4b382fd057e033405d8473028a17fc238432b868e0aa405d81d706550fc63008b2c85d30ba41f844718f2e11c4577432b91ca0caa250c0250036040205dc0bb0c96128414a88e5023225e43ca46978b6e0e5c7e344a181761a5c0cb82ff172a128234bc1d711ca02ea001c0b1049a09c437486971e4e000a474c0630b79239632581190b25231e40a82970f010f0e32383c291330974379857c85a30a5c32382df052e191c16841dd857e03c40ee80951d610fc631983f0860f295c7538a5c84eb16245468675032e12b4183845708aa1974219861b0c2e1864749827506f9223e71e8360860f0c1c1038145057d0c1e33a8361028a0c1c6d883b490c3011472080fd057d217e73482be90b711f43f8c3950fe1213e42d84b9093e213a42dc85b094e2b8231dcf1708fe12041ca80eb0c7608ea421c1a5000a2eda41fc41b17cd1cc63988a6e906328cc589482f8cae066a2b5c62706f907ee17b82b88177226405280bb10620bf40cd80bb09a619ec0fd871a87e325c4474864707e107ee2c1856b052e191c0fd81f505a115ae40a8d3d0ad620bc553810d138115ae2b58842905f20bc0868a3e905f3ea44ee445b987e37b205dc58908b620bc18080bb102a053c3988d410e62163c41f885f021a166c525485f8b3626aa41fc82b019220a222dc45b105d15ae7d4886288b716240a7858f060202ec40a856b107e116c7d48aea88b7163c22d885f1f522394441485f8b1e04346a085c11f522c7241fc85f111d15ae18085890176205441f88c710c204342b548c7829e252c6a0488f93de212a42fcfa910bd21862c489ef154115ae2b589bc907f16244f7883e905f2184417888f149e3e2c520486195a621842c78fa915cd21864638ad31f16163c7d48860906329444488a43153a20c244cc197113128fe7d48ae89133226451f8a710b062b547d48b24947f0bfc26684bb0e35226617f8675113217fc6f0861d0572073c1038e751dfd09d620d85f884ab37fc6598dc11b4a33a412a80b104ea2e32519cc6516050cae19589968f030adc15c804f1cad1c6e2f88c5288e33a54566432b94660cac32b84710cae065c239c473149a28fc24b8a5888e711cc66c849915bd11ce6308ab488e31c6c5358acd15de116c0cb84570b6e11c4239837f019a1e02535c71b163e2b345358ba59a422bba38dcba50e3530fe65983cd1be91c6e17f8de10c3a0ae42ff86750e36081c0e38e731dfd2e9626588998cea0bfc0a283071b620afc1038361076b0d1422a432b946622641958495060219d432e83110c2e0ed244cca33051e2cb23f1c645052e259c33a830103f607f4168428f851e1f8a40bc817057d221e1c5864388e218142a7428f8cea0c0429485ff182e197430e864305720ed41478a6c876b0c0433a865d0c3a0ae430d85ff08fe03ac7a9855d03d6071c44383950b790a3e0278101004a0f146fa858f041a0ea41da40bb8602259c4b882970c8a23a405d8a1e80970b341cd85b711322e94025879f051e024a5fecaeb0952218a42fc8610ad6217a12cc95f04b21fe213cc09504f1242e166890b01ca03cc5fe478183ae347461f41dd8f0207747e482b701e234c2250cf7909411e4e3c9864e8943128432947998a9e181423b478183ba16ec15e87810c4e1e623c0c1dd057a352c3138780987f0c0c61f4d45860635143118e769a8b18cc2da8f91039e09fc36c80f1012a0922651c39b1985076e0ee81db194622641d087c89a630e5c3e447f18c760ae224dc7ef09361fc267fc2cd1216338e07c80e917f9317e0668cfe98a7053c6ff4c3589ae30524edc6dd0429276674b8d3093af087471641e183ae07820edcf971b92340c31381da938f276c4eb89d90ad6271a583c3c506ea11fa31dc6290c751d8e14c87628ecb) (q (ReplayFast.packedGroup 6 0x7dc42486010fe206dc18b46018b2608de3f188490bca01bc2c48a25100e27ac4308983057e0adc06682870f321ffa0fbc7e31092179424a84cb03ee08dc2c941f793d628944308fa703ed179626388ea846f1f8c30088eb0b1227ac32681b70bca259c25882370aa9193603786010b1227ac3f188eb11be0afc15b80cd01c618a442f864d12ce12c411b831b863611da4b3c9c31ef22b5227dc807096213ea326c3a313d60cfc326880710c23812475c0f51ce118063f18849099627ac26384950c0206dc2f2c5e510c21552300c7e31092132c4f584c7092a0afc066864d10c21802472c38b0f31237e0ea8f12918f178c2b78b2091730c1c3988e14909f27ec4e1472b8cbe0afc15b80f10c521874313884e862f1554756872a83ef07dc5664291941627741488316914b00941fb84691845226661689a684ab16b412a85a691230e1c1c58a8a90c30e241c58a7690bf308c1fb8e92862f0c5c505485b900216ac4268a3a909f18cc18e85ad147519362f2864d1f4a2b122f2c5e5110e29e2424c06f033d20d657a8ad5153a2322418cf851bc520be02b8de2904f083415b48178ce6197240ac295144a201c6f147ff862e27e23feca25100d1fe632f8b3c8fef201c2f88de68fe319cc64147e380de06623ecc59109a91f2614c8d8b0f910c5618a8fb71ba602a40da46b18d62047a3cbc65f072a3d045f347958b521fdc2d3474382ce24b2399ccbf079a382236fc849078d195e7aa85550e663ab41c68ac68ca30d5410a463b831a35ba300c47915a917fe47088108bb3025c79044a38a12128a205c5090816128a1f8c50907e1168e0c084228adf170458e44ad95ba13c2251c3451bf90fc64188dfc87cb24a44648faf15310ed61f2837c868b2c5458284f915e90c0612485af0ff10bf636f8d3485d315ec10a42759fd2135c41a82bc840f198445241cd8ca223f425987fe82b700941d440bb808a217a037c15b05fa02ec03782bf032201120adce69017701bc0e68207060206440ad80bb10b6246a103c1cd00de0654266865709a9073603781cd0602065433a8ebd0bfe20bc319820706c2056c73c83b483f703ec3f841cd839a01bc17e815b03f615741cb8f7a83f7056c037819105fa06541f986d3039a20bc2c987d503f6073c13a82e906de18cc28c856f0532362a174c8e510d509d6417806f039a0bf40c8819507e6056c2c982d1102a18ec3ea836f06da07ec0fe86d30c6623840bd80cd056a13d42b7851911ca106c0ca8943125e273c4e08f4d13a507ee15f86f10faa009c0c081fb0cd616ec2d6881683f7349c6c541f38c660acc71b80a9045907360378195039a0bf441784570b6e075c7e341cd80de064441781cd0b260bf403782d10faa150c40a8c470cf612ec22b81f303fa073c1f8800111ca0ed449789c113ba272469089ea83e719ec736862903d63d5c1be41eb88ae0f9422a41cd80de06540378c4703220a543698f53105e0bf43ea85930a860bf422a8795086a10e430d862918020ada0adc06f032a20bc22b40bb832a133a037c2fd0176195c4308633039a0ba4037411592ae0cdc04dc9f705b901be0e680bb0fc634ec037809b12ce0adc37882bf0c3a0a6c0338f7303f6164c08a81f3042904562c98d0703fe17542be409b81761f8c037815b1e2e12043f18d3b039e02ec0e6806f02b6195c0eb87970c76026c0e381fb06d60db478b8593102a081c0fe81b706fe197c31982b50ade2eec67d8ebf1d0630f42128115140e15545324115862604520adc65709aa11f433d82bf12e2287443481c7040e0d841a2827480df1f8c05d806f057e11f42ff406f8fc634ec2c780bb039a25fc5028f17156621342c48e450cea197c32b81b7039e07f410381eb01360d8440a86010cba187415c85f908ae09d421289bf068a2cec18985a3022a128c256806f086e326c0ad810d196a322c5238cb082b731f43a18c84822b395408a8cb51936322c6578cb718ee056c6584115822a1c042ec812b079e34e22eccdfd1a7a37d46ff8dfb02b635b208ac115079e17646d08df71ad634e412680b109161f6208ac1151b4907ce0ff81f28fc71f8c05d8f1708fe02ec32b852909a91f8e0e680bb12fe1f8c2ff84c508ad1f8e05d865703aa071c716847f0c0313140cd432b8dca3bec5d141eb8cae1f8a0e6c0bb03d6180433d81cd12ce0adc15f8623053603f441381fb0ffa0e547b9832b0b791ff60e6860101760adc31487fc839b0734417caff0506318c415c63316cd1ff6294847e839b02ec3fe8053039a07ac05d86010ffa014c41581c70c7607ec2de836d104e01d41aa8c6285a307d4168482b88fa0ae431187c910b6209c1cc85bc8ffb02ec3fe8f1708fd205e115822f015226da3fec5290c011e5e2c981fd05a11e5622b8455082210d41be4601905e02ea251c9ad1d5a26aa1f9c3f3094515de716847e839b07341cc81fa83d702ec32b81ea83f71f240fd44718cea22e21f9c7fd109d02ee17e80bb10be083405d431d87da3a4a13ac31d1d0502ee05d863304ea0ba633c8b7a84eb0fcc13a82fd01760ba423889671c6a205c30088010b25158e0eb8592895b20ac756882888e309d477e80bb03ae07540e782e90aee026c22b84510872164c1f982fd0cf60d840eb80bb04ea07540e381cf095a11c41748563118e1f8c71d883300de) (ReplayFast.packedGroup 6 0x64c07682b50b1e0094148806f067e0704071811f01763e4415f82b91e4206dc3148623169639bc29081fd0b7a0c5c20c84210ad62dcc0b682fd1026359c100831109be215475688568177038c07682b506fa01bc19f80bb0b1e033407d82b7063a07f4012811f07ee204c29480a5125d0fde294883086fb03b415a86730c3a0fda15ac1c10522053c0378a25067e1fda148c0e30faa038c14882b901f603b415a82b703ae197c29081c1038e39dc36f85470b5a0e8c33985a506fa186c1fbc5290cb90c76514881d13420e2c23a42b585220adc0eb831c8523038c0e087d500360a6c31480ed0886073c0eb82b505221f241fb85511cde1b7c1d186008aa307042b1844381da110c27dc5290fe1110e07181c10c4e1f5418e88010b560db411885a6879305ec27a431d8382164a148c2b5039e07ee14e87c90bb10706071806f03820a6439788688383038c0e082b901f639dc15b85831d461ac4037833f0b1208340fe829509a624bc512833f100e20c440841c181c603b40c987d50b120a74037833f01c6047c0e0836b0af6246c14a84d3125e078651289e883830a7408f85890b06189c30e806f067e03b407181c11f220afc10681fd1802175451281e103f619fc14a84d3125e17fa0fdc6330b7a14b46e841e181c63e4414e801b0c4603b4319816d1e420f2452a41c181c6162403780fb067e134c40a40ed81c618cc076866305321f5473b80010a8e07040f085a90b4e1d542c385910c9107ae054834283c303b407182991cee00043ea81c10a32115a0e0c06f0f86038c076829910d205ec19040ed81c61f5407685910b0e163451281c106fe2c947cd8b28838303b4071806f144a07042c6859113d60cfc319891b164a2b541c58c2116cd070603785910ff903b622b80ed0a320a440e0839703d603b422b851901c6070414881fb06fe0c74037833f1bce1cc418d8555110e06dc22141c181c6115c0768519052207842c781c103d7231c59141c1863a01bc19f8ddd03d60dd407181c101da0a4422b851912360c74037833f16e613bc427838b117107ae037833f01c6246c18e802503d615ac15b8ea3041a07f408f84cf0366154218ec29100de2894403858f09f60dfc18e44fb80de038c51288071342163c40e8291123613ec514429188ae038c14881c106d6243c6c5429180de038c22b8a250b12201c33e833f05220db403a841b1ea50a462c485430036009c48d857f06fa11a4148457f8b120fac148447594522804276849d08e915ae314856a83c301bc512833f100e164c2f881e11af6135c02b8e12888715fc0d940ed81c61f5407685e9088616241e345e981c603b41b5891b06ea0704037833f144a201c326829086e3075c40041dd8aea164a0e0c3730fa903b6037833f03ba03b403a81c10b6617aa0e0c0ed03ba038c2f481c10b12053a0e0c58f0cae34ec0fd83a9004e0dc412a81cf0382257a32bc90f1b161f522f4c06f067e03b403a81dd0cfa3d4c51288070836038c2f486011d4517a6071891b09a220ba076c1dd01da164407181dd01da18cc32b8ea30c4617a232bc0e300de07743ea8a2506da246c40380ed0b660cfc26b8057185217ae2f58f5281db038c03787d507da28941f58025029e03b42c4806f067e201c33e86571ea503b620c80ed1e41195e31188270d59193676f84ee88eb28a423a8a00864b2824516832513a91806314862706fa1f522f2c5470f2915464978831102507762f6845681c7077407187e30ec6009414c806f0e86119c277806f17110c6e569894b159d07760ee80e30fc61d8c012829900de0fac3a141dd83ba038c0fbc6631055077607187e30ec6009414c806f0e86119c72a89bb08a1038e3f188df01c639dc31381f70b1a160c2dc8fc91d260db40ee8ba3046310e441e41dd839e39dc14d823103b907de3f180e3039e07dc18d884889f70e2c18ec81d1f36283a18dc4cb0fe10c5e40e8a291342235450741f78fc6038c0e789af03ee237c7498c2d144a2c947c880cd13d62b541c5831a83ef07dc07187e31a8a18020fbc0e31f2203343f181cf135e39dc14d806f067e237c0fb889913d60c5c0378278862f2894148c4cd097614241a28e1084f3207451484fb1fb907de3f180e3039e39dc14d88df03ee09e422b423790c2224456141f781c6073c2d781f704fe09242c38bb113b507de07185af1cee188c037867d1ea5038e07185910b1a038c424844d00de1f8c42485e5046e27ac1d1833f052228940fb8807062e21846108633056e18a418cc61d1e610a4642480e30c66366a11bc58701c507de51288070521038e3f188df01c607dc0eb86971d2507de3f1884901c608dc2f2806f03ee0c6426587f1036e0c742a88a5f14c227bc5314551938e28bc7138a0c863b3d542aa855114da0e2c2988ac6863301bc51285f112522cbc45b8a34846f237c18e872b1d26071c2a3825483ef162403787e301c607dc5128849100e0a442f28a25100e27ac11b81b71eaa2e945664237857e0adc066828711ca1ffa0fbc8df063a150439581c704a9038e3f188df0c6607dc0eb82bf056e038c31486230c3a189c14d885b045d07de3f1884911be07dc30084cb0fe2071c18c86730c66374411b85bc863301bc40e89df1176283418c8afa8c0307dc5928f7913bd0c5e0db8656846f229474941f7846e))) (q (q (ReplayFast.packedGroup 6 0x19e43b24231871a0e245224201853e0b9c19041fb8bc6101c2df892283ef07dc25484a5106507de7a7885083af1894671848483ab160c1c741cf85e6073a0baca8502ea29720d8c01701f23c8204dc29f066e06c404d41cf842a071e09c867082eb129457140cb975a1c5c716802908fa032a09bc27d0dfd04666818ce30dad03f6764872c81ef1b245c640f5940226841db8a0e81db048c0a840eb87de08c46c74009834a001400440e78cbe3b3206ec2931bd902ee2a08ea080cf18942d3404b9946012a018c06701760a6401882eb03ea2b940988e908177019c0378633017600c414b864703ea0f0c78d8341054602a41338b1a817705d403382d100610206026827680cf019c182808100620a5c3228b831d320bbc07381ce810300c404080eb01ba0a6c033864505760a5c69683050b1e02ec3198b9505c60b7c0e381371db20bb421f8ebd0eaa33c206ec031010203ac06e806681d7019c3228297060a03ac07a880b03fa0bba06ec645060a0a6c12c408180ce36c4018406780ce00c41758d2d017618cc07b8ee70102172c3ea80010bde1462040c03105d6019c69680f701763b9c54d81d5038e3a4414c80dd01021c8c23480bd01fa08ea06ec03100ce03dc05d8ee7153607540e381190ec614642e780dd08d2143461240dd81ee02ec033803115360bac7738d2d038e3a4406e84bb01da14241a284cd1bf9046601882eb01ee02ec0338ee71a5a2a6c0e38e9101ba12ec07681d5020213447a180c1138a128a07bc0311ede164a033c0bb00ce00c46968e99153603dc07381c7023103f61f581f681e3227c5384067817600c469680ed040203f403380f11b163a4a07ec0bb006234b407580fd0232071c54d40bb84f2075c0ba80ed01760a5c7b78b831d322a6c06680e7036e07ec32281ce853707f454d427983ae05d44ca803084b302ec14b878105c5075e0eb8175017609642c8827905f6115a13cc27905dd075e0ba80bb04b21914100829701d603d440581fd03ad09660768175017634b412c8200852708dc76941fb83f62c9213cc645052e1e0450f4259819a0f9212ac1ef03e208a2100c1751d2202ea0fdc1fb0aa618142988477159107ee756871c81db03b42c180ed1ede1e4a0fbcb9f09dd026e04d83208233362c01440ed83ae07540e381b70ca603b408c8e2d13ea0dfc2aa8bfc83e7129456d41cf83fa202a076c03101da27fc08cc031052e03b4319838f0c8e07d408c865f0a822b6408c865f03ea191c31985410ff60a5c16f8b83039e1f041bb857d0ba62cda0e7c29705be01bc61b86f11e7a073a0ebca9b0061073e17186cf04290706222883c82eb0bac01840ed85d6289206ec0fd05ee16b43cb403181760c140188a2501ba070450b403183ee00c2040cdbf0eb500c605d8305144a2cbc0408a2501760c140188b2913de2cb206ec06f144a02ec1828a348063160c018408180de020405d8305040200c42c18792810300c41b881d7189a0144113837f0b0602ec18283030f260374426802907320dbc56a84a10a8a020206ec37f01d6030405e8e7b15aa2714040c1750ef9019e57a886b15aa127441a886a806302ec18285930176084c01880dd052618cc0e780ed057a18743118629189a07cc12c83a3017602047608305144a0a74313820f040607ec04580670afa16fc2f18b2e83f709641808f210a3e02a43f08bfa83e7020414980dd039e03b415e86230b5e02ec62680310c66083c4af83a30e6e3b02076c0dd039e00c414980bb01f627f41d140dd8062020414980bb060a01bc10580dd189a0af40768f35092a194c4948b2f1c5228d2076c6230c660e8c07682b51c9903b614e829b0c4e09541f781fa81bb0acc07d82ff07461cbc6c5403180de02ec18280ed039e037462689eb067e0a4c11989d90ac20aa4107820312be289401840dd852601bc05d80ed144a073c11989d90ac20c14154820f0406257c0f9833f13d600c64038237197236246d58dc70062069412680dc83e702ec149806f05661cba076c0ed04f202ec319820b189a0af43148623063103b614980bb056601bc13c8a25060a27641818a710e5e0cfc40384d30d5a03b42bc81f284f309e42a082930176082c10182bd0c3a0adc2e984350af90ade15e82b70f92114215bc055011a114213cc29301760acc066806f060a27644f5865f060618cc397833f09a60adc13c80ec856f15e46b942b5883616f2149c06f01760c0c0cc427588363932115c4b315a9020605d8213010107ee0fd804d1e41020605d830500de19f41818633041e082c101845704ea0204728867d0c6609d40408e791c6a1fe47a3822a8103015c26b86d30cfa0cfc0ce816f1ea628944038dad1b9a363465f8081083e33ba13ac19d17ee09d479a42919ba60c5401385e4842f208440f88288403285c51a81c19c4e27a2076c1c101da1cca0e0ce0319720f3c70240ed87a20f2c65d40e3842e108a05dc63301c603b405d8d9b0382005414941c181da18cc05d8d9b0382073c43b41c181da18cc05d8d9b056e18a4311861d047a3cc205dc0bb053221a4071806f0e5d02ee07187d5052203b431982b50b1e19cc05d84671ba207047c882b90b7a18741f5865d0a3e13ba0e0c2b501da07040e784fa83830a4415a858f01da18cc33980bb1ba2038c23385bd07d60f2205dc0ed01c6) (ReplayFast.packedGroup 6 0x384317865f0b723932070c58f03960b9c07041cb83a627f2070c1e70326163419d812502ca02440b7823301c210842cb8467097618fa070c0910aba072c0708e8a86770e5c29e8cfc83cf02442dc862f067600c41aa802500360e5c0f3890f1c9a14a41bc86631f723c821aac33b012216e431784471c9a3b5c411433b82ca068218cc0e711b50b86317855f0cce18aa16aca250fe50b465d8819316950b362ae83a283c7078c44642a189d622ca13dc367080a386441b8082844b11f408241c389ae3342075c0310cbe03aa073c65f0062039c075c19700a9039e15087af071e230c3d78225022a0bd414f82f1066e03ac67d803106c219a4166895702a6169c312861911b20b84073857303860b52075c8c312ae0cdc13d80eb08ad09ee11281a881d709ec16682f10f5e230c16880ea86070f9446742d5919231a44cd42d18c4a1864277839e859b089477642a18062197c0c8805484f7355c0ff867081f303e471642778ce623ba138c64f0c72294a100c97d0401099e327863714d1072e0ef81cb005109560f68dd48103014c040422d800208b2118ccb1196a137c64540eb8b5a03aa114c12d171907c66ed81ed9bae34cc2448d2e83c73a3c55f41d9895e21d4096812918f1072653382311471056e00b815a835b191440b40059b82360c1268004822b10e42ee40fd8342015600181d505e2000c3178055018a04542c780fd09a60a540ca81030fe6343207ec2f1000618bc02a80c508d203f208ac58f05e213541f985830b1a115c251871b0a760c0a07ec2f10006015407e8419022a06540d681c903b215741fb879e835b0bc40ca862f018a045410a827b035a225c29d85ab04521ce454341ad8c5e0314242855917350156102805503ea000c2c781e309a60a5408181950b1a06b41c782f1032a163c2518be304a9078e00182f101fa106420a8b5a81fb163c26a81b10b1a115a02ac0030b1e0bc402a84d3052a3434329858f052a134c0f881ef05e21fcc0ca858d01fa2f8c11481ad88ae059613e81d312bd01560018165032a0bc40018165083207bc0ff81ad05aa0b6431781fd059a026402a855707423d8202ac0550f3d06b617880031d3a05960fa858f05e213541f98d1908150016002873a81fb14246fe84e11032035c558877f1575031630d8318808b0e3c2f8400385a207d41388337035a03141788347032a0d540018b4b008a39a47208241002e3d140b28749090a134c14a80fc800709c419d81ad01560d540ca82f105a2191c15081f50ac203141a3821503c608cc1b881ed15ca1d24388848111c20a546598dc1000636920f6c33705e227dc0988f45018e26fc24082951ada34340f6827702aa099a1b8c5290359078e1788195066e296c0f18a23002e013c7a281650e92121426982951d9207b206ec29501b90b46138833b035a02ac062844b0b2509c617882d104e10c766d0842d1b4d09c606282710506164a138c1ad0cf626720d6c0c509aa0fcc0cd816f035a0c742c9856103ea07b61788da5066e0cec1a382c106aa370412681ed1e4e1ba41388b4b008a1cb2138cda51b8209346598215016209c41198ef4863b0bc41418679182a3f4433c8337071a3aea0d6c2f1035a344a175c1030fea34320d6c2f105a1031606285291d19031617886450b22162433a8e8d0c5a133c1be82eb063a066c5f3846908ea03140d683c908ad06b61788e8d099e11a417a81ad06e111d674684cf05e20bd42d781ad0ca111a672082411eb50bae1be82f10c8a0a8417a82d505d616444bf845686fb0bc41be4467899a19f462c43bf88fe0e6474043b5877e0ed2221c6250ed238b221fc6611ddd10861cd8118883316e40e9862f139a3ce472343f781fe3d2401183f6882b18bc71585ab01350fde12a8f6704510a3e2c1853b0736242c49e81d91c5a1e7c1478e8083630a5c5848f6b154506b632281ad0542078c54781b087db22ec4c880d915890fae22c80cd11cd0f9647e80d910dd0f7e339876a81c7038c22b438d86c20cec1c643c9952a04dc77740c5818a3a147a242f5853e0cdc17a437d8cea2f041be43c391360e121c6c5a90156174421981b486fb10542ad437793ee12b21b8ceb904290dbe42888331a42211218ec6450c5a0c66312862915b1085e10b8f9a862f0a5c38b839d01f2121a18ac6e516d6108a182c23111e50c0e61287b51b1d0c060788b2885fb3e9c2aa8f9b132e06f448f41c18b5a30941f781c085ef07d457242f3910e253a177c65f172d0bb604581b081e701cc07942eb84c23ccc16f42e7842208344af42d183ea191c73083df1e8903ce04780f3073a0152147c3950a320fb414742bf9eaa265a150c023054207bc40542bd9452377a0e0c1c10b4d0aee2d680a907d210e40da42b7856e18ec68b42b7830a062469f425984b230ea15ac2271199047e433811f054e0c82159cab313510a8e0ea8aea853b075414e802115d50a76018829d05660a8c0108952856700c414e8bdd05660ad462a80d914f10ad64a88f8112a50ace439887911290a76018829d17ba31541bf80cd0f8a2f741c6879a85472f7462a8a110ca50a766a4864e842f203410b429b8902070c23f8a0501fd0a661cd8576801b0b1c006429788c63b2a0e8c18903a109e601d89f284ef05bc3f6426782de200a006c253001909661e68c308477)) (q (ReplayFast.packedGroup 6 0xa8468f8025003605b41108096820f36940168d01000e0ac464d80ad0dca36841e78a1504e635740b886b7020e013c6cf427385620f5c1398c6f1b4d0ac6372802d056202fe05f8d9e856336846d283551a4a12340168d01000e0f2c13a82b11b4e3efc72a842f0bda36a21aac13906a90ac623787050df2145c25f42759292399c12f4273993602b4029cda31b4a326c2198053089e10cc0168d01005e001c5ec8bdb0806104c207841119c2367c1e8806d03021a4c0b781710dda1aec6ae89490156067c692824b068e250c5d78d9d0626063c19840539b4a00b46808c9b005e001c03586930d1a014c6cf825f0561014e6478c9b00a635e400385e10bf611342f68d991b5202c41288aaf0d361bac783827319c208cc7a540538aba014c016827507462acc716833b8a52120213acbd917b609d2186c36d144e393a158c6e51b41098e64d8d79000e0ac46cc4133881e3c22083c02d1a0205c405b86930146041c0ac4111805a34046ae8171193602b46cf86b71b4a10cc78441078312061c6d38d9d087a30f2080c587151903065b48783122902fe1b6804716ad013e26c8e3e809300b468080b7085a001c24484ff09b238fc6cf803984be22a45a9402d86fa00b406080bf004a0e346d08bd917b60ee2016c38d1b4204cc6cf81111b4a00e401683d11936010c018810708fe118c379402d805a0e7c0248d5d0222369401c802d0a22001c2458eab0d8a399438c8699097e11b419d8039005a001c5ed8a1519c214b47578dbd1dc6316a024c05b022236940808da70916063401c835b0266044459d8e4b009e050464d802d032e13641c68da10a22001c5ec8bdb086a14b4055824b00922d1c7268ce100ee285405686931e4a0c346d1843106e6124c2d08da88093092c01685110092338403b80ad061a10c41318da88203148c016404f8206040402786f0871b04446d281331b3e0f2c1c641338222369401c802d000e2dac6d08ba919c20e946d18133193604a4173c489073d04ce1c88b6b1b4204446d2813305ce34921c8cb6b1b4204441c88da4874b04441b6840f1c7e0e943ce858d191d0cee64d814106750ee621a8570822314a40164039822200e46cf816f005a05ec6ae837d000e061429185291b4e369475586bd1daa292426c84df1c7e368a121cda904a2366201cc02d007202b464d804302af064c7204039805a00e42948da480730df41dc848d091636846d3817b088200e40b78d5d030a02e40ab840301061a7c051850f02b1055e6ae802d032a00e40b780070486020c351869f1dd6028c38981570326389c40d4243880a090a1dcc02d007205bc00383c90e0a1a941dc80831b42100c2028da31c9e13640bd8d5d030a1b2a1e4c0071cca2a040bd8d5c8773097c1cfc5231b4d060650a80ad171d05162f085fb0bda36646d482511e0d04460c08ce0801f1a3435d83b9001e0442016c02d028a00b41cf84bb1b490e7e1f28da71b4a0e7c6cf8e690262326c69283d10916294a1cfc39f1b420f246d283f71b4e12245298391879e0e421fbc3c9005a369425d83e58b22394a1e4c02d028b0514267439f805a01443ef858d1ead0e467348c9a871b294c246837d82623492121c6e51b45049e0038509024d00ce5f584c2805b0e7c019802d0486368214bc23501ed090e14b86f2826704cc1204129879e090a016c033005a2f6c41f812884f70f3c24682438fa22852094cda5000e367c7258e43167604c46d38d5d1a4a122c47c825e806700b4201846d000e2f6c6be847d1936367c0198145025236847c983910dfa1a7450a806d19c202c41218d98825310d45c38454805b00b40a28da5052e04a46cf8e4b0de636841e58a53091209ea094cda5005a100c20e840f1b46050409442e7891a294a094cce1000e2f645ed8c9b025236841e78369084e2854349868d0e160ee471c848909b209ee2848da6825310d4700412789c2369a016c007005a11f42078da51b46049c23d84ef1b4e2cec6ae84df10a6209424f8846824f2e4c33c8e54805b19ac5ec8bdb1c0210cc2d1819a800f04a464d82e7024a14a40cd816f0a5204945ec8bdb024e05ec6ae8f031b3e2d9c0038ce10252326c01680ad1ca611546d3843304f5049e0948c9b1a02049c6928c6b0252326c68081271a4a04945ed83798062015409043778a520de41bb80c3030504a6003812517b209040948d7d0a523964123c017048e0ddc1bccf0f09ad0dde29485910342394c22a84570cea10cc0c18e7902da2fec26741299b4a049447b8e411a02005c094837886ab2e64720412d820603fc060847e800f04941be83c90826368c20f8403071a0d540be8d5d0302340405b816f024a2f645ed8127025a34946d28c6b06ee0dc44a18b9b1b4e36746cc842909be093c058800687930e341cfcbd917b60e5e5b38456871b0d540c08d01024a14a46d2812d06fb2d2c64d4355824a2d3c64d819b0a523694380812d06aa34021bccf451a490dde09281891b4e0dc62b980c706ee14221aac049030217f40378e6a867700c4081427b84f6368a173cda5024a1c040968f491a010b860c88e4082cb0fbc6c78625043605920f3ca030305072e2dc86210cbe185c30f86230cc2074c170813700ea240c1248211041e165a09bc1371e3505960d484ee81c303840e5858d0c5e1fe40b28c2a8397) (ReplayFast.packedGroup 6 0x10140168d0108de00f401c8393016a001c0dd80df0d6a00d435c4039805a340437d86f7006b1bac35d80179292369c0a28e54801f00b4680800717b2003c00b8035007204e41208d9f00823694243846f1071010609c82410dea0dda01cc03502de003c6d0802d1a022f645ed8c9b005e00e41e78f931b4a04f42948f1f06a20d1c6d480410092338402684030836020c1b8818312861a7c6d388671b3a1bb41608332809b2f6c5ec8035193600e47c98da1079e3694294804919c205bc22b85f30bf617dc5f382cd04c50126294841d072d010605880ad1b3233842fd841d08ad00e60168d01005e005c0198da31b42001c5eb4035802e003c6d080331b4600b46808007007214442948da5006a048409c8c9b02520f3c670894517521c146cf86f91db900d601c8529001e2f645ed8035007214a46d28017001e368409c8c9b079e294a01cc017001e00cc6d18da106d200b468080071cb6066c64d813d005e369409483cf19c2251404f8ba90e0a1b546cf86f9128211bc201829d0985005e6d080171b4a12246d38b9f1b42005c1738da4806b031401684811b4a00cc6808007033204844fb89571d1a25c46ae84f50fe6126c0bf81550969005e00b800f17b604f41bc8198802f003c01a8573027a01240638529002d00d66d08da50912369c007802d17b22f6c5cf8193024203140d684810529005e2568126801f36846928041001e12346d2814d16961b840168bd90139003e020800f005a340469280b50066368c6d08369084e017c03d804d0d7a3b0c78a8e3907c613642ca80531b4e137c6ae801702de05f46708035010602bc04486831b3208cc0d18b0e802f06340168d01016a00cc6d1842700f6001c0b38169002e39646d282751b3e08445d480391b3224dc67040538f6a36840198da306d2109c692800f00a60ef402686bd1d860f8c29b8e390d860824020802d1a0202d402f807b1b52171c2b2820d1af200ec34181a7012e05ac6ae409780be00cc6d1807b005a340405a836900761a0c0d184271d860f8c2ca8e3909b2025c6ce818b017e2e240168d0100763b1478a800702de05f406d8ce10372022205fc34706620c4c0b68169002e0b8204bc31f04c10136692802d1a02001c0264053805a340400387051cca01360898a8116be0b046ae87071b3901066928da10066368c0168d01000e326c017804d00a601044a24053809a00b46808c9b005e003c69280b50066368c6d08369084e017c03d8007079e36941a88da900a6369c0c685c90d161af436281a31d861c241f183bd0b2a171c5bc80b1015a3664670823f161d014e5ec8bdb171501366928da1091e12346d38ba11b49003e0168d011a4a02d40198da31b42109c0038403009a367c2028ce1001e3e4c02980959b4e01b62918b9e80831c143848e650d3a2694420400f805a340405a80331b46109c00380411762141c72c816f1aba36940c283cb091a2d4c00786b4809b34942018da1009a33840368c9b0146369c0c68097015e0252051c5230f05025e0368c9b0dc23694246802d1a0202d40198da3084e017c03d800710822de47758211014636642288703087236a2036c0331b46001c036827b1b4901b6056802d1a0202d40198da3084e01ec003852908ae1e0c0608da7031a028c5bc404d9a4a100c0198da31b42109c0168d01000e2f645ed8ba902fa35740c2804d1b32025c64d802f016201b46d28529072d01b61e7848d00da003c349409785a20e5a026c04d168617d47268456810b10d404b808516d1025e20f8d05012d02de2c284cc814717ec2f682428073092c05584391b52095c18f8d9c806700cc01c8ce10866104c784409989b2100201cc07d007200cc0168bd9013a02643728f9281332f640168033007201f468080991aba05c404e8c9b1b3e00f400381810806044204ec5291cb20534123409980ee00cc0168d01000e012469280b50a4e369c0c68eed04961b946d0831d091e2de405680af193602561088d9880a7172424786c50e122dfa024c0c30ae500e60198433026500ce016810719c200cc02080390092367c20b830c809301240b7803906e610ec1398d5d012a369c0c4802d1a0202dc0838ce11b4a001c5a986b50146056426c841307f101260838ce1006601043534039820e338401980410d4e02546d38da51b4200cc0168d0104e6357405b800702de00e405f4033812a369c1398d5d020e33846d283d717b22f6c64d80530162366421984130dca36841e7803302de01242fa8bb4806712240168d01000e2ea414e8d9f08de00cc12f4095820e3384209843d005a34041398d5d016e041c6708da5000e0a846cf80950132025c1c1816f0036326c5a986b707f21ad404e84d916dd025604a801b05622ae204ac2a11b3e13a421e802d1a0209cc6ae80b7020e33846d2800717b22f6c04a816f16a61ad405182b107fa20144c284d902b202740c281870c7a34946ce8c9b05ae046a158c21b18d90a8621e810719c22f647a589e305de14942864273820e33841eb8bd917b610cc20982731b4e0a840b78bb1012a026464d8053003602c41fd8d990b5e2e6c726819e85430a840168d1917b6041c67084130866369468082b1012a02645d4801b1b3e0a741fd846f114216bc290877508a50ac6083817d19c10a860838ce102fa24ca139c41309d6)))) (q (q (q (ReplayFast.packedGroup 6 0x1d42075c02d099601bc06e80eb032a1cd2075c077075600b424a80d7183e18b433d80711ed21edc3df87a30b6e374206ec07900ee2fbc2ce8176817f037405f87eb006203ac03d8a1b0f9503ae3db877302aa1dcc07587450ef61eb433a86630ebe2f9a075c0eb0fa505563dc878881d700b4264807900f62f0c50d87aa81bb02fc3e687bb08be01e403d84e6817f1fac018875f0cc217e202ac46508c2118c10f822105da00a201ac125006a015446083391186066c11d858d0892133c1d1802d00ae37b4512829280ab11744604035806a16442258055187a0a0202ac155006a163407589eb024a05a4225844d00aa090447b829d1e12121c06e4055850605542c380350b1a02fc225844d00aa08541598f0908b5015607586dc806b055401a865f024a015201ac1250b2205a40b581590482135401a416b82060b540e141698b2219e40aa865f0b52065409281670cdd05562c8812502aa05a40b581710a5223820b8c59706f105ae092859102aa05a42cb816b06f223820b5c1250fb105660ac81678c62059a0b4c1590c62040c0ca8167897630d20acc59716cd05561068125169620b47208019045d051626289b9151a353a083c107131104ce04880e2825b06ac12441298cf239fa063c21d0001011e24380471e5d01463208af48087336c2468cf4806b121c02180c6805b0c2c0164033878a3914241402d8b2200c40168e8d126a00b401a880f0b1e00cc016867512ee253c1db80510cba186430d84711322065c4c4849f176627bc4ad8997038220642848127951a387a01ac02d006600d42388e8d12ee253c092810d076e129c5468d4f0bbe3452028c031133200b62c8802d006a00cc028812714de2a942c78ae7071614c46228ff115ae3dfc482843f14f5049e01685910cea29bc2c78051024e00cc32e86190c3611c40948197157605140964129806600b42c88a6f0b1e23542c8802d1645014602886750eb1049e02886750cba186c23f80a5055200d44c6802d0b2219d415480350cba186c1f88e531a1a040c0bd84f080a31644028802d0b1e2c8a028c02d006a3a340288591024e3fc446e4127806614c42a6837f024e06dc2a941278cea197430b8eef04fa19d432e861b08e23a341d18ab3111e39a4240402d80a200b207fc41b08ad037e06f8a04805b163c746802d06fe00cc7cd89de805b19d432e861b1d1a01444e5802d13be26c469080fe805b014433a8e8d13961784019865d0c3611c44d883b7005a126407fc47f138500b66fa8efb065600b46ff4051806a3dda019c03308e22bb458685b114d100ce09382a90cea197430b861b032a04a40cb8051147a00cc14d4051825219d432e861b032a049c154858f053639bc23f805101fe008c2c8861908e218b42238c8f083620f4715822e8253049c2388aed15961dec0cb8864824f00c42388992806b19d432e861d019a0ae401a84710266251c01a86750cba187406682b908e2049c0998965025212642c78887131504ce093803508e204cc0c888bf01b22b2a099c127006a11c443280d7159504a601a86750cba033430d84710252120455041298cea197430e80cd057211c401a896f01b2035c4538191109500d633a8129006a1974066861b09022aa2094c6750b2200d4066865d0c32186c23881290266120455d8a45028b2b4c4f78acf12d2070455841338b2204a422b412d94ea2ecc5604129819a19d432e861b0902065430e82b9032e1fd201ac12901b2035c01a88ab0322214201ac46d0252035c06c86750cba187406682b90b1e04b40c88034825b11b44498d2107d904a633a865d0c3a033415c89770b1e253c6908990824f19d432e861b019a120208dc93101b2220a089cc8119a6123c6664021944a00840ea88d303ee12545788aeb1f4e3d541bf81b7090e3cb40668c5512ed04460188998820f079450440df80463d440ad40958b5e025206dce1d091e354a063c12d090d031625c84b31575030e2a183b48137039c04d40c18ba6331205fc5a9052102de04e8a66815b3e0c3ad409d8b1e027204fc27114e10276538858304cd025e1788bd2812b3e841c4852f03f5022613e834705ea255c3d788c3066e0bc467d83611a4e19ec0be819b039e0e3c0928221029e08cc2f88d871b8a379c1278535040a32da042c771090d020e46788fd060625ea038cf691fa60e1c52940538a7a157a026c0af03a101262fb86610b6601241f78039009a19bc30a875b04461122026c66109d619bc319800a809316cc330866f0c2613bc020c44d173d00f6124808f043a00a201cc219089100d61b78862806718bc7b6402f8122079a016c9e713c217044f24017922632da009c1250365003e5f682be800f003c0038094801f003c01a83c106ea0f1c00b8d9f0026326c01683d11b4a14a422a8485016d001e0168d010026326c017800700e200cc6d184290072003c01a83c1004a005c6cf8367000e1a4c38583e11c3213646ae8167060e064c4194039801e00d41e0801b002e367c0198da317b22f6c2018405010a338201ac435001d005e5b5800e802700b45ec8013029a1b845a5809c8027003c5b5800f086a004c692813916e9004e6d28d9f001e10d45ec8bdb041a35e400982e519c1004e0168d01016a016c0198da306ce00f403d803500261a0c37586bd002d00d60198da306ce) (ReplayFast.packedGroup 6 0x2743718b4b178a0d941e5870918223054213851d027e03241de4021820201040108037089a045a020c7b100810086020802f018a00dc317860d0c5a18c433680f716a20f2c5aa85ed16e612ec28180bb089a008411b40f7808200dc317862d0c620e8c22684ba808303dc0808041022f00bc3178631074604f431684cd0a3e0312020c0c5008200da062c0370c5e18b43188613022e00bc0628135020204f41d1840f089a13bc0b3c175068904f649c82588203040401b40c5818a045c01b802f0c5e18b431881cd18920f440d184ba818b00dc08b818f027a006c5f8862f0c6231ac60a802f07a20f3c6068c0f07462024201844d013a2f240628296827b18bc3168631005e04f40b3844d0a520e8c0b88c14827b065c09e87b11829068e22683a31865063e08b80370c5a18c40c784bb006e045c0c7862d0c62133460a418f8c5e18c422683a3005e183430a862d181a0f341498c0f0a060b8c512417187a2303208bcb61022e2ce409a8b5d0916235a08bc62d0c62045c09d84d316b904ee31686310529045e09d8b4881ef18b43188b5d031e2d2201bc037039218bc316802f026a164c2b080f716ba05c45a883cb022e2d520b8cb3f16ba006c5a2862f0c6219b41d1841d0806092459881a30da2111c3518f2701562ef41328b4081ef00dc09a862f0c5a07242c9856101ee045e21a8c3c81ef00bc00d862f0c6205c407b8116806f04d401b41cd8c5a18c40c7c5291cbd04d63168631039d00de09a81d30ac2072400d862f0c6200bc0b8803716ba045e5ff8c3b079a30c41d1841d16fa3054421820317d100de01781c9003618bc31880f7168a2d345aa824f00be0f2c5a883a3081e10742018b591662109c01b80af046a045c0c78e5516c103de017801b0c5e18b4318866d07a20f3c6178bf907461074201824916ee08d407b8125039905c659f8bcd079e2f4209ac1c9086a00bc09a8b3f17a20f445b18bca826b074c2bd8575086a05c4228802f03a6158400d862f0c6204d45a28c0517aa0f447de8bf51db610741b582ff0d262db41148b84826b074c336831500360724174802f10fa04d45ef83d1168104d62b081a5176e3b6c34981d516a22d3409a84a511ad04d6316863115aa11bc2598499166a21ac54b8135167107563168631155e12f411541718036074c2ba857b0ac22d745ff8c2718962fa40588fbd10861b6c7938b7d1d862f1443e8ef7188630c4201836708560f840b884d91c8631220d1c02f0c62068c3c641d38c5e3b820e4c20b03a630345a48631101207240178c0f079e0d4460a41d3969218b4318802f07a230540e7c5290999072631786110c1a18b460041c3879a00ba0a2c62f0c5a077200dc145003610d4795409d981a10745b840938c5a240200dc1450de6006c31686310cda083c0ff85fb1df23d5c18a8093013a049414a88fa813b06543168285013a064c43541458bf6097460540c99832123c5ce409d8c1a185412d809c816f2c842e08b22813f2c5c2b78b18813b0b7c51240858ffa3022017c1c314d202dc0178a6d013e16440648a6e805f073c1108031129e027453381cf13e20a2c7cd82ad06fe03340a2802f010a07220a2c031129e027c44981451eca20cc52284c9090d073e04e8a67039e00c44a741d18cc614820e7c86d11d9070e2c4809e834712c40d141c1887211420dcc6291259014e1cc80528367118c35041a7843a110a0bac65311a600c4327863912ee069c4848653004212540fb817503260a7410f8f50834f193c31c87790545068e25b8aba831305a426e41878c2218bc1ab407180e21a2a0c2c07104f106060388ef082ff01c4354417780e21a120b8c071175505ae0388b7882d301c4341416580e21c7a0acc0710d0d05560388eb4828b224c06981e5044227c2086c39d1c5903ae0a781150872323c39340dd88860efc2404095898a00b2042c055090900ce52b8145160a04340a28b050b1200cc0a28b0501d6274417d80dc80672bf40758145160a0c3c0188981010a0a2404a8ab109922b6c1db8df51ebe00ca075c0eb160a0516042865281d703ac5588095021b163c57d40eb81d6131406e40eb81ba16242c08adb15fa0edc42c808513a204340a240dd921a2bda042c08515f607cc55e4085810a21642538ada810b037404289d081bb07cc58282fb15ee127c56d4085858203740188981092a162404a8afd15623e6c1bf808481bb28945824095812a2c147c08ada812b164404a8031130102565818a57071615540db81bd122203ac06e8a831f52025458040eb956e22c206ec95f04d2179a001c031000502fe601855280f70334017407180e2193c31c87ca80f316b41f484390b4d01de0e9808880e32f3c3ae87eb00e201e43c8876700ee164411c87e680f301ec06e807880f702fc070822100f5037605f80e100f63c340b2407b80f61f745e387e480f31f4c03c807b09ce306c3c540bf97ca1e9a038c0bf032a02fc3f5806f01d60564038874b0bf101c60ac80dd005a01bc26584950cf605a4777807102a905a603c807717de1d320acced10f4901c6316875f1ba201c460f874480e3035c038415580f201dc5f7875281d702fc3f5802d09961314037807900ee1dbc075874081bb00b403784c5099601e403b80dd0ede1d040ca80eb8a021d5a06ec02d00de132c06e80eb032a)) (q (ReplayFast.packedGroup 6 0x24611f80398196024401c826104b6097408282d1152200ca082c29d02ea11641048259092e1f5a065c03904b6088411d826107ba286c12e40918442058401c826104760c54164825c807300e40e6867d0122054c0d4825b1e7e0972048c091007200c40e685bb03060d7c0c88359025a0c8407182a7019604120d4c219035202ac166833086d301142f143658b060d8611d8339852a0114767429d853a08842c68561008a3b3c11d433182c20b5205ec0bd145508fe331823d8b76040204dc197012f08fc19c8195047a025c14b833101360f6c0f04331847e0ce41b0423f8672059a11ec097067200c411f833106ca091c04d823c86cb0cc40f2433791ee165a04bc3390cf60da404b833706c90d86198836086d30ce40188369016d0dae2c3830286d30cc41ad436580620cc405b836183ca097a1adcf7703c10d5e63b8d3d05de34e21aac103055908f67bb823c86a337c40e18df8867314a40164331832a0ce4198835100621fd21a9c0b701b2090a1a8c4cb00590d360ba8349980e02da1a2cfa702e90ce604a8331832a00c405b819706620a5a199c0b70663034c121432b8cbe142c390431f82a60b4218ec20909010c5e15a821d0b790c5612d84f904b90ac601882b104e309c46038272861b09c42c6830b812605d2183c09308190c1610481fa86073e6c14a402f87a600ba180c3d5005d0bfe1d8802e85f70ebc01742f7876600ba177c3cf005d01a6034802e85db0f4401742e9870200ba173c3cb005d0b96253802e85c30edc01742df893e00ba16dc4d908d50b5e26c83fe82db13640b6403389e200ca16ac4f300650b4627a8032859b0f9c01942bf87de00ca141c3f500650a06282803282c7058c019416182c200ca0d9c6610065020600c808080e30e640d9405b80b601c2126ccd703c1035606680d51f460a5a10ac8e7052d059e01880b6829334ac24784891a51051e6e58d6109be373a09ec02f140203d45148747103904de5d9802e826b166c0ba412988fe12140a381490429040e1458289049901d6018800a80df3e9c11d405d9eaa05d202bc0570cc604d202bcf19009301242268049006a16342da82830746015c140814504261b3202bc45d009319e42da804900ba03da024c06f009200d402b84d70cf216d43fa8103172203da024c5b50cf200d418484bb099a305c07b403582521e1403780490d1e068c0cb8297006a0d4c03a87a908660f0c4114049809219e42da813701ed012609482810612066a01ec25b0b1a08ec0ba800b009214cc017803d093e1452024c4f71d4a059a01ecfa104d5002e2c6823b02ea012433185b502ce142400582bf011e22b409e82cd0046009c0d5803c859b38b423f84950a26096a15fc6630b6a108c09e85668573097c159c07b016d0ac67d0802e81bb131c10e80dc838b16ec0e28f2b00790a8e2c181748543301c0ba429d8b060a520bac17516490a5e0ba886a80a305d4028408382ea020a14ac17516510a4e0ba8300852305d438d428f82ea2312078c17501e10a0e0ba829284ff05d43f4427b82ea130213cc17512e909d60ba89b484e705d4478427182ea2562135c17514f9099e0ba8a3484c705d4597426182ea2a6212fc175142d09760ba8af484b705d458a425982ea2b5212bc17511c509460ba8a12849b05d44cf424782ea222a121c175119108fe0ba887a847b05d4442401f82ea007c4aa8b24847705d459642398b6200ba11bc289055a08be0668f1100661ecc68c422b82ea24a205bc1751335027e05b809e845316ec048895f04fe038a104c4610065026e178809a8403330c019412980ba04a20ffc1ff12bd053621184330c6a053409e845483ff16ec09f8663043a0c5c065814d027a04ca065c395019507ee27780328137065c04d41558d7e00ca053c26b069101760c881fb0cce09f4124808b1c8207ec333827d1e720924045895f04661b1c2cb86c100ba0934330865f068e0d4c28380750d5e0ff40538f1d17c205520fdc20d0b2e198432f835300ea347c13e80750cc2199c32f8663032a04b434888af0152258c1fe834d02650556212815483ef126401740cb873a032a0d3c29f0cc6069c4a641f39bde37ac26f8d688037006c6b941e780360bba0eec01b0f8d075e00d87f8802b006c00a41d580363c2a0e9c01b0479073e00d88f4839b006c73c41c980361b620d1c01b1b35063e00d8e32830f006c16d417180362a7a0a6c01b0e6d051600d8e46827f006c7d6413d803617d209dc01b173504d600d8b66822f006c3e741018036393207bc01b0cdd032600d862a818b0c1401740bb8eca115a056c4b9005d02760fa8647053e0802049c389005d01ee03d81e4803b3ddc1f5801c810b0e2c01740618b560a3a020c01b1ca100de267802c804314ec0eb853d0a7e0e84056401b808200bc04980370042006c3178631183a2fc41288061181e0f2c60680bb041a0e8c2f08bc908061b9c04e40618042006c5f880c5012618543168631086a08341028bc9000e2a3425d8561032e210c5b88139032602ac03082f71e0a086404240c58276024a05dc0370175024e010821301260084109814d182902ee010860d0c5a08140c34037806e01061098020806f00dc21c8f86806f10e401085ed00362fc4317862d005e114410681450b262f2460782050ac2001c4218bbd16e2) (ReplayFast.packedGroup 6 0xe14066807f198e398a03fc089047500e61eb801d002e00d400a8221047600c405b8663007201fc16683150106398c044cbc702e9020e00e81b7035606bc71680831546310407284d4810708ec00e81750a66232c271407f803a0264286815502c6071201cc5bb073a023c0a68433049202641048972802b00d4110823b006200d405b800304ba096c1308067002a0c541644015803a08bc00a40358062005c00e803502ea00e412d80b704ba08ac16f88bd047603042898315009100e601a8175002200e203ac17500730984115824300fe0c1a001c0170c8e000c01c831880c30b7c28940038042000c22b40358b06005a001c0170b06000a007ccb31bda070c6fa400385e2003c00184d507e6305a007c01703ea0bc40148035006209f405b8175001e06dc4d181c706462d9412f40358182086c055402982ea08ac01883488043161c00bc01d002e00d411580210b1a005a010c03102ea0a5443680b6802f026c00b845709aa00a200bc309013600840308593003a0e6c4858f57041a005a030c09b08ad00a603a801c804300a42d5802080530074014865f1a8d0126286804880530074014809b00c2135403ac1b10b250186014801d00c2164a024c2bf060900a60148049032e00a422b4049812e115a014c58d02ea0a54298801d006a0ac2010c5a90b25005615781b70029007600e809b04b60964568851a803b00a4024811100ea00840148049051e079400e825080af015c0ba408195a20214321404984ce008412c804902ce090c3c7825e80ef09bc1a7404980520074032402180420124133802904b20984032800b04be00c405b8889052e01dc11d81e7032619f203bcaab02ea160c07d4049809201d6010826700cb38a4115401f809205d400f8057837a08aa00fcf29003d012601882b3003f007c12f40218052098a00fc01f004100a6024802904b2096c2c68ad10c8605d2014c259009200c402b802904f1015e0248057156e079412180d703260a5a02bc58d02ea0124032812d00ea015c12b40758b1a05d433b81e700dd015e2c6805680cb01240188ab7017e091c0de800b0105015e7f28174809309642c6808502e900ce170802e802300cc0088000808b02040c3403f9bee35ac26f8df2807b3d8c57640398f5e0bd402480e7008a08ec03b8134802b00c411080b700160224005804904c608ec0088243068e08cc0f0806707b60a5c00a803902ea14e41bf85e30bce3d947bb82ab0b8614d412c80cd060208243ed4039801608ec299827d043a153c1bf8093010a098412c80f304121e7c094806501863a0200ac04906c1002e00e800b002a00fc0ba8221047614cc12d80dd0412167c1eb8f8d03f5002e008800b02a600e401e824304b205cc06a8090807b0074331803d0392088403a403d8016054c110823b130e098201cc031002202dc04e8221003a198c347803c8017088411d801d00ae00fc0ba86630d023f0405b80e90d1e002c01c40e9803a004402b8681016e0c84143809105590276048835a803b088404e805101ba08ec0f0803104ba0044121803f02ea02dc1ed8297003a08dc12d409d807e05d4133823b0b360114599809c81bb00c401f8175002202dc12c8091010a25ea01fc167007e11b42c680dc807f0044121858d044208ec074825904c60b0406c8f65194e2adc068828d0c0e180c0db803f06fe14e4133827f052a01142cc856d0b8a0d9c0c440e9855203a412c40dd84b200c405b822104c608ec15480dd034e03ee4f7829481bb03a400880b704b20d6c19982970cc630e406e867c81d3004405b824d048502461a9825880cf0a240f04017852a053c02281fd06a2005a029c0fb03b500ce09685ab0043198c02981450066008412c806702a60412029c053023e099c714826280a71634096402983ee39f2010c011025a163404881b700a600842af83a101d20574014836481d304b40088091036e33fc010855f0b1a058402983a1175a00c43318a5506422efc0748f4903ba089414b8e6900521cf432382d905a60a540a7829106ae04ac00b4161825a02440db8053002200842af83a1175a33fc331816114aa0c8407480290002051474f4161802204b404881b700a600842af83a102ba00a411d858d0b060ce2010c62700410246018866302c20514033815300660c543048989012209e20b0c12d0b1a047c1338e2304c504ee0de816681930b6c064412d80620d3408f4029844e00a200fc66b002216b400f411f802208aa082c3151de500ce0b0803280cf019c008866301ee10cc4ab834700022584113803302de0c4c1ac819102760d74190811f0c4e169c2e9844503f20c5469f8dc31bca35bc18880b9049e0cba033c961015500ce33180f700ce04140198629187a0c82019c52500650416331814502e2004414080330c520c84191822b04c63ba41334067802200044b080ab05060cc4168844500cd02460a98f3f02c100e62998bc707ba09d4539826a802300e40088161053a05d4110823b0a6608fc04840cb8c16117c12e40118072198c11e829d002205d4110823b0a6602467ae826080230a740ba801106620f5c1108bc70475004601c819501220a04008833d03720b42048c321043218a405582810065004601c81950122198c0e9822105022ae40088787067a0dec055892d04ca1874131857d06d1))) (q (q (ReplayFast.packedGroup 6 0x10d400a80a9004e0064627807908ae02540c9809b1c8202240108029062e000a03ccc4f086e10cc21a80a9004e0064223890f00f2000404780b7012200b40f787a0816f005409180a9189e243c00c80790002023c0188c4f121e01e4000802903c62b8c28d847318ba1d84568870e80f3183c03c4085816e02140604029805204f2070c02901e9000e0e8800281bb09dc00140d9835a000a06ac02903d5034e014832481a300a450040cf8052067a065c0290509031e014810e81871cfc00140c18052207205fc029141d02ee01484ec816f00a451440ad80522e4a055c02912b9029e014892c813b05e4001409b9f56000a04cc0291cb9025e32c8002812b19cc00140938caa000a048c6450005023e0148340811700a419f408980520d0a043c65b0005020e32e8002810300a4517407f805228c203ec4c5000501ee187800280a7014c43f407780a61fba03ac2b5018d01c601481a080cb027c042831a807302a421b803880c3000c2c88031131200fc5858bed00ca01d41bf803f16162c4c4c48fe5122e06dc030808b0bce09a4638807080c301d41bf803f161626247f2891700c2282411080719f4e2c42030c00300e2019403a803f13122c2c03b8ab31c5a31ec1bf802910ba01845718a2d059e0c044ea808701f901de1bf8555036e06f448b81ff00f6282203ac029162628b403a8e29122d01d6001803f161601942c48b0d123208a422b4071807e2aec5858085000616247cd8b0c80cb262445a806500a6036460981f715c501964c4806500df00a40ce40679c8a2c1a032c0030b122c342c78003162613245858f9b10da0dfc48b847f090e27bc2318e81043e2c42030c06110a20b7c42e406185ca02b4571405d8052066202bc029127d01561ef800280a72aa401b8239157500de01b8aa9000600c44b589c300a6163c1878ac50b122b2c170889d11fe015409b8a7880ab000c014867300822a3419f82bc80a72114172812e806f000c01b82f90a5206b201bcabb04722aa2016c2f9000500a60018029013600dc55d87b3005900de001802d0136125401f80531cfa021401b8b0a80a7026c571808115d500de0148037006200fc1f68eb715d5007600e82d480a302147cd4037800606540c88029006d012e04284788093333c66584df191900fe2c780028053000c0168029099202540cd40399dda0c1201aca2b046100be0e680ba8053000c33a802d0cb61644014809508ae11540eb818f015208b200ec01d03e500a60018029005a13243108337090900a6001802d099200a42fc865b0482165a014c003012a17cc07f4021804200a465d82ed1c1100a617381c3197d00867028cb905de380a00fccab1bc60bbc1768ddf1c8a377200ec231038600fa00bc54f1f36181401e84e4802b162400140118b22000a005c003012a0662001c01704b600c400880150006002c121825f016e0074024893b0411004600b801500220a74070826104be096c00e8011002a014c05b829d1eb2079408c80cd03960dfc62c840d00fa14ac79140178472097200ac04b00721634008c015003e005c18a801102ea153c12e825b05be124200ac0150041005e0188029002a05d41388093002e1552014c01f002a05d400e8261012604dc7d38407052a08ec1eb85af0069007e014801d003e00bc00a832300a2081c3474051803a007c017865f0d1d00be00f81a3045608ec0b3801502ea0984049858a8053007c2c3801f006200a400a830d060605d2014cb6504be00c405b82a10006002c00a801f02ea09cc049836a803f000c00f800b0072012a00fc031016e007c0c98297002a00440ba825d04c20b94049802e803f00540258175003a090c068827f04c2097c13180931e520d2c02480a700ee06ec0df832904120f64203401584ba005411c825a802b059c00f80150052000c00582431276097a00fc029003a00c405b8003002a002c104825f0092090a00ac01f02cd004600a812d02ce00a400882a90571004614985870006014400a802902ea19f40f3823b04ba098412d8f7d0021014600e80150326015402b829302ea12141bf825d05f60bdc078800304ce0a5c0b3805100be161c1318f29037606fc0f280cf02b21c941a58fa70bc60c9c2e6405780a22ab40b340558052188411e801d005200540ba826100aa024c0374051802a04b412f404b8006099a024c01d05160ab406680d3042900e6032826280430c2c1304017845604ec0ba401580520054001834b04cd0056001805f006202dc00a826704ba0a4c12182f705f6161c193832902ea098c5f681bb037e01dc0688176802b000c005825e8023007410488ad10e1000e04d825d00060c54030825a8007004400180170062007400a8039004208ec05b810300920dfc1cd83448093007410080cd055e06dc7318056807300e400a80170b0601d201cc003003a08240088031016e0d540c88c5e806b0c14510850c802b005c151801504c2024c206855500fa3e9c0db864b0475005600b801d002a00860608048802b00c405b8011003a082411d85330b3e097c1eb831f13d900460018021002e00c400e8035016e005411080390022394c18240118476007402880111cc605d429980670195004611d8011036e06ac02e801d0096077c14c8f5709aa01c47404039803a005c01a8015044200c405b83d70072) (ReplayFast.packedGroup 6 0x1346434029977201241dd85db005231d400b814719520b1c4834029815e1acc0b287090d3e1aac64b80071e6d009e6528c93197a327c62b8e8718fd002600e80250012137c6a98dd91b7233dc7078027015e0b0a004cd5f1aee35946ad800919bd00966cb8d551bb6384467c8e871b75007602d8e1c80330bbc00c80291b6633cc6a68e07004a364200cc2ef003233746ac8d1b046a0072014c4df1aa236546db8cf51c16009605c812b058e0282011c20f0001007e1018000803b04ac2eb401999120bbc6b1401784aa07c40f689b2801f01ec000400d805a0002003cc91091a030c639400580ae38a44684003806e228a000c00300c21ecc00040038a52000601f8019002200d400080d9002a026c33580a9000600140038c4f02b6033c33280911caa10e4219800d001e005c14f8221022e152c0644017807e006400080910022026c3358665006a036406780a9000600140038e55087210cc006800f083a056c038808f02da060c098892b11b23b1a007c1fb0662189431485a70089003600880350002036404d866b015210cc21c8e55019e003419881b4801b00d4054801100020364001803f0032005404d866b000a001c018841d08720dfc0678665001a054c00b80350152000406c8003019e00c40088015007e006404d8665000a19ac0038439083a00340a98b0b1e7e2baa006c37f012222040c183a9030e033428c8287053e041c1568f1105fa25b2003c0cf02663954219843501c602347d8801c800b000406c801108ad000e0488205015601e2000c035015200540088115000a0dfc01a8003019e035400c803f002a0044219843508ae243c00680650002001c04282e71c19003622b8433121e16b42d385190576038c2a48cc8800f019400080851c2500160018019000a02dc0308ad1155100166f6803501aa378c0548015007e006462781f9000e094c0ad800300e2049472281231bea34f449780e10316003418986ef0669000e01a80d5003202a401f8015002200c404a80830c2e003c02e8121000607e4002801f1bda263c1d18241031e032c08e401f80320292002c00f0032029401a80a9002a0064007805d000607e40038121012a020c30e80d5007e10946f18d3d125e0214129818b064200f40be8d0d19d201646598211041a0012007c03501aa006401f80310326007c0078151004608341028007004a378c6868d3d1b0624bc0c2805305d2046a012c03505ce10d4039400f8326006401f80150272048c01280df0132003a011c01f0326049401a80d5003205441068205000e008c6f68d371afe377416381a503d207dc0294023806a006401f84470745007e018803f0032007c73480950106187430d803501aa00540088193004a008472a8433005207ec05e80a6803f056c4c781931655006601a80110032026c06c866b00e2033c0238bf3013a189421c843308ae169c673841d1e46275c0004019804600d400a80d50d12006400f80e10076011c02a80390ed9011e03880ef019d00e601a86890076035401f80550c3a00f406f80ef014e28ac01c403d818e0c8201dc48102a2186c02a8070803300d406a803f1cd2084410680470902121c559861b00aa033c00c895f0f7a3c8a011c05f002a019c01a803f00223954219803900460b0406a86891bee37cc6ef8d3909b60b1424582cb15da3acc5754023806a00e421984390022395402f801500ce37dc6fc8df309be35ac03180d900e2033c22b8023007a04245f9809d021a2bcc113803a80c71a241d68d3880bf00540338df480b7049c26f8d7480771704578403580ea00fc00a80110062115472a845103260f1c02f809900e60bbc01d8151013e037c6478b2b006a0c1201dc073007e017c04c80dd0c32186c0c980111caa049400a820d0282084410280070076037c20d8c8f083a03ac0fd80631456092c15b805b19d6370c3a788431b09016e244842d15da15a46878dc51a8233b405a80af02d500ee1738d091afe34dc6f780b5034a00ec245818d00b60bfc5764073807e017c04c80dd0c36064c28880111caa049469c8df70916063406d820d00e605041028d810676342c00381a5007602d44a4805b0d8a0d8c38c83a904f611bc6f440db9bee00fc008803102a232bc1768de901be323c5958df3060a137c5158d6a8133064c04c80c301be027c65782ed1bd1027e17382ef1959017e0c980111caa00fc6fe8df501b6017c04c80c301be003a02fc05f002a34f40c6848f15da0bfc04f40db802239546fe803f006239a400780df191e2cac6fd830509be28ac6b6409f9a7a04940a88d0d041a081405a88411b06001c35e81a5007605a203cc2e305ba0a7c04740758022115422880950106186c30b807508fe106c0804075802a0f1c008845108aa025403a8079013e00c405282ea813f00fc00a8011027e07540e7841b013e37c46fc82e71bfd01e60e7814e80eb004422a80d90242395400a83c700ea081478680da80eb022c01f8015006201d44c7807881b70364045803f002a090401481e315da2494003407591c202ec00f402781b63882012c0d9006201741e28025107603b200cc027003201d205bc1f705be2aea011c4f900c1000e0118011002a00fc05b8027078a000c2048015007e025404d8c4f0032022c0148157004102de01f800308a901e601480208007)) (q (ReplayFast.packedGroup 5 0x54002800300010016007800700062c74002886480030004565400581ae0a940254003800a00a4011800700060004003803f158a327400440038002003402880030a362aea001c001000622744e14005800e00141528051001300fc0078862800b000401f8ac510da000401f8ac50052008c0078003002612ac002895f042d000e000800311fe257c0628f9a800f0004007803f101e26444b582a505e5001603b8001801e00140378001000a00d40174005800a0064008803f000200d4003847f0012339407c8227043a088c4744009801e002a003c019002a019c0048005801e01c4000801b006a33940b780190902118c2328629090e0c7400a8067001e00344dc8029003e008c008803f006e0014036841b08a2070405383a7084a03540be802b10a200ec00b8007049e02c403581810d2a13f40c58f15004a010c3558d22800f2ee408980070086122c62840078bb6005c0038235015e1ca4355869f02ca0cb44094005800200d467280050032121c008841b1caa0064243837f002a008453f801d1525008600c848706fe0c7400a8067001e00344dc8023002200fc0008a89004208840138b23124e22744f340278032009c7cd891d1c520202013caed124201fc136801680432bc4593801d85ca00ca002c019006a12043148001001a029c0a98459063a00c400280410442265c718895a800b004401880051331006e007805c800f001c64a4001801a0004288800f00e1000600a800101a601f403380e1017e1a24068801b1cd2009c00480bb003e00a401f82e5007201a40608d4f1c2e364c6da82c702160ba40bf401b8002034c291801500fa019c07080d1063a121c240804f02be0074172800f01750006045801b005a0054236807d0d12019c2918021063a121c240804f02be011400081d9007901167078e1109be35c201ec27b0e2a1aec01e82ef1c16350c4a48d10807b330463c894918cd008600a806700120082016cae30037022c00c802d007a11fc24386210c52006c010403d803200f40458b6b001e26e45cf81e2807b022c01d40219cd2008201dc07d002a148c344806703c50006000824080730b841728ccc8003052c00040378426000201ac097000100b604980008053082c00040278286000200cc08700010026734800907360e6400c865f03660b5c05940198012000404b855901ed002600080091cd211ec0a1840f083602b406382d10e42025c07b4009800239a4018847b0262050c00a8a05174e1ddc14d816f02f60b44051832b00e20404011820b0be6091422881c1084a007c000802d0112002400c80270e1a2ee402485110bb600a464c81491942) (ReplayFast.packedGroup 0 0x31007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27631 : (runProg 6 (evenMask 217) (s27631,get4 s27631 0) p27631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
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
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h79 h80 h84 h85 h94 h100 h104 h107 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u21 := (R u85 Z1023 85)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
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
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s27631 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4783 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1004 84),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1923 u69 69),Z6520,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u57 Z2940 57),(R Z7767 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z268,(R Z4957 u107 107),Z268,Z268⟩,⟨Z1223,Z5730,Z1223,Z1223⟩,⟨(R Z2185 u110 110),Z6760,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3318⟩,⟨⟨Z488,(R Z5277 u107 107),Z488,Z488⟩,⟨Z1433,(R (R Z5834 u63 63) u127 127),Z1433,Z1433⟩,⟨(R Z2425 u63 63),(R Z7097 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3644⟩,⟨⟨(R u80 Z689 80),(R (R Z5396 u63 63) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1715,Z6108,Z1715,Z1715⟩,⟨(R u116 Z2694 116),(R Z7524 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4839 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1058 85),Z5609,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1969,Z6572,Z1969,Z1969⟩,⟨(R u121 Z2959 121),Z7837,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z314 7),Z5019,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1276 121),(R Z5756 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,Z6815,Z2248,Z2248⟩,Z3373⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R (R Z5306 u63 63) u127 127),(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨(R Z1496 u94 94),(R (R Z5859 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u104 Z2488 104),Z7211,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3757⟩,⟨⟨(R u80 (R (R Z809 u72 72) u79 79) 80),(R Z5431 u100 100),(R u80 (R (R Z809 u72 72) u79 79) 80),(R u80 (R (R Z809 u72 72) u79 79) 80)⟩,⟨Z1758,Z6200,Z1758,Z1758⟩,⟨Z2748,(R Z7590 u28 28),Z2748,Z2748⟩,(R Z4518 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1108 85),(R Z5669 u100 100),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u71 Z2021 71),Z6652,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z422 65),Z5052,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z5776,Z1341,Z1341⟩,⟨Z2265,Z6853,Z2265,Z2265⟩,Z3427⟩,⟨⟨(R u80 Z583 80),(R Z5353 u100 100),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R (R Z1603 u79 79) u127 127),Z5978,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u121 Z2544 121),(R Z7256 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4011⟩,⟨⟨(R Z885 u20 20),Z5471,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6280,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2826,(R Z7693 u28 28),Z2826,Z2826⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4891,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5694 u100 100),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u121 Z2115 121),Z6735,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z467,(R (R Z5221 u63 63) u127 127),Z467,Z467⟩,⟨Z1390,(R Z5800 u107 107),Z1390,Z1390⟩,⟨Z2313,(R Z6961 u28 28),Z2313,Z2313⟩,Z3505⟩,⟨⟨Z635,Z5375,Z635,Z635⟩,⟨(R Z1654 u94 94),Z6018,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2613,Z7344,Z2613,Z2613⟩,(R Z4218 u107 107)⟩,⟨⟨Z910,(R (R Z5502 u63 63) u127 127),Z910,Z910⟩,⟨Z1893,Z6420,Z1893,Z1893⟩,⟨Z2878,(R Z7735 u28 28),Z2878,Z2878⟩,(R (R Z4707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4791,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1010 84),(R (R Z5571 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6534 u28 28),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2947 57),Z7778,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z272,Z4969,Z272,Z272⟩,⟨(R u57 Z1239 57),Z5739,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,Z6768,Z2194,Z2194⟩,Z3322⟩,⟨⟨Z492,(R (R (R Z5284 u63 63) u107 107) u127 127),Z492,Z492⟩,⟨(R u84 Z1437 84),Z5841,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z7129 u28 28),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,Z3651⟩,⟨⟨(R u7 Z720 7),(R (R Z5402 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,Z6136,Z1724,Z1724⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7531,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z4391⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4843 u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u7 Z1992 7),Z6588,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z332 71),(R Z5025 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1288,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1288,Z1288⟩,⟨Z2252,Z6838,Z2252,Z2252⟩,Z3382⟩,⟨⟨Z550,(R (R Z5312 u63 63) u127 127),Z550,Z550⟩,⟨Z1556,(R (R Z5868 u63 63) u127 127),Z1556,Z1556⟩,⟨(R u104 (R u80 Z2498 80) 104),Z7223,(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,Z3824⟩,⟨⟨(R u1 Z827 1),(R Z5447 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1762 u100 100),Z6212,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2800 126),(R Z7596 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4869 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1128 u94 94),(R (R Z5673 u100 100) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z2059 104),Z6690,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u65 Z430 65),(R (R Z5056 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1359,Z5781,Z1359,Z1359⟩,⟨Z2284,Z6860,Z2284,Z2284⟩,Z3443⟩,⟨⟨Z588,(R Z5359 u100 100),Z588,Z588⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5990 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2551 121),Z7265,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4038⟩,⟨⟨(R u84 Z894 84),(R Z5479 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1817 u107 107),(R Z6362 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2848,Z7698,Z2848,Z2848⟩,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨Z156,(R (R Z4900 u63 63) u127 127),Z156,Z156⟩,⟨Z1182,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6740,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3200 126)⟩,⟨⟨Z473,(R Z5254 u100 100),Z473,Z473⟩,⟨Z1421,(R Z5805 u107 107),Z1421,Z1421⟩,⟨Z2332,(R Z6997 u28 28),Z2332,Z2332⟩,Z3547⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5380,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u1 Z1672 1),Z6040,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R Z7354 u28 28),Z2632,Z2632⟩,(R Z4266 u100 100)⟩,⟨⟨(R Z938 u20 20),(R (R Z5508 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1900,Z6434,Z1900,Z1900⟩,⟨(R u116 Z2905 116),(R Z7741 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R (R Z4729 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4811,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5583 u63 63) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u104 Z1953 104),(R Z6546 u28 28),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2951 121),Z7791,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z293,(R Z5000 u100 100),Z293,Z293⟩,⟨(R u57 Z1248 57),Z5745,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u171 171),Z6799,(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3326⟩,⟨⟨Z515,(R (R Z5291 u63 63) u127 127),Z515,Z515⟩,⟨Z1443,(R (R Z5849 u63 63) u127 127),Z1443,Z1443⟩,⟨Z2454,Z7138,Z2454,Z2454⟩,Z3666⟩,⟨⟨(R u80 Z796 80),(R (R Z5407 u63 63) u127 127),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1734,Z6156,Z1734,Z1734⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7546,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4847 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z5646 u63 63) u127 127),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u7 Z1997 7),Z6614,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z340 7),(R (R Z5035 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5767 u63 63) u127 127),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2256,(R Z6842 u28 28),Z2256,Z2256⟩,Z3388⟩,⟨⟨(R u80 Z573 80),Z5321,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R Z1577 u63 63),Z5954,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u57 Z2509 57),Z7244,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1768,Z6240,Z1768,Z1768⟩,⟨(R u126 Z2809 126),Z7608,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4574⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4875 u63 63) u107 107) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),(R (R Z5678 u100 100) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R (R Z2079 u72 72) u100 100) 104),Z6714,(R u104 (R (R Z2079 u72 72) u100 100) 104),(R u104 (R (R Z2079 u72 72) u100 100) 104)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z446,(R (R Z5207 u63 63) u127 127),Z446,Z446⟩,⟨Z1373,Z5786,Z1373,Z1373⟩,⟨(R Z2291 u107 107),Z6870,(R Z2291 u107 107),(R Z2291 u107 107)⟩,Z3449⟩,⟨⟨Z596,Z5363,Z596,Z596⟩,⟨Z1637,Z5998,Z1637,Z1637⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7275,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z4059⟩,⟨⟨(R u84 Z902 84),(R (R Z5487 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1833,Z6386,Z1833,Z1833⟩,⟨Z2855,Z7705,Z2855,Z2855⟩,(R (R Z4646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4936 u63 63) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1203 u20 20),(R (R (R Z5707 u63 63) u100 100) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6748,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u126 Z3301 126)⟩,⟨⟨Z480,Z5266,Z480,Z480⟩,⟨(R u84 Z1425 84),(R (R (R Z5813 u63 63) u107 107) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2344 u110 110),Z7012,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3610⟩,⟨⟨Z657,(R Z5386 u107 107),Z657,Z657⟩,⟨(R u65 Z1695 65),(R Z6062 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2642 116),Z7366,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4278 u107 107)⟩,⟨⟨(R u84 Z948 84),(R (R (R Z5531 u63 63) u100 100) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1908,(R Z6494 u28 28),Z1908,Z1908⟩,⟨(R u104 Z2914 104),(R Z7747 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R Z4742 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4825 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1051 85),(R (R Z5589 u100 100) u107 107),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1960,(R Z6558 u28 28),Z1960,Z1960⟩,⟨(R u121 Z2955 121),Z7800,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5011 u63 63) u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 Z1268 121),(R (R Z5752 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2244,Z6807,Z2244,Z2244⟩,Z3355⟩,⟨⟨Z522,Z5299,Z522,Z522⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5854,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2479 u16 16) u40 40) u64 64) u176 176),Z7179,(R (R (R (R Z2479 u16 16) u40 40) u64 64) u176 176),(R (R (R (R Z2479 u16 16) u40 40) u64 64) u176 176)⟩,Z3732⟩,⟨⟨(R u80 (R (R Z805 u72 72) u79 79) 80),(R (R Z5416 u63 63) u127 127),(R u80 (R (R Z805 u72 72) u79 79) 80),(R u80 (R (R Z805 u72 72) u79 79) 80)⟩,⟨Z1746,Z6184,Z1746,Z1746⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7578 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4859 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R (R Z5662 u63 63) u100 100) u127 127),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6632,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u1 Z398 1),Z5045,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1337 u94 94),Z5772,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2260,Z6848,Z2260,Z2260⟩,Z3418⟩,⟨⟨(R u80 Z577 80),Z5334,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1581,Z5962,Z1581,Z1581⟩,⟨(R u121 Z2535 121),(R Z7250 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3986⟩,⟨⟨Z869,(R Z5464 u107 107),Z869,Z869⟩,⟨Z1787,Z6260,Z1787,Z1787⟩,⟨(R u126 Z2816 126),Z7619,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4882 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5689 u100 100),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2083,Z6727,Z2083,Z2083⟩,(R u116 Z3115 116)⟩,⟨⟨Z459,Z5215,Z459,Z459⟩,⟨Z1385,(R Z5794 u107 107),Z1385,Z1385⟩,⟨Z2295,Z6913,Z2295,Z2295⟩,Z3498⟩,⟨⟨Z621,Z5371,Z621,Z621⟩,⟨(R u80 Z1642 80),Z6006,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u116 Z2598 116),Z7313,(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z4086 u107 107)⟩,⟨⟨(R u84 Z906 84),Z5495,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1873,(R Z6410 u28 28),Z1873,Z1873⟩,⟨(R Z2873 u127 127),Z7719,(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z4686⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4948,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1212,(R (R Z5716 u63 63) u127 127),Z1212,Z1212⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6755,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R u126 Z3305 126)⟩,⟨⟨Z484,Z5270,Z484,Z484⟩,⟨(R u84 Z1429 84),Z5824,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2402,Z7031,Z2402,Z2402⟩,Z3633⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),Z5390,(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1703 65),Z6076,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2647 116),(R Z7491 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4291⟩,⟨⟨Z969,Z5549,Z969,Z969⟩,⟨(R Z1919 u69 69),Z6506,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u116 Z2922 116),(R Z7753 u28 28),(R u116 Z2922 116),(R u116 Z2922 116)⟩,Z4774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4785,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5560,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1924,Z6524,Z1924,Z1924⟩,⟨(R u57 Z2941 57),Z7769,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z269,Z4960,Z269,Z269⟩,⟨(R u84 Z1226 84),(R (R Z5731 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2186,Z6761,Z2186,Z2186⟩,Z3319⟩,⟨⟨Z489,(R Z5281 u107 107),Z489,Z489⟩,⟨(R u84 Z1434 84),(R (R Z5836 u63 63) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2427 u63 63),Z7099,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3645⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5397,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1718,Z6120,Z1718,Z1718⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7527 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4840 u100 100) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1060 85),Z5611,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R Z1975 u110 110),Z6576,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z5020 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R Z5757 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2249,Z6830,Z2249,Z2249⟩,Z3375⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z5308,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1553,(R (R Z5861 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u104 (R u80 Z2489 80) 104),Z7212,(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,Z3818⟩,⟨⟨Z811,(R (R Z5442 u63 63) u127 127),Z811,Z811⟩,⟨(R Z1759 u100 100),Z6202,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u85 Z2749 85),(R Z7591 u28 28),(R u85 Z2749 85),(R u85 Z2749 85)⟩,(R Z4519 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R Z5670 u100 100),Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z6658,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z5053 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1352,Z5777,Z1352,Z1352⟩,⟨Z2266,Z6855,Z2266,Z2266⟩,Z3428⟩,⟨⟨(R u80 Z584 80),(R (R Z5354 u100 100) u107 107),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5980,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u121 Z2547 121),Z7258,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4014 u107 107)⟩,⟨⟨(R Z887 u20 20),(R (R Z5472 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1814 u100 100),Z6284,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2829,(R Z7694 u28 28),Z2829,Z2829⟩,(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4893 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5695 u100 100),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u121 Z2117 121),Z6737,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z469,Z5233,Z469,Z469⟩,⟨Z1391,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1391,Z1391⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6964,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3506⟩,⟨⟨Z644,Z5376,Z644,Z644⟩,⟨Z1659,Z6020,Z1659,Z1659⟩,⟨Z2626,Z7346,Z2626,Z2626⟩,Z4239⟩,⟨⟨Z915,Z5504,Z915,Z915⟩,⟨Z1894,Z6422,Z1894,Z1894⟩,⟨(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R Z7737 u28 28),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184)⟩,(R (R Z4718 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4792,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5575,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6536 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7779,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z290,Z4977,Z290,Z290⟩,⟨(R u57 Z1242 57),Z5741,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,(R Z6769 u28 28),Z2196,Z2196⟩,Z3323⟩,⟨⟨Z497,Z5285,Z497,Z497⟩,⟨(R u84 Z1438 84),(R (R Z5842 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z7130 u28 28),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3661⟩,⟨⟨(R u7 Z722 7),Z5403,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,Z6142,Z1726,Z1726⟩,⟨(R u116 Z2703 116),Z7532,(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,(R Z4844 u100 100),Z35,Z35⟩,⟨(R u85 (R Z1072 u69 69) 85),(R (R Z5631 u63 63) u127 127),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u7 Z1993 7),Z6592,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2964 121)⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79),(R (R (R Z5028 u63 63) u107 107) u127 127),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5762,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2253,(R Z6839 u28 28),Z2253,Z2253⟩,Z3384⟩,⟨⟨Z555,(R Z5315 u100 100),Z555,Z555⟩,⟨Z1558,(R (R Z5870 u63 63) u127 127),Z1558,Z1558⟩,⟨(R u80 Z2499 80),Z7224,(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3854⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R Z5448 u100 100),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R Z1764 u100 100),Z6218,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2803 126),Z7597,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4871 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,(R (R Z5674 u100 100) u107 107),Z1129,Z1129⟩,⟨(R u104 Z2064 104),Z6698,(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3071⟩,⟨⟨Z436,Z5202,Z436,Z436⟩,⟨Z1360,(R (R Z5782 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2287,Z6863,Z2287,Z2287⟩,Z3445⟩,⟨⟨(R u80 Z589 80),(R Z5360 u100 100),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5992 u28 28),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2556,Z7268,Z2556,Z2556⟩,Z4042⟩,⟨⟨Z897,(R (R (R Z5480 u63 63) u107 107) u127 127),Z897,Z897⟩,⟨Z1820,Z6370,Z1820,Z1820⟩,⟨(R Z2850 u63 63),Z7699,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4903 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1191,(R Z5703 u100 100),Z1191,Z1191⟩,⟨(R Z2131 u107 107),Z6741,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 Z3201 126)⟩,⟨⟨Z476,(R Z5256 u100 100),Z476,Z476⟩,⟨(R u84 Z1422 84),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2336,(R Z6998 u28 28),Z2336,Z2336⟩,Z3550⟩,⟨⟨(R Z650 u69 69),(R (R Z5381 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1689 65),Z6052,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z7355 u28 28),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,Z4271⟩,⟨⟨(R Z940 u20 20),(R Z5509 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1902,Z6436,Z1902,Z1902⟩,⟨(R u116 Z2909 116),(R Z7742 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩,(R (R Z4731 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4812 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5584,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u104 Z1954 104),(R Z6548 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2952 121),Z7793,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z5001 u63 63) u100 100) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u57 Z1251 57),(R (R Z5746 u63 63) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2212 u171 171),Z6800,(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3351⟩,⟨⟨Z517,Z5294,Z517,Z517⟩,⟨Z1447,(R (R Z5851 u63 63) u127 127),Z1447,Z1447⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z7141,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z3668⟩,⟨⟨(R u80 Z797 80),(R (R Z5411 u63 63) u127 127),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1737,Z6168,Z1737,Z1737⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7548,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4848 u63 63) u100 100) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,(R (R Z5649 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6618,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z387,Z5036,Z387,Z387⟩,⟨Z1317,Z5768,Z1317,Z1317⟩,⟨Z2257,(R Z6844 u28 28),Z2257,Z2257⟩,Z3390⟩,⟨⟨Z574,Z5323,Z574,Z574⟩,⟨(R Z1578 u63 63),Z5956,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u57 Z2512 57),Z7245,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3974⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R Z5455 u107 107),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1770,Z6244,Z1770,Z1770⟩,⟨(R u126 Z2812 126),Z7612,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4876,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R Z2080 u72 72) 104),Z6715,(R u104 (R Z2080 u72 72) 104),(R u104 (R Z2080 u72 72) 104)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z452,(R Z5210 u100 100),Z452,Z452⟩,⟨Z1374,(R (R Z5787 u63 63) u127 127),Z1374,Z1374⟩,⟨(R (R Z2292 u100 100) u107 107),Z6878,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z3488⟩,⟨⟨Z599,(R Z5364 u107 107),Z599,Z599⟩,⟨(R u80 Z1638 80),Z6000,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7279,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4079⟩,⟨⟨(R u84 Z903 84),Z5492,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1839 u40 40) u52 52) u164 164),Z6400,(R (R (R Z1839 u40 40) u52 52) u164 164),(R (R (R Z1839 u40 40) u52 52) u164 164)⟩,⟨Z2863,Z7708,Z2863,Z2863⟩,(R (R Z4647 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4941,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1205 u20 20),Z5713,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6750,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R u126 Z3302 126)⟩,⟨⟨Z481,(R (R Z5267 u63 63) u127 127),Z481,Z481⟩,⟨Z1426,(R (R (R Z5815 u63 63) u107 107) u127 127),Z1426,Z1426⟩,⟨(R Z2345 u110 110),Z7016,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3611⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R Z5387 u107 107),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1698 65),(R Z6064 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2644 116),Z7367,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z4283⟩,⟨⟨(R u84 Z950 84),(R Z5542 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1909,Z6500,Z1909,Z1909⟩,⟨(R u116 (R u104 Z2916 104) 116),(R Z7748 u28 28),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,Z4749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1053 85),(R Z5591 u100 100),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u104 Z1962 104),(R Z6560 u28 28),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2956 121),Z7812,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z298 u69 69),Z5013,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1270 121),(R Z5753 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,(R Z6808 u28 28),Z2245,Z2245⟩,Z3357⟩,⟨⟨(R Z540 u79 79),Z5301,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),Z5855,(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64) u176 176),Z7181,(R (R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64) u176 176),(R (R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64) u176 176)⟩,Z3752⟩,⟨⟨(R u80 (R (R Z806 u72 72) u79 79) 80),(R (R Z5417 u63 63) u127 127),(R u80 (R (R Z806 u72 72) u79 79) 80),(R u80 (R (R Z806 u72 72) u79 79) 80)⟩,⟨Z1755,Z6192,Z1755,Z1755⟩,⟨(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),Z7581,(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181)⟩,(R Z4498 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R Z5663 u100 100) u107 107),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2016 71),Z6638,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z5046 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,(R (R Z5773 u63 63) u127 127),Z1338,Z1338⟩,⟨Z2261,Z6849,Z2261,Z2261⟩,Z3422⟩,⟨⟨(R u80 Z578 80),Z5336,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1584,Z5964,Z1584,Z1584⟩,⟨(R u121 Z2538 121),(R Z7251 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3998⟩,⟨⟨Z873,Z5466,Z873,Z873⟩,⟨Z1788,Z6264,Z1788,Z1788⟩,⟨(R u126 Z2818 126),Z7627,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4887,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5691 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z6728,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u116 Z3117 116)⟩,⟨⟨Z461,Z5218,Z461,Z461⟩,⟨Z1386,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1386,Z1386⟩,⟨Z2306,Z6914,Z2306,Z2306⟩,Z3500⟩,⟨⟨Z625,(R (R Z5372 u63 63) u127 127),Z625,Z625⟩,⟨(R u80 Z1649 80),Z6008,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2599 116),Z7316,(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨Z907,Z5496,Z907,Z907⟩,⟨Z1876,(R Z6412 u28 28),Z1876,Z1876⟩,⟨(R Z2875 u127 127),Z7727,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R (R Z4690 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4950,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1213 84),(R Z5722 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2171,Z6756,Z2171,Z2171⟩,(R u126 Z3306 126)⟩,⟨⟨Z485,Z5273,Z485,Z485⟩,⟨Z1430,(R (R Z5827 u63 63) u127 127),Z1430,Z1430⟩,⟨Z2405,(R Z7043 u28 28),Z2405,Z2405⟩,Z3639⟩,⟨⟨(R u80 Z679 80),Z5391,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1704 65),Z6080,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2649 116),Z7494,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4299⟩,⟨⟨(R u84 Z997 84),(R (R Z5550 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1920 u69 69),Z6508,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u116 (R u104 Z2923 104) 116),(R Z7755 u28 28),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩,(R Z4775 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4787 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5562,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1931,Z6530,Z1931,Z1931⟩,⟨(R u57 Z2945 57),Z7772,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z270,Z4964,Z270,Z270⟩,⟨(R Z1232 u72 72),Z5736,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R Z2187 u110 110),Z6763,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3320⟩,⟨⟨Z490,(R Z5282 u107 107),Z490,Z490⟩,⟨(R u84 Z1435 84),(R (R Z5837 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2429,Z7120,Z2429,Z2429⟩,Z3647⟩,⟨⟨(R u7 Z716 7),Z5399,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1720,Z6126,Z1720,Z1720⟩,⟨(R u116 Z2697 116),(R Z7528 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4841 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1064 85),(R (R Z5616 u63 63) u127 127),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1977,Z6580,Z1977,Z1977⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z328 71),(R Z5023 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1279 121),(R Z5758 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2250,Z6833,Z2250,Z2250⟩,Z3376⟩,⟨⟨Z546,(R (R Z5309 u63 63) u127 127),Z546,Z546⟩,⟨Z1554,(R (R Z5862 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u80 Z2490 80),(R Z7217 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3821⟩,⟨⟨(R u1 Z814 1),(R (R Z5445 u100 100) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u100 100),Z6206,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u85 Z2755 85),(R Z7593 u28 28),(R u85 Z2755 85),(R u85 Z2755 85)⟩,Z4539⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4867 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1118,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1118,Z1118⟩,⟨(R u71 Z2023 71),Z6664,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z427 65),Z5054,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1353,(R (R Z5778 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2280,Z6856,Z2280,Z2280⟩,Z3430⟩,⟨⟨(R u80 Z585 80),(R Z5356 u100 100),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5986,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u121 Z2548 121),Z7261,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4019⟩,⟨⟨(R u84 Z891 84),(R Z5474 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6292,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2832,(R Z7696 u28 28),Z2832,Z2832⟩,(R Z4610 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4897 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5696 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),(R Z6738 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3195 126)⟩,⟨⟨Z470,(R (R Z5249 u100 100) u107 107),Z470,Z470⟩,⟨Z1392,(R Z5803 u107 107),Z1392,Z1392⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6982 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3545⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5377,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u1 Z1663 1),Z6028,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2630,Z7349,Z2630,Z2630⟩,Z4246⟩,⟨⟨Z917,(R (R Z5505 u63 63) u127 127),Z917,Z917⟩,⟨Z1898,Z6424,Z1898,Z1898⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7738 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,(R (R Z4719 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4797,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5576 u63 63) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6538 u28 28),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2949 121),Z7781,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z291,(R (R Z4978 u63 63) u127 127),Z291,Z291⟩,⟨(R u57 Z1244 57),(R (R Z5742 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2198,Z6772,Z2198,Z2198⟩,Z3324⟩,⟨⟨Z503,Z5288,Z503,Z503⟩,⟨Z1439,(R (R Z5846 u63 63) u127 127),Z1439,Z1439⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),(R Z7133 u28 28),(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,Z3663⟩,⟨⟨(R u7 Z723 7),Z5404,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z6144,Z1729,Z1729⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7535,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4845 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R (R Z5637 u63 63) u127 127),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R u7 Z1995 7),Z6600,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z335 7),Z5030,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5764,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2254,(R Z6840 u28 28),Z2254,Z2254⟩,Z3385⟩,⟨⟨Z561,Z5317,Z561,Z561⟩,⟨Z1559,(R (R Z5871 u63 63) u127 127),Z1559,Z1559⟩,⟨(R u104 (R u80 Z2500 80) 104),(R Z7238 u28 28),(R u104 (R u80 Z2500 80) 104),(R u104 (R u80 Z2500 80) 104)⟩,Z3866⟩,⟨⟨(R u65 Z845 65),(R Z5449 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z6224,Z1765,Z1765⟩,⟨(R u126 Z2806 126),Z7601,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4559⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4872 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R (R Z5676 u100 100) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2070 104),Z6708,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z440,Z5204,Z440,Z440⟩,⟨Z1361,Z5784,Z1361,Z1361⟩,⟨(R (R Z2289 u100 100) u107 107),Z6865,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3446⟩,⟨⟨(R u80 Z590 80),(R Z5361 u100 100),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z5994,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨Z2560,Z7272,Z2560,Z2560⟩,Z4055⟩,⟨⟨Z899,Z5484,Z899,Z899⟩,⟨Z1822,Z6374,Z1822,Z1822⟩,⟨(R Z2851 u63 63),Z7701,(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4623⟩⟩,⟨⟨⟨Z163,Z4933,Z163,Z163⟩,⟨Z1197,(R (R (R Z5704 u63 63) u100 100) u127 127),Z1197,Z1197⟩,⟨Z2136,Z6744,Z2136,Z2136⟩,(R u126 Z3204 126)⟩,⟨⟨Z478,(R (R (R Z5257 u63 63) u100 100) u127 127),Z478,Z478⟩,⟨Z1423,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1423,Z1423⟩,⟨Z2339,(R Z7000 u28 28),Z2339,Z2339⟩,Z3606⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5384 u107 107),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u65 Z1692 65),Z6058,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z7358 u28 28),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,Z4274⟩,⟨⟨(R Z942 u20 20),Z5517,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1903,Z6440,Z1903,Z1903⟩,⟨(R u116 (R u104 Z2910 104) 116),(R Z7744 u28 28),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩,Z4737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4816,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1017 84),(R (R Z5585 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1956,(R Z6554 u28 28),Z1956,Z1956⟩,⟨(R u121 Z2953 121),Z7795,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z5002,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u57 Z1253 57),Z5748,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2242,Z6802,Z2242,Z2242⟩,Z3352⟩,⟨⟨Z518,Z5296,Z518,Z518⟩,⟨Z1459,(R (R Z5852 u63 63) u127 127),Z1459,Z1459⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z7154,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,Z3725⟩,⟨⟨(R u80 Z800 80),Z5413,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1743,Z6172,Z1743,Z1743⟩,⟨Z2719,Z7549,Z2719,Z2719⟩,(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4849,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,(R (R Z5652 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6620,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3018⟩,⟨⟨(R u1 Z389 1),(R (R Z5041 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,Z5770,Z1322,Z1322⟩,⟨Z2258,(R Z6845 u28 28),Z2258,Z2258⟩,Z3412⟩,⟨⟨Z575,(R (R Z5326 u63 63) u127 127),Z575,Z575⟩,⟨(R Z1579 u63 63),Z5958,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2515 57),(R Z7248 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3975⟩,⟨⟨(R u85 (R u65 Z856 65) 85),Z5462,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1771,Z6252,Z1771,Z1771⟩,⟨(R u126 Z2813 126),Z7614,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4590 u107 107)⟩⟩,⟨⟨⟨Z87,Z4877,Z87,Z87⟩,⟨(R u7 Z1148 7),(R Z5685 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R (R Z2081 u72 72) u100 100) 104),Z6724,(R u104 (R (R Z2081 u72 72) u100 100) 104),(R u104 (R (R Z2081 u72 72) u100 100) 104)⟩,(R u116 Z3106 116)⟩,⟨⟨Z453,(R Z5213 u107 107),Z453,Z453⟩,⟨Z1378,(R (R Z5788 u63 63) u127 127),Z1378,Z1378⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z6907 u28 28),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,Z3489⟩,⟨⟨Z609,Z5367,Z609,Z609⟩,⟨(R u80 Z1640 80),Z6002,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7287,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,Z4082⟩,⟨⟨(R u84 Z904 84),(R (R Z5493 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z1844 u40 40) u52 52) u164 164),Z6406,(R (R (R Z1844 u40 40) u52 52) u164 164),(R (R (R Z1844 u40 40) u52 52) u164 164)⟩,⟨Z2864,Z7714,Z2864,Z2864⟩,Z4654⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z4944,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1207 u20 20),Z5714,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2160 u58 58) u170 170),Z6753,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,(R u126 Z3303 126)⟩,⟨⟨Z482,(R Z5268 u107 107),Z482,Z482⟩,⟨Z1427,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1427,Z1427⟩,⟨(R Z2346 u110 110),Z7019,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3613⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R Z5388 u107 107),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1700 65),Z6068,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2645 116),Z7379,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4286⟩,⟨⟨(R u84 Z952 84),Z5545,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1911,Z6502,Z1911,Z1911⟩,⟨(R u104 Z2920 104),(R Z7750 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R Z4750 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4837 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1054 85),(R (R (R Z5597 u63 63) u100 100) u127 127),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u104 Z1963 104),(R Z6566 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2957 121),Z7819,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z304 7),Z5015,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1271 121),(R Z5754 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2246,Z6811,Z2246,Z2246⟩,Z3359⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R (R Z5302 u63 63) u127 127),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R u85 Z1484 85),(R (R Z5856 u63 63) u127 127),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R u104 Z2485 104),Z7185,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3754⟩,⟨⟨(R u80 (R Z807 u79 79) 80),Z5427,(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨Z1756,(R Z6194 u28 28),Z1756,Z1756⟩,⟨(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),(R Z7588 u28 28),(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181)⟩,(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1103 85),(R Z5665 u100 100),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u71 Z2018 71),Z6642,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z418 65),Z5047,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1339 u94 94),Z5774,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2262,Z6850,Z2262,Z2262⟩,Z3424⟩,⟨⟨(R u80 Z579 80),(R (R Z5339 u63 63) u127 127),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1590,Z5968,Z1590,Z1590⟩,⟨(R u121 Z2541 121),(R Z7253 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4002 u100 100)⟩,⟨⟨Z882,Z5468,Z882,Z882⟩,⟨Z1791,Z6268,Z1791,Z1791⟩,⟨Z2821,(R Z7689 u28 28),Z2821,Z2821⟩,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4888 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),Z6731,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3120⟩,⟨⟨Z462,Z5219,Z462,Z462⟩,⟨Z1388,(R Z5796 u107 107),Z1388,Z1388⟩,⟨Z2308,Z6925,Z2308,Z2308⟩,Z3501⟩,⟨⟨Z631,(R Z5373 u107 107),Z631,Z631⟩,⟨(R u80 Z1651 80),Z6014,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u116 Z2602 116),(R Z7322 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z908,Z5497,Z908,Z908⟩,⟨Z1879,Z6416,Z1879,Z1879⟩,⟨(R Z2876 u127 127),(R Z7733 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z4951 u63 63) u127 127),Z247,Z247⟩,⟨(R u84 Z1219 84),(R Z5723 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2177,Z6757,Z2177,Z2177⟩,(R Z3315 u127 127)⟩,⟨⟨Z486,Z5275,Z486,Z486⟩,⟨(R u84 Z1431 84),(R (R Z5831 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2414,Z7044,Z2414,Z2414⟩,Z3641⟩,⟨⟨(R u80 Z680 80),Z5393,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1706,Z6086,Z1706,Z1706⟩,⟨Z2665,Z7515,Z2665,Z2665⟩,Z4306⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5552 u107 107),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1921 u69 69),Z6512,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u104 Z2924 104),(R Z7763 u28 28),(R u104 Z2924 104),(R u104 Z2924 104)⟩,Z4777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4790 u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5565 u63 63) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6532,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2946 57),Z7776,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z271,(R (R Z4965 u63 63) u127 127),Z271,Z271⟩,⟨Z1235,(R (R Z5737 u63 63) u127 127),Z1235,Z1235⟩,⟨(R Z2188 u110 110),Z6766,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3321⟩,⟨⟨Z491,(R Z5283 u107 107),Z491,Z491⟩,⟨Z1436,Z5839,Z1436,Z1436⟩,⟨(R (R Z2449 u79 79) u107 107),(R Z7128 u28 28),(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,Z3649⟩,⟨⟨(R u7 Z719 7),Z5401,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,Z6128,Z1723,Z1723⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7530 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4842 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1067 85),(R Z5618 u107 107),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R u7 Z1990 7),Z6586,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z329 71),(R Z5024 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1280 121),(R Z5759 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2251,Z6836,Z2251,Z2251⟩,Z3378⟩,⟨⟨Z548,(R (R Z5311 u63 63) u127 127),Z548,Z548⟩,⟨Z1555,(R (R Z5865 u63 63) u127 127),Z1555,Z1555⟩,⟨(R u104 Z2497 104),Z7220,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3823⟩,⟨⟨(R u1 Z819 1),(R Z5446 u100 100),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1761 u100 100),Z6208,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2766,(R Z7594 u28 28),Z2766,Z2766⟩,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4868 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1121,(R (R Z5672 u100 100) u107 107),Z1121,Z1121⟩,⟨(R u104 Z2058 104),Z6672,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z5055 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,Z5779,Z1358,Z1358⟩,⟨Z2281,Z6859,Z2281,Z2281⟩,Z3441⟩,⟨⟨Z587,(R Z5358 u100 100),Z587,Z587⟩,⟨Z1606,Z5988,Z1606,Z1606⟩,⟨(R u121 Z2550 121),Z7262,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4022⟩,⟨⟨(R u84 Z892 84),(R Z5475 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6352,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2838,Z7697,Z2838,Z2838⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4899,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5697 u63 63) u100 100) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),Z6739,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3197 126)⟩,⟨⟨Z472,(R Z5251 u100 100),Z472,Z472⟩,⟨Z1393,(R Z5804 u107 107),Z1393,Z1393⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6985,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3546⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5378,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u1 Z1666 1),Z6036,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2631,(R Z7353 u28 28),Z2631,Z2631⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z935,(R (R Z5507 u63 63) u127 127),Z935,Z935⟩,⟨Z1899,Z6428,Z1899,Z1899⟩,⟨(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R Z7740 u28 28),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184)⟩,(R (R Z4727 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4798 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5580 u63 63) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u104 Z1951 104),(R Z6542 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2950 121),Z7783,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z292,(R Z4999 u100 100),Z292,Z292⟩,⟨(R u57 Z1245 57),Z5743,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2207,Z6775,Z2207,Z2207⟩,Z3325⟩,⟨⟨Z514,Z5290,Z514,Z514⟩,⟨(R u84 Z1440 84),Z5848,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),(R Z7136 u28 28),(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,Z3665⟩,⟨⟨(R u7 Z725 7),Z5406,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1732,Z6148,Z1732,Z1732⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7542,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z4442⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4846 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R Z5642 u63 63) u127 127),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R u7 Z1996 7),Z6602,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z337 7),Z5032,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5765,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2255,(R Z6841 u28 28),Z2255,Z2255⟩,Z3386⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),Z5320,(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨Z1574,(R (R Z5872 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2507,Z7241,Z2507,Z2507⟩,Z3868⟩,⟨⟨(R u65 Z847 65),(R Z5450 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1767,Z6232,Z1767,Z1767⟩,⟨(R u126 Z2807 126),Z7605,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4570⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4874 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),(R (R Z5677 u100 100) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),Z6713,(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z443,Z5206,Z443,Z443⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5785 u63 63) u127 127),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R Z2290 u100 100) u107 107),Z6866,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z3447⟩,⟨⟨(R u80 Z591 80),(R (R (R Z5362 u63 63) u100 100) u127 127),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z5996,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7274,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z4058⟩,⟨⟨(R u84 Z901 84),Z5486,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1827,Z6380,Z1827,Z1827⟩,⟨Z2854,Z7702,Z2854,Z2854⟩,(R (R Z4645 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4935,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1202,(R (R (R Z5706 u63 63) u100 100) u127 127),Z1202,Z1202⟩,⟨Z2151,Z6747,Z2151,Z2151⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨Z479,Z5264,Z479,Z479⟩,⟨Z1424,(R Z5812 u107 107),Z1424,Z1424⟩,⟨(R Z2342 u110 110),Z7005,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3609⟩,⟨⟨Z652,(R Z5385 u107 107),Z652,Z652⟩,⟨(R u65 Z1694 65),Z6060,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2640 116),(R Z7359 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4275⟩,⟨⟨(R u84 Z945 84),(R Z5526 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1905,Z6448,Z1905,Z1905⟩,⟨(R u104 Z2912 104),(R Z7745 u28 28),(R u104 Z2912 104),(R u104 Z2912 104)⟩,Z4741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4817 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1050 85),(R (R Z5586 u63 63) u127 127),(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨Z1957,(R Z6556 u28 28),Z1957,Z1957⟩,⟨(R u121 Z2954 121),Z7799,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z5008,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1265 121),(R (R Z5749 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2243,Z6805,Z2243,Z2243⟩,Z3353⟩,⟨⟨Z519,(R (R Z5297 u63 63) u127 127),Z519,Z519⟩,⟨(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),Z5853,(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64) u176 176),(R Z7178 u28 28),(R (R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64) u176 176),(R (R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64) u176 176)⟩,Z3729⟩,⟨⟨(R u80 Z803 80),(R (R Z5414 u63 63) u127 127),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1744,Z6180,Z1744,Z1744⟩,⟨Z2731,Z7561,Z2731,Z2731⟩,(R Z4482 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4858 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R Z5661 u100 100),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6628,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u1 Z392 1),Z5043,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1336 u94 94),Z5771,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2259,(R Z6847 u28 28),Z2259,Z2259⟩,Z3413⟩,⟨⟨Z576,Z5330,Z576,Z576⟩,⟨Z1580,Z5960,Z1580,Z1580⟩,⟨(R u57 Z2518 57),(R Z7249 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3982⟩,⟨⟨Z864,(R (R Z5463 u63 63) u127 127),Z864,Z864⟩,⟨Z1773,(R Z6256 u28 28),Z1773,Z1773⟩,⟨(R u126 Z2815 126),Z7615,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4591 u107 107)⟩⟩,⟨⟨⟨Z88,Z4878,Z88,Z88⟩,⟨(R u7 Z1149 7),(R (R (R Z5686 u63 63) u100 100) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),Z6725,(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,(R u116 Z3114 116)⟩,⟨⟨Z456,Z5214,Z456,Z456⟩,⟨Z1379,(R Z5793 u107 107),Z1379,Z1379⟩,⟨(R Z2294 u100 100),Z6910,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3491⟩,⟨⟨Z620,Z5369,Z620,Z620⟩,⟨Z1641,Z6004,Z1641,Z1641⟩,⟨(R u116 Z2589 116),Z7289,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z4083⟩,⟨⟨(R u84 Z905 84),Z5494,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1871,Z6408,Z1871,Z1871⟩,⟨(R Z2872 u127 127),Z7715,(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z4666⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4946,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1209 84),Z5715,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6754 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u126 Z3304 126)⟩,⟨⟨Z483,Z5269,Z483,Z483⟩,⟨(R u84 Z1428 84),(R (R Z5822 u63 63) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2401,Z7023,Z2401,Z2401⟩,Z3632⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z5389 u63 63) u107 107) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1701 65),Z6074,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2646 116),Z7394,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4290⟩,⟨⟨Z958,Z5547,Z958,Z958⟩,⟨Z1914,Z6504,Z1914,Z1914⟩,⟨(R u116 (R u104 Z2921 104) 116),(R Z7751 u28 28),(R u116 (R u104 Z2921 104) 116),(R u116 (R u104 Z2921 104) 116)⟩,(R Z4772 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4838 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1056 85),(R (R Z5607 u63 63) u127 127),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R u104 Z1966 104),(R Z6568 u28 28),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2958 121),Z7827,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z306 7),Z5017,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1274 121),(R Z5755 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2247,Z6812,Z2247,Z2247⟩,Z3372⟩,⟨⟨(R Z543 u107 107),Z5303,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u85 Z1487 85),Z5858,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u80 Z2487 80),Z7208,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3756⟩,⟨⟨(R u80 (R (R Z808 u72 72) u79 79) 80),Z5429,(R u80 (R (R Z808 u72 72) u79 79) 80),(R u80 (R (R Z808 u72 72) u79 79) 80)⟩,⟨Z1757,(R Z6196 u28 28),Z1757,Z1757⟩,⟨(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),(R Z7589 u28 28),(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181)⟩,(R (R (R Z4510 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1105 85),(R Z5668 u100 100),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u71 Z2019 71),Z6644,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z5050 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1340 u94 94),Z5775,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2264,Z6852,Z2264,Z2264⟩,Z3425⟩,⟨⟨Z581,(R (R Z5351 u63 63) u127 127),Z581,Z581⟩,⟨(R (R Z1602 u79 79) u127 127),Z5974,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u121 Z2542 121),(R Z7254 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4010⟩,⟨⟨Z884,Z5469,Z884,Z884⟩,⟨Z1803,Z6272,Z1803,Z1803⟩,⟨Z2825,(R Z7690 u28 28),Z2825,Z2825⟩,(R Z4599 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4889,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5693 u100 100),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u57 Z2095 57),Z6734,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z464,Z5220,Z464,Z464⟩,⟨Z1389,(R Z5798 u107 107),Z1389,Z1389⟩,⟨Z2310,Z6928,Z2310,Z2310⟩,Z3503⟩,⟨⟨Z632,Z5374,Z632,Z632⟩,⟨(R u80 Z1652 80),Z6016,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2611,Z7328,Z2611,Z2611⟩,Z4211⟩,⟨⟨Z909,(R (R Z5498 u63 63) u127 127),Z909,Z909⟩,⟨Z1885,Z6418,Z1885,Z1885⟩,⟨(R Z2877 u127 127),(R Z7734 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,Z4956,Z267,Z267⟩,⟨(R u84 Z1221 84),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2183 u110 110),Z6758,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3317⟩,⟨⟨Z487,(R (R Z5276 u63 63) u127 127),Z487,Z487⟩,⟨Z1432,Z5833,Z1432,Z1432⟩,⟨Z2423,Z7045,Z2423,Z2423⟩,Z3642⟩,⟨⟨Z683,Z5395,Z683,Z683⟩,⟨Z1712,Z6100,Z1712,Z1712⟩,⟨(R u116 Z2693 116),(R Z7523 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R (R Z4309 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5553 u107 107),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1922 u69 69),Z6518,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2939 57),(R Z7765 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27631 ok27631)
