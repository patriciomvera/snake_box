import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s30991 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954863185889493046) (lf 57349) (lf 57349)) (node (lf 10773348923200854310916) (lf 8855419056655101018196) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412161093) (lf 7674701303260138422298) (lf 46734412161093) (lf 46734412161093)) (lf 6778552356)) (node (node (lf 1155085) (lf 15704580202) (lf 1155085) (lf 1155085)) (node (lf 129205167055019) (lf 1103490769752735756) (lf 129205167055019) (lf 129205167055019)) (node (lf 13490495625) (lf 8781532978078582079530) (lf 13490495625) (lf 13490495625)) (lf 16175194347)) (node (node (lf 1237139) (lf 128654404042796) (lf 1237139) (lf 1237139)) (node (lf 12953460909) (lf 1103500669115629636) (lf 12953460909) (lf 12953460909)) (lf 14027448519) (lf 17249001663)) (node (node (lf 88521223397517) (lf 954865381355978810) (lf 88521223397517) (lf 88521223397517)) (node (lf 32438948806682) (lf 828750301761896460) (lf 32438948806682) (lf 32438948806682)) (lf 6510288983) (lf 3211583))) (node (node (node (lf 1204363) (lf 1026926277217255488) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 15301640278) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 7969876233336327274528) (lf 117111478853765) (lf 117111478853765)) (lf 127008828350631)) (node (node (lf 112711552966797) (lf 8633913981795782049820) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292645) (lf 134702523744288) (lf 97318390292645) (lf 97318390292645)) (node (lf 129206509478091) (lf 936856486981271620) (lf 129206509478091) (lf 129206509478091)) (lf 7584202800)) (node (node (lf 98966516678788) (lf 112162266251316) (lf 98966516678788) (lf 98966516678788)) (node (lf 3959873587) (lf 6493929528659879837704) (lf 3959873587) (lf 3959873587)) (lf 101553310987325458780586000) (lf 3162371)) (node (node (lf 10805829783) (lf 131953878499386) (lf 10805829783) (lf 10805829783)) (node (lf 106115691405495) (lf 1071957875780075532) (lf 106115691405495) (lf 106115691405495)) (lf 51683154018330) (lf 3244363))) (node (node (node (lf 11074084997) (lf 1080976069815566412) (lf 11074084997) (lf 11074084997)) (node (lf 1368229) (lf 16107044960) (lf 1368229) (lf 1368229)) (node (lf 98531217785703672605851654) (lf 972878685588357156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 60480320782378)) (node (node (lf 1433735) (lf 1080949679992864796) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 1103500666968145956) (lf 4228259887) (lf 4228259887)) (node (lf 42336231399437) (lf 7969930296323065118788) (lf 42336231399437) (lf 42336231399437)) (lf 974947)) (node (node (lf 5972959255) (lf 119858847760436) (lf 5972959255) (lf 5972959255)) (node (lf 434226) (lf 7969741112153366380552) (lf 434226) (lf 434226)) (lf 1080978823225868432) (lf 3326221)) (node (node (lf 6509830173) (lf 125357211287616) (lf 6509830173) (lf 6509830173)) (node (lf 35738289045536) (lf 828752501456273430) (lf 35738289045536) (lf 35738289045536)) (lf 12913153249393756454942) (lf 3219847))) (node (node (node (lf 1630343) (lf 14630871130) (lf 1630343) (lf 1630343)) (node (lf 1515657) (lf 1103486371437723656) (lf 1515657) (lf 1515657)) (node (lf 48933166964745) (lf 936849888703545382) (lf 48933166964745) (lf 48933166964745)) (lf 15906726093)) (node (node (lf 5436219409) (lf 7822320301741961707564) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 1103500667773452336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1062963875027697860) (lf 2007269)) (node (node (lf 120409073885339) (lf 954863183003811894) (lf 120409073885339) (lf 120409073885339)) (node (lf 135802505322663) (lf 8781623031379431981064) (lf 135802505322663) (lf 135802505322663)) (lf 5906276420) (lf 3227941)) (node (node (lf 2885984291) (lf 116561923440716) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 999900282413105174) (lf 1597507) (lf 1597507)) (lf 7181492323) (lf 1080958476085461003)))) (node (node (node (node (lf 548875) (lf 100064887046198) (lf 548875) (lf 548875)) (node (lf 15369281699) (lf 1080980466318442580) (lf 15369281699) (lf 15369281699)) (node (lf 97926090784102505085681668) (lf 7969741125347505913888) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1892455)) (node (node (lf 42334217805837) (lf 8633850931400998748188) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633913991695816810634) (lf 1103472078725873686) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14564270217) (lf 7969849220534656024624) (lf 14564270217) (lf 14564270217)) (lf 16175194319)) (node (node (lf 10403111059) (lf 7822257255745224917044) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607917) (lf 1103500669920936016) (lf 132504104607917) (lf 132504104607917)) (lf 14966972619) (lf 16577847519)) (node (node (lf 1302559) (lf 116560715481146) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 828753600296828940) (lf 102816351084699) (lf 102816351084699)) (lf 5973385289) (lf 3350935))) (node (node (node (lf 1597587) (lf 12885426187) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 14630518874) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840311429) (lf 7969930276531855818784) (lf 125907840311429) (lf 125907840311429)) (lf 1892581)) (node (node (lf 7527046286980775231620) (lf 8633941003393546321948) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739125901) (lf 1103500666699710496) (lf 130303739125901) (lf 130303739125901)) (node (lf 120410416439491) (lf 936859785516154954) (lf 120410416439491) (lf 120410416439491)) (lf 132507192107185)) (node (node (lf 954862087519223940) (lf 8486457135990288580660) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12550840499) (lf 7969669054559328321544) (lf 12550840499) (lf 12550840499)) (lf 114912858317001) (lf 3318163)) (node (node (lf 12819095707) (lf 954868679890862144) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372703) (lf 8781623033578455236620) (lf 106115691372703) (lf 106115691372703)) (lf 122610245001371) (lf 3244369))) (node (node (node (lf 13221601413) (lf 1026937272333533268) (lf 13221601413) (lf 13221601413)) (node (lf 12416508041) (lf 128658296356966) (lf 12416508041) (lf 12416508041)) (node (lf 127007486173379) (lf 7674737337554715590692) (lf 127007486173379) (lf 127007486173379)) (lf 130307900137643)) (node (node (lf 1695919) (lf 8855464061865049227292) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 1103489671985922086) (lf 4228243495) (lf 4228243495)) (lf 42336164282380) (lf 64877763379250)) (node (node (lf 5905842184) (lf 12080382004) (lf 5905842184) (lf 5905842184)) (node (lf 12148170917) (lf 891813890416492552) (lf 12148170917) (lf 12148170917)) (lf 6107619411) (lf 3260687)) (node (node (lf 6510092321) (lf 918844281589432392) (lf 6510092321) (lf 6510092321)) (node (lf 4362469408) (lf 7674593214670058078230) (lf 4362469408) (lf 4362469408)) (lf 53332690018385) (lf 819740903416971292))) (node (node (node (lf 13490004101) (lf 786439) (lf 13490004101) (lf 13490004101)) (node (lf 32438613270563) (lf 1103496267042521096) (lf 32438613270563) (lf 32438613270563)) (node (lf 48933703852041) (lf 7969876236634862157862) (lf 48933703852041) (lf 48933703852041)) (lf 16175177901)) (node (node (lf 14026940557) (lf 109962706092076) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446957) (lf 134703731900490) (lf 62126769446957) (lf 62126769446957)) (lf 1062962225558880396) (lf 7986798679)) (node (node (lf 6862900449933387776138) (lf 119858981978166) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076626847213796245654) (lf 6272568601973985820684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14564368581) (lf 3227943)) (node (node (lf 15235063971) (lf 125358016593996) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 7674728322658879438870) (lf 13356277955) (lf 13356277955)) (lf 15369789603) (lf 98965106982964)))) (node (node (node (node (lf 1138821) (lf 918836583665713163) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 125358553464916) (lf 11611185285) (lf 11611185285)) (node (lf 125907571876035) (lf 891813892027105312) (lf 125907571876035) (lf 125907571876035)) (lf 65427854647335)) (node (node (lf 81000834017453136398098442) (lf 8486313007608072929308) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 1103496267982045206) (lf 26941055131685) (lf 26941055131685)) (node (lf 50032947060803) (lf 7969903263730184568880) (lf 50032947060803) (lf 50032947060803)) (lf 16040943823)) (node (node (lf 14161240211) (lf 102266661453876) (lf 14161240211) (lf 14161240211)) (node (lf 16174686353) (lf 5903588682303826657288) (lf 16174686353) (lf 16174686353)) (lf 16040845519) (lf 140753999085790)) (node (node (lf 6375612447) (lf 119859250413626) (lf 6375612447) (lf 6375612447)) (node (lf 102816283967642) (lf 7969759128750899150860) (lf 102816283967642) (lf 102816283967642)) (lf 1777876) (lf 3342661))) (node (node (node (lf 872488965) (lf 109960223260744) (lf 872488965) (lf 872488965)) (node (lf 12282355879) (lf 126458467762266) (lf 12282355879) (lf 12282355879)) (node (lf 8412634141899923931268) (lf 7969741127546529169444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1974501)) (node (node (lf 1187975) (lf 112160655638556) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 1103475378200330276) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8043708269824413548682) (lf 999917876880851032) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132507191877809)) (node (node (lf 47832447049751) (lf 1026919677798563892) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388643) (lf 7674566185375712411656) (lf 12282388643) (lf 12282388643)) (lf 114912724066449) (lf 3227913)) (node (node (lf 14966841503) (lf 8634031095177303195712) (lf 14966841503) (lf 14966841503)) (node (lf 12819325111) (lf 6493974572352735019030) (lf 12819325111) (lf 12819325111)) (lf 122060489179290) (lf 3162463))) (node (node (node (lf 1105927) (lf 14228217940) (lf 1105927) (lf 1105927)) (node (lf 11879620745) (lf 1103464381204840456) (lf 11879620745) (lf 11879620745)) (node (lf 1035941177416278150) (lf 828755801064947750) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 129207851638955)) (node (node (lf 2214731789) (lf 131951865233436) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 1103512761730449446) (lf 12819243183) (lf 12819243183)) (lf 114912724082829) (lf 2007219)) (node (node (lf 50031738707987) (lf 131953475846196) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307581975) (lf 1071957875511640072) (lf 34638307581975) (lf 34638307581975)) (lf 14698569923) (lf 3162395)) (node (node (lf 106113677893777) (lf 13422477384) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115288670369) (lf 7969759134248457289750) (lf 106115288670369) (lf 106115288670369)) (lf 53332622901328) (lf 10470088732))) (node (node (node (lf 106507) (lf 1053967664244621323) (lf 106507) (lf 106507)) (node (lf 96218878664867) (lf 1103464381473275916) (lf 96218878664867) (lf 96218878664867)) (node (lf 119311039013063) (lf 828759099868315690) (lf 119311039013063) (lf 119311039013063)) (lf 8855504637150434525356)) (node (node (lf 11879587985) (lf 8486457131592242069548) (lf 11879587985) (lf 11879587985)) (node (lf 91882494649641645491191824) (lf 134706147819630) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 6376005711) (lf 2023607)) (node (node (lf 8043618172539877081226) (lf 125356540198966) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416639157) (lf 7305586270103599759372) (lf 12416639157) (lf 12416639157)) (lf 48934106488855) (lf 3195179)) (node (node (lf 12013887651) (lf 116554675699796) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 7969930271034297679894) (lf 13624729795) (lf 13624729795)) (lf 15772442819) (lf 1053941277911760948)))) (node (node (node (node (lf 1138823) (lf 12482723851) (lf 1138823) (lf 1138823)) (node (lf 15369281669) (lf 131955623329876) (lf 15369281669) (lf 15369281669)) (node (lf 117111747322053) (lf 1071957877122252832) (lf 117111747322053) (lf 117111747322053)) (lf 16040911047)) (node (node (lf 112711552868493) (lf 7084369465202851627036) (lf 112711552868493) (lf 112711552868493)) (node (lf 26391299309604) (lf 1103472079396962336) (lf 26391299309604) (lf 26391299309604)) (node (lf 99740291179273090748661770) (lf 936853188446388286) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8855513644349823500462)) (node (node (lf 12147990661) (lf 8855337974269622157364) (lf 12147990661) (lf 12147990661)) (node (lf 3691421747) (lf 7674476113383164837896) (lf 3691421747) (lf 3691421747)) (lf 53331750395977) (lf 135255903944894)) (node (node (lf 4228112407) (lf 8855464078357723643962) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244511) (lf 882806691430170636) (lf 35738356244511) (lf 35738356244511)) (lf 1794139) (lf 3293511))) (node (node (node (lf 4630618117) (lf 13422362635) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 15301640288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56629748359235) (lf 7969786163542802956324) (lf 56629748359235) (lf 56629748359235)) (lf 1925227)) (node (node (lf 1302667) (lf 10469687324) (lf 1302667) (lf 1302667)) (node (lf 1062946280693858444) (lf 1103489671851704356) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8634058124478159274122) (lf 8191291221909447508030) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 17248952529)) (node (node (lf 100065692762246) (lf 8412697181293080428596) (lf 100065692762246) (lf 100065692762246)) (node (lf 6863008549520194945170) (lf 828752500516749320) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 941365585509941392) (lf 3195149)) (node (node (lf 35736342749213) (lf 12885606464) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819292319) (lf 7969714098252183502870) (lf 12819292319) (lf 12819292319)) (lf 53332690034775) (lf 3285391))) (node (node (node (lf 581639) (lf 704523) (lf 581639) (lf 581639)) (node (lf 1351817) (lf 1103473177297993736) (lf 1351817) (lf 1351817)) (node (lf 48933166964805) (lf 855785095410728998) (lf 48933166964805) (lf 48933166964805)) (lf 1062978719843958954)) (node (node (lf 3288473609) (lf 8412535047308448284716) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 134702523875376) (lf 16040452267) (lf 16040452267)) (lf 130306155323589) (lf 1859795)) (node (node (lf 102815008792731) (lf 105565330604086) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015777091735) (lf 7969876220142187741192) (lf 105015777091735) (lf 105015777091735)) (lf 48384216547396) (lf 3326235)) (node (node (lf 105563922088080) (lf 126457259802696) (lf 105563922088080) (lf 105563922088080)) (node (lf 1153027620231119024) (lf 882806692101259286) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1859683) (lf 918828887084204043))) (node (node (node (lf 1155211) (lf 15436144742) (lf 1155211) (lf 1155211)) (node (lf 129204227498147) (lf 1103478675124649996) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311039013061) (lf 972878685991010346) (lf 119311039013061) (lf 119311039013061)) (lf 62129856929839)) (node (node (lf 1204243) (lf 119858310889516) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 1103500668712976446) (lf 106114751783085) (lf 106114751783085)) (lf 7449731147) (lf 2007277)) (node (node (lf 17594132414476) (lf 105565599039546) (lf 17594132414476) (lf 17594132414476)) (node (lf 1531963) (lf 6125012663782550487052) (lf 1531963) (lf 1531963)) (lf 53332287348821) (lf 3211569)) (node (node (lf 29140078338053) (lf 14227783764) (lf 29140078338053) (lf 29140078338053)) (node (lf 15235375299) (lf 828752501724708890) (lf 15235375299) (lf 15235375299)) (lf 55531981545509) (lf 12080021511))))) (node (node (node (node (node (lf 286725) (lf 100064886964278) (lf 286725) (lf 286725)) (node (lf 10773348927599370608644) (lf 119860995244116) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 55530505183301) (lf 828752502127362080) (lf 55530505183301) (lf 55530505183301)) (lf 15906676933)) (node (node (lf 42334217707533) (lf 15704612970) (lf 42334217707533) (lf 42334217707533)) (node (lf 129205167022243) (lf 1103496267310956556) (lf 129205167022243) (lf 129205167022243)) (node (lf 14564335817) (lf 7969930282029413957674) (lf 14564335817) (lf 14564335817)) (lf 132507192090831)) (node (node (lf 1269907) (lf 131952938975276) (lf 1269907) (lf 1269907)) (node (lf 11879686289) (lf 1103496271203270726) (lf 11879686289) (lf 11879686289)) (lf 14966989007) (lf 17248936159)) (node (node (lf 10537361549) (lf 954865382027067450) (lf 10537361549) (lf 10537361549)) (node (lf 105015911276715) (lf 7969714092754625363980) (lf 105015911276715) (lf 105015911276715)) (lf 5973401673) (lf 3244351))) (node (node (node (lf 1335435) (lf 1026926274868150283) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 15435874390) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 7674737335355692335136) (lf 125907571875973) (lf 125907571875973)) (lf 135805189808295)) (node (node (lf 6346382602072256233604) (lf 102265050841116) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 1103490771094913056) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410282221763) (lf 972885284000301124) (lf 120410282221763) (lf 120410282221763)) (lf 62129789599792)) (node (node (lf 116558702723204) (lf 954862082821095476) (lf 116558702723204) (lf 116558702723204)) (node (lf 3691405347) (lf 828744803935240200) (lf 3691405347) (lf 3691405347)) (lf 101553901283135817486237712) (lf 3187075)) (node (node (lf 12819112095) (lf 7822320312737077985344) (lf 12819112095) (lf 12819112095)) (node (lf 106115691405487) (lf 7969876222341210996748) (lf 106115691405487) (lf 106115691405487)) (lf 50033282596890) (lf 3342667))) (node (node (node (lf 13221568645) (lf 1080976068271767563) (lf 13221568645) (lf 13221568645)) (node (lf 12416589991) (lf 126459138850916) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768226848774) (lf 1071957877390688292) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 58830449360938)) (node (node (lf 1695879) (lf 10469769244) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 1103512761596231716) (lf 7449485359) (lf 7449485359)) (node (lf 44535388872717) (lf 7969930297422576746566) (lf 44535388872717) (lf 44535388872717)) (lf 811091)) (node (node (lf 5972877321) (lf 1026919677798645812) (lf 5972877321) (lf 5972877321)) (node (lf 3557179428) (lf 6494019600652427411464) (lf 3557179428) (lf 3557179428)) (lf 1728595) (lf 3162383)) (node (node (lf 35736342732817) (lf 126456722931776) (lf 35736342732817) (lf 35736342732817)) (node (lf 4362584112) (lf 7674584207470803320854) (lf 4362584112) (lf 4362584112)) (lf 14967070927) (lf 9060401163))) (node (node (node (lf 1122313) (lf 125351037239307) (lf 1122313) (lf 1122313)) (node (lf 828759099600830600) (lf 1103489669972656136) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933703852101) (lf 972878685722574886) (lf 48933703852101) (lf 48933703852101)) (lf 15906726061)) (node (node (lf 9731940489) (lf 900814489246040108) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 134702926594110) (lf 1450033) (lf 1450033)) (lf 936861435992506508) (lf 2007253)) (node (node (lf 120407194820755) (lf 8855392018564662329398) (lf 120407194820755) (lf 120407194820755)) (node (lf 7010591510958326464662) (lf 5682272791614206427148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 119311307530437) (lf 3309861)) (node (node (lf 2886000675) (lf 13690912844) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 1071957876451164182) (lf 4765294659) (lf 4765294659)) (lf 15504023779) (lf 11543830572)))) (node (node (node (node (lf 548899) (lf 12214919222) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 14227865684) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681079912863791333380) (lf 7969759139746015428640) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 61029808365607)) (node (node (lf 80999653353768227677749252) (lf 94568469331996) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633913990596238000266) (lf 1103473178237517846) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7969930299079227113608) (lf 7305793455477668479024) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16175194287)) (node (node (lf 12013723795) (lf 837768493180338228) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833297) (lf 1103503968992739416) (lf 132503030833297) (lf 132503030833297)) (lf 16040714443) (lf 16577847487)) (node (node (lf 2214846491) (lf 981886979388653626) (lf 2214846491) (lf 2214846491)) (node (lf 104466155454634) (lf 7969741114352389636108) (lf 104466155454634) (lf 104466155454634)) (lf 6510288969) (lf 3178821))) (node (node (node (lf 1597603) (lf 12886040640) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 8486529214475047567450) (lf 11745419427) (lf 11745419427)) (node (lf 125908377182341) (lf 8781587015776552484896) (lf 125908377182341) (lf 125908377182341)) (lf 1974503)) (node (node (lf 647215) (lf 8855301932278463594524) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 1103503965234642976) (lf 97318390243469) (lf 97318390243469)) (node (lf 129206509461699) (lf 972888582535184458) (lf 129206509461699) (lf 129206509461699)) (lf 17248952559)) (node (node (lf 116560313417860) (lf 8634031088580233429044) (lf 116560313417860) (lf 116560313417860)) (node (lf 12148170915) (lf 5903651732698609958920) (lf 12148170915) (lf 12148170915)) (lf 132505178595533) (lf 3350935)) (node (node (lf 14966579355) (lf 954868680561950784) (lf 14966579355) (lf 14966579355)) (node (lf 12953575607) (lf 828747003898052630) (lf 12953575607) (lf 12953575607)) (lf 120410684874907) (lf 3260753))) (node (node (node (lf 1351813) (lf 1053958870097805396) (lf 1351813) (lf 1351813)) (node (lf 1515687) (lf 131956831289446) (lf 1515687) (lf 1515687)) (node (lf 927851487757353094) (lf 7969885242734605287460) (lf 927851487757353094) (lf 927851487757353094)) (lf 131407411962059)) (node (node (lf 7600842271574581133446) (lf 125354795368476) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 1103496269055787046) (lf 7449468967) (lf 7449468967)) (lf 43985633050636) (lf 2023669)) (node (node (lf 1269787) (lf 125356405981236) (lf 1269787) (lf 1269787)) (node (lf 12416622757) (lf 936849886690279432) (lf 12416622757) (lf 12416622757)) (lf 14698586323) (lf 3293455)) (node (node (lf 53330676293649) (lf 112163608428616) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691389089) (lf 7969741119849947774998) (lf 106115691389089) (lf 106115691389089)) (lf 53332690018337) (lf 85770967449628))) (node (node (node (lf 13490069641) (lf 1106016) (lf 13490069641) (lf 13490069641)) (node (lf 58827831877675) (lf 1103500665089097736) (lf 58827831877675) (lf 58827831877675)) (node (lf 119310502125765) (lf 7674737338654227218470) (lf 119310502125765) (lf 119310502125765)) (lf 15906676941)) (node (node (lf 10805715081) (lf 112161729380396) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446929) (lf 134704134553680) (lf 62126769446929) (lf 62126769446929)) (lf 1062963875027648652) (lf 7986798647)) (node (node (lf 8043492070650799079562) (lf 1053942375477149750) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653869361651826838) (lf 6493929530858903093260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1098997070630109380) (lf 3309863)) (node (node (lf 11476983971) (lf 126457528238156) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 7674737329858134196246) (lf 13624713411) (lf 13624713411)) (lf 15772475619) (lf 98962489376779)))) (node (node (node (node (lf 1204357) (lf 1026922976333217803) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 126458065109076) (lf 15369347237) (lf 15369347237)) (node (lf 117111747289283) (lf 936849888300892192) (lf 117111747289283) (lf 117111747289283)) (lf 16040911075)) (node (node (lf 112709673787525) (lf 8633886960198017777692) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131661) (lf 1103500666028621846) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829040083011) (lf 7969930285327948841008) (lf 58829040083011) (lf 58829040083011)) (lf 16040943791)) (node (node (lf 12147990675) (lf 105565196386356) (lf 12147990675) (lf 12147990675)) (node (lf 132504104607889) (lf 6051162634893771505672) (lf 132504104607889) (lf 132504104607889)) (lf 1712209) (lf 140753999085758)) (node (node (lf 2080595991) (lf 1053944574500405306) (lf 2080595991) (lf 2080595991)) (node (lf 855786745484361882) (lf 828759097855049740) (lf 855786745484361882) (lf 855786745484361882)) (lf 14564360392) (lf 3162439))) (node (node (node (lf 2483101701) (lf 1035937874518523976) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 128657491050586) (lf 15503581351) (lf 15503581351)) (node (lf 8412670170696942895236) (lf 828755800930730020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1876169)) (node (node (lf 1302673) (lf 8412670146501176623132) (lf 1302673) (lf 1302673)) (node (lf 1062946280693907620) (lf 1103478676735262756) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8634004080183119200394) (lf 1071975470918910040) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16175177937)) (node (node (lf 84023517546408279781031942) (lf 1053941275965440052) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 7969714090555602108424) (lf 12282388627) (lf 12282388627)) (lf 132505178579089) (lf 3293449)) (node (node (lf 8191210140627843104918) (lf 8855392024062220468288) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325103) (lf 828750302432985110) (lf 12819325103) (lf 12819325103)) (lf 120410617757850) (lf 3277151))) (node (node (node (lf 73735) (lf 9060483158) (lf 73735) (lf 73735)) (node (lf 1450149) (lf 1103466580228128776) (lf 1450149) (lf 1450149)) (node (lf 1035941177349128326) (lf 7231889380094826070054) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1071986469458690250)) (node (node (lf 3288473613) (lf 98967589650476) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 1103478677137915946) (lf 16040468655) (lf 16040468655)) (lf 130305886871749) (lf 2023651)) (node (node (lf 85231410240267290920763402) (lf 102266795671606) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 531458844581576742) (lf 7969849198544423469064) (lf 531458844581576742) (lf 531458844581576742)) (lf 14698569875) (lf 3195163)) (node (node (lf 864779649745649808) (lf 119860189937736) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 141300197695649) (lf 828759098526138390) (lf 141300197695649) (lf 141300197695649)) (lf 53332622901280) (lf 10469212171))) (node (node (node (lf 221195) (lf 1080989262411497483) (lf 221195) (lf 221195)) (node (lf 102816082665643) (lf 1103469879031496716) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027399367) (lf 7969786166841337839658) (lf 14027399367) (lf 14027399367)) (lf 1957999)) (node (node (lf 14027071633) (lf 8634031084182186917932) (lf 14027071633) (lf 14027071633)) (node (lf 11216124835161333678096) (lf 1103489673596534846) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 7449747535) (lf 16577781943)) (node (node (lf 1286173) (lf 126456051843126) (lf 1286173) (lf 1286173)) (node (lf 12953526455) (lf 7453160222693544607756) (lf 12953526455) (lf 12953526455)) (lf 52232641372183) (lf 3244331)) (node (node (lf 15235113123) (lf 1035944469373567060) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 8781587010278994346006) (lf 14161600707) (lf 14161600707)) (lf 15772442787) (lf 1053941275965161483)))) (node (node (node (node (lf 1204359) (lf 12483387450) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 14630469718) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 7674701306558673305632) (lf 125907840344261) (lf 125907840344261)) (lf 16040911015)) (node (node (lf 95118293049477) (lf 8633895967397272535068) (lf 95118293049477) (lf 95118293049477)) (node (lf 26391299309580) (lf 1103473178908606496) (lf 26391299309580) (lf 26391299309580)) (node (lf 99740291233317385788735498) (lf 972881985465417790) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1974385)) (node (node (lf 14295474309) (lf 109963242962996) (lf 14295474309) (lf 14295474309)) (node (lf 3959857203) (lf 7969624018563054534664) (lf 3959857203) (lf 3959857203)) (lf 62127843418185) (lf 2105585)) (node (node (lf 6375596055) (lf 125356808634426) (lf 6375596055) (lf 6375596055)) (node (lf 34638576148511) (lf 909828289194442764) (lf 34638576148511) (lf 34638576148511)) (lf 52232909840411) (lf 3342663))) (node (node (node (lf 4630814725) (lf 13422911560) (lf 4630814725) (lf 4630814725)) (node (lf 11879637157) (lf 1053968763756265568) (lf 11879637157) (lf 11879637157)) (node (lf 56630687899719) (lf 855785095276511268) (lf 56630687899719) (lf 56630687899719)) (lf 61030076604459)) (node (node (lf 1433739) (lf 119857237147676) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 1103490771363348516) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 8191327250706466537534) (lf 1679437) (lf 1679437)) (lf 16174948529)) (node (node (lf 100066162565254) (lf 8486484157588052852788) (lf 100066162565254) (lf 100066162565254)) (node (lf 1482805) (lf 7969732104954111623176) (lf 1482805) (lf 1482805)) (lf 8855378520966094717072) (lf 3244301)) (node (node (lf 4362346527) (lf 119859653066816) (lf 4362346527) (lf 4362346527)) (node (lf 7084410014100092207262) (lf 8191075027137100775446) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 53332690001951) (lf 3309935))) (node (node (node (lf 1122439) (lf 1138774) (lf 1122439) (lf 1122439)) (node (lf 12416589961) (lf 1103475376321282056) (lf 12416589961) (lf 12416589961)) (node (lf 40136939708425) (lf 882806693175001126) (lf 40136939708425) (lf 40136939708425)) (lf 1071985919098699946)) (node (node (lf 5435957257) (lf 100067101294636) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 1103489672657010736) (lf 12819226791) (lf 12819226791)) (lf 114912724033677) (lf 1859763)) (node (node (lf 120407194837147) (lf 109963377180726) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841255) (lf 7674737322161552801800) (lf 105015642841255) (lf 105015642841255)) (lf 5906276434) (lf 3178785)) (node (node (lf 105563922071696) (lf 128656283091016) (lf 105563922071696) (lf 105563922071696)) (node (lf 1153027620231119008) (lf 891813891356016662) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 6913040483) (lf 94564442800139))) (node (node (node (lf 1269899) (lf 15435874315) (lf 1269899) (lf 1269899)) (node (lf 129205167038635) (lf 134702523580428) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027399365) (lf 7969849217236121141290) (lf 14027399365) (lf 14027399365)) (lf 62129856897103)) (node (node (lf 1812127763) (lf 11543511084) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849709) (lf 1103512763341062206) (lf 132503030849709) (lf 132503030849709)) (lf 6375989319) (lf 17181868268)) (node (node (lf 1946370060) (lf 7822320309438543102010) (lf 1946370060) (lf 1946370060)) (node (lf 34638576050203) (lf 6272586616372495335436) (lf 34638576050203) (lf 34638576050203)) (lf 48934106603593) (lf 3244337)) (node (node (lf 55528894341157) (lf 981901273442500692) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 828753601236353050) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 6778798148) (lf 12080701492))))) (node (node (node (node (node (lf 548869) (lf 981884783653765174) (lf 548869) (lf 548869)) (node (lf 11611185315) (lf 1035944469373648980) (lf 11611185315) (lf 11611185315)) (node (lf 55531042054213) (lf 7969732118148251156512) (lf 55531042054213) (lf 55531042054213)) (lf 15369543845)) (node (node (lf 42333143932933) (lf 16107233392) (lf 42333143932933) (lf 42333143932933)) (node (lf 6862972516324592599178) (lf 1103500665357533196) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311039013001) (lf 972878686393663536) (lf 119311039013001) (lf 119311039013001)) (lf 132507192090799)) (node (node (lf 1466515) (lf 8633895980591412068404) (lf 1466515) (lf 1466515)) (node (lf 16174686381) (lf 1103500669249847366) (lf 16174686381) (lf 16174686381)) (lf 16040730831) (lf 17248936127)) (node (node (lf 10805813389) (lf 8486457139288823463994) (lf 10805813389) (lf 10805813389)) (node (lf 105015911276699) (lf 828752500785184780) (lf 105015911276699) (lf 105015911276699)) (lf 53332287332425) (lf 3277119))) (node (node (node (lf 1597579) (lf 1053947874981527616) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 15704342614) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377247941) (lf 7969885240535582031904) (lf 125908377247941) (lf 125908377247941)) (lf 9076870067985174806694)) (node (node (lf 7526974222789667537028) (lf 864776896133988380) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577771) (lf 1103492970118201376) (lf 130304007577771) (lf 130304007577771)) (node (lf 129206375243971) (lf 936857586492899398) (lf 129206375243971) (lf 129206375243971)) (lf 7583957040)) (node (node (lf 116560313417874) (lf 8043735278220454035508) (lf 116560313417874) (lf 116560313417874)) (node (lf 3691405331) (lf 7305586267904576503816) (lf 3691405331) (lf 3691405331)) (lf 101553901350691461298487312) (lf 3195139)) (node (node (lf 14966595743) (lf 109964048269376) (lf 14966595743) (lf 14966595743)) (node (lf 106115691405471) (lf 7969885229540465754124) (lf 106115691405471) (lf 106115691405471)) (lf 122610245066955) (lf 3178833))) (node (node (node (lf 1155205) (lf 13691314252) (lf 1155205) (lf 1155205)) (node (lf 11879637129) (lf 128658162139236) (lf 11879637129) (lf 11879637129)) (node (lf 113812943986883) (lf 7969849213937586257956) (lf 113812943986883) (lf 113812943986883)) (lf 495454789460115498)) (node (node (lf 1433759) (lf 8486529180390187106332) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 134702523793446) (lf 3154468903) (lf 3154468903)) (node (lf 43985633099844) (lf 8781623065464292442182) (lf 43985633099844) (lf 43985633099844)) (lf 811059)) (node (node (lf 5972959241) (lf 1053941275965521972) (lf 5972959241) (lf 5972959241)) (node (lf 434212) (lf 7969786148149640167432) (lf 434212) (lf 434212)) (lf 5839167571) (lf 3211535)) (node (node (lf 53330676293661) (lf 128655746220096) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362584096) (lf 7969732112650693017622) (lf 4362584096) (lf 4362584096)) (lf 14967070879) (lf 1138695))) (node (node (node (lf 4899020805) (lf 128649974775819) (lf 4899020805) (lf 4899020805)) (node (lf 1400875) (lf 1103490769484300296) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 999900283486847014) (lf 44535120437257) (lf 44535120437257)) (lf 16175177957)) (node (node (lf 10805715085) (lf 8043681230626878980140) (lf 10805715085) (lf 10805715085)) (node (lf 35737416622125) (lf 134703329247300) (lf 35737416622125) (lf 35737416622125)) (lf 8707800064226900869260) (lf 2007221)) (node (node (lf 120409073901723) (lf 116560447045686) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361651925158) (lf 5903633720499123699724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14564368595) (lf 3162407)) (node (node (lf 11476967587) (lf 119860458373196) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 7674701301061115166742) (lf 5033730115) (lf 5033730115)) (lf 15772459235) (lf 11543863340)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214255627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 8486529211176512684116) (lf 125906229436579) (lf 125906229436579)) (node (lf 112713432342723) (lf 7969786161343779700768) (lf 112713432342723) (lf 112713432342723)) (lf 56631493189671)) (node (node (lf 81000833945388945089052676) (lf 7822230220953321111580) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913991695749628042) (lf 1103478675795738646) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663051) (lf 7969876242132420296752) (lf 1663051) (lf 1663051)) (lf 16040943847)) (node (node (lf 14161207443) (lf 8412553066105004310580) (lf 14161207443) (lf 14161207443)) (node (lf 12953460881) (lf 1103512765085892696) (lf 12953460881) (lf 12953460881)) (lf 14966972615) (lf 16577716415)) (node (node (lf 2214846487) (lf 12482953274) (lf 2214846487) (lf 2214846487)) (node (lf 104466155454618) (lf 828755799320117260) (lf 104466155454618) (lf 104466155454618)) (lf 14564360392) (lf 3195205))) (node (node (node (lf 7158066364012550996100) (lf 918844284475113544) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282290339) (lf 8855464095949909688410) (lf 12282290339) (lf 12282290339)) (node (lf 8412670172896167502018) (lf 8781623044573571514400) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1892553)) (node (node (lf 81605370723245044590002182) (lf 105563585773596) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577741) (lf 1103512761327796256) (lf 130304007577741) (lf 130304007577741)) (node (lf 129207314800843) (lf 972891881070067792) (lf 129207314800843) (lf 129207314800843)) (lf 16175194321)) (node (node (lf 1237015) (lf 8855392017465150701620) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 828750301493461000) (lf 12148170899) (lf 12148170899)) (lf 132505178595529) (lf 3178761)) (node (node (lf 12819095703) (lf 8412670166292385923136) (lf 12819095703) (lf 12819095703)) (node (lf 12953575599) (lf 6051252714582900473878) (lf 12953575599) (lf 12953575599)) (lf 122060489244874) (lf 3293521))) (node (node (node (lf 1613957) (lf 14228185172) (lf 1613957) (lf 1613957)) (node (lf 1368201) (lf 131957099724906) (lf 1368201) (lf 1368201)) (node (lf 8486430125394151096454) (lf 7969930278730879074340) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407411962027)) (node (node (lf 1187857) (lf 126454307012636) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 1103500667102363686) (lf 7449600047) (lf 7449600047)) (lf 114912724082885) (lf 2007267)) (node (node (lf 50031738724379) (lf 126455917625396) (lf 50031738724379) (lf 50031738724379)) (node (lf 1098979476296319140) (lf 972878683709308936) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 14295916739) (lf 3326223)) (node (node (lf 87046201075363972919820304) (lf 8634031099575349706824) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691323553) (lf 6494019608349008805910) (lf 106115691323553) (lf 106115691323553)) (lf 53332689952801) (lf 1026906486007955484))) (node (node (node (lf 900799099506311300) (lf 786443) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90067113590792198824411146) (lf 1103503963624030216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512069) (lf 7969885243834116915238) (lf 13490512069) (lf 13490512069)) (lf 15906676909)) (node (node (lf 11879456905) (lf 954857684774584364) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 134704671424600) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 5436465227) (lf 7986667575)) (node (node (lf 8043618172539944263818) (lf 12214599734) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076653868811560468630) (lf 828744804203675660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 52232775721031) (lf 3326247)) (node (node (lf 12013854883) (lf 128656551526476) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 7969885235038023893014) (lf 14161584323) (lf 14161584323)) (lf 15504007363) (lf 1026919677798285323)))) (node (node (node (node (lf 1335429) (lf 1053944576715079738) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 8855491114249139077204) (lf 12148056197) (lf 12148056197)) (node (lf 125907840311491) (lf 972878685319921696) (lf 125907840311491) (lf 125907840311491)) (lf 15504007367)) (node (node (lf 95118293082253) (lf 8855247889082935050268) (lf 95118293082253) (lf 95118293082253)) (node (lf 24741897609229) (lf 1103503964563554326) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979623499) (lf 8191327243009885143088) (lf 58829979623499) (lf 58829979623499)) (lf 16040911055)) (node (node (lf 14295474323) (lf 7527172400960118521908) (lf 14295474323) (lf 14295474323)) (node (lf 8855301943827497320592) (lf 6272523563778688778248) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 62127843434569) (lf 140753998954686)) (node (node (lf 4228112411) (lf 12483035194) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 7674638245168773726220) (lf 1564735) (lf 1564735)) (lf 1777864) (lf 3211591))) (node (node (node (lf 4630585349) (lf 13422362631) (lf 4630585349) (lf 4630585349)) (node (lf 15503646887) (lf 131956025983066) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172895966150788) (lf 7969759141945038684196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1974473)) (node (node (lf 1433745) (lf 8634031075386093895708) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907596) (lf 134702523777060) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8634058124478226456714) (lf 7969885257028256448574) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16175177905)) (node (node (lf 100615985488019) (lf 12080300084) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824099) (lf 6272631650169745866760) (lf 12550824099) (lf 12550824099)) (lf 132505178546321) (lf 3326217)) (node (node (lf 1318945) (lf 116561118134336) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 7305631311597431685142) (lf 12819325087) (lf 12819325087)) (lf 999919527894007962) (lf 3318163))) (node (node (node (lf 188423) (lf 704519) (lf 188423) (lf 188423)) (node (lf 12416491657) (lf 1103469878763061256) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 828759099599880230) (lf 1646665) (lf 1646665)) (lf 1071986469458690218)) (node (node (lf 5435957261) (lf 7084369473998944649260) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 134702523826218) (lf 11745452199) (lf 11745452199)) (lf 112713566560397) (lf 2023635)) (node (node (lf 85232590831888008332066826) (lf 7822284278442500816950) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 531458844581576726) (lf 7305793433487435923464) (lf 531458844581576726) (lf 531458844581576726)) (lf 981901281160872082) (lf 3244315)) (node (node (lf 88521290514576) (lf 13422559304) (lf 88521290514576) (lf 88521290514576)) (node (lf 141300197630113) (lf 7674638250666331865110) (lf 141300197630113) (lf 141300197630113)) (lf 53332622835744) (lf 10470121500))) (node (node (node (lf 352267) (lf 15301927012) (lf 352267) (lf 352267)) (node (lf 129204361732267) (lf 1103472078054785036) (lf 129204361732267) (lf 129204361732267)) (node (lf 14564270279) (lf 909828291207708714) (lf 14564270279) (lf 14564270279)) (lf 62129856929895)) (node (node (lf 14027202705) (lf 116559775957036) (lf 14027202705) (lf 14027202705)) (node (lf 11216124835161333661712) (lf 1103490773108179006) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 5302214727) (lf 2105589)) (node (node (lf 18143888236557) (lf 128655075131446) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526453) (lf 7674521151578461880332) (lf 12953526453) (lf 12953526453)) (lf 4353854988144777773078) (lf 3309867)) (node (node (lf 8338730055520019054755) (lf 1053958868151484500) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 8781623039076013375510) (lf 15235342531) (lf 15235342531)) (lf 8634112179769926238370) (lf 1080962875676033076)))) (node (node (node (node (lf 1335431) (lf 918839882200645643) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 128649974775894) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713432342661) (lf 7969849211738563002400) (lf 112713432342661) (lf 112713432342661)) (lf 16577781959)) (node (node (lf 112710479093893) (lf 100066027552796) (lf 112710479093893) (lf 112710479093893)) (node (lf 24741830492172) (lf 1103475377931894816) (lf 24741830492172) (lf 24741830492172)) (node (lf 113813212455107) (lf 891820490707484740) (lf 113813212455107) (lf 113813212455107)) (lf 62129856716849)) (node (node (lf 14295670941) (lf 918833286473154612) (lf 14295670941) (lf 14295670941)) (node (lf 3557187619) (lf 5682272789415183171592) (lf 3557187619) (lf 3557187619)) (lf 62128917192781) (lf 2105537)) (node (node (lf 6375858207) (lf 126456320278586) (lf 6375858207) (lf 6375858207)) (node (lf 96111964126363120197550110) (lf 936849886958714892) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 51683154083914) (lf 3162443))) (node (node (node (lf 9463472261) (lf 1026932871938015243) (lf 9463472261) (lf 9463472261)) (node (lf 12416508069) (lf 15435874400) (lf 12416508069) (lf 12416508069)) (node (lf 56630687948871) (lf 891813892295540772) (lf 56630687948871) (lf 56630687948871)) (lf 60480320979018)) (node (node (lf 1695883) (lf 1035913683048071196) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 1103492970386636836) (lf 3288719403) (lf 3288719403)) (node (lf 44535388921925) (lf 7674737355146901635140) (lf 44535388921925) (lf 44535388921925)) (lf 141303419117745)) (node (node (lf 819742003734659206) (lf 8634058110177997701172) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3557179428) (lf 828753600028393480) (lf 3557179428) (lf 3557179428)) (lf 1080978823360118928) (lf 3260685)) (node (node (lf 53330676293663) (lf 1053947873035288640) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 6272631657866327261206) (lf 1581121) (lf 1581121)) (lf 52232909938767) (lf 3252619))) (node (node (node (lf 1237127) (lf 14630838362) (lf 1237127) (lf 1237127)) (node (lf 1515697) (lf 1103478674856214536) (lf 1515697) (lf 1515697)) (node (lf 48933703852103) (lf 891813892429758502) (lf 48933703852103) (lf 48933703852103)) (lf 16175177963)) (node (node (lf 3288604689) (lf 102266124582956) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 1103490772168654896) (lf 16040452263) (lf 16040452263)) (lf 130306155323533) (lf 1728691)) (node (node (lf 102814874558611) (lf 8412634131997808754742) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642841239) (lf 7969885227341442498568) (lf 105015642841239) (lf 105015642841239)) (lf 48384216547396) (lf 3277089)) (node (node (lf 1335331) (lf 131954818023496) (lf 1335331) (lf 1335331)) (node (lf 1153027620231053472) (lf 936849887629803542) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 7181475939) (lf 1026915279751708683))) (node (node (node (lf 1400971) (lf 15436177510) (lf 1400971) (lf 1400971)) (node (lf 102816082649251) (lf 1103486371706159116) (lf 102816082649251) (lf 102816082649251)) (node (lf 14564270277) (lf 7305793452179133595690) (lf 14564270277) (lf 14564270277)) (lf 62129856897071)) (node (node (lf 3422740499) (lf 125355869110316) (lf 3422740499) (lf 3422740499)) (node (lf 12953460911) (lf 1103490773510832196) (lf 12953460911) (lf 12953460911)) (lf 7449731143) (lf 17249001711)) (node (node (lf 2147721228) (lf 109963645616186) (lf 2147721228) (lf 2147721228)) (node (lf 34088820293674) (lf 828747003226963980) (lf 34088820293674) (lf 34088820293674)) (lf 5973401685) (lf 3309873)) (node (node (lf 10773132750418740527108) (lf 8486484175180238897236) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1613893) (lf 7674638252865355120666) (lf 1613893) (lf 1613893)) (lf 6778798116) (lf 12080021515))))) (node (node (node (node (node (lf 548871) (lf 100064618610742) (lf 548871) (lf 548871)) (node (lf 12148056227) (lf 1053958868151566420) (lf 12148056227) (lf 12148056227)) (node (lf 55531042086981) (lf 828753601639006240) (lf 55531042086981) (lf 55531042086981)) (lf 9003074083391570215076)) (node (node (lf 42334217674757) (lf 16107266160) (lf 42334217674757) (lf 42334217674757)) (node (lf 8633859947400709554314) (lf 1103469879702585366) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399305) (lf 1071957878195994672) (lf 14027399305) (lf 14027399305)) (lf 16175194343)) (node (node (lf 1728659) (lf 100067638165556) (lf 1728659) (lf 1728659)) (node (lf 106114751766673) (lf 1103500669518282826) (lf 106114751766673) (lf 106114751766673)) (lf 13893198023) (lf 17248805055)) (node (node (lf 87971467575436) (lf 8855392020763685584954) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015911211163) (lf 7969732107153134878732) (lf 105015911211163) (lf 105015911211163)) (lf 6510288981) (lf 3309887))) (node (node (node (lf 1335443) (lf 12886007872) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 16107044950) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747289221) (lf 7969903254934091546656) (lf 117111747289221) (lf 117111747289221)) (lf 15504023753)) (node (node (lf 7527046280383705464964) (lf 8486367050803601473564) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 1103496268653133856) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314784459) (lf 972886383511928902) (lf 129207314784459) (lf 129207314784459)) (lf 16175194349)) (node (node (lf 116560313335940) (lf 8412670159695316156468) (lf 116560313335940) (lf 116560313335940)) (node (lf 12282405043) (lf 7674521149379438624776) (lf 12282405043) (lf 12282405043)) (lf 101553901350691461298454544) (lf 3227907)) (node (node (lf 10671579287) (lf 112163071557696) (lf 10671579287) (lf 10671579287)) (node (lf 12953575611) (lf 7969930265536739541004) (lf 12953575611) (lf 12953575611)) (lf 122610245066907) (lf 3211601))) (node (node (node (lf 11074117765) (lf 13691347020) (lf 11074117765) (lf 11074117765)) (node (lf 1450151) (lf 131956697071716) (lf 1450151) (lf 1450151)) (node (lf 127007486189767) (lf 7969876235535350530084) (lf 127007486189767) (lf 127007486189767)) (lf 131407546245291)) (node (node (lf 1695903) (lf 8634103132980131954716) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 1103486373450989606) (lf 4228243499) (lf 4228243499)) (lf 43985633099788) (lf 679987)) (node (node (lf 5905842198) (lf 1080962874132398132) (lf 5905842198) (lf 5905842198)) (node (lf 12416622771) (lf 882806691161735176) (lf 12416622771) (lf 12416622771)) (lf 6107603027) (lf 3244303)) (node (node (lf 4362346513) (lf 131954281152576) (lf 4362346513) (lf 4362346513)) (node (lf 35738289045536) (lf 828753600967917590) (lf 35738289045536) (lf 35738289045536)) (lf 122610177917086) (lf 1105931))) (node (node (node (lf 9740205138888510980100) (lf 131950455947360) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32438747504683) (lf 1103492968507588616) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933166948361) (lf 1071957877524906022) (lf 48933166948361) (lf 48933166948361)) (lf 16175177933)) (node (node (lf 11879456909) (lf 900814489917128748) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446959) (lf 134703463465030) (lf 62126769446959) (lf 62126769446959)) (lf 1062963875027697804) (lf 2023543)) (node (node (lf 120409073868947) (lf 12214517814) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653869361651925142) (lf 6051207673089068548108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14295916741) (lf 3211559)) (node (node (lf 12013838499) (lf 13690994764) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 7453367393773962166294) (lf 5033746499) (lf 5033746499)) (lf 15369789635) (lf 918833285130780683)))) (node (node (node (node (lf 1106053) (lf 12214951990) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 8855464092651374805076) (lf 12148121765) (lf 12148121765)) (node (lf 117111478853827) (lf 882806692772347936) (lf 117111478853827) (lf 117111478853827)) (lf 61029808136231)) (node (node (lf 81000834017446539126980612) (lf 8412526031313100505116) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 134702523662358) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 7969885249331675054128) (lf 50033081294923) (lf 50033081294923)) (lf 131407411994831)) (node (node (lf 12013756563) (lf 8633913994989921583156) (lf 12013756563) (lf 12013756563)) (node (lf 16174817457) (lf 1103512765488545886) (lf 16174817457) (lf 16174817457)) (lf 16040714439) (lf 16040845503)) (node (node (lf 4228128799) (lf 8634058113476532584506) (lf 4228128799) (lf 4228128799)) (node (lf 104466155389082) (lf 7453250294686092181516) (lf 104466155389082) (lf 104466155389082)) (lf 14564360392) (lf 3227973))) (node (node (node (lf 1089541) (lf 109960223178824) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 125358956118106) (lf 15503515811) (lf 15503515811)) (node (lf 7822338331541218279556) (lf 828753601907441700) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16175112393)) (node (node (lf 1187979) (lf 109961632350236) (lf 1187979) (lf 1187979)) (node (lf 130303739076749) (lf 1103473179177041956) (lf 130303739076749) (lf 130303739076749)) (node (lf 129207314768067) (lf 999913478834339920) (lf 129207314768067) (lf 129207314768067)) (lf 141303419363505)) (node (node (lf 5838921751) (lf 116560312827956) (lf 5838921751) (lf 5838921751)) (node (lf 12550856883) (lf 7305631303900850290696) (lf 12550856883) (lf 12550856883)) (lf 132505178579145) (lf 3211529)) (node (node (lf 14966579351) (lf 8486457142587358347328) (lf 14966579351) (lf 14966579351)) (node (lf 12953575583) (lf 6125039690877872898070) (lf 12953575583) (lf 12953575583)) (lf 122060489244826) (lf 3342673))) (node (node (node (lf 13221798021) (lf 14227767307) (lf 13221798021) (lf 13221798021)) (node (lf 12416589989) (lf 1103458883646619656) (lf 12416589989) (lf 12416589989)) (node (lf 1035937878814244998) (lf 8781623046772594769956) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 131407411765419)) (node (node (lf 1140957193) (lf 128653330300956) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 1103503965637296166) (lf 11879702699) (lf 11879702699)) (lf 130306155323595) (lf 2007251)) (node (node (lf 50031738740763) (lf 128654940913716) (lf 50031738740763) (lf 50031738740763)) (node (lf 1499191) (lf 999900281473581064) (lf 1499191) (lf 1499191)) (lf 14295916691) (lf 3162391)) (node (node (lf 106113677910173) (lf 116561655005256) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744801) (lf 828755799991205910) (lf 141300197744801) (lf 141300197744801)) (lf 53332287299617) (lf 1053928083772227612))) (node (node (node (lf 1138699) (lf 1138784) (lf 1138699) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 1103512759717183496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514274869385) (lf 7969930279830390702118) (lf 110514274869385) (lf 110514274869385)) (lf 15906480301)) (node (node (lf 14026940553) (lf 954857685445673004) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795126800) (lf 134705074077790) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 5436465223) (lf 2023655)) (node (node (lf 8043618171440365453450) (lf 8486529194683838267446) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115288719541) (lf 7231799293808627335180) (lf 106115288719541) (lf 106115288719541)) (lf 52232775720983) (lf 3162411)) (node (node (lf 15235080355) (lf 131955086458956) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 7674755344256643710998) (lf 15235326147) (lf 15235326147)) (lf 15504007331) (lf 1035926879402246196)))) (node (node (node (node (lf 1597573) (lf 12483354682) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 128657088397396) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182403) (lf 999900283084193824) (lf 125908377182403) (lf 125908377182403)) (lf 16577847527)) (node (node (lf 112710479126669) (lf 98966515908636) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055082509) (lf 1103512760656707606) (lf 26941055082509) (lf 26941055082509)) (node (lf 99739700883462732043010058) (lf 8781623053369664536624) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16040911023)) (node (node (lf 14295670931) (lf 900818887963639860) (lf 14295670931) (lf 14295670931)) (node (lf 1466419) (lf 6493884492663606050824) (lf 1466419) (lf 1466419)) (lf 62128917192783) (lf 140753462083774)) (node (node (lf 6375596059) (lf 8486529196882861523002) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244535) (lf 7969786150348663422988) (lf 35738356244535) (lf 35738356244535)) (lf 14564360392) (lf 3227975))) (node (node (node (lf 2483134469) (lf 13422878792) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 1053967664244621408) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172896167501956) (lf 828759099465662500) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 131956832239816)) (node (node (lf 1695889) (lf 116558702215196) (lf 1695889) (lf 1695889)) (node (lf 1062944631225090188) (lf 1103486373316771876) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8634058123378647646346) (lf 7969930293024530235454) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 132507057660081)) (node (node (lf 86871553228934) (lf 981883681256456244) (lf 86871553228934) (lf 86871553228934)) (node (lf 12550824083) (lf 6493992579054663139336) (lf 12550824083) (lf 12550824083)) (lf 1080978823360118984) (lf 3178765)) (node (node (lf 2214846493) (lf 981890277923536960) (lf 2214846493) (lf 2214846493)) (node (lf 12819292335) (lf 7674566193072293806102) (lf 12819292335) (lf 12819292335)) (lf 1826911) (lf 3342687))) (node (node (node (lf 319495) (lf 1106006) (lf 319495) (lf 319495)) (node (lf 1515685) (lf 1103472077786349576) (lf 1515685) (lf 1515685)) (node (lf 44535120453701) (lf 7969786164642314584102) (lf 44535120453701) (lf 44535120453701)) (lf 1071986469458493610)) (node (node (lf 2214731785) (lf 7822239236948668891180) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 1103500667370799146) (lf 12819226795) (lf 12819226795)) (lf 130305886871693) (lf 2023603)) (node (node (lf 85232590957989897477251082) (lf 864791190456238134) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015777091751) (lf 7674728314962298044424) (lf 105015777091751) (lf 105015777091751)) (lf 1744981) (lf 3277083)) (node (node (lf 105563922088092) (lf 125357748158536) (lf 105563922088092) (lf 105563922088092)) (node (lf 869299194036617376) (lf 7969786155846221561878) (lf 869299194036617376) (lf 869299194036617376)) (lf 53332220182560) (lf 810742494416699403))) (node (node (node (lf 614411) (lf 15301959780) (lf 614411) (lf 614411)) (node (lf 102815948431523) (lf 1103473177566429196) (lf 102815948431523) (lf 102815948431523)) (node (lf 13490512009) (lf 936849888971980842) (lf 13490512009) (lf 13490512009)) (lf 62129856929871)) (node (node (lf 7674638256168252833928) (lf 11543429164) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702701) (lf 1103492972131467326) (lf 11879702701) (lf 11879702701)) (lf 6375989323) (lf 2105581)) (node (node (lf 2147721242) (lf 131953610063926) (lf 2147721242) (lf 2147721242)) (node (lf 105565532897460) (lf 7969669056758351577100) (lf 105565532897460) (lf 105565532897460)) (lf 1777753) (lf 3178801)) (node (node (lf 1351717) (lf 1080980466318360660) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 8191075029336124031002) (lf 14161633475) (lf 14161633475)) (lf 1876069) (lf 1080962874132037643)))) (node (node (node (node (lf 1597575) (lf 105562176749632) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 786518) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377215173) (lf 8191210140623480274976) (lf 125908377215173) (lf 125908377215173)) (lf 15503777959)) (node (node (lf 112711552835717) (lf 8412553052910864777244) (lf 112711552835717) (lf 112711552835717)) (node (lf 26391299260428) (lf 1103478676466827296) (lf 26391299260428) (lf 26391299260428)) (node (lf 120410416455883) (lf 909834889216999492) (lf 120410416455883) (lf 120410416455883)) (lf 7584202832)) (node (node (lf 14295670917) (lf 8855355988668131672116) (lf 14295670917) (lf 14295670917)) (node (lf 3557187603) (lf 5903633718300100444168) (lf 3557187603) (lf 3557187603)) (lf 62128917192777) (lf 17248952513)) (node (node (lf 10805829787) (lf 128655343566906) (lf 10805829787) (lf 10805829787)) (node (lf 11732412989545260630046) (lf 972878683977744396) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 51683154083866) (lf 3195211))) (node (node (node (lf 1122437) (lf 1053954470104891403) (lf 1122437) (lf 1122437)) (node (lf 11208532105) (lf 15704342624) (lf 11208532105) (lf 11208532105)) (node (lf 98530627489893313900199942) (lf 909828290805055524) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 60480320978986)) (node (node (lf 1302663) (lf 1053928081825988636) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 1103496268921569316) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921869) (lf 7969885260326791331908) (lf 44535388921869) (lf 44535388921869)) (lf 9445818464107209818288)) (node (node (lf 2214780937) (lf 8855419039062914973748) (lf 2214780937) (lf 2214780937)) (node (lf 3557179428) (lf 7305658325498614562824) (lf 3557179428) (lf 3557179428)) (lf 1080978823360086160) (lf 3293453)) (node (node (lf 4362346525) (lf 12885688384) (lf 4362346525) (lf 4362346525)) (node (lf 35738356162593) (lf 6493992586751244533782) (lf 35738356162593) (lf 35738356162593)) (lf 105784551419033653416149022) (lf 3187075))) (node (node (node (lf 1368199) (lf 14630469643) (lf 1368199) (lf 1368199)) (node (lf 1450121) (lf 134702523547656) (lf 1450121) (lf 1450121)) (node (lf 44535120453641) (lf 909828290939273254) (lf 44535120453641) (lf 44535120453641)) (lf 15906726117)) (node (node (lf 5436088337) (lf 105564659515436) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 1103496269726875696) (lf 16040583343) (lf 16040583343)) (lf 130305886822541) (lf 1108019663920054450)) (node (node (lf 120407060603027) (lf 112162400469046) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642742935) (lf 7969930263337716285448) (lf 105015642742935) (lf 105015642742935)) (lf 5704925252) (lf 3195173)) (node (node (lf 2617548835) (lf 954875277631717452) (lf 2617548835) (lf 2617548835)) (node (lf 1153027619828400288) (lf 972878684648833046) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 6778806339) (lf 1053936877918584843))) (node (node (node (lf 1663115) (lf 1080992560946429963) (lf 1663115) (lf 1663115)) (node (lf 129204361715875) (lf 1103489670241091596) (lf 129204361715875) (lf 129204361715875)) (node (lf 119310502109321) (lf 7969876238833885413418) (lf 119310502109321) (lf 119310502109321)) (lf 13503521126143666798638)) (node (node (lf 5570224147) (lf 126455380754476) (lf 5570224147) (lf 5570224147)) (node (lf 16174686383) (lf 1103496271069052996) (lf 16174686383) (lf 16174686383)) (lf 14027448523) (lf 17249001695)) (node (node (lf 10805813403) (lf 112162668904506) (lf 10805813403) (lf 10805813403)) (node (lf 34088820293658) (lf 7010456379322219577356) (lf 34088820293658) (lf 34088820293658)) (lf 53332287348809) (lf 3326257)) (node (node (lf 10773348927599370608674) (lf 8634058127770183745620) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 55530505150531) (lf 936849887898239002) (lf 55530505150531) (lf 55530505150531)) (lf 55531914428452) (lf 12080734260))))))
set_option maxRecDepth 524288 in
private def p30991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1643914d0187e23402136c07504d91f0606d8db28f7f13c46d147bd858236923ddc4ef1b591ee60388dae80cf014c033422780ae089a047c071011d09be03a826e82ab01cc0aa444180b21102045c0710115126603b8498887f016421f444380b2110a0abc07302ad04ce02a8132892f01dc24b408d80e20232048c07101211ede28e84c4893701dc24d400d8f7a00323b0c7bd0ec11ed63df8da88e431efc390479d8f7e1e723c4c7890f6d1ebe3c487ae8f231e243c847b38f6a1eea3b1c7b50ec51e363dc87b28ebb1ee43ae47258f821c923afc7c10f191c9e3e0875e801b1c9c00647258e4a0032390c721001936ee02b8dba9a5301f46944d2380fa348a692c07d1a4934460258d109bd703cc67644b180fe12c2054c0790151029e03c80a6896701fc25944b780fe12da11cc05f04710a3603e828c850b01f4142428780fa0a1a144c07d0511337603e8cdc851701f4145444d80c2113209ec05d027901b602d806c814b01e405240a380f2028a09bc05d026d181e37086068ad71b8c2b5434d8dca0d3266bc07b19ad05ae03d816a82d301ec0b4416f80f605ba227c061089d1146030845099ff1b9467f4cf987e233e2667c05f199d1dbe3b7826e9bd31bac3644de78cd61bea6f2c5f10059378e080813980ba04e209dc05d0275378607281d49bbf19bc1594ddd858203741df82ec9bb701740d0813a8f0b19bc27045bd8b7a1e141cf445380c2114a6ecc4550b29357633182b48f0f1a043c1c71b0e2d1da63da8786873b0b2402b8195073a35743b487bd0f051e8e3c487a29baf14bc27047518f7e1d426eac07101a60a5c01b808a9ba700a421a4dd18342032a66fc07d19bd1d2628686248453015c11440ad8e9202b26e7c0f51b9b140c0654dcb8ed6023a6e4c2fd01950bfe17f80ca9b8f09741ed4dc588be370e34e85229b831e4c3964dbf80a601dc3948daa9b7b178431f4745815a1e7c3a24dbb858a35723cfc7c10f3d36e603e82cf019512d603f84b49b6f0c2c0654db581e2075225cc07f097136ce23285209b631bb43644daf8062023a3b9c7310ee536ae276805307ce36aa6d6c0531b57117c220474d8e9a02b23a1c0ad0e861efc396806699d317346744da98e8602b26b0cd6104511e163c280ac873b0dec1ce4da78e621dea6d2c3bf05e5368e2e685268f0b1d243dc87849ad300340568d690e491dd63da87749b4304046cfc05d035e04da3c7c7bd0f1d36760f282b48f371e243cd476b8ed602b26b5c7450159054e1bd80ad1ad6054a674c0ad0a4e33a43a14d9b8e621cea136c37b04d936662a485b90b3d365e03a826c9b2b1ebc3c487409b271dd43da873e9ae701e407382ab1ae51d2e3a580ac9a170c6c1a0476f8ede342c1764d9186360e026c7c37307b1363611d83649b1709741ee4d8984a60f626c3c3df1ae303946b84d858a0a032a395c0e30e55356605980b91ab1360e18d833e9b031efc3b74d7f8f7a1da2398c7bd0e6135f601f8d028e731f0439c4d73808e028a3ccc7670ee31f043b8476b8e861efc39b476581a60a5c177472b80f200f405147298f3602b4395874c8e471d943b587230e521cb43cc8d728e8f1d1c0564d739ae6019a3cbc7bd0f2d0d660d6805d06b204ea6bdc76b0f6a1e626bcc08b05da35de39c87c10ef135d603f84ff01951df6394877c9ae700142204d7180f206146ac474f8f7e1d3a3abc7b90ead359e6b387649adf1efc3b247538f821d4a3c9c7bf0f2535b60aa80ad1ad71d4c6b4c7c10e8905b603d816c9acf1efc3964d5f80fa357a67bc07f19ed3596394876a9ac7177431e4d618ed602b4394874a9abf0b5c144417180f605c26aec1e3044d05c608481709ab70bb405687770f7e1d0a6acc0450145355e28984e09aab085c6864d5380f605c26a8c71b0d0e1c4a0f7c6e3083215aa0f6c1ed03de1b7a6a7c51f0ba10cf60fb833c9a9b07042e94d4b812e13aa6a4c14d02ed351e17183c29a8b15142ad4d438b0235060e485d29a7f33ec0164d3d83920f1269dc5490b3d34e60e283c4998b15fc21d8cc49a6f04bc1aa4d358a661afa699c0f307bd34c61c6838f066a0a1a697cd2b0dbd34b635386fa9a57009c01485f49a5307cc16c82869a4f1bb42c0812f0ae9349616b8284838f0bac0e383c89a470b541434d218cd6109427045418cc2129c27045378a6e02dc2a04d1f8af634762a285589a37004c014842e9a332e8c14b8c8c9a2f079c0f283909a2b0e341c8807d03ca0b5c1434d13874e0e32688c349020a0482672c3f119c9343e03f850707e212e2686c6e506ea0d32685c7bf0eed342605980b70b8d341e38e86fa9a0b02dc06381d4889701842254d0380b603ac0364d0180c2141c22686158c2a187436f4cff86520d3267ec0bd018600b267dc1e703d21b7a67cc0610a0e112a67bc509097133d628880ca99e7041c2aa4cf18a0633be0d285c68f631efc3d841db8202048a0ebc1db0166075a676c5030a7d33ae078831499d31efc3d24ce78dde18da672c07f0a0e12c210fc1a503a9083610f820d0059338e36786fa99c312542ce4cdf85b20a2266ec1eb0509336e33786fa99b312542d14cd7822205aa66ac54d0a9e00b2669c2e90d493346190839706f9333e0f582d5047133362dc85490b39332e4dc89bf0afe2692664c2e90531331e28d851f13cd) (ReplayFast.packedGroup 6 0x3544441826b1e560e5438e8f5910fa1bbc38986730c7e177443b866b110e21bc05e80af09ca189c29f44e580fe01e403e84e518ee106c28f883a9eb31bac2f086c89aa301fc03e86610cb217642f586c90dd621f2629cbe900fe01e433384e70cce14bc6294c818dde354263ec07f00f6150c2a385b310c1314e3f280bb00fe01f401186ad0cae220c1358f5f1076214405e8025002201f4315863110fa113443b8433080a320463e860f18a52fa67a680bd015e2fa47ac86350a792e3614b8b8c9eb33d343f28be910de3d6431a88869eb3211c428807f004a004403e851d18ee220c7108877086a101c6504c7784d631da5f4c84710a221bc05e80af004a00447b1883a96df146c34f480980fe01ec2d84805900a2dd425e8b6e900b12fc2608be89007147c34f48018a3a17423e4c8090f9220147a888011db2200a3e4c80900f201ec7ac87c9030e200c0da8f658b7216042e94f638a7210bc28c840119413d660a68f59101138ee32e8e3a9ec3101c2fd4f5f8c5608e263ac26b092a31d27aec6650df53d6e24a8ccc9eb336644014f578b8e1c5a7aac6e308321bec38f853e96ff0c641a0449183f6360a247c48f092235a25bccb6316f20d445bf4f53892a18f27a8c07f00f63d0a69bc6ed1a6d3d3e2a2857d0ab53d3640d880f06420dd41a087fe9e97177413584950c853d262a38f478b0e156a7a2c07900f6061a7a1c54b0b653d062a48cd89e7f1c7438a4f3d8c261b7a79dc07d00f23cea71dc07f00fa38ea79dc30105693ce62ee85fc9e6f083c15b4f358dca1bea799c53f09cd3cc617186a29e5f151c2ad4f2d8d021afa394c729087d3cae135837c9e531bd40f8c1f103e61b7a793c6f5066a3c9636f81f307213c8e03a82bd0e953c8607a853c8e43015c0ef87209e3f01dc27b87b49623034c06e8b109e3b077c0fe4f1b83520e1c0b44f1981e23c5e0d180ca9e2b03c4789c1a501953c46651846519593c3e2b4858e9e1b143c2284f0b8cba194a784c04100d93c1e2a3859e9e0b17742ff4f039de6032c03d83909e030ba41e1444389de117c73584429dff0a446cb4efd806212fc0464efb8b36125a77cc04b024d18ee31d84989def151c6704ef59b36022a779c07d05ae032a778c6610ca93bbe027802c9ddb1bcc36f4eeb81320ad2774c2bd03c20a441374ee78d3a0bca772c1a7021204f2763c5071d8d3b8e0d4838705ae0eea770c3871a493b7e04484ca9dbb0ab407380a69db70e84197838a9db3151476bc5790ab53b562ed86c89da7176c2fe4ed1841e0d32095c10302d10496095801302493b3e2a581ee9d9b152c2b54ecb8cba1bea764c0e90a793b1e1f8844c9d8b01c403a843783f60a72216c42d002e10da761c2e91d83147c3524ebf81d2029a75ec6db0c0d3aee19483909d7310943034eb784f60e4275ac5b70b5d3ace2f286529d63129c2d64eaf87fa15aa756c1610b5d3aae18b83409d5301cc03b8e769d4f1c7c18783de9d4b1d7c3d34ea38e3e1bea750c1c90bad3a7e2f485e700593a762a585ac9d371b542d64db785f636da74cc7111d2f1b2c37d4e958d16032a749c65f0df53a4633986409d1f09ec32a4e8d8dc61bea745c27b07153a2618486be9d0f07941434e8580ee01c473f4e8380ee01d473c4e8186020f6273fc51d098d39f6386838c9cf707140bc4e798bba190a73bc5470b4539d603c80e5019539ce03c818688d70fa4235844a9ce301240524e6f86f60e7a5cac0db019e03645ca4e6d888239ae6e080669b9b06940798dcc9cd317ac3294c8b9cd2323c2338c8a9cd3116c2308c8c9ccf00f40524e6585a61ac428286989cc7069c08481689cc319bc2744e5f8b4e335a72ec103033e05fc0b44e218cbe388272dc16902da04442d642ab855606140eb4e59835a04da72bc03300cd37962f98de49cab16642e34e53879a3942155c3d11ae2061402282ad055638bc3718e4c9ca303c40ec43f58de21c421f9c3f507e61b7a0a9c075058e054a727cdef085d39361ea86fa9c9714042264e498d121c42723c3270699391627887b49c8706bc09e4e418cc2196271fc6910e2138f632e8e3b8d02195a6e8c05d1ba11ade35e86b70df538e633386fa9c6f06c41dd4e358cce38ce38d86fa9c630cbc1c843a5874a032a67ac1b119e938be091812b020a0d32716c5cf0a4138ae1f1843e9c531a0c0654e279bde10ca712c50d08a533d616f8cf49c4714342284e218bca196270fc65d0cb138760d68dae9c3714342254e198a02384270bc4c301193856280844a8d73186422946b38d721acc37d4e1386360df2708c3e90895383e015843086ff0c841bf41338ae604ca706c0270441382e089820700591ece38386fa8cff1ecc33f4e039c060eea704c3e908a533ee67d82209acf019c6b38dba9c0f1cc40334e058dca0dda701c2df0e2138061f184409bff0f2c0ec4dfd835a04ea6fdc3e908da10ca6fcc7a50a4137de33086fa9beb0de41de83ba9be70fa4219476f80ea0a440f0876e9be303cc0ea47738ee6019a6f7c3ef07da1b7a6f6c1970f69378618c833e9b970afc6e2c0d3006e0a5c6bc4dbf81e614e26d9c51b098936be08081369b5b151c200855886d706146f0436386c61b5c1b54d7b9af611023b7c2bd0edd35e60388d789b5301c46e54d6180ae35826d2c0e11b89368e27a8dbe8e47)) (q (ReplayFast.packedGroup 6 0x3cac3f547dd8fda1bdc0388075107a19bc33386610fba21cc438829b05d2208c039807700ea19043e486430ce621ec36286ef0e260e041d388128fdb3b143f986630cde1fb23f9c7d90cc21fca3fbc32f06c91fce74187de8fdb3a0c41f47eb874e20423ebc7d70fd91f9e314887a8faf01dc03884c71fba1fdc3eb87e70a3a1faa3ebc7d71fba1fdc34e807700ea198432087f28fdb1f9c33586610fd91f5e3eb87f71fbb197433287ed8fe63a0c3f647d78fae1fcc7ee887b1d0618a43f64fdd8fae1fcc03b87c88faf01c403a866305361f5a7edc3a70e253f661d58f709faf03643914fd586520e327e9c2911bb939b628582d90c9e1a62391ce6d0e453f4617b82209f9f101c7824f6f9426101c4f5411182223dba7e6c1df0592089a733c0e31ccd3f2e01f81da9f93152c2d74fc7835604aa7e2c5ef00593f0638f86be9f770f9425e8496889b18642264d2383d6348a7d6c1f10dbe194414643f587ea0eea7cfc6610be212943294f9d84f60aca7ccc7270ecd3a9623184c30072035427783e31d4a3e143ca87970ebe1ea420485870a413a9623184c3007203542be858108123a942904f818afa16045054f23808612040364f1d86321b226ffc0c30162018402d801f001e18cc31a84350a7a122a6ecc60f1f01365e06180c10cce3e723b0c73b0ec208026b2c5a902d53586371858c98d71c6c3884b259b2e1dd479148538aaa1b7a417c6d50dba0db21e7c3cf0df51f0e14b81df057e37143e183bd0e761d846bf8f1d044e0cec1a783768f870a5c045461185d20f22306c58d160910e603a81e30e490f4e14b808e80a3376402840ff83be089a032c26b19a101461e9805f00ba016c7e08c6b1f5a014403284fb105e2d145af8b291682038415f85730f86095c7b68b3b1aca077c113835116a602fc0588dff1f750196030805b00ba2d6c5ae8b250b9215bc42940519f5a018402e805100ca11a40a18bea80cb0184306805d191e2fb412b80ff0c223e7a028cfad00be017427d846108be31bc5f88c9304ae066c2b980d9189a1f0c03281df1ac210e40284c6b9f32115406180b100c214fc4178c6b160a1aca635c455105e030c058853f08b631ac359482f88aa20ba7ccc455105e115402d8a6b1f313f0612e8fad08aa030c05886bb0a7d3eb60308fad1f8211847e1c45f19593f066538fbf88d232927ddc05d00b62ccc5af8b290b9a15cc4294fb983f60d12635cc6b16013eb6030805b16922d3422e8b4a8ef31c9c3bc4f958cd21bea635c01f001e1b8c3708432902f342c40b4c498de23e5259fc6e11bcd0f4e1e9886a8c2302fc058806103aa07640b98185077a372c5d2460d80c2017c6368b3f18d503fe6258469189103f63e881c5104d014615f80511ad6358439286110c1a03f407f86c887a70f4c7dd85d09f432f6409f8c0e9083116c65043d39f5a016c03083d3169211a46ec8ca687a73ee423284691f5a146428f8455017e02c40308fa103b216541e98b05197e1bec7df801f001e210431884309f433ee423484550b2a3e827dfc66711093ef625386529f733ee47ddc57f10ad3ee60308fad00b637645ae4fb78cde02842754fad8a3e221438d845708be117422a805b1f5a16545ac4fb58186007c7d54fb387ce125a7d8c5470ab13eb600f800f08aa3eb431884329f5b11547d68e8c9f5f1f8c3fd81fb10e93eb600f800f0cce180c2184fab8cce19742594fa9993a2d22736c00b000639b27d3c3191eb1327622f846519393e963368d069f4719b437d4fa180c2017422f8bed1f3f04fc6124b3f80c2017c02d845d08d22cfa6d3cda705dd20c65e28b3b027e3012417c83110a6162c41748318b02160c4184f9d8cc21a627cdcb4d02822c8a60bc13f182d3e6605880c30d6614fa7cbc3a707b93e5602f805d07620cbc1b64f9380c2017402d8bdb169204fc6084f918cda086c75ecebd06993e3e02f805d064e0da26b0c2bf1ac11c8e39182289f1b1b6436e81f49f170a347c4c32f07193e1e0d381369f0b0f8c22c843e9f07077c7c0c2cb04513dfe2b581269c0f148470387a89efb00f4071806c9ef713b425e849708121e3c3d0444d8a1e11327bcc5eb0cb5392638d8e489eef031c05b81d89eeb13547b9c3eb09613dc637887129edf169c6a94f6d80aa066c3a54f6b81ca06040514f6987f21b7a7b3c42b1ec7012c303464b8a16192c1fc84b29ebf04dc1b64f55811205f2343c6871e7f1bbc3884dd3880a35462ee85fa98fb1bc41d58f3e98ef100c2fd4c7583463bca629c187008a029a61fc4a709d12df62ed85fa8f9319d43e2c5e10c79108e33780a1056910462088423005913960098dd284d30124054426785c61a820a8cb3d18b6116c62e4087810e01ba0a7c07900fa19b410d82b6810f01e403e83010107083c158406f90361f241908f4d00fe01f43f284e51ea22184629884700de31d4441406f9e9a1f2419084e518a6211c7a888610fca1f1403f807900de004403e802300f6388443b8b7d0faa04743ff822103f62fe45c28c3f1866053c0a880870106099c134848e96fb211c03c807b011205345be4c53817a02bc03f807918a6220c33084e91eaa139a629c7e504d63d4443086e31e560e041ca871d029a1f5437d83d9023a19ac17187ff10ee2fa60fd829889cb1f943e483211e9a21445f48c7d18a6) (ReplayFast.packedGroup 6 0x127c251807f02c209dc0c385af020e1b741c68645001e049a403c3fd0abd19160168e5f1359058e0b189930b5e1b3c36a86d90aa6201c719849f0946099403f848d0c8a285c7f487f11fba0794303841b089618a42c682651cda1c641ca89811c2626144c38983198a25ea322c1eb093e128c132807f091a24ac49689270fe23f740f286070836112c7488625125219d43224e9184ca12347484fe99cf228424c0ce131301191632289289327058c4c98f9c9fcf07943034993900e16bc2a986d90daa09942468fe7132639e432086730e320e54709899a9fcf12342d786d90aa609944c98f869fcb101468f4fdf86020ae27eec28d1f8303040164f9d944a3b6451f48b38c0e0ff42ac48078b5e154c36e86d90d9e0e3437d880704ca22ca794c5311e3710742754e63940e22d469c89b091670ec438e848d1166242c4c9c7f10251242e73c890596fe25c2459c395147e227e4e28d39119d201e2d782770aa61b64251826500fe12344a78e790ff600b44a587f188521fbe10e86068fd3097415c46bd833e032a16ac3091f81058e0a58265091a058c16a87e90fde1f3c35e47ef891a099448589450c861b141c047e9893e128c03f87ef0fe21fa46248b7f100d1fc613b81670fe200b4424c42909d51fbe132848d116628fc3e7c6430f9b1b141a046bd9b22264a16ac163093e01fc16a87cf099a1f347ee8f1b0fde1af429f86271cda1c6436987f58426181a322c5e10c891fbe3e6807f093e3f7478d848d03d6398c0a582650fde1fd40a582651cf236444cd47f582963e723f7cf7b121e0e0418b8321120a1bc41b647cd8f9e127c251807f0f9a1fc43f780b10a7e1af635e8fe28fe309dc0b3889f005a03d410e82b88fdf1f341c387cf099a127c03f848d0a5e14c4313889f1cda1fbc3f881f706891fc630386d30e311fbe3f787f10f921fd23e6c27702ce1f3c24f84a304ca01fc24687cd10923f7a3e6c27702ce1f3c24f84a300fe3f943e6853f01623ca2410c58513ad1f363e78513093e099403f848d0a62227c38e87cd1042161c7874fe58a26127c132807f091a1c7c2978533113e3eb43e68f0f10413f7e44f8f299e5200b23e7c7cf1fbe3f627f1c21305713e766c8899e8f9f09dc0b384eb094601fc3e7841b085200b4425c051106d1f3e275849f094601fc7ce827702ce13ac0a584a304ca01fc246841d005a1c7441088250f9b1f3473c87ce9093212c73c88489f3b10cc007804f0f96227a412c1c502ed20864108e7910490b567ce849f1d2e3f7403f8f1b0e2907ae0f582d505193f8638b87150dde39b27efc01500260a3406281689fbb02d4059828d004e05a27ecc10302513eee0e289c69f5b16142bc89d0998b19d46624f9d870e3cc2794c0f5135b084415c47cb86060ae20b1c49f0946020426a809f0132058c03f814b0f96227c4d680c5025526b61468027025122ce4a18e791289227e139816501951f2e0bd87ca82c701fc78d82a7010216ac0b18f2911661b8430386db0da6227c7d648b3829609942468fbb0e3a3e7473c88b31cf626b27ddc07f1e363cc27cec8b51cf626c278dc2d71e3606a400d80ca924f249c73c892a9e5301fc0b38277109a00b20b1c2a70b56058c37086070db61b4c7948fad05ae227a794c6070bc61b4c1c386311cda1c6244fc2d90e31058e040889f02c53c662ad88a18d8e0d0244fc14b04ca123478c817b1b22228473c889e9e33052c132807f091a09cc0b280cb1e3205ec73c87cc9e3305ec3e741638b563ca4013801b02ce058c779828d05b21c6437786f11e313dee32186c50bba0e044864f2980fe3c6c7948f7a9f0f190c2ee894a9ef71c6437786f10ff600b413b8f199222253c49a89071e322532794cf1b1e6219cc132807f091a1bf4794802d0c821fc2798c6fb0d961c5278cc3210a8a3d62787c1c50bad381e06d8e069c1708547054153832a054a6bcc0d31af13b9e1f28f7a9d8b100c5be4eb381c23b9a221c0db08853a1623c8f0e9cdf0b1c7374da589e636926d1c0db1b453a0e3318f9c87a700dc1e9443980ae10e270bc0d51c2d397e1688f1884db0b1c13647bf81be1efa3dec0dd0f7934a62768fba99bb068409b4b1182123e1a43fc0d916211ee606787b890f71c747ec487386520e2a438c65f1d6504460d581108d0f1c6c34348658356397a3f0c64d1a511f6e16a8cdc8faf1f6442180a6886f10dc32e87db0cbe21cc3eb86630fc207ec0388075053a1f82431c4b5096600ac1fb8ead0515210e00a8017050e0324259483f8dee1c4438b86d5070e16ba391c60f0e4520f636185a2904705842d8481d82c21f9e2d786dd07211f7603980751b211f6605a80b7050e00ac25944378fb61f5c03880750fb221fc3ee8665086e21c23ecc7d70fb61f9c3ec48138a220b6406547e780ee01d4315887b0fbf178432147d98fb21f7c25d867100ee01d432185e10fcd2046286846a8fbf19b43348e8310e51f7643f86690fbd1f6e3eb87dd0fb23a143ed47f38dae0e2a3f6c71707ba19cc79847db80e201d443286630cbe1f6c21b88628fd705847e447dd8fb21f7474187eb1d0a218a3f5c66d1d0a1f6a3eec07700ea190403b807100ea0a6c34e84c68fb31bdc03b807100ea1f7432f866d0cca19ac41f88430fb219043e486430ce621ec36286ef0e260a6c1ca82e9103a))) (q (q (ReplayFast.packedGroup 6 0x34543038429024d16ae2d586dea01725b47e788fa862302040be42ff86220bfa804c9651f9e23d2803c1fb067d23665bf88d8a00b011c054500383f63ce27e7c1fb1bc113262038e7909920a547e74f6987ee3da2800c1611fff1bec36785ae9ffb0cbc1d0838c9ff31bcc3fb4ff58a86156a7f5c6d50b5d261e4e28e7913810a76044829c92df101c04484c89217011c05241639216058c4c3896f0c8a24bc45b89b51fd6282a7f6c31906793fae0e28ff707920c5c1718feb067d242e4b7871b0fe63fb4485894e9fe30b8c1594fed82c625bc4c38fed1ff2232c7f888b09fdb25bc0b1871b0c8a3e1c2468ff91fea3fb47fdcb7f12d93fe61828a1c9fef07141c8838b02960e5473d83c701020b8c15a4fef880e3dea7f6cfef13823fb44d34fef838a20940be814b01020e3c15a83951fdd3fd64a589211fdb101c2648fed1e093fce07480a49fe317747b04fef85c60f1a7f6c1f701020ada7f5c1f7056525be318896e9fd30e541e14fe389fe142c35f4fe18aa6059c2d74fd9891a39e24aecb7f12b919161d386449f3b1b5c6894f8b81020ae24b7c265091a1c6c7c3888d12de39e44b5496f8d0e223452287df16fe25ba7c3c3b10de21c527bdc8a10abd3c7620385609dd71514757c4070ab13a461f8850709653a2636e838c930f05842d787e70d9e154c1fb82771d4612cc05b80c719fa026c448416382c620744c34a1d84260aca3fac3eb0fe91fce3f98714930f261c50e4e63863228b62a486c8945719cc6b14a1d82c628741c886d11c65287650e816b0052265c25c4a1d893e058c03f89870e3619141d986fb0d9e16bc50e800f1fb128766db8eeb0195283e3568710940b01cc038817a9403133427f856b0a9a152c25c49f589063eda4ccc6250c6d263e27f853e930307144944943897213fc275493f8382175a49ec6350b2924ee3718e3292731b8c68349098aee3aba1a9c10302410d0e15382a304c5058e0b1834301420d4c44a8ef9024e0ae400a82cf051922560138029051a032425c46c1891a28cc51f8ccd144919063658d0686a70d0c0b18981113e22543208d0f04ca123448488b512721f2432185d90d821b142ee897114861bbc486871904460e541a949399cf2291a496c41b1f6d24ae29880ca912b09dc0508895111f007c44746418c82242445a896a924f18ac5214895912a3edc27f84b907f21fd2484c50b1211243e1fe8d50921312e4464c029002e049a447c0c3097119064478265091a253c37086fb0e36190245ac3b11255225603f8415085212e401680b7018e0574448c1d9030d19064a886410cea27d2447c48d04ca22367c3894e8f9f1c74388434382c61f3c4468891112a0d0c44781eb1a1e099424688b51192243c46886410cea2332464c8c9107a1904321814d0cea1764486899c919324244d048b59cf222d441e86410c8619d42ec890d125a053446248b5941e232450089988687223c0f58d0f04ca123445a899114060c6c32185d90d860d0a45ace79145a190432186750bb2243451548958f9e223444a8927116924ae3788718916b3e7445a492784ca24244cf490f8dde178c312489582c61f3c44a888c921305346c848959a16263a448c88f0e361e0c16b828d005612e4063852b1d120fd2447c50b05b2250a446c7cf02c60994246888f12122494446892b029a20f641e8642911f058c3e7888f0c6207ac6878265091a243c4938939112a19043218e910cea1764486889092732804488492784ca123449f86410c863a4433a85d9127624363778624911f09942468927121e39e47bd890d12720534447490f921e24f44498a01829a39da4a1c28d005612e23e7c98102c6250c3e749fd862e3f724fbc62713b927ce1b381a7021205aa4a1c94304ca123450e89f70c8219d43148a0513fa33344f949f7891a28245008ccd13ed287624682651286287432185d90d861b141a1c3430abe28ee0fb83fd0c0d28de079853e943b250c132848d0c8617844fac6291299250e24689f5119e227c51f8a33138a07145128579125316e42e9490b876225aa44fc3a712511f3e4c0816304ee09cc132848d113e1c7448587cf128527fe76c8a2093eb281c4ff8ccd13e9250e4678a3f138a250c4b5cb7f12e9250e1d88f8b1267052c412490b891a3e1c2468932913f250c44f8fe107620994246890a9287250c44fcfe1074e0e547318fe1074e0ec44a78395113e142c25c8029002e04a244fcf3f0e221b9c44f8a1d146e28ec4b585450bb63c727eec14b07193cc60e2817c9e230c047f14e138a8e37a62ed89ad863237a24c0c9810a1614ac1828992932f392438d8e9693271c6c35f4981860a058c4c08997054e264c25c83eb003e13ac2998c751c25264e15384b9003e09cc03f89ad1325384e1c686d10d65250e2468942935b14cc12c80f6932f058c25c801f057201fc13980991327032c4c3c3b50c89250e1328942930b07142e94933927a2514666893293073c445a649439cf224c649c8943199a24c24c0c3870c8b1c6c79841638c8a058a496ce790c82266433a89968c8b01fc25180a10c8a24b42d7855313020ae40f2804b1fb92606167828d12f70054093492d8c8a127c251815f02b60284496897b057124b603f892c92f725ec1818db892f70074060828c925b07941088fdc92531c747f046458142) (ReplayFast.packedGroup 6 0x24741c549178cd6250c48b8079013a410482e49459f5a24de4fc857f139d223e061888f0a7e138248ec889018209f482e49178db21b742aa860702ba3452363c11d1a62109420f90431c660ff43639071126e24744a28947207a245a48ac51d0a3e2452698c11d1c661b1c825854b1ea21fac0b085c30b8a15ac2d9902b0276045408d85951e4e12cc01590090dae4154698870f1292120c313894f120e25444908935129a19d428e812f17e5412e82586c720e22522839c9490b0224d2838c94f12824074490506f8bc241b633a863ea09718cc825906b8b2a15aa7afc0c1050d1b1e7af86c72087152c3f581610b86410c2d95069871a0e3c03e905aa0cf160447b506580f601f41c750618a2233ba363cf5f084a1b1c83050638b02286a363d03f0d8d41867af8425083e0ff47198cb9147d417e05780b903b23d1282ed05b005a41460ae9008a07f40ac0ae902b20a2056409b4cbb8b6e174a65cd03f1451307e24a87b69837306c65c85cf183d306e2e585c91835307660e8cb70b9a32ea82dc335066e00b282bc6c50c7d3d7e82b8f5e9a6334c41c780b50fae224282cc38f071a01f436b90549f3b3e7482346c78d8e0d02822c3a707b51b1e363831920b13d7e816904b0a863d7c8228b7f20b325a44b3895f12ea16e4670504b8a9a1b7436c866b1d7234540c18943928613a27f3c0e90a7d3d7e370832f07621bc4815838b02b2412c14381f11ebe3f9a825c3b1065e0e2c06482d90b8e22d2822d045022a367c8288ffaa08b4114370904b1ff5411636a86dd20b2411438c50598daa411c1ca8e33148223ec78089bea0af152c7a887eb02c2170c2d9811502363c9c259802b1d56402282ac71d074e34c41c78fc185b21c4a793c161167e128c37f87071e4e3f04698505387f600b2828c32f07621bc480a836ca09f1bdc389504d8192171a7afc54f0dba1b541d8902b071606ac6918f5ea0970cbc45a83b10de241261c587e10dbd41161c582d92089411e38e83a70e293f9e36e86d91f0e0ec437b8fe70715411636e86d50e2a0e2c37b8888a05b40b42b54e338dc219947195043884a0fac25950418dc20cd42f486dea07f29044f389d5207b12546d9503b8b163a8281cc2530c0d40de28e869ea06b07441ee50338cea1a7a818c3a1065e3d7a817c14b04ca20f2322c645067d40b63198594a0570cbc1d8838ca0530cbc1d8838aa04f0ba446c5025872a3e22811c51d0112131a810c2e90d45407e17486a09f6b0ba4709c51d0d4923160fd8ed2913f147478747c5852e0d12360c89f0e3a2312264c17f02d5058e0b184c90d81058e0b18e130a9616bc0b287c49c27058c3f584c91f6a1b8c38d8f950a9616bc0a589ed119e271451f8e131201405e0978b64899313247da9017128224844a4901d9eb624d280bc4c91f6a12dc25a871b1f0e392436b802b02c61b8c24686fb0cd21994804814b202e402c80d85a3199a1b1c80388f6918f231c73c501b92d23f3c47c50198bde1b7a80bca2f1472333451050159a460e2a809c42709d540261c8838d05ae0a1a800c6e31ff3199c7514fb582c625763718e3491b307141e4488d8db60e2a264c1630a9616bc0b284c90f8b1b8c3e28ea29087152c2b583eb009a10c23e2c3a71085132631881630fd613242a585af1cc61f144ae88d90a9616bc0a588251f7223ea3e2c1630fd613242a585af091a23f47da86670d0e223452186730f893ed64e088cb029627a47098a389cc7052c44b8913104a2522709c0891cf5265e0fb8f38927719a449d496f8aee15aa264c6691276058e2648163142d22264b7828685ab19a416a41638c62384c26481630d0e398c24689970ce62222731c71b1f0e12d472486e7140628444b289f90bba398a1c9c32f07253a662a489f89c2724bc264c63102c61a1c38d8f870992253c5228a4912ea384c5194a2b8a8e24c62a28a1a899318c449884c90e363e1c24689970ce63a62498c1631262123451584c9132f199c4464931891a24c2264c163091a12d425b80c91c9200ac36b89970cd20a1c1c8814b1f6a39dc2644fb59cee28ba4cbc163132e12d2506c4071f6113264f284c911f125be2f48fe692bb222c80188ca91b3400c46f48d5809e10ca463c14b04ca0e4244dc4010b0a3ec23efc2351ff1191618b838a82c7058c37b86690cca19147c3892f20122842322c1630cce1994334848d107e191446789ed148a25bc480464582c619a4333883f0c8a1f7c3338665091a232c26488b0907f2074431850b107d1f7e3438669091a222c47f881d04ca1f7a421c6671f6a19a437b807f0e2e1fcc285868b0fb2032a322c17302c61bdc7c386670cca19a4246889b0c8a210c7dc895c8c8b3e1c46c8e7904ca1f9c3f9814b074e05dc0df86449137199c332889b1296132449048c5874e1fca44dc66911a5210e0448fe102f6052c3f388430251224e0b283b50b5e1b5438a48899ac61f1450641638c62058a322cb7f11a9058e38d90011f0e058c32288c5112622244638fcf1135231644686730e36400424686871ac61f14462464582c6191424690130e363e1c4b55013911a19cc38d8f871d33358c482488d8e363a62322c6450d0e1234489888d11a5404631a891a911b25244a5894d111a071476982910791351e1ca8d46a01f0c3c1ec500d9fc205842d786d90dba)) (q (ReplayFast.packedGroup 6 0xca4372892b0e1a3ab26d8ce79091a243c2714d43a06a032a4e4c407080a2722698c5030b8d348e0b09058998b099414c47f7865e40543fb48c7892a231a65dc02720a1231e46385a299730ba45eb4c95863236c2648cee50272009c19b90089917012c7064a158af23baa4fec39513f928362dc8d4293ef14744d749cd839226de2c089b38a3a175a4d8c587141926be2c085d09353161c78c49a3872a3c024a3c1f7069924de33a88ec92573c9480448f38b721742478c33f0d8a17f22bac5b90a9215d2476c5dd0c7d226e0b0889a91c311141fd48b38b86127c2d8489b91360cdc2bd81b50dba32ec756489b93ee4022448c5090b8d223e2858f6909712226294892a90c705847a1485d892a131240fc6710df5201e18c87d98a9236c2363c3f308a515ee0c38443808a049a00fc57b10ba223c00f857b0d8e18cc49b401f8652007c0b08d151faa33fc1ac83911a464024015857b1e4e1b1c82c8e330b221f6459f866b0e0e1c14303863304c218a412e85b1089e13344038c9518ae2d1461c8c8f192e2f5c649860f006615cc22147d9803e05841948d1519fe416436385911c663f541c882d7201200ac00e8119128e15ec2cc87d70b861c3c3ec863304c218a412e84b3085e114440f8807900e26c447982e91429201e4038a1905d223b44788cc511c1207e5a28c8d1922324c01a8c8b1dcd201e4d989a9135e33144d147d99d7e37340c3457b911e201c00f81611e4e0ca468a87d90cd6181c20d857b003e05841948d151e4e1f64335860707fa2cfc7ea87070b5e150c2ae47d9900e1f64319857a8fb3007c0b08f270dc20ca47ea839120b21f5c38688668faf16c443187d70fb2031c4484807911e007c0b086c706523f541ca88071112207c44d8ed911ed226e1e182e91db2289a433cff50dbd207e2c3801f02c2201c36383291112207a41fc161107e16c240fc16120b2269c83889c6900f007c0b083291a2a3c9c335860707fa106c7998560803f1b1c44d8b3f1c661c74403801f140e26c44798a1505d21a9428f86331399007e403801f1465201e40f880710bb1b1c505481f900e226c3638b3f0e3a38cc50c88f519c226d2403c89b1972007c51488f910ba38cc4038a3505d2334c350851f0cea3d7c4e948078652251c7b18fad167e1c743359091042e22cc2a289b6803f3d2447d889b167e32e419489470e3a38cc7b18807003a007c433881f1a620ba481d480791362cfc65c8329128e1c74719866b1ec63eb44df88071a2a18140a58e77091a13842898cd31481424659f871d0af226e2403c547100e181a847c0c70a71226e719889aa1170e9c4399041050d2226332862f1111226e44d888ea083032416c8f5699c30ba4670489b8d8e226c845905902964102845c89b0d8e422a846c5110b8d422e52088fb137e0ba4820814b1fd23f5244dc3291aaa226a7abc71d1ead226e44d89e511f228d47da89baa113043409c50878b0e3a8244dc3291aaa226a81dcfe910e5226e44d90870d8e26d44f0851d0c6640ec4e7489ba10e18cc2c3889b139642244d3489b8b0e226c28e8ea11349422628f8ea0a10f1b1c50c89ef113618cc4ee4d57891a355a842c5b91001420e2a485b91a4d420628c903aa0ff1474351507d862e0cf21abcd2306ae0e2a83dc4950f9141de33a901e93ef00540138126911f1b1c4478cb90c6227dc490892f1292254428e858720ed41d637b83dea0e3147483b5059874e41624fbc88f19720584363863120e240ac81789f720ea147483b857920f32dfc4b3507782c2175c2e881b50b6e061c3f387d70b6141d65bf895e93ef29344f78977144e0c642bc85451eb21564525840113ed41c665c816120bb40ac7fd50558a1212ca444c391071a0b5c444504b8802347a821c5130b6e17427c3c6730e213d7e3138a30997318cc65c4dad8b6e1c52670c1c9079132e64478cb90d8e235c490891b125e36b44a04cb99f0e223c3639043197233844e989e50b0a10042b04ce18d8e24747974cb993ce27544b18a29147e3d7c2008ce1197216dc34350438d8e40be5bf8964a01b40ac0ac815d20193e1e44786c7205e40ac814814b20823e1c2db8f0713ca274c28c85850ba13e1e7c388b50dee0b64444504193ce258c5148cd9147d40be5018a1713c21254815902f20512226444828720630054015842ea01b3b6c69186f1206120f624a883c9ddb1b842f18eec9f5b17a42f3905c9f4f105430348498cd602744244f638cd6005c04e842912853d7e4b68a3d12c63e9c51f4f338b0e15ea793c6db0bd240224b1ca290a8e282a46bc91b12921614497488f967e19ac363888f02c2235c383838d071e1b7436d833700fa16cc79384291ec525562818923893e138246bc66b2019223e59f866b0d8e223c1fe8415083610a448e8e330e3a2494425905b20ba3d7c3788701071a052c0c188d71292158449148d7923a3eb427385130ac20d0418c896312aa334c46b492580f201fc05780bd1e65248e4928d9912453eb648e848d1f5a40f473b8d1d14353eb67d68a0aa07b280c6cc89f89f5b39dc5144f5f804e15548204945a0b60e2a48ec945123934c67af905c928f01ec0119008922f03cc6a5488f8c6638cc33586c7111e232448b491d941615ee4ea857b143d223e058888e922f2cfc3358943122e01e404e86d70e02) (ReplayFast.packedGroup 6 0x35ee0808cdc8f87033c3e1448f80ee123a3e2c60f1af63762183c7c507910be618382f90195431e0268d1b024543161d383dd060e4162861c59315d9430601f806ca17f1bbc34b8712a17b01342174e9581e636121e3c2e9078d1a263448e94a177127c2d650b985a63c5285bc3af075a032a85ac6550fb618926e5cc8518822e7c6e58c62a16701e403f84e8a16301ec03f85b2a15f0d9c11e836ca15b32c42b98ca6a157038c05350a984860db2853c6db0da60d9a852c22d03e9428e2a5854f1aa542860268126a13f00b40ae906885f70adc15c82fb051931ce0c3811318e5427683388faa12310942754c7380f600b2638c07b00fa0e425c6cc71171a30ca61ccc79190a0a4c5cf4c3580fe42425c8c1b107192e1e5c38c73172e0a5461c4b87970e0a4414b8b90970f2e1c1498c3482bf057c3f3509b859e0a2284cc2cf05a6195284bc2cf0509423e059908e9c2f00e470b509583ca0a2a849c1a91aa542461f5802ca1170b5c1465073a076234a838c3f7096139661b48e5906c93a6636e86db1d31418e25184e0a07f154c0af903f20a341542d9503f8b5a16bc259815f19f924c641f8931140532260ad85ae841b044c1064c7b8de6402c36f4c45991231141488c7a97a32f145e8829117ad40f61b4810d821a1b7a81dc91104d6253a80dc6590d0a0a1280ac1130059403e195832d0059402e198900aa01b23a42c2c8fb0b0a23d2805c3330059132e28c84caa00f04540164ff58142139a7eec6dd06c93f1608281070dbd3f0619983648a37146c3524fad8a323f0248fc095030d1f9e2a985ae874b1794331827b0caa0e940b087e70e1e0e3a1d2cfad0749246648f851912313f06200858519813eb6331827b0142084c15b47f58e161b7a1d2c27b0bca198c32c86550a161fd425843a387460e927c3ca190afa289a7afc4cf0df53d6636e856a9e8f23d42be88f69e8718444dc4f2584ca3c92799c1610b653c9e33988ec9e4b12343214eeb91fe07ec4a64ee7845a0da2755c1fb11bd3a661fd905a9c6712f47034dd787d2113a6a0c3751d4d348e0978bde9a3327fc1a64927880e249a516cd950a49282648181fb12a1281e68c8c4693e3289477589ec92570ed40ac838c924f10144e5489b91360e2a41fc5471d311f6633a883e8abb0ecc7e0838a803f1f6400f8a390fb2007c522801f0fb227c42ae801f0fb2281c755894a8abb1f6400f88fd140e1574517894b144215246cc89271fb9157600f87d9129615747558a088fb31f6449583291292375c47d47d9945a1f647dc8900945b1f644958329129d1f662ee892b065e0c5c6a08d23145a236c47b87d911f128b6495831706520cbc2ee8d411a46401c48389350dda28b44a04d419a823aac4954dd7862e401a6a0c55d12560cbc1948963122625043f585b720e635026d8c5ed1f8932ee33384191bad24ae4958cbb207e402a693c161071932ee4958a07129132e61b98c918e3e403a592c5b71f0d24ae81f8a071256258c59285dd1e7207ec46d880711ed2c964808fcf12e9258e4839083126924ae81f8a07164a24ac0b0896292571574495901a964b15744a08a0982c224ae1c686e30a961fac386892a940f04742ae49ff840e085401649fb891a16724efc66709d515762ae801f13be28424f8d059029605845178d991441249e4e08395076225c47808319148e3d6449349df803e27264ff8a3892f736542904963a0362502477c79d0e6d226e13288ec907f3ce4350829111d91f5e15e8b248abb157482c81610fae403441f8a3f143e25244b1889b12d9231e13286730c7d1f5e3eb855d201a41640b0814b107e231c477854512f617746cc8a3292f732544e448c7926a36644a047d78fae157241fc55d20b205640b083a7065221cc84581e51a191f5e82c883f13f115762ae87d7141628fc50f8949118e40fc4b648c78a8a226e2ee8c948faf1f5c2ae889b118e25ec2bc89ab9f7223da4bdc8c7207e3cbc80d496183f623da463ced91269226e2ae87d7118e0584815889b0af223be4b38fcf11ed226e2ae889a918f05848158907126a253c37685450bba1b2418b88c68faf15743eb48c782c232ec4bd90088faf27e447a892f03f61f5c41fc14b02c220fa3ebd02b1bc225922aec55d0fae3d3c50f455d8aba1f5c19486e5140e27c44fd854911de282438d8e39118e277a477c7d711de26ac17489f10b2240fc64889611f0204bc5ef825d17ad1f5e2ae86e50fae1c6c71c8d27197236c42c381c9125226c44f14db19436418c77589e49a4f15744da89f9140607247c08928997326ec4d889a692af147475047d78fae15744ab49c99b3225a24abced91e92286a3ebc55d0fae3f540a5903c907f366450147d7872a23d44da8f01143115761948cbb0dca007c0b08fd5072240ac80483b5027a00747198543107e255c3eb87070df619c431a891d141627242ae49578b220e544598ef3012e061c0da80f11416255c71a8cb892af0f144ab4cb9997215f450f4cb991f6287c4df8a41025e32e241fce330a86058481586e51b621c6c37d8667107e16dc31a891d1a4e156c4b24d278ab6349c4fc4db1865205841c88fd50dca007c6d886710f661f5a6d8ce330a8605841949009003a0e447ea83b511663bcc04b818701e636c47a38a169b630584194839104ca36c2719c1611faa)))) (q (q (q (ReplayFast.packedGroup 6 0x142c3278e6d09661c6c0158f95050d44e62849138a32b0384165845f0e453cf630b8f3ca32711b42265191a3222d6422f8cc0a323115c22d8b5e9e570c84795518f976e17245dd4bbf982a2cb40a18bb296d72afc55c84c314e92d9e5b3829505222daa5b3cb6705262efa8c6c0d901b62f528c5ca5d077e29827d0cfa1168d3dbe7b78a42a31313bc2e7845d0a4d45768ae8b08825301140944b37966e0ada8c3cd950a4537ce0248df2a30b05947ea5183872206a41c551818dbe0e0c32c517f821e05a28bec0ef21813d4e2f08f52a2f707146a4517980fe01f470f4f118cd63c4279bc1bf02ed2e3e24a8e78902b09ac40a4b7b80f201f479b481580fe01e403e807b01122e3c5bd8495029a2052788c425216531ce3368f10966f00440118b3696870f2c5a140199ea2006403c8025004200440118c729ef33d4405c8019015e01e401280210022008c0ec8c73824631cc0934dc180f201f46ae4b37860a0882364c3210d912c5e0188dc12225021e59a8086962b01fc03e8f78878306fc1e049258cd6249420d90b296272c5459b8b1305222c5a59bc293052a2cda740cb431d013aee1d3830100dd38c603e807b1c613a0603c807d20ca01bc1808e810dee0ad25a1c07d00f60dcc1c78f4c966b01f403d8eba962b2c5459a82971685392e7638e4b09cd0ce60158029067140663779018a2ef00a42a890f38b6643cc2d65013813219bc15b82b904ee03d4809802ca2eb45cc13b8944a2e700b40b39068a2e3104c2518e60a2df1794014827b066e3a3c71083910a16059c258516d80fa01fc71047ef8cda10ac3f7516b84f63a0c8b4c2b701ce02928b3c5e904163ae28b2c3890dbd458e10782b2863f0c7c1a051618c5a33e28add15b125d3c260758f08a2bf1b4437c807d00f231c415a806ea2bb117c582515b880e24826a1c0db01b22b7a16ac2d5003d0be617c8d42a2b3134407484ff0a75455e07082eca2ab097c1ef4aff88ce11a457f5153857e08a28a8c25714bd453e3c9878aa29b141c2704e7189b639c28a5c4bf1c0d45268a48afd15ca11841308a62a29311642338ae704c229928a3c635201b1b8c48e48218dca1b8c46b86e1201a07ec5088821147137ce37086e31be54516379836ca2870dd46485141834a067c7ce504987122194824513f8bd61a3432a4ff18566351c4394cd1872e33441e182651fe144f61d8913b865e40ac588836c9f5f0b8c7d7513987ee169425c51379f8a00b289ac6e3207b0d941b481ad207a04da899c71d07563a02898c3a707b11f7e1d887dea25f16cc7e385aca25b09dc1c84e0f802a383a895c045015144a6346887aa24f03ac0ea5125884a15aa85cc5112171448e2538822972306ac5c841938326062c0cb8bba863b0c741a051218326062c58f477981b20af40f0803305220bb43bc81fca23f17340e6511d80a6036415e80aca15700ac011801d002a25122efc03d215516ae026856a87ff16ac1c8400b852e002c00287670e721c9c1e982010bbe0ffc2fd511b89a244660228ebe8fcf040c3f34e4786e2391a88bc07d05b23a5288aca230afa284a7eec6d51fb91c8e27e8722a227033c03351118d32144438a510f85b20a32886c50108a1442e38e90b70e29442643b87e503f61ffa3b0c037052e1d841e94f9b9f36051409f8bde96432c840a2813f17ad2c8659081411689441e0138120a20b009421851038062022a880cfc5024143fe07d8154a1fb07c414250fb83520e1c72d50f98a123dca87bc1f11a4943d61f384f5088143b600990eca1e706ac0b450f1835e04ea877c9e3025e257a876c029086143ae0158029067237ba60ec175006e023245ec7910e81229e45e81c9114d306e60d8c1ca1d300fc09345078a0e0fc42294e2d88ba38b2873c3eb20a92f1632f8bc4a1cb1bdc15950e39efa098a870c4a70b6536e61d188731b720f626d3c0d91b4e019a86fc04f04410fe636c85af0b660fe482a50d78a1212c27f1ccd50ad51a0e7f186830ca5433e10b8fd786de391a7d7c5dd219e17f27c2c04f18693b262688ec89cfb0afc7eb4dc3850209cc00f4c9b81c2370a3a1c0530e851dfe07082ef0a461ebc3bf4bed89f63e125e8c4ef0ae23e125e5c4f507ce10fa0f9c289050a07cc3294133833604ca5e2c5e50ca92ca628e85d48ff71a0432a40c390ae212c43587fb0b0204bc061481798c60d4464d40c3902e1fec1a7805101860304030805f00ba016c5498bed16522f2c5ef8377077a1c7412b862d0c6a09745e28bd70066077c15f80d900ce1cb43998d6f0efa37641768bf517a21a6432386fa86ab0c841aa4dad872a36b2624c0d900cd205e3fd8591102e1c7409786e30b2a21ac37d8c490906017431686330c6a21e47d788850cde198c86b88451102147433a8bf2989318b431988791da621d240bc12f069e21ac05f80b100ba07641bb8bb30392209a3fdc7fb1016312440b4c178bd63a3a5f0c6d70daa058473e8eac969f2f8460b8b4e8f8b13f40ef87c4a1bb123432950db8c9e12ca86cc14d1b31435e06180c10cc619a434c50d583ee3b4a869cb3d0c1e2d22868c71b1ee1433e47681f704ca0aca866c6e30aca1b7a865ce8f04f62232747c6631d1d3ace1618eb29cdf065473750458e3a4112864c0a11cc11fc633787f09d7319ac75c43d381a60f4a61fc661187d) (ReplayFast.packedGroup 6 0x49a62069062a4cf01d415e8746a4cb03d429f52638b022752111ccb3188232b4653822318c5485638e8f9686df31f41d5836f2429498613d8bc4a4bf27442c58a1ea4bb02843378942a4b7084c8ea50a584f217cc8525259a422189292bc54f0241495689286d91d71494e3398fbca4a3342c451524b8a3e40ca91bc14d06fd35de2a3814d1e0e156c2e58d488ecb0f4c6bb8764a3eb1a347345105802244128d7c5d9235d36b60e48dad1a7947a62f191d49b5b36b42e951af87fa47528c8c3fd03ee47528c4c50b096145de0108120a267013c3028dfa9a5f0814108802c86ff0e5c1bf49bda2fe34bc0b448bf848e07ac15842c985920b1c62848a9915226f40df88be9f7729047dd88d09d6b052c75a511d8dae1b4436e91aaa227042c8d250418dc638e281fc3bb0e31406e2f59236983303cc60c4fb39bee492a113c2c9044d3aee06f91889d033aec7404fa9894645da794c075223930760688c1c993713cc64d46838cba1a0a449c0271125224606288909d9313d47d941fd81ea07f2738c4ef235d38663378f349c031c6c8f44dd986e644ca69fc031222532fe27f8ec897db15b45f647fb8cba1fea65ec18523e905c60d38170995703a47384b5b8cba406a17dc66905f5224e009903e91230eb4820479b8b8a224a3b6c0931e51177e67c8e1909cd11062d4889085df012c69f422383be37646b7872d0eda1e6c30784fd1c02328c1778b9f0446115422080050ec612045a642ef83be37646b7872d006e1d8c5a6800b04be3212111c1df1bb21db43cd860f1c02328c6bf877b059607dc1118cbd195613545ad8c8504c6038434e82ef0bbd32f60ef8dd90eda1e6c3078dab1efa2d325adc60f1f0635bc3968cbd000a1d8c5ad4cbd8c1e3e0c3b6879b0f762d6e12f8b4c96af16a467b4b5585b2193c74347278e4e4644230845d08b22d5a393c72716aa119c2318b5a96ab32f42348b548e4f1c9c65f4ca59f523292927c41b09c122a60e081c91151355e2e88d570b3949361cb8354a497336c00f4b258a3e1a7c59285d08b4f1b7436a90470b4e344a924c373244d491e0978bf0a18b1c748625245861a07441ef52278e3a489a7aec6e11eb939262e18e48a4870eac1ec4237846e07d2920c40f0ad527ce378902b065e0ec44f94fab8bc63ae27d1c6e11f450d56376812f06a9330e3378e8c9833141478b4b5d87d63eaa393cb5d19851c9660c8be3027e2d42358c66b0946105427441fd8a0a1ac2005c1df00ae0a5c01b80710ece002c3938725063e07f291fc4a70dee196432b86d90e0616b291ec5c50b6216b40d486d50e31396e2d885ad1cb61b5436c9047116a1c64771865aa477170c34887cea473022414f52378d1a39a432d86630fb52f363788e58977b129c8978553024601340228c3e96d315a45e64b67977a2d9c5b4523586e20492919c12f028d48c614181f4a45f301c5e3813f167948b613182db85b608e2915c1bf1a9148a62ed8f609b1b0eac6c65227a42a1c52912c3a7242a411a8dcc65f237144c638e9130a4470ff45be48bd8072102445e808ca443473c36c90e09c3f379470f521f985e30ec1a88bc0a43b120c29b5053823615a482946af827e050458d46a98d5e1aa437d521ba3be17d46958015024148662bf88f2a42f152c253912ea42b1c741ed83d921721c4a31dc4f90c752f9e4028be6979b01344648432977b02045b38bbd052e2f32909c08105262e32908c3f30895483e00a80270245483616d8e36a41704640898db0a4130134713520786963be2902c6ef0e29380e7018714a4073394245920189fe12c2735c45b1cd53bee27b8efaa3ff01140c34e6b9cd62f2a8fec26b20dd47ee3348e8ca3f33a7c10d91d4a3ef040c0b54ff3808a3fca8fac0e523e7011405251f187e6113a7bac659056e142c7ba4fbd8cc23ef28f7c02b050a0a2c16c8f9ea3db17cc8e751eb8cc609ec15b51e98d021c4a714c6851c51479e0df83c4a3cb083c72351e38cde0ae26c6c3271fae0dbc6c683d8a3c31a7c6b184bd1aa1477e01480170241477648188fb0a3a23aa789c07f0a123c4a8edc6f707b13e067c08a1f1f02161c4fc4891835622428ecc2c31b892d768c8846516b9475e2f585e50c6d168624a85a09f3703d46764bbf9f362efa8eac66d0c0d474e38f8f34a3a3198c13d8658a39f129c72051cd8162245c0798f8509cd472e330866f003d472637b84e109d2471e07480a28993067c08184c89feb19bc7fa51c589e206743da4f1785be3c5a3d1c4f101aa12fc2cd81550eb21d5c3d1873d092e00140464e4581be391231dc3e50c75470e03c809d213d470625091bf8cc239a28dec03508ca46628ddc6191e1934b63558d2c85df0a3c177476388be4662100c1df0066466410087630e65380627784571c0146e62f28606a35303cc35685052351464e1f49192a36f198c15c51b583223c7a6c2c0f51b09443e327910e844f0d4411351b38b5e12e2311c7090dbd188631086230dbd33a60c88ce8a36313cc16687469b0b0b4c6c251af88ae38aa8d6c3511f991ac6358853ea35707c414651a9890614fa06dc0db0e85469e2878452a34b06b409e4dd181e237428d1c4ed07ca1262086c10b021933a62788ce8a3431a74177519f831e0b043da519d8c32141a777cdef1ddd466e0848136a333036c033519785b2)) (q (ReplayFast.packedGroup 6 0x3bbe0078eee9f0b003c7c24d85801e361278bc00f1e2d0be600782f8a0af003c8ba4c7b801e31ea827c00f22e53a7e0078e9ea027003c8094dc9801e372280ac00f22153f8e0078fe2a01f003c88b4945801e2512805c00f216d3a560078e949b73003c6dc4689801e1a22803c00f21713fde007909e9d33003c74c4c35801e30d2106c00f04190e8e00783a29f63003c8034faf801e403a7c7c00f2015222600788889e2b003c82d4f03801e41a2208c00f082131d60078c749de7003c78a4ee3801e3bca73ac00f1e05397e0078e5e9b6f003c6db4e49801e39d26e6c00f1b99382e0078e0a99eb003c67a4dcf801e373a065c00f019500b6007802c99ab003c66a4e3f8cce3cd271ec2530d7d0b5e6a88f3907fa07dc16b4e3b82c240aa6ffd02b16220d9a6f2c1c506521844474866f1fee09ec13288ed13b5365e3f18e8e9b2709ec91f4d8d934a3c0447449bd835205a42a989bc9a3333e4312491f801e1c6c340865d1c763b2c36586cd1c9238043e78653216e16a418981d1123e061c88d86be9a1b1a0438d87870e221b5436986f10b5e3b8c3fd4c3b8dca3b2a60bc51319a52fe64ea89d11db2273a5d6c6f117592f06333871b1e692ede2f590b4976b3ec41fe8d56975f19848fa4bad801e0eac9244bab8e3a336a59cc6f11b192c7e33780a1056d27fe7d786a085af3edc8648f9301ea263a0f9c2d703e6223487b426d9c7a09b43fd436f801e1bc41b749278cea358a446c6d520e2169471f4885825e2eaa43cc5eb0d1a196a43ac6ef0d1a413c8fa46ab8bca1b847de86ab1bed024e04984e690d709ec44691d084d302a413480472371215e84c80e70629212e425838721c1212e33084a70e1e195a422ceb122461b6425391cf21f616c240ec9cf124e275a405c337065204823f1c00f1bc91f463468c16817f046405f47c7801e34621cec00f040e27fc2f88bf686fb1104329426d8be2435a0b6d26324bd04363468f3e8187198c37d40c184ee028406083ed07ee3982060c00f020e00b205fc00f103a3ab413b8bee81631bbc9028711072a19cc82b837c8147104c2b54061997a061402fc121024a041c0f7405d870e05b202dc037052a07840458d9304d901460078119202900760868136801f1f1c12e87c70186014412980bf001e1f1c18083bd0182017c02e805b003a33fc5e08c2f16720a1409f8c3318060f340bf8c3b243e0e745fc405180a2164405f80c303ee343436b884b00b618b437280510f8e01745df83cd07aa1bec6ff8d970e250146061811d001f030c05f87c7001e094c7eb401b859649e2007c01b001e048c2ab80bf06ea02c43e383010146018402e805b00a21f8c3e888571016212c0978bdb16462db40188d3f01121cbc422875f08322f64426c3e308111f161f187c4906f086c15c48338e3a0f7a413cca718c6183c65947c79096030c319862d10ea21e405f837500be016c86a82628b773b2c00f443d8cd6493a112c32924e5074e6b7872d189103f62cc84b0817f02fc911884d1e9e215a05fc83310f2209c425886b018602fc05881d30aee3e3c028806100be017402d837110161f1c42b80fd025e2ebc58f8bb5044a10f412b8483175a2edc2e980330b76036a419c051106d209e0288827110a20dc4194885904e18b443c48378c5a20da440c12f1771209e7c7884b0c6a09744428827253a1f8a413c827110207244354881909618d47c7825704ba4a7c43a88852542220442285db1ec22134911c11d01852206058800f014a488c8db8880a5433e3c05f80b100ba006c0078f9303a604841b88857101604bc43585811771488e030805b0cea1a7c289922309154a7e319884aa53b209c02e805b05d22c84308529b8cea253a7c9c0a123c53e3e7c780c2902f205c5ef4f8f817e02c40ec882700be017402d8f9310d607245d98857025e15cc4058b4f06c61c347c74c3d987a183c62152998cd23cd294bc5eb0d1a243248fc1d1123d4a5636e8bef25270a0c1c852258cc609ec75b838f0da21b6c37d87051d1d43f636f838921f9475e1d390652449386e37791d70d1a3cfc70d8624a523170c7e4528f8a12142c3e7528da16e489a4ccc24113314a2e34a8636a4eb194c32c82d921f946d616b911ca31f12346664e6f8cea365693a869e983712fc3dc4bd783623cfa3c2c7850e551af603d86bc97ab1bd41ef4b8585222e125ddc7cf07751e061f4846f016e112a2d2c5a50a1241c23a9c5cd2369065627684bf0a4236540474157832a39bc1bd87810ea6055a5d8cbd51762306c1df8bba97ab16dc5ea85cb231d2f569458bf097632f545d885cf17ad4a2e2e68bb897ef1b7c5f7c5530aa200b25f3ccb30d3a3212402c977138e0e5c4d04193900a2f9c5b984c317dd04b6096818d0326066c5fb528989e61a74293528781e20f3418a52858ace33ca941d1d10a163a3a92dc5e524b52cae2ca8842858b078c162826e963b4484595818d16394a0633185f304f2195293fc27b1ab949f63ed8d5f06c9436e28590da902701f44094ded80e637b26b6c0731ad946d627680df236a37e293dc1a9070a45fa73ec45f1cf949e60678722a4ef02cc063853ea4eb12f431e50438a82410c7585273874e0e2a89bc05b007e44da1afc35f05b549c62f884af0cb549be2a58553024549b638990b90e2949ae05a80c503a9) (ReplayFast.packedGroup 6 0x3c84699853ca273141c27148a7837e229a88dd05502c5242e48582b4a20b14cc29580caa1d734ac7e24cb9881e3ec21d0c3a11971424e7e485092001412690d9100a003152c89743699b5e0da27a5ccd50dbd3b6e371854b0dbd33660a68cd88a6b16ac016452d8a5a14d40654e1b876e032a700c2770565343608f8d0c9bff025c0654de5865e37fa6e5c1b1019536b6081816e9b1f09ac63c4d4d98fa144443d4d3582363e3a68cc40d09c1343608b802c85f3144417c46978d2e1a540654cfb82363ec2673c3b11bfd2f9e16091c4873f1bc41d8839f13e52ec6080836896bb040c09149fd894a47224ebcbe7195926f619483751da124ee2578652907302840c346879a3239a22ddd1df20a907c60f8828a87032c447ea41f38e361a0432e81f31c010d563438cfb190109b62e38e02838f071c38d8bf904da0e041d3900113960d5447485bb115e02241be9059029605ea41ac3a70de231f441a887a86fb1a0432e8e010f0e1b5c369837d07190c4e1898d348d531c6c32e8e8c87030d54474897d13ae09b40e3871b17f21b8c74690411d96272c4ed83810d52256a1c0c26b06420e040a58f4b13a6152c94885b316ba41aa41ad0491db51aa60e3887b07561c6c5fc86e30d52363a3fbd1fb0b771b8c2dd435597f224ec0e3426d84da05cc0eb8355134a27543fb891b23ce20944fe83408fef27540df816d0b2a274460a83c50ba6175c1ca85b70a260f241b88fd505c6256c772812f17610d56136817313aa26940df897d038e1c6c5fc86e302da27442e98929249a16dc4e9895b0d0e3f2468686f1137a1c52136c26d06a91a262ca8c1486ab0d545fc81c70e3647ec4eb88e91f9e246a1aac16d038e1c6c4ad86f1134a36b44ea426d97f2047445741f383e609b2157c1c10b0248ca0e3c9d7038e0abc48d8b7f068a256c6ec8688855f0abc4be81c710760dbc4ad8355072a0dd40e3883b22350d561aa89d0855f071c15791728ed3444438941c7934a27743b482af13ae22bc0b681c68ed32694157897d13ba275445788d919ce0ba447491e524151d2e0a68f40873f0e743fb41c786f220e441a89d5037e3c3c6a689b31a72071c1e485170d3a06744e582c11bca1d2c48d876916fe0e7a6a9c6ef1b621b7a67dc1b1209a0eea673c9a513aa22bc4478d3899430bdc18180ca911f25f44d2839712b5210e37186df111e158c27042d78dde1a3438c42af85ae0abc5fc871d0dc63ecc5fc82d7055e165464f92150dc61c7437d884302363b740c3815919ce423264fc3a70e3a07440e7817f1f3a344c1c786d71737204c3894b9983a2073c677881302c20e3a472c30124290ab61d382ad055248540c0838e8223044447248e78e3a0f3485b48e381ee402a26fc4df11c612fc25e8b9891c7327c2618b9a89bf2e7465484c119410abe16b8bf90dc61c7437d82af1756198408a84df11c61b542a5856721261b540e888e7227237ac27148e78e3a31f438a871100de4a2c80548e399ce2fe437182d7055e046c26f88e3030e3d1408a871d0df641ac20984d3005a07b447281ab1aa6170c22588e70e260f74169830d0195239e38786371b622432472d1f90e29238e6738bf90dc60b5c157811b023a2eac67d8e5d09be045438e86fb0cc20ef40b9859502da41ac20984d30b66238c67780c919fa14440f6871307964a1c6e548e3836a1c7466f8715075a4a1c5c388e311ca24a447344df97f20b5c157811b0dc61c745d580791ae2025c26f86d50db2335470d90eb1b1642d2875c2d72492402a70dc71d0e224a2c80a44df8dc61c7437d84df20d5223634c8716855f2fe416b82af0dc61c7437d867121d6152c2a6888d0c6e406c70d50eb97f2165408e906b220a43ac6739226a1d72eb416b42af99ce2fe4157854b23860b5c2ca8dd9244d0abe5fc811b022a0b5c38e90eb0db20abc41d8cd5243e424e0c3909302221c5290fc71d03a2487c830c71520c21c4a90fc71d2016487c924c50d0e1e18dc117890ca43f4a2c38842af97f2046c16b86e30e3a1bec03c8cbd055e0ab41548cd507be092c7c650eb97f2470c16b90eb0b2a489c63e887b0a2233bc2e381ab030d43ae5fc807921d641aa8fcce9d212543ae8e182d717f21b8c04d8431175a43aa421c84310c533862dc85d485af27744d282d713aa338447442d7a43e275c924902904f647e416b89daa4934924927cb7f12b547e60b691f8a4932fe408e891aa44f1b8c2b5811b21d610c2590cb2118192ebe2538baea447104c835521fa38625f4905cd0b123547e64d289dd1396255c4ea51d7845e3e3266fccdf1abe1c62344c6891235470e08e8bf8a06b1b6436e92588d1307ec47442d5874e419438e83dd206a0b540e78be10d121c4a16ac3a720ca1c741ee9035039e1a248468f570e2e1b4c281868305a942361d3871d208e423438951758b4e1b042d65173874e0dd488b9131208a461418681d4a2470c346e4511b99ce42d288bc3a71faa0dd42649044a21702245c1400f801e4a52409c00f10251af600786bca1f7003c9464bf7801e2fda5f7c00f17dd42e600791d685df003c17750b7801e49b2697c00f1a5d30660078c18a16b003c91342ff801e0bfa70fc00f1c3d414e0079052a13f003c8fc4f13801e3c4a6d8c00f1b6141a6007920a9c53003c714505b801e470a6bac00f1ae9))) (q (q (ReplayFast.packedGroup 6 0x6c65952f398c6050c5e34d75842e18dc30ecd7506ea223431485930c3a26f41a68cff04c61b5c0e38e2f0c3e186c0228727255a2edc3308536a55b198c7ef461d8c520854956861d038d4ab621980290245187695682150b26223439385eb0dca187492452ad86ea4ab26bac375111a0c3c1808253241e26f41a68cff23721b6c84b8e2f002e4bcc6ba8636a5eb036c3a180cf173935d617e830d061e164c0e38d750e4d4bce67c844d0cb535d629b927703fa35d48df52f1a37230d471052e79082071a972c4ab01954b0e25590fa9f5b331c4f78a191f5a29027e1cca71f862d32931cc5d08be31821c0c3590701484616c82849e13195432b807f0fc522364468f091afa3502784cf09241e3f5c446871f06ea0c3c3158b4aa40b01349244c4d9676313422f8c4aa2a701342194f09911a454c12a8f091d4d454e1ba8593111a48148a9871f07b2068c6f886310c5608549088667085a048c014844f245b1c9c0e35211a3a62232902c30f1119454e6a0888c98df00ac2254c6d923a260a5a0cb4118da117c6375131942e10044f650cf8052005c091509b865240240268b5c90cf1b941a388669f7f18749084dd38dca2cd41948bf68753112c3934369864e1bcc1b283a9064e1bcc1b44d8f91ea374c47e4d5581da20ca652c4510e4d2d2e91683d886df0dbc4464b47823e01b2420cca5168e21045a5436f86de162e2c58583143d2d26959856b0826045c93187c6910f221c5a5845d1691221e2308fbe8017077c005915286df0dd438e859506de44c44438d55255a32b4663851f132a386484d8d8f11f5355631b90cf042e3554043830d023e4954936806d258542b609789709f3727e4097896499474b9c651488d86ea223273ec8b725ca282a658ce7d13a1223648e858f0e3a0dbc4438cb107b6341407881d5018a0694902888c9963163c48e836f0e3a0ebc1d583cd027630545ef8d23196239f66a289ce9a47287c0e088b89963275c28f8cad193a3e6c28090ac93af04bc4b648878e3a0f641ef8c85075a0ebc68281d5193a03ac65689d7169a1c3c34c8cb10c12186c30c84f118c639f4653436f910e289c1b78de31a4625da977c26b11e94ab638e92ad1939146628c89ee993b499451b83de968f327422b8b46a5d74bac4e252ed81e614f20edc34d0096076a975d2eb06ea4bb2169c2d30d314bb6512888306de25d40978de317be160451f52eb91060dbc5128975025e233c51f81c10aee051a974c12f25c54b9e5a6845b194d3d667ac834c84373e4410d89bca5cb147c49f45fb880a156436185faa5c72f8c5ee869d17a504462a78110a5c3152c82883eb0b654b7e1978fa91f1d22567c98b1f059e46aa185cf9308463edc7fa81e500fa013c1f58f851fee057c44a42fb8616029417d52dd85ba1c4a96dc07d00f20ada59bc66900fa01e459b82b4943b0b8c50e4eb5930a3ad441252d98a9226b296bc2ff0d7d4b56283848aa5a70cd413b92d18722460c8fb4e0180560c1469786691c01355e2dc8d56a0a3152c8288fc8998b33fc43981f7198922ae0df88aaa59f10647db52cd99ee058a94cc11b022a3a7a875cfb7186a3fd2185c669016a0c2c88e82b2a1c743ac0914f958e364a62693c71b1f291ece182866921c502fe19486e5017e1ecc69352c5812a032a944ccd504ee3e328e1c5b70f05438e15982b9199e438a460ceb91e22470a455c8ab03922302943c117023e427a189c667062502fe40480bea50b03849444e2d81be38b288fc0df223d47e62b391f880bb06a402e521387da4a12168c2d1250d224e0148892a36b0e0c8da511386ba444a829c56520a53dd67ba8654a39b025c8e65013815e404a3e1c0310f8536e659a8db89cd700d4735519f85c6484a8b5c0dd233d39160c88e448f47065c3d1504fa0ca413a391c66322d50b2e16587229c5b13bc716511f8322447a84fc14f213d415e8329056928b41944a2420d841a49e2792cb1f1e4a43224dec04d1c5d22fe1ba811f137a0c0496288bea06b1b5481a52cb84ba3e4a3e5c66f01321f2a964c017013e01344a152c189523a7245fc30106ea083c08e811f258222fc0f580a501ca41d48b152c78cde083c768832b258e38bc04f828d85720a3415b52c7963e3e4c146c2f705194b161078ddf03d64b02961c53713054b06768820f04c63df40368083016a4472849d0010966031c095909297af2f5c38952bf9bde4af602684349e971bbc7a552bb8dbe37bc2b390bc9e9736c47a552b98dde0d941dc8368a4130ca43729208a56f0ed495ac3b31ce94ace1ba86dd0a9e4ac62a687c6a55708bc95552af9b623b6a956c5030a0a3cfa955c27703e94aa638e83a724094a9e281850517754a9615f8da6a547106427552a19faa21cc0ac8dc301954a7e0b2929d0b621b745c8529d82ca16ca94ac24303e94a4623883faa263411489891411b694a360d4812aa51710842078fae8ccb19943708ea29c17382c93cc34d02323eba184c04b00590b5618482d49217242c159526d882e498e1958d0ca4bf19ac79a525984d61564361863ea09b031482650af962242ba924cfc50245489e062801ca1a31bc41b682310ed11a2e1db868b21a1487e2a78208a4172fbc2d651fb842e391a104c219041200b28fcc107214120de3368836a387179c2f48d0c9e4302d4064853c9a67) (ReplayFast.packedGroup 6 0x25bc37781f70e3a35543bc870b1a4a06d44de83df09560c348054d5583ee0f6c68dc1b50ef31de44cd88cb1a9228ba64ec4af200102a624e820f040e021c38e8375217242d469280a91c16491487d869118f312ac4de40a986ea021c85a83af075a127410782072172349410a821703ee1b94100871d251a346c7c08591015248844448123249200a42f583ed08a62d2412983fd07be06d421ac5610ef22842054c2011a3616441ba8087093a31e485c90b5075e083c1038d25042a085c31a871d07da402c699830d01521c3c2e392710c5a10d461cc453091502a61008375010e127410782170e3a164485c90b5251a081c692821501522fbc64e40a9815216447c08c3917c52f6e5ed89029a37127404382070dca343495985f106921b7a3bcc7791da6288c51e85b914610fb612983ec993b04342da8507095e10d45a447798ba61de464cced31471324e36d8b471f5d31e6035825107da43ea446c40d111931b6428886f0af2216a5eec4af21e52f6e4f78f5511a12dde88a86ae969b10344448b490a0e11146ff84e2969309642454b47894a39024dec5f10cb520b641689ec9307282c4f38a39245228f2446d1c911122234271483393de291c525922914311abe5188f2f1425199650c8a351e92290224ec2010c6a1b941ba834d0dae1b6c1958fd7010e199489b820100d618cc36e8cff10661c7485a83ad21f60f7c22283ed030a3cd430d8d250d5e19c4206849d07f520ce12f8664905b285c52492291489205e4688a271342290486c8a348ccb08041ba834d0dae3f5c043832b0cca098c31682db21691996332811d06ea0d3436b85911fae378c04388e7177d1de62e98a3c8ccb0c041ba8cff069a0cac17e8285061a08047eb80870dae18b43328017023e01342c890b5075e43ec35787790f9e38946e7848a8ef3469c732848a8d5f1b6c36b86910f9e142432d4665861a0dd41a686db0dae1b747eb8087040238bc7d7928b21f6111494783fa8c370ac415c86632355180e03f807909be20b2267cbdd19320d4463043ed9a0a20ca1e6c569218d0e8e5178f2f14210dbe014843284030dd4100836f023235f4036830d106508062ca820086d314dc2674201840219941b7837507460da43028415124a49e21b4c66506de08041fe837502da0e8c31b83691bc601340438b491bf6382c1f683ef07d60f3412086e5177e05fc2d981c70c0613647e14603879e205c4b489651e9225b21e6cbbf069a1b5c67f81c7010e382c0158b490c6e061430186f70cde19845dd85ed170e091c1e68625102e19cc4a9897524b22592301c6e51c9a3f7c93a91ef170e17b66c7890087470dbc1ba82010bda180c3028629040201341b7811d085e0fa47eb8d1b027240c4332853702da05cc1de86e506762efc65e8e4d04c608e466782bb099e313422483a31b8a355458d45ed823a10b2224cb451926117c64743a396be1de4641420d96ee1abc5c14201874647ec1d1836f06ea3e445ed820d0bce080437b82170c0d08061d1925f07460dbc1ba8f9117b6083400b802b023a112448e85f70bda085c31491b91d7a2d2c5dd8edd048e2d346568c4118f22e7c6318295040117b61b783750892047463644cf93a2256c443924688930e8c1ba86650a6e19ac10b8ebc87471c741b783a3023a247479a8e190cca18dc1ba836917b6071c70589830c6e17b41ba8c9d099e140428286d50dba26641a643a38cca14dc372836f0df618dc1ba8369010e382c30d8253041e0f7c1ec867103a248b42f6802b19f211241d1461b8cca18dc1ba836f010e382c2f6802b19fe071c3938cf90c32187c1318301212e186a45fc50f0f9d221e4ee89cb0a3a2752332c36f023a18c4332871f1c7e10b2332c59506ea0dbc08e891d0dca1acc3328983038d0dbe1ba836e8d6b4104218461d825e2d9a114cf8304520afc64b461b8cb619c21b7c61d06de2d1c18680eb10650dbe372836f137a0dbc30e88bf009a1ad408b8fd7069a33fc043832b24da30d431b861b110e406c13148878c6e425c43c461b8cc60c04734861b04c51ad645f861d0b2a085c35a80871692081c68683e9110e071a6aac46908be2e92443c537110e3f0a45fc61d117e0d3436e906a917f187410b86b5010e22fa6a0ccf91e1a21c2653d26316790da611a836897b72cd40374bbb850e0a2c05a80c5019236e2446cd731b0d1ad631b824106d10dbe446861d06de3f5c1a68cff0dae0cac0378d0d194e2f6c1f5900123a61c7c35386b507be0f649358d0519de068c5dd4ca78c3a0dbc1a6832b111a3f5c67f806f1a1a2f6c93684130ce21c7479a4be391f2237447d88f721b2222a5edc36f0b2a3d6430e44cf8a6e3274267850107f50dbe30e836f1a82450c5ed871f0b2a05b48208d051b7e085c0e381a303aa02bc1038d0d07d23f0a5edc61d06de35048a181a303aa02bc45fd2b320d50dbe10b836f038d05b62c5816c911b22fc30e436f877a0dbc975461d8c3a0dd45ed86e5069a1b6c44686d71fae35f46aa8087065644dc961861d17c60dd45ed86e5069a1b6c44686d719fe35f436e92750dee45525f1c3750c3a35f4180883297b7096430e43a38746349432c865b0dee3c5c1ef461d911a1b9430e89bd8e3e3b2a30ec375111a18746ba89bd237218da0a1d2f3194e050c5ed8b6d00362f8a653cb9f194e)) (q (ReplayFast.packedGroup 6 0xba43528f8105361abc1d18d8909862df25f1c3711b5a44ac6f1824b010e205c5f18b79191342d43084c57a45628d2627c9c3134e48a44da4c4ba1e21c52618c6e5081a18cc7274ba78daa1c242d785ad02963b945d34ba9810e1b9429c4ba79cda18745d38dfb16272c4c09f8b66974f2e9c46e837f11b52e9e5b3861116712de65bc89a6844b089446f88dd11b6222c91b88f8844b08944f78611134d08965bc861111a228d459c822513412de6456895912f226ec0448b78974b1a342f586ef0cc618b4125868683fb09e408c80511f3e12940fe90c8972f17146444b9589561a443294b8b8e4601148f54b3ba47a396a58dc5910c6e097413082b923e63fcc05b8c3883671bf437f87010ca606cc97247618e2638dc388401b8976194c2668b1b168a1d846278c311676313400d8c4a968b325c5a28c8f0892315c5ca82ca96372ea45cb8b1b174e2e948ca8b8a8ec700cc3b14b79829a2de2616c70b1a352fd620b8d0c96c330b45b0813f17e930266148c25181230348ca8b3290a737bc42950b18e12435c3295097850a1a4c4384f098de22f34695903c99271f8c649802c9c3f42c48bc4c3b805a12bc70f493b9e1201f43f1893b00591fee38d8c3a886b197438d8681086a07cc35f86d3212e1fea21ac1f3240210d289bc2411cb144d664e8d0ca22f1f8c88b86df005633ca88bc7e3005a3da432986590d260a121f7c3ef0be944562448262a1ef1bc43f186df226a08b466a4f839ea23e0a857c6f120560ec4857439d869a021c372905f07390e7e67f8b35064e1b941cf50b18db242c2765d2d509c1328e043905f194538f620c8636976f152c08e912e8f0743dc38946838a961bbc2f58edb06560fb229cc65d0e361a040f986d30c6a097435f8683211e14e42e380b507ea1e0a418c6610dde1a3441891be83e71c6c34081f30e2120c68b08bb68a5b2cd408c81130fc60d2c19486e50dde1a3441883f304962432229c71b1d950df61be83b5166a0ecc340865d0e3633fc71e852d220a18ac0e386810cba1c6c71e858d221a24742168452a1e717c4377868d07e60904486400f97c2058400786de888b2cd408f8d0d0cc21112860c8450e0e37da85ac1c9037e230a84cd24d11ed421e4b8899b249a28827f5cb4d1eb207244614fd7938a3f0e4678825147d3b1e7638e231d393e468048f2f23ed3e0e3f18eda90ff2ccc6068c2d18123094610887f08b60b2a7accb4d11593d26333852f254531be0638c6f1e5f031414391829e1b3a8447d4f05841a237a4e5c9db139612544e94edd8bca07d49784ebd938a1f6446f4e69947a270c52589eb0a3a421a732c6f7057139362f792aa939327245084e3f942e23d44c4896500ca26d26ffcfbb078937ee0df888a9b9f03d418a4831966a20c40284dc5881e3432418c5eb10612c863319162906308bc918420d841a20c414b8b209b7f2cd46864db99f5a10146604315a1320c526c7c11f1fc536264bf89a71b0f257c92689e284d7266c13588fc931f263c2744d758e5645f42754cb7996e25fa6b9c3f319fa1b1a5f7c80917de16ba30ec95911be18744dc4d55943235145134d3382c2154425785b29a370ca459a838d2542060c0bf80f6996f269c4af88eb00ca27b265acb7d1aa22922101c62b16c507fe50b92ef1311000e0ff800304052d8e10787b2881b085c8dc41fd805600a41f7840d16c6083c87581fd1f25328e70585f1192747bc5a347b38c6a1eca5add169056510165ad8405142131e678289f0886b1b4c21a49f193e2285a5eecb5b17773b4c7828a4896c7198472092110ca51016200840513d12d6e201840513c12d4e3f2826b1035221e663888687db3d441f68d0c969b07040df89be969312042b54b3992ee04bc513496f92de22c2515ccb716a6117c65a49fd8dba4ac24b7c97f13ca48ac4d3488d8dba49b42b5481f8dca43047be80ed016a186a24ec3291f5e47bc6494453a2fa328a222c41313fa3a3221ac65d16b6194a1f6c02917b90f7e06280b306290ebe7728dfd0719021e38e8b39010d0dd679c8ed314910896044814d16c502a6515855a810f02a4043871d04020dd424e8207041e085c10a8bbb044a111437783af005a343402881030b22207c37785911f021b540fb871d04a60fb41ef83d908a606d493581a30e1a22248d98b49225e0ff421a481f8c6a13941f684531a662d221d7c375088a1bbc38e849d010e0804446811d0b2218d46c4881f075a0ebc5a6481f8e3a127410780a9042e1b9440f488d80520dd422286ef0daa1c7424e820f0152081c5dd8225042a085c10086e50246103c2b586350e3a1bec3388fa90aee07dc38e82531a360f7a222c49d0152081c10a8217010e08043728445005a343402892490c5a34aa222c375010e42d41d783ad0e3a127410780a9040e2eec11282010dca00a4446811d248a164487d8445254e2d241a48eee911b1274054820106ea021c85a83af075a085410b820f0e3a1b941a48f690c6a223440f4779a0160f62054c49d041e081c043837501521de4705896f17c2445a4b7c71d248a36243858d2518f2402a3bcc37501521bbc369849d042a085c10782070e3a08048b987790b22048c01481031b121c2c3868d251de2196c7f584e50a0e48045a44779893a083c1ba80a922e6085c1038201010e343464e840f0daa) (q (ReplayFast.packedGroup 6 0x1b5413887688bdb21fc84390b50d520f142db8395028e1c5c8778673136623b451f458b9382271449b89c2829f047c08b83711bc6029c147834704c2092c12e8257010e1b9419d86370bee19b40a78837250e458c74f8ff3079a2fd46eb816d25763cd40ee827706d21c046268b411456000c0f9cf991635029e0f986310c6a071c0b782610496097412b858b085a10142c9891d18d22d646238c8d0bda05cc08c87c31746029c75f80b7194917b6202912b140e17b22c5c37103e618c431a81c71bc6098412e8257010e047489581d70b2a162c782881711d6420447d41f382de09841b880871bc607cc7c089930c66260c4198d1b13e1264e2c88f810a6e0da421d801f1752331c5af8bf1027e175c72d89be8877433c863844f0e4d07ce1b88de302de098412e8257010e047489581f30a9610ec31989f103ae264c4848b6493e327c44e34b65a16a2c8464489ef167223440448b64964347742eb88fa932712dc4c98c8913e3270475e89c2932729346a88a46896f24046a888fc887744ac76385370b2a05b40eb8f0506d210ec2248cc705d237ec614443b93de292c59c8a2712062344044843b16e107ce08e808706e205bc1a3827525a2099425b81f3149a27bc5238b8f146912de0b7811d068e021c1b8825704ba09846f1912b04ea3e4401584b70c66264c29b859502da075c40b90b523ba30a24c9c8df115a25644e289a7137226ec044812f092a2dca40bc59502da075c106453d93e217746a88f6f1cde362229cc53911b909d60f988168367421c4e0416f84c2097412b83710dca05bc6e08663164246dc13c82751326025404d8347197a060c08e811300a23e5479a87e3172a14f46f1859103660fcc6188def091618da5b0cb7913412c6e4028227198e2fc24c9c25d04ae05bc8db86631fe62c6c34089929637097412b816f1b822c8413c87610cc63a0c5b09135219e4af412b8b1a96c3095c0b7825d06e246dc74180870102198c5b08c09115a25e44dd89b5192f35dc4df4c09974e2f8e85a817c974f228c668889c97371b4c37e865296c3021c1b8825d04ae05bc741861d1b822c8413c87610c6e46dc02280810cc6045c66a8d0d1b8a1f8c2b5847507f6123443f8d891cfe2c4e4ca8cd112d921fe4568979137226ec86c89be8d53174c4ca896d249a287a21ac3bb1736380a0b7c6e502de0d1c21a8b350d52046408987e3001d1aa61b88347086a2cd40b7826104ba095c04386a91626483c3b0912b174d1aa68958371068e10d41d78b3504c2092c12e8257010e1b9436a86d324621d845b086810e36197431a86bf0d52194c680842d0b2624748478df11e0a21fc1068dfa96c3095c21a8b3504960d1c36992310ec20dc436a912b02de098412e808703ae18dc5b08dbf081e12bc1fd84751d991d86206863317ea431a21ac3470496095c1b880870dca10d408e811902262f8c2299030886b095c0b783470ec22c4c895826104ba0dc40438435174f075c5b0cde316c12c4e08b811f1f051d8637284530ec20dc46f1912b02de098412e8257010e2c4c0eb8b619f0216441068c5696270dc436986d5010e0d1c12582570dca32747a890011a1a07d432486fb0dfe16bc0a58b13168b325c46f4b138fc226841bf89768ec30dc46f1912b010e05bc130824b04ba095c372840d0cbe18cc3188d41079a1bec29b816d174e075c3808369168a3c145b08a2b077e30220b7c24b04ae1b940b78b3506521d8408c811d02261f8c9188051162630c47b48d250d023c2a692c11d1a49315e47588ff18ae23d2589c6e508a6095c0b783290ec2047412e8261166a092c08c81130fc648c40288b131a4b021c4198c4f1f02260c68dc1c91859315e91488fc985b175c30891dc96272cd408c81130fc6103432f86330c620fac5ca88710a6e30b24decf011bf60f123c1c40d0c6642f23b0c6e508a6021c1b881f3144e28d47dd8f65148107ce0f9822592b226e44dd9083137d07ce64488db11f223dc84188fa82df098412e825706e2021c372816f044a0d1c08e8119022630c40f98de310663b743b086df0be61e0c3f1807916261f923b0c1f31066150c679802b1ed21d844de86731f02313c80f855b11e92ea64d089c716f325dc9268a268ec30a1469280c501921a4c3b047e1a16a396a112c08706e21b940b781f30c3a323c8958347086a098412e82571bc6089490790cf19e63b7436f8b130f070a1469287e1018a03243b0c5c70e31187646889a118ae271a112c25706e2378c0438c8f2256098412e82251a361872112c11f022e0dc46f18087191e36b489583470dca05bc0f984350c6e0984125807d0fc61b7c8668cd524261534901827f044a1bdc3238760844b1bec3298705044a42d45bc46af8c8e1e0a29cd09911b510d6372840d0c6617941a392ba82df0984125825d04ae0dc404386e51bc614e400a8017023e046421a804d237220cc647801302de011400a8e37191e099469286ae8a73095c36b83710496021c3728ba9023a044c5f18539206320cc76e89830392313a76ece5b189f313c4e04e5b878a184446e839711b52f8e20686331dba42f481883eb212d20ae3ea881b105648ac4304ba997522f8a71bc61d16ce2ce468dcb130c212f8e0438c8f17c60e5440b8f01192f22b44d38f591ea9323e46f88dd111648ac47c46af96f2) (ReplayFast.packedGroup 6 0x81c1948ed11f22114c1fd8215042e021c5ae8c4f071a053c1ca89bc87f70fec001801906523b4467f8087040e3e4410a8b350dca33546e2856b0aee40144f98453028f378c0a3843a87f7000c00c8cff042e0ca476882071f221b94229863687db26744668d4914610eee202881c86eb2f740e3432d87fa158450b8a1303fe41bc50c42fb933a2334518923712e50b6e2ff86c30bb6157c50941db85b6076c5dd42db948a291c521823f20dd09ae63c8cb7080e38fa032c065138108fe1358a4480cb25c4522899b00ca23f210dc9c1134e26e44df8a151369076e7698f6e810710b40e3891d0b1a14dc6dc40198dca0cb40418019064e1bc40f9920f010e075c001859103b61c6c3188f0921c6004c01f85ed06be2efa0edc083065a006437283270de207cc2c88f81010e479489581d7000649f40ed8217168a42d46058b83180a0a5459041f3a1263da48004019865a000c04380191f02164410d8b6303e5086e2c88f810006021c5d481f3043614f40d941f383ae44ac5a28539014a07cc85a910a8033020c196854b2126045c08f9001005630d42b585950c6a0cb40018083010e075c00c854b212600ac08b811f200230d42b585950c6615dc2548ba9047e083c76886d705b61bdc3fd42db85b6445465082d30b8a1c4211fc3ed13e1020e04186f1065a0c9c372823f241e433c67986df0bea18c47c088330cc908fe196808323ca0bec89580870de2000c193927d03ae1b9408b811f179a08b46b98d0d19aa3da46f783fb0bce0dd438d85ed06be18d42ca816d07762efc46f823f048a2e1a2f6c6f106ce162e6cf8714877742d40e3859502da30846138c25170617b426084571e1e279a1bac9f1216a17b42c5817d011227bc4f5897f23fa27b217dc8830faa206c3f28847102a2182041c32d05f6021c7c08083036620b449b40838c62020a17dc32d023e045c6f1808703ae000c415861d03660eec1078ed113fa0cac17d8ba90c6e25bc40b90b5140e32d41ba85770bf226cc51e8e6f147d1876043882b000618cc2ca888d1da20eee40b83bb191d0fb63f08b60874709047844083810620cc319891c865b0e8c19683ed024600fc19381390006021c0eb8591177d0fb61d1832b0dba0fb430e426d816602dc136461d87460c9c1958003010e0d2441587610f06198c3d98087064e0cb409c81d70dba000c30e86370ff615dc503cb49177d1fee3fd89a71eb226cc4df47fba16a07cc4d98b128f07021c1d18327140d0e8e1d187830ff6076e0018ed1010e313c0a78a2b03b6075c7c08591216a315c5df82e904a230324a3c82d03651e0e31990c708190e8e3c180031da2021c3728f51022e047c87b8b450a7202941d181f28f072c6c8678783000603dc5bb89471da52c6e00180870dca045c08f8b1b105643da58dc0031da2021c503ca07191d28ae001834c940f0eec5a249c981ee3b4c5bb49b1a16a0f224c9cba7169a0f224c3d20f1f2124de4e089a7136a26ec4d889be900b0f1472d88049147260c0e48d55185a260a419c0a91406285c4f0907b142520b60f98f1d0e9725944fc924d13111aa64dc8f4f13690b6e11c82db25b910ee0eb88df115a256421d89a68bdb42d445c88c31eca22ea2c5c8f711f223ec2bed067125110ee4dc8f590112405a1ddc96f014a0e8e85a8f5483e7361c4bf416f9116233c46687d91195053e46881bf17b504ae1cb88dc814f42b451040a5913a22e492688a2810729344f78a2711a228d43a589a08007029c7ca800306e2378c0528087023a05bc4198c4f010632f47c08591130620b40e4814f177217747cd8f6121dd020e00180a7010e029408e8833189e05bc12e808304ca3e044c1882d039204ac0a7c9b313d103de5088a210afa0e8a001c3711bc602940898119014e0d1c043811d051e0984125825d04ae1b9419d85f70c6618c441b909f0b2624740c18dd71c9e14dc1b48fa31682313438081df00060e340f98a2a814b029407b8087189e433c95e83711bc63e042c881d7216a2ee46108f9b21de3dbc91489c8825732d447686751edd03de05280a704c2097431988370b2624747f9843b196102960538f95010e0dc40a7863303ae047c053834702de03dc04080a51fe602d405980b70d320eec09585ed138e27144e189a71eb2162c4df45ed8a9642d41e28147072a15dc92090568b1719d428e8c2a8257053c31980f70102047c05280b5016602dc1dd854b02de3fcc043837104c22edc849812b091a3a4420785af091616dc2bb86a9138e27044e2892713850eee0b78699010e029c1a3825d04ae47dc2e383bb071a0e5440b90b507890eee04383710c3a0eec38b86f722c63024132858a81ef021c0eb814f023e045c053826104ba095c04182b900fa1bdc2f689370f3609cc13b802d1b8a3b3424180f70196170c96049378bda095c053825d05721bdc0418265010e0dc40a7863302de2edc849848d1cda00ac207908b1d9a1c5c2bb85b7130e1aa685a86a88bdb095c053825d010601f40438371029e047c1a3816f049617b496992891b8a15ac2bb8147102f27144d389b9137e3d6c4dd4147a16a205c59c8146902f42d41e28395028e0e34877814b136605dc46145ed82de095c053825d05721bdc0418265010e0dc40a786330c3a17b42bb858b00fa421c85a8cb5078a0ff41ca856b1b1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22020fec0190006083c3e58e3d03f9080e00c80510652021c968826502b6270c4e3906f1389056e028815b028d07f6194811f19863b342ca81fd076a0ecc3838e75093e3a720fec66f166a21cc82b918504e62224831415b810e00641078329000619bc7f8826502b60f141ca838d02963f5c0bb88cd20de23420a3c087003601444f88147072a053e4de8dfe828f014400c887304ca3f540a5808702b605dc0a3888a80a300640a7805082df025c274414f8652047459a86e50232044c3f1800f01533e04054896513f2282c8418a0280a3006c00c8329000601440a7820f23d63adc04f8b5c829f006c37280030032014459a8f81219e483c31b816f029e07dc101416f894e37dc91f90c1253e0a048278889009a15020a7c3290b223e041d7808703ae05bc1ca8fd523ee2d741ef8d59007e3c14054814e82df02a40b78a18829f286464488f480a31b940018019065237dc71e805104f6364c96840518dca37dc194811f088a472414184a725a1006e00c821719fe000c00d80512596007a028c01b0032085c67f832900060ebc11286330cd6483c5fc90cf089e01440a78e1904ba0ae404f8b5d209e49bc38385ae829f4b44132891d0152284c50b85e1029d056e7dd88a720de22a20a7ca13143241b450b4051810e075c112920f042e33fc3198597123a19ac1949009130e426c5ae825d1aea1c9c022851309d23c1424f853f016a0a1c5c38f0c8037006410b8cff00062cd411283290dca10342f284150852092c918805116ba49241c687011bed00661ba80190006006c0a7820f1f260974963414f8dca053c1938e47003647ec1b883a2829f006c0018bc106ea021c71f8ba91f020da40a7401b8032000c0ad8ca306e2006a0adc08720be083c0fe8b1e8037021c00180190dca417c6fb866106ea3e0400d81190226324c3f1802b041a02a4253923f1f7a09fc34887030b62056c0c180cb187e139c2989152841b1d2c4da401b810e000c00c86e51946378c0a783751f02164482f8df70cc217dc10b8633081a17946a084150852097412582611f5e044c02881dd0036445c2538fbd0e0616c40bf81830419006e33086fd1736135400d4375823a0062112c217118100660018bc1003103de7b484e88033006407b80871da20cac10791e51bc6075c1128e2f0b220bee01f8bbe844b021c8f280030cde2dec1078d0d1f520cb210dc85b10a231b46a24215842a0d3410d82fb192e08921a6c8b711723b6446142fb843608946bb814d06fe25b2112ca1b1db228a210dc9f91406436450542159312263476c899481ef03dc3788327010e000c372821b03ee081c10b8215044a27245de8fa90bea3de45fb42258436006407b83270de2045c89b421b9c8e03da0b7c0a9136a22dc47a82e9078103de043826b01ee000c0b781f7040e086c7d48f511a19086e04381b30bfa176c4e188a707d905be001808701ee05bc31b821b1d9d05be00c811f010e03dc5d4814f10560894001901f05f619d41a6849d02de267c519917b147d03de0018217118203da1b4cd45144626348fe8a24829f14e446f40f7810e09aa00cc14f1f2a021c0a780030cde083c1b8801906d23e0409180f686d3021c1b88ba90366000c337820f065a152c897848d094e048c4e1892725d5048e09189b0865b21fc4c9812398120b8c7c54019829e000c337820f06e2021c31988c1123a164c5fc920f219e113c196828d013e3df40918019020e44bc26884d50e4d0cb610788c10cde1b9420685e504ba481441b84d5173638620a7c257029d0b6e17189b0829f053c043837100061b9471a826b8d52076e40287e11155053e001895d029e021c1b8800303b6086c7678274847f16044df421b8aee2ea410d92170fc227c210dc7e103ff26e47ac89bf125226ea0edc637029f18c4001863311822474043837117521f8407bc9b91a8a26d200ccba9015239f2001c00301ee0ca47688019003e006407b832900063b4467f8217023a021c0a78c4f11463d1c7c382e9134633120a7ccff042e04741be40f78032076c08e91e5010e03dc319839e81ef006400181db1da20cac36b86dd041e04740a791e501ee207c31b866d051a165c65e8de3177d076e07b801903fe47ec08e8e4703ee076c31a801903fe391c0fb811d01ee000c19386f124fa1b948fd92bf077624742cb8c7f06ea08fa0ffc1ff042e07dc07b8087003206cc08e8f8104d507fe00c811d010e3e0410d86310c66021c00c8003175204742c88de31f0203dc372834d0dba1b5c0f8853706d20cb47d68cc119061a7c89881ff0cea39a2101c0a914263b4c50840f78dca114c07b414fa3ca080a07bc2db029e006400183fb064e1bc47238119022607dc1ce80f687f70b6c0a78087073f3e0410dc94704350b6e0a78003010e47ec3198f810b2a2ea429b8de306d2331c65640f785b63dbc76980f685b70b6c07b414f823a00620a3c1770c22234200cc147000600641948ed119fe08540a78b5d1a29053e0a38003003233fc10b837d028e021c001801919fe085c10d83291da23e040a78983216a30b20a3c00300320ca47688cff042a045c1cf83af200a021c21d81470c6a42d40eb816d0d11051e001801906523b4467f8215022e0e7c1038b3507f6085c31b8dc51d9a15dc0438cff06523b44802814687f71b9400c800319fe) (ReplayFast.packedGroup 6 0xb6a3ccc4a521911e0e0518cfa808f011c8e345df99f2177c27445879292161c4974519910e290428c89dc8ec30cbc1d88e8a86670ccc016474b840a4292393c04b04411c8e378832f19cd1bb605b853118711b0e35b84e68d83453c42646af84ee42aa354c3b922091a2636e85aa8d0f0044012843321651a0e0138331045a3962332ccb91fc507be92b81ee8c4b19842528d188c3b198420984a509c114f6050853d030d186e04e8f1a8c0709e458f45ff894a00b22fec0cf117917e608a8d2e889f366c69f40a58cc20294671844e814b058405245ef8a62352a2f6c4750c49162e2a585608a0b1984250850509c115862e190ba85f31c741d3892b0aba411c17c87128aab143428787168a7b040c850453984c2122a296c8c92142250a254c47d13e9127606588891245114e7cf8ef1050600b2227c4a71e650cae1958b04888f0b7c77844458232432a21ac4351fed110619b8d2e8877198413d91eb013e02641ba80791e2a25148c192b70232128432b443585062512206c79d1bf10cb625391d110d61b6419644058096383409043fb9c1e437a1f6c71b0cba3cb21efc6f10d1a08d4316811e87833a2c6a38e82875f17ac63d43ad8b8612b459d43a98c6a071a1d1c1fb24710bf618682fd1d02032a1cfc5ab0ad643b4090439d889e2102199c0231c0104d61998134845f17bc11743818be22e521bec6e31bed0c4e38f831286eb17c45a340a38a9a028a1b8cedb10850da62888b9886c7045482943558dc63d2a1a9c6e11bed0d3606f8ce8868f20d47fe43398de244f2060c07d018101860228060865b212c422432b88b62c0217dc59115d90b6e8fa88790df21aba162c1890b8d09d619c8f6884e32104301426d986a482a0cac0d5032909ae5b78db30ce6437211bc5951d9908ce2d58352845f0cc411b42259f82367c1b142178dc23e92088c6d5022108561418fb0841f4a648ea420d874e1c746c59044840f09ec7ba42038e4601248f541ff8356032a0fec48d0ce621c209ac6f1026907ce44484ea83e325fc24a899083b7076c36f41eb8512413466f41db83ea33520d9c3b91c3504d61dc813506d9056e1d481c6829f1bc42c5836c828f36ec3cc82c482471104360411f8bd61a1a08cc6930d22032a00cca39147e00646a841178e3a0eb485f411384ca02a62468e20814f1a342f584470a12406c48640a5894e43842d886d90e063ef2043c08712ce1ba44b940878dd61bb4511406591ee02244f1401b918622dc2bc88b8801f1c7447183dc8007000c00d800f06e21f7a00cca0b080e279a007c0030dde006c1948b350dca0064834811900ca003c5fb82071c9a007a032c6e50036000c3778329166a006483486df0226047442985551ed2019431490c90c5a18ac041406580ca007c00d406580360ca400186e50a5a43cc67f4019800618ac03280030dde02a400c80a50036029c3148329041e18b490790cf0106021c3e5804516ba413c45992b4814b000c31486ef01520292053c3b52309021e041866f1cc20ae4275849f24c9006604380030dde0194054920f00360ca400c80a72012052c1a68b4d02ed029e04380030dde01940548f810b22075c9078de300360ca437285eb0d1a374c36f8fbd008a150c21d90b517723e6c0538eaf21dd02a600d8329166a000c08f8117255d019603280a8814b006c00186ef0c5a4822032c0030c561b94001801b166a0ca408f81171e9600ac1038e4d25a20a0c80c85650ace18a404387c70c5a05b40e3826100ca47dc1c68395029e07fa032d27718de1c9a00dc01b00ca0c9c0a3800280cb000c37780a50036021c372812302b6417c705802b0052005c2a8862b00ca083c31481b3112a02fa0adc1230036021c032820f02b506ce34686631275056e2c881d71c5e378c17d4065800618ac043812302b6006400180651c7e18b448e85fb038d048e08e801b014a3d4400c800302463b441958bb703b63432091c6e5014a152c00186ef036607c47a88019022e047c5db81231f5e076e7d4862d165506ce05286830005056e0018629106202fa052c01b000602941938147846a4ae2052c0a90006006c0528327046a045c5e640a58006021c1aa811d010e051c13a811f10fe006c768832b041e056c337828d01022f8c052415b85b6006c76886dd041e000c37780870dca056c11981eb0c362d6c8f986f704d9056e76886dd041e000c37782630c5a207a0a3c003010e1a3458a862b1752051c1078663250234343168f9f02da1fea0a3c62b04e9048e0018db10dde1b947a586df040e475a00dc371003604740438f81041a417c00186ef20d2219a00dc347000618ac12b808706e2000c00d81471f52056c7c0826b041a19bc0918d451371056e372854b1ea2406468641478036021c1b8801900061bbc372814702b607cc041862d0005056e5d28002828f2ea40ed89a7137226fc7ac89b6817f18b4041401b810e0dc400c81b300061bbc3728275065a20ac37b866304da006c10a85dd023e045c7a58db1045e07d41328271086a18fc3398bd68037267c4e28a25249a25d200cc629000700640018e47065242ba001c0030dca38d400d405184f64b4200dc0190006006c028866f023a02fc05440518032006c028801e8037006c00c8329010e051c768838103ae080c0fe85911f02056c4ac89b91eb2)) (q (ReplayFast.packedGroup 6 0x37347fa428d82c24892052c0a5003d088e04e842909d1083e111883900f6040c109820f0a7a000c14642238cda1b8425485e51bee14f47e282230dfa1952111c4a910a23ddc318841b0c9e084c254863110a214f47bb841b022a3e4c8dc86290c6609741238e09099a165c48e82228a7b14f42f287f122da22ac301802c8a7b10543cc4397938a25d41cb899e895318c442889251eee106c00184a909721ac429e892d123a165c4968fb7014219b43028f9305ee097412386290d32392c111453d90a218cc43c44a990a23ddc20d80a10cda00ac0148017082a0fdc8758917102a12a47bf441b9fea03cc20d428d9072040c050866d0a7a14b42f481610519106e7fa90c9083614fa2d5c99307f3261c4e183f9119a19145258a3d0b5628c434485771302288a322c6e31a4e1912344c7f713d6261c51e83f9119a16ac51889c313da267469c83950d12052c4d1468981460e343448f028fef261c4e183f9119a28f40e285ab146214746708a228b5719144c389c307f223344f6899d0b561fdc2bb8ecd147a20940a5922525c11fde32286e31a4e292c2d589eb07f2261c4e188cd113e28f22d5c987138619144f6899d0a960fe44668a3d1a720e542d585771d6916ae2a580a30b56415a322c003129a23fc4c389c307f22334208c1bf060e05f21fcc9ed133a10444c389c30fee292c47f82e907f2290c001894d1dd62fa41e18265072a1912208c3f914861044402890f1491201640280a10822261c4f6899d138609ec1ba8d5d23d60b8c02783c3072a2512402c835149227ac20883fd100920d651e87f7149627ac20883fd000625343db89f11ef6284a208c835082120163fb8a4b147a27b44ce887d109247444028894909312343db4835800625344f6899d2192123441a8a4908761d844fa4835800625341fc8a4313da267473c82652052263a140c5dd050110463fb8a4b130e28f44e189eb139a288a1fcca3d0fee292c4b989eb0a3a22f44f6899d1092007c439827704ca292443e885d146205841fc889323aa1044970883490bb125442e91af0c8525ce45e89ed133a21f4001894d040e263a45ec9ed133a212445e487393da2674424801f000625344398b1f03ee40a44f94873930e25cc4e18fe910e525ce4f6899d1092007c3368a1c90e727ac3fb89ed133a212400f8a4b149228f4439838b071e253436d832f02c225cc5188de1092a46443db48498fee292c4c38a3d13da26744e183a511fe0ba44ec8bc50ce6212483f89ea909327645e2867313da26741d288ff0fee292c4c389c3167e0dd43829021128a144c42449d984ca261c4e187f7149627b44ce83a511fe28f44ec8a1313fa3ed44f549fd930e270c3fb8a4b13da26741d288ff05d2179475c81f7053127664f6899d0cbe28f44fe89eb014a27624fec7f7149627b44ce83a511fe261c4e18fb5147927d60fb89f39bc225ca4f8c9ed133a123424a8863146127664ec8a308fef27b44ce8a3d0e361fdc5098003135225324f6c0031a1625324ecc5791445272613982b4937b19bc444861b21d526c60b38c3a93473664511499394463d3c5094987800625344c3898f96fe25ca4c3c87d17591f363e6863e93071814216496f8b52435a477c3e509823bec477808c92bb140c6e549558ad242822b1c5630865251e00a9106927724ec4a38b3108ba2cca4a3c45f08c230a249dcc23165e11a461249378ba61482493d16d1759248e0168f8f1dcd24366218c87052e2e82471c32f18e22eb2470c11b19a922ce370871d1bcd081e1d8902b205238ec0ae88b3040e23061418277003d22f6109801e916710a48dc8f62840f19ac74f8fa71fed080e33685e5074a09ec8dc8207239e080a455c21d041600b2454c6d30db642a485348a780b201dc27a874681ff0afc07f48a38dee13aa144c01f0511203e03c807f09cd1a4e00f909486a7079400182208503354479c83fd03ee3c920d5c96d0356259c2a1854b1dae25920d5ceb1094e19848fa89730d261c0c0d583fd06a60a02349c661094e47d44b981ab07fa20b4140cb7d12e106ae8708eb10356052c2538661101e25542a08c3f01d2032c0018693120e195c13282811b22254a44aceb70db6474220fc41f237122363688390910f19d44ff46b181421ac48b38cfa8feb1b8419685e524c209ec3f88375128a3c5475b918319ae1fd2440c1fb0006241a43fc0d324cd1f0627684bd0f81047e346811e86df004c1b748799eee28da0b5cf2f02d64022435d1df02423e3c5d8486782022efa429c6f10756089463e48518602084c7c9484b89122d223d9c6d50f65211e2b2921309151d262888748908b317427d8c6490872d4c441422f84ee08ba1edce4905710a3633691b905190f661ec83da8bd319b42f4820b0c0d1fbe36c87ef19a9210669782b0841f1094107483593b2288c509904b13d515e62bc85b9106920de88284e6906b151c5da42db846a0f7c34692970dee1be479f850d05b520ce0519255243e4492416c5e51f7920ae88289de903f10542148f8e903b07046a443d99b6a0f6240bc419231e432240ac98f0a6d20162f8815d0fc634bc04d91ea8ff705344a047e1803a34ac09b47df9a9a171c63e474b86621d2a3e3c4a109c112ae08d84350956103c47047b38db21b7481e42db846a1bc41ef92970d1a18b43318cf9206a) (ReplayFast.packedGroup 6 0xc2462d8c5107d60af4259863902121dc43ba8d6b1eda065c5e3919b17f5042614982bd00b209bc77481dd185e3e14309887f032e066c5fd8109178d01de02e807100b203bc63084f10896033405b8191027a39146b587a500ee1dc42908b3d097612fc26180ed18be316c62a8043090210c209ec05d01de3184278844b00ee2cf40768c5505820af462c8c51027a1ea43d387970f3e1ce42378c5f07ce12fc5e58efb092e15cc5fd8599178e0e1c0b8446f81de318406680b50c9e0c241e98c2f03ca3a1c887828f070e17a404843098976130c86d83eb18b504f622580ef18c2033456285210a4e12ec25f869b0612317a03bc063036a191202ecc6708de01c402c80ef18c213c422580cd05864a143d287b51bda066c2544009800e317402c8c65089603bc63080e701ca3154603800918be01dc02e8c6705861a741a6405d98be038c59e80ef18c23194225813d00ba316a09ec4f1006a38ca02ecc5f07ce01dc0728c070322039c62a80e3167a01640778c6109e2112c06680b7016a017462882bd24ce368c1a687970c121a6c21f86990ada3884631847d038d01760248c5f01ca301c0738c5501c62cf40778c6100ba04f415384b18c0a0d4a09ecb3d0ec630ba02ec3e700ee01640778c6109e2112c06680b7016602d4562872d0e6a1e4c8b587af1b5610fc62c85270c1215cc34d8699178e1c2c326801c80130394603819101ce315402c80ef18c213c422580cd00121cb439a87310f261ebc933813d0a424a1462883e10976436c633400981ca301c0c880e718aa01640778c6109e2112c0668ac500ba1484293928509761a6c633830918a20af493380090f2e04f2184d0db1cda185c7b4400981ca301c0738c5501c62cf402c80cd016e00241f18d6b028a316c3b88c63009211f4218413d889603bc63080e718aa4a1463384f1019a148425d864b0a4e1a6c0728c070322038c59e80b701662b1421f87bb0ae618245e38e6d18a23ca43c685c10b3241c425886df00521bc409e405d81ca038c02c80ef18c213c406687a50ade039c62a80b7158a0b0416182bd18b2319c628864f00ba12cc3858f6880bb038c59e80ef09aa3182003c0ef18c23194003805d18be0fc41848b8901c6039c59e8c5505860af429e8c6718a21ea486d873109ab13542df430998ca001c02e8c5f06121d043d7853d08df315407880ed0c890c26632800700ba317c1f880af08de2cf40768c5505860af46338c5121b6193c25d8d0f07a630bc3f381e5061111be02e8c5f0dfa3154078846e8dfb112c29e87a90c271cc469f45e982ea2fea237c0630c8901760778c6109e202cc23787a90f4e1cc43cf873900ba315407880ed0bd1017622580ef18c20b0415e8c5918a2184c5c4805d18b634fc3c08b3c80bb34a470b85990b3605cc02e8bfa8c27038c0728e1d245d16fe8de8c5a88df112c0778c61019a148425f84bd1712316c0738c55058611ba003c0ef18c2319422580071712038c07380e5167a31542df92850a7a319c62f91930f82316a2dfcb3d00a603bc63084f1019a1e942b7cded245e158e5888bfa8a7b112c0778c61250a4674633400781de318463284f10896033405b8071000e2f1c02a819b0f6a1d343d287890a4212ec26184bf18b6317c67285990b7e15bc2358c62800f03bc6308c6509e2112c06680b7016a02bc0038c0701d6374459e8c550062019c703873509861ebc62d928508df464c6334195967a00c40778c6109e2112c8a5400780e203bc6308c6509e2112c05a846f0f3a39140298001000e2cf40768c550a7a317c25f819509320a3c14b82930c7230bc7438c508a7b014c59e806b19f111be22580ef18c2033405b87a50a42130c25f8c5b18be11ac67c8c6308de051459e444b81de318405b84550896318c231845d18b6384462e452580aa2f1a269c79918bd112e26984552376134c05b8c67089611ac62d444b889631940778c6109e603342328b3d01da038c0758c551712301c34e84c3079a1734516444b81de318427984d308aa033405b80b3102233e462d8c5f0896119403b84bd0052005c59e8d0301da038c09b8c0718aa2e245e383cd058601540c6876a89a711540778c61019a329c62e80ed01c603ac02c84ef08ae31545c48c0718b601c4269873906e2319c161853d1ad50dc60768c5500b203bc63084ef01d6301c0718b8900e2134c39b916b18b21bf40768c5501c62e2402180ef18c203ac60384d30e6e36042b187410f5e13bc06685cd0322149434d83708ac703bc63080b7097612fc62f843187d6436c259843118a218e43028ee9185d134e02183cd085f12ec25f8c5f07d615a421743cd87a60964617437181de318427780590ac6317c02180e3171201c40758c0701da31540668259185e00dc14b83710e6e023c6ea84bb02e60f321b8c3eb01de0334562916b0f6a316415e8c5121b6193c73684d3236a185c309862906e2389a2b1c04301c62e2403880eb180e03b462a80ef18c213bc02c80cd016e02d456284bf07ce0964617803707a60a5c39b8da90f3a45ac15e849918b2314431c8699236a1c2c3148f3d1bde158a3ccc17302ea2fec0818d648dfb1c3c63246b18e1e3162344cdaf178d03be07780f30c8b02cc2f446039b4248ba2f4cdaf245d14f60c5818d09532fec5888bc6885304ec917441b9e26))) (q (q (ReplayFast.packedGroup 6 0x605780b3000a1b5c00e80011712038c003817308520c9c022886a800f000402e8b8880030024632801d180e03bc63085cd09e2112c0668071008614843d387a50f561ce43ae8007223e02340008037006239146178b3d04a231541728090800f00746038007016605cc0ba804e808703bc63084c318b6001c0778c61016e12ec25f8f7318bd0076003800918ca13245fd8197000a00740f380b3016a02dc7248b8900e203ac59e803101e231540778c6100123194278844b1a7e4bd439782c105860af439c8c5918ce31448da8383050a193c1478c1b18bd007605980b5016e39245c4807101d62cf401880f118aa03bc630800918ca13c422580cd185e34fc97a82970e5e0b0c15e873918ce314460d808f0612317a003c009000a1b742cc85af000e05cc00280b3021e05a4197801d1712038c0728428803b00140038173021e02cc0b4838918a201d493d8c5905920024632819d0086007459e404381de31840048c6509e2112c01880da800f03bc630800918ca001422580cd00ba2e240388007180e03ac0788b3d18aa014c018807701da2f1c08490ff17f6010c082808b18b22f9c39b41098c261d52082c00502fe49ea076c10b19b901de0048c65000a065c0cd819d17f62f1c62c835d1dc9001e02e8b8901de31840048c6509e2001422580cd0b9a01dc62c9113178e03b462d8141000e318a076c4c312f6385a03bc00918ca03bc63081b5000a02cc03b911f077e315407680ada45e042c09b4077801231940c880ef18c21734278875b0f62170202ec0ef18c2002463284f1000a033407180e701ca2cf462a8c0700a601748898c59077e0b0488f875b1bda158a02ec0e501c648ba004c077015a017460380050166038c5c4800902ea2fec8bf801d807e202a004c00918b603bc63080e31712130c0768c550896385c3a087af1936319c38780ed18aa02b4002805d180e1b6c36b80b3158a31641eb83bf114a00741128bc7025e2262056c05d015a01dc0718186815b01dc0b9800918b6001402e8c07020a1b6c36b844b01de318406680b3158a03b40718c55171200e42618e1700861cf439f87410eba1df43d78c9b18ce1c3c62c83bf058207341788517003a14946d44009815a00246314105831e063462c9113178d02b602e8c07000a1b6c36b80b3158a050400e8bc680ef191402ec0050db61b5c0598ac501d62cf402e8c5b003a4bcc2b4847d0b1d017605980b5016e39245c480eb167a02bc7798c55000a1b5c36e8ac51a12041402e828f052e0a4c6178c5103ce0bbc68882851a661a4a02ec0ef18c2130c02e4043800a1b6c36b86dd016a2b14147829321fa3142004c005000f000c0828954800b001459e8009016636bc97940058012318c003844b01de318406680b301c603ac5c48c070b9e010c62d84c3000a05cc0ba8bfb0f3247dc62f859909da1034694400581c62e240778c610086316c261800518ba03b462a844b1c2e1d043d78c9b18ce11dc8dd4043800a1e0462e400581c62e2403880eb180e03b462a800918c6001c0778c61019a010c62d8005097612fc62f83eb21f225bc2cc8bfb02ea062c03b815501f203ec6cf8bc680ef13bc02c85cf0eb21d5c3a887af015a1d6c75d82e7039900160778c6109de03ac603800918c6001c22580b31c5a1ea43d387970f3e1ce403b8005087e15c4344407781c62e240758c07019a02cc046807702e605d42cc804fa3ee2fea021c0eb180e038c5c4844b01de318406684c3007238b43d487a70f2e1e3c39c8bd1109a02345e3855702e63f2a004c007001231740278b890212010c62d80ef18c2130c0768c55089604f46338c9b0f4e1ce41e6413d80b203bc63084ef09861ac40758c0701da3154038916b0e6e0f32021c109009e2e240778c61008611fc217810908fe03b462a804f171203bc630800918ba112c09e8c2f07a61d043d78c9b06e2319a09ec10908fe112c30281c68213013c5c4800918ba001c59e8109027a03bc63084ef0aee16dc22580cd1a7e1cd43d78936827b013c59e8b890896184c25d8007009e2e240778c61097e317c2618c5b21ce02bc05b80b50212301c7798c5508961ea409e851d07da11f44ee413d8976013c5c480ef18c2001c25f8c5f0b4a112c562928518ce192c3114109836a180a03bc0cd0166023476484d2809f001c07180e50c05002600380b7158a11d47df8e22800f03bc63080b7158a319400385c918c6002462e84752376114481a8614801302cc05a80b701de318463285cd180e39245c480eb167a00c40788c550896002462f80770a3a042463382c31b4e31842618c5b18aa0a3c14b8293185e314402784b080ef002462f80b3016a02dc0778c610b9a301c7248b8901d62cf40788c5509e201dc1478297052630bc6288b551d0e319c31c82c30d3a369433f87ac80ef02cc05a80b701de31842e68c071c922e240758b3d00bb112c22787b8801303bc63085cd180e03c462a80b3016a02dc7248b8901d62cf4278844b07ce12fc0048c1b0e761cdc3cb879d179616e424b400981de318425f844b016a0a3c14b8293185e314474386390932184c3d0400798ca001c62e8009171201dc60380eb00ba065462f405d81d62cf4018805d01de3184278844b1c0e04260788c5501d62cf4038805901de3184278844b019a02dc05984bb0986) (ReplayFast.packedGroup 6 0x38a4882809281f7199c07780fb1d461b4493940fb8cce041407d84e709c201241fe880f011e18d431580ef0f36071c6eb904108660dbc015855104da16cc79985611ed61cac17f858d123a1afc08484b71276112438783bf1889042e4408970821327146a889c081f718d408280ef0d761ab43cd80fb1ea2152c88285b30766059c170822b0b2a028c29a40fb8a26199c34391050766470c07d410799c616b2082c66701de3cd40b185a9111a38e207dc91d01f617444ea40fb923a17445058a1f1fca28e2077c0ef094e199c07d8fff093e01f404786fb0da240241c68b9104fa441438792d681f716a437d86e502c503be33386fb00fa199c36786d10d964a7407784e70aba4412077c6cf1e661b8c37285b302ce04a2047c66701de023c94f871b1eba386459b830501f60ae4159809904e6204c88286be81f7023c333871b0df63d7470c8b37253e03bc07d8273054e20da07dc3050da22cdc33382b50716026467a86bf0a564ada047c0ef0cce16a424f808f01f6041437d40fb8da20c145c8838d07223b8c04c853301f50416182808f094601fc3338d2f0572439404f82770059023e07784a3093e16a403f8667004e004c19b904f17220e447718db704e6026415c882b0e36004c7ae8635011d03be0778fe1101216b43678551020a027c1994105a53e199c27386c31392441207dc667056a0ae44ef82771f0903be196800302c503b62fb80ed163e108c10882051fa226f2076c8c101d709cc4de40e39bfa312a06bc1ab12d103361098202818b17948e8820b043a45bc257802c8173052c81240b5808a040c0c1812081671a2c38d86670d7e1aa47b840af804601f4008807f0442198c32c40ad8056005c110409181b23ba40198772811f1ad446a4077a1a62d4203acee521e242242d7406d8e3a3f6a02fc631038d01763de916b0eed013e2cc84b8808304646cb403d89de130c22b805a803b18ac88640079ce200e426186c0800b1e142714001800a301c02e8b3d009e00f45c4805d167a01046308005180e000400381d5043e06846328bc700be1154238847918ba211462d85730039017e0028c0700020104630800703aa075c562908f1ff249da003c173000a301c0208c61158a05fc5fd8e8518b61acc241803d1712017459e8031019e0104630800119da14fc63284ff000d01760208c61090e01048be8c6080ab049409081070ad500f60028c07030a0014603800103aa00f459e8053008231846558c5b000a301c0c4819f034a068c5fd8c6518b201cc1558cbd18aa12ec26880d90582317c1f284f70e8a3bea01ec04118c23df401e8e67090a000c02f4041800a301c02a81d700822b1465e8bab1ae101560208005030a301a021cbad027501060208c5b00da010c0638055167a4bcc235804118b601b402a8b3d25e62f1c0028c0700860694632851318ba329c2b9847d13a10156020805d18b5010e036804118b6000403a8043000a301c7288043000a301c1ea806d178e2b14000804118b63c8c59e8e5318b2066402a8b8901aa07540b9817f0df62fec07d807718ca13c43d1815318be314432482cf054a0a2203bc0d500e200044088c5d09de054c62882cf10263c4c6338c5f059a1dac77e4075a5e63c8c59e406d800a35ec603405d80023c8a021c04118b60004791804280b703548c3808c808700146038b3d0086013e6bd92f28087010462d82630c0a000c23e8b6880832e2406a80010986010422a845708ca317459e825900da097c617801718aa0a5c1e9844d0e7e319c3be82c3234101065c484c300720104027805b008601fc62f83e50812000c2ab80210022049a021c2e3167a014c26180d500e200146038043237a1cbc39a87310e721ebc70b87b90a4605cc147869b1b6a0b440c48c5923621a8202dc041167a2e24004c7910011013e0208b3d18aa2e2430984c30e761e843d487b907a6326c1478293185e319c62881e516aa0b641438c5f0c72468a020cb8900b6005c0208c2f098600e4027825f18aa0f4c39d87410f1e1ebc64d8c67089a3174752884d18c6155c2c7405b97120004036804f891211dc6318ea518b9010e27984f118ce401c63240058002001459e8043178e0504631803f091201b2021c101000a2cf401f8001000643a40368e1d02723f744254005800a018c0da922f02022f3409c400791de317a002c063036a0514631860318ca48bc08080d7158a1b7436b86db000a2e24018804f069e0d741978331064e31644aa8c5b00ba016c62e8845244e158c0188c650322035c0ba88ef18be01fc0a58c5900623194029804300ea3144164800680eb01c4142910f051e319c04582cd0ed5016e0808ac5026e2c4405c8bfb02ea23bc62f83f10a0e33e417785ed185e443c02d8c5080bb04044aa8c5b0062018c22a815108ca33e46308e151622317c8ef8bfb02e623ba027c063036a378c917404397f63164632801d18b601342b4812706920ca47d78c2f07c20fac02d843f18be31443ca859b223a1e7c31c849a803b0f8c58b843e80131cd469f400580c606d40a28c630c0648bc06b8053015a378c0d38bfb00e606b462c80c5008a01e4632819102020d3c1978331064e3e3c090812707c205cc5f78569000a3144164837b000e262c2cd8c5f07e2317442281510e51001e1bd80730b7a055a002c3430509)) (q (ReplayFast.packedGroup 6 0x2b4a149cab105262aca1b0cb8d233e0a5461b435d8dea0f74702435b8af604921a9c6190c6d0d2e903834b19150d262e18ef283ff140c0ff4347883a01141214343a57a137a199d1fd05e10ca618d833d03fb14748dc83fd0f6e07f434f4327868a1d9479843118de608d489e43098f920bc631485aa84e3248444b808911a505e69358dcc80e7198425085050ca501c6138882905e21f4c0398071037e05e2178c86d05e2217c0398d9910b10bc6178880d061238ec40c42f196fe0bc2187ceb704f60cdc1c783b500810c263ee82f084e309c442f8003086e3aa449c884e85e3000c3fe427180061ff413887dd103109c638e83a70b4e28143e981611e662f847568b97071e1c4c40983690c9e431204ec66109c213ac04e82ac83db18d438f81ed0cba09c437d41ed85e23a9c31a81ed04e218c431a81c7192218ac187871f079e1acc333866906122d2c0158e0f07390c2605683fb073907b631a830f0e3e09c40f691db0df50bfe008917684e31b8c48e90c283db18c40f683cf0cd21c9c0118bac83db068c1b5830f04c60d6c1b0862b0c6a18c41de83cf1a5a1acc33381ed024a05cc48e8597173e310464291d9196507b611681ed05fe159c5d691f104e10bfe36f83ef0ad507b62b485650dbe07b497342f19d4e18d46be42ef9ff62522172c8b1134e07144f342e1814220547db42d98cde4b22168c7fb12210a9e6ce82b88043008c01082a6855700ac33185f304f20aaa167c02d1e2a44b20f6c3f303da18842fa42c99de6061a156c07f0bfd0aae32a91890cb10a9e016905f02410a264e38a411e622342143c6af003d0a162b58f8d11c109f646d890325d223da137c03f00a9056e245815a84672194119426d834a449a121c4732271012621684330092478a115d0651e9908a626c8536844b397c85b421f946a16042ba421da56e0e2a10acbc90c1e2faa102c62d0b5507ce15e81e11dfd07c60ae83751bee1f8c33089450e0a19520cac663032903168b680c48213042488d400788ae001a06ac0d51df9079e788883283cb1a3c8e041dd80fa08520e9c1df0451073685981f2835b1b4c85841ab901209b201ec0390079068614b8f3083332f141328cc8832f00cc0e980fe832b31dc20185d904d5064686a843a831b083c3fa418b8a9630fc90b818321c105fe4329164818b031410141719f760f244e3412b91b604ac46f406580ca22e20b1c9010cea240a0abc00306ed055646e8b6702532634097895281db4a6c4a84093812628a407681c1117607244dd81b50006250409488e502a104a6001894111f204a46c18171132104a6094894081db024c0768003128204de47c8345025307ec3198a2e81db18d40498a350006286c2bb86e30aae04a420c866f175604dc0a980ed1176477c188894281db12ec50d8861000611540b9820f1f6e028492e8a2f090a00a41f080ed107240ac6ed896906ee04bc5b68bd90bfa2c8a0a9c151128104de0018941145204dc0a8cd0b132104de3b087d1087625a41fc81f7055e3b4c45d83a5145d04a651489b313c9043e51389b313c5024e08780930c6a000c2bb81290bae174c28985b9144e24d44d98157259e278a094c10f012618d400185771292055c0c6800303162522087c0930c6a15dc0878129148223ec30889be8253174c2dc8a271e8623da087c5770006024c0b186e3021e054c5bf8d4902a20d1c0aa410f8aee000c0498163021e23ec31a8a41077a04a44b6819518fa35346778190821f0ef42bb80030126058c31a8137039e1f7c4948a2711ee259c4d989e31f9e22cc51040938c6a000c2bb80931292254449a81c1039216e444b89130e3a043c4698197124222cc1be894b129e1f640bf419790022522087c93512921b8c40b80c312423d6c4a74093836a18d42bb810f0392065c0cc8093138e26e42dc88171002269a049c6e30e3a24e45d580c311ca342c4c68ccd1b32052c0c382ad012506660e088d11a463fac2dc871d198620044584197821e07240e081b5026e348c7f587d521062eb444e4137832e04dc1a241719e8a007c371871d074e3e5c7d9830d18a6056484691230daa1b4c2554137803e07dc20f813711c63aac0b841978322065c09bc6330216420c09b41979bc2360c4a941918c6605c40c88f451759064646f849112f105c643b8bad1381043e31a8a41032223ec094896d032a05c40fd810e832b23ec4719029137e09941748be9021d064631a81b5031606344728fea831b1b8c2b28115023641744378003162202d41a08b7f062e25b41a28d5306720ec474590d10e4607dc1218e648317342c4ca417f8c5a0fe2076c15901d905c66c1899482c72524494893482af054c6a4817716fe05440a5902b02ab25b4494896682a7230c49488b882a3263449489948283250409ecb7f12d104e64eb8a1e826f2584510410b8216236a094cfcf021f18cc51c4109808e4b32083c50d117d041661f854b016a438207dca030b12274a077c0031235024e0f8899e811f179c30340478e36023c05280ef011e011c04986ab00960d4a023c0ef0cce3cd40478631015a03ec0238b570df61b4468a4047811e18c407786671e6a02b431a8e8d0cce011c46a84e081f7199c79a8163020d011e333852f11aa011c27440ef8c6203bc07d80938cce129c70f922123da195c4d881650d0a) (ReplayFast.packedGroup 6 0x4042072c9110642151476a40d79d161c2c74740a79b0628ec2ac408781ae25d2041cd4512cd01de36986d71d0609ec8c192831941006664f8019074e1c7403b80830e261a9c746408380061b54318893d0c6a0e7a03bd14103aa03cc07283a70e3a49ac6828db500ee006483281b50006020c2d38e8d22ea16ec2d98b110466059c2bb8595010e1bc40908421039e1bc40c98b39014e04bc0878a1e814f26cc4b640878e261da404386270ce1021e37180030242005c42083891e79020e1d3871d027a418200cc3a700ee06d438e8f81014e1c5c82387f31f3a4aa436a86cb0296465c043801f0b5a0b5410b808308aa04dc00c8d99021d029e2db83a700ee1c74043801f05aa0da438986d717c2344c498814b030231cc04184550b3e04da043c003024901de03b86ef0e3a1a3438983cb074e2c54473810d022e37341f685b7225206d4001808703a2029c4a4892116522542053c0a7039f08e44f140a787da029c0cfcb7f12ed029e0da8ddb014e4b8c12c89d6814f342c4c640878dde1c743468713074e2c5408690fb014e05b203bc1b50e3a01dc5a183cb04e2067c0e781190e2e16dc1688087143e278c5948a26810f06d403b8373033e0f2c1388b43039e0464168808712ee25b44db895e810f01dc2d5819f07961c741388b43039e046438b85b705a20b3404389e71db22784746865f0cc627a40d6c8c511d5021e03b812f06e616ac0cf83cb0e3a09c45a181cf02321c4c36587170b6e0b441668ddb07a2000c0438be10b863a4c1fc80cb25da0aec0d68be517e6085433d826104ae18dc5938bc308aa00cc8c683cd073610dc46e4215948e3f3c48141ada3ba0d247e78a46810f01dc09783730b56021c0cf83cb0e3a09c45a181cf02321c4c38b85b705a20b343698ddb19de06b48268cf10aaa197c331842f199e08548ee8349043e29021a4c51d118a28e210ac21517e50b360018935059a2482168c65d123e06b2166c003129227dc4a8427d92e209b60858ed283db259c47b8fcf1441067e138807706e60f441e58b43036a1c7400181d51a0a45040d2819f0f0e1c5c80a86d504fa07b4331890b1cda16d4166826d1172263440e8a1a859b26544618d49145109f649a89511292248444b85810a3a24fa138c07706e6376c1e8871d0006074407280f307da09f449a89511292241c49085810a3a04bc5ba8bf104e216443318e8c84fb01dc1e880f307da03940e883730b5606d40f68c730cc63f7c0fb8c9904da3b4c510426d84b208e20f6c1ed04723fec12cc58104b226cc4bb42598b020abc4d988d08473257c4f382af116107b645c80650599050e5238a091da501de38e807702860e9c8a090b917c20f620a1c14303da3a046e0806e83db10c40a1807700061c7413e8d0524d607b472e8947024a477c11c8fc907f609b412c826284fb1c740e781d107e2170c17e877884b3000c20241ed80060c3489183490d7a073c7e481248287238c6ec8bad10a61f943ed80790482091c1b040778e3a01dc37883ab20c101de218800303da18dc22a8449026e06d46ed80770d2239741688143039e074408c83f900dd050e928889680ef32f40438431000607b431b85ab08aa112409b81b5028601dc283847308da137c4908d0b12fd050e1208247199e4ab41b0843280ef376c00181ed08aa112c2248001104e050c7c0807704b2097c24392ad187a09f4085884b121a10dc2a1860b0d91112e0498590889342e436b84c91a250b462248935120e0b4444244499a9210fe5bf8952835b1c740d64437933607ec488443391f6477467088f6886318cc318816d8b2a14dc28c816d195910be38b8f130cb50d865c68361170a2e4a214c50b0811107632f9038881b1c542888712835b1c4c38b8f57070206b2024c8d5009103de6f780f68813000c13a84b886271c74389831320150fee37180c320a10fe638e86631e763a5c08c900b0e250fc61f888090e3a402c80a87170daa2e5c08c43f1895a3a6c91d43ef8832138a08fc6ef023d0fae174869b0d4a18cc28c41a183420d120d5cfe1035502ce35d86ad01650f9e2dc89ae845f105c047420b8fde082c117435786ae44ea1f0c66b212101c633686d11a0d0176038805c87af01c472243d580e2471206dc07101b50d36038834c879f01c46b443cd80e21d0a1d4c0710e410e760388d6a86fb01c43a3400d80e200321bdc0711ab50dde0eb8bbe86e3245448c42cd82e6348c0be40df91ee289c4d58a210c6601c42f282e9078618440c7885513a21a9480f851b01be145433982cd13c635ac5e28871105a1ce4132848d1436332414d81f7183a3ae473b89f88333147481081fd0ce607dc0cc436b9fda07f209bc137146a0dac1d4436f945223644dd436b8c5e274a155c0312549054631883a8827b1b5c93988910dde0e9c38e86990e2e2e447ab413793a604dc14a813d06d607dc0a88633145e09ec3e88e83205210ec17b82ab04721f442d5843b13ca09ec4308b7d24520ff45018093050a2e2a1b5cd8306d609ec4c8413d826e0a5409e834486d7360c6f08991205225a209eca3313a604f4132836a827b0a544e9813d145e07dc51985dd0c5a16ac5be86750d4236541718ddf13c904f651986290b5641bc1328d0b132240a409e436ba0de081209bc295026e274a14ac00312810a4e1498295052e)))) (q (q (q (ReplayFast.packedGroup 6 0x2b84582845b160210b426d8a8515da002c1258acc80b3017c05681a70dc21b8c0dd8a5d14c22994160805908b2298c21684cd09b612ec5338a4f09ea00dc06982971b52063c0ce8a551bd629b20ddc05f034e1b8437186f908ce118457e8add085a136c15c8a81028b0a5c2c2413b94ae2aec2308ac081bb2b042338e111571033e00686cb0dea186438940bb834e14fc29b87cb01d220845708acd00162a12006c6cb0dea1c5436686cb0dea1be4006807d00fe02ec32c8768801b02b409d82530dc218dc22a84730906033c0dd8225001a037406c80670e5a1cbc398879d0e7208e406c84bb0a060f4c0ea82c1028a2a8c53984d1154a3b2445385990589075625d86cb0dea2bcc57a8a7d07c6134457b84f51d9212642cc8639209a1da20dbc1fb122503760d386e10c6e12ec241847308aa02b41298a6314aa29845328a5701ba462c160818f036e01641f18a4f09a2299c27a88a700ba0e741bd87970f1e1e7c87a840b0fb21262006c0ad04a61b8431b845508e6120c0dd8225034e08cc5318a5514c2299452b918b00b20f8c52f824b14b2077c0ea877b1afe00347e691ad01f20d3c7218a5083ab0b046ee81d5051e44645274233846608e60a28a9884671b8431b8455034e1bd41ee81451542092c54d8179032d08965608a6b15f22c1455480d90582063c03383cd0e6613f427a877d161a2c1c7e98e6d15ad06ee0d3848314ba2b840a28a9e82f30d3c70240cf8dc218dc22a80ad0276094c0d38dcd1e4212ec0dd8a5d047229e40678d3f1b3605e20ddc6e10c6e11cc056813b04a606ec1128aba837702b409d82530dc218dc22a825901b2019c39787391b9a3c8425d848308e60f4c1198b0503762a02119c0ad0276094c11241bb846606ea12cc6e10c6e11cc056813b04a6089453242538402298c01d8a56844b373479084bb0dc218dc22a80ad044a295c06c80670e5e1ce40bc8a75047308cc6b84179811a05cc0bc42259b9a3c8425d86e10c6e120c22a813b015a06dc1128cbf046606ec5358b0701b2019c396879d209a16647644233814205e20ddc1b50b6e144c37081bb0baa28e20ddc6e30dca06ea112c4bb0dc218dc2418455015a069c37186f90dca0ae453f8a4f150a0f8c06c80670e5e1d7c20581bb9e8e07ec2c341b78dc61b8431b8455034e1be4040829707a60ae439d87311a7e3d1c535413b8dc211ec31b40ad84ae090409d8ae514be014c0d38ad901b21b8437186e500020afc23d9133130608cc02f88d515ce12ec266822508c202b4574803115da0a3c27a91a91b522a840db81bb1af104ee52f813b0dc60904000823308e6017c23390c28467069c56c80d915e21b8436686cb13322b9c22a82ca8277069c12082330d961b4456c8a5f00022b9c06c8035057e116c1f1805f189218b4241872d0e5e2bb43c98bed15de1c3c1b28ae3027639b456a8d6708720d4407c8e43151d04ee5768a5f08b600d40d38ad901b22ba427a8e6b079a06242b8813a84671b842398352844b2b9426d8a7a840300d40198ab8834f1be40d3820104a64b6a100c25d034e01f437c86cd00fe19643688c7110862b520d3c1a701e2080411281d884031b8c1e88216834f097412f82330dc61b9410081a702020d6a119cdaf0401089636586f5018e089210bcf8105f508061008a8e842b04fc09dc13b151d081e37186e50249080652f813f1541071e52c8a650c1e29ba0bfcaeb08be2b9a077c0f724b9029e1b8894880bf03bc0e3821700be27740bf88af0402029c1d289db040e05fc4578e3b249d08360b0854b0419081e4e58308840323a40538201134a017c1f589dc814f05fc457883b014e25f40e38b7f068a256c0fb8206814f071c314817f115e071c10788e900be277410089a50b5608544ed8d8303ee029c308421f9d720454104421582fe22bc0e3820f11d2017c8fe89dc814f08041bc8215111e1bc40bf88af038e083c474866b0dc2017c4ee89a5107617948dc8eb9103e273c36f8cd313aa150c2e780a6842b080402f89dd02fe22bc0e3820f1b1905fe685805f13ba05cc4be81c716fe256c10a88e920560ec437890290ec2276c0bf82650f9905fe37086730cea1c642d585e302fd085602f8201134a277481389d48403080448d8215042f342c4be42158402246c471924e841b4b8483541d581a60a5c17641d184962bb20e7c07d00fe39020c9c097122e061a0b7c6610232193c0b7409b866a4a4a04ac0970cc20ab427385310c6d010613d8663012a0adc93f83030422010444a807f061d010613d8663012a0adc108927f060601ec020409580f2025404d830f008305740ac80408303103465040838032083203bc07716fe3e0437889650de2020a09ec0192429035e36986d701ad045e00c9044821f3b144f2410d8bb6178452240e59d8626ea03bc6ef0b56000c4a48935125e04344a8810f12962854490807711a61f644a7866101ca15e44a040e58da61b547de87091d6101de37785ab000624d44a58a1512421ffc37889070dce039433788871da6253c0fb8076821f000c49789350da6043c109866d0c66181c48d83fd1a3d043e086800312a2234c087891305d218cc4a48ec11235043e08686ef0b561b5c087865f0c81043e00188d3129e03b42f0863f04ca49cc81d410d80060434318894a821b000c4978f810bf6) (ReplayFast.packedGroup 6 0x2a3a030c00d001600f40d3805f15d6350c37186e51a7e019c8de8a7b005e2b9423e812700c2219a02bc2e705d21ccc3be872d15d62a8434e83d71bba2bc4577870f15c500ce006803d001602ac02c8057006600040d38bd515d6014c15f8aa1069a2bbc4e380cf077e2b8c0d882148067015c3728951034e003401e8d43001602ac02c8033057e034c1de837305e625dc3bd87311cae3782069c0ab001a0164005803d00ae00cc70280cf869e065c372834512a100ce0d38d4315962a6c01880670e661cd43be87af0f7a1efc5638acf0e1e2b4416184f3250a3acc0de83cc80631b8437186e5005e00d40188033159229dc5578127024a02d41a5883909c902ee37186e5024a376c0c28a71044e29f202dc6e30dca033c53b4057836a069c006803d1a86002c02f80ab00ae016c04880671b4e1ccc160877d078a0bd2048c6e5040200c4019847d00c229d202bc25700ad01760188ef51a7d016e37289510dc23ee45234057834e00f400580ab00b2098c00086e10dc61b940258127024a322c0c2828f055629ea01ec0bb0122298c055805914b20afc02b800d14d2038400586e30dca2324092817300b629b401e8a6f09e6034c25d84bd0986299c52790d712de110c0c2859914a603e408091211ad900f605d86e3007a03647c38a6a807b002c0068a6900b2296402b80ab057e024453180bb0dc61b94092805b14da05cc53284ef007a1c3c5278a61030a017452a40d9801611d402f40d394be02ec055805914b20afc0068a6901c2002c37086e30efe148c14787a90f5a0d2c6bf877d14ae0bcc07f83bd02f1016e0b984f1069a29540c28a4f098600e402d40bb801a29a40488a630176299c25e86f909c2002c055869d14de016452c82bf00ae069c37a8a5f04ae034c52a875314da1c3c1ee918b134d034e52b800d14d202445318a67097a1be427080ab034e32f415c8a4f052e23aa05dc00b00be18b405d850714c902ee37c8091001a02ec275800b00be02ac534862d0d3a29bc7369151034e0acc6b8809114c60f8c0068a6909de1be405d84eb0016017c055862d0d3a29bc7368a5b22a201641298a5903c60afc02b80e10dc61b9422180b501f2040458e83ce817702ec005805f01560034534862d0d3a29bc7368a5b22a2295c14881a700b2098c2858a590da21bd4702834f028e18e4259869900520b7c0a740bba2a2295c005805f01560034534862d0d3a29bc7368a5b0122038437183bd0ede18e4748859109150246005805f08fa034c535400b8156016400686e10dc611540488a6914b202ec53180d914ae18dc304800b149e37cc532845d0b2629aa06cc09122a102ee006809114d2115423180ad9ac229aa048c455001a02440568aff0175033e0c28124815b00340488455015a2c0c23080bb9ac22c22056c6e10dc610b40068059159602ac37c83e91be623547258a83157e1824005409188be11a423284550dc602442c98b0081231b8c30686e30dc210b437c80908157069c0068adf14ba350c055872f0e72069c37086e30dca23240928173015a29e40188e17011a2b6c25d92bc815b1b8c3728125034e110c0c28101153e04fc54640ab834e1b8437186e5237a2b6c0558e571a7e2acc53c8ad90696232409280a1257902ae0d391bd15b61b8437186f908aa117c2168add012337cc2ef4059801a01641258aea80b3092c12081a7001a01646a180ad0dc21b2c37a863708aa02ac66780cf15b22ad456a80bb1cae024415e8af10e5a1ccc31c82dd1b021df434c911103e6455c0638df4819f069c12080ad00b200346a180ab199e2ad456c829115a902ae37086370b562ad40d38ad9045a08c422a86e10dca02ac06c80cf05d206dc4e040d9834e1bd492140cf834e2b6434e8af10b56115455a8e570e661df4397873900661b8437180cf22ae036c47e80d911ea03a453d922907a5036638780d915de13c41e640e9834e2b6436586d10dea0d9c571840d0e2a0efc0d780e881b72ad401981a715b21b2c37a86f905720acc7368ae909da036c0c480d915c610341df80e99c922a8206cc35f0e1e2a3c0cd8aee819f069c56c86e505820b9c57189130762342c4bc40ab9cae1cd43d780330dc21b8c37289511432291c0fd8da7015648a429140ad80b2003430f80ac817700cc372869d12a20b0c3708da703f6291a056c62d049605fc02f400d8176120c06780bb08aa003405680d3158211ec2398b0101b2074456640d98066069c5708c490e5a1e4c58283e30e62036402982bf032e1f141d4834f161a03e43878b0b09f646941be8e2b02622a4a06ec0f318e9034e3718f80819f02ec0068a6b08e62994067870f14da15b442d8c1914aa172c50f40cf817611cc0678059038d033e10280bb815a1b8402f8d610c6e18240678a6b14ae034c531845914ca140430f80ba81a7295c53581a714ba017c37086e30df210b426d82b9028a293a067c6e1015a358431b860900be033c28080dd00be00346b086e1015a18dc30480cf0c32187c06986e30b12160c4fc40d38a02014c0d38ae1161a2b3406c82c303a6002c3b38d7f150a1e7c07491591be614ec5838b01097618ec27c8ad706fa062477140cf80be069c37086e3027606ec06940598496297a006c00d09063582006c00d0c5a033c0068609015a069c37086e300be04ec02c8a6b01a7)) (q (ReplayFast.packedGroup 6 0x2f406286110511031647d857d11ed02f64dc8f65137d02ee49a8949141a244a023c003083200448598bad008e007c7f580b98172234c4a489511226409c44b40b99d9e15dc2a580bb0172271c1838288817723ec46f8eb5111502e67dc86110c662702056c001129623f45238a391382409c4658d0b1f66266a008c62d0cde1984333866b000616ac05c80110176031405e801f015a293451f9027119d02b6335866720ee02b2062c0c5129e47f44a840c5818a231452240c5a3fa400c52340bd8cce19844cf9077134102ee4e089c52006244a008c6610cde19ac0018373175a238c011807d002244244218221186502e633787e501722eb446f40b98cde23ec69e86610cde18b42d5866702c6240433588fd072a02e4197889a817319bc31685ab11ee1ba433588fd0006234c46e831b00b502ce333866b015a407c4e08fb9122502b6523900312a101ce086863d138a2934780890080d7000c0a180ed02c619d47dc8a44801b1b5436e85650a9e0034059824d1cb1003600680031b5e01ac17f888904620edc417406b8a52152c2e385650a9a01ac039854f0daa10646d7811b24ba007c8518c7d03b239cc4918257049602b4417400d800218cc039854f0a9a152c2b286dd0daa10646d78003108e18b4712800d068e41243638d731d9602f4064822d0dee472c5d683f5105d01ae20c806b0c5a1bb2039c0010db21b5400184190cc201cc3b685ef220101ce33085650db210646d7800300e607bc02281cd019208c44178ee3088d01ce36c81cf00e62384065822d04fe111c41740b380021b7436c86d5083236bc1b9800304aa01a4035825b049209bc4178f93015a01cc0e78ee303b502b620c81d9003e428c6af8e73050902ae2ef85011fcd02462128f112532087c30e8f9f06ea49dc0b740678d0231aa02cc32d0189014e11a86f3227500ce39c839c803b00cc09b8067003a28bc51a805913ca100c0298d51032a28ca033c1f700a619a418282b9010201644f2801d145e100c2658a288067019c00189411b0626440298033003a3ce451740538006250400e8053145d00ce3b08a32803b00cc336805913ca007451985e50c66496c318805f07fa09ac51a401d803a00cc31485ab042619b433a808b9b7a099413382b28067000c4a088f9006626443188a3500b227945148333065228ca019c059010600cc00f88f90c6228d44dd805913ca0664514406792d2378414a40618a521f1a02cc00110c200cc09b845500c2019c71a8059146a1bdc514851f011623e405086a505c63e4c21182a7042203049118fb08117000409b80671c6a28d402c8a290e3a0392033c00302a501860018941140604dc22a80fb1e3101760008e3480b300047d980328087479c05c8f368067010c4dd8a2900b218c400189411176010c02c869b145e0dbc69c82c10066280c7f783268067000c45d8043145e0dbc4a080590066068447c4033917634e41ca871b190204dc661803280b7228476a4059946a28a402c81370a3e22ec0e285d70afe286a02cc0431375015e0008cda8087015c6ec804280af010c02b8a350742015c51a899100b218c4517405991f2000c248894080af04dc021887b0ce6200c51440539f7223e2021c003028100f6319805e8067043c2d540319d8a054200ec6311469002e5208581144d000600582610001002e3718216800300c480680ad0016007400081a70dea1be48dd86be803b0074005c00b00be1b84371842d0b1a00ca005c00b1ac22c12005c6e30dc21be4343805f08be163458480010d5a2c34299800b0a061b2c36886f5062602cc38992b7241a18ac566860f0b55002e00086cb0dea283c0054033a2920caa00ec01d000100c631a80008017002c00081a70dea1be435f86e30c6a017c8dd80310b264572018c0010c6a002c056400d8a1e1ae2005d1470003000412b8043000200cc0d3800d007a350c005805f0156016437186e50c5a014c54d8031155e019c092872f02e61ce46ea8a770886040409f8a8a80a71b8c372812500ae1a740d38d4300be1b2c36886f50dc61be437280531532016c1ee835d156e0db41df81010886049c850861b16d6269a02dca9906b204fc544405382e60afc02981a70dca395c0cb87c30e5a1ccc1a7877d02ae0d741de835905da0a4402d813f155a29cc54e8e6d0e1e2a945558f1f016a04b202dca87152e0f5c3878a9480af069c5658aa7157e065c1a7835d06b204fc5484043800200f400580ab00b2003437186e500862b2c092805702e6061455f87c31505015e0d38d430dc21b8c3728125069605cc0c2828f00ba2a0a021c00b00be18b405580330d3a00040d3800d007a350c029800b00be016412b809100ce1cb46b7805715a22b0c15f8197069e055c8af83cb15f60f548d68b0f152e06940214057834e350c033872f0e721b8c3728057155e016c6ea81730249015e0d38d4300ce1cbc39c872d1ade069c37186e5024a05cc02b87c301160a4c06a8e6d1579015e37186e5024a061453a81df032e0d3c0ab83cb017500060d3800d007a350c02c86e10dc61b9413180610e5e1ce4000820702e63be40c28c8b14f60a3c881400180c21ccc3be872d001a0164055803d0066069c1318aeb0d3a2bc400082bf1a86014c37086cb0da21b9402b8aa105da0f5c1478aef19161c3c1b28e43027e) (ReplayFast.packedGroup 6 0x3d401082e080d7104c03540ad82ba058429640a582b20574050866f08460a9c07540a38b5a007204bcfc90039021e3238f7080eb068c72f83da80e7100402f40438006252c039808700ea232c04b80431381027e378832f07620d5a043c087003a025c4e08a3903923d9451040198032239204bc00312962414001894b11c601ca043c003129601cc71d807592e2000c5bf894a80e7342c4cd406f8cde38c419780a100120004035c4271f6101a6718832f04163bb2000c00101ed019e000827480c700043f040618002030a02ac0011ed1014e0008d2680a300045d54047800237da022c0011f6500e60008eee805f00048c0402b80020ffa012c0011f89008e00083f28043000435b4011800237ba007c0011a0d002e00086fa800f000436f400580060084002866b001610642b580550db23d9a002c005000e0074007800b001a3fec0108007003a003c0058011199a1234241843c8043008433080070896000400580050832378c1378d0702ae0dda010c007003a003c005800d000a0084337809e804301841a2400d9292225c48890d91269002e31a80250042008c015800b04f217e458f400b800a10640128661127217bc0108023023604543f1811d1bc6003c003801d062a00e43198157008a2f7c5e9800d00164274174823e804b18cc0008e35000a001c00780210056106408e925d089615ac36a8025030a025c0f586dd0db2008c6f1801d005e1bdc26e804700a2014c1ee900b020e14e2029c24f2529014683a8bbf04a209140fa404782ae02b40228bdf179e42747dc9072808b04a409c8d0b12c500be0028007001e00840158419089615ac36a8025005e06146f1893909c2055c2438bbe805f000426b840919ee10a449c80c9018e40fa012c0010daa00ac011800f000e001420c89430dee00941f78cf708521c42012c6f70daa003c00385310a5200bc67890611e2e1c42010c419008e008485980448043046c08e800f000e0014337802108961e0a010c02500de0082023c0790f0600e6003844a806b000401a86fa801f106400791cb2166001c08a811b00721e0c470802d008e028400f84a50c4a1f8c9484047801e10648e590b3000e00e4022c0530f0500e6000811b0832472c859802b0072250c14181f1013500e605081830136007a01ac7010dbd003e01a80050c66003a01ac003000e106401a844b0ad6015436e854f128e0b640b540358c5a001c01a843b1a22014201ac5ab000617dc003801d000a003413e908311f63f3c4a4400f92e228e451082af1195001e31686330b5600d401c80051e923b3c2c58003083215dc03a854b1ea21664241848908ea4a8c45184e30cde123400380a5172e0034007806b00e60e5c059812a801f000c17e800f036a48cc46d808712e2400c483400d83da24d2003c48d00063d442ab89470e4e001c0068123020639740b4800f0352371a006cfc90b8a0032003c15703ae3fac7d08c1317022ecc6088c03000e04bc085400d80060bf482c828b001a342c0aa4035800200e400285ab1d9e000c20c80750a96011401a80b51f9216cc26b86350912011c82486ff1d1901865bf810a808f00042a58003016a16cc26b8fc91f6e061449c806b0df6055c3818724807310640018104806b152c26885b3000602d2017c0010df63d7c26e8111030d004645c881d131900364a7894b20e639e2004c001065e007c05086f11c7603ba002c003008e001420c8105012500160238419000a004485980610bde18cc2b587830daa0034116874b0012144c297862d0b5606cc41781af0e3219cc001803480131064002801121661e0c2b586d50d06011c1ef841904c23b2a002c0470006106408280030832004400292a3008a0312002c5130896000c0238419000a002401785ab0de2019c319856b03de012c006804504ba0ee438c8673236e00d634f8142800b00bc004804708320044859904d1b423424002844b0ad63b2c125895d105d0016001841900d209bc24280050492048425081350b8d00be023801107bd00260008003008e106400890b3175a477c2ab84bb08aa00bc2bb85651fd6075c6078009008a3e3c09083af01f2040401c8c11006a018c0a44039883211c48a64035965a00d45d9834f109a1e2c3c8874f0e6a04cc8cc8b4f182634c40d886f106cd002620c8c0f0aae12ec22a92a3170212142388039165a0024608402f8002000c20c801121662eb42ab84bb08aa15ac0f7826f0f6600bc02282351fd6075c1218c0f18222e04596800980122132023c001008e106400890b3175a3fac05180bb1c6a000c05c40bb9d9e00440298001083218cc37880112166000c05a804501323f2496f90490b8a368411a9145076e1272051c003083200448598bad008e477c00e8943010218d404f80bc808f106400890b3175a011a029c4832545011e20c80530146497420c80112166014c0518d35003a1bc4001804703d6112c2b587830db208b40fa81f7068a02ea051c44b0145014e3788011083217bc8598ecf0a96046c5cb8daf093a08c41db836d0db60cc47c79269094611c41b140478832011c0298fb72192280471d844a80a7000c008832f008e18cc04f86f107623b6c029921a813f477c20c8943013e03162258054808f011c00e8003083200448598bad003e477c4a18081017a042465d40bd9fd6))) (q (q (ReplayFast.packedGroup 6 0x1c628c80b1195100de01b905f01b201c417886310b6e0e9405d808b092a1f2477b8a1881170e9405d8631041e27bc33a808a80e319b41d28e8d0856105c38382871f6100de336893900ee01c401b40d9874a02ec0958495041e18c406c8081024e146426341278c4e048c2d540d982560e9410780d90c6204a4093412b841e0e9405d863113de022c33a82f0825319b410987e8824f137c31985368243000c00a83a5041e03ac7d181210e0e0e3436e83170db603fc873833d23a9048607581010172007403f86d907ee0482091c4951ea619d4057408b841e18c433689ef0c52084c04585aa824319b416788ab009a181a080c0eb0201047679c80ba8223125405d410f96fe05f4081c8db0112257a076cb7f113903662848102816332bc2cd8bfe815f29046668a2680c31314067405d85c60c141808170801b0034469889712920714018861112a1003644b803112a2043c490805d122602bc4a4889f001a02c4030814b0039018602e8913006225440878921112e00544888061015e252444f800d01620dfc73d890701021bc469c88d901460e5417180f50e32436c6ae40af806225440878921112e017448985b701262522030c015112e00c44a8810f1242253c03080d901da252409080ae81b3005448880d919b103b644b803112a20174489810f1242252444f85770c52010c05880a3091a1edc1fe856b22b502c6046858680c300c44a8810f124216ac07680b080bb043c490803112a2005438e8111129204740468061129e048463e80a300ce0172090c08d0b6e20042bb8fc70ad6439c07f40678dde1f3c051869500cd0476490803112a2252403b80af0f9e19cc81b40af929200c44a885b7015d04460878897002a24440a6871d124201844a78f411269043e02888971292244c49a810f0b6e26142c380050209043e087803112a2244c44b8949038a003400e8101011a123407d8587129e175c3e482050211003600a800c821f0144731405f88b6017a086c46700bd042628f805e820f160c02f41058afe017a081c599096900762d7801c820316c400e40ff8b66007207dc4a7003903e6256801c81ef059400e40f5895e0072077c5c3003903ae0b0801c81d3154400e40e78aa60072052c07b01490086002802081cb179420e40e180f607fa06dc66b044501660e78452806f31c417c402b8062048a00ac02b006e005401e4037803a00dc01ec92f126a161c6a2403780562524018803712a100ae01580bb1242252401e901d003900f606d8949007a010c490803112a201648ad87b680b3016437780e10ce601b4018894912422544015854b01ca18b410640e59226225c44f89090f6d038601580bb007a010c6b180db8062254449089490a3a00ac05d848d092a007406d85870032244c44f8897104616dc4d7893481b7248401580bb092a00742468949006225444318e9d112e00642db891301270714594405980622544490802b0176016401ec2f10062254401580bb1292492c01e402b812600ac33980c9924200c44a880b1a06e2522049c7ff0fa216ac0c6843b21aa010a015c02b0fa216ac9308e8f00861b640c8892116fa3b141fe915b00be024c2b54037800a02c2019c0c9006625444a480db003a00dc49a8587125e34741fe85412086144c36c92530d3d036e4a8894901b602c6058805e81b716ac0428005006619845be83fd125e151c4a489350b0e355a064c62d12a2252402f80c91d86244a064c05f0dde25444a480c90e3a235c59240c9819200ca068cccd1269032633089388163147c90c8934806f2ebc0c585ab07fa10945be80428067254448880bb016219cc33a85ab0dde00cc38e887b0e26241c1ca8f2a806702c44a880bb0cf219dc14790731222252425d87f912260ba414c829b006e3c0481386110732072c01940b1851e41cc05d8951122202c480f89128163252438e88ed008603246de85ab0162189c2db805f11ae353a064c0051006017a05ac51d124102be2c3880081331a34377806c80b3010c2d5867523c100ae331827b00563a0c8f592db01ce0a3402c844502320ecc1d680ca80b30ed405a402b80b2000c06b8099015e474401584af0881026613d86db0be231c41c881671a5d0216319804280bb12343e485aa806b0cec4348a4105de26fc1978341068a0c7c18e86c503ee0f0405d902b2052052c132817702f61f3432180d10372021433b867909260f3a013c9a713ce22c44998f89072a032200ac031013219bc2a585610016017400a8027066a09dc82b821d006a07a480940998cde0014251917108263a7404c8ced20c501760028237084e06ac383904e80a7222c0e288de8063017402986310086000c31585ab006206b449040318c62010c31580310b5503662a4893481ab0c6c18c895281a7234c5bf88da819f24840fd88ea81930b941e289a6818b278449089a913cd030e3f5801c817b0ba428d805e80cf019c25940bb817627144418bad018902ee05e80c507620cbc1c6814b1f86000c4a780c30175031e2488042818b25d40018b7f129d030e001894f12d638ec00e902b029628fc6cc8a24817b000c4a780bb9a16267a047c66b082a023a05cc15f003902362a5801c806700cc04640b582ca0e3a04ec04d013902ce003928323a241c4015d1d104f600aa010cf930cde2c7c13b806b1f6e) (ReplayFast.packedGroup 6 0x1dc82380110026333c6e1807d0062010478a804b004901060018009000220fc2ce85b70b46052c0118077208e004c2d58011003e00c41c6839500161c1443886530086176401c803b12b226b4489403b808616ac0208ed30076042c4d688d2808325dc4a88a091bc100ee1e385cd19a500e647d88c5129100de06f8934805b16ac0188003008603246f488db021625dc6648958804b47fc01f8ceb02ae098a011c00900ee411c0098001003e0a0c6e1807d0062000c73686510e320ed41c1800700aa008c25080cb23f2064a011c0fd01b2009467e401380020024011883f0006007c018862923ea123489f8077005a0a0c34685eb0026009402c4013802607942ce85a30b6e052c16b91ff01ba0272016c043091a18b428c83bb00c21802011c001003e00c431491f5001203ec05f401d886a00b438380b880130044000801f0062000c49c8009227e47d4314848d0002007c011801d01a2252200ec04304ca00740fd8be9006e0ba46f08976806f3f3c4ac401d8002123400f802311f6333447b40098002007c00880310b56007400488db06321bac01b805b008500de47d890300760dac4754009803a000400f8939002200c40048043006e00ec01c897712b206644af403b800a024201cc001003e24e400e80310012010c01b85e50072378431981f7012208bc303851913de0ff421584c503ba02a201cc001003e00e4000801f0c6602441b589a68073378466981f7083e042201bca41137e0ba431980910a321a92011d05f01d6023407f809b023603d47d8401d9272000c4898011120e252400088d31d1a007c49a801d0e0e1c1406185490b7200844fd8870804316ac37580310006254417487f900863b545be8ed30b3a0f2480f832506460f9401d84f9039606f433e83ce803b000400f8003006224e482f8949002224d400e809b071e333c08d80210c6e241c4a48951000a19944908de302ae487428e84ce804324e482f8001003e026c1c686dd02363fdc20b902c803b052c6cc80ea80231bc41d8833904963792004c8c50b55000600e902b030600dc020801d0de20cbc815814b01d640a413280010042038433988b50b6e030413b815d125638c41d886390012005c02a802300223f8c1aa836300c6429c4548339047a0ae2010c01d2052099437883b1006e010c02086f71e4e1c4a004c01d1c620ec481482771fee00748158001205209940708673116a03ac020814b0b6e046c0604001803a40a413b827304ca40ac0ae832f12561bc471883b1008218e401b866f0142002403789bd000200e40358048803b01a400e866f0142015c380802100f605741c383850161008600e88390cde01a41da83b3074e01e4027905f004204540658d172399013e03c801d014220e403480570e0e19bc1da83b3008218e4001821b00ea032c02580f31192022c02784e680f3007441c8069074e3dda00ec069076a0ecc1d38031003a1c1c056905f1d1a02dc052818723fe055c1548079022a05b41c885090a1a0b3c2078e98814b00742db8037008601042ee8003002a052c07580a50b42278a05bc0ad003a01a41da83a71eee395407583a720be0ecc38683b5008218e401b80431caa01e4779808d01fe415402a8383132e0ac2056c069074e00741da83b3006e010431c8003002a00c405b80eb01de01e40c392ed02ae23240629055068501e603c92c4803b01a41d380410c72000c00a8031006e02b405b80eb003a040405c80e900fe0b3c25980d99eee47fa05bc0430bba029451389e3143e27e42038c1e815b01a41d38395006e010c02085dd00060054018828f06f2030c09180a51372289c42a896713c6287c1e182eb1bc212541e28d6303c206f433b87d6814b152405284950b3a32542dc896c814b32544af4069a0ca0364132827300d20a9415082a300d602b405b80a481833c1c41e89e0816f01040018015006e010c09180eb01de0b22056c0d904ca09cc03482a505420a8c03580370082000c00a86d7071a049c07540a582421c62035d065006e010c02086390006008403b806b1e4e1c62035c06b015a20e2035c0f1083501a606c80691f2604a41399065008218e403580a50836069405b8e54814b04ac185406b9f260284337827720ca20e40258389014a3fdc060800100ee01ac835412b9f2619bc13b827320ca00c4079812b02b2029480782e10e3201ac03b412b8062000c1c686d7066e1c6474a9277000a3be2094c66f04ee09cc83280eb071a20e40258337239a106c045406981b209940208003002a00dc021812701d60e3436e8068824f010c13281238bba39e424a895f100e278a090c037008601042ee88c701b1038601b804311da010206cc38f0716056407586d701b2038437b81830569038638a840d1ca903661c586d7071e056483280d90dee060206cc38f01b208ec0c182b681b300c41c586db0dae0e3c075815920ca00dc021804105ee328418180d90e321a5c2858d850b563fd4091888713dd03660a580310b6e038428487491fea16ac0918d3b13c5010602080ba81632c7c0008d2e811702e400e80e9059d01a67ec80fe806f083c1d28121006e084c04586f1065e40a445a8265016216ac8f4862700d2004485e40b18ce636f405d40718a6e01c2045c63102420e9400180bb002a083c31485ab0bc2048c4af92d913c5)) (q (ReplayFast.packedGroup 6 0x8ac82c830d01ee00ac6e480ef014500560078011246a01dc006800f000200c400a871d027a0e9c115905900da0c3420680f70d2e0b4a00ac001001e004400a802d12b10056007801116fe0092006c00d001e000c00a8011112d005600a800d0002003c00c888b116222e400d80bb003a020c2d588c5008622b431980bc803b02644568f01072a21d48c788c28037125466688c2803300440074015801a003c018801111a10036018801514820054007800d0762006400180010062279c4df88fb129221a450f808905d2152414d83c3247209940f082c703f20c7c1c9801d029606e400d4015803200040b98025004e00e400a88df11d600a447b401585d2269c00a8fb9008500e6000803113de008408880ae804f00640008173006200d4013851d005e4772013c1730002006401a802700ca33840ba8d98806b00c40b8402782e6006400080250d4619cc01388eb005f409c4d34027800605cc01884c7091a125405d801710e2338402183a300a500960018038801b006400180251226000c0b9800c804b00640008b7f11b610444ac401b8386123c2d14019801e000c47182ef001e000447180030062006449a802307cd00660e0810e802b00bc0889022801f25fc00088dd0006244401889a1132a147400780d512a60cfc21b836b01760bc433a906f05221a8a007c0311342265428e881b175a334c4bc40099bc2236a000c009000225fc00a8031017626544d0851d001e00c405d8995134218a40218d51003225e42038989011a016200cc495199a263200ac009000225fc01889a10176265428e800f001200044bf898d0e3a00c44d089951f4600544c480031bb2254c8418581011a20042db8066802b2854021400fa06616aa000c0190002000c00a80bb0062003c00d902b2052052c13287cd062216ac33a88d11f7605da00dc003002a009400d9078804b00c40cf401b8006005400080ed0062006c5bf895f004a12546668034804b000c17788250126052c2db80968037000c00a8b7f12b1003e05d800f20520994815814b07620004001801500ee009c1a080450f9a1b147bd86730c86130425e871902f6006a007c00f000600548178ed920f1003e00182ee8013003c331800900060054012804c801f003c4bf8031134226344ca804f8b024212007c031001e033410989a112fe07f44ca400f8cc6003c3318043009e25fc4bc8031132a268402b805507be16aa02ac05b00aa262202dc08d16fa01661fe856b0aee255a02bc04f000610fc4884055942a2632027c663001201360018761002a010c47881f71d060b8c02e8b7f12be384c4b640118022000400f404b83ae3fac60a404799f213840558536808b22dc4da882514150106481810911f500fe01f8910806700c40fd8032804300840218fb912050086010804511a1008601089c7148227bc4818173011209a402082610c66146429b8b191dbe0434787404193de0224023402180820082023c6330a3214dc5ce40219206010c02389a111c60082023c0c7120501160088d0b13410106493819e807f234c1bc8032807700ec49785871d5e021201dc92f11ae01cc2ac40118022197c0044039801a244a01bcfef11e900be0fe81f72046044c14e401b918616dc00d85d0805b22744b681031e6100a62dc8092804b035c2f280b320fa080a003c6f11f1e001a011c023129100764df86111481004601280030002007c004865d0052002c00880430c5a0072014c0310002009400185ab001600440218049007200a47698fb5019d00a67dc8950804b002c0414023816a2542010cfcf12ed00767dc89511226029c6694017806e26e2009c71d008d0046000801f00121bdc00890290762021a008c0010006034a005c0450dee00260008031003e0024009801101d6026c0058017004203ec07c850700fe007402691ff007e012c97691b90b22056a010c0eb020203fc3838e88802f03a407a80fe80230004004883f002601dc008801f0046123401086dd0db60cd43298659005e19cc132807d001e009401680171fee416c02684e8804b00040188009003e008c24680210db6196400786530ce6013c00880130712009403e869100ee1b7401786330052036c78a8415008100a648e883f006214dc28c85d70ba2166c5fe8c01077e156c4da40258062196413286530ce620fc1718dcf10ae139c01680e50c660ff428c855f0d462862010c00f0002007c011848d001220fc0098011004a0e341ca80290b5600c400188710ca6010c2ec8039009200ec769810b1bd20084469404991be23144894025804a000400f800900ee0a0c770883f0062052c2cf85b70e3219cc024804f948223ec80f89be8093052c6cc89b9000200c400f8003006d0096011848d0002002441f80130b56000c008801f0062388432c865724e60e2c1c880430bb219cc3828395029600e402280c9004a167a011c0230002002441f801f0b46052c1c783910db61954014c705001500966f4803b12b1008e0008009107e01dc00f80310b3a16dc82385a30296008c01285f10702194c33980170c6600a4302825700e2010627081930a7d00a604786070a320ff434f84c513dd005e33980170052000400f828300fa0994004883f002616ac0088031008600b404a811912560c5c76a86eb04d900960048001107e16742db85a30296) (q (ReplayFast.packedGroup 5 0x23489280050b29002e0008011001600c4007888b000e23dc00681e70aee260447d400f8022004c005800f11a1004e0068007084a004c0fb8fab237216ac83b80ba80270ba40068007053e334c040851307c1004600880131a1626340188001134200542468ccd132900560068007182e3482007c1bf0c2210444a8400d8062001c00080050c6e0034007898d00060062007c6ef000e00040028031001e005433780a10bbe005c05d85eb0d1a047c4cc82471f25005e00082810085005600680070002001401880431062004c05d900311f6010408288f3000e0234487906a801f001c0008005020e003a009c0010062000c01f400f801a000401880030086003c0088fb9007d00464698d0b11b9003e00880bb0012001c0008005006219bc00782611fd6075c2ca8d5116660ff402f80471849003e0038001000a003a008c0070002001400482db02ae003a006c001000e0014018863700060034391801112ce2dfc49a4011800e0034000800b000a041c007c0090b2a012a006c0090622055a004c007001200040028051001a02ec3148043001e007c82c92a91aa221941fe906a801f010c0018001000e0144002871d00121bbc018800f221200cc47b88fb0082041449c8bad11b616540719083025e2fc4046822920d5003e021811d001b004c00040098062001c00080050b2a001c00281e70c6d001e001803d000e3e0478c4007800604940088d0b131100060008003126a216c0048bad20f100060008003001e000468580070b02002438e80010062000c4a88023136620040da85b718fa241c1908d37072a1fb2004c0011a1600340038009002a000c0278934801b001c00a800d00120004001808d002e123405185b71002160400ccd0b1269005e0068007002a00240018001011a14743db83fd0ad615dc7508d0b122500560018001001f342c490400d8002342c0018921125e00ec2a289348013000c01889511a160002003c0010006342c4a44001800600040078011002a045c00b800f002a045c000801100620094003890311a200d40d089c6800f005401880070b5618b40b64007801214740039033017500260078015022e006a003c00d001e005408b8001002200940188e13206e19cc00e80430bca07f48b6887103ee086424680f50032082417480e7000e002200ec0030092231402d8036802b0054041800e802b000c000800f0022005400bc94911f6230c20889be802b003c0088feb006200540008003002e006c2c080251366008200dc00f0022000401889ef11d6279c01788b08033271c45689bf134e408c46f40158002003c0068015011a027c0ab813d074e) (ReplayFast.packedGroup 2 0x1a000c003800b00020014004400b801a001c78880008013459c3f780128007000c004800b0022269c003800f0062271c0028009137226fc665810911e5003e0058009001a001c008800f134d004e2ca9124802312ec000400b8002002c0068007001f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30991 : (runProg 6 (evenMask 217) (s30991,get4 s30991 0) p30991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h60 h61 h64 h74 h76 h84 h94 h107 h110 h112 h116 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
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
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s30991 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4332,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z887 u20 20),Z5765,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1723,Z7365,Z1723,Z1723⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨Z247,(R (R Z4714 u60 60) u124 124),Z247,Z247⟩,⟨Z1064,Z6074,Z1064,Z1064⟩,⟨(R u116 Z1860 116),Z7666,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u127 Z2853 127)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z5308 u60 60) u124 124),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u84 Z1219 84),Z6614,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u71 Z2010 71),(R u127 Z3244 127)⟩,⟨⟨Z680,(R Z5542 u107 107),Z680,Z680⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6936 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u12 Z2249 12),Z3608⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4446,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z915,(R (R (R Z5805 u60 60) u107 107) u124 124),Z915,Z915⟩,⟨Z1753,Z7464,Z1753,Z1753⟩,Z2655⟩,⟨⟨Z293,Z4975,Z293,Z293⟩,⟨Z1103,(R Z6310 u28 28),Z1103,Z1103⟩,⟨Z1900,(R Z7743 u28 28),Z1900,Z1900⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R (R Z5371 u60 60) u124 124),(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨(R u57 Z1248 57),Z6753,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2052,Z3317⟩,⟨⟨(R u71 Z736 71),(R (R Z5584 u60 60) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1580,(R Z7000 u28 28),Z1580,Z1580⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4542,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z5850 u60 60) u112 112) u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1788,(R Z7527 u28 28),Z1788,Z1788⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z328 71),(R Z5039 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),Z6386,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1931,Z7808,Z1931,Z1931⟩,(R u57 Z2939 57)⟩,⟨⟨(R u12 Z553 12),(R (R Z5395 u60 60) u124 124),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),Z6814,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,(R Z2082 u112 112),Z3380⟩,⟨⟨(R u12 Z771 12),(R (R Z5641 u60 60) u124 124),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z7205 u28 28),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,(R Z2425 u63 63),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4644 u60 60) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5994,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1827,(R Z7592 u28 28),Z1827,Z1827⟩,(R u126 Z2806 126)⟩,⟨⟨(R u7 Z344 7),Z5248,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1177,Z6518,Z1177,Z1177⟩,(R Z1971 u110 110),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z635,(R Z5466 u112 112),Z635,Z635⟩,⟨Z1385,Z6880,Z1385,Z1385⟩,(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),Z3491⟩,⟨⟨(R u1 Z817 1),(R (R Z5715 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,(R Z7254 u28 28),Z1659,Z1659⟩,(R u57 Z2518 57),Z4243⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4344 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z894 84),(R Z5771 u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1734,Z7419,Z1734,Z1734⟩,Z2613⟩,⟨⟨Z267,Z4933,Z267,Z267⟩,⟨Z1073,Z6178,Z1073,Z1073⟩,⟨(R u116 Z1864 116),Z7701,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u127 Z2859 127)⟩,⟨⟨(R u65 Z424 65),Z5330,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1223,Z6674,Z1223,Z1223⟩,(R u71 Z2018 71),(R u127 Z3254 127)⟩,⟨⟨Z705,(R (R Z5549 u60 60) u124 124),Z705,Z705⟩,⟨Z1490,(R Z6961 u28 28),Z1490,Z1490⟩,(R u12 Z2257 12),Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4463 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5821 u60 60) u112 112) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1757,Z7479,Z1757,Z1757⟩,(R u116 (R u84 Z2696 84) 116)⟩,⟨⟨Z298,Z4987,Z298,Z298⟩,⟨Z1112,Z6334,Z1112,Z1112⟩,⟨Z1908,(R Z7754 u28 28),Z1908,Z1908⟩,Z2908⟩,⟨⟨(R u74 Z491 74),Z5377,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u121 Z1268 121),Z6760,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2057,Z3326⟩,⟨⟨(R u71 Z745 71),(R Z5608 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1585,Z7033,Z1585,Z1585⟩,Z2336,Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4566,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1004 84),(R (R Z5864 u60 60) u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1803,Z7547,Z1803,Z1803⟩,Z2755⟩,⟨⟨(R u71 Z332 71),Z5044,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),Z6418,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R (R (R u12 (R Z572 u10 10) 12) u28 28) u140 140),(R (R (R Z5401 u60 60) u112 112) u124 124),(R (R (R u12 (R Z572 u10 10) 12) u28 28) u140 140),(R (R (R u12 (R Z572 u10 10) 12) u28 28) u140 140)⟩,⟨(R u74 Z1322 74),(R Z6841 u28 28),(R u74 Z1322 74),(R u74 Z1322 74)⟩,(R u57 Z2095 57),Z3386⟩,⟨⟨(R u12 Z777 12),(R Z5656 u112 112),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7222,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2459,Z4064⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R Z4665 u60 60) u112 112) u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1028,Z6010,Z1028,Z1028⟩,⟨Z1836,Z7608,Z1836,Z1836⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 Z364 71),(R (R Z5256 u60 60) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1197,(R Z6546 u28 28),Z1197,Z1197⟩,(R Z1975 u110 110),(R u57 Z3032 57)⟩,⟨⟨Z646,(R (R Z5486 u60 60) u124 124),Z646,Z646⟩,⟨Z1391,Z6905,Z1391,Z1391⟩,(R u74 Z2177 74),Z3501⟩,⟨⟨(R u65 Z847 65),(R (R Z5741 u60 60) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),Z7267,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2542 121),(R Z4286 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4379,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z902 84),(R (R Z5777 u60 60) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1741,(R Z7446 u28 28),Z1741,Z1741⟩,Z2633⟩,⟨⟨Z271,Z4947,Z271,Z271⟩,⟨Z1077,Z6214,Z1077,Z1077⟩,⟨Z1876,Z7719,Z1876,Z1876⟩,(R u127 Z2865 127)⟩,⟨⟨(R u65 Z431 65),(R (R Z5338 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1227 84),Z6716,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u71 Z2023 71),(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u7 Z714 7),(R (R Z5564 u60 60) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6978,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R (R (R Z2291 u76 76) u107 107) u112 112) u124 124),Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4486 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z948 84),(R (R Z5830 u60 60) u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1761,Z7497,Z1761,Z1761⟩,(R u116 (R u84 Z2705 84) 116)⟩,⟨⟨(R u71 Z319 71),(R (R Z5010 u60 60) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1123 u94 94),Z6354,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1919,(R Z7763 u28 28),Z1919,Z1919⟩,Z2914⟩,⟨⟨Z512,(R Z5384 u107 107),Z512,Z512⟩,⟨(R u121 Z1276 121),Z6788,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2069,Z3353⟩,⟨⟨(R u71 Z751 71),Z5613,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1592 127),Z7191,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R (R Z2345 u110 110) u125 125),Z3750⟩⟩,⟨⟨⟨Z88,(R (R Z4584 u60 60) u124 124),Z88,Z88⟩,⟨(R u84 Z1008 84),Z5962,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1816 u107 107),(R Z7568 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2764⟩,⟨⟨(R u7 Z336 7),(R (R Z5054 u60 60) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),Z6446,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z1954,(R u121 Z2953 121)⟩,⟨⟨Z618,(R (R Z5415 u60 60) u124 124),Z618,Z618⟩,⟨Z1358,(R Z6847 u28 28),Z1358,Z1358⟩,(R u121 Z2126 121),Z3441⟩,⟨⟨Z798,(R (R (R Z5678 u60 60) u107 107) u124 124),Z798,Z798⟩,⟨Z1649,Z7234,Z1649,Z1649⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z4114 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4679,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1050,Z6034,Z1050,Z1050⟩,⟨Z1849,(R Z7633 u28 28),Z1849,Z1849⟩,Z2821⟩,⟨⟨(R u71 Z368 71),Z5272,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1206,(R Z6566 u28 28),Z1206,Z1206⟩,(R u7 Z1986 7),(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z651,(R (R Z5497 u60 60) u124 124),Z651,Z651⟩,⟨(R u84 Z1422 84),Z6910,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2198,Z3519⟩,⟨⟨(R u65 Z854 65),(R (R Z5754 u107 107) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z7283,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2550 121),Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4415 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z906 84),(R (R Z5786 u60 60) u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1749,(R Z7452 u28 28),Z1749,Z1749⟩,(R u116 Z2645 116)⟩,⟨⟨Z289,Z4953,Z289,Z289⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6294,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1894,(R Z7736 u28 28),Z1894,Z1894⟩,Z2874⟩,⟨⟨(R u74 Z483 74),Z5360,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u57 Z1239 57),Z6726,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2041,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u7 Z722 7),Z5574,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1556,(R Z6993 u28 28),Z1556,Z1556⟩,Z2295,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4507 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R (R (R Z5841 u60 60) u112 112) u124 124),Z969,Z969⟩,⟨Z1768,Z7518,Z1768,Z1768⟩,Z2719⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5027 u60 60) u107 107) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1128 u94 94),Z6370,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1923,Z7788,Z1923,Z1923⟩,(R u116 Z2921 116)⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5391,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1282,(R Z6796 u28 28),Z1282,Z1282⟩,(R Z2078 u112 112),Z3373⟩,⟨⟨Z761,(R (R (R Z5623 u60 60) u107 107) u124 124),Z761,Z761⟩,⟨(R u127 Z1598 127),Z7198,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2402,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4615 u60 60) u107 107) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5978,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1820,(R Z7588 u28 28),Z1820,Z1820⟩,(R Z2770 u125 125)⟩,⟨⟨(R u7 Z340 7),Z5216,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R Z6494 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z1962,(R u121 Z2961 121)⟩,⟨⟨Z628,(R (R Z5441 u60 60) u124 124),Z628,Z628⟩,⟨Z1373,Z6859,Z1373,Z1373⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3449⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z5700 u60 60) u124 124),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R Z1654 u94 94),(R Z7249 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2507,Z4211⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4702 u60 60) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1056,Z6058,Z1056,Z1056⟩,⟨Z1855,(R Z7648 u28 28),Z1855,Z1855⟩,Z2829⟩,⟨⟨Z387,(R (R Z5290 u60 60) u124 124),Z387,Z387⟩,⟨Z1210,Z6586,Z1210,Z1210⟩,(R u7 Z1993 7),(R u126 Z3204 126)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5519 u60 60) u124 124),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1447,Z6919,Z1447,Z1447⟩,Z2243,Z3546⟩,⟨⟨Z881,(R (R (R Z5759 u60 60) u107 107) u124 124),Z881,Z881⟩,⟨(R u65 Z1704 65),(R Z7310 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2570,(R (R Z4305 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4336 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z890 u20 20),(R (R Z5766 u60 60) u124 124),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1724,(R Z7401 u28 28),Z1724,Z1724⟩,(R u116 Z2598 116)⟩,⟨⟨Z263,(R (R Z4716 u60 60) u124 124),Z263,Z263⟩,⟨Z1067,Z6082,Z1067,Z1067⟩,⟨(R u116 Z1861 116),Z7678,(R u116 Z1861 116),(R u116 Z1861 116)⟩,Z2854⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z5310 u60 60) u124 124),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u84 Z1220 84),Z6634,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u71 Z2012 71),(R u127 Z3245 127)⟩,⟨⟨(R u74 Z683 74),(R Z5544 u112 112),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1484,Z6942,Z1484,Z1484⟩,(R u12 Z2251 12),Z3609⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4447,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R (R (R Z5809 u60 60) u107 107) u124 124),Z917,Z917⟩,⟨Z1754,Z7469,Z1754,Z1754⟩,Z2659⟩,⟨⟨Z294,(R (R Z4977 u60 60) u124 124),Z294,Z294⟩,⟨Z1105,Z6322,Z1105,Z1105⟩,⟨Z1902,(R Z7744 u28 28),Z1902,Z1902⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z5373 u107 107),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u57 Z1250 57),(R Z6754 u28 28),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2053,Z3318⟩,⟨⟨(R u71 Z739 71),Z5588,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1581,Z7012,Z1581,Z1581⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4543,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1001 84),(R (R Z5855 u60 60) u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1790,(R Z7530 u28 28),Z1790,Z1790⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5040 u60 60) u112 112) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),Z6398,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1937,Z7823,Z1937,Z1937⟩,(R u57 Z2945 57)⟩,⟨⟨(R u12 Z555 12),(R Z5397 u112 112),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z6818,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,Z2083,Z3382⟩,⟨⟨Z772,(R (R Z5645 u60 60) u124 124),Z772,Z772⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7210,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u127 Z2441 127),(R Z3939 u107 107)⟩⟩,⟨⟨⟨Z141,(R Z4651 u112 112),Z141,Z141⟩,⟨(R u84 Z1017 84),Z5998,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1829,(R Z7593 u28 28),Z1829,Z1829⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 Z361 71),(R Z5249 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R Z6534 u28 28),Z1182,Z1182⟩,(R Z1972 u110 110),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z638,Z5470,Z638,Z638⟩,⟨Z1388,Z6901,Z1388,Z1388⟩,Z2164,Z3495⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5723 u60 60) u107 107) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),(R Z7256 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2535 121),(R (R Z4246 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4362 u60 60) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,(R (R (R Z5772 u60 60) u112 112) u124 124),Z897,Z897⟩,⟨Z1735,Z7430,Z1735,Z1735⟩,Z2626⟩,⟨⟨Z268,(R (R Z4935 u60 60) u124 124),Z268,Z268⟩,⟨Z1074,Z6182,Z1074,Z1074⟩,⟨Z1866,Z7705,Z1866,Z1866⟩,(R u127 Z2860 127)⟩,⟨⟨(R u65 Z427 65),(R Z5333 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1224,Z6690,Z1224,Z1224⟩,(R u71 Z2019 71),(R u127 Z3255 127)⟩,⟨⟨(R u7 Z707 7),(R Z5551 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6967,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u12 Z2260 12),Z3632⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4464 u60 60) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z944 84),Z5823,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1758,Z7482,Z1758,Z1758⟩,(R u116 (R u84 Z2699 84) 116)⟩,⟨⟨(R u7 Z316 7),Z4988,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,Z6338,Z1114,Z1114⟩,⟨Z1909,(R Z7755 u28 28),Z1909,Z1909⟩,(R u116 Z2909 116)⟩,⟨⟨(R (R u74 Z492 74) u76 76),Z5378,(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨(R u121 Z1270 121),Z6764,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2059,Z3328⟩,⟨⟨(R u71 Z746 71),(R Z5610 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1586 127),(R Z7178 u28 28),(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2339,Z3692⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4574,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5866 u60 60) u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1813 u107 107),Z7548,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2757⟩,⟨⟨(R u71 Z333 71),(R (R Z5045 u60 60) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),Z6430,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),(R u121 Z2949 121)⟩,⟨⟨Z599,(R (R Z5406 u60 60) u124 124),Z599,Z599⟩,⟨(R u74 Z1328 74),(R Z6843 u28 28),(R u74 Z1328 74),(R u74 Z1328 74)⟩,(R u121 Z2115 121),Z3388⟩,⟨⟨Z778,(R (R Z5661 u60 60) u124 124),Z778,Z778⟩,⟨Z1638,Z7223,Z1638,Z1638⟩,Z2461,(R Z4094 u112 112)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z4666 u60 60) u112 112) u124 124),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1032,Z6014,Z1032,Z1032⟩,⟨Z1846,Z7613,Z1846,Z1846⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z365 71),(R (R Z5266 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1202,(R Z6550 u28 28),Z1202,Z1202⟩,(R Z1976 u110 110),(R u57 Z3033 57)⟩,⟨⟨Z647,(R Z5490 u112 112),Z647,Z647⟩,⟨Z1392,Z6906,Z1392,Z1392⟩,(R Z2183 u110 110),Z3505⟩,⟨⟨(R u65 Z849 65),(R (R Z5745 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z7273,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2544 121),(R Z4287 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4399,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),(R (R Z5781 u60 60) u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1743,(R Z7448 u28 28),Z1743,Z1743⟩,(R u116 Z2640 116)⟩,⟨⟨Z286,Z4948,Z286,Z286⟩,⟨Z1079,Z6218,Z1079,Z1079⟩,⟨Z1877,Z7723,Z1877,Z1877⟩,(R u127 Z2866 127)⟩,⟨⟨(R u74 Z472 74),(R (R Z5350 u60 60) u124 124),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1228,Z6717,Z1228,Z1228⟩,Z2030,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u7 Z716 7),(R Z5568 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1499 u125 125),(R Z6982 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R (R Z2292 u76 76) u107 107) u124 124),Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4494,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z950 84),(R (R Z5833 u60 60) u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1762,(R Z7502 u28 28),Z1762,Z1762⟩,(R u116 (R u84 Z2708 84) 116)⟩,⟨⟨(R u71 Z320 71),Z5015,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1124 u94 94),Z6358,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1920,(R Z7765 u28 28),Z1920,Z1920⟩,(R u116 Z2916 116)⟩,⟨⟨Z519,(R Z5386 u107 107),Z519,Z519⟩,⟨(R u121 Z1277 121),Z6789,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2072,Z3357⟩,⟨⟨Z754,Z5614,Z754,Z754⟩,⟨(R u127 Z1594 127),(R Z7192 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R (R Z2346 u110 110) u125 125),Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4594 u107 107) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5966,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1817 u107 107),Z7570,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R Z2766 u125 125)⟩,⟨⟨(R u7 Z337 7),(R (R Z5206 u60 60) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z6450,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z1956,(R u121 Z2955 121)⟩,⟨⟨Z620,(R (R Z5429 u60 60) u124 124),Z620,Z620⟩,⟨(R (R Z1363 u28 28) u155 155),Z6852,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R u121 Z2128 121),Z3443⟩,⟨⟨(R Z805 u76 76),(R (R Z5685 u60 60) u124 124),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1651,(R Z7238 u28 28),Z1651,Z1651⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z4115 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4683,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,Z6042,Z1051,Z1051⟩,⟨(R u116 Z1850 116),Z7639,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2825⟩,⟨⟨(R u71 Z369 71),Z5273,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1207 u20 20),Z6570,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u7 Z1987 7),(R u121 Z3059 121)⟩,⟨⟨Z652,(R (R Z5501 u60 60) u124 124),Z652,Z652⟩,⟨(R u84 Z1425 84),Z6911,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2207,Z3521⟩,⟨⟨(R u65 Z856 65),(R Z5756 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),Z7286,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2551 121),Z4299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4416 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,(R (R (R Z5794 u60 60) u107 107) u124 124),Z908,Z908⟩,⟨Z1750,Z7456,Z1750,Z1750⟩,(R u116 Z2646 116)⟩,⟨⟨Z290,Z4962,Z290,Z290⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6298,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1897,(R Z7737 u28 28),Z1897,Z1897⟩,Z2878⟩,⟨⟨(R u74 Z484 74),(R (R Z5361 u60 60) u124 124),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u57 Z1242 57),Z6727,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2042,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u7 Z723 7),(R (R Z5575 u60 60) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1565,(R Z6995 u28 28),Z1565,Z1565⟩,Z2310,Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4508 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z997 84),(R Z5843 u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1773,(R Z7522 u28 28),Z1773,Z1773⟩,Z2735⟩,⟨⟨(R u71 Z325 71),(R (R Z5034 u60 60) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,Z6374,Z1129,Z1129⟩,⟨Z1924,Z7791,Z1924,Z1924⟩,(R u116 Z2923 116)⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5392,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1288,Z6802,Z1288,Z1288⟩,Z2079,Z3375⟩,⟨⟨(R u12 Z764 12),(R (R Z5630 u60 60) u124 124),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1600,Z7199,Z1600,Z1600⟩,Z2408,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4616 u60 60) u107 107) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1013 84),Z5982,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1822,(R Z7589 u28 28),Z1822,Z1822⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 Z341 7),(R (R Z5220 u60 60) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),Z6502,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z1963,(R u121 Z2962 121)⟩,⟨⟨Z629,(R (R Z5452 u60 60) u124 124),Z629,Z629⟩,⟨Z1378,Z6864,Z1378,Z1378⟩,(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),Z3469⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5703 u60 60) u124 124),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1655 u94 94),(R Z7250 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u57 Z2509 57),(R Z4227 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4703 u60 60) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1058,(R Z6062 u28 28),Z1058,Z1058⟩,⟨(R u116 Z1856 116),Z7656,(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2831⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5296 u60 60) u112 112) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1212,Z6598,Z1212,Z1212⟩,(R u7 Z1995 7),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),Z5522,(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1461,Z6920,Z1461,Z1461⟩,Z2244,Z3547⟩,⟨⟨Z882,(R Z5761 u112 112),Z882,Z882⟩,⟨Z1706,(R Z7322 u28 28),Z1706,Z1706⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z4306 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4340,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z891 84),(R Z5769 u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1726,Z7407,Z1726,Z1726⟩,(R u116 Z2602 116)⟩,⟨⟨Z265,(R (R Z4722 u60 60) u124 124),Z265,Z265⟩,⟨Z1070,Z6086,Z1070,Z1070⟩,⟨Z1862,(R Z7693 u28 28),Z1862,Z1862⟩,Z2855⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z5323,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u84 Z1221 84),Z6638,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u71 Z2013 71),(R u127 Z3246 127)⟩,⟨⟨(R u74 Z689 74),Z5546,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1485,(R Z6949 u28 28),Z1485,Z1485⟩,Z2253,Z3610⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4454,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,(R (R (R Z5812 u60 60) u107 107) u124 124),Z935,Z935⟩,⟨Z1755,Z7470,Z1755,Z1755⟩,Z2665⟩,⟨⟨Z295,(R Z4982 u107 107),Z295,Z295⟩,⟨Z1106,Z6326,Z1106,Z1106⟩,⟨Z1903,(R Z7749 u28 28),Z1903,Z1903⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R (R u74 Z489 74) u76 76),Z5374,(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R u57 Z1251 57),Z6757,(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2054,Z3319⟩,⟨⟨(R u71 Z740 71),(R (R Z5596 u60 60) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1582,Z7018,Z1582,Z1582⟩,Z2332,Z3689⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4546 u60 60) u124 124),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z1002 84),(R (R Z5858 u60 60) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1792,Z7535,Z1792,Z1792⟩,(R (R Z2745 u61 61) u181 181)⟩,⟨⟨(R u71 Z330 71),Z5042,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z6410 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7829,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u12 Z564 12),(R Z5399 u112 112),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),Z6835,(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,(R u57 Z2086 57),Z3384⟩,⟨⟨Z774,(R (R Z5648 u60 60) u124 124),Z774,Z774⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z7211,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u127 Z2443 127),(R (R Z3966 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4659 u112 112),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1023,Z6002,Z1023,Z1023⟩,⟨Z1831,(R Z7594 u28 28),Z1831,Z1831⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z362 71),Z5250,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1184,(R Z6538 u28 28),Z1184,Z1184⟩,Z1973,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z641,(R (R Z5471 u60 60) u124 124),Z641,Z641⟩,⟨Z1389,Z6902,Z1389,Z1389⟩,(R u74 Z2166 74),Z3498⟩,⟨⟨(R u65 Z843 65),(R (R Z5730 u60 60) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),Z7260,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2538 121),(R (R Z4248 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4363 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z899,Z5774,Z899,Z899⟩,⟨Z1739,Z7440,Z1739,Z1739⟩,Z2629⟩,⟨⟨Z269,Z4942,Z269,Z269⟩,⟨Z1075,Z6190,Z1075,Z1075⟩,⟨Z1871,Z7708,Z1871,Z1871⟩,(R u127 Z2862 127)⟩,⟨⟨(R u65 Z428 65),Z5334,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1225 84),Z6698,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u71 Z2021 71),(R u127 Z3256 127)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5557 u60 60) u107 107) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6972 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R (R Z2289 u107 107) u112 112) u124 124),Z3633⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4472,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z945 84),Z5825,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1759,Z7485,Z1759,Z1759⟩,(R u116 (R u84 Z2702 84) 116)⟩,⟨⟨(R u7 Z317 7),(R (R Z4989 u60 60) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1118,Z6346,Z1118,Z1118⟩,⟨Z1911,(R Z7759 u28 28),Z1911,Z1911⟩,(R u116 Z2910 116)⟩,⟨⟨Z493,Z5379,Z493,Z493⟩,⟨(R u121 Z1271 121),(R Z6783 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2062,Z3351⟩,⟨⟨(R u71 Z748 71),Z5611,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1588 127),Z7188,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R (R Z2342 u110 110) u125 125),Z3694⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4582 u60 60) u124 124),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5869 u60 60) u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1814,Z7557,Z1814,Z1814⟩,Z2758⟩,⟨⟨Z334,(R (R Z5049 u60 60) u124 124),Z334,Z334⟩,⟨(R u7 Z1149 7),Z6434,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z1951,(R u121 Z2951 121)⟩,⟨⟨Z609,(R (R Z5410 u60 60) u124 124),Z609,Z609⟩,⟨(R Z1336 u94 94),(R Z6844 u28 28),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u121 Z2117 121),Z3390⟩,⟨⟨Z782,Z5668,Z782,Z782⟩,⟨Z1640,Z7227,Z1640,Z1640⟩,Z2463,Z4098⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4667 u60 60) u112 112) u124 124),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1044,Z6018,Z1044,Z1044⟩,⟨(R u116 Z1847 116),Z7614,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z366 71),(R Z5268 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1203 u20 20),(R Z6554 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u7 Z1981 7),(R u57 Z3034 57)⟩,⟨⟨Z649,(R (R (R Z5492 u60 60) u112 112) u124 124),Z649,Z649⟩,⟨Z1393,(R Z6907 u28 28),Z1393,Z1393⟩,Z2194,Z3506⟩,⟨⟨(R u65 Z851 65),(R (R Z5748 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),Z7274,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2547 121),Z4291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4408,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),Z5783,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1744,(R Z7449 u28 28),Z1744,Z1744⟩,(R u116 Z2642 116)⟩,⟨⟨Z287,Z4949,Z287,Z287⟩,⟨Z1082,Z6222,Z1082,Z1082⟩,⟨Z1879,Z7727,Z1879,Z1879⟩,(R u127 Z2868 127)⟩,⟨⟨(R u74 Z473 74),Z5352,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1232,Z6719,Z1232,Z1232⟩,Z2036,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5570 u60 60) u112 112) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,Z6987,Z1553,Z1553⟩,(R (R (R (R Z2293 u76 76) u107 107) u112 112) u124 124),Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4505 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z952 84),(R (R Z5835 u60 60) u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1763,Z7508,Z1763,Z1763⟩,(R u116 (R u84 Z2711 84) 116)⟩,⟨⟨(R u71 Z321 71),Z5017,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1126 u94 94),(R Z6362 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1921,Z7778,Z1921,Z1921⟩,(R u116 Z2917 116)⟩,⟨⟨Z531,(R (R (R Z5388 u60 60) u107 107) u124 124),Z531,Z531⟩,⟨(R u121 Z1279 121),Z6794,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2075,Z3359⟩,⟨⟨Z758,(R (R Z5615 u60 60) u124 124),Z758,Z758⟩,⟨(R u127 Z1595 127),Z7195,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R Z2347 u125 125),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4613 u60 60) u107 107) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1010 84),Z5970,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1818,(R Z7578 u28 28),Z1818,Z1818⟩,(R Z2767 u125 125)⟩,⟨⟨(R u7 Z338 7),Z5209,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R Z6454 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z1957,(R u121 Z2956 121)⟩,⟨⟨Z621,Z5433,Z621,Z621⟩,⟨(R (R Z1364 u28 28) u155 155),Z6856,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R Z2131 u107 107),Z3445⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R (R Z5691 u60 60) u112 112) u124 124),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1652,Z7243,Z1652,Z1652⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z4116 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4686 u60 60) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1053,Z6046,Z1053,Z1053⟩,⟨(R u116 Z1852 116),(R Z7646 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2826⟩,⟨⟨(R u71 Z370 71),(R (R Z5275 u60 60) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1208 u20 20),Z6574,(R Z1208 u20 20),(R Z1208 u20 20)⟩,(R u7 Z1990 7),(R u126 Z3200 126)⟩,⟨⟨Z654,(R (R Z5504 u60 60) u124 124),Z654,Z654⟩,⟨(R u84 Z1431 84),Z6912,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2212 u171 171),Z3524⟩,⟨⟨Z859,(R Z5757 u107 107),Z859,Z859⟩,⟨(R u65 Z1701 65),Z7289,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2556,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4427,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,(R (R Z5798 u107 107) u112 112),Z909,Z909⟩,⟨Z1751,Z7457,Z1751,Z1751⟩,(R u116 Z2647 116)⟩,⟨⟨Z291,(R (R Z4964 u60 60) u124 124),Z291,Z291⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6302,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1898,(R Z7741 u28 28),Z1898,Z1898⟩,Z2888⟩,⟨⟨(R u74 Z485 74),(R Z5366 u112 112),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u57 Z1244 57),Z6748,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2044,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u7 Z725 7),(R (R Z5579 u60 60) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1574,(R Z6996 u28 28),Z1574,Z1574⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4531,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z998 84),(R (R (R Z5845 u60 60) u112 112) u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1782,(R Z7524 u28 28),Z1782,Z1782⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z326 71),(R Z5037 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),Z6378,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1925,Z7798,Z1925,Z1925⟩,Z2924⟩,⟨⟨(R Z545 u107 107),Z5393,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R (R Z1309 u10 10) u28 28) u30 30) u154 154),(R Z6808 u28 28),(R (R (R (R Z1309 u10 10) u28 28) u30 30) u154 154),(R (R (R (R Z1309 u10 10) u28 28) u30 30) u154 154)⟩,(R Z2080 u112 112),Z3376⟩,⟨⟨Z768,(R Z5634 u112 112),Z768,Z768⟩,⟨Z1606,Z7203,Z1606,Z1606⟩,Z2412,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4642 u60 60) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5986,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1823,(R Z7590 u28 28),Z1823,Z1823⟩,(R u126 Z2800 126)⟩,⟨⟨(R u7 Z342 7),(R (R Z5233 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),Z6506,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z1966,(R u121 Z2963 121)⟩,⟨⟨Z631,Z5458,Z631,Z631⟩,⟨Z1379,Z6865,Z1379,Z1379⟩,(R (R (R Z2160 u10 10) u58 58) u170 170),Z3472⟩,⟨⟨Z811,(R (R Z5705 u60 60) u124 124),Z811,Z811⟩,⟨(R Z1656 u94 94),(R Z7252 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u57 Z2512 57),Z4231⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4704 u60 60) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1060,Z6066,Z1060,Z1060⟩,⟨(R u116 Z1858 116),Z7660,(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2832⟩,⟨⟨(R u1 Z401 1),(R (R Z5301 u60 60) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1213 84),Z6602,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u7 Z1996 7),(R u127 Z3242 127)⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R Z5530 u60 60) u124 124),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6922 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u12 Z2246 12),Z3550⟩,⟨⟨(R Z885 u20 20),Z5763,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1712,Z7348,Z1712,Z1712⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z4307 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4342 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z892 84),(R Z5770 u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1729,(R Z7413 u28 28),Z1729,Z1729⟩,Z2611⟩,⟨⟨Z266,(R (R Z4724 u60 60) u124 124),Z266,Z266⟩,⟨Z1072,Z6174,Z1072,Z1072⟩,⟨(R u116 Z1863 116),(R Z7696 u28 28),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u127 Z2856 127)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z5325 u60 60) u124 124),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1222,Z6658,Z1222,Z1222⟩,(R u71 Z2016 71),(R u127 Z3247 127)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5548,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1487,Z6955,Z1487,Z1487⟩,(R u12 Z2255 12),Z3611⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4462 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5814 u60 60) u107 107) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1756,Z7475,Z1756,Z1756⟩,(R u116 Z2695 116)⟩,⟨⟨Z296,Z4986,Z296,Z296⟩,⟨Z1108,Z6330,Z1108,Z1108⟩,⟨Z1905,(R Z7750 u28 28),Z1905,Z1905⟩,(R u116 Z2905 116)⟩,⟨⟨(R (R u74 Z490 74) u76 76),Z5376,(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R u121 Z1265 121),Z6759,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2055,Z3321⟩,⟨⟨(R u71 Z742 71),(R (R Z5606 u60 60) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1583 127),Z7027,(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2334,Z3690⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4548 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5860 u60 60) u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1797,Z7542,Z1797,Z1797⟩,Z2749⟩,⟨⟨(R u71 Z331 71),Z5043,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),Z6414,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),(R u57 Z2947 57)⟩,⟨⟨(R (R (R u12 (R Z569 u10 10) 12) u28 28) u140 140),(R Z5400 u112 112),(R (R (R u12 (R Z569 u10 10) 12) u28 28) u140 140),(R (R (R u12 (R Z569 u10 10) 12) u28 28) u140 140)⟩,⟨(R u74 Z1317 74),(R Z6840 u28 28),(R u74 Z1317 74),(R u74 Z1317 74)⟩,(R u57 Z2089 57),Z3385⟩,⟨⟨(R u12 Z775 12),(R (R Z5650 u60 60) u124 124),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z7217 u28 28),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R (R Z2449 u107 107) u112 112),(R (R Z3967 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4662 u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1025,Z6006,Z1025,Z1025⟩,⟨Z1833,(R Z7596 u28 28),Z1833,Z1833⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 Z363 71),(R Z5251 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1191,(R Z6542 u28 28),Z1191,Z1191⟩,(R Z1974 u110 110),Z3018⟩,⟨⟨Z644,(R (R (R Z5479 u60 60) u107 107) u124 124),Z644,Z644⟩,⟨Z1390,Z6903,Z1390,Z1390⟩,(R u74 Z2171 74),Z3500⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5736 u60 60) u112 112) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),Z7266,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2541 121),Z4271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4364 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z901 84),Z5776,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1740,(R Z7445 u28 28),Z1740,Z1740⟩,Z2632⟩,⟨⟨Z270,Z4946,Z270,Z270⟩,⟨Z1076,(R Z6194 u28 28),Z1076,Z1076⟩,⟨Z1873,Z7714,Z1873,Z1873⟩,Z2863⟩,⟨⟨(R u65 Z430 65),Z5336,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1226 84),Z6706,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u71 Z2022 71),(R u127 Z3257 127)⟩,⟨⟨(R u7 Z713 7),Z5562,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6976,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R (R Z2290 u76 76) u107 107) u112 112),Z3635⟩⟩,⟨⟨⟨Z35,(R Z4478 u107 107),Z35,Z35⟩,⟨(R u84 Z947 84),(R (R Z5826 u60 60) u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1760,(R Z7491 u28 28),Z1760,Z1760⟩,(R u116 Z2704 116)⟩,⟨⟨(R u71 Z318 71),(R (R Z5000 u60 60) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1121,Z6350,Z1121,Z1121⟩,⟨Z1914,(R Z7760 u28 28),Z1914,Z1914⟩,Z2913⟩,⟨⟨(R u12 Z503 12),(R (R Z5380 u60 60) u124 124),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u121 Z1274 121),Z6786,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2068,Z3352⟩,⟨⟨(R u71 Z749 71),Z5612,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1589 127),Z7189,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R (R Z2344 u110 110) u125 125),Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4583 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1007 84),Z5954,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1815 u107 107),Z7563,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2761⟩,⟨⟨(R u7 Z335 7),(R (R Z5052 u60 60) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),Z6438,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z1953,(R u121 Z2952 121)⟩,⟨⟨Z615,(R (R Z5413 u60 60) u124 124),Z615,Z615⟩,⟨Z1341,(R Z6845 u28 28),Z1341,Z1341⟩,(R u121 Z2119 121),Z3422⟩,⟨⟨Z787,(R (R Z5670 u60 60) u124 124),Z787,Z787⟩,⟨Z1642,(R Z7228 u28 28),Z1642,Z1642⟩,Z2472,Z4106⟩⟩,⟨⟨⟨Z194,(R (R (R Z4668 u60 60) u112 112) u124 124),Z194,Z194⟩,⟨Z1046,Z6026,Z1046,Z1046⟩,⟨Z1848,Z7623,Z1848,Z1848⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z367 71),(R Z5270 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1205 u20 20),(R Z6558 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u7 Z1984 7),(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z650,Z5494,Z650,Z650⟩,⟨Z1421,Z6909,Z1421,Z1421⟩,Z2196,Z3517⟩,⟨⟨(R u65 Z853 65),(R (R Z5750 u60 60) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),Z7278,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2548 121),Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4414 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),(R (R Z5784 u60 60) u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1746,(R Z7450 u28 28),Z1746,Z1746⟩,(R u116 Z2644 116)⟩,⟨⟨Z288,(R (R Z4950 u60 60) u124 124),Z288,Z288⟩,⟨Z1088,Z6230,Z1088,Z1088⟩,⟨Z1893,Z7729,Z1893,Z1893⟩,(R u127 Z2869 127)⟩,⟨⟨(R u74 Z476 74),(R Z5356 u112 112),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1235,Z6720,Z1235,Z1235⟩,Z2038,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u7 Z720 7),Z5572,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1554,Z6988,Z1554,Z1554⟩,(R (R (R Z2294 u76 76) u112 112) u124 124),Z3645⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4506 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,(R Z5839 u112 112),Z958,Z958⟩,⟨Z1764,(R Z7512 u28 28),Z1764,Z1764⟩,(R (R u116 Z2713 116) u124 124)⟩,⟨⟨(R u71 Z322 71),(R (R Z5019 u60 60) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1127 u94 94),Z6366,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1922,Z7787,Z1922,Z1922⟩,Z2920⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5390 u112 112),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u121 Z1280 121),Z6795,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2077 u112 112),Z3372⟩,⟨⟨(R u12 Z759 12),(R Z5617 u107 107),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u127 Z1597 127),Z7197,(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2401,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4614 u60 60) u107 107) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5974,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1819,Z7584,Z1819,Z1819⟩,(R Z2769 u125 125)⟩,⟨⟨(R u7 Z339 7),Z5212,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),Z6478,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z1960,(R u121 Z2957 121)⟩,⟨⟨Z623,(R Z5436 u112 112),Z623,Z623⟩,⟨Z1372,Z6858,Z1372,Z1372⟩,Z2136,Z3446⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z5696 u60 60) u124 124),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R Z1653 u94 94),Z7244,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z4191⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4688 u60 60) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,Z6050,Z1054,Z1054⟩,⟨(R u116 Z1854 116),(R Z7647 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2828⟩,⟨⟨Z386,(R (R (R Z5283 u60 60) u107 107) u124 124),Z386,Z386⟩,⟨(R u84 Z1209 84),Z6578,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u7 Z1992 7),(R u126 Z3201 126)⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R Z5506 u60 60) u124 124),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1443 u76 76) u124 124),Z6913,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,Z2242,Z3545⟩,⟨⟨Z864,(R Z5758 u107 107),Z864,Z864⟩,⟨(R u65 Z1703 65),Z7304,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2560,Z4303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4442 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z910,(R (R (R (R Z5800 u60 60) u107 107) u112 112) u124 124),Z910,Z910⟩,⟨Z1752,Z7458,Z1752,Z1752⟩,(R u116 Z2649 116)⟩,⟨⟨Z292,Z4973,Z292,Z292⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6306,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1899,(R Z7742 u28 28),Z1899,Z1899⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u74 Z486 74),Z5370,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u57 Z1245 57),Z6749,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2047,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z733 71),(R (R Z5582 u60 60) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1579 u63 63),(R Z6997 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3663⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4539,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z999 84),(R (R (R Z5848 u60 60) u112 112) u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1787,(R Z7525 u28 28),Z1787,Z1787⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z327 71),(R Z5038 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),Z6382,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1928,Z7799,Z1928,Z1928⟩,Z2928⟩,⟨⟨(R u12 Z551 12),Z5394,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6811,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2081 u112 112),Z3378⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5636 u60 60) u112 112) u124 124),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1614,Z7204,Z1614,Z1614⟩,Z2423,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4643 u60 60) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5990 u28 28),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1825,(R Z7591 u28 28),Z1825,Z1825⟩,(R u126 Z2803 126)⟩,⟨⟨(R u7 Z343 7),(R (R Z5245 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),Z6514,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z1969,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z632,(R (R Z5462 u60 60) u124 124),Z632,Z632⟩,⟨Z1384,Z6874,Z1384,Z1384⟩,(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),Z3489⟩,⟨⟨(R u1 Z814 1),(R Z5710 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1658 u94 94),(R Z7253 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u57 Z2515 57),Z4239⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4711,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1062,Z6070,Z1062,Z1062⟩,⟨Z1859,Z7663,Z1859,Z1859⟩,(R Z2849 u63 63)⟩,⟨⟨(R u1 Z402 1),(R (R Z5305 u60 60) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1215 84),Z6610,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u71 Z2007 71),(R u127 Z3243 127)⟩,⟨⟨(R u74 Z679 74),(R (R Z5540 u60 60) u124 124),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6923,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2247,Z3551⟩,⟨⟨(R Z886 u20 20),Z5764,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1718,(R Z7357 u28 28),Z1718,Z1718⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4308 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30991 ok30991)
