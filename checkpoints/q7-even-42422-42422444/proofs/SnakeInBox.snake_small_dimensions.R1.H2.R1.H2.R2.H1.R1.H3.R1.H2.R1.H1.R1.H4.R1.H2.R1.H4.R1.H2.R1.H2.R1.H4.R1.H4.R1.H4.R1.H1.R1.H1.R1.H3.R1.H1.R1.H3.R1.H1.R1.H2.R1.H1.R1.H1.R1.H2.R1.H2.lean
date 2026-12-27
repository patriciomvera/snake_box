import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s25945 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008905279423381556) (lf 90117) (lf 90117)) (node (lf 8264866511433774596240) (lf 138001058627616) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 43985633099844) (lf 12348882986) (lf 43985633099844) (lf 43985633099844)) (lf 7919747134)) (node (node (lf 918828891648401540) (lf 9150593972437638709312) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737416622125) (lf 1130514569895690302) (lf 35737416622125) (lf 35737416622125)) (lf 1098999269653250196) (lf 3211591)) (node (node (lf 117110136316053) (lf 1117009263874326612) (lf 117110136316053) (lf 117110136316053)) (node (lf 34088820293674) (lf 5903624713299868942348) (lf 34088820293674) (lf 34088820293674)) (lf 123709958095008) (lf 1116976278525132824)) (node (node (lf 18143888236557) (lf 1130500272888872972) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289221) (lf 5903651740395191353366) (lf 117111747289221) (lf 117111747289221)) (lf 62129856913489) (lf 1008892085283848220))) (node (node (node (lf 1409359877) (lf 1080969471201902650) (lf 1409359877) (lf 1409359877)) (node (lf 11611185285) (lf 1130512369127571492) (lf 11611185285) (lf 11611185285)) (node (lf 5302214727) (lf 12348883032) (lf 5302214727) (lf 5302214727)) (lf 3318163)) (node (node (lf 3288473613) (lf 8412670170690432434248) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 1130525565549002822) (lf 1466419) (lf 1466419)) (lf 66526426767385) (lf 3285391)) (node (node (lf 1252017190627065862) (lf 1080987063388258400) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 4362584096) (lf 7010438364923710062604) (lf 4362584096) (lf 4362584096)) (lf 55531914428452) (lf 9150503878454858579992)) (node (node (lf 1302559) (lf 1130500273425743892) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 101165136805910) (lf 1646665) (lf 1646665)) (lf 811091) (lf 8412580083304722071596))) (node (node (node (lf 13221666949) (lf 1117012562409111610) (lf 13221666949) (lf 13221666949)) (node (lf 12416491657) (lf 16845045802) (lf 12416491657) (lf 12416491657)) (node (lf 62128917192781) (lf 130849266532440) (lf 62128917192781) (lf 62128917192781)) (lf 3260687)) (node (node (lf 1812111379) (lf 109958277152840) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319124) (lf 134706147213416) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 9224362949183415074970) (lf 109958008471563)) (node (node (lf 48930482233353) (lf 1130485978969063432) (lf 48930482233353) (lf 48930482233353)) (node (lf 5033730115) (lf 7231862344203410636812) (lf 5033730115) (lf 5033730115)) (lf 62129454227529) (lf 1080947480969658392)) (node (node (lf 12819095707) (lf 1130491477466808342) (lf 12819095707) (lf 12819095707)) (node (lf 57730333810761) (lf 87966299275296) (lf 57730333810761) (lf 57730333810761)) (lf 2007269) (lf 9150611975841031946284))) (node (node (node (lf 106507) (lf 8412616123096857378880) (lf 106507) (lf 106507)) (node (lf 26391299309604) (lf 1130534360165761072) (lf 26391299309604) (lf 26391299309604)) (lf 1728659) (lf 3244321)) (node (node (lf 29139004497941) (lf 1117004865827815500) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 101164197216264) (lf 16711622837) (lf 16711622837)) (lf 15101321435) (lf 774702702684110872)) (node (node (lf 50031738740763) (lf 137997836746760) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530505183301) (lf 882786895388819476) (lf 55530505183301) (lf 55530505183301)) (lf 15906676909) (lf 864776897207730204)) (node (node (lf 88521357631641) (lf 137999044395034) (lf 88521357631641) (lf 88521357631641)) (node (lf 99740291233317385855918090) (lf 8781505950983259668512) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2056411) (lf 8412616116499787612212)))) (node (node (node (node (lf 286727) (lf 1026919678201331764) (lf 286727) (lf 286727)) (node (lf 8265006124671490523280) (lf 1130514567882424352) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 112713566560397) (lf 882809992917844030) (lf 112713566560397) (lf 112713566560397)) (lf 17249018081)) (node (node (lf 647185) (lf 9150611986836148224064) (lf 647185) (lf 647185)) (node (lf 91882494649641645491191824) (lf 1130525565012131902) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 14094483606) (lf 3342663)) (node (node (lf 117110136283269) (lf 9150593986731289870426) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564735) (lf 828743704692031500) (lf 1564735) (lf 1564735)) (lf 140752589652128) (lf 9150449835259330035736)) (node (node (lf 17594132414476) (lf 1130512367516958732) (lf 17594132414476) (lf 17594132414476)) (node (lf 7822338331541218279556) (lf 828750302432985110) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 62129789796432) (lf 9150611967044938924060))) (node (node (node (lf 2483134469) (lf 1008916274136809530) (lf 2483134469) (lf 2483134469)) (node (lf 15369281669) (lf 1130525563267301412) (lf 15369281669) (lf 15369281669)) (node (lf 7449731143) (lf 891820485338775620) (lf 7449731143) (lf 7449731143)) (lf 3227913)) (node (node (lf 5435957257) (lf 8412697192288196706376) (lf 5435957257) (lf 5435957257)) (node (lf 3959840787) (lf 138002265997386) (lf 3959840787) (lf 3959840787)) (lf 52232909840411) (lf 3219847)) (node (node (lf 1253527) (lf 1080989262411513956) (lf 1253527) (lf 1253527)) (node (lf 106115691323553) (lf 5903651734897633214476) (lf 106115691323553) (lf 106115691323553)) (lf 1099004218327990436) (lf 8855392002071987912728)) (node (node (lf 6375612447) (lf 1130511268542185492) (lf 6375612447) (lf 6375612447)) (node (lf 40136939708425) (lf 855766397941694486) (lf 40136939708425) (lf 40136939708425)) (lf 2056437) (lf 8265042159511796252716))) (node (node (node (lf 581639) (lf 125351171489850) (lf 581639) (lf 581639)) (node (lf 58827026571307) (lf 138004682096682) (lf 58827026571307) (lf 58827026571307)) (lf 101553901283135817486237712) (lf 3195157)) (node (node (lf 10134659219) (lf 1117002666804592712) (lf 10134659219) (lf 10134659219)) (node (lf 1515699) (lf 828743704423596040) (lf 1515699) (lf 1515699)) (lf 14832853197) (lf 116555078336523)) (node (node (lf 88520954929289) (lf 1130493675550572552) (lf 88520954929289) (lf 88520954929289)) (node (lf 6644392003) (lf 909828289194442764) (lf 6644392003) (lf 6644392003)) (lf 13282196222757368004680) (lf 9150666008041444212760)) (node (node (lf 14966841503) (lf 1103478675795738646) (lf 14966841503) (lf 14966841503)) (node (lf 110514274869385) (lf 882806692772347936) (lf 110514274869385) (lf 110514274869385)) (lf 8121147495) (lf 1080958476085968940))) (node (node (node (lf 1155085) (lf 918839883945574464) (lf 1155085) (lf 1155085)) (node (lf 96768634421388) (lf 138001998348358) (lf 96768634421388) (lf 96768634421388)) (lf 48933972369429) (lf 3244331)) (node (node (lf 83417800140907063963435012) (lf 8855419056655101018196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 2039993) (lf 7305793433487435923464) (lf 2039993) (lf 2039993)) (lf 14967070879) (lf 8412526029114077249560)) (node (node (lf 85232590957989897477251082) (lf 137997836943368) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 112713432342723) (lf 855785094202769428) (lf 112713432342723) (lf 112713432342723)) (lf 7584211051) (lf 8855337961075482624028)) (node (node (lf 123705863954585) (lf 1130511268944838682) (lf 123705863954585) (lf 123705863954585)) (node (lf 120410282221763) (lf 891800694129475616) (lf 120410282221763) (lf 120410282221763)) (lf 2105589) (lf 9150485879449511854132)))) (node (node (node (node (lf 548899) (lf 1080962874132447284) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 1130534359092019232) (lf 1351717) (lf 1351717)) (node (lf 1062970472097464460) (lf 107764488405060) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 17248821441)) (node (node (lf 647215) (lf 1080969471202246720) (lf 647215) (lf 647215)) (node (lf 16174686381) (lf 134703328591940) (lf 16174686381) (lf 16174686381)) (lf 66526963769429) (lf 3178833)) (node (node (lf 7822230218758660702340) (lf 1080983764853375066) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228341807) (lf 7453151215494289850380) (lf 4228341807) (lf 4228341807)) (lf 7181492323) (lf 8412616101106624823320)) (node (node (lf 88521223397517) (lf 1130534357749841932) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670172896167501956) (lf 8781370837496880168982) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1153054011731837104) (lf 9150666010240467468316))) (node (node (node (lf 9463472261) (lf 1117004865827602490) (lf 9463472261) (lf 9463472261)) (node (lf 1450149) (lf 134701985955882) (lf 1450149) (lf 1450149)) (node (lf 16040714443) (lf 1071964470836527172) (lf 16040714443) (lf 16040714443)) (lf 3178765)) (node (node (lf 9731940489) (lf 8412724213885960978504) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 138003608223824) (lf 1482805) (lf 1482805)) (lf 51683154018330) (lf 1116987273641295879)) (node (node (lf 18143619768341) (lf 9150666049822886068324) (lf 18143619768341) (lf 18143619768341)) (node (lf 141300197630113) (lf 7010483400919983849484) (lf 141300197630113) (lf 141300197630113)) (lf 65428391780423) (lf 8412724187497681911832)) (node (node (lf 4228112407) (lf 134700107169812) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745223) (lf 720660608143589402) (lf 57730333745223) (lf 57730333745223)) (lf 2056419) (lf 8265096202707324796972))) (node (node (node (lf 9740205138888510980100) (lf 7114375226) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 1130514568956166192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 5704933443) (lf 3293463)) (node (node (lf 10403111059) (lf 8855392030659290234956) (lf 10403111059) (lf 10403111059)) (node (lf 1515671) (lf 720650712538939400) (lf 1515671) (lf 1515671)) (lf 15101304989) (lf 7114375179)) (node (node (lf 828750302635278484) (lf 134702523547656) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15235326147) (lf 891789697939456012) (lf 15235326147) (lf 15235326147)) (lf 60480320979018) (lf 8412526031313100505116)) (node (node (lf 35736342732825) (lf 1130511268676403222) (lf 35736342732825) (lf 35736342732825)) (node (lf 110514207752328) (lf 101165807894560) (lf 110514207752328) (lf 110514207752328)) (lf 8121139304) (lf 98963160514612))) (node (node (node (lf 81000834017446539126980612) (lf 954868680964603968) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693858444) (lf 16443179096) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 48384216547348) (lf 3244337)) (node (node (lf 99516339626131) (lf 1008922871877861460) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526425) (lf 891787498916200456) (lf 12953526425) (lf 12953526425)) (lf 53332689952801) (lf 9150395792063801491480)) (node (node (lf 120407060603027) (lf 1130485979237498892) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311491) (lf 1071957876316946452) (lf 125907840311491) (lf 125907840311491)) (lf 61030076833839) (lf 8412670146501176623132)) (node (node (lf 106113677893777) (lf 1130525562596212762) (lf 106113677893777) (lf 106113677893777)) (node (lf 119860593524939) (lf 87967910199328) (lf 119860593524939) (lf 119860593524939)) (lf 2007261) (lf 8412670159695316156468)))) (node (node (node (node (lf 1597587) (lf 9150666023434607001652) (lf 1597587) (lf 1597587)) (node (lf 29140078338053) (lf 1130500274499485732) (lf 29140078338053) (lf 29140078338053)) (node (lf 5436465227) (lf 111063023157322) (lf 5436465227) (lf 5436465227)) (lf 3227907)) (node (node (lf 1695903) (lf 918844281992085576) (lf 1695903) (lf 1695903)) (node (lf 16174817457) (lf 1130514570432561222) (lf 16174817457) (lf 16174817457)) (lf 66526426865689) (lf 3318163)) (node (node (lf 10256524826167014998022) (lf 9150666044325327929434) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12886466718) (lf 666609717644263436) (lf 12886466718) (lf 12886466718)) (lf 55531981545509) (lf 8265060162915189489688)) (node (node (lf 990879889489084564) (lf 1103472078591655956) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027736546106405347334) (lf 855785094336987158) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 140753663525040) (lf 981879282807029804))) (node (node (node (lf 10000375941) (lf 1117009263874179130) (lf 10000375941) (lf 10000375941)) (node (lf 1450121) (lf 138001863180330) (lf 1450121) (lf 1450121)) (node (lf 1071978770998051014) (lf 1071965570348154950) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3293453)) (node (node (lf 11879456905) (lf 1026930673049174088) (lf 11879456905) (lf 11879456905)) (node (lf 3557064724) (lf 138004682096720) (lf 3557064724) (lf 3557064724)) (lf 122610245001371) (lf 6845579275)) (node (node (lf 48930482233367) (lf 1117024657037197418) (lf 48930482233367) (lf 48930482233367)) (node (lf 1153027620231053472) (lf 720652912099065868) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 66528037642343) (lf 1026904284770107416)) (node (node (lf 10805829783) (lf 137998642249748) (lf 10805829783) (lf 10805829783)) (node (lf 57729796874309) (lf 101165405372442) (lf 57729796874309) (lf 57729796874309)) (lf 1859763) (lf 9150566939844758159404))) (node (node (node (lf 10268844169) (lf 136347495776314) (lf 10268844169) (lf 10268844169)) (node (lf 26941055131685) (lf 1130525564072607792) (lf 26941055131685) (lf 26941055131685)) (lf 14295916739) (lf 3277083)) (node (node (lf 7748434236364146507923) (lf 1026932872072429644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104465954128022) (lf 828759097586614280) (lf 104465954128022) (lf 104465954128022)) (lf 1826911) (lf 8043483061248158040088)) (node (node (lf 1269787) (lf 1103489669972656136) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 720657309608706068) (lf 15235375299) (lf 15235375299)) (lf 16175177957) (lf 981870486714007580)) (node (node (lf 87045020344130017658339344) (lf 1130525562327777302) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 58829979623499) (lf 7305766425083811184672) (lf 58829979623499) (lf 58829979623499)) (lf 140754200461496) (lf 864790091615698996))) (node (node (node (lf 112711552835717) (lf 8855419045659984740416) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 134706147819630) (lf 4228243499) (lf 4228243499)) (lf 1098999269653364932) (lf 3350935)) (node (node (lf 99516339658901) (lf 8855464092651374805076) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638576115755) (lf 74773770731528) (lf 34638576115755) (lf 34638576115755)) (lf 53332622835744) (lf 1026904284635545624)) (node (node (lf 119857237680274) (lf 1130493675819008012) (lf 119857237680274) (lf 119857237680274)) (node (lf 125908377215173) (lf 882786897804951572) (lf 125908377215173) (lf 125908377215173)) (lf 16108085454) (lf 981870487519576092)) (node (node (lf 123705863905425) (lf 1130493677161185312) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535388921925) (lf 828759099465662500) (lf 44535388921925) (lf 44535388921925)) (lf 7986864191) (lf 9150539922645040398388))))) (node (node (node (node (node (lf 155653) (lf 1008905279691817012) (lf 155653) (lf 155653)) (node (lf 8265006124671624773784) (lf 1130507970812559392) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 43985633099788) (lf 130854232637482) (lf 43985633099788) (lf 43985633099788)) (lf 7919616062)) (node (node (lf 918828892453732493) (lf 1026926275002662976) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 62126769446957) (lf 134702925742142) (lf 62126769446957) (lf 62126769446957)) (lf 14966907031) (lf 3227975)) (node (node (lf 99516339626117) (lf 1080980466318524500) (lf 99516339626117) (lf 99516339626117)) (node (lf 34088820293658) (lf 6051198665889813790732) (lf 34088820293658) (lf 34088820293658)) (lf 1153045214564941984) (lf 8043645190834743672856)) (node (node (lf 15944730714125) (lf 138001058463756) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311429) (lf 828747003898052630) (lf 125907840311429) (lf 125907840311429)) (lf 62129856913457) (lf 9150593952646429409308))) (node (node (node (lf 2483101701) (lf 1116998268757737530) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 1130514568150859812) (lf 15369347237) (lf 15369347237)) (node (lf 6375989323) (lf 130854232637544) (lf 6375989323) (lf 6375989323)) (lf 3326211)) (node (node (lf 5435957261) (lf 954873079011115080) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 134703462809670) (lf 3959857203) (lf 3959857203)) (lf 12691900407449987383320) (lf 3309935)) (node (node (lf 10268893331) (lf 1117015860944093280) (lf 10268893331) (lf 10268893331)) (node (lf 4362469408) (lf 7305586270103599759372) (lf 4362469408) (lf 4362469408)) (lf 125909316706469) (lf 8265096191712208519192)) (node (node (lf 2214846491) (lf 134702523645972) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453701) (lf 101165136936982) (lf 44535120453701) (lf 44535120453701)) (lf 811059) (lf 864785693569187884))) (node (node (node (lf 13221798021) (lf 1026943867054456890) (lf 13221798021) (lf 13221798021)) (node (lf 12416589961) (lf 138003608223786) (lf 12416589961) (lf 12416589961)) (lf 62127843418129) (lf 3293455)) (node (node (lf 1812127763) (lf 1080973869248725064) (lf 1812127763) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 138004682096744) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9224371956382669815962) (lf 1117002666804314119)) (node (node (lf 88520954929301) (lf 1130488177992351752) (lf 88520954929301) (lf 88520954929301)) (node (lf 5033746499) (lf 101164465340428) (lf 5033746499) (lf 5033746499)) (lf 66527500738633) (lf 1116976278525493272)) (node (node (lf 14966579355) (lf 1103472078725873686) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852041) (lf 828759099197227040) (lf 48933703852041) (lf 48933703852041)) (lf 2007253) (lf 94565114363948))) (node (node (node (lf 221195) (lf 900825485436059712) (lf 221195) (lf 221195)) (node (lf 26391299309580) (lf 138001461477438) (lf 26391299309580) (lf 26391299309580)) (lf 14698569923) (lf 3277089)) (node (node (lf 46731190542357) (lf 1117004865827848268) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581241) (lf 101164197281800) (lf 1581241) (lf 1581241)) (lf 15101321423) (lf 8412490000317058220056)) (node (node (lf 50031738707987) (lf 137997836812296) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042054213) (lf 81369229508628) (lf 55531042054213) (lf 55531042054213)) (lf 15906480301) (lf 9150449837458353291292)) (node (node (lf 106113677910173) (lf 1130500273828397082) (lf 106113677910173) (lf 106113677910173)) (node (lf 99740291233317385788735498) (lf 882793493264105504) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2105595) (lf 900818888366293044)))) (node (node (node (node (lf 548875) (lf 8855464075059188760628) (lf 548875) (lf 548875)) (node (lf 2885984291) (lf 134700912476192) (lf 2885984291) (lf 2885984291)) (node (lf 1062970472097464516) (lf 104465953521726) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 17249018049)) (node (node (lf 385035) (lf 105560230641728) (lf 385035) (lf 385035)) (node (lf 11216124835161333678096) (lf 1130534361105285182) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 14899789974) (lf 3162443)) (node (node (lf 6641530511650192507012) (lf 1026940568653824090) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362592315) (lf 7010429357724455305228) (lf 4362592315) (lf 4362592315)) (lf 1859683) (lf 7527172385566955733016)) (node (node (lf 15944663597068) (lf 1130514566540247052) (lf 15944663597068) (lf 15944663597068)) (node (lf 8412634141899923931268) (lf 7010483406417541988374) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129789796400) (lf 1080949679992913948))) (node (node (node (lf 4630618117) (lf 1026930672914726970) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 134701181108260) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449862223) (lf 107758045757508) (lf 7449862223) (lf 7449862223)) (lf 3260681)) (node (node (lf 3288604689) (lf 981894676775387208) (lf 3288604689) (lf 3288604689)) (node (lf 1482931) (lf 1130525565817438282) (lf 1482931) (lf 1482931)) (lf 50033349713947) (lf 83569729011719)) (node (node (lf 1237139) (lf 1117018059967348836) (lf 1237139) (lf 1237139)) (node (lf 141300197744801) (lf 6051225687487578062860) (lf 141300197744801) (lf 141300197744801)) (lf 9003074083391570215076) (lf 9150539907251877609496)) (node (node (lf 2080595991) (lf 1103490770289606676) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852103) (lf 828750302701420570) (lf 48933703852103) (lf 48933703852103)) (lf 2007267) (lf 900814490319781932))) (node (node (node (lf 1122313) (lf 125351439925306) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 138001058758704) (lf 58827831877675) (lf 58827831877675)) (lf 101553901350691461298454544) (lf 3162391)) (node (node (lf 10403094675) (lf 9150666034429723279432) (lf 10403094675) (lf 10403094675)) (node (lf 12416606359) (lf 828744803935240200) (lf 12416606359) (lf 12416606359)) (lf 14832853149) (lf 119853613269003)) (node (node (lf 88520954912905) (lf 137997836435464) (lf 88520954912905) (lf 88520954912905)) (node (lf 13356277955) (lf 101164465651724) (lf 13356277955) (lf 13356277955)) (lf 13282196226605860044872) (lf 8043555121041219354652)) (node (node (lf 8191210140627843104918) (lf 1130500273559961622) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490503876) (lf 891813892027105312) (lf 13490503876) (lf 13490503876)) (lf 974951) (lf 1116987273641803820))) (node (node (node (lf 42334217805837) (lf 9150503900445091135552) (lf 42334217805837) (lf 42334217805837)) (node (lf 129754184655012) (lf 138002266783818) (lf 129754184655012) (lf 129754184655012)) (lf 46734814781461) (lf 3309867)) (node (node (lf 86321931657363) (lf 9150566961834990714964) (lf 86321931657363) (lf 86321931657363)) (node (lf 16711622809) (lf 882780299124572168) (lf 16711622809) (lf 16711622809)) (lf 1008928926708908190) (lf 810731502655930392)) (node (node (lf 85232590957989897410068490) (lf 1130534357481406472) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111478853827) (lf 101165002588180) (lf 117111478853827) (lf 117111478853827)) (lf 7584211047) (lf 9150485866255372320796)) (node (node (lf 88521223381137) (lf 1130512368456482842) (lf 88521223381137) (lf 88521223381137)) (node (lf 120410416439491) (lf 909815091028377632) (lf 120410416439491) (lf 120410416439491)) (lf 2105581) (lf 8412634130898297126964)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116991671688282164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338083) (lf 134701180600356) (lf 29140078338083) (lf 29140078338083)) (node (lf 8707854107422429315212) (lf 108863999836230) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1157561459784024256)) (node (node (lf 81605370723245044590002182) (lf 1116998268758081600) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 138001863475268) (lf 106114751766673) (lf 106114751766673)) (lf 53332287332377) (lf 3244369)) (node (node (lf 7822230220957683957892) (lf 1117012562409209946) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228341791) (lf 666609716033650700) (lf 4228341791) (lf 4228341791)) (lf 15369789635) (lf 900803495203504152)) (node (node (lf 86322065875085) (lf 1130485979774369812) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 828752501456273430) (lf 1630279) (lf 1630279)) (lf 132507124990128) (lf 8412526040109193527340))) (node (node (node (lf 10000343173) (lf 1008922871206674490) (lf 10000343173) (lf 10000343173)) (node (lf 1515685) (lf 138000520839210) (lf 1515685) (lf 1515685)) (node (lf 14966972615) (lf 108857557385286) (lf 14966972615) (lf 14966972615)) (lf 3195149)) (node (node (lf 10805715085) (lf 1008916274539659336) (lf 10805715085) (lf 10805715085)) (node (lf 3557179428) (lf 16442523728) (lf 3557179428) (lf 3557179428)) (lf 50033282596890) (lf 98962892029963)) (node (node (lf 13745439023113) (lf 131948912394342) (lf 13745439023113) (lf 13745439023113)) (node (lf 869299194036617376) (lf 7305631306099873546252) (lf 869299194036617376) (lf 869299194036617376)) (lf 62129454243941) (lf 1008889886260592664)) (node (node (lf 6375596055) (lf 137998642053140) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964745) (lf 999883785980166170) (lf 48933166964745) (lf 48933166964745)) (lf 2056403) (lf 8412670155297269645356))) (node (node (node (lf 9740205143287027277830) (lf 131948912361530) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884532267570048622602) (lf 134701986218032) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 5704933395) (lf 3326231)) (node (node (lf 12013723795) (lf 9150539935839179931724) (lf 12013723795) (lf 12013723795)) (node (lf 12819259543) (lf 720650714149552136) (lf 12819259543) (lf 12819259543)) (lf 14832804045) (lf 131948912361483)) (node (node (lf 828746454143238280) (lf 138001058430984) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13624729795) (lf 1071933684510949388) (lf 13624729795) (lf 13624729795)) (lf 60480320978986) (lf 810733701679185948)) (node (node (lf 53328528777241) (lf 1130512368188047382) (lf 53328528777241) (lf 53328528777241)) (node (lf 13490503816) (lf 999900283084193824) (lf 13490503816) (lf 13490503816)) (lf 8121139288) (lf 1116991671687921716))) (node (node (node (lf 86321394720901) (lf 9150539929242110165056) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719403) (lf 138003608961118) (lf 3288719403) (lf 3288719403)) (lf 46734747664404) (lf 3260721)) (node (node (lf 117108525670547) (lf 8855446078252865290324) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711688377) (lf 891787499989942280) (lf 16711688377) (lf 16711688377)) (lf 53332287299617) (lf 918817891968040984)) (node (node (lf 86871888846994) (lf 1130488178260787212) (lf 86871888846994) (lf 86871888846994)) (node (lf 125908377182403) (lf 7453367392674450538516) (lf 125908377182403) (lf 125908377182403)) (lf 7449960527) (lf 954848889755303964)) (node (node (lf 123705863938193) (lf 137999044902938) (lf 123705863938193) (lf 123705863938193)) (node (lf 119860459299010) (lf 1071944679627030560) (lf 119860459299010) (lf 119860459299010)) (lf 1941725) (lf 954862083894837300)))) (node (node (node (node (lf 13020315780) (lf 981890277923356730) (lf 13020315780) (lf 13020315780)) (node (lf 55528894341157) (lf 134702523777060) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465223) (lf 111063023288394) (lf 5436465223) (lf 5436465223)) (lf 3252619)) (node (node (lf 13825720464) (lf 8855355999663247949896) (lf 13825720464) (lf 13825720464)) (node (lf 16174686353) (lf 134703462613062) (lf 16174686353) (lf 16174686353)) (lf 66526963769417) (lf 3309929)) (node (node (lf 10256524826167014998022) (lf 1026943867188707424) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1581121) (lf 8781316788803793485836) (lf 1581121) (lf 1581121)) (lf 57731139018789) (lf 8412634115505134338072)) (node (node (lf 990879889489084556) (lf 1130493676355878932) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13490512067) (lf 882806692101259286) (lf 13490512067) (lf 13490512067)) (lf 974947) (lf 94565114003500))) (node (node (node (lf 11074117765) (lf 1008926169741606970) (lf 11074117765) (lf 11074117765)) (node (lf 1515657) (lf 138001997414442) (lf 1515657) (lf 1515657)) (node (lf 62127843434573) (lf 1071967769371410506) (lf 62127843434573) (lf 62127843434573)) (lf 3162383)) (node (node (lf 11879587985) (lf 1026930673317609544) (lf 11879587985) (lf 11879587985)) (node (lf 99517816152213) (lf 138004682096728) (lf 99517816152213) (lf 99517816152213)) (lf 9224371956933029675210) (lf 136347495383047)) (node (node (lf 48929945346057) (lf 1130480481410842632) (lf 48929945346057) (lf 48929945346057)) (node (lf 1153027619828400288) (lf 720652913172807692) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 62129454243913) (lf 8855464059666025971736)) (node (node (lf 12819112095) (lf 1103512760522489876) (lf 12819112095) (lf 12819112095)) (node (lf 44535120437257) (lf 1071957876719599642) (lf 44535120437257) (lf 44535120437257)) (lf 1728691) (lf 9150593961442522431532))) (node (node (node (lf 13490069641) (lf 1117024657037197370) (lf 13490069641) (lf 13490069641)) (node (lf 26941055131661) (lf 134701986414640) (lf 26941055131661) (lf 26941055131661)) (lf 14295916691) (lf 3293467)) (node (node (lf 1220629) (lf 8855464088253328293964) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 882806691161735176) (lf 12953526453) (lf 12953526453)) (lf 6510338139) (lf 8412417942723020161048)) (node (node (lf 32437539397651) (lf 1103492968507588616) (lf 32437539397651) (lf 32437539397651)) (node (lf 1613893) (lf 720657310145576980) (lf 1613893) (lf 1613893)) (lf 16175177933) (lf 1116978477548388380)) (node (node (lf 87046200935750735069642768) (lf 1130534358420930582) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979607107) (lf 7453340377673756033056) (lf 58829979607107) (lf 58829979607107)) (lf 140754200461496) (lf 9150449850652492824628))) (node (node (node (lf 112711552966797) (lf 9150566950839874437184) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468971) (lf 138004682702958) (lf 7449468971) (lf 7449468971)) (lf 1098999269653364884) (lf 3178821)) (node (node (lf 117108525703317) (lf 9150611997831264501844) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638576115739) (lf 1071931485487693832) (lf 34638576115739) (lf 34638576115739)) (lf 53332220182560) (lf 83569729290264)) (node (node (lf 119857371898002) (lf 134699569987596) (lf 119857371898002) (lf 119857371898002)) (node (lf 117111478853765) (lf 891794095985967124) (lf 117111478853765) (lf 117111478853765)) (lf 16108085454) (lf 8855419025868775440412)) (node (node (lf 123708011454617) (lf 137999447048224) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535388921869) (lf 101166881308714) (lf 44535388921869) (lf 44535388921869)) (lf 7986733119) (lf 981883681927544884))))) (node (node (node (node (node (lf 286725) (lf 9150593965840568942644) (lf 286725) (lf 286725)) (node (lf 8265006124671624773776) (lf 1130511269347491872) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 42336164282380) (lf 107758045659178) (lf 42336164282380) (lf 42336164282380)) (lf 7382745150)) (node (node (lf 918828892453707908) (lf 1026926275271098432) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11215908654132681342992) (lf 138001460625470) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14899888326) (lf 3260743)) (node (node (lf 117108525670533) (lf 1117009263874359380) (lf 117108525670533) (lf 117108525670533)) (node (lf 34088820228122) (lf 666609713483513868) (lf 34088820228122) (lf 34088820228122)) (lf 1153045214564941984) (lf 8412580072309605793816)) (node (node (lf 18143888187405) (lf 1130507969470382092) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182341) (lf 7010456384819777716246) (lf 125908377182341) (lf 125908377182341)) (lf 62129856716849) (lf 1026906483793362972))) (node (node (node (lf 4630585349) (lf 954873077803057210) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 134701180911652) (lf 12148056197) (lf 12148056197)) (node (lf 7449731147) (lf 891820483728162884) (lf 7449731147) (lf 7449731147)) (lf 3178761)) (node (node (lf 2214731785) (lf 8855392028460266979400) (lf 2214731785) (lf 2214731785)) (node (lf 3557187619) (lf 1130534361642156102) (lf 3557187619) (lf 3557187619)) (lf 1794139) (lf 3252619)) (node (node (lf 10268893331) (lf 1117015860944126048) (lf 10268893331) (lf 10268893331)) (node (lf 106115691389105) (lf 675616916899020812) (lf 106115691389105) (lf 106115691389105)) (lf 1099008066820260036) (lf 8412670144302153367576)) (node (node (lf 2214846487) (lf 138001058529300) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964805) (lf 1071957876451164182) (lf 48933166964805) (lf 48933166964805)) (lf 679987) (lf 9150449846254446313516))) (node (node (node (lf 73735) (lf 123152148201530) (lf 73735) (lf 73735)) (node (lf 101166882259080) (lf 16442523690) (lf 101166882259080) (lf 101166882259080)) (lf 62128917192777) (lf 3326223)) (node (node (lf 3422773267) (lf 1117002666804559944) (lf 3422773267) (lf 3422773267)) (node (lf 1098977826827436180) (lf 5460866824533992112136) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15101305051) (lf 1117002666804314123)) (node (node (lf 84122774184073) (lf 1130491476527284232) (lf 84122774184073) (lf 84122774184073)) (node (lf 5570617411) (lf 828759097855049740) (lf 5570617411) (lf 5570617411)) (lf 66528037642313) (lf 1080947480969691160)) (node (node (lf 12819095703) (lf 1130493676490096662) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874249) (lf 792721502327144480) (lf 57729796874249) (lf 57729796874249)) (lf 2007221) (lf 1080958476085936172))) (node (node (node (lf 352267) (lf 9150485886046581620800) (lf 352267) (lf 352267)) (node (lf 24741830492172) (lf 134703329247300) (lf 24741830492172) (lf 24741830492172)) (lf 14698569875) (lf 3162411)) (node (node (lf 46732801155093) (lf 9150666036628746534988) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526425) (lf 101164197412872) (lf 12953526425) (lf 12953526425)) (lf 15101321375) (lf 774702705636900888)) (node (node (lf 85231410240267290920763402) (lf 1130525561388253192) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 7231916391796985692180) (lf 55531042086981) (lf 55531042086981)) (lf 1957999) (lf 8412616103305648078876)) (node (node (lf 123705863954589) (lf 138001058578458) (lf 123705863954589) (lf 123705863954589)) (node (lf 113813212455107) (lf 882793494874718240) (lf 113813212455107) (lf 113813212455107)) (lf 2056429) (lf 900818888634728500)))) (node (node (node (node (lf 286739) (lf 9150611980239078457396) (lf 286739) (lf 286739)) (node (lf 3422904355) (lf 137999447359520) (lf 3422904355) (lf 3422904355)) (node (lf 990904631520952460) (lf 909834889216999492) (lf 990904631520952460) (lf 990904631520952460)) (lf 17248952545)) (node (node (lf 385055) (lf 1080969471202213952) (lf 385055) (lf 385055)) (node (lf 12953460909) (lf 134703328395332) (lf 12953460909) (lf 12953460909)) (lf 122059885166742) (lf 3195211)) (node (node (lf 7822122132367603810436) (lf 8855464095949909688410) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362592303) (lf 7231790286609372577804) (lf 4362592303) (lf 4362592303)) (lf 6913040483) (lf 7822320290746845429784)) (node (node (lf 17594132365324) (lf 137998105182220) (lf 17594132365324) (lf 17594132365324)) (node (lf 8412670170696942895236) (lf 7453205264187376533526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 62129789599792) (lf 1116978477548748828))) (node (node (node (lf 2483200005) (lf 109958008471610) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 1103512761596231716) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893198023) (lf 107759119499332) (lf 13893198023) (lf 13893198023)) (lf 3293449)) (node (node (lf 5436088337) (lf 8855419050058031251528) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 134703731245130) (lf 12148170899) (lf 12148170899)) (lf 51683154083914) (lf 83569729011723)) (node (node (lf 1302679) (lf 1080989262411546724) (lf 1302679) (lf 1302679)) (node (lf 106115288670369) (lf 720652909012058124) (lf 106115288670369) (lf 106115288670369)) (lf 1099008066820014244) (lf 8855419023669752184856)) (node (node (lf 4228112411) (lf 1130512368053829652) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874311) (lf 7010483408616565243930) (lf 57729796874311) (lf 57729796874311)) (lf 2007251) (lf 9150485875051465343020))) (node (node (node (lf 9739988966106397196292) (lf 1080989262411497530) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 1130507971886301232) (lf 58827831894059) (lf 58827831894059)) (lf 1728595) (lf 3227927)) (node (node (lf 12013707411) (lf 8412670172889455689804) (lf 12013707411) (lf 12013707411)) (node (lf 1564857) (lf 828747002958528520) (lf 1564857) (lf 1564857)) (lf 15101305045) (lf 123152148201483)) (node (node (lf 6789122479188201341064) (lf 1103478674856214536) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 13624713411) (lf 101164465848332) (lf 13624713411) (lf 13624713411)) (lf 61030076604459) (lf 9150359765465805717532)) (node (node (lf 1318945) (lf 138001058545686) (lf 1318945) (lf 1318945)) (node (lf 110514207752328) (lf 909828290536620064) (lf 110514207752328) (lf 110514207752328)) (lf 2039929) (lf 9150666019036560490540))) (node (node (node (lf 80999653353768227677749252) (lf 8265096213702441074752) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129754184654988) (lf 16443179088) (lf 129754184654988) (lf 129754184654988)) (lf 48933972254741) (lf 3178801)) (node (node (lf 99516071190675) (lf 8412724220483030745172) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526453) (lf 882780299661443080) (lf 12953526453) (lf 12953526453)) (lf 1843297) (lf 810731502924365848)) (node (node (lf 87421711769747) (lf 1103463281961631756) (lf 87421711769747) (lf 87421711769747)) (node (lf 125907571876035) (lf 999900282278887444) (lf 125907571876035) (lf 125907571876035)) (lf 7584211023) (lf 9150503880653881835548)) (node (node (lf 106113677893785) (lf 1130514567479771162) (lf 106113677893785) (lf 106113677893785)) (node (lf 981897982156300482) (lf 909815092638990368) (lf 981897982156300482) (lf 981897982156300482)) (lf 2105565) (lf 9150503893848021368884)))) (node (node (node (node (lf 1204357) (lf 1080962874132480052) (lf 1204357) (lf 1204357)) (node (lf 55528357404707) (lf 137999715483684) (lf 55528357404707) (lf 55528357404707)) (node (lf 1062970472097415308) (lf 108864000032838) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3187075)) (node (node (lf 1302673) (lf 9150666030031676768320) (lf 1302673) (lf 1302673)) (node (lf 132504104607917) (lf 1103512763743715396) (lf 132504104607917) (lf 132504104607917)) (lf 66526426865737) (lf 3342673)) (node (node (lf 7822230220957885309060) (lf 1080983764853407834) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11732417495893935505438) (lf 666609716570521612) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15302680770) (lf 8855337958876459368472)) (node (node (lf 88521223348365) (lf 1130488178797658132) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027628456416746422278) (lf 101165136429078) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1153054011731837104) (lf 9150395803058917769260))) (node (node (node (lf 11074084997) (lf 116555078336570) (lf 11074084997) (lf 11074084997)) (node (lf 1351817) (lf 16845832234) (lf 1351817) (lf 1351817)) (node (lf 16040714439) (lf 108858631127110) (lf 16040714439) (lf 16040714439)) (lf 3244301)) (node (node (lf 11879456909) (lf 8855446071655795523656) (lf 11879456909) (lf 11879456909)) (node (lf 3557179412) (lf 16845176912) (lf 3557179412) (lf 3557179412)) (lf 122610379350171) (lf 1116991671687872519)) (node (node (lf 48929945346069) (lf 136347495776358) (lf 48929945346069) (lf 48929945346069)) (node (lf 1153027620231119024) (lf 7453205258689818394636) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 66527500755045) (lf 8855446045267516456984)) (node (node (lf 6375858207) (lf 1130525562193559572) (lf 6375858207) (lf 6375858207)) (node (lf 57729259986953) (lf 1071941381091835930) (lf 57729259986953) (lf 57729259986953)) (lf 2056371) (lf 8855392013067104190508))) (node (node (node (lf 10268778629) (lf 136347495743546) (lf 10268778629) (lf 10268778629)) (node (lf 90068884532267569981440010) (lf 138000521101360) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1745107) (lf 3195163)) (node (node (lf 12013756563) (lf 9150566957436944203852) (lf 12013756563) (lf 12013756563)) (node (lf 1466519) (lf 828752500516749320) (lf 1466519) (lf 1466519)) (lf 14832803997) (lf 136347495743499)) (node (node (lf 828750302635278472) (lf 1103486371437723656) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 14161600707) (lf 828744804740546580) (lf 14161600707) (lf 14161600707)) (lf 60480320782378) (lf 810733701947621404)) (node (node (lf 53330676293661) (lf 1130514567211335702) (lf 53330676293661) (lf 53330676293661)) (node (lf 13490487432) (lf 101165808025632) (lf 13490487432) (lf 13490487432)) (lf 8121024600) (lf 8043645206227906461748))) (node (node (node (lf 112711552868493) (lf 8265123235300205346880) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259887) (lf 16443179112) (lf 4228259887) (lf 4228259887)) (lf 48384216432660) (lf 3309873)) (node (node (lf 117110136283283) (lf 9150593983432754987092) (lf 117110136283283) (lf 117110136283283)) (node (lf 136902151184537) (lf 74772696924168) (lf 136902151184537) (lf 136902151184537)) (lf 53332622901328) (lf 981868287690752024)) (node (node (lf 981871590655615122) (lf 1130491476795719692) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 117111747322053) (lf 882786896194338836) (lf 117111747322053) (lf 117111747322053)) (lf 110620845065368920025317422) (lf 9150539909450900865052)) (node (node (lf 123708011454621) (lf 1130534358689366042) (lf 123708011454621) (lf 123708011454621)) (node (lf 119860593516738) (lf 1071944679627227168) (lf 119860593516738) (lf 119860593516738)) (lf 1153058959936815324) (lf 954862084163272756)))) (node (node (node (node (lf 1089541) (lf 1026926274868150330) (lf 1089541) (lf 1089541)) (node (lf 55528894275589) (lf 138001058660388) (lf 55528894275589) (lf 55528894275589)) (node (lf 6376005711) (lf 12348883024) (lf 6376005711) (lf 6376005711)) (lf 3260675)) (node (node (lf 1187857) (lf 9150503904843137646664) (lf 1187857) (lf 1187857)) (node (lf 132504104607889) (lf 138001997496390) (lf 132504104607889) (lf 132504104607889)) (lf 53332287234073) (lf 3342697)) (node (node (lf 1252013892092182534) (lf 8855464099248444571744) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 35738356162593) (lf 5903633720499123699724) (lf 35738356162593) (lf 35738356162593)) (lf 57181383442500) (lf 918817893713018904)) (node (node (lf 990878240020267148) (lf 137998641741844) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13893181639) (lf 909828289865531414) (lf 13893181639) (lf 13893181639)) (lf 974931) (lf 1116987273641410604))) (node (node (node (lf 13221601413) (lf 119853881704506) (lf 13221601413) (lf 13221601413)) (node (lf 12416589989) (lf 138002265882666) (lf 12416589989) (lf 12416589989)) (node (lf 53331750395977) (lf 6980042832) (lf 53331750395977) (lf 53331750395977)) (lf 3211535)) (node (node (lf 1204243) (lf 8855464086054305038408) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 138003608305758) (lf 101716973625493) (lf 101716973625493)) (lf 9224371956933029675162) (lf 136347495383051)) (node (node (lf 18143619751945) (lf 1130484879457419272) (lf 18143619751945) (lf 18143619751945)) (node (lf 1597507) (lf 8781370831999322030092) (lf 1597507) (lf 1597507)) (lf 66527500755017) (lf 9150611964845915668504)) (node (node (lf 14966595743) (lf 1130534358286712852) (lf 14966595743) (lf 14966595743)) (node (lf 57730333745221) (lf 891797394520850458) (lf 57730333745221) (lf 57730333745221)) (lf 1126034062429536434) (lf 1026915279886385196))) (node (node (node (lf 13490135177) (lf 7822320312737077985344) (lf 13490135177) (lf 13490135177)) (node (lf 24741897609229) (lf 138000521297968) (lf 24741897609229) (lf 24741897609229)) (lf 1794259) (lf 3178785)) (node (node (lf 29139004465171) (lf 9150611993433217990732) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515701) (lf 891813890416492552) (lf 1515701) (lf 1515701)) (lf 6510338127) (lf 702645111598841880)) (node (node (lf 50029725442067) (lf 1130514566271811592) (lf 50029725442067) (lf 50029725442067)) (node (lf 46734412128323) (lf 7231862348601457147924) (lf 46734412128323) (lf 46734412128323)) (lf 16175177901) (lf 8043645193033766928412)) (node (node (lf 87046201075363972919820312) (lf 1130491477735243802) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 99739700883462732043010058) (lf 855771895499833376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16712106168) (lf 7822320306140008218676))) (node (node (node (lf 774704907479523460) (lf 8412724209487914467392) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7449600047) (lf 1130511271360757822) (lf 7449600047) (lf 7449600047)) (lf 1098995421161226388) (lf 3195205)) (node (node (lf 99516071190661) (lf 116555346919508) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638576050203) (lf 5534689831825006821388) (lf 34638576050203) (lf 34638576050203)) (lf 141302345490593) (lf 83569997725720)) (node (node (lf 1286173) (lf 137998104870924) (lf 1286173) (lf 1286173)) (node (lf 125907571875973) (lf 909808493958610964) (lf 125907571875973) (lf 125907571875973)) (lf 1958094) (lf 9150566931048665137180)) (node (node (lf 123708011454609) (lf 1103478676466827296) (lf 123708011454609) (lf 123708011454609)) (node (lf 42336231399437) (lf 12348686378) (lf 42336231399437) (lf 42336231399437)) (lf 7449862207) (lf 9150566944242804670516))))) (node (node (node (node (node (lf 548869) (lf 1026919677932896308) (lf 548869) (lf 548869)) (node (lf 8265006124671624741008) (lf 1130512368859136032) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 43985633050636) (lf 130849266532394) (lf 43985633050636) (lf 43985633050636)) (lf 17249018097)) (node (node (lf 253969) (lf 8855464081656258527296) (lf 253969) (lf 253969)) (node (lf 11216124826914795126800) (lf 138001460691006) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14899888278) (lf 3293511)) (node (node (lf 117110136348821) (lf 9150666041026793046100) (lf 117110136348821) (lf 117110136348821)) (node (lf 32438948806682) (lf 6493920523659648335884) (lf 32438948806682) (lf 32438948806682)) (lf 140752589668512) (lf 864774698184474648)) (node (node (lf 17594132414484) (lf 1130511268005314572) (lf 17594132414484) (lf 17594132414484)) (node (lf 8412670172896167502018) (lf 7453178242589612261398) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129454063665) (lf 8855464061865049227292))) (node (node (node (lf 1409392645) (lf 981894675969933370) (lf 1409392645) (lf 1409392645)) (node (lf 15369412773) (lf 137999715794980) (lf 15369412773) (lf 15369412773)) (node (lf 6375989319) (lf 891820484265033796) (lf 6375989319) (lf 6375989319)) (lf 3211529)) (node (node (lf 3288473609) (lf 9150539933640156676168) (lf 3288473609) (lf 3288473609)) (node (lf 3557187603) (lf 138002265931850) (lf 3557187603) (lf 3557187603)) (lf 52232909905995) (lf 3187075)) (node (node (lf 10671562903) (lf 9150666047623862812768) (lf 10671562903) (lf 10671562903)) (node (lf 106115691389089) (lf 8781325796003048243212) (lf 106115691389089) (lf 106115691389089)) (lf 1099008066820260004) (lf 954846690732048408)) (node (node (lf 4228128799) (lf 1130507970007253012) (lf 4228128799) (lf 4228128799)) (node (lf 57729259987013) (lf 7453340372176197894166) (lf 57729259987013) (lf 57729259987013)) (lf 64877763379250) (lf 7822320301741961707564))) (node (node (node (lf 188423) (lf 1117015860944044090) (lf 188423) (lf 188423)) (node (lf 32438747504683) (lf 16845176874) (lf 32438747504683) (lf 32438747504683)) (lf 101553310987325458780586000) (lf 3178773)) (node (node (lf 5570256915) (lf 1080973869248757832) (lf 5570256915) (lf 5570256915)) (node (lf 1098979476296204436) (lf 828739306377019400) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 14832853205) (lf 112157031759883)) (node (node (lf 101715094462613) (lf 1103472077786349576) (lf 101715094462613) (lf 101715094462613)) (node (lf 5570650179) (lf 882806691430170636) (lf 5570650179) (lf 5570650179)) (lf 13282160193960349040712) (lf 1116976278525526040)) (node (node (lf 14966579351) (lf 137998775959574) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745161) (lf 855785095008075808) (lf 57730333745161) (lf 57730333745161)) (lf 991351) (lf 1116987273641771052))) (node (node (node (lf 614411) (lf 8412634137495366893632) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 134703463465030) (lf 97318390243469) (lf 97318390243469)) (lf 1744981) (lf 3195179)) (node (node (lf 46732801187861) (lf 981901273845153876) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515673) (lf 1071957875511640072) (lf 1515673) (lf 1515673)) (lf 14967070927) (lf 9150359763266782461976)) (node (node (lf 85232590831888008332066826) (lf 134699302060040) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926090784102505085681668) (lf 792714903646765076) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 62129856929895) (lf 900805694226759708)) (node (node (lf 106113677910169) (lf 1130507970409906202) (lf 106113677910169) (lf 106113677910169)) (node (lf 120410416455883) (lf 891800692518862880) (lf 120410416455883) (lf 120410416455883)) (lf 2056413) (lf 8855337974269622157364)))) (node (node (node (node (lf 548883) (lf 98963160875060) (lf 548883) (lf 548883)) (node (lf 6644129827) (lf 1130525562998865952) (lf 6644129827) (lf 6644129827)) (node (lf 1062962225558880396) (lf 107764488208452) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17248952513)) (node (node (lf 647199) (lf 1116998268758048832) (lf 647199) (lf 647199)) (node (lf 11879686289) (lf 1130525565414785092) (lf 11879686289) (lf 11879686289)) (lf 53332287332425) (lf 3342667)) (node (node (lf 7822230220957885309074) (lf 9150612001129799385178) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362592287) (lf 7305577262904345001996) (lf 4362592287) (lf 4362592287)) (lf 7181475939) (lf 8265042148516679974936)) (node (node (lf 88521223397525) (lf 1130525561656688652) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412670172895966150788) (lf 720658409120333846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 140753663541484) (lf 1116978477548781596))) (node (node (node (lf 4630814725) (lf 1117002666804314170) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682631049348) (lf 1130534359360454692) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14966972619) (lf 107759119564868) (lf 14966972619) (lf 14966972619)) (lf 3326217)) (node (node (lf 5436219409) (lf 9150566955237920948296) (lf 5436219409) (lf 5436219409)) (node (lf 1466515) (lf 1130534361910591562) (lf 1466515) (lf 1466515)) (lf 51683154083866) (lf 85768752300043)) (node (node (lf 1253401) (lf 1117018059967381604) (lf 1253401) (lf 1253401)) (node (lf 141300197695649) (lf 828750301761896460) (lf 141300197695649) (lf 141300197695649)) (lf 61029942616135) (lf 9150566928849641881624)) (node (node (lf 6375596059) (lf 1130514567077117972) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 7453205266386399789082) (lf 44535120453641) (lf 44535120453641)) (lf 2007219) (lf 9150503889449974857772))) (node (node (node (lf 79791760533807327459983364) (lf 1117018059967332410) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 1130512369932877872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 6107603027) (lf 3277079)) (node (node (lf 14161191059) (lf 954875278034370636) (lf 14161191059) (lf 14161191059)) (node (lf 12819308695) (lf 828750301493461000) (lf 12819308695) (lf 12819308695)) (lf 15101305037) (lf 125351171489803)) (node (node (lf 720660063086346376) (lf 1130500272620437512) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161584323) (lf 1071957875780075532) (lf 14161584323) (lf 14161584323)) (lf 58830516477995) (lf 8043591149838238384156)) (node (node (lf 53330676293663) (lf 1130507970141470742) (lf 53330676293663) (lf 53330676293663)) (node (lf 110514207752328) (lf 101165807829024) (lf 110514207752328) (lf 110514207752328)) (lf 66528440295513) (lf 981883680853540916))) (node (node (node (lf 81000833945388945089052676) (lf 8412670166292385923136) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129753983254668) (lf 16845832272) (lf 129753983254668) (lf 129753983254668)) (lf 48384216547396) (lf 3211569)) (node (node (lf 117108257235091) (lf 1008922871609426004) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622837) (lf 891787498379329544) (lf 16711622837) (lf 16711622837)) (lf 53332690018337) (lf 8855247886883911794712)) (node (node (lf 120407194837147) (lf 1130484879725854732) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747289283) (lf 101165002719252) (lf 117111747289283) (lf 117111747289283)) (lf 7449960551) (lf 8043735265026314502172)) (node (node (lf 123705863938201) (lf 137999044706330) (lf 123705863938201) (lf 123705863938201)) (node (lf 113263389532354) (lf 8781559994178788212768) (lf 113263389532354) (lf 113263389532354)) (lf 2007277) (lf 8265096207105371308084)))) (node (node (node (node (lf 1597573) (lf 1116991671688314932) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 1103478676735262756) (lf 55528894275619) (lf 55528894275619)) (node (lf 1695823) (lf 111063023091786) (lf 1695823) (lf 1695823)) (lf 3195139)) (node (node (lf 1695889) (lf 8412634141893413404744) (lf 1695889) (lf 1695889)) (node (lf 12953460881) (lf 1130534361507938372) (lf 12953460881) (lf 12953460881)) (lf 48933972287513) (lf 3342681)) (node (node (lf 1237015) (lf 1117012562409242714) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 8191020978444014092300) (lf 12953575583) (lf 12953575583)) (lf 1876069) (lf 9150485864056349065240)) (node (node (lf 720662262378037388) (lf 1130491477332590612) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217785703672605851654) (lf 828759098526138390) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140753663541424) (lf 864785690750566444))) (node (node (node (lf 13221568645) (lf 1080980466318344250) (lf 13221568645) (lf 13221568645)) (node (lf 1515697) (lf 138001460477994) (lf 1515697) (lf 1515697)) (node (lf 16040845519) (lf 108858631192646) (lf 16040845519) (lf 16040845519)) (lf 3260685)) (node (node (lf 10805715081) (lf 9150593976835685220424) (lf 10805715081) (lf 10805715081)) (node (lf 29140413874196) (lf 134706147213392) (lf 29140413874196) (lf 29140413874196)) (lf 122610245066907) (lf 1116991671687872523)) (node (node (lf 18143619768329) (lf 1117024657037197414) (lf 18143619768329) (lf 18143619768329)) (node (lf 1153027620231119008) (lf 720652911562194956) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 57731273498697) (lf 9150593950447406153752)) (node (node (lf 10805829787) (lf 134700107366420) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852101) (lf 101165405175834) (lf 48933703852101) (lf 48933703852101)) (lf 1859795) (lf 9150539918246993887276))) (node (node (node (lf 13490004101) (lf 131948912394298) (lf 13490004101) (lf 13490004101)) (node (lf 1417261) (lf 138000521166896) (lf 1417261) (lf 1417261)) (lf 14698586323) (lf 3244315)) (node (node (lf 14161240211) (lf 9150593979034708475980) (lf 14161240211) (lf 14161240211)) (node (lf 1564823) (lf 101164196904968) (lf 1564823) (lf 1564823)) (lf 14832738461) (lf 1117024657037197319)) (node (node (lf 828750302635262088) (lf 1130507969201946632) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 15235342531) (lf 828750302298767380) (lf 15235342531) (lf 15235342531)) (lf 58830449360938) (lf 9150395794262824747036)) (node (node (lf 53330676293657) (lf 137998776270870) (lf 53330676293657) (lf 53330676293657)) (node (lf 1663051) (lf 1071957877122252832) (lf 1663051) (lf 1663051)) (lf 17181909236) (lf 8412580087702768582708))) (node (node (node (lf 95118293049477) (lf 8412697187890150195264) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 16845832296) (lf 7449485359) (lf 7449485359)) (lf 121510330671253) (lf 3309887)) (node (node (lf 86321931657349) (lf 1026937270118940756) (lf 86321931657349) (lf 86321931657349)) (node (lf 16711622809) (lf 74773770665992) (lf 16711622809) (lf 16711622809)) (lf 53332622901280) (lf 1008889885857628184)) (node (node (lf 119857371906203) (lf 1103472078054785036) (lf 119857371906203) (lf 119857371906203)) (node (lf 125907840344261) (lf 882786896731209748) (lf 125907840344261) (lf 125907840344261)) (lf 1966319) (lf 8265123215508996046876)) (node (node (lf 106113677861009) (lf 1103472079396962336) (lf 106113677861009) (lf 106113677861009)) (node (lf 1679437) (lf 101166075953188) (lf 1679437) (lf 1679437)) (lf 7986864223) (lf 8855392017465150701620)))) (node (node (node (node (lf 872488965) (lf 105560230330426) (lf 872488965) (lf 872488965)) (node (lf 12148121765) (lf 1130507971080994852) (lf 12148121765) (lf 12148121765)) (node (lf 7449747535) (lf 130854232637520) (lf 7449747535) (lf 7449747535)) (lf 3293443)) (node (node (lf 1140957193) (lf 8265096218100487585864) (lf 1140957193) (lf 1140957193)) (node (lf 1080969475564863632) (lf 138001997561926) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 66526963769369) (lf 3162479)) (node (node (lf 1252017190694215686) (lf 9150612004428334268512) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 4362584112) (lf 828744804203675660) (lf 4362584112) (lf 4362584112)) (lf 57181383442468) (lf 8855355973274968883224)) (node (node (lf 990879889489035404) (lf 1103478675661520916) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 113263121064130) (lf 101165136740374) (lf 113263121064130) (lf 113263121064130)) (lf 974899) (lf 8043645201829859950636))) (node (node (node (lf 11074183301) (lf 1080983764853276730) (lf 11074183301) (lf 11074183301)) (node (lf 11879620745) (lf 16844980266) (lf 11879620745) (lf 11879620745)) (node (lf 62127843418185) (lf 130849266532432) (lf 62127843418185) (lf 62127843418185)) (lf 3244303)) (node (node (lf 1543675923) (lf 9150611991234194735176) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319140) (lf 1130534363252768862) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 9224371956933029609626) (lf 105559961894923)) (node (node (lf 48929945329673) (lf 1103464381204840456) (lf 48929945329673) (lf 48929945329673)) (node (lf 4765294659) (lf 828752500785184780) (lf 4765294659) (lf 4765294659)) (lf 66528037642341) (lf 83569998086168)) (node (node (lf 10671579287) (lf 1130488178931875862) (lf 10671579287) (lf 10671579287)) (node (lf 48933166948361) (lf 101165807517728) (lf 48933166948361) (lf 48933166948361)) (lf 2040053) (lf 1026915280154820652))) (node (node (node (lf 900803498022609028) (lf 8265042170506912530496) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 26941055082509) (lf 1103512762401538096) (lf 26941055082509) (lf 26941055082509)) (lf 1728707) (lf 3211553)) (node (node (lf 46732801122323) (lf 1080976068271980620) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416622745) (lf 909828288926007304) (lf 12416622745) (lf 12416622745)) (lf 6510338079) (lf 9150287705672744402968)) (node (node (lf 50031738724379) (lf 134699301863432) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 738671708118220820) (lf 46734412161093) (lf 46734412161093)) (lf 15906676941) (lf 8412580074508629049372)) (node (node (lf 87046201075363972785569808) (lf 1130493676758532122) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 99740291179273090748661770) (lf 855771897110446112) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140754200461496) (lf 8265042163909842763828))) (node (node (node (lf 918820095555379332) (lf 1008911876493148224) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1450033) (lf 1130512370872401982) (lf 1450033) (lf 1450033)) (lf 9003002017000365523092) (lf 3162439)) (node (node (lf 117108257235077) (lf 1080980466318491732) (lf 117108257235077) (lf 117108257235077)) (node (lf 32439015923739) (lf 5682263784414951669772) (lf 32439015923739) (lf 32439015923739)) (lf 140752589668572) (lf 1080947480969297944)) (node (node (lf 18143888236565) (lf 1103478675124649996) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377247941) (lf 1071938082557460500) (lf 125908377247941) (lf 125908377247941)) (lf 1974385) (lf 8412724189696705167388)) (node (node (lf 7084274890716363292816) (lf 1130500274231050272) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 44535388872717) (lf 122058139484202) (lf 44535388872717) (lf 44535388872717)) (lf 7919747166) (lf 8412724202890844700724))))))
set_option maxRecDepth 524288 in
private def p25945 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34944f64d4d85c627926a4c5e70bc2070465981771936349c18c8d4900d2067c66f8a4a9a9332cc2d485b51a920a6419282c1102a15dc4078d4b8ad632826a4c1c10bc626046748d270675326e0e0827f0012326c18c4cfd816633f26a3c1370266265c674896e9a8b27842a689ec98ab31544a14d4388820f645534d418bc6179421b8d3c9a7f030c30d4d3d8b3215ea69dc27f0012327464dcc9b0aed332604c857c9967032c6644995812a32ca0c2cd3b030a25bc0bf8972830b06140c089949a77265c4ee818312e934e650481a513a9348669089bf0346270269bc1a113f6068c0d289e11982271a69ac5e1147a31c451d4d3382660462698c0a7014224ea697c6610c531a943144d2d826e076230dc0470c3534ae05780929a530a8c1594d2785c60c62692c5e118e22a72691c0ab014e2512655c88b0ad632aa30dc0930c7e186c32681209a4306940d589dc8cdf199c3378286829700cc0a54d1f8d5218ca65dccbb050d14c629886029a3b00ec03e4d1b83ea0cea68cc03d0101345e1d98a409a2b028412f82869a2700c403e4d118ad22142687c42508522a62686c63f0125340e35286829a0313ac2424cef859e29ca4c1cce913fd1f162f08425085229446388a4e8c8715341a184a907c50026650864319ce33b400481a106320b8c525898304b617942f185950f8a16142c18ab48f8b1f142b787c88c2b16143a0856f0e8900266508ced0c8618540dd8cd506320b5c5258983063617840048417083e10ac04d81fd09d62ac230ac5e3059a0cec18c82d70392292c13d80651306096c0508a73139a10ac02380930c7618543368cee8013019412d80a1001133fe6388aa099f7107c51f4cf3809a000c08c42898512024a678c06d050a19d6319866f8d5219ba321ccf1046633c46508643034207240e281c1037608d44e6867514951a7e34f80928ceb341433a4ccf8d4a1932655c8910ade223234fc64d0d4a18fa33ac953008e09dc0538a0113ca33cc09b80c3199d190e6558cf11942178c18c809b06360cec16b8ce919f6095c34f42898c860a24310c6210ce91a7e20b85e50bc617846818087011a33fc68082850cda185434f8d0b086610bc2ca8d0d0356275c4ea85850a9a215c0b089149a1b27bc4f689eb0b0a15342ba852f13e5342e68489f1036626fa684c1ab035e2762681ca4b1a0a105c00482351a05002613b85e1050a32f43368009008e012430a89c713a6199463882511a0f15344ea4d0580c601944f04d03815e029c4b04cfb807617942da85b30b6216a40408cfd05820364117801b06e21492678cca10bc633c418c831b059a0b5c655833b013633a467d8a35139a292c4f2827b0356018c20b8047197a02bc5374d0193c606ac4e54cff93c206ac4e34cfb949633ec50e4cfd832a32ca67dc259146933e6353864a99e332840d081c9038a07040dd8ced00ca09ec6788a19138a277c4fc8a29015610ac6698137143a08ec4a4499b82fa05fc03e8039133533c66508ced04f601940dd81c50392068467889ff139629642158cf719f2253a669c04719a533e611d8a4a99ef011c01180a5026e33d60268093197332e43124cf1994233b40dd81c50392068412c82cd19e202ac0578a0c99e309ec0328cf10cda185431d8cf3939a29cc023842b012533c613d8cef850e16145374ced859a28d232cc6a10cb132ae2f18095016632aa675c1ab023133a60c88cd899cf17941364ce58d4e19fa671c41b009206bc049863f0c361a0c1ca4ce18d5218f266fc1bb06520c6266ec65d03b5336e18c809b0636105c0ec80931972197266cc5e102ed335e30a8625009933560dd83270631334e0618cd18126333e31f8ccd8c36332e326811a999307046534cc78c961a9c3124cc58a1e1542661cc71091933062f08cbf81a205ea65ec2851977024c3368cb98d4e18ea65bc5e1015e0a1433686150c76024c20c841b195d32d60be817f030226f44c88cb3807201f2658c5e1084e108c657caa518e22aba656c5e30b520ba42ec4cab86760c62654c5cb0c01329e2f0817a994b171c2e84ca38696179c2f1839f086613fa650c2cd14f5327e2d98488993b15f404c8318993717942f18c998532166264bc5c306ea134c23c45db8b86176a64ac44509e9324e0fb8c91852e0cea02cc05902a9323e0e984f6830f057c0c34c8d8b8e180a645c5c505560b022ebc5bf0c0e175a644c5bf05d61772643c44f095d32162e1845509aa03ec23d4c8380ba0f4a640c60b0b7e0bcc2ed4c7f8b7e175a63ecc790b7931ee14e809a98f3006428a45ab8b6216ac6284c778b8214942f9847898eb005400c838898e70aec066810a87db0d4c1f64c71885a0d4c1fa41438286032408548d991b231c4299853f11c131c6472853511bd236646e88db0a722362637cc6f15ea0eb457845df8c12177a637caf315ee0ec45774c6d812e02641004af387820eac579414b816e052c02f4c6b8d0a31a6350864e98cf10bc1fa4c658b1e318e21b809a98c3133c2084c5f8b6e121a62ec14301920432104c4cf0829080e10480950405316e2df85da98b302ec14f4c578d4e1a421f6c42d07d931564ae84a912c9314e2d985ad18a3135c2fa4c4f87b212b2626c3d90aa9312e1ec84b282eb035c0ba4c4988b2116c00d4c478b3e0aca622c28304c1310e21f844511ad) (q (ReplayFast.packedGroup 6 0xc745458d8f083e109421486489b1f18c468281a1008a32ea6c6c5e30bca33242c84d8b826e356a687cd0f154a10845574d899512071c4e74d878c76024a6c2c00500a135fe6c08275146d35f61d7844a90770bf441d4d7b8bc2108c2138a8118e229fa67fccff155535c66b88a8e8bef0bfc1a3c5f7068d0d262f08349140535b62a6883c8693282417e854d095220f21a3c3470692169a6b4c5e1084a10a46b64d27837a07245014cf384ae093a34fc0450d3d333631486709997030c0318d68998705f46934cb9950a0f0c5434053808a014a4ffcccd0cad1a7e011804c8cbb15f453046318386330404c865d0d3e18c4215857d19611a7e2f085b300ca019c6618a3c8c6333cc0db81c1034201143188a3713f6029409b89ff012618fc34f86a50006332a4ffc09904fa15f4524469f99e606dc4fd8137014a335a318ccf3036e070466081a1008a17846bd869f197204dc5008a031afa265c13c801f0196024c0bc863b02fa1a9c318806d04b627fa34fcd7b19e607040d080451afe000c6a8811904f21a7a6c1c04519e9360613c8273149935fe0e081a1013201146bd8cd70126344e13c827b1a25335e0228cd69afb25d46a789969af706dc6b5c0a50152283232eccf3036e070c0e081a1008a2a245078a43014a019413c8d7b012618ec31f86a70d4a19743268d6b063a29cc11b8a589af7070c2f08d79155631c4550841b156135e604c84250afa2afa6bbc54d155535d613e8a4893ff08dc4ff4d73863a0a2a517ca2f046629ea6b8c3a9072d33ce66081c313b207044e78cc90bfa276a328c0450c5a19446794d6f885632c26b6ca0918e2281a6b5c1a1008a178409b811903b202f46b54cd799ae18ea6b5c17d02f135a60b28d5b199e195a670c0130126338430b466b8d3219aa6b3c9f505fa2922344c3f514a10c560d68063062919de33c8688862b0c540b286770d32196a6b2ca3305fa293265cc133197134be69781d89ac70b3419c4d6185fa05926aec045013e35726afc13313493576036804f0c6b18a431a4d5b818604626acc2fd049d355e032824e9aab329c065819e9aa706dc0cf4d4d86160c7a6a5ccc10b6a053465982d89a8f011405281a51a4f076408c8ccf0cc134762f081770bce329c065819f00d233046a38993197304f44e046398cd61a6431c49f3816a099c68e47c9875227a23e1c0931972013a332c44f093211c2325c9e71982273a323c9cd198227922ecc2a3056903a607485d90c8e192c66087c3149a273c0238665140606944f9809903862a2451b87c91a2715f454547c988561f224f9ccc10f86273c3328a03034a011c52685e102f6006451b89f315161f2420b842519ef0fd454047c984e6019405587c893e716cc42589df886e26fe21a848c9097178c2f28d3c8f93212c65d46658f8629342f081b702f605dc67480cb02fa26144d380610142009c03686310d4e19943e4488b9516212e2c28a848f9326140308a4d146e09cc128820b143e08cc53147c3998216d42f282d904660b8c135879a8f7f161442b47a385460c1a3cdc79b06161e8a325c6470bb203a44f385e30c961e6c18586fd0f45192e2f2864b04d51bf617183348c8f17644458d3b13c5176607486470bb2070418c828d05321f242bb8d4b0f85176607486470b52178c37e828d064a0a643e485d913e61f0c29c87ca8dfb03a43238319039227c40e289bf0342337c4ee8231047232744ef894319422784682842b04f633da323c6471a92279c1858d490dfa0a341488577195627d237ecd4913ce191c2d485b10bca0c2c3d182990f9208c44f985270f8614cc3df46478b6a1e6c148828d10ae191c69385a90b6217944f2823d05d227cc29388590a7e212a323c31903821bf2074c0e90c8e353468981c106320a6442b88510aee352a689cd4d0c8e03a437ec9e519be27741738243059e344c37e4d4d8c8e03a42d485b10bca35244f2823d13be149c425821b05ba1f426a4c5b51a4f330450cc23705b1191e07485a90b6217943238d270552352416e82330fa22864293821b109535261548d4905c6207a6a4c5e30bca0a0c2cc88569a4f27944f189e104b208cc4ef4647911627844f282e719aa0b3c32386fd13ba344e4df81371285222e0e08c9b1a4e292a442ca63046608dc50f8259149919266928a80848f2a042128a8a81d303a4123830b0c92192e11989e48c93277c4f285a90b62179429382e305ba1f6410d8884848f0c24185824704660aa666085b505b1091e66085b505b216a42d885e505c60ba444985271116171c44285350ba103a6181830505520a8c123864901d235244a189e50c8f090c12089e304b2277a074c25713ce255c66089cf1a9a26140588d131a9e06444d38a03026233044e780b11a26064450181a51a9e269c02381190c961a9c32380e9005a08d450f4d4d84ba096c50f823f149919262f08d4d13ce33044e78d53140606dc0bd8ce9019626144d3809f026619226a9ccc1139e029409b8648998306fc66046499aa2011412b804d0c4e1aa432480e9130a097412d8a1f04622932074c5e11a9e269c074817d02ee05e404a801500f9353e2f08d4e9aa3178400f8021130a269c6a7c0cb032605e26a6c04500ca35246a68319034207140e481bb137e27c44ee80a5026e046432786a10c82024c2138423083a) (ReplayFast.packedGroup 6 0x18f4354865502ce030c14489ce93a3045c0a38689199218c468281a1008a058c4e880930c9e28560e489f9946e09ec545464f8c62068404c80450bc2072c650827b13f6271c52184a90b5228f432783f50d420cf41a68685072a0ea451c49d1828e068431f86a50c9a190c26c81c91a4e1f162d48d888c8718fc352864d022e18c40d0804503960b345008d8b022e02642f089d9095227541fa87c5069a274208bc1470d1233243188d050342011408b81c51b1228dc545827b012618f4354868d1352190c54049a98c62341434481a1008a051c6648a8b146e09ec04980990bc2266e1fa87c5069a29f20adc3930b66056c4cd81b9037a12324cdc6170392185c0e28820930f185c0e282cd0d1219263188d0503420114049863f0d4a193450085a91399185e0be81470d12332410786311a0a06840228a371516280c13d817f0302024c4d389850c7a27cc4ca86a9143e095c30b86670c91207e0de8820828f0e4c66486311a0a1a240d080451452024c32e8147037206f440f4979812618ec353862500a1197666486310132178465883f50f8a0d344f441478c62341434481a1008a332451480930c7e1a943268147069319745244147828e18c46828689034201146648a29012618f435486670caa083c17e8165001a093c12b899a830b0fdc1f841478c62341434481a1008a332451480930c7a1aa43338655012a05f40a38349030a25e417e89dd02d60034060824f1352095c4bec03d00f925e64fd817f13390d260a3817d0c62341434481a1008a332451480930c7a1aa43338655041e02544be82fd046205ac1a4800d130e093c12b807d12f20ebc4c6497d82fa18c46828689034201146648a29012618ec35386910c4a083c04a8a3f13f60ebc0c0897d13e600e403f8a1507ee008c22381d3009d051e3188d05199228a434481a1008a024c31e86a90cce057c107863f0d4a08c41a4815d02fa19340a381c713f232dc4e08d33132d32de0bf85a9132527e63188d05034227142d4897513f632dc4fc49c5938e25c44e28cb7932a28161058cf28b53011409b811a869306044fd89f9041609741274147841e3324318823102fa0c242f385a90b66072c1a4817f030232dc0648987140a051c23c836f0035051e06485a90b6a04340898147057d32de4de85fd1369281604c80950bc20fc403f898b0952263a4c3ccc914521a243188d050342010401c89dd130d0d266648a2906121a243188d05034202642f08a1113f6283c4ee8349140a0d341fa499b92f20ed411b8a7692f318c46828689034201146648a29012618f435486550c761a9c312820f012a08c40288003003e008c0b289f9133625e24eec04513b932c63188a2f81d235144fa43e38a9a0f8a2fcc63113c2068402285f88cbb27ec31889e1034201142fe865c945309e46ba49dd8f8a024a445c4d910430e4c40fc5b309191f1631d86a70c4a011401283a900a11a26664842908362ae2336c1371995197652185f9838e362c4e344ab859a29ca144c2cd1399083e04c820f051229342be80088513083c04c85e30bca0a243e28d3d14c10a261078a3304f218c44f182fd1a0a068404c80450bc2024c31e86a90cce0a245278c7114a215f4530854d107a083612a85f9095608321edc27905fa003c008816b07b60952144c6311a0a083c519827903420114049863f0d4a1a0c04c85e114ba0ed41448397067a0d0c3444289813214bc32e420f8132178c2f28d3d051218c468280091afe208410780091afe0a243188d05034201142f18a2f0856024c336863f13ba27ec19c86a505fa207c341854d196d10ae212842a8cdb06f414480091afe083c51786311a0a068402280930c761a9c33685fd148629cc119888b145128be3188d05034201145088a49037a2afc65880930c761a9c3368a2f11170964142420f801235fc14486311a0a068404c80450bc2222c10789f51422359c0dc81bd13b62afc0618cb1012618f431f86a90d4a1954341816b09522abc63883f5154a0cf41a6839507522a5a107c0450c620a240048d7f111634140d0820f19ee153421580930c7e1a943418cb68f930cf41a687c9072932de2158099008a17842fe856f196e06f45048c7107ea281c19e834d072e0ea45024cb7813201142f08aab18e20fd4550833d069a35c2215c5e11ad210ac65b4cf793f606f42fe8a42841f34140d080e9041e27ec67d81b9112334fc4e3420f8342178417e85f90bfa083c44886670d5218f40498d69196f10a40de8cfe995731c455548918bc6179412982830b22215a107c5e1107a109425580930c7a1aa43338255041b083c10685a691173414410cd271406279c54481b9139e030c0d08d7b0c35192651b86311a0a026402285e10046082c0098251067a153467b4289813236342bd80090512192418e888a8c93363404c857b0012178c0e68339051219246bf86311a0a06840228821196e2ae2410c6311a0a0684022856d1979192604c857b11160a0c04c857b0c62192440f8cab1acd192604c857b0ad2292412c8a2e8513178c0e680991b1a15ec00483390c621784144864910f22084448824b1492278451b85fd02c6057c52181c7138e221609b8d468c930c744428a36851302646c6857b001235fc2f181cd067218c40d080450c9234141448821112215cc6b38a8a8c93))) (q (q (ReplayFast.packedGroup 6 0xea454942ff814e027c4c042478d221122048c0070bce17842f282470692091c2bd80910952001c540831918f6178c2f28598848f024425485b3086a10c4123848c8123083c00385e70bc21794048827905fe10c41a4c3f107ea026c1a683e108290bfe17f857c868f01141d7839885ff018c2548aa7015206bc022841d012618fc35286830c7a1aa433386550c761a9c3488625012e10d454c83af068e093c17f8165001e0e521a3c0451b090bfe0be85e70bca095c17f807d010600f420542ff954e10744c5806b09b6111a048c4a9012234d2107c15f02c60d1c10789d9000e0d245448319063622145078cd514e5083e2f282ff041d0f8605a884a841f083c254834702c6057c00385a915020c6418d8885141233545354347868e0d246778a8886930bf45214347841e1794254824705ff178421883f10bce0fd41a68415000e178c2bd809b016a1662123ca81059e29aa107c2fd028e0bf404841178166026a048c4a9000e179c2f085e5147a10c41f883f5067a0d3420a8091147e018c05483af19c5024613a809b016a28ca003c007037a06e42d98486800f35ac31880990bc2045c00389eb18e215f46584007822e18c468281a1013201140488007037206ec0de85f90c9e024c31e86a90caa199c346857d0bc2091c6388971041e1924061816b05fa0bfc5448a81068e0f8a107c9db041e2a2a123c9d3147629fc107c0c303030bf40b54007812218c468281a1013201142f081810392071c2fc8cc9000e10ac638820f06921954354863d01261f1412382fd107a19b42b98a108693059c0b480c305fa273a107c099022e0d22003ccc90302072404881170bc20f84003820f18e2091c17e883d0ae62082107caa51a1e107c692400787c2332404c8117030207242fc81c70122083c3188d050342025402285e1012618ec31e86a70d52189432a86670d1a25d430b8c710c92030c0b582fd14062a0465c813707c6001c0274649939e27541ed83e28c2f29fc17e861687c3332404c811703020d260e485f90d120d220c0c181199202642fc8ca104f633b20c0ccc9041e045c32780910c6234140d080450126060416681c5194218c468281a1008a024c31e86a90d1a02442f08a3507c231c4324800f01860f8c4ea43e1822e29a20c0c63d0d521a3433386551a0a06842f0818102d2059c007897105fa29fc5458c7107c62a020c0c1a1012a17840be897112ea261c53f8a0318e205fc0c08a81134e26142a6803907c20fdc03f49878bc20bf430b883d18e217f46bb497594222a2c65a82fd04ae05ac006824e92e328dc52181cb8bfa29220aec6450125024608b820f0c6234140d08099008a178404881bb037a056c2fc81470c9e024c31e86a90cce33240ae8c710396190c2fe8aaa8c870bf4106c54d041916a64ec84a913a9072e55f84a90511057611b8a688123045c0d080990bc2072c0e481c7012217e42d48643085631c42be824705fa1f14336815c8f8b276c21289d48cdb0114336442b838e072408b86311a0a06840228a0713a610ac061813713fd190e2be86888bf3344c51b857d145116a604881cb038e072408b86311a0a068404c80450bc2024c31e86a90caa199c2158c710afa16a42fc8165001a030c12a8d0713b517e60e585a90c7e1a9432681c909b206840b182fd0f8a280a2d4c63f0d4a19342fc89fa8857274c51d8a7f01863582048c1cb038e190c664809102bb10ac5084091822e1a24048815d02be05f410786311a0a06840bf81811042107c2128d2513aa26bc4c589f3132a288c12b820b049e19a4352864d0b512086144881f88322ae2344cd35084a2922321c1cb03923324321865d945227e2321c1cb039233240af817d022e083c3188d050342025402285e1012618f431f86a90d4a1954333868d0c9a0d2430b8c710c8628446938a0907b615341ef825307ee01ac12b808312e9190e0ae815f02fa071c10786311a0a06840bf81810b52264c4b889f31389185e0be8a0702fe06044d6898913e626545028a20869318c468281a1008a024c31f86a50c9a0d2451b41cb822e18c468281a1008a051c327861703963324650827b012618fc352864d0c8627646c58a0e8c87045c0a386310c2e072c6648ca104f6193c68281a10bc212a432e8c711412190c4ea465d822e18c468281a1140e274c321c13719a5185e08b864f028e18c468281a1008a17840e2815b05fa09e404986430c7a1aa432a86671992059400682550c2e2a8455f8c711aed185e08b86168c9f02642f0857d1ade2a846bc8caa8c8705f408b8147038a056c13c82fd0c6234140d080450bc2024c31e86a90cce33243218aa1157e283c638817f03022aac4da898f0a9a265412b82528c87056c30bc4a90bfa0a262f08cae82b7178453f8a8918e212a454041479a6a12a452141178c6234140d0804519921a2408b89f513c2197413d8092822f051c66485e10512056c30b883d022e072451b8a8b135215345404117822e208230bc28902b6045c0a381a1008a185c32181c91a4e19b44e746438512045c3448cc90c6234140d0804503963284321809304f6193c06189c68c870a2432146178512045c3448cc902ba185c0e4864f130d0a2608b881e82b7056c08b81470d1233243188d05034201144e88289012628544104289822e051c3188d050342) (ReplayFast.packedGroup 6 0x58601e807e82b7178c2f385050122178455f8a11149213c441d411b808a18f431f86a90d4a19543418395035a0244031800f068605ac17e8a3c8123046c4ba809102b605846a0800882c3046c5428163023615f4318841f0c8a0024526827702c119160b180910bc2001c27585e70bc6191408d81630afa18c420f85f902c1191666f850882c30584048811b00c6011453f8483139e2a1c06181ab027633420b0c1630236056c0b0884b00122a120b0c15b0bc20244003816309d613b408d8063008a106c1d7857d0c62002451b8a4d04f6161422586930d2a1a9433c86830c8a0e64049816104a5185e0ac81a31a420b5c501415b82c602442f0800709d6179c2f1815a8a63337c542420d8bc20fd20b1c11b012210cc21b816314fe0024003811b012210cc3e281638236024421b8163150a0024003811b02c62a1418c832514dd058e08d8091086e18c4217841709b2018c02285e30bca083413d81630b2a00245408a4d0a9a161442b8161012618fc35286830a62083a0b1c11b012210bc0b186171501058e0b1811b012210dc318820d0bc617942a688510ad6163c42b4163812210bc08d800702be058c4e88a810632337c16b831b141222144ea49d1882e018c08d8091086e18c4106827b008a05844e2c0930c7e1a9434183af13530d0c1ca49879a22214a106c11b19da28da08dc091000e046c04e80a9041a026c1a2c4331539083608d809d000e026c048842f023602a40448091008a19b45538343147e08343548681068a261c1cb434581520ed455a420d8cce083208dc091000e178408d83d7085e13ac1a289a9085634944dac5e30bca107c69e828893530d142f08091000e046c21784eb0bc61794214841b157210ac69e464f8776111a215c5e107ea0d341f885e5013602d4104434582361784048842f07ea0d34638800709d60fc41fb833d085609e403181ad008a024c31d86a70d2218fc3528683068a13b46928a9f0786111a1a2c04506920e5208dc11b082e0d142be8aaf083e2a9a1a2c11b082e109420c857d1571046e2158279035a02440318045012618f431f86a90d4a199c32683450c9e083454c848313aa030c08d813b1551193e1a2842b04f2018c0d68045012618fc352864d0122193c2be8995808a2654061811b02762aea4cacaa50906276a327c433086e2a921a2c42b04f2018c0d68045012618fc35286830c7a1aa4333809109b2193c1068993068a0e524c9c3b315510d161a284ac841b0bf413c80630419263e01d80848c9f10ac13c8063035a0114049863b0d4e1a4404880070bc2193c55784370af613ac2bf8aa709da35f2327c42b04f2018c0d68045012618fc35286830c7a1aa4333865501220f6c3278989808a19b41ca83b30afa2aea336c4371571193e022866c88570244215864f07ae34d420d8a3e8c9f1784003842f09d613b41fa834d067a0fc41fb83d71a6a28e432783a90cfe1a9c3488447147d10ae2158989083e10945534989885609f40d6809100c60114049863f0d4a1a0c3268a3d104225c651d8483138e030c08d813b148120861a1864e8cdb0ebc1ca464f808a345c1ca4643808a295c4e5813b023d15ce2f385e10bc610cc0ad84ea885702445248255886e15f20adc509028f02ec04d40918122051c0ad8643002212ac54440118856018c0d682fd0021094e2f185e50b0a16542b78856802317846388573157e2a84214827b008a024c31d86a70c7e1a94341863d0d52199c3488ab10022094c2978abc802309ec2f0833d00220fcc12a83f70ad21122321c147148515ce2f08c7115420ebc558415b828e056c215c0a91561056e0a38aab02b62a2404881470012001c215831882b702440a38abf084a018c02281ad04fa024c31e86a90cce190c5214147812215cc0a3866d02b602940548a8512e200220adc147012215cc336863104f635bc0d78063008a024c31d863f0d4e1a943488683104200240ad864f150920860488d6f00c606bc0a385730cda18c413d8045012618fc35286830c761a9c3488821131d0d1e02285e1075e0d1c2b38988931f2a144c5c2cd14dd262622483f7072a0cf41f949878a5e2ad24c2c5fd157125d605280a701522a1452a897199be2832410c5e118e2001c32787c594fe0c641928a688cdb06bc03185fd0cd91a261a680b5082919b633680a9157119b613c8d6f008a024c31d863f0d4e1a9434886830bc231c45528d6f1572193e02283af0bc2136c1ca8447067a0fdc1f941478bc215cc63885b3028e28dc324c2d7091918c66508a8a828f02443188147147e35bc03181af008a28a4049863f0d4a1a0c52483470a5e291a318c0a9147d16a600f80708ae712a455380a901222abc6b781af00c6011451e827b012618fc352864d0ae62a0400482d719be16a46c58a088c2f0b3453545738bfa2aba048c09107c310c42be4091812215f2107c419008a0d0c1074253808a083e1d78396812302445558ab1012e10d455083e11512290c1078cef1a11083e0038319075e024455580a9041e018c02285770afe094c1398a5908570c9453942538832024c31d863d0d4e1aa4348866704a50f86048843515420ebc04b84190152083c0318045035a290c13c80930c7618f435386a90d22199c2bb857f04a711241fb83d907f20fec1298a8f131e095c68c4349876a)) (q (ReplayFast.packedGroup 6 0x1aa43338655147e2a14008800f0122018c17e816b02d20034060817d049e095c12d825913662634513884b007e025c03e4147835a2a12062c00f14aa00460078011082e106c20c89b48023003c0628009001e178c2f280c50b2a00440488063008a17840a3865d039606b4049863f0d4a19340c285850bfa20fc0b182fd06e90616062865d00c601140488011001e178c2f28595028e072c0d680930c7a1aa434686670caa18ec353862502b217840c241cb8bc218c453f8a370b0a31c42154185851229246b383db068a20fc21f83dc828f003c062801100c601145268a4f14c206b413e80930c7e1a9432681470bfa29620a3c4830c850316008800f018a212c16681ca818b0044007809100c601142f08147109635fc21b8431086a20ec54c8aa114fe031451d4147801e046e52784350af90046007811b0012003c2f185e502361654048820f002206b40a386308023046c32e8091001e178c2f28595041e00441d78063008a1784049863b0c7a1a9c35486910d1a10e43188a370b0a0f8c2248185150110e608d865d00c60114049863d0d52195431d86a70d221894048800f0bc617942ca820f00220ebc003843905fa0d1221cc5e11492161422585fd09da13ac52141478b0a051a08dc00f1096004600780910bc2178c2f2801100121654107811b035a20ec3188a37085e1614215ca810a9a245208dc091001e004400485e30bca1654107865d075e018c02285e1012618ec31e863f0d4e1aa435286250caa1a0c08d834505fa18c42c289150ade0e621a2c09100c60114413420f8bc23594530883d02b715a441f411b8bc617942ca85e1146e28cc5248585122a17f42b78a43041e10bc51e4011886e004441d82d71a11004621b83930b661924218800f00c601140088d81012618fc3528683075e011408d89a91501004621883af0021051e2f089150ade2442063c6250d4e19fc1ca4011801e018c0228a33146e09d408d8092801f001c00784170022051c2be8d6f02b618c421280c682b735bc048800702c615cc54e41478022105c2108427018f17845588aa7085613aa008c4170836107c20c857d0511003e063800f035a14c430b400f818e018c022800f0022337c16b81470afa32840ad8a3e828f018c0228a3f028e056e13d80930c7e1a943268045141a362c4eb4011801e031c0488063008a00442be85f9012618fc352864d150a26142784011868a00440a38a850bfa058a0a3cab9002310d454e400f818e262c063809100c6001c02285e1028e15f432e80930c7a18fc35486a50d1a1a0c542815b001e0044275842b0872264c1a183e31311056e06381470afa26120a3c0c700c601140a3815b0cba024c542863d0d521a34063815b0122018c4108011085e19b41f18aa682b710dc5584147818e02440228147150a031c4c2414780c617842188aa7150a214451f40c585fa0312063c007018e056c0d681470c2d056e0ad800705ae0c641668cdf0612031c2558631030331ec2bd415b818e018c0038045030217e4049863f0d4a19340ad857d09e22a242b98a7e89e3024400385e102c613ac4ca842b06ea0bf441e854d0ae62a621bac04512e1058e2f08aa114862afc63882fd1ada2aaa0adc063008a031c0c085f9012618f4354868d012217840b1815b146e18c453f8c7106ea2a020c0c0c70122018c00380450bc20ebc278857d0cba024c31e86a90d1a003c51b863115120f8c275842b1501003e31f86a50d0618f4354868d0caa02440318007008a178400884eb08560e5421c800f030100460488063157e290c00883e3155513c6063809100c601142f081630cba024c31e86a90d1a056c51b863107c6266c540415b818e001c0a384d90bfa056a0b1c57d018f031c1848cdf059a185c16b816303963284255c063008a28d413d80930c7e1a9432689cd1ab604dc50041cb886a29a20b1c0c705ae0c2466f861700c601141d781631942222c255842f19da09ec049863f0d4a1a0c32681ca87c70d0c1f141cb872a003c1a1812113a9058e2d980c705ae0e4c21b848c818f072c06381ad107610cc53f40c78396031c32e809100c601142f080930c7a1aa43468163146e29fc3188c7108662a0454483758a9a13c42fb883c82c7031c32e8063008a024c0e580910bc2178c2f281630bfa0dd417e883d0ad2163c41f4375948610cc51d41cb839606b41ba41cb818e19740488063008a024c0e5863d0d521a344ba8a890c6210bc540834309e125d6063865d00c60114049863d0d52195431d86a70c4a072c1d7809110420bf4413c16b00060142410ca43085e10e631f86a50d06208451e41cb818e072c1bac23714c5072e0318045012618f435486550c761a9c312839309b210e41d780910bc2072c17e89dd104e05a40b585fd152e05f405e800301820d3402789bd07e604bc02083750219031e0488063008a178421b8431086a20ec0638a7f14762a8454c885185fa09e4062c83d0126153c2fd863d0d521954062816a907706b40d78a88818f018c02280c7012608dc41d827914c520ee11b8a34818f08dc21883af0236298a062c0c7018a169a3e2c6a90d19191605d820089e30f8c51b41638c7a1aa43338655035a018c1448a4907b618f4354868d0caa06b420b80970122018c1448a4907ba0bf41fb83f907f605a454b899102fa) (ReplayFast.packedGroup 6 0x29742158a6114aa160442b411b85fa17845258a7309521e6412c8a1c81d3061417e8181000e046c0d480e90466254a074c007129e17842f2894904d603a20d4c0071a82315208dc007129e25742f185e512d6165408d4185800e252c11d8a34830308e4003823712a5056e4ab823b14c5046e003894b12c20bf42a687be81d309643cc40c7837206f424340938c82024a062c4191a5502462fd82f907c5022e21a809a804310dc008c4350909003e05c809a800f001c048801106320c6c16b800f0116337c6908021085e072a045c00f01160242007c091018a326c048800f0012001c0628cd90632178c166833b03e2026c21b82d70022272c0d98a58801f0314048800705ae0c6418d8cdf0396003c01084371941031604882d700223484685828919be3502007c011001e03a469b854d1a7100862f0800702f602f466c817d1982004401088850366283a010c9c103522762008c09100420044045c3450011004604880210022001c16b83190636178466f80c519b205ec06381cb02fa02f4218837504f63282010c0110122001c16b82cd0632178c0ad818119b232cc0be818500120cec674820f1936022c00780e9134228cc4c0811b14aa00840998249075e3572107c9cb04e6271a0c2c5e10302001c0bd80bd19b205f40488cb306320c6c00780e90096179c2f18cdf039634746a58375033e09ec126824919421bd4370843700f60a5428286f30dfe350c37b41818122001c18c800f0512278413989e3030216cc4ef415b8122001c1668319008a17842f180c519b205ec65980bd018e0cec0f8809b082e056c049806500ce28f20adc091059a011431f86a50c9a056c6af811882b70244166800f0c8d031e2f0800702f602f466c817d012232cc16b83190636011466f81cb1a3a0dd404b841700ca336c04989970042335a062c091059a003c4f24091801e001c02285e1012203144f38a4d0c9633040bd82ff003202f406580c7150231c41fa83f314fe105c218842f07ee28dc32e8631151201940d981850125031e00780c50c96279c2f0800702f6032c4d3813301220bfc6a880e900ce28dc1ed854d0c62031c6c181b31a822a22063c4170af90316048800f008a17840ad8c7107b60d140638087011e0314217820d07e2327c19e834d07ee33044f189eb13ea0d241ca89ef0cfe315c21c40c78bc231c400780070b66031c12789ea818f178463880070b660e4c10780c6830b011431d863f0d4e1a94348864d087206144eb4439875e161422440c7801e01140634393801e011466080c793c634144fa80a70852024c31f86a50d06031c3e4820c868b10c4425424f9982083e0bd801902c70fd4217848c82b7003c074815b05123304127815b05121784003817b0196024417f8cc114520d14022816313aa26bc51e80210266019466b8093082e26d4553416382b60a242f0800702f6032c04882ff198228a4022806702c6024c212881e82c7003c074820f008a18ec3538625072615340b1899c872718ec3538625008a058c4de434582b6024400780e90512330417f824f14520d121a3c31d03b10d1614485e1000e05ec06580bd19820e4c687800f01d201141a38067012618fc352864d041e10e42a6834488730114699899c841f083c4ed4347808a28f44ea8347135d10ae5288a330a9a29820adc09102b6212a1f1c4a70b4d0bfe00380a5014e260c17f43db9b0235fc519415b812210dc0ad8cc10b6626fa0adc00f086e03140088435082e01144f189ed13de27ac13a80671389024600780e9000e01142f0809102b6279c325863102f6354400c80cb134e04cc1ed806504f615345408c7107ea29fc20b842f00222a1454483af03661f0a1edca3702b7024400385e70bc217940ad81cb05120fc41fa86890135072e2f385e103950a260078a2e82b7056c6a4828886eb271c44289fa8513003c4f7415b8122056c6a48288868f01940998cd0868b34cc4de4289801e03a42f089eb13ea31c46a2415b812235240ad424f8362276c4ea820f8a9a271a0adc0a9082e003c074804513ea09f46828d45085e0314049863b0c7e1a9c35286910d060d1a063c42f001e27d42fe89f08123003c00385e70bc2004404889e7150a33640bd80cb02b6003c32589e70bc2001c0bd80cb134e04cc6a88045082e10c421a8a8114fe0d0c0634091812215ec00381698536026a048c00f0b6610dc21a81690122083c4f74169801e10dc0628435082e00440228a3b00ca09e4049863b0d4e18940b44091801e10dc21a84310b6602444f6820f99821232048cd49001e10dc0628417012e00444f0827901220fdc1fc83fb13d225cc2bb803d052202020e5ccd902f6032c0adc15b0135061669989b282d3003c00380450bc227ac660817b13a6032c4d68163804204cc026415b816a02ec0cf40c7875e031c027414799ca1892062c1b1036a276466089f08123019c1d78045012618ec2bb86a70afe091a007c00f002302a40538a55046e29ba007c0110122105c007884a8023024400885e1157210a42128a9d18e22a9a048c091018a00440a3827300c60b5c4eb80c30356186a0a3c011147d02460088a85028e058c008800f01220bf42f0883d0bc617942ca815b1571051e51a8011028e03140078d7f00c60b4444841638022051c0318045018a003c6bf80930c7a)))) (q (q (ReplayFast.packedGroup 6 0x7c4a9c3fb00dd18e612d8638929f00fc088463980da18e46ab494b889e313a023c04719a12526021801a928b082c12e8d568527182463f40758526158c03a826c90a310a429783968dab161414546d3885a2522368c59b0bfd1b3605a80808d97135c03d819e8d7f0fe427a46af83f6133428446ad8a1a147a34ec28d06751a6e26682f8822b032c0b9410f822a005408744b38ad218020c4c4b30daa214430486cd0d361abc03180610d3a062234dc69b128a1b3234dc06700c61a6c25886ca8d37132c2f0806700ca1b4434d88270da51a6e25986d50b7e181c34d85f48d3b12cc36a869d03a61afc35682f58c160bd462d494986a60e7a4a2c4b30daa18244284265843609924a1c5a30a410e462ac8598870f0e1c00b8390928300f4204834d0711215e17b8c5a90a312cc63f86d49077136c27b46a5898e115c21c44b38da212cc35246e188ae0b1a360c07b08291ace1bf82c689671acc36085c709661b3424d85d28d93183c14c85908d6712cc36686b30b8e174c24886c90d8f0de4354c45505fd12ce359885109661b8436486a90d5e1e7c36384990d591b861bc833c8d8f07bc42b46a99076214425986e10d5a1b1c35985c70d520cf4364893d8932174a49dc61109fd1aa603380610d51245605d84ff037a3192370c6e110ad224630685f4911701740ab48858c1a142242bc6b300ba0b9c0ab48518b8e1b0442885d2869f16dc23c839300860d3c1c448518d661254364884b899a20f622a843890771acc267879f10761b0424a86c906fe0cf241dc79f0abe133c359837708160cf436484990d5a0f541e5839306ea00d41ce839b07ea006c270812518bd1f0e1bf83448d7304a416c46b38f861b3406d806300c2062c35786b30d71209e2b485548d67018c0328307060a0a8c184830b0d661afc16d88218c2207d419b47c38f861b2440fc4910f3d1f0e06d806300c21f0c0c586ae8f9304a424347c38b8e03ec356849f0ba512c626d84b08f7f01741ea479f8b8e174a3cdc60f05320cea107c4c90b82083a3ccc60f0be91e5e238859d0ba51bde08282c68deb115c1ed46f388ba10aa370c1cd00c601840c441e583e6079404d46cf81ce062a354c35b08091a9e11382a88967018c03384c5099a1b2425986ca8d4b1b3c351c06700ca1a62350c28d0669100e22084028d3b018c03081d503111a6e03380650ab21b3c36886998a1e155a34bc107087112ce22784b2884b019c21285288d2b13241f1469187e20fd41a68208828f051c028468f89a2067a346c4e708ba0f6a068c1bf01a205ca2bac563082505d625b81748a0f160429785748a03141c2f685008bf317e42de468b88ba131427083da831f032c0db818f02e5094612c820b04a11a2601180508d0714542de467f89aa17d233ec35706aa16f233cc61d071119be19885f48cdb115417c4667889e12b2331c2ab0551197628685208cab027c00f804c8c9f134c2fa464d8392318a325c455192d192619f8394871b18741c6464785a616f2321c2a30601190626984388c7f046463484a68c2f185c34f463d8a523372123c529048d18ee078801a8c6710d4311c34b073d0946139866f04a1034e06982c1045d16ae1bb855f0b560e4a30fc34b071918761a8834f0b7918660268cc708fd185e3128cf9023117ee050802904be17722fcc22f0bef144c00d45df826e11fa2eec06119e116a60328d588ae702a4327454f84ea35ca298c0610b5114b61e18af280a30114028404d808a0132027c045009d0596031816480e30184038425180ca09420b3c06302cd05ae031816a872f01241cb406d80c201b21efc06707bd0e560248394873301241cc4121808e048208ec0470239047e023811e8233011c08c43dd80ce0f72037c06100dd14ae220840089031a9424045298d4e361a293c6a70d15149633c869c89e319e434b44c38cf21a52260c6990d4512fe34c869a897b1a8433144bb8d5219f2009c623002512ae30f8012894f187400944818c32004a0e5c0a5008a072a23fc0c3008e33aa23ec5bf0bbd11ee01f8c7288f3170429342c38b8a0b0a162c5c5058910e62e1847a8857178425e44238bc212fa1f1c5e109810f6e2f084ba8727170429243758b8214b21a4c5c10a510d162e0852a867b170c24042ff8b8611f217cc5c308f10b1e2e1847e8583171416042bf8b8a0b1a154c5c5057d0a262df85dc850b17842614007800e258a129c007129d093e00389448493001c4b4420f8abe17d20e5cd2f009906a62b1826a830b09d4055831d050906062b1840a81d313ac22e84c0818b17b419a40bf8cf21a3a013c0e9004e0aa2048c0610142097c014806c804f03a40c08027000e08ec4ae40278476001c2f18957129e009c13a83390121009e03381b719b2063c0be8ce91982001c4a789411a6224ec49e8275008e06c401380bf00da18cc354863d018a258205fc00704b6252a048c0671982001c4a78d231282251402381b1063a024449e80bf026206140e18965084633420c2c007198225040238cc319b10246003894b129e17842f28d4f019624ec1368ca704b61e6c3cf81c30f2e153c048896482b700641c7411b800e254a074c00701d2250c11d89e481d3001c0ad85e30bca06040c282fd01d208ec11a826b14d6046c2cc8d410352178c2f2859914f629bc12989868353) (q (ReplayFast.packedGroup 6 0x1fb41ec8b689ad306640ce80b3040d359e2b48a049a670f640d740fb81f634ca6b2c577183d358626a866c9abf036c54b459b8ad215442cd86009abb0ba41444d5b80d62d5a687c2831a1d3566141858c9aaf17cc17c4d518abe0e4a6a7c4db0c05352e2be85929a93086c3f54d4789a60dfc3364d4581b634e26a1c3c1077a0ec461247eb856e1fac2904d41869a34fe020838a9a7b115c26382f89a7328542e947eb86b6036c16347938fd601ac3c94d37808600fc1634cff84fe33fa69ac3610a3934ce0f6819e9287250c1594d318b92174a697c35f091e28023cbc0e50f2d34ae0c184049a4f113c0738d2586ca11ca691c21b1339348663884849a3b0a642c94d1785361662689c3750706006a688c2990669343e0ea83229a17026c684c29b0b25341e10d8a8e98af315c15b4d0598fe205a67fc1cd064533ee66285650b1d33de1b28699080a09745274cf58a2215bc2a84cf381b61e5a678c03b00fd33be1488cd699db0d94675c0e714d133a61ac851499c7039c4cd4cdd80d209c266dc45d090929a6534847299b30d9423a435386a610b41f74cd7844609aa66ac1d503a21cc2665c4d31995334e29f85430fcd295e00d810b14ad29f653e875e99a3032424346f789a60e0437b4ccd8196042a665c37f05f133261c08414998f070418c4cc381b61762660c1590f451b061bb86c09973171c49e4cb783de140265ac45f003532c613f8322995f03943324cab81b60ad25b4c81916d22012650c1f50c22276a0f0c1e10135327e2e384950ba5326e1ad86c0992f133c30684fe98e7039c2ec4c5586b23152637c5391949315e2d2847098ab0d341c94b6d886215ea5b4c1af0ff92d6e1bb8a8696af07540c64b438b6e121257cc50d0a66147257bc0e715e7113c2394a7f851a29fa55fc9030ad623f255ec5690ade230a55dc5690ade23fa55cc2910b29284623085bc8a5b28442964ab588c204ac2464ab1924a136c48b4247815e091a557c5ed0b312aae0718664955318342824aa78616213a552ca49118d2a8607384708bfb2da45b885fd16d92a7e2d182b4953b1e440738906953315ac6544a9784220ae2549c0e705692a3e07382b895170754544c30b06412a1e1118374950b123c24888be9503123c24888c894ff088c1384a7d83a61c12539c0e708e929be07381d516b50346068848694d711c4534c5a50569272e24784910fd11b5624884930de1001613a80048c77089431d40d38192034a2eec0a10bb9174629a85d08a0f11743e44429815e1b52038c4290a0d00a60148070835f15a44e5416b835e05aa4f2c5c313c925d629a897494c718342cc4a618ab616622a7c0ab0a9d1b0626b86c094bb14cc3564531813e14c24ecc5e102f200640bb809907ea0704013400d8386003207cc0f913b105d60e1817494b30fc41f7845714af0d341634a5580c601943d14a51839213aa424c53f0a722122527c36512d1293626684389497150429d8545125529262b585691181287e38b85390e2528465088c6e8a5b284457b852d15f11d963f088a101ce1d92508ca1f1421291e480836511c122f629985410a7e231206bc8bf117a22e2006c0d70019290e22b842a9483070c08a45d18b92174251fc4d3058d28f60c8807e9477036c4254a3989aa0cf251bc283064528d611e8478946706940e54a2f89aa20f2514c3fd00dd289e2db82c680e3097c0384a2399aa009a510c21b0571287e1d783b5076630f250ec4d30cd928562cf82b4942328441e183c5186d284661983c71869283e269833c941b16dc2444a0989a620f2503c01f19e91ace22a84d30d6528162e385fe8d83158c3604a03861632321eec34307b92806227846e93ff16ec24649fb8ab20e4a4fccccd050d27d62e5856b0bfd04e65718139159504c60988aca827b27d409b813d16a927d65ab81331711196e26585f48c7315841ba4637998e047a2d4c4cb033d12de088810b09aa0be20b2c0310162017a036c435073d003625b817a800b0bf412d800502ca000c0068638800b196c32c866b0c6e16a4002806c82d712a40b5463984e618e24f8c0b3032201f22cbc45f06b216f22c9c5930bd6165a4f7c19302290f9e26483e70d1927b60e6832093d7038c23849e983a20c823f8c7f113d21b6c072877093d3038407387248fe31ba43a880e30fe1279e035818c93cb11542de49e38c2217d24f0c5a10a41277e287851c93bb167423849db89a214124ecc2df1915272e4e589d78b4215424eac577194111ae2d0846b0a41274e0cd8199007202024e8c50d0a39273e0358406939b15a466249cb89b612b24e3c5670a2215424e2c56300f609b24e0c36d06fa006a0adc01502b526fe01e8084937b09fc2c549b580ba09124d9c25f168526be22084f4935b07ec19d49a980ba05524d3c4d70821268606d899a933b143c28f499b89221e5a4cbc44f0926039423849958a22092c2a94993889e136c627499189b612ba4c6c45d07c5262e0f683369313113c23849878ade32a24c2c24b0601260e1f783f509921bca4c0c0bb037a026a01ac03500bd25d62a1853f118522f629c853d0a6a22f24b9c56b119525c61cd801a92d7134434bc4550d2d25a6287852092cb0fec1fc8b0c92c70a0c18f40bf962a04ec57e4013817e004a4b0c0b31625257612c8d5684a316142a6825092af) (ReplayFast.packedGroup 6 0x25e627a85810bfd129e1a0802f094d0e56022897882cf10841a18394818303040d181669c9b0cac2fa4e4b888213e2521c4c71485392615183029c8f0bc40aa4e45842209aa214c27708511f0e2b08a868143157c3e14029814200a209ec4c5027935562658d549c87182442b46af98e2009a207c6110d5d103620785f3081939061518e3f81c20ad2708c57d0b1d2dae02e816d8252054a099cb6b15c604cc5d041638ab2058c11382dd1c21058e0b6838309ae15640b183930a2638f4506812b003538f6369840a82c705b41c1837102c616dc71dc01b1c3704ac2448e25090d058e0b1816d07060dc42e08df682c705b41c18e0906e2006c2e0812b08c2058c2438e23004e386a71cc23305b128466ff8a1082c731c40b14e378b760b621c1c5590706272a704c5591933183c64c416d8ab217040b6822305220dd423c82710b6216e4289803d134e19e2346c0b1010117e628983730725001605080048713132c346416d8b8215640b684d5071216642f18dfd189238241ba8393058e16e407985f89c1305b46fe8373134d37f62ac87a3870a272a1c4c5590f4605b41c283731ae60e2266fccdf004d0e262ac87a30712212c0b6438982da0dcc1c283891ae703cc00d4d3b846211e4448c5b905b10e261c2829b0532135464280811ae6067c0db820682db15644488a630ab20e244e588911c120dd46fe85990bda05b469d4e099c5602020b6c559071222442cc85c1069e272c1ba83930a2616c46fe85b902da03ac00d416d85ce17b46b985f9024605b418c82d8912315641c487a384620dd21c4c559071218343d185988d1f07d434747a384620e242ac85c108f216c44484389871238ac3d14d53825212223d1c55907121e8c1a78d191aa608a470482550b2534ee69d894e9aa715642cc85e30b8237f423c85b90cf200dc0208245033e0b9c69d43898f460a6c68c829b053215641a78d5304520e241a58489025a04a4103894e9aa70a6c14c85590b8211e42d885b90cf200dc0208d5305ce04a416c8e010299354e6a981eb033d354e04d8d53033937f630785988d1b37f41f1868d0386026a3d1c5590bda166411885590bda0d3c23c85130f4638dc03684849c6f17b471ac5590b1d38ce0db817a929f067c0cd80cb129d34ee0f58d4a8f4709542c746f384961e8a09ec4e10de504c609e8acf02622b22129cd3b04a538c61bf84149c5f0dcc22c82c69c5b167c1814bfb84b2190a5fbc55908f126ce5fd89b317ed38ae70685929bef17846fb4e2986160c0a6fbcdff1b0935560b88df6996717d46aa819a84c3092c13048298336067c0658cb30082009c1a6801a904b20944148495106520962488824862b38543ca420d841a009a13cc2790629389e0c8819302ad0c5617e83149c4b10cc1cf4e2383920c62710c06d0b2538762658e1c9c3f118406c4e1d88ca05c470e8d8307c53876265842b02e2006a0b7c16f0855386e6ff85bc904b126c4124e1990e60c2c41c4e17812a0c6270ac7d30496205a709c3ad078a2b72708c4790b720aa23d3c7a909221e9a156c2ad0035383e3d687bb091e1eda706c0970af9382e22e8dfc9c130e241a584849bff0abc00d489f8b223274013470d9bfe1c3424f889e9bff1264248870e9b3b17fc30285cb10aa0c2c4474d6f9bfe35a23f7c7ef1ade367447a4e0788c20abc2de49a789aa312400d80f308712246268889090bf01ec4d347df8fbe2194439848f11011f7e3ef84950922217a702c30b0601380e06680cf0b7907ae04b8099040d07860f581e09c0306ec18c4dff837a06626fec4cb07b537ee065819a9bf30c2c54c4df788ca10aa6fac12d091937ce26889e298c30bcc23e49a983de1a4609482e713510f96630869107ca319a6f8c5350a7e20426f7c537126d37b66e682a89bcb0d946f24deb8f9a086c40c4de986b60f2a6f3c61103ea13442844aa989b22aa26f2c3631139371e29985671b8d378e26a84389bc314442a94ddf893e1c9218ac0c1062937760f68dca8d2f135434b4ddb86de0b1a6eccd451079375e64287f49bab0b8c688c60f1a21374e24f879e9ba3086c6d64dcf89b213da6d6c2b90566036c2d18dad058d3736112801a9b970bc43cd4dc989b61cba6e3c99d0b1609646d34dc586ca0d8c44d4da98c1636a26e1c4d90c0537060ac81989b7f00fc1174dbd87f21472368c6d10aa536ee1ec8cf69b7317b43364db7888213ea6dac49301ca29aa6d9c211055136c607282b89b5f0bbc1444d77850635da6d6c35b0a4136ae2b48da6995732ac0cc4a15942a180a6d4c2f30bb5369e28785529b4b086c1594da38b3208fc1e74da186ca277a6cfc487091210cc2754d9d893a229a6cbc4931b2d366e22f85bc9b3334bc4714d9783ae13da6cacd73007a06726c9c9c107253646141858a9b1f17cc0cc4d8d87b233d26c5c56b0b15362607282b49b0f17ac19d4d8588ba16f26c1c42f07dd360624c87969aff0b9435c4d7d87f616326bdc4d9140935e62ac83749aef075c1914d7581ca1c5a6b9c199033a02cc0404d7187b210024e5c22906e91fbe3f78d6e90bb124424a84990e1d1fbe2498497116d1f7e42e886c8fbb1f743f48805091e1fe23eec7df1396126c3ee47df8fbe12543f7485d893621726b7c7370e2e123c3954d6d8a22159c2a94d6b8a8a1f8a5b4c8170ffa))) (q (q (ReplayFast.packedGroup 6 0x3b4655388889a5b02946964ecf90e61d8c07387da82df132c0b74ecd89ae102a765c96516e92df67658b7d07fa2c4a765c3ff07f22c42764c92509262412763c043071d1d9601e85c10b861d92089c04102251d961a687648ea707a428046dd8dba1dcc0728752896b070c25a817681ab03540b94ec583ae2a221dcc3b918653b0e0ea81869d8313440f788849d7f08445d0499b93363aee06d8eb49d7301ac073818c9d6b0b746454e9b81c234e253fc56114fd377e1bc866c9b9713242114d138ab6163a669c10b109531462b18c508d4f0b7415586a698cb090423c428588ba0a1254dc55f1a250496077812502a5289e269837f144e0282153c26f016a01fa06ec2a701ba0ad23b4c9670ed22aca31ac73708821c82298c6350a6111b623687f8806b02dc01a49d18bd217bc2cc4769875e2a8a374c5c10b8a17466f888070a72202a236c3650fd907ce1ce8488818f02a40538a528023031c008876908da07cc0728ca50b7e170439e89df0e8d07ce2e085bf0b8a07cc40689d1102507ce2e285c10932174437440c78ed200440f985bf0b86031a0f9c011027e29d411d8966818f3294395407380e6031c0f98a84951b16b42748e9e950b17c42f48ddf013517462e285bf0de21744375476985ce004453a467b99ca19ea3b2c409071d125e0fd8dca878f1e0c07388f4848717142df85c30fba1704707821b02db23ec542891e82bb12541e3414f85ce05b202bc8b1150a2282008c057092e057406d85e90bde166414d814f0bd217bc2c785ad18ca004404d414f824e053c063824302a10f1e24d88ec82bb015c0ae84970b860f1c48a870c878f17042e184951d75057624b815d07620f041e383bd0b82170c546895f1536187e01b861e82bb036c2df85c30b8a229c3f480e701ca1dac38b8d170bd217bc2d6815d0eca121421a858e8ecb02642f485ef18c905760ae85ad0f91125e2e085bf0eca125c46588bd117d05760f0809b0386057224bc7650ed211a424b80db0be217042f485bf0b8a123c669880d123e039c3c481ef0a06057426c84e102b2321c4874cd38ed2036c2f885e90b7e17142a08819124e039c3c881ef0a06057426c84e102b212bc48c47698b8216fc2e18eb88ecb17042e187651d6a150c2a288f88ecb125c09780db0b82170c2e28469092a12443b488b10eca3a6c0f784d909c205744548159095d1da606d85f10bd21714669853f01ce1da445a81ef0a06057426c84e102b212bc4564ebd8aca281224bc5c1092e3af424a84990e2a14fc3884ebd8b82170c75a8ebb8942150c3924eb58b82170c450853f1149125e2e085bf0b863ad424b8eb991f6241c2a088a6892f039424b4eb58b8216fc39e87490a821c5a24bc5bf0b8a1bc424b87e880af3ab402b4ea18b8216fc2e18eb09d3f04b424340c78b5a031a6efc4e309fd01ce2f885e90a11015e02d80db0be216bc2f485ad00ae0e74039812b090e03640e1809b1a2e3a8474f81e50a11016e2e08ddf09323ad448a805b0e723ade29c873a9d6b12642488ea50a6a1cc26efc5c10b863aa448a8eaf0a6a377c4764eaf91de127c3934eab8de2086c39e407380ae0e741cd80db0be216bc2f485ef0b5a006c039809b025a121c0e181bd0392066416c8ea1046e15f42c84ea589221264399407381b617c42e08d171d4201cc0cf81e51d3e3aa402d849909221cc274fc5c10b7e170c75885bf0b8a3a7c36a88049d4317042df85c30b8a1fc402d8ea50dbe2da63ba80e50ead016e754853f0a6a3aba02bc5ad091204ac2d684850912071c1e9805b00ae026c00d84e309ce3a841e5836916d23aa47558eb38922126439a4b698b8216fc2e185c516d23a7c758c8fb120e14cc4804e9f8b8216fc74f80e50e9214cc39e4eaf89321d02756c0db16d70b9c5b54eab8b8216fc2e185390a7e39b2754c5c10b863aa429c853f11ed3aa62e085c311f214d447f414f8b5a049c24381bd029d345e2f485ef1a2d3a9e1ce83d29d4b16fc2e185c51d4a14cc48380e710313a962df85c30b8a240407388129d471e342998790922b17c42f485ef12293a2e745858e922b298c48a88849d4317a42f785ad012e0e7463284849d3f16fc2e28e9d8e8603944094e9b8be217042f485c30b8a1c44458876503de140a74cc2ed1a21348613f8d208cff170c33f4c458496311274bca4107b53a56053869e9d2700e40424e9184463a3e2b084789d1b02dc1004a119422006a745c43713013a2615282b49d0f14fc3c24e8588aa354a72dc5c30bc2131c2fa468d89aa396a018c0310d193a0e106834d004d3a0622a87c89cff212c2668e7d80820be273dc4370af539e62af83749cef13541634ba185ba198a0aec5f1033102b60d380ad02b919ce25e8672827304e40a08137174139d61a8838a970b069c5c24e73868610841cb4e7180d61b9a737c561072539b648d88f7092224aa735ce5f07c610ac1a4834d1b0539a62ac86c89ccf0bc414683350bd609aa732c55d04d515b62b684dd0bfd398e094815493f3029c4fc805098b7010c11742ef85de089c15485b918b617ac23c4e61820e322a72fc5b708560f8c1ac8d829cbb16ec2434e5b98920be272cc1e7062e0cca72bc2271c9d395623084889ca70b940f683329ca30b6c6454e4f85b6198a690c50f1c8a147a19cc2950c1e0ce2633cc671a41) (ReplayFast.packedGroup 6 0x1f2217ac96f00e2200c248849305e925d63fa8e810dd925be64089618f3e205a17ac2f5102d205626c89610dda20542eb88170f3e01c4401849b0fca12443fa845512ca3a14219839b1bfe0b9c35c81c912db15f4685496581fe0dec17f4961902a01c44018dd30bae205a17ac2f50dd9205640a89f5101d22f61b582f8895f057c257460981b637020a4c2e3104101c60a488bd0c12205c0388ca49293074454448bd829222f40388d04917b31fc42bcca5102d1f462b58588878b07bc4ed42f3899a13fa0a4c3c5102e1f4437681490fca0bcc3cf84951d021fd21e2c7d1078a1bb23e8c1490fca0a4c40b84a189421e7a09ec15902790526179860d029217cc27f41498bae183417984ff098a1fec2688755099a1fd42808a630b1e02ec40b850115561bb43a9809b086a0f4c0a4848a85e70bcc306858f0aca0a4c6bd881685e70bcc2f9888485e7136430681cd037a138c3e88c7b10ae0c2419a82f3102e217675e859290af323463088168fa31f64190830b0fa102fe05f8c3290a315841468cd681af183c06b46ad84361ab23f7c7ef126e15bc49c47ef8ad215ac49a46dd97ae2e9409b8ae680c30184022809f140d05be274816e811f15ac04746a39d161662343c4d305f1198e17382dd021d081e05d820685c30b84331467784621642338c455107a0be4020838b06a20d341a58489059e0b2c01389e48ca332343cf84ef0641186e2b78de08c0f3714452836111a1177e09b8a328bab16e415789c113f515e60a085148a9f181c55c454b86ee39e20bcc487090a04ac4b8417382e605e40e183da8a8f01a412d89b28a531b7429480e301ce1baa294c72701c21fca278c0b30105137e01e838c897f0b944c541478752051c0b344a3849635b2225c0cf196901660fb8058885b157472d44279d2e263203fc0b3007201fa005c00b1496109c2a1853d1251109e52589310a2e292c6f743c58c0e215a1ccc5f706910e5e2208588872b364c2fb89c113950c3e307855d052a1662162c3490b720b1216fc381147d0b0e727803f1ca103f615582df01fa0b0a164c2ab05be1ae215bc2ab05ba36cc28f428b8522157453142778942175210fc21f174109962b18270848f393c16d818384620cd20a0c019002e042a09dc7cd0f7611043d741359d4a3aba099c79101c22062090c5eb0669047e71b848c823b04cc08e8b55027e2b2a08ec13b026a2b2206bc295066902fe39183bb15e1023e299858880e3203c29c881480cb0a8c10d86f3049609940c182b6809f0de417f85b713f5011e1ad821112d100762b1885e8017035c4ba88bd1195000e2048d1880031a1c58386a30002023c1cc8afd000602742a58ac50fde2c0c0058961160204dc278400b803a2c3c2a58ac5083a002a00ec41b162500061878b0b008e0e6457e81b1000602742a58ac5008a14a43128b1300020074586400187322bf40d8854b158a000c04e800112de25b458482c909822c0c01186710729007601283bb0895002e0278b1680072c4c2a7827f0a962b140a08b19078a026c00e8b0f00162c6c21b8431162e2c4403284bf0242059c00186770c5e0ebc225401d960e10b45888433162e10d458d828b000201942ef83c5003901960d981b50a8d0076022806704ee105c123839512ca0074028c34b0035013e58a83c30866050404d804f1612014416880be80a3128c31282cd161633e40d8811e809f137c011809d00a1003e1da8850800300640008b0f001e2bfc0278417084e108458b8b1109720fd2027c39915fa217405e8949008e186c0d88650808f0194582400f82b20e641578e1e80030e6457e885d017a000420b8433085a2c5c5888b130366019c1cb861a800300641cf83990742003c634862b0a962b140008b07017e0a2c02940018282000404d80710af1003e2a58ac507322bf405e80bf023900061cc8afd10ba02f40a0809b001e027405d8b13158a2c0409b81a50232011c63480010c5619c402745798af22c6a4a4c397162521763438b070d4709d43284121824231ac0b34579853615e220fc41f04fa343234fc1c50a1119c61e28b18872f02a42ef431d874619220a0c1410bbd07162f98598828305040e2428b814e177a0e2c7ef1606153c2a58ac50046029c026862519f2071458482d116322bf430c828b072e2bfa0e2c1bb038a0704580831d15f919461878b0a82832c5405f814103722c022efc54b1589153e3438b0685171a1c145431d8bbe2bfa145c54f16362b140528b0b034202645838275063a1944310828b0afe15ea2a7cac5014a2c2c3438b070b06153c33887ef0c521a7c5814687846e2c2231bc2390665152e11d8b08848f1614123454795fa0b5c58544f1804618dc02644df961208cc58144c18c3a252225fcb0909470b4457e444b81520142214c4f109450e661688b08872f06dc580430f859a2c22038c41f1625002e42e84290a5e0eb413b8585015e106c024800b072e1a1c68184bf09821a4c2a3854b00e2112c351830f1a19002e2c28277015e14bc1d6841b0092002c1cc86871a0612fc3498d0d0a96112c187c30f09be323242ec52f075a106c3388d0307311fbe1198b088e471c8c57683af18551c8e1d183a915e91c363f7870d10ba128424d872280fb01f420a4b618552322c01f810c91db126424f88ec96bb2d745b0825916c9)) (q (ReplayFast.packedGroup 6 0x16473181e710911e5e29a853f124222343cb88ff024a1d0424f81d7110e1e2c1018e9b17a20b746f8488789aa20f406d81071a7237c2092c45505ce0174742812512ca25c23cbc53f0a6a1e5c490484d8ba6038c4ee4797892214fc29a884d0e821e5c4cd8df0909b33cc5b54807987a026a3c2c319041904062e681010f0a002c40381e91216133422a866d107a1fd41b58dff109a221c17189a1021604ac0bc82d909b225e2426c7870e760744544884c92171cec49485c9127a23e20f4c2e700ba398c0fc81e91093026c1ce8c82900f04042e6800b0f0a24a426889a90e76201c47c8ea90c9619b446c836b109224346c6892c90931fd46ff84e1160e1d52403c4991a611e1608085cd0016242c3c28849099a19b441e836b100e268607a8d14900f036c29c8caf100d212629c884892f30c2464648498e7232e447b47858a72242c39c878511060744424490b8a7204042e6800b05ce017473181fb11060734424ca891091202e5b0812b0b651e1629c81010b9a002c3c2880b0e7225e448584d1134223dc4b5883d100e036c657c2b5054621224d0ccaf0cca3aec40349798a721a2c40f839d07361e7c24c88f70c960fba40fc4e119b5202e094800b0f0a0b9c02e81ef02a91ef607a801a8c770b8c14b833282031ef4080863b10163ad4083881f11f1202e31d880b0202173400589790e76127c3cb88f909aa37624bcc63b020225e42488c8511f125e631d8101190a2dac67988f88c7704044d080f90556171429c8eb51742036c31d810711ee04d42e3845f08e2113c4bc890b09b21784265859707b5268629c81011092201c4d087390bb2036c0728a2f11ed26862e6800b0a7232145b589a111ed24760798b10820304043c385390f09040608087bd923a14e448d41018b9a002c3de89290b9233fc2e98491093e23e439d810116d51ef629c88491a36201c10f87bd1a1a343c4414d0d8a72394468681011ba61ce268dc5d901b603845b5873899ff33fc42640fd844a03f268acdcd1c9d343629c8d0b8b9a39b43cf4d058506353267fc80b054638fc39d8ead056932460fe8c9099df2bec5a9c16516a5335e2b48396999711044e74cbf85e226b2649ca93114d2646227815f13210ce618481cd067131d627085a8981b0c840e68c0c8e4718343914c0d9b86140a5a5c24b1b5526b630889ac969331a41994b47812e02640ff43fd87fa2d241fd83f9168d2d2660683ff16910ff65a58c1707fa303a5c3cb87033931ae3658cff04c931a614b809a987b07f42844c37893227aa0a7c055029d30ce2b1807b04dd30be690858a8a9f15742a74c2586120c0a5d6c5ed18fd2e4e4538de5117d2e2e2638e5e970f38cc0cf4b8586de1a1a30bc0a70c2d2e0619f836683bf184468d41dd83be021c0ee46e1898e1b82031c06700c62e1a132c07b04c92da61788c9296cb04046454b5b9592162233ac2af0ce92d5600c8b1b9d6a2c6631d8ba0962f243c26d891e962b01ac0004b1384b22cfa1dcc3c9006e0ee402f803707920d2c00d84611c4a1f221dcc34b0792025c1cf43a7874e0ee2506cc2f186e0e8c61e45b3891228342d985bb16192c4662482c6961f0d942034b0d9b362842585c81705fd118e2f085bd08ca118c00d429f81760ca414f4b098a1206f427f41ad835a06ac0d281b1175906b658481a3035a2e2a584cb8517012c1e2db8b4306a60f6a06ac1c101a92b261fc85508c9f170c32747a99592317a24ac49509221ea2582c21b1a5116a622e8486837f1f1c3e685330f81065e0cb85a9037d290630684cf0b32104405a897c8ca715844e08652801b003452084b5087125f6208897d081529660ac83e3148610bc52c4b03999616dc0504b0188aa0be457fce8515ea3a0257ec05d1cc519d609482e705b100a601486751a292bd61a58e2495e3115441e8e85102e0d2c17c4aef85220e422c1c583063d2bb62728e9e8ca7194c1c94aeb9986212a574c12b01b12b267128a0c8ca717dc1168374885310a43294ac58442006a55ccc7502252aae22a869a949702cc0ff4a3f947e2da407180e10ff128fe39586df01ce1bc251ec8370a7220d2099c1330e9128ce5d18b930a362e6a503c2a31b1128162dc82af1b25276e4938493120d272e0e68a8892eb0844694417f82fe2a224b0c2231af1215e1858e48902f03bc07f801a80b30bc402c4421834a34b2002c1ad00090f7621083dc902b158c5ad442d8c1e10b218ec41b0639203e2698dda90133aa47504803852a3992060c17f01811fee1728e588deb131c37a407f832a01fa3fac4551cfd06fe0df8cbe8fcb28146ce438988ba0e223ecc0151c39034e00a80d28eab17846c24723899e1422376c56119dd0d561a58355058d10260598a3c878700fc00d43b3807a0d34204838a817f02fc39183b307560e9457540bf817e0f0c1df83b715dd0f0e61283c315d102fe05f8c268d7f133c2af837708150bd62278a010d7e12b2038cd5d102e171c2e9807110060bd426d87fb1aba205c376849b09221f943fa84c7101e377c29a880885eb357440b881500e2200c17a8491093e25d217ac2f500e213dc40146ed9aba215a17ac2f51aba258217ac2f50fb201c440181d50eaa075c3768d5d102e12446eb498b8a761f424b7c55d0cfd0bd64b780711006320440b849f0dda0bd43fa8455102a) (ReplayFast.packedGroup 6 0x22644608d3311551d8629e892111fe237c69789108ea317ac5b4809a8e630b9c02a888c8e3704a406581e508f11c16114801a8df7009c66f82528d7f0ddc35f8c710795054e0948e6302a607bc55c46f986920dd42db8d56858b0d2416286e98a260422036c5611b250086065855900da00841ca860d0ab21184095848709c63842010c021019601b430685590b1e1ba421b82f28dd318342ac8e108dc717e41c985b70dd10f8622a8aec8043032c036860d15de032c2ac806d0c1a38d40b183e1069e008234fce39024719b42638123090d175602e82e7048901b6065806d1c1215641ca812b08c21754244839d0afa08dc2c945d58baa15641ca812b05b200542308e2302f1048e0e48d9e81b3058405a8e2a80db01b43cf80cb0ab2173438685f91bfa312471d406d819615640b1806d0bf237f462488171bfe006c09180d913b22002036c0cb00da15641a781290f92354c0f28e25069627ea332c4550f9238946a943838192042c01f83828b9333c4136459188aa16f2238c5f9072616dc585438386ea11e41c285f680db032c0b1838300da04ac00d85f706e227ea036c3830ab217040f285b313f60d2c036420586ea0dc454d41e58a261ea2036c6d31c4201b42c7829b052217b44be4125812e026410240e398f2380a065c0cb024a038c306845515da0bcc26c84e302d2217209ec4cd0c1a115457684ff09c625b2071c0cb024a079449681250196164414585c903d2213407186650dc60aac16e869f061220b416c40e390de1d7c3d0870510ce1264071806b08e2113c0c5813d10ed1b8e3f8810f00021b8c37c8d810ee21ecc03588cc8df31e4c3a846e38db61c6c03586e28ccb26fc01883d48b93032c09285c903cb134430684ff09c607922e4c5c90a6a04942c881e90cca1dcc39389e9061620d2332c12503d214d406581250f3e126434f830b0df5172629a8591125a21c43b0892d0a6a032c09281e9109a1c1c434849901c633622c8c92d0cca1be406581250c1a1cc429e85c911421e043cf84990e220b241848601063e30342b2827f0b211e0629e88a1019604943f08d810e2204a44268c75112e22a46c688ba8e63199445c8c9f11ed1be6441853d10c119962a185351146049437c87310fc60b7415580f91d6a2d54154871301b637b410888c10cca293c455889907d21a2a398c5430a6a0494065884d11320d946c0871305ce04a40f78a6901b6054237cc5430a6a228c06581250ece1be43f1821f11821eac1f0889919ee36ec1eb868b11550f86442855b07c2290237cc5430a6a04940658d810e2604a44268c751132349c45544ef85562d8426fcc791c0d0496277884509be049434b87ff09aa20f46618842824b13bc26f892d10fa04943bf873103a22a2442144df89be0494277879f093e1be4185865089bf049442287810a7a13bc4968861103a137c26a883d01b6041c2ec87d689bf192c43384550e0a127c101875f1c82074c3eb821f0f4201ac26f412590c621143c0853d09de049474089331055218e42287810a7a13bc496812510c121163c0853d09de24b42e6884511da015c0f087258e62124439248459a621e02416c12b16c11e06277891b0f021e7c24f849b0e72049445c48018b860494431478189de342a399c36b134d13be4168535125a13bc422887f0e660c2c3cf813508aa27a43c084d50872036c08385d9100113be416853512d61e7c24f86fb06160c842778c8c92d714d44968dd30e0d137e59c84df0109259609a879e927b3834684482d905a24b40f0c05d05ce04a40928b6b1cc6380416486751c6e12241ce87bf03c2044a416c5350a8622cc4168dd30e25218e7408e850cfa3892416c5430a6a22cc41685430a6a24b4431879f0922228c740893389b2280a496c933125224b2010c0210af924a62be8435086e24a2499cdd5019524b668e80ca92530b5c245490d948610bc485416f88ba05ba485c457098e109a2dec5c30b7a179c21c48d98b86178422b85bc89bf0dec26f83d48f7b214c00d44df80660bfa084c1090f790e06269838108720be41b788168703134c22c8c49102e0e0419e44118816137c208488d83c203dc0a648879632067a442c60d1a25214e73e84388d3f1834190831f039a09fc34f41c5838a13fa426c60d0f2f156c64b86a30e4516462f985ed0b210e2e3fa838b15551ba61e182c683cb13440f2888482030f5c37a40cb8b9a040429a853f0016032c0f486e9111a213447f884b1556036c1b589a10f2d213629f853505c6379c3c5874108ce126474d8df105562d8409589eb18ea113c48846e98a6a14fc0f487410dd223fc426878b13d20c2c429484d8a6a14fc42580db12d61e5e6f885d910a51ba629a853f03d21d043748499109a1e2a374c53f0a6a26a4206ccb90e81032e2e6800b020214fc29a89210f2e0b8c42487410196127c47f8455081a1e2c0e98e9b1be20b0c6e78178881b1354730883d1a8a37c2065c1010a6a14fc2e6800b0f2e21243a082e31242119c248840d0f16074c6718df1055639445b08019019630dc27b844f09b2244455a8285073a260a206c1010a6a14fc49084910b9a002c3cb88490e820b8c4438df10dd20aac7278e5116aa37b406d840d13122442206c2110bc2132c2608597126626345278193081a2362443ca0710a52126171812900ba))))) (q (q (q (ReplayFast.packedGroup 6 0xbb40c782ab0b8a19f41618e4f0d4e087c00d8e2508c2034c24343c38aee1ca20c7c2c30b8a063c09485b2831f1a9c0c782ed00160b0c1e18e5101ea0aac353818f043e14b4727898f04220bb42e2871309821c6a396c4e901351ca638f8c22831f0a640c743c385561714405418f8b8a063c16182ab02521c720c7c60f05da0cd419d81bb18da17147278e5105860aac0c7871d18ba04ac22a89e507860d5c5c58d008e3b16cc33e8e20800f1a5c38680068e2b2df47658b72868b0be42f983448e1f232c44e8441116d1c2e38a870b08821c3a38cc71d0e6a10fc38c43eb87d6026a393c7490a821cf2392cc410e3f2af4552471d887a111438f471b983a30441ff8b4c8e27226c44c8a5d112d105620a83f0821b006400b810c8e0f094c19a43af8c223242162c2c5075d1bfe60f8c170a9a2ff2156c4d30c7a1a1c21c836f01ea0ab46f6464f8abe193a1d7cae5183a0ebc60a46ef84961eda375c43d11c9168623785a10a391ba60948c748dcb17dc6ff89e487cb133c306872307ca2c2452543e587ca325a0bfc85702fe1762371c35b080d1b6e0108ca48d9b289c1bf822d16211b062fb8e6e8d57194c0b1469f8d82058a2ddc10501e617da071c0e30219028605086e9144d126e24d8cd514fa21f2156c5bb05591a6e00c87d88d1f179c41441e98a2607a233cc459101d19961558b60828f00940a3454784fe151a31bc2e30c6d109e22e8426894f019c25343ef87de383a24dc75f0db6075c3bf4495982230541d18c1c87df1e9c24a849b0f61026648583ef01320454486438f8c3a01041c742bf8212373415f42ad82120b7c156463d85da16ec22d84591bd917f61bd836b0212312452645d383ea13446fd868e84cf099c36645398ba614e474345d38f1614d43c345cf851a32fa2e6c3790f85055e0ab80c902a917261b5866c838331240e0810b00360dac58841c1887222f440b4135826a14d4476872481ab03540e081150581171e2ac85c10f3114f60818225094114a626c8e0a82070aa415f81030559128658c82ad0581127e17889b487070dfc1c140d98aba0a44543822301b209c2248c55d06fe2a1a238c5c904d5110e2b28e68883b02cc136410189b204021dac90b0d490dc62b1864e858b384c57083b518250006087800084531834530420586be236a0f4c3711aa1078616682448197157c10240558032118470d402181960154010837903c207a20c4c379045100860c4802101961a9c16285391ad50b163f3853d1021078611382c4831307842a285390562015406581e903121074221838506e6269c22a82b10ece3a6c24f8e1b19a622ca221c0cb083a171c2e9849f155622ca0f4c45503d110760c48712870713542af86b31cf203cc37141e180aa032c0f083790d8e357c37c41e183c2008402a80cb070614f420e837f118e226c6c68dd3115a19e445a441d804201546e98aab11690e0e0f080210942230a0f0c2b103c108a634d86f908b2116c38241e180aa032c22a81e103d30de43638ddf0df231dc34d85f309aa16e423883830d3d078602a8021019606243a0853d0e29062658086650be617e202ac055019606240f085390d4e1fca02ac0cb00aa06240f0853919721a9c37541e1804206240f085770fee240c55d82dd043e1ed441b824b18050786065802100aa07840c481e90452126401080551a6207a2114c53d0dde089c114440d85c60a340ef41898196008420685390a8a07840c4879f0b9e126445188fd15761244467867911ce0f642598c4d0aa2168462582fd106906260658021081a14e42a281e100aa15dc2e68a1f0e7e124438e8d6709b2062437285611d220e540958c5e831315a42e386010612359c0da84d90d560624276852902fa32843838d59146e0c3420e84430c7914a639385690562043c29482b514d217f42d18ac905c6356438346bf8ac2278a248c55f0d7e0e540958c74881b1034108802100aa124469886ff093234a451e46ff9a521bfa33cc68b06a6207a248c8ff1b021d02206c1e10196015401081e90a7a34c41148499114a240c2a58cf511a20f5c6c6868b11d108a63a2871519ea152c1eb871f0d16363439641e9881a23fa0f0c05503c214e44b241e1804201543cf81539d6623cc24f872880ab04a417380cb0b820154114815303d201745b58155089616cc24381f3073606f46ff84eb0eaa148c1ea4153819601541148129004217040a98c7503ca16cc0f083931aa217945868e5d09b2124429c8545118222ac451894b1131124624888ad114a231c4a5889a892314f464f88fe83c3328c1a58a1082a7032c01081530abe1d840a9850709b2139c2748c8d0ea21e7c2e6882506161f7a0a9c021019604a40a981e106b607941c941e183c214e42a288b31156124445141e183c222b445a88a50923113c248846e83c314f449088ff1222126c5004153819604a40f280cb00aa08a409485c11bee1dcc1c9405580aa21240f0405582520b9c06585c10e3617942af8ba10e6207941a4815300aa1e0433c47618ee21d82398c73102520794065473181961c6c2af80210aee0b9c39887610a72151452488b31132110460f47618ec222d445288ad118e264c44d4731819617042f28e070692157c2f9812908ba1d547358507097205cc27387310f0337fc3b9c34b0b651dc629c85451166) (q (ReplayFast.packedGroup 6 0x89e2b7899481af0b8c06b4225870a0dcc3724099876a1a9469e834d013103ee26a80fa843f11540948d9e82a3115441e885302a1056e42587f508aa05460a08e1b021504f60948150817302e41384127824e391a086c5310ca90426167802681eb187434140f18e5e0f6439040138686004c1ee403b8076099a071c0db0d65031648f878903aa2222050cb870982365201ec03d04dd001e6d780f50b8a028426b80e3055603e43538ba1018a156c0788b1b07a208d4003841081e303d40868ba0818b031436d8ba10422087c35385c9027a03c40ad8108827b028435380f500160e9c58d4109909e1f04622892e81c71a5c050c2dd014204243538ba104a60aac16e82c1044a03d42ad80c50b8a038c41685e305b2327433b4109821203d2086c23104510286062821f05ba1b6c2e285770fde028475a8ba10422089c11285c9027a128438e800b021a0c2c31880e28143087c15586db0fde15dc07a864b0142002c5618c0713ca14b428582b68143089c050413d90aa213c52e885a81fb09fc66e40f59aba0b7410f80f51742084475a80db0d4e1a5c07c82ab0db6171407e853d073604f42f0838f079504f66f4871281fb0cac1c38713091a1c342a18c0481eb03d42f082dd0b8a04f464586a709be03f415585c509de109a09ec0f50bc20aac2e285971d6903d616e813d01ea04360628afd1c020b2207ac2dd1d6a03d4062810d0cc904f616e86a70d1604f416e86a701ea0aac2e2822b05c104f636d86a701ea0cac75f871281eb0b74155813d191603d41c5823f1bd90e2e64580f505560dac6f642ef86f21be209ec45505ba0aac09e82ef0bb6178c2f6885313ca39d4336413d85ba2d94062821f05561b6c2e28c8b01b61a9c31e838b027a181c387865b0e52143439385370e491ca642a878d030e244a393c8c9113a3634457438b8aee1fbc00585c915860e2c101870f0cb62fd2195c32b17251c4e389863c8e4b34d446b876d10623b0c46a471d82b603c21c4c38911c914b6296892e8b2f02642cb890a8e371edc469806b0ee91c662c085508e2714844b4850d12691c3e38486e70e421b7c6ad87368e1723ec249891e8b93225444485c9111d1c1e30e85148c0f1e943b1886b0c0e279a377c01b0896334234ac7190e150f462ad836907363b341e88da289df17142f384ee8823165c208468b84a62e8218cc319004d12363aa8ce90d15094e06285c5059204a411882351c02094c0a684df01fb0aac06285c501fa0b240948e23161a112c00d83570919109e3aa8ce9084d199664582ab0d2a199224dc51f09351a5600a80cf0256386c0bc8e2305b1130601e84c08cb7075c0e88782857f0afc30381d70f0518f649788dd12563634487410988aa2e140848a088c0f1c2415f87628bfb232444e83d9115d17264498dc70f4915163a385690e91080610086de8a8711d4235452d909e092c3e044c189822e1a1d3c39b074d1306040809502f5035630380d488d72414377883888c72aec55f43b78a6630ba1d6c5e10cb505b623a846b08dd057600b846307e1015e02b815d02d90e9e1b483ca874b0e9c6a183a5185a0eac61443a7941a0e9c61583ad184d0e961db83a518690fae2b48906854f0a9c135432b86560fac47d44a1909e24c44448df912550fae1af836311b90cae1b0836311a50bb6621870e857f074c0e88880857714cc3a442018e6e075438441838e4e15142a1873a82b7267452e893481e324e44ce8930818b031406982ed191603b45d082ab00ba398c164832b04621c1c15f40c5818a379c5d082ed018a0ebc3088183062e026c07884cf09c624ea078c2ed01e2199406980c50c222e840c18317075e026c113815b040103c607880c484030e741e540f181a613342fe863d05f103167288e4f01a603141768d11062e1e6c49e82011932179407882bb0b8a2c64260823f87360f2a062c0c501e2034c6408e4f057617141f5823f0042345429685c8847f034c72783eb044e0aec2e2823f094214542e4c39b0c3a0f2a250ce4f07d6089411f82bb094114b63f789d489431714586423f8aee002411f824887d703140788e4f05760bb41188235066a178c15fc0d30b8a0faa062ce4f0576089c17685c5018a08ae332882d05b208c411a825309bd0316727822501a611541158c6d018a0c5c15f8179098e13aa062c2ed1c9e08c406282be845703d4176822b067617b415f422b81a6089411f801b06d608aa1f5cd15098208aa1e8c5e30b2d0e364ed874887130d9448342bf85da034c07a85c9057d0aa60b783eb0711091e2f68331033508ae1cd83d081a7034c11a8e4e840b19f424440d381a6379c06980f9040a32040034205840a183c12382ab0586171414c82d70e39081672b82c30556034c1768e610b8a0e3407c853d0cfa320410240a7814e051a102c5770e1a002c05f87248207040c11584a081ab081447c40d385da14b42da82a9044e14b417680d308fa0354005824887172aac30e838a8a5b0bb415580d30a5a39444d682c30d2a015433246958b8a2aac07a85b38c3a006a296c2311c9d1056555834b0715034e176811b01a50ab6125875a831f179c2f085e5004e3a0c20a40d58532094c74c40d385560b0c72880d305da1714353818f09be19941648129062e0354586844b19d21a546cf418f81a60bb415640d39902) (ReplayFast.packedGroup 6 0xbc4219808d18d1000e007800305e208e456f400f800607b4178812f02fa0c6c02680530c5612f400781dd003e305c2798c18803f04bc17881ed009a014c31584bd063605f400781dd03b2068c3138d1f0c4a339400f816705e2120c609804b02fa255c2798b511c4e2ef2007c2f103da000c5e68091001e011421b8c68808b07b41788bd6801f0bc40f68091009a003c5e5843318d1003e09780530c4a33940f682f10686003c5ea401f8122012c00181ed05e20a3414b814d01ee007c04480a5013e02a45f58b37010231a41fb8433086e2f9c5f98343008a1a043e283df0a9a2f02022c00f17e1007e0f682f1009605340488003025e05f414b80530c4a189c6728d1f00c2007c022819318d219340438433179a018c4ab8bce80c72ccc1a1800f1675011600f812f00a6189c68f8625000607b40be806304aa01bc0758045018503ae5d889571651011604380450356109413d8bc112ae2cb2037c1ed05e22f32031c01f00c204bc029862519f207b40488003052e31a432684170866018c5d7847f1719018e14682f1009607b40a680f7052e020409780530c5e130c312852719ca2f2c5eb83f7068639cc1ef85670a9a11245e0401f825e014c31584bd05e205f418d81d90842068c5c1812f00a618ac25e817d0636108403086271a3e189467281ed05e2012c0a6809100060a5c0c98c690c9a10cc5ce801f164e2c8c1a1800f1649007e00f806f07f62e7a030c12f00a618ac25e86271a3e189467282f1009607b40a68091000605f414b831b013610cc21b8061035a064c0318421034e2c845d389571751018e043806303622e34061cb8f12ae2c72031cbdb17b20d0c0078bde80c30bc4048829703da026c21b8433082e04bc029862b097a189c68f86250a4e3394025814d008a000c0be831b03b2018c0c9808700c22f6c5ec8bdd166210941a18e7307f615c41ef408797de2cf400f895317e50186022827d00c2109459a4063825e014c31584bd02fa0c6c0ec82f101220a5c0f68337013610dc20b862f098618a4025814d01ee0114001828d048e02041fb80c3010e018c5c7841f1721030e5ee8be117be16042244091809607b4178808d838e0552043c31b00a618ac25e81d90c4a33e423f8baa809b02940548bce800707b4178842f18d2071c001804b02a9000e0f6842f18d2070c17881c9066e091c1468297000607b4178863704622b5410881ed1bba05f409782e306361bac017804d010e208419b85eb0c160dd40468ae50226002a046c12f0bbe072c0d381291731021e026831b05c604bc0be81ed0dd600bc108831705ae053407580f7010e0a34640808d0bbe2e8c5198b9500420682046c31b05c604bc0be81ed0dd600bc026831705ae05340438c81051a03dc075821115ca06cc56b4087810e2b6456580ab034a0764330865f199e347c23f8091159a27bc56340878bbe072c5cb808d034617ec5c189ef163d013618d82e3025e05f40f686eb005e0844567804d010e0c5c16b814d171203ac07b839917863a5430b86270186347c5d5809113de2cba1ccc1ed05c608441468c8117aa2efc0d9c0210a3606861cc852c810f07b417182111bba208419b85eb0c160dd40898654809b07b46ee82e3034206cc5e9804d0c760cdc2f5860b06ea026c32a8433079d01360978087009a189c68f81ed05c606cc5e981a102fa0b5c0a68b8901d618645d589ef02f612e45978a2917991bae5e48adb0046177c0e58b9b034e0b5c60445318a621e52353c6a71aba329446546a79aba008446546a592e6231234bc0e103a6061a345c865061620ba116c22d003502ce0598cf08cf723142b788c888b722c40eb8860807b010c01e40a189aa1a946f18a3908b6028233bc5690b36181425488568ccb293c10888028cbb16c474843b78ace0eda32dccc11319181e10d865c836b1b9c1258700836706cc0da8b8905ae2f1a0cec19f0c0e067232ac00b17a919161578c7c8c7b3aac3734279981630045b78279177118d6118826c872718d43a4423f86f208fc1c946318ac209ba286c50d066d11c66ff801b161a27641ee43298652107620e84708c133a141cd88168c0f06dc10345bb82261fec2dd43dd855e0f722e4c4cd15e1123624686e68a0b07ec30885ff09b21412246c721021e28fc0418b150dbd013e2ac804f0bf2205a089c6910226079c246821e8b77087c2638b008b5311144c5459789b613d22a1c78f01ce241229ec90101ce1e32298c7b701ce1d32286c645066913be10d8db089831d3407086e68943057c3fe43d19aea1fa208fc12d037a047a0a0c1410cf10dee1e882c1820a0dec73b41f7903214cc409411380ba001c1158b6b0d22079c0fb848d0582026c08983cd873a0f3224fc5ed066d0bb617689270dd6232a246c1290b520164273872c88b30dec354442782522dac07580f70036112c1cd8488882319ec5c043dd88c22ba21e8c7330d190886110891d15890436572810d16990f2e2ec86091c910ed61ad86a884cf099c13743a781b6057c0c5438f8532127a1c5c2f1051a26d2170c21b00d62d0216ec4591709048e22a8122845f001c11742cf8ad22d6a164c3d708050b0609584611b3d0ade1b983851bfe1a6c2fb88d884cf00e4153425388aa2c2a0adc4cd1602056a11fc5b70b7639da115c2e503da2bf2114c6110df9))) (q (q (ReplayFast.packedGroup 6 0x36c2f0869b044a1b8216dc6a711920a8c36186c50562229c69482b507a2037c072802d05ce04a42b480450aee172c2888d6d15322e942d3820b0626114431f42bb8bae058c70482ba858b1b6c13e42bb8db620bc3b5827d82fe21920d6c27d10c21b6c64088be82871154308884b035a1fd46508143090d09f613e800710560c2c3f082a311620c6c15a83210ca2036c0e6845b117e0ba409e871084fb1b6c14988be84f70b8c35042558ab2014a0fbc0db05ca07da123ccc51b7a162211fc45506f507fe36d8d5d100907e617182ed1ac907de0f6813c83d3134c36641dd8db6357442341d98042003c0e5804501ca03f20e5c0211d6107160708782828b35740a241b98a9a01c20b4c7950f6e14c45344005800a05a428040f181e21d1a0d9c0070fd106b6266850282d318341c884e309ca05a20d5c56f00e100162ac860d0d46156430680050b1d069601f810a83431c8473886de83271e7418587a482ef0b743de414187020502000ca3f0001059e2e086be82a70c240a441458db61bc2007c5d1001d02a60a285d711e60ba40a988ef0ad602a20a9c16710da054c185883282cf32040a2415382a618042e588ee82a705140a987b10aca153c2c188f282ab06ec746415391e205142eb8833049623cc6b688ee828b1b6c47a4119984230745d18bd509e606942148118822b12941fa411381560d1a075c0c900660514075402b863a00ac1ff841081fb03f475b873c81fb14d415d40cf821e042c06782f881ef054c1c640eb800e044206bc34b1bfd032e4dc89b70be9030e2998d90815315dc611406783d21c140654049861619da009c04900ce004a04fc07b0ac2088c137409183aa0c8c07e8b56811b0acc15c85a30117036c1da8520808b011442a408987b2166a043c4d1010101be6948211063e09fc732404d998627b43654045808a34a4026888f0616190c108808904fe09643e3806f04d230cc732806904d6238449b89350ac224ac0438a470a1e240458785870a3902260268d4d111d021e026888f061601bc26a8081951207341e540759a9a09fc4ba826480df1e34026817f111d014e11f8162809b01bc03a87c70bda2154026805301f2204c15181ed056a036c0cc81590de624d203ac06f0bda2154026805301f2204c15181ed051a32ac7298159184901be029804d097e0c2417281ed06760a343e3804d00a6215407c88130546261449a4053808a014c2ec885480c30b8c34e4053809a036c7288e9d145e2402026c04d10aa001c2ec8812809b215402680071026014c3e3806100de036c425853c80df24dc47082a30f1a248c22082b5139e036c1da853c80c3014c3e38855000e204c15182b3043638244954053800e204c42a82a30f1a0ad429e80e10e86103c14685ba809b215449a80610f8e092c02680071026014c1718d1100c715dc60140618f1a0134003881310aa0a8c15a8d2901c20844733874280a71fbc02980d70f8d014e2b288551a52086c734892a809b24d442a878d062e014c3f7857700de01840af8913009a204c16d80631805013642a878d126a014c3f7857700de01840af8913126e0c5c026406f80a624dc49a831710aa04540bb8e511026013602680638496018c03a87c680c70f9c04d406190aa2ed45dd824b05b60c943e3881312ea06a2029c3170ab601843648855126a1f1c125878d1c1a15f4326843112fa014c26484cf122605dc49184db1765018642a8803042234a4022405382b2057c6e58912809b21543c682a31526240402683810e8501363c689350ad20384025ca9f0aa501160038812800b001c36d8045000a183427f85f30b3208f423e40058096183427f84c509a20bcc64b80050a2e0cac02680530eda235457b88d280a7013430682f3192e012c00285170656011410884ff09a201840298a4f0a85018602989e11a49014e4b48904809b001430684ff098a0bcc64b87fd0fda1fe4026844f1a490016022860d09fe134464b8501039a001440687570fda01344f382230f29013664b87ed0c1a0bcc3fc804b0fd20d7c27f84c50ffa113c268875700e20f646958c4a800b1834179804b09fe13142688c97000a0134029853d00c2039c3b6835f0ed501864698d8d0a85014e54b8044809b23ac46a835f115d0016022860d09fe131426882f3000a23ac3be80e7152d001630682f3008a13fc2688c970a0207342b28a97147e07ec767804d01ce113c3b6854307b2312c19183210aaa0014202404d89a228fc0fd8ecf039a386419040458096183427f85f3008a35e423c863316850116149860d09fe134464b8501008a0a44278804b05e60e1c262832b009a10d41f681690ea6043c51f8b7916ee2dd438a83c1113901361d28d790fd222fc44e876b0f5a0cac170404b8a0201340fc87530095013630684ff0be60134531823907a9013630684ff0be6298c026823907a50136280860d09fe13442f98a6305360a640ff81b90516325c179810f0db60f2463f848d046e0472025c08b1905011630681c4803f001c038400f83ee2032001c239003e0bc41628003001e07b41788299159e2f3c02e86a717aa160473d8bd68007003c17880030472007c56e4003801e0bc414c8e7b000608e4573852f15c9000e1788003001e04bc0be831b1ce61a1425e81dd008a13cc11c8ae2808b08e4570401f83da) (ReplayFast.packedGroup 6 0x15e20a3c11f00f202f428a8590806f00dc22a81470c8100de0a3811f0176115401b82c70bce055c0b281ac806f051c08f80bb00f205cc0a8803682e7170c38389e482cb1b8436d88c90bfa19ec66240b98db60bb201bc4550bca179c12482c7006e02e20abc11f00f2170c4f2870702ae19f428a415780f227940a3811f08aa0b1c05f85f30172005c28a4147823e02ec03c85c3028e17942ae89e502ae002c28a8ce90c3a009424a823b017d009600580250e3e15dc61d8c3107f230fa0abc45500f2047c0a385e50ac617cc2e1867d1a7e0be20a3c147007209ba0a3c14702ae05cc00d80f3143a0a9a0a3c07902ca055c2e18204814b02940a3416582ae05cc22a816482e711542448af5090d055e03c84550b8604ac0ab8041017205cc2d94177800e035a0b9c5e102120d3463341658bce0be20abcd6108aa1a1c13341518272002a084c1090235047e2e685610f4601e432e89e50a26015437240bb975a2bc46568bad0175045e1cc81fe817701e42e180bb0c3a20f422a8853000e35cc06bc015021501e608b80d708aa047c03c8c85143a0b9c73182f90be608d41334079823e045c03c81050d190506005849482731574092c29104d501e608f82ab055e01e4085411f8d52045e22a8079055e045c00d411989a605da06bc0d700f3046422a856300f20b7c01f826e8233005c22a88530be6135401e82530d5211ec13340d7855e115400d80d71556045e1a582d5091103a600583c281af16d406b837101d2045c2f9856115e2080c11f867101ae176c07481170aba17cc5788203047e16d41b881eb0ac215ec0058c1d18460bb434a82770e3d045e07485b501ae0dc433f8203024a3a044c0841c81d316d406b837105c603a433f83290d4103a617182af0036035c15585b508aa17cc578811914ae05cc0858c6d022e0d5408f80e913fd046614681f10b6a035c0f182e3055e006c2dc84550b860cd432382a91b3d035e22a8119155613f406b8484823337fc2f685eb055616d42e181190cde04e40a0841c827316d42f685eb0b860464726866f0c1e36a418d813902fa08fc0a886791c5e09b4204800b04f105462e185ed0bd616d408c866f032a09b208cc5ed15e217ac10181510232065431a41198bda2bc410181390bd6115433c83550232047c204820704d905462f68af1040617ac22a815082730abc09c801a82a309bc619807f03220d5408c4139865e17b45788203047e0abc2da8db906de089433841199ade37d46b440b982ca02e402f4117825a0b4c165850c817b0dac35440bb975a19b200ac117025602f42308aed002a0f4405d8007021e11dc16e812b017a045c05d8007021e06242e1846115da00541e880190f0a191205ec117025639541e4801507a2118424380bb055e006405e8007021e170c1bc8e39039204e408c82af08c200640ab8682827302f408b80bb025639541e48007021e0de4108815105c604e41bd81839a5205120a8c0bb055e04ac2308117017a001c08785c3002a0f4424380191c72072408cc7850d0502f60038151022e04ac72a83c9002a0f442308487074202ec08783790db602f46ae812e817b1b6c1718c81039a04ac15780bd05b204e408c81c903c231ec07e4151822e04ac72a83c908c202ec00c8007021e170c1bc81510c8a055e08d820d049d05462e18203049e137a097c2bf0401045e05d8007021e11dc0a8410d83060c9205dc0bb00a903b611a811a817702ec0958e55079203b42e085231c0e0b3408d40ed825602ec72a8c89079211840f9848702ae006440b80ed025e036c62d8ec7046619d4348825707ee046c0e48117013604341dc8d170c890ee615c800e81770b9c05d415785ce084405dc2af02560b6400c80151caa1bbc21983b90392055c04d80bb04890f4e694883887a30e7419dce55196a12220ddc2390c1e0cec2c9823b066a06ec05b82d70c9a026c21a848a8677183c6b1833a879f268c4d285f4864f13043ca41bd837a318a0bac17510a6333421c420d864e31b410643c1828a17641bd429d812e0a746a543a5847a164a1d1c00705c10e662ec81dc8723135427c81cd033e28e403486e2871b115c37083b307c5072e07e8007001e03940e580e101b60e345178538871b28bc751878881fb03f43a0873906cf14fc022433f808608ba105c0e514d1028e69481dc805723744878d8d125d0096005871f0aee30e461f8c310836192419f86811a0612ec34980a309da082c23383670056009467740a38ae6111c57d80a316a5082e3868c40824f079c09341b784e6082c4ae4191836e06445a340cf86fe1acc581803f019d0dee6ae833d8e0200846528700819f033c19e4347863e34a413f8e44859b178416686ae8687136c30243259aba1b6c38b42bd8cba193a0d2c2bd03490c7641e85ed0bb506de0db811680570e8c0154113834e044a175c2eb0279047e0dd811e85c31b6c40c42dd8c22201a16dc55b07c9081622f820482472aac09142c591da1c2a15dc66d0e1907e62f68b008123084404840e3835a357407186db057620bc0fc876b15d6134441788a705461a9c15882b507a2011435285cb1bf2141443241f985462bac64940e385761a9c36d882f11920a8c2b482db0ed62a4c16282b5114e038c0fc42db85761a9c36d88c9105e0a8c45b82db0706227469982b5115e)) (q (ReplayFast.packedGroup 6 0x114288856f057a06d42a94047800e051400980290e1200741bd82a30ab6183c26987470a1e011c6298d490fd61b9c108829504c9011e3a38007028a00a4384801d06f61b7c03286e71a520a5410881a8803b004c2698747000e05142a2801d0e7a011c69189df198a022c3734047803a004c325810c803b15143a380290e12007404f81b505c6018a00ec01309a6001c067401381ea1b9c02383f7000e051400e86df021e28fc07680d90e560ae4108863d042608642af854b0e1a2a844c48a7308a61cbc009835b099238f45bd40f5800e051400e8a3f152e011c2b180290e120296146826a808f001c0a2801d147e2a5c0038145003a28fc3958a69008e1b9c390872b06b60d9431c873c808f1c84003801d021e28fc36f80ed04ae01ac2468001016a26fc4c78b5d07f22d7c5b3825916c50076076872b0e8e00a43848007003a011c3a480a50e4203c42f084cb0b8e1cf431e8a4e814b135c0238749000e051400e837b05461d1c37380290e1203b41eb89850612009c2e3863d0149011e0a3801d80521c2442880ed07ae007406c80470e921cf412b802901da1cac3a38007028a1c841c980f106ca132c07a833d01da0f5c003865b028903d6287817d0a9a0dec1268521080e08742ee858c808f1cf40148709052a03b41eb872b0e8e199439084d700f60994023857481db00a438480ed0e56036407a82111006047439e828d035209a4390839300d22c3a08ec0290e12214407640f581da03d401488510e1103d6014870901da1cf414687470e56001c0a28a4f0e420ae44e28a3e81db1d1c0da8747000e03b408e863d0aae15542858bf70a8903b6108811c81b300a43848de7067a036400385d90289022e1eb835b030101d60038c470289014e1b289428053001c0a2831b02aa014c01480ed011601d419e40ed82aa00a40a88749000e051430680ed0e4201d41bd40ed8e8e014c39e81510e9205542ae80f50e5e0f6467d402980a61cf40aa8007028a1b7c014872119da0502014c1510e9200a407a831b05b5036600380db109628fa014c155004a0c6c003814500a61b7c076812f064609d404583f70e6e05443958a3f151e00a45ab405382aa05443a48007028a0c6c002873700a61c8404f86df04061244395810f102a1c34537405381ea1cbc0a88749000a1cdc0aa855d0e8e0f6406c80530e56372433340d982aa05443a483f701b105563a386e7000e05141bd82a3061626120a8c747000e05540a881570dce18f414182610679055e003814502ae036c1bd8d29042231ac0128a3e82af001c1e04155800e051c0a883c1013e036c0f48a3e82a31d1c07a80f1138e01120a3c747036a35b40224141804a1caa08ec37b000e060a080ccc5020217fa07ac0f5067903fe34d86aa81eb001c0a280f502fe1b7a07ac30b01ea131c0038081028903d6003814501ea132c04040f58e56001c0a282a315261b7a076c709025e0c82074c2631afa1552045c7370e421cf43a382b101161cac6768365149e03a436f8a69042218f43a4839301b614ac58780f100d2132c0ce826881171cf43a382b10a1e009431e808b057103a639e82b1149e084409c863c81c70cbc44340bf8fda1d5c03587948177029c237845308a23382053c6db014d02ce68381ac814f3574053407f80fe1422058c2e303bd029e00386b714aa1af2052c2b91a521c04072883880f30a640dd8d1105ae091418780791cd236fc08e407992523442021c0e30fd100de1a58d3e806b052c02f80b1033500ae25087d2804b115403c811f006e03fc012802b008600d42d885bd000e08fc06b403580f2047c07f8173005719b43548d6102a1009607f8037023e02ec03c84550b860294012802b0d0603d433e82e3014e183c4b7402b8bc60b8c0308035023500960528037023e02ec03c84550b8602cc012823d005603d42f285e3028e1a3c00583b3113d00ae05980370176047c052823d017e17840a38021008a271401540bf814a135403c80bb023e00dc05980070442090410884550b86279433e850b017e06b40748dad0fd100960598037023e02ec03c84550b86009407a85e50bc6051c11e85990015009605980a509aa03fc01b811f017601e42e18aab03d6088411e80ed144619f401240ed86b227140ae4025848202fc2be83a5004903a6010851e8167029401b811f08aa135469b85c300f203b407a868c805700ac29b8726814f050407440a581fe00dc08f80bb00f211542e180b302aa279434180f519d20d5c55580a7000e15e4163823504060294005829102ad02965ea8ae5182a306c0528c10814f02cc07f85c308aa01e408f80370176055407a8aab13ca1a0c1ab8ce90a16137c0d282c70482080c108823d02ae126c5f68ad317ca2fa40538bc482af17cc557800a82ab001c0ad820301da09041278147004204ba059c0ff01a6056c05985e305c6018413d8155023502ce07f811f00f211542e189e501ea15e4059414794ee090412440b3806e11541638a0f0be617b4030828d016609b207fc079028e3a0474284330b862c041cf85e70cf900de01b80ff02ca051e304814681ff055c01b8c8508aa1aa417c80ff0be60a9a0b2caff006d055e1c08037806e055c6b0836b08aa0b046b9814682af00dc0a3845502ae0be4429817682af00dc0a3811f00f205462f389e5000e) (ReplayFast.packedGroup 6 0x16c0ee887502fe1dda057c6db121101d638182f7063901ce02d89630eb9016e64086db00b6001c3fe877d10820a8c012807480b7008448c884100b638244874063844e245a02dc7b90053001c58287fc80431ee448b804509462102008cd291081002e0058021005201cc2f485ef0b2a017400880b70b8216fc0318a5f152a2adc5608a790b0e016c12089310a3628b2031c0b70b86002c010805d005201cc2f485ef0b2a16fc3f7846300b6126452d861515650046010800b00520f2405b85f10bd216fc2e185ef0b5a0174244801101d626ec4d580cb00b602ba005c063005201cc2f485ef0b2a010c05b85c10b7e002c55183ab156502de010823b14e102be297804480c7031c021802900e617a42f785950be217042df85c300161b4c5608a5b15662a44205858501a900a6014823b004100a605b8063004201745388a7500e617042df85c313a200a2031ca75008602bc02180c700c62992063c0210b82170c30f40b7804217c42f4850909fe02dc0de40af94ce0ec45384063877a29c2010c02100e62742011c6db1129008603985c10b7e17140118a531566003c0108127034a018c10d893105060b8c444406380e602bc06385c10b7e008c559800b0742049c0d286890c5a18841198a530b8617bc2e281a704e2078417381d9150626c40c2810f032a282a011c0af023a049c011825700c606b40c782e70b8216fc2e185c501fa072c4cc8cfd007204444fb80c9026e270a0c7c0210b8a17042df800f0b86086c498858705ce0b440ec818f01f906b60398a5b14560964522418f80e6170c4cf89c90cc6065409b89fc8047047403980af018e17bc13581a714b628ac522802307421da40c786d315820944556402380e617bc08e826b034e296c5228273015e28ac01189f90b0a15dc56041a78b8216fc0cec021037d049e08e8073048904761198a750b7e008409340af815e08cc4a840af92ce00842df85c100e625344af858712621b5c2e2800f015e17bc1228947033a37ac10d82710eca256c0f082d10832255449f8275036204720d2ca25046629b20d0c53306cd06764a3851b12b1018e039806312fe25dc12c897a832f0fac482419190b615a442c41838db6004a093c5770fde29e2039c1830b8216fc0cb81910016049c17185bf0b82072c2f885e90b8617bc2e283cf021e01cc0d041918db6060c0ce85bf0aee06420cec1a5051e06742d785ad034e026c0968a8d1d3e294450c41a78b8216fc0c1800b04723a9a0d2c1830b8216fc005819d0b5e068434882e7053e1ae20d0c8090b8a17042df800f0b8600a40e58a6a833b060c2d68aed033a0a3c542419d8be217a462c8508832f08dc53a41918fde2b02093c05d024e3a9c634418f9566259c02187690c660eec5484183847208c41488237053629c448a85af0b5a286c53a802104863a9c04d8e9f025a072416c41818996158c03d83e906d2104a059c30b09b612b46a783430b3e06e418040ad86160d1a021c04305d20a2402140618a1e091a021c6db036602b4353804300c2060c0d688c90bfa2732030c0b30ed6132c059876b00c22194417868b0101010e41780b30ed60ac40308865061601343d68d290436010a059c82f04fa018606987e900c21dac0c087ad031e229c05985170321063e0c087ad01a61fa4417818f01a61fa441781810f5a01843b580ad0d4e065c44e806b033a17f42ec840301b6212c45b419d9192034c3f4882f054606043d684c708ae0ad437980db14b1065e66186b28323034c021418181a61fa4030876b105e31cc0c04061905e02b435380610f5a23240a9c4a30089018606987e9015a0184694821118662144171802501ed018606987e9105e07d430888c9024a01843d641258546054c4c240ad815a1eb400381250fd102b600387e9105e02b40c7cb05035902b600380ac8307145c1588042824b20bc2ae8d29042204920c0c025114d05de2a182b482eb07fc32181dc82e7173c00941659a5221620aec1c503fd056e427821b0fa5011e4d9804716262d120abc4cb129d00f62898561045a006c01e8374822707fc3ab87db15161f4a07fc69f01fd02d636d8d5d10e5024e0d38275022612f4049403b807602d468c837482ab133c32e816682a3385c0c7414d867e36fc17f41478abe38c20a2c12b1c710506003821107a61fe2056c5170085029e05380ac8127029c0494135814e12aa098c0a7090104760538cba821b029c65e40f7870e0bb41958c0e81eb238c3d7824b106103c6098814d002503b60f68196819f11741ce84e70909022e01288ea80eb2a4c475406380c6097412f8a3080c7284c12d8a16808f26cc2a3825d17f100a607e80f7026a0b142998044803b1e442b4878e8027036439b80290e9200741c987210e8e15142c6801307ae14ac2018827198a15441ad825b0e7a142c73786e6802700a400e80070a8a004c0238457098e1bd41f184d90bfe01d469e8175004a0adc31e404781b21cdc0148749003a1c8400980f10a560d6c20180251ac20682014c01d0e42036439b8747008e1cf428780290e5e03c46e48557189e16742588d4f05fa0cf2014c0470e7a004c0148709000e05142638457085a374437340478e8e011c2888044808f00743a3855900521c2430780131cb603c42218550803b004c3a380290e12007430780470e7a)))) (q (q (q (ReplayFast.packedGroup 6 0x266012800d8db6001c03887cb001a000c10d8164801b1b6c04c8005127200341848a990089003604c81490019026636d8925001a216400380710546026430782550ab224140ca8011132e0ad40fb8012827b0b9409e40998db62494006893905c6011454c89f50b520c2426c8ab10086019c6aa81210729003636d800700e20034027c5430bb22162006c6db02a20034002804f124a010c6a386db0f1e1f2c42c88e300d610f44e7835b01321aa41d38010801b1b6c0a8878f10b21f2c49c8d4711c601ac20789251996100c1ad83d702de19b448580ef0be60e5400641518db61e3c42c800700e20a8c0a8416f8db61aa4504835b1996238a0a8ce3f002504b629b8042824b009448241078db6216449c896306421f2c0e683470be60f2a006c6db124a004449c8043088a1e3c0af800700e2264434b890500263a0400682e7176d040e36d87cd0ad21f2a07dc6db05321fba031c06305c1019e03382e3046208e408d80fb06920db41be8dff030903ee1718067112208e414b812b025a27041e6809a80cf1b6c17182990fde15dc07c855f1a7604ac03340f98db60bb460f40f19aaa0042049c0ab012503b604b815081c715a41ec89d7189501ee265803100f604dc081818101c503661428010819f07bc44540c585221752052c4d3199102861eb808787b6004202cc35f0085015e298846b062a039c1568542806300c42f280a4806308d4119811a8007000c018808701d900c63c481ad006223ec07381b2806306b40628003010e103c4444003909e06b402b801300b2021c4448031035a015c009891f00060282018c1ad0562015c009891f109e021c44481b9019e000c0188b170c96010c24e84f505c6111403c8930819f06b402b80c581f6004a02cce410f11015e42781ad0546015c06c878901e203641c0809880af021c44482e500b2015c10f81f903ce0c5c19b4057962e0044021891f109e021c44488fb00ae264464a87891bba24c202cc129109e021c444822b0d222dac02c8789039a079c06d809b030e033c00840a181f20042043c1ad109e0c6c04380a1018a2a22050c087109e0c6c0dd80a0810f0c6c768884f010e05fc3c440fb8f1203840d940f9932e03e2078ca9311f5036626580031112001c406884f1da20202023c30b0101000e00385e1099603c408380030ab6183c06c400381f603c4296892f008e0b940f6884f101a0a8c3e089310ad22614184833300062ffc6018b6d0a51041e07d891f0062213a07dc0fb000e041a07dc4cb00f603ec0698181024a221a07dc0fb03da1b2c06d81b4824b178409b83311389040e06981810205041e40688dd01f6117442781ed01e2247c03a893109960a3417883331b0e0c24724826d02b201a416483e281f7004c406802511f603940d940758c1e06c2023c84f0026247c0dc84570f82132c40682a30062192c37b892f130a0c2417183e700ea011c0b78c68808f011c1998cfd13e20e3207cc02511f503c618d80ed9112103444480070f8220344978125109d028644487c11da20c7c003880d01172fec694403180621cf40dc8107014100c63e080f9101a0a8c694803111123b44045831e806303e440682e70bb2036c27681ed01da00c409480f081db37740f680fb01da03dc02e80f08377213c553891f063606f40e681d70e7a03e440685d9068e06ec06d8d8e837b2a2442741bb911220340ac8857109d041e06d81070bb220320dcc8fb000e36d440641b5901a06ce2ec884e836315740ca41ad800e20320d3c6db120d03f62b184cf01f903ae0758d3e834b34a41088c328017002c238419580160eb20c7c00b1be506160058b0c8273002c323413780163142093c00b1c9904760058d9a8223002c65940fd8016278a075c00b0c39036600585f481ab01c440683150d31032e42d81dd104635dc3ce40c989920042063cd4d0117096470240759a6e08ba008cd5d002101ce1b983851bfd018e2b4807080b714ec0214029893a010a010c30b00dd004636d805b0422008400881391231004602d8029121e01cc0318029121e004446a8519059e245a039c0290342243a031c9df122d016e48b8029121e008400888d5149e022a026c21b128500a601080290dda2462014c021008a21044288df910f5008602287b900c62102008c05b10820044487809f122e1ee411380448023002c00889190ab6016c26b80290c1e17d401087b900f60a546734029908221ec185805b00421ee40268072804300a4420401180b60044487809f0041004600887b900ea2102008c0070ffa016c6198211002101d65a5891680e7001c3fe405b80ea1b6c02d877d00e605fc42040af887e010a039c007015e01cc36d8e430ff9016e02d80af00e61b6c721887a815f02bc36d80730526036205bc363008502be36d807500b621ec3be81d11512210203ac29300e701d42eb807280eb016c06380af0db601d4420408d8436023203ac00700ea2a2c3a740758db605fc3be4073816e01cc41f805b10f22a2c3bd407380e6016c03a80c78db621ea03ac05b000e01cc40d875d0faa0a8c2ec8a9301b6038403a80b480e701cc003874f0f9e2a2c05b4073816e031c064877d0eb201cc3b78a890bb236d40e680db05d61b62039c30b004a01cc3a540c9816e031c6378778818f35740ea8a890db6210205bc00703fe) (ReplayFast.packedGroup 6 0x11400080e9140e04f2000c28d00760a646308007034e016c1ca85d304320002074c28d0332098c007803b18c20a64003818904fe015c006857703e617640fa8125031e03a415c825d0001098e63080070306003c0cc8189008a0a3414c827f00ae157c00681f30a2208b42ec80d3024a04f41058ac90b1909860bc804f140e04da0c4c0450532001c02b818900b60904170425f8532001c12dc2e100ae09020cccc61053206642bb81f3099a1844611832d0a1107d62d88a3514f5066614c8c6103e615dc022819903ea011414c80570bb227d409241f589b2001c02b8ca1021e2dfa0ccc29904fe31840038198801f3184146829904fe001c001804500ae07d40ce8a21001d07d60cc80030d5a362c0bb41999b160b8202bcc61033228ec00381f70b9e003402b861b0089066665080db03ea13440cc81c305c6077c2718c68840b10bc1024257837a03840da42558a1e14844ef822f0419094608380868493000c2878521130a056a123c9690019090e26c808684831764092412d808a04b400141fb8476067c01581fb099e24ea0fdc61105e602fc28081fb09e2000211dc23b064208f61858194847708e40e68500847306540188a8b03fd078e1d081e280870ea40214237877e010a119c445008508c62478042845f1504021420f894a13aa102c4a507e106b625283f282f712940bd4011885600420b3c423002105861f1801082af139c008414789d200420a0c4e10021047e2328010821b132c0084107898e0042080c4c5002103fe22e801081af178400840418082035a071c5d7028102ce269814680f3001c03c402b805606ac022402b81660b84187819f0056000c0718011032a00341858601198a167c30284a91c51038e00680b305c20c3c0cf802b000606541858cc50c020f5c07f40b38056000c2bf80b3001a018c02281a10b962be40718101040903fe302859f09b2041c18140e38ac630ba059c00d005600440018569198a0f640de8563076e011204ec9410d8100ae05985e1032a00ac00284c502ce06b4170402b805606f40ca825703d207fc071803101fe0b842208a8b033e01142e5856b153215b42c683110626043404e8a7f02c21f0a07fc30f1516067a071c11f016600ac0de80e301fe0b82071c1ff01c6141c26c89f50089038e22081850daa26bc27d84d9039a382c1eb840300d2055c31840b3804a00440ca8185089e038c1878005033e02cc0ff40e3805606f400880e3032906b60cf81559bf20112071c2e1001a018c04480e305fa3132015c09f006208bc03181ad02aa067c107819500560c2c7168600841f05540cf809f0dd200c40c18949032906b60d68851033d06b611782e103fe06b4008865d0636184c107422f813e00c41878005033e07fc5458194845b084c00680631bc20112113c2e31bba01e40c141af8546215c181816f061237520d6c00d004a061426d844f1a6606f42b181af07ae0654257885f006106066e8800282e306c40ea816e82cb0d840214149837a086c0df410782b20a12045c1f101ca3b040c14071887a010a037c045130e003200fc17100210036003800d003e06040d6807102fe052200fc01f02ca0524006818106160c7c003808b00e1007e00f800d03020524185806f020d0886173818280af1b6c02b421f8db60f1a0cbc6db032d000e36d800281971b6c06540d58db603520c8c6db0321050636d814082b71b6c0ad41538db6054a0aec6db02b9044e36d811281eb1b6c07a40bf8db602fa10ec6db064d03de36d80f684331b6c38d401d8db60072015c6db005504be36d812e80031b6c00041698db605a20c9c6db0325011636d804484271b6c18a420d8db637aa103c6db1539081636d846c84031b6c1c441f98db611aa0fbc6db147d04ce36d813283e71b6c3f7413b8db604ea0f8c6db1d9d07be36d8e1883d71b6c70a41e98db61ad20f3c6db0d61078e36d854883c31b6c41141d98db622020e2c6db11a506fe36d87ae837b1b6c3f641bb8db621aa0dcc6db11c906d636d876c83671b6c3c841b18db61d320d6c6db0f1d067e36d87da832b1b6c3e941858db61fe20c0c6db112505e636d87b682ef1b6c3e641738db61eea0b7c6db0f49059636d87ca82a31b6c49341498db6216209ec6db106104de36d879c824b1b6c42d40d38db620e204cc6db0d7501ee36d876280eb1b6c3ad404f8db61e52018c6db0ead004e36d8774801b1b6c04c89050db621640278011001a1e3c0af8031190e13646398071058639442258178801b007c36d804f001a10344928ab100ea24e442c85d9034a036c47184411c9626bc1c881cd1d9204f40094075861e0032018c6db10b2013c008800d01a601c403a80310f1e052403d40318db6013c092892500ea183c0218011001a00c44b781371b3224120a4c6db001a034c038817d004a150a092c6db001a01d4069807110b2013c008840d0f1e01ec070817280f7057c0c383391c9101d636d885901a601c41518075013205da03ac6db1272010c027800d081a2494558844509ea2a04092404f8db6026403a8007009e01c203ac6db10b2003403a814900f6034a0a4c00d034a01c203ac6db001a01d449c8099081a2494265890510b2238c220814903da001c038815100d2101c587835b0f86000a0a8ccc3033d052636d8099120a21640098a07003d)) (q (ReplayFast.packedGroup 6 0x2c0c18009001e0dd400cc00b05c62aac00785f30abe377c00bc57703e603e200ac00f002a00d43634015802a003c00b8039004e1fd4012800f007200cc1c2800b01720b8c0148bfd06a60ff407a4017802a1fd40078385002e002c22a86b3058e041c0d680b9001a0b8c2bb86fe802b37f4007400b801e00940058017070a1fd41298015006600e40828037003602cc00c4037801e002c00a8035807e0bba00dc12f040637f41c2801a804f157c052401b97c62b4411b8150803337f405c4015801e002c1c286a8801711540138de3001e001c00a801b004e212c3598203025e006401a8559049e002c2fc86e4806b060c05c8b5915a2095c0ae8133027e36da00cc00b004a003c01386b3010a006c425812f0406005402f85f701da1b941128e2f13f617cc05c8c65179d002e0078027002a006409581e50015009e013801500a9009e00d800f000e042c1c180268053303c57080431825009e00780150036001c08581630286036c0138aab07c20dcc37285e50bc6035c653807f022200d40d686fa804f009400d8183002a001c0418041033e07fc17081d7005236da00dc02701de006a013c015001e04a40f286a900e6164200dc455001e3a1474084331a8e006c2f380d7040a0be4013834b03921e1200dc5c9002a003c09481e508aa036c6428007044a0d1410882b90225005600786c71bbe179c00a8e8501de0e6c372401588aa003c3638379000e12dc09580cd024638e4177400f800e00542f68c7f004a11540a68015001e135422a84b501a1003e00a84d3004a135400789bf1d261aa2007c015004a1354001801b001e00c404681b0801f009400a84cd09aa041c2698003001e052401b804f0302009406d814f043900de10d806b03fe014406d83b5080e1164038401b802a1354001803700360234018401b802a133426a810709a6009401b8003001e052410d806b03fe014406d83b507ba006c20380bd00e101460c5815f032900de012804f0302009406d821d07ba1aa40288e84801f0054269802509aa041c2668037032a07740078b3f0442074c07080b0806f057c5958d29017d00566ae883d08aa00540798119002a08fc01b40418bb2032a01bc041107a115401b8aab07c210546a0831901aa122201bc02500820054642883d020a036c22a8083012e350401b80a10676071c18c80d585aa03aa050c455006e121204bc00302ca0aec04a80a1038102560f58172808300540208d608107020c0de4041802a32140208095001a089c08a4095808220f400a8095020a34fc6a0803702960d4419d810905aa047204ac025002a0d6c41e80f30006115404a8e9f090a0034287804106a60944022817b15f2274c290829d0419010600a802506b60034001864b0081025600a883d01e6115408c8015107a03cc0828095012e115406b8157134e0d441b5834b067604e43388b48812b009422a8095038604644e94097802a20f40798de702f6066c107835b002a009400180971a32192c0068041844e095200acaf1107a010455580150576060c012845501aa036c0e0c04f0303176409b4015907a19b400a845510a607020a8c4fb02a205ca06ac1eb030200c40e98c8f1076136404383d701a907ae00181ff160a077200fc01f07b902860c081bd00e213d426c84db014210020efcb05000506260c48044831f00ac0278005031e000c0fd84d1032a00340f58dbb19ee0c141eb80e8833300ac0cc804e8397013c30181998b3e0924006418f861208f40cf8299045105d603a80e701a5050e0cc810d09a205d40e5818f03c2077417a8d970285063e08684d102ea072c6438199000e063c18582fb033e07644cb82b505ea060c06d8b6b0461072e0cc84d502ea043406980b50616063a0cec20b0305066600384d7037a04f40dd8d29054617cc7028d4d015a09640df418f8c0616740c74175800e134408684db0be607740ec830b03fe05d418f83471a5209640b9418f989e00320c6c2310b2d062600681f31bc105460ec8a3702a1061e6ee8182828f001c0cf4143830605062138230824301140f98ca8813703fc008814702ae026a08acc81000207cc17185771846001c08a802b10a2000c0e581a1048104560c181f30aee308c0228007180603d41098d8d021e041c6ef866d000606741ad8606821f084c13081f9049603940ee849314d503f61718045000e15dc61180f900b6096a074c15902cd02c60c3800f0319020e2ec813c80130b8c03c400198c2000400380090306015c171807903e615dc5b88143021d000600080b080fb3184308827b0612001c015830f00ae176415a81910b3e1802004c2e3000218440ef8083099e00243508333024207f44be842f00fa04540a0407d92fa005c1a6807c80130004630818300f2020c07480fd1cf60022074cc61030601e426c80e881070ebc04140e98612001c02b8a150459020e00081df18c2060c03c80e903121934003802b010602fc0318b4e8313318400080e90612136402b8a1481d3077c00380570c221a8419981cd031203a2007c00f026d06262ec8137027a279c03a40e9806202fc0c6403b816e000a007c06b02790006146800718c2060c00781990312098c01d80e900020982074c28d05323184003822c80770114308825f00b6152c1bb82090b5627ca000c26318c2060c00781990312) (ReplayFast.packedGroup 6 0x8ea007c00d001e15a407382b9003a0c2c1868099152633ac06e8e890096168c01785510682129c09a86590cd625142cf86cf02d617fa00ec6010b3e2a4a007c00d00ea00740da830b10ae01242cd860502b203241eb800e8037006c00fc0d3000e02d400c801302fe061200dc00d003215a400d809900ea001c0ca8a9302ea2a3c67580dd0b4a0a9400f804b005e0d74098858d0cd206da00fc473056a168c564401b8032006c03d8c73028d006e0068569061612cc2cd80890c0a167c1eb84d91c52056406c4019800e00340148021028600640de80470279006600c8003003e15a40d08060803300a40a18019030a034c0f780808033007c01480230042050c01281bd027a06fc024885702b2158400d801918aa0582012c569028600ac012830b0b361804044860507ae167c26c80e91c51009609b8223004900ae2b485890b1602bc13f8155032a04dc3e1822306b617540ce40298046008400f80b502de06ec0f08007033e281c6948183042200342b48029004a335c0ec8cb709b21f92012c5610ad23a3c1ba850b007a0d6c3f28025008500a60cf85d901b6281c0c18d2902fa000c6d082e7006608bc06781d88047008c01081bb003e050c0f0800d0ad2092c62685530aaa1b442d183d709b203a41834023803e008c0028021146e0a0c18f830d061607bc09e80290a2e00ac02c8099001a06446c88d5908760fe405389c70a4a078a015c283063e0c2c1058183084e02bc0c88d5880530ac4001815b00a5008e00f8d050021008600380210046069401540238042007c01181530019008e00680050206007c010816f000e013c0248193028603fc2cd83d704861812010c005003e008409b819103c201140618ca900060c246c8855f008a016c5028395028a152a010c01f013e000c02281a10ad6297410889bd04c9007e00283a3000a008c0a18047024900460038194800b001c0148055000a0044015804f032a07fc1858239030a07a45448d4d1d8a073405581cf0502060c34881630fba000c0e5847502da137401682150175004600280550052001c008801f004200dc0b48a8b00d5008602a8007000a007c0088029054634a401080c702f1008610581830bb2036c5b58163012a34a40b18003042e176406f802d054608c4500846f1b4a11440f381af02622a2432b80c0803f004400280290042034c0ee81370416060c0a08a6901b62804237801f0b4a36940018559072a058a010c02900ce034a008c0050052004401080670286082c0ee8183007e08440628163046204b42d080028043014402a401180420152002c055000e00440c2800502f2008601080d2800b00440038185000a000c014804c802301540148007002206541858031037a133c0ca830b0056183400281cb09b2066411d83c50076060a018c02b000a063c26c81ca8023015401884ed005215fc185806f0416215c0ac801101ce01ac036401188e62bcc226859d0202370c008406f800a000c276857f02fa176469480e5043601b61518a891a9a215c70280ab034609cc143867303b500c6014828b026e0014018406799d601d202ac05503c2001c0cf80b50116176202ac1e1000e067c05a80290416060c02a80031a52084410d816f018a1f7c02fc12d0b410156003819f005202d4105818300aa017c539807b084e058a02fc0b508d229a202ac007033e00a405a820b030611bc2398ead0fbd010e26c80f0806301340014029800e00c40cf81e1005200c4021816f016a326c02a81ba808700c4003819f06b607840218d288083067c05a807b18e60782018c35b000e00c40698185004205e406981df0ab2038c1ba40318062001c0ca830b00dd00ee1858a891d8a180c0e68aa903fd00c6018803b0aba326c020805586b60d944b08002808302b409e403b80620154020805f00760014051403b8006028c01d84ef0305017e6948136808300c402a835b042235e40018365043606fc020817280ab0d6c6da818300aa04dc69482111af2000c21380b680ab050c1ad803f0087084410d8d79000500fe6da818305660a842cf82e70d720c2470b8d4f198e026a018c04300aa019c1ad805f000e00c401f806d016e08c40018d790422315c073806a80db001c02f80311b6a1efc0c1406b80ea00e415180c6806300c411d81d509b213dc36a87bf0461019e02a800500060d9402180070076060c0fb8067000a000c30682b90f2e0522033c60d037a00c453081d11961017e00381ff043e0e6201dc35b000a1efc01d4055800e004c0c2817f01a5010e003802b0aba010c028817500ea024415c4051800e00840154043800e00ac2ae80ad05160772020c13713961c8a01fc13702de05cc0b88a88807334a40ba82b8806f087c08b403598e606ca019c4411b4e0e5c2c6824d0a3617ec203402983e21762013c22f0b4100961ec87191ae1006e2b085b7023e01b41a7401982c2360c0084017800e00aa00ac059139d003e26c8166801705dc11981728013357400780091d023a14219800b06f2188a005c0091d023a14219800b001e2aac3368107041e0c5c03387fa8013003c00a837f06f2060c005800903e603f200ac0150306002c00384551ac20b8c004801b002e0b1c085847b025608d471c811b0aee07cc36e8019024d005e005818300122aac00684d3022a134c17180168037))) (q (q (ReplayFast.packedGroup 4 0x44007817d01a604dc0ee8099046208cc27d84f5031a136426e810d01fe021c1eb800d0ad2166c413858d012609646d840118562003c2bf800d0022060c0878188802300440098211001a152c007857f000a0bc40f6805d048a09fc14b80fb0b1a04ec00c82a30de626140ac8309093e274a00cc1dd088204f2009c00504560062008c011002500660c18db11a52034a009c00f000629740224011800a379c001821b026e003c0bc800502e6281c0c1822b0021003e00282e30026003c00c82110071003e002800f00f2061a00cc045001e001c002830f001a084c0d58de08027003c002807903060e3c70480130032125c00180b7000e0014007830f0fba0fbc10d82468027003c002830f1bba001c001818502f2004c069806500190066007800500f2060c1c78e09000602dc02f400f874604940d38035024a006400781a50745003e0078003024a001c170820d1a51003e00c809f008a003c00640198372069c00680190006293c00d80070419006e00381b9001a069c00c8003149e0844100800505c2082c03e818307160bc407b4019801a00144288045001f05dc30d824b024900160028019001e0e8c1038240802308c405b8026801f006400780070081003e00280190036007c0078011000e018a008c01100320c2c30284d9000e) (ReplayFast.packedGroup 3 0x60028057001e15fc15a82a1000235fc184812080230a8c00882b50016001402b821e8023002c158801103ee1762008c00f0bb2036c5b5800d8466006a005c00f000a002c206800d03ba034c008809f044629fc00c80770026165c27a810d01fe136404380f10ca60272009c49304620e2c0c1401180160034002840d001e000c0088019011e0112008c00b000a0a344e2400d801606944ba800b000a1034008828d02fa003417881ed1b0e09aa006c00d0006003c2bf80050636060c5038d290152065c01981c480232144002400b800a379c008801b001a004c008800f0afe054c005401b801e011402d87d08027)) (q (ReplayFast.packedGroup 2 0xe17480018012001c000800f0afe08b400b8001800a003400881370002003c069828d10a2000c005821104d206a4034813d00322c3a006c00d00170044069800b151e01d2006c0110002077400780d3001601d4006813d00323ae400a81cd03a61a440c1400d802200040ee800f0562056c108854b0019) (ReplayFast.packedGroup 0 0x182890001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25945 : (runProg 6 (evenMask 217) (s25945,get4 s25945 0) p25945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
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
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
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
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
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
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h83 h84 h91 h93 h94 h104 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u81 := (R u91 (R u84 (R u83 Z945 83) 84) 91)
  have u87 := (R u91 (R u84 (R u83 Z948 83) 84) 91)
  have u115 := (R u91 (R u84 (R u83 Z952 83) 84) 91)
  have u20 := (R u84 Z970 84)
  have u85 := (R (R (R (R (R Z1075 u69 69) u81 81) u87 87) u93 93) u117 117)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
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
  have u67 := (R u83 (R u71 (R u65 Z126 65) 71) 83)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s25945 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5398 u115 115),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z806,(R Z6312 u28 28),Z806,Z806⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z7650 u28 28) u85 85) u116 116),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R Z296 u69 69),Z5636,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1184,Z6580,Z1184,Z1184⟩,(R Z2188 u108 108),Z3644⟩,⟨⟨Z482,(R Z5781 u115 115),Z482,Z482⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6886,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R (R Z2502 u104 104) u108 108),(R Z4824 u93 93)⟩,⟨⟨Z654,Z6060,Z654,Z654⟩,⟨Z1756,Z7173,Z1756,Z1756⟩,Z2884,(R Z5037 u115 115)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5518 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z902 84),Z6376,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1990 7),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3326⟩,⟨⟨(R u7 Z337 7),Z5666,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,Z6644,Z1235,Z1235⟩,Z2262,Z3823⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z5844 u115 115),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6908,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4857⟩,⟨⟨Z705,Z6128,Z705,Z705⟩,⟨Z1818,(R (R Z7253 u28 28) u108 108),Z1818,Z1818⟩,(R u57 Z2945 57),Z5241⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5564 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1010 84),(R (R Z6480 u85 85) u108 108),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2044,(R (R Z7851 u108 108) u116 116),Z2044,Z2044⟩,Z3386⟩,⟨⟨(R u1 Z392 1),(R (R Z5698 u115 115) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1337 u94 94),(R Z6710 u116 116),(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2346,(R Z4495 u115 115)⟩,⟨⟨Z564,Z5964,Z564,Z564⟩,⟨(R u1 Z1666 1),Z6951,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2678,(R Z4895 u115 115)⟩,⟨⟨(R u71 Z745 71),Z6176,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1835,(R (R Z7429 u85 85) u104 104),Z1835,Z1835⟩,(R u126 (R u121 Z2996 121) 126),Z5301⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5592,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6532,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u121 (R u107 Z2125 107) 121),Z3471⟩,⟨⟨Z452,(R Z5745 u115 115),Z452,Z452⟩,⟨(R u91 Z1424 91),(R (R Z6843 u28 28) u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u107 Z2428 107),(R Z4770 u93 93)⟩,⟨⟨Z615,(R Z6012 u104 104),Z615,Z615⟩,⟨Z1724,(R Z7110 u85 85),Z1724,Z1724⟩,(R u126 Z2816 126),(R Z4986 u115 115)⟩,⟨⟨Z785,(R Z6248 u85 85),Z785,Z785⟩,⟨Z1895,Z7460,Z1895,Z1895⟩,(R u126 (R u121 Z3156 121) 126),Z5357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5404 u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z810,Z6328,Z810,Z810⟩,⟨Z1957,(R Z7733 u28 28),Z1957,Z1957⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z306 7),Z5641,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1206,Z6592,Z1206,Z1206⟩,(R (R (R u107 Z2239 107) u108 108) u123 123),Z3651⟩,⟨⟨Z486,Z5821,Z486,Z486⟩,⟨Z1553,(R Z6891 u28 28),Z1553,Z1553⟩,(R (R Z2506 u104 104) u108 108),Z4836⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z6076,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1760,(R Z7192 u28 28),Z1760,Z1760⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),Z5045⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5525 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z906 84),Z6392,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1996 7),(R Z7801 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3353⟩,⟨⟨(R u7 Z341 7),Z5681,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1254 57),(R Z6660 u108 108),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2310,Z3868⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z5854 u115 115),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1640,Z6917,Z1640,Z1640⟩,(R Z2610 u116 116),Z4865⟩,⟨⟨(R u7 Z714 7),Z6140,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1822,(R Z7260 u104 104),Z1822,Z1822⟩,(R u121 Z2950 121),Z5251⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5572 u93 93) u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1027,(R Z6492 u85 85),Z1027,Z1027⟩,Z2053,Z3413⟩,⟨⟨(R u65 Z415 65),(R Z5703 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 (R u83 Z1369 83) 91),(R Z6738 u28 28),(R u91 (R u83 Z1369 83) 91),(R u91 (R u83 Z1369 83) 91)⟩,(R u126 Z2382 126),(R Z4571 u115 115)⟩,⟨⟨Z577,Z5976,Z577,Z577⟩,⟨(R u1 Z1678 1),(R Z6995 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R Z2690 u20 20),Z4901⟩,⟨⟨(R u71 Z751 71),Z6190,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1848,(R Z7445 u28 28),Z1848,Z1848⟩,(R u57 Z3020 57),(R Z5307 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5603 u115 115),Z247,Z247⟩,⟨(R (R Z1123 u85 85) u94 94),(R Z6544 u28 28),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,Z2140,Z3521⟩,⟨⟨Z461,Z5765,Z461,Z461⟩,⟨(R u91 (R u84 Z1429 84) 91),Z6856,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,(R u107 Z2440 107),Z4793⟩,⟨⟨Z623,(R Z6024 u116 116),Z623,Z623⟩,⟨Z1739,(R Z7128 u28 28),Z1739,Z1739⟩,(R u63 Z2827 63),Z4999⟩,⟨⟨Z791,Z6264,Z791,Z791⟩,⟨Z1902,(R Z7472 u116 116),Z1902,Z1902⟩,(R u126 Z3200 126),Z5361⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5409 u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,Z6348,Z864,Z864⟩,⟨(R Z1974 u104 104),(R (R Z7746 u28 28) u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z316 7),(R Z5647 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1221 84),(R Z6622 u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2254,Z3689⟩,⟨⟨Z490,(R Z5829 u115 115),Z490,Z490⟩,⟨(R u63 Z1568 63),Z6895,(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u57 Z2518 57),Z4843⟩,⟨⟨Z680,Z6100,Z680,Z680⟩,⟨Z1764,Z7201,Z1764,Z1764⟩,(R Z2926 u116 116),Z5054⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5540 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 (R u83 Z997 83) 84),(R Z6450 u85 85),(R u84 (R u83 Z997 83) 84),(R u84 (R u83 Z997 83) 84)⟩,⟨(R u71 Z2019 71),(R Z7817 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3372⟩,⟨⟨(R u71 Z361 71),Z5687,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,(R Z6680 u104 104),Z1288,Z1288⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z4245⟩,⟨⟨Z547,Z5860,Z547,Z547⟩,⟨Z1652,Z6937,Z1652,Z1652⟩,Z2630,Z4883⟩,⟨⟨(R u7 Z722 7),(R Z6150 u104 104),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1826,(R Z7302 u104 104),Z1826,Z1826⟩,(R u121 Z2958 121),Z5270⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5577 u93 93) u115 115) u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1046,Z6512,Z1046,Z1046⟩,(R u57 Z2091 57),Z3428⟩,⟨⟨(R u65 Z424 65),Z5714,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 (R u83 Z1375 83) 91),(R Z6788 u104 104),(R u91 (R u83 Z1375 83) 91),(R u91 (R u83 Z1375 83) 91)⟩,(R u126 Z2390 126),(R (R Z4695 u115 115) u117 117)⟩,⟨⟨(R Z595 u108 108),(R Z5990 u28 28),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u65 Z1695 65),(R Z7018 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4946⟩,⟨⟨Z770,Z6204,Z770,Z770⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z7449 u28 28) u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z5336 u93 93) u117 117)⟩⟩,⟨⟨⟨Z270,(R Z5612 u115 115),Z270,Z270⟩,⟨(R Z1128 u94 94),(R (R Z6554 u28 28) u108 108),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3547⟩,⟨⟨Z472,(R Z5770 u117 117),Z472,Z472⟩,⟨(R u84 Z1437 84),(R Z6865 u108 108),(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2463,Z4797⟩,⟨⟨Z632,Z6036,Z632,Z632⟩,⟨Z1744,(R Z7136 u28 28),Z1744,Z1744⟩,Z2838,Z5015⟩,⟨⟨Z798,Z6284,Z798,Z798⟩,⟨(R (R Z1921 u69 69) u117 117),(R (R Z7481 u104 104) u116 116),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R u126 Z3205 126),Z5376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5415,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z881,Z6360,Z881,Z881⟩,⟨(R u7 Z1981 7),(R (R Z7755 u28 28) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3321⟩,⟨⟨(R u71 Z331 71),(R Z5658 u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1226 84),Z6632,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2258,Z3756⟩,⟨⟨(R Z514 u27 27),Z5835,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z6899 u116 116),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,Z2570,Z4852⟩,⟨⟨(R Z701 u94 94),Z6114,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1790 u43 43),(R Z7248 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R Z2930 u104 104) u116 116),(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5549 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 (R u83 Z1002 83) 84),(R Z6464 u85 85),(R u84 (R u83 Z1002 83) 84),(R u84 (R u83 Z1002 83) 84)⟩,⟨(R Z2024 u104 104),(R Z7832 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3378⟩,⟨⟨(R u71 Z366 71),(R Z5693 u115 115),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6688 u104 104),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2336,(R (R Z4403 u93 93) u115 115)⟩,⟨⟨Z553,(R Z5869 u117 117),Z553,Z553⟩,⟨(R Z1656 u94 94),(R Z6942 u108 108),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2671,(R Z4889 u115 115)⟩,⟨⟨(R u71 Z736 71),(R Z6164 u116 116),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1830,(R (R Z7360 u28 28) u116 116),Z1830,Z1830⟩,(R u121 Z2962 121),Z5290⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5582 u93 93) u117 117),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1077,Z6524,Z1077,Z1077⟩,(R u121 Z2117 121),Z3446⟩,⟨⟨Z436,(R Z5738 u115 115),Z436,Z436⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z6829 u28 28),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,Z2401,Z4743⟩,⟨⟨Z599,Z5998,Z599,Z599⟩,⟨(R u65 Z1704 65),(R Z7077 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2809 126),(R Z4971 u93 93)⟩,⟨⟨Z779,Z6224,Z779,Z779⟩,⟨Z1879,Z7454,Z1879,Z1879⟩,(R (R Z3119 u116 116) u123 123),(R Z5348 u117 117)⟩⟩,⟨⟨⟨Z292,Z5629,Z292,Z292⟩,⟨(R u7 Z1143 7),(R Z6566 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2183 u108 108),Z3613⟩,⟨⟨Z478,Z5776,Z478,Z478⟩,⟨Z1458,(R (R Z6879 u108 108) u116 116),Z1458,Z1458⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z4820 u93 93)⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z6048,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1752,(R Z7150 u116 116),Z1752,Z1752⟩,(R (R (R Z2874 u87 87) u115 115) u117 117),(R Z5031 u115 115)⟩,⟨⟨Z802,Z6296,Z802,Z802⟩,⟨Z1925,(R Z7512 u28 28),Z1925,Z1925⟩,(R u63 Z3229 63),Z5380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5399 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z807,Z6316,Z807,Z807⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z7651 u28 28) u85 85),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R Z297 u69 69),(R Z5638 u115 115),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1197,(R Z6582 u104 104),Z1197,Z1197⟩,(R u107 Z2233 107),Z3645⟩,⟨⟨Z483,(R Z5783 u117 117),Z483,Z483⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6887,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R Z2503 u108 108),Z4830⟩,⟨⟨Z657,(R Z6064 u28 28),Z657,Z657⟩,⟨Z1757,(R Z7178 u28 28),Z1757,Z1757⟩,Z2885,Z5040⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5519 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z903 84),Z6380,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1992 7),(R (R Z7768 u28 28) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3327⟩,⟨⟨(R u7 Z338 7),(R Z5667 u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),(R Z6646 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2267 u43 43),Z3824⟩,⟨⟨(R u91 Z522 91),(R Z5845 u115 115),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6910,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2596,Z4861⟩,⟨⟨(R u7 Z707 7),(R Z6130 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1819,(R (R Z7255 u28 28) u116 116),Z1819,Z1819⟩,(R u57 Z2946 57),(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5566 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1013 84),(R Z6484 u85 85),(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2046,Z3388⟩,⟨⟨(R u1 Z398 1),(R Z5699 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1338,(R Z6712 u116 116),Z1338,Z1338⟩,Z2347,Z4505⟩,⟨⟨Z573,Z5968,Z573,Z573⟩,⟨(R u1 Z1672 1),(R (R Z6972 u28 28) u85 85),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2680,(R Z4896 u115 115)⟩,⟨⟨(R u71 Z746 71),Z6178,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1836,(R Z7434 u28 28),Z1836,Z1836⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5303 u115 115) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5593 u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6536 u28 28),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u121 Z2126 121),Z3472⟩,⟨⟨Z453,(R Z5748 u117 117),Z453,Z453⟩,⟨(R u91 (R u84 Z1425 84) 91),(R (R Z6844 u28 28) u108 108),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,(R u107 Z2432 107),Z4778⟩,⟨⟨Z618,(R Z6016 u108 108),Z618,Z618⟩,⟨Z1726,(R (R Z7113 u85 85) u104 104),Z1726,Z1726⟩,(R u126 Z2818 126),Z4989⟩,⟨⟨Z787,Z6252,Z787,Z787⟩,⟨Z1897,(R Z7463 u104 104),Z1897,Z1897⟩,(R u126 Z3195 126),(R Z5358 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5405,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R Z6330 u104 104),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1971 u104 104),(R (R Z7739 u28 28) u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z309 7),(R (R Z5643 u115 115) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1207 u20 20),Z6600,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R (R u107 Z2240 107) u108 108) u123 123),Z3661⟩,⟨⟨Z487,(R Z5823 u115 115),Z487,Z487⟩,⟨(R u63 Z1557 63),Z6892,(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2507,Z4838⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6080,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1761,Z7193,Z1761,Z1761⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z5048 u115 115)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5526 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z907,(R Z6394 u116 116),Z907,Z907⟩,⟨(R u7 Z1997 7),(R (R Z7808 u104 104) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3355⟩,⟨⟨(R u7 Z342 7),(R Z5682 u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6664,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2313,(R Z4029 u115 115)⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z5855 u115 115),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1642,Z6918,Z1642,Z1642⟩,Z2611,Z4866⟩,⟨⟨(R u7 Z716 7),Z6142,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1823,(R Z7297 u28 28),Z1823,Z1823⟩,(R u121 Z2951 121),(R Z5253 u115 115)⟩⟩,⟨⟨⟨Z141,(R (R Z5573 u93 93) u117 117),Z141,Z141⟩,⟨Z1032,(R Z6496 u28 28),Z1032,Z1032⟩,Z2055,Z3422⟩,⟨⟨(R u65 Z418 65),Z5705,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1370 91),(R Z6754 u28 28),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u126 Z2384 126),(R Z4631 u115 115)⟩,⟨⟨Z583,(R Z5984 u85 85),Z583,Z583⟩,⟨(R u65 Z1689 65),(R (R Z6996 u28 28) u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2691 u20 20),Z4929⟩,⟨⟨Z754,Z6192,Z754,Z754⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z7446 u28 28),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,(R u63 (R u57 Z3029 57) 63),(R Z5308 u117 117)⟩⟩,⟨⟨⟨Z267,Z5606,Z267,Z267⟩,⟨(R (R Z1124 u85 85) u94 94),(R Z6548 u28 28),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,Z2145,Z3524⟩,⟨⟨Z467,Z5766,Z467,Z467⟩,⟨(R u91 Z1430 91),(R Z6858 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2451 u127 127),(R Z4794 u115 115)⟩,⟨⟨Z625,Z6028,Z625,Z625⟩,⟨Z1740,(R (R Z7133 u28 28) u108 108),Z1740,Z1740⟩,(R u63 Z2830 63),Z5000⟩,⟨⟨Z795,Z6268,Z795,Z795⟩,⟨Z1908,(R Z7474 u104 104),Z1908,Z1908⟩,(R u126 Z3201 126),Z5367⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5410 u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z869,(R Z6354 u85 85),Z869,Z869⟩,⟨Z1975,(R (R Z7749 u28 28) u104 104),Z1975,Z1975⟩,(R Z3315 u127 127)⟩,⟨⟨(R u7 Z317 7),(R Z5648 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,(R Z6624 u116 116),Z1222,Z1222⟩,Z2255,Z3691⟩,⟨⟨Z491,(R Z5830 u115 115),Z491,Z491⟩,⟨(R u63 Z1569 63),(R Z6896 u104 104),(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u121 Z2541 121),(R Z4844 u115 115)⟩,⟨⟨Z683,Z6104,Z683,Z683⟩,⟨Z1765,(R Z7205 u28 28),Z1765,Z1765⟩,(R (R Z2927 u104 104) u116 116),Z5202⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5544 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 (R u83 Z998 83) 84),(R Z6452 u85 85),(R u84 (R u83 Z998 83) 84),(R u84 (R u83 Z998 83) 84)⟩,⟨(R u71 Z2021 71),(R (R Z7823 u104 104) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3373⟩,⟨⟨(R u71 Z362 71),(R Z5688 u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z6682 u104 104) u116 116),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4295 u115 115)⟩,⟨⟨Z548,(R (R Z5863 u115 115) u117 117),Z548,Z548⟩,⟨(R Z1653 u94 94),Z6939,(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2667,(R Z4884 u115 115)⟩,⟨⟨(R u7 Z723 7),(R Z6152 u104 104),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1827,(R Z7340 u85 85),Z1827,Z1827⟩,(R u121 Z2959 121),Z5271⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5578 u93 93) u115 115),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1047,(R Z6514 u104 104),Z1047,Z1047⟩,(R u57 Z2093 57),Z3430⟩,⟨⟨(R u65 Z427 65),Z5715,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1379 91),(R Z6791 u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u126 Z2391 126),(R Z4699 u115 115)⟩,⟨⟨(R Z596 u108 108),(R Z5992 u28 28),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1698 65),(R Z7036 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4947 u115 115)⟩,⟨⟨Z771,Z6208,Z771,Z771⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z7450 u28 28),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z5338 u93 93)⟩⟩,⟨⟨⟨Z284,Z5615,Z284,Z284⟩,⟨(R u7 Z1132 7),(R Z6560 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3548⟩,⟨⟨Z473,Z5771,Z473,Z473⟩,⟨(R u84 Z1438 84),(R Z6867 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2472,(R Z4815 u93 93)⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z6040,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1746,Z7146,Z1746,Z1746⟩,(R u63 Z2839 63),(R Z5016 u115 115)⟩,⟨⟨Z799,(R Z6288 u116 116),Z799,Z799⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z7482 u104 104),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u126 Z3207 126),(R Z5377 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R Z5513 u93 93),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z882,(R Z6362 u28 28),Z882,Z882⟩,⟨(R u7 Z1984 7),(R (R Z7757 u28 28) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3322⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),Z5660,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨(R u84 Z1227 84),(R Z6634 u104 104),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2259,Z3799⟩,⟨⟨(R Z515 u43 43),(R Z5838 u115 115),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1606,Z6900,Z1606,Z1606⟩,Z2576,Z4853⟩,⟨⟨(R Z702 u94 94),Z6116,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u107 Z1793 107),(R Z7249 u28 28),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u57 Z2939 57),(R (R Z5231 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5559 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 (R u83 Z1004 83) 84),(R Z6468 u85 85),(R u84 (R u83 Z1004 83) 84),(R u84 (R u83 Z1004 83) 84)⟩,⟨Z2033,(R Z7842 u116 116),Z2033,Z2033⟩,Z3382⟩,⟨⟨(R u71 Z368 71),(R Z5694 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1322,(R Z6700 u108 108),Z1322,Z1322⟩,Z2342,(R Z4413 u93 93)⟩,⟨⟨Z555,Z5956,Z555,Z555⟩,⟨(R Z1658 u94 94),(R Z6944 u116 116),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2672,Z4891⟩,⟨⟨(R u71 Z739 71),Z6166,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1831,(R Z7361 u28 28),Z1831,Z1831⟩,(R u121 Z2963 121),Z5296⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5584 u93 93),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1079,(R Z6526 u116 116),Z1079,Z1079⟩,(R u121 Z2119 121),Z3447⟩,⟨⟨Z440,Z5740,Z440,Z440⟩,⟨(R u91 Z1421 91),(R Z6840 u28 28),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u63 Z2404 63),Z4745⟩,⟨⟨Z605,Z6006,Z605,Z605⟩,⟨Z1712,(R Z7078 u108 108),Z1712,Z1712⟩,(R u126 Z2812 126),(R Z4977 u93 93)⟩,⟨⟨Z780,Z6232,Z780,Z780⟩,⟨Z1888,Z7455,Z1888,Z1888⟩,(R (R Z3120 u108 108) u123 123),Z5350⟩⟩,⟨⟨⟨Z293,Z5630,Z293,Z293⟩,⟨(R u7 Z1145 7),(R Z6568 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2185 u108 108),Z3632⟩,⟨⟨Z479,Z5777,Z479,Z479⟩,⟨Z1459,(R Z6883 u116 116),Z1459,Z1459⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z4821 u93 93) u115 115)⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z6054 u85 85),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1753,(R Z7154 u108 108),Z1753,Z1753⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),Z5033⟩,⟨⟨Z803,(R Z6304 u85 85),Z803,Z803⟩,⟨Z1928,(R (R Z7633 u28 28) u85 85),Z1928,Z1928⟩,(R u63 Z3230 63),(R Z5393 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5401,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z808,Z6320,Z808,Z808⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z7663 u85 85) u108 108),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R Z298 u69 69),(R Z5639 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1203 u20 20),(R Z6584 u104 104),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R (R u107 Z2236 107) u108 108) u123 123),Z3647⟩,⟨⟨Z484,(R Z5784 u117 117),Z484,Z484⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6889 u85 85),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R Z2504 u104 104),Z4832⟩,⟨⟨Z663,Z6068,Z663,Z663⟩,⟨Z1758,Z7179,Z1758,Z1758⟩,Z2888,(R Z5042 u115 115)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5522 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z904 84),(R Z6382 u104 104),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1993 7),(R Z7798 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3351⟩,⟨⟨(R u7 Z339 7),Z5669,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1244 57),Z6652,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2295,Z3854⟩,⟨⟨(R u107 Z523 107),(R Z5848 u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1637,(R Z6915 u116 116),Z1637,Z1637⟩,(R Z2607 u116 116),Z4862⟩,⟨⟨(R u7 Z710 7),(R Z6132 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1820,(R Z7256 u28 28),Z1820,Z1820⟩,(R u57 Z2947 57),Z5245⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5567 u93 93) u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z6486 u85 85) u116 116),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z2047,Z3390⟩,⟨⟨(R u1 Z404 1),(R Z5700 u115 115),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1339 u94 94),Z6713,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u126 Z2377 126),Z4507⟩,⟨⟨Z574,Z5972,Z574,Z574⟩,⟨(R u1 Z1674 1),(R Z6982 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2683,(R Z4898 u117 117)⟩,⟨⟨(R u71 Z748 71),Z6180,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1837,(R Z7442 u116 116),Z1837,Z1837⟩,(R u126 (R u121 Z2998 121) 126),(R Z5304 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5596,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6538 u28 28),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u121 Z2128 121),Z3517⟩,⟨⟨Z456,Z5750,Z456,Z456⟩,⟨(R u91 Z1426 91),(R (R Z6846 u28 28) u116 116),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u107 Z2434 107),(R Z4779 u115 115)⟩,⟨⟨Z620,Z6020,Z620,Z620⟩,⟨Z1729,Z7120,Z1729,Z1729⟩,Z2825,Z4996⟩,⟨⟨Z788,(R Z6256 u28 28),Z788,Z788⟩,⟨Z1898,(R Z7466 u116 116),Z1898,Z1898⟩,(R u126 Z3197 126),(R Z5359 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5406,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z828 1),(R Z6332 u104 104),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1972 u104 104),(R Z7742 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z314 7),(R Z5644 u115 115),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1219 84),(R Z6610 u104 104),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R u107 Z2241 107) u123 123),Z3663⟩,⟨⟨Z488,Z5825,Z488,Z488⟩,⟨(R u63 Z1562 63),Z6893,(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u57 Z2509 57),Z4839⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z6084 u104 104),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1762,Z7196,Z1762,Z1762⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z5049 u115 115)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5527 u93 93) u115 115),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z909,Z6398,Z909,Z909⟩,⟨(R u71 Z2016 71),(R (R Z7810 u104 104) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3357⟩,⟨⟨(R u7 Z343 7),Z5684,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1271 121),(R Z6666 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4031 u115 115)⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z5857 u117 117),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1649,(R Z6934 u85 85),Z1649,Z1649⟩,(R Z2612 u116 116),Z4880⟩,⟨⟨(R u7 Z719 7),Z6144,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1824,Z7298,Z1824,Z1824⟩,(R u121 Z2952 121),Z5256⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5574 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1038,Z6500,Z1038,Z1038⟩,Z2083,Z3425⟩,⟨⟨(R u65 Z421 65),Z5711,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 (R u83 Z1372 83) 91),(R Z6769 u28 28),(R u91 (R u83 Z1372 83) 91),(R u91 (R u83 Z1372 83) 91)⟩,(R u126 Z2386 126),(R Z4655 u115 115)⟩,⟨⟨Z593,Z5986,Z593,Z593⟩,⟨(R u65 Z1692 65),(R (R Z6999 u28 28) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2735,Z4935⟩,⟨⟨Z758,(R Z6196 u28 28),Z758,Z758⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7447 u28 28),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z3071,Z5310⟩⟩,⟨⟨⟨Z268,Z5610,Z268,Z268⟩,⟨(R (R Z1126 u85 85) u94 94),(R (R Z6550 u28 28) u104 104),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,Z2151,Z3545⟩,⟨⟨Z469,Z5768,Z469,Z469⟩,⟨(R u84 Z1431 84),(R Z6859 u108 108),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2454,(R Z4795 u117 117)⟩,⟨⟨Z626,Z6030,Z626,Z626⟩,⟨Z1741,(R Z7134 u28 28),Z1741,Z1741⟩,(R u63 Z2833 63),Z5010⟩,⟨⟨Z796,Z6272,Z796,Z796⟩,⟨(R Z1919 u69 69),(R Z7477 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u126 Z3202 126),Z5371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5412 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z871,(R Z6356 u85 85),Z871,Z871⟩,⟨(R Z1976 u104 104),(R (R Z7752 u28 28) u116 116),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3318⟩,⟨⟨(R u71 Z320 71),Z5650,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1223,Z6626,Z1223,Z1223⟩,Z2256,Z3696⟩,⟨⟨Z492,(R Z5832 u117 117),Z492,Z492⟩,⟨(R Z1574 u27 27),(R Z6897 u108 108),(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R (R (R Z2556 u81 81) u115 115) u117 117),Z4846⟩,⟨⟨Z689,Z6108,Z689,Z689⟩,⟨(R Z1787 u43 43),(R (R Z7228 u28 28) u85 85),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R Z2928 u104 104),Z5206⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5546 u93 93) u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 (R u83 Z999 83) 84),(R (R Z6456 u28 28) u85 85),(R u84 (R u83 Z999 83) 84),(R u84 (R u83 Z999 83) 84)⟩,⟨(R u71 Z2022 71),(R (R Z7825 u104 104) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3375⟩,⟨⟨(R u71 Z363 71),Z5690,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z6684 u104 104) u116 116),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2325,Z4305⟩,⟨⟨Z550,(R (R Z5864 u115 115) u117 117),Z550,Z550⟩,⟨(R Z1654 u94 94),Z6940,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2668,Z4886⟩,⟨⟨(R u7 Z725 7),Z6160,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1828,(R Z7342 u85 85),Z1828,Z1828⟩,(R u121 Z2960 121),Z5274⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5579 u93 93) u115 115),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1049,(R Z6516 u104 104),Z1049,Z1049⟩,(R u121 (R u107 Z2112 107) 121),Z3443⟩,⟨⟨(R u65 Z430 65),Z5730,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 (R u83 Z1381 83) 91),(R Z6796 u28 28),(R u91 (R u83 Z1381 83) 91),(R u91 (R u83 Z1381 83) 91)⟩,(R u126 Z2393 126),(R Z4703 u115 115)⟩,⟨⟨(R Z597 u108 108),Z5994,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u65 Z1700 65),(R Z7043 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4948 u117 117)⟩,⟨⟨Z774,Z6212,Z774,Z774⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R Z7451 u28 28) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z5344⟩⟩,⟨⟨⟨Z289,Z5625,Z289,Z289⟩,⟨(R u7 Z1137 7),(R (R Z6562 u28 28) u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3550⟩,⟨⟨Z476,Z5772,Z476,Z476⟩,⟨Z1439,(R (R Z6874 u104 104) u108 108),Z1439,Z1439⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z4818 u93 93)⟩,⟨⟨(R Z647 u69 69),Z6044,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1749,(R Z7147 u104 104),Z1749,Z1749⟩,Z2848,Z5019⟩,⟨⟨Z800,Z6292,Z800,Z800⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z7488 u116 116),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u126 (R Z3210 u94 94) 126),(R Z5378 u117 117)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5515 u93 93),Z35,Z35⟩,⟨Z884,(R Z6364 u28 28),Z884,Z884⟩,⟨(R u7 Z1986 7),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3323⟩,⟨⟨Z334,Z5661,Z334,Z334⟩,⟨Z1228,(R Z6636 u104 104),Z1228,Z1228⟩,Z2260,Z3800⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z5840,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1614,Z6902,Z1614,Z1614⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4854 u115 115)⟩,⟨⟨(R Z703 u94 94),(R Z6124 u85 85),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u107 Z1796 107),(R Z7251 u28 28),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u57 Z2940 57),(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5562 u93 93) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1007 84),(R Z6472 u85 85),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2041,(R (R (R Z7844 u104 104) u108 108) u116 116),Z2041,Z2041⟩,Z3384⟩,⟨⟨Z387,Z5695,Z387,Z387⟩,⟨Z1328,(R Z6704 u116 116),Z1328,Z1328⟩,Z2344,(R Z4415 u93 93)⟩,⟨⟨Z557,Z5960,Z557,Z557⟩,⟨Z1659,Z6945,Z1659,Z1659⟩,Z2674,Z4892⟩,⟨⟨(R u71 Z740 71),Z6168,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1832,(R Z7379 u108 108),Z1832,Z1832⟩,(R (R u121 Z2964 121) u123 123),(R Z5298 u115 115)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5588,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1082,(R Z6528 u116 116),Z1082,Z1082⟩,(R u121 (R u107 Z2121 107) 121),Z3469⟩,⟨⟨Z446,Z5741,Z446,Z446⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z6841 u28 28),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,(R u63 Z2409 63),(R Z4746 u115 115)⟩,⟨⟨Z606,Z6008,Z606,Z606⟩,⟨Z1717,Z7087,Z1717,Z1717⟩,(R u126 Z2813 126),Z4983⟩,⟨⟨Z781,Z6236,Z781,Z781⟩,⟨Z1893,(R Z7456 u104 104),Z1893,Z1893⟩,(R (R (R Z3121 u108 108) u116 116) u123 123),Z5353⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5632,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1149 7),Z6572,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2186 u108 108),Z3633⟩,⟨⟨Z480,(R (R Z5779 u115 115) u117 117),Z480,Z480⟩,⟨Z1461,Z6884,Z1461,Z1461⟩,Z2490,(R (R Z4822 u93 93) u117 117)⟩,⟨⟨Z652,(R Z6056 u85 85),Z652,Z652⟩,⟨Z1754,(R Z7158 u104 104),Z1754,Z1754⟩,(R (R (R (R Z2877 u87 87) u115 115) u117 117) u127 127),Z5034⟩,⟨⟨Z804,Z6306,Z804,Z804⟩,⟨Z1931,(R (R (R Z7647 u28 28) u85 85) u104 104),Z1931,Z1931⟩,(R u63 Z3231 63),Z5395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5403 u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z809,Z6324,Z809,Z809⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z7687 u85 85) u116 116),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z304 7),Z5640,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1205 u20 20),(R Z6588 u108 108),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R (R u107 Z2238 107) u108 108) u123 123),Z3649⟩,⟨⟨Z485,Z5786,Z485,Z485⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6890,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R (R Z2505 u104 104) u108 108),(R Z4833 u115 115)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z6072,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1759,Z7182,Z1759,Z1759⟩,Z2897,Z5044⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5524 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z905 84),(R Z6384 u104 104),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1995 7),(R Z7799 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3352⟩,⟨⟨(R u7 Z340 7),Z5670,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1245 57),(R Z6656 u104 104),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2306,Z3866⟩,⟨⟨(R u107 Z526 107),Z5850,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1638,Z6916,Z1638,Z1638⟩,(R Z2608 u116 116),(R Z4863 u115 115)⟩,⟨⟨(R u7 Z713 7),Z6136,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1821,Z7259,Z1821,Z1821⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5248⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5570 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1025,(R (R Z6488 u85 85) u116 116),Z1025,Z1025⟩,Z2052,Z3412⟩,⟨⟨(R u1 Z405 1),(R Z5702 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1340 u94 94),(R Z6721 u28 28),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u126 Z2380 126),(R Z4535 u115 115)⟩,⟨⟨Z575,Z5974,Z575,Z575⟩,⟨(R u1 Z1677 1),(R Z6993 u28 28),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R Z2689 u20 20),(R Z4899 u117 117)⟩,⟨⟨(R u71 Z749 71),(R Z6188 u85 85),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1838,(R Z7444 u28 28),Z1838,Z1838⟩,(R u63 (R u57 Z3019 57) 63),(R Z5305 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5602,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R Z6542 u28 28),Z1114,Z1114⟩,Z2136,Z3519⟩,⟨⟨Z459,(R Z5763 u115 115),Z459,Z459⟩,⟨(R u91 (R u84 Z1428 84) 91),(R Z6847 u28 28),(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,(R u107 Z2438 107),Z4782⟩,⟨⟨Z621,(R Z6022 u116 116),Z621,Z621⟩,⟨Z1734,(R Z7123 u104 104),Z1734,Z1734⟩,Z2826,(R Z4997 u115 115)⟩,⟨⟨Z790,Z6260,Z790,Z790⟩,⟨Z1899,(R Z7469 u104 104),Z1899,Z1899⟩,(R u126 Z3198 126),Z5360⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5408 u115 115) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z830 1),Z6340,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1973 u104 104),(R (R Z7743 u28 28) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z315 7),(R Z5645 u115 115),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1220 84),Z6620,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2253,Z3670⟩,⟨⟨Z489,Z5826,Z489,Z489⟩,⟨(R u63 Z1563 63),Z6894,(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u57 Z2512 57),Z4842⟩,⟨⟨Z679,Z6092,Z679,Z679⟩,⟨Z1763,(R Z7197 u104 104),Z1763,Z1763⟩,(R (R Z2925 u104 104) u116 116),(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5530 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z915 u81 81),Z6400,(R Z915 u81 81),(R Z915 u81 81)⟩,⟨(R u71 Z2018 71),(R (R Z7813 u108 108) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3359⟩,⟨⟨(R u7 Z344 7),Z5685,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6672,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4103 u115 115)⟩,⟨⟨Z546,(R Z5858 u117 117),Z546,Z546⟩,⟨Z1651,(R Z6936 u28 28),Z1651,Z1651⟩,Z2619,Z4881⟩,⟨⟨(R u7 Z720 7),Z6148,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,Z7301,Z1825,Z1825⟩,(R u121 Z2953 121),Z5266⟩⟩,⟨⟨⟨Z163,(R Z5575 u93 93),Z163,Z163⟩,⟨Z1044,Z6508,Z1044,Z1044⟩,(R u57 Z2089 57),Z3427⟩,⟨⟨(R u65 Z422 65),(R Z5712 u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1373 91),(R Z6783 u28 28),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u126 Z2388 126),(R Z4675 u115 115)⟩,⟨⟨(R Z594 u108 108),Z5988,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1694 65),(R Z7000 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2738,Z4944⟩,⟨⟨Z768,Z6200,Z768,Z768⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z7448 u28 28) u104 104),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z3079,(R Z5332 u93 93)⟩⟩,⟨⟨⟨Z269,Z5611,Z269,Z269⟩,⟨(R (R Z1127 u85 85) u94 94),(R (R Z6552 u28 28) u104 104),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3546⟩,⟨⟨Z470,(R Z5769 u115 115),Z470,Z470⟩,⟨(R u84 Z1435 84),(R Z6864 u104 104),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2461,Z4796⟩,⟨⟨Z629,Z6032,Z629,Z629⟩,⟨Z1743,(R (R Z7135 u28 28) u116 116),Z1743,Z1743⟩,(R u63 Z2836 63),Z5013⟩,⟨⟨Z797,(R Z6276 u104 104),Z797,Z797⟩,⟨(R (R Z1920 u69 69) u117 117),Z7478,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u126 Z3204 126),Z5375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5413 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,Z6358,Z873,Z873⟩,⟨Z1977,(R (R Z7754 u28 28) u104 104),Z1977,Z1977⟩,Z3319⟩,⟨⟨(R u71 Z322 71),Z5657,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1225 84),Z6628,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2257,Z3732⟩,⟨⟨Z493,(R Z5833 u117 117),Z493,Z493⟩,⟨(R u91 Z1585 91),Z6898,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2560,Z4847⟩,⟨⟨(R Z699 u94 94),Z6112,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1788,(R Z7238 u28 28),Z1788,Z1788⟩,(R (R Z2929 u104 104) u116 116),(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5548 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 (R u83 Z1001 83) 84),(R Z6460 u85 85),(R u84 (R u83 Z1001 83) 84),(R u84 (R u83 Z1001 83) 84)⟩,⟨(R u71 Z2023 71),(R (R Z7828 u108 108) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3376⟩,⟨⟨(R u71 Z365 71),Z5691,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6686 u104 104),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2334,Z4307⟩,⟨⟨Z551,(R Z5866 u115 115),Z551,Z551⟩,⟨(R Z1655 u94 94),(R Z6941 u104 104),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2669,Z4887⟩,⟨⟨(R u71 Z733 71),(R Z6162 u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1829,(R (R Z7357 u28 28) u104 104),Z1829,Z1829⟩,(R u121 Z2961 121),Z5275⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5581 u93 93) u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1076,(R Z6520 u108 108),Z1076,Z1076⟩,(R u121 Z2115 121),Z3445⟩,⟨⟨(R u65 Z431 65),Z5736,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 (R u83 Z1384 83) 91),(R (R Z6819 u28 28) u85 85),(R u91 (R u83 Z1384 83) 91),(R u91 (R u83 Z1384 83) 91)⟩,(R u126 Z2394 126),Z4721⟩,⟨⟨(R Z598 u108 108),Z5996,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u65 Z1701 65),(R Z7072 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4950⟩,⟨⟨Z777,(R Z6216 u104 104),Z777,Z777⟩,⟨Z1871,(R Z7452 u28 28),Z1871,Z1871⟩,(R (R (R Z3118 u108 108) u116 116) u123 123),Z5346⟩⟩,⟨⟨⟨Z290,Z5626,Z290,Z290⟩,⟨(R u7 Z1139 7),(R (R Z6564 u28 28) u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2180,Z3611⟩,⟨⟨Z477,(R Z5774 u115 115),Z477,Z477⟩,⟨(R u84 Z1440 84),(R (R Z6876 u104 104) u116 116),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z4819 u93 93)⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z6046,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1750,(R Z7148 u108 108),Z1750,Z1750⟩,(R (R (R (R Z2873 u87 87) u115 115) u117 117) u127 127),Z5029⟩,⟨⟨Z801,Z6294,Z801,Z801⟩,⟨Z1924,(R (R Z7502 u28 28) u85 85),Z1924,Z1924⟩,(R u63 Z3228 63),Z5379⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5517 u93 93) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z901 84),Z6368,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1987 7),(R (R Z7762 u28 28) u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3325⟩,⟨⟨(R u7 Z335 7),Z5665,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1232 u87 87),(R Z6640 u108 108),(R Z1232 u87 87),(R Z1232 u87 87)⟩,Z2261,Z3818⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z5841,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6907 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4856⟩,⟨⟨(R Z704 u94 94),Z6126,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z7252 u28 28) u104 104),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u57 Z2941 57),Z5239⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5563 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1008 84),(R (R Z6476 u85 85) u104 104),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2042,(R (R Z7848 u104 104) u116 116),Z2042,Z2042⟩,Z3385⟩,⟨⟨(R u1 Z389 1),Z5696,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1336 u94 94),Z6708,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2345,(R Z4451 u115 115)⟩,⟨⟨Z561,Z5962,Z561,Z561⟩,⟨(R u1 Z1663 1),(R Z6949 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2677,(R (R Z4894 u115 115) u117 117)⟩,⟨⟨(R u71 Z742 71),Z6172,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1833,(R (R Z7424 u28 28) u85 85),Z1833,Z1833⟩,(R u126 (R u121 Z2992 121) 126),(R Z5299 u117 117)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5591,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1088,Z6530,Z1088,Z1088⟩,(R u121 (R u107 Z2123 107) 121),Z3470⟩,⟨⟨Z450,(R Z5744 u115 115),Z450,Z450⟩,⟨(R u91 Z1423 91),(R Z6842 u28 28),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u63 Z2411 63),Z4749⟩,⟨⟨Z609,(R Z6010 u104 104),Z609,Z609⟩,⟨Z1723,(R Z7090 u104 104),Z1723,Z1723⟩,(R u126 Z2815 126),Z4985⟩,⟨⟨Z784,Z6240,Z784,Z784⟩,⟨Z1894,(R Z7459 u116 116),Z1894,Z1894⟩,(R (R Z3123 u108 108) u116 116),Z5356⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z5633 u115 115),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1182,Z6576,Z1182,Z1182⟩,Z2187,Z3642⟩,⟨⟨Z481,(R Z5780 u115 115),Z481,Z481⟩,⟨Z1464,Z6885,Z1464,Z1464⟩,(R (R Z2501 u104 104) u108 108),(R Z4823 u93 93)⟩,⟨⟨Z653,Z6058,Z653,Z653⟩,⟨Z1755,(R Z7172 u116 116),Z1755,Z1755⟩,Z2878,Z5036⟩,⟨⟨Z805,Z6308,Z805,Z805⟩,⟨Z1937,(R (R Z7649 u28 28) u85 85),Z1937,Z1937⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z5397⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25945 ok25945)
