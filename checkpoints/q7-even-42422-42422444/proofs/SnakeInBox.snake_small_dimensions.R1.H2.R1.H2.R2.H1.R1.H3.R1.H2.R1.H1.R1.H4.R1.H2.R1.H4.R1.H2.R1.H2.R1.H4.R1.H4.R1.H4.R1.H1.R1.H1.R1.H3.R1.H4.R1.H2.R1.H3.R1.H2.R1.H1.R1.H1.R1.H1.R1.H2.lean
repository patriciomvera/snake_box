import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s20476 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98961684119604) (lf 90117) (lf 90117)) (node (lf 47833655337027) (lf 1117018059967332436) (lf 47833655337027) (lf 47833655337027)) (lf 7584211023) (lf 3383707)) (node (node (lf 1204243) (lf 1080963973643714614) (lf 1204243) (lf 1204243)) (node (lf 16040845519) (lf 1130514568553513002) (lf 16040845519) (lf 16040845519)) (lf 16712130791) (lf 136347495497735)) (node (node (lf 55528894275619) (lf 128649974579258) (lf 55528894275619) (lf 55528894275619)) (node (lf 1117015867454570648) (lf 15972810790) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3326223) (lf 963875883574804544)) (node (node (lf 169328347856916) (lf 8412724209487914467392) (lf 169328347856916) (lf 169328347856916)) (lf 15504023779) (lf 3547567) (lf 981879282807029804))) (node (node (node (lf 873787397950750852) (lf 963869282075738164) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12101460473106039095364) (lf 9150621006130030886998) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1076488969238724782) (lf 94561892663307)) (node (node (lf 10268876947) (lf 1080963973643829302) (lf 10268876947) (lf 10268876947)) (node (lf 5839151171) (lf 909804095509151756) (lf 5839151171) (lf 5839151171)) (lf 2056429) (lf 1117018059967332363)) (node (node (lf 129204361715875) (lf 1053962166686400570) (lf 129204361715875) (lf 129204361715875)) (node (lf 794709) (lf 14899724382) (lf 794709) (lf 794709)) (lf 3211553) (lf 123155503644756)) (node (node (lf 172627285393434) (lf 119852807913544) (lf 172627285393434) (lf 172627285393434)) (lf 1099008066820260036) (lf 3342673) (lf 94563637723180))) (node (node (node (lf 1253509) (lf 8265105214304626065460) (lf 1253509) (lf 1253509)) (node (lf 15906513099) (lf 8855464099248444571744) (lf 15906513099) (lf 15906513099)) (lf 811091) (lf 1035926877187244043)) (node (node (lf 981871590588432522) (lf 8486484158687564480566) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1761367) (lf 104463939616790) (lf 1761367) (lf 1761367)) (lf 17249018049) (lf 1080958478770372652)) (node (node (lf 1062952877763674252) (lf 1117021358502264890) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 122610245099727) (lf 1071975471321563224) (lf 122610245099727) (lf 122610245099727)) (lf 3244331) (lf 1117015863091724384)) (node (node (lf 1581121) (lf 1026943867054456904) (lf 1581121) (lf 1581121)) (lf 1974501) (lf 3457381) (lf 1116987273641623596))) (node (node (node (lf 1155205) (lf 9150593965840568942644) (lf 1155205) (lf 1155205)) (node (lf 6376005711) (lf 9150666050922397696102) (lf 6376005711) (lf 6376005711)) (lf 1859763) (lf 125351036928011)) (node (node (lf 6375596055) (lf 9150666024534118629430) (lf 6375596055) (lf 6375596055)) (node (lf 66526426882133) (lf 311332) (lf 66526426882133) (lf 66526426882133)) (lf 3449251) (lf 963870386016665654)) (node (node (lf 1369155862660497452) (lf 1053947873035190336) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 53332287299617) (lf 3473717) (lf 8855247897879028072492)) (node (node (lf 14161584323) (lf 1035945568885194836) (lf 14161584323) (lf 14161584323)) (lf 9224435015574619766954) (lf 3359091) (lf 9150611975841031946284)))) (node (node (node (node (lf 548875) (lf 1080962874132086836) (lf 548875) (lf 548875)) (node (lf 98530627489893313900199942) (lf 1080992560946430036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7449960495) (lf 3506559)) (node (node (lf 5570207763) (lf 8265006136212335362102) (lf 5570207763) (lf 5570207763)) (node (lf 1513271052884099144) (lf 16443277380) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16577781943) (lf 126450682986507)) (node (node (lf 56628540203047) (lf 119852807913530) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107586635) (lf 114360618450986) (lf 6107586635) (lf 6107586635)) (lf 3162391) (lf 1116998270905679936)) (node (node (lf 134153036538004) (lf 9150593972437638709312) (lf 134153036538004) (lf 134153036538004)) (lf 15772475619) (lf 3260743) (lf 1080958476085575724))) (node (node (node (lf 2483200005) (lf 1035926877187407924) (lf 2483200005) (lf 2483200005)) (node (lf 1663051) (lf 8855446081551400173658) (lf 1663051) (lf 1663051)) (lf 202317723713584) (lf 981879282806915079)) (node (node (lf 12147925125) (lf 1008906378532257846) (lf 12147925125) (lf 12147925125)) (node (lf 14430134467) (lf 107761535320076) (lf 14430134467) (lf 14430134467)) (lf 2105533) (lf 1080992560946429963)) (node (node (lf 1053936882281627786) (lf 1035951066443415610) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6510338139) (lf 118760544075846) (lf 6510338139) (lf 6510338139)) (lf 3178789) (lf 131951596798036)) (node (node (lf 12953559213) (lf 136347495596104) (lf 12953559213) (lf 12953559213)) (lf 13208400242012121219110) (lf 3490133) (lf 1026915279751938092))) (node (node (node (lf 221195) (lf 8855401024664405458996) (lf 221195) (lf 221195)) (node (lf 15906513093) (lf 9150621011627589025888) (lf 15906513093) (lf 15906513093)) (lf 2023669) (lf 1080962874132037639)) (node (node (lf 12684796045) (lf 8486511180285328752694) (lf 12684796045) (lf 12684796045)) (node (lf 52232641372183) (lf 13153894422) (lf 52232641372183) (lf 52232641372183)) (lf 1157561459784024256) (lf 98966247735348)) (node (node (lf 3288719399) (lf 981890277923422272) (lf 3288719399) (lf 3288719399)) (lf 1008928926708973726) (lf 3375405) (lf 1080990364607578214)) (node (node (lf 140750441922748) (lf 1035953265466703944) (lf 140750441922748) (lf 140750441922748)) (lf 1925227) (lf 3457383) (lf 8265123224305089069100))) (node (node (node (lf 1433745) (lf 9150611980239078457396) (lf 1433745) (lf 1433745)) (node (lf 7449731147) (lf 1130514566540247052) (lf 7449731147) (lf 7449731147)) (lf 2007269) (lf 131948912001035)) (node (node (lf 158336117121054) (lf 981890277923356730) (lf 158336117121054) (lf 158336117121054)) (node (lf 53332287332425) (lf 13153894436) (lf 53332287332425) (lf 53332287332425)) (lf 3383707) (lf 105563317338170)) (node (node (lf 3959873587) (lf 8265105220901695832128) (lf 3959873587) (lf 3959873587)) (lf 141302345441489) (lf 3522871) (lf 819749695819005996)) (node (node (lf 15235342531) (lf 1035947767908483156) (lf 15235342531) (lf 15235342531)) (lf 1941739) (lf 3252619) (lf 9150666019036560490540)))) (node (node (node (node (lf 1204357) (lf 7896071253637961613364) (lf 1204357) (lf 1204357)) (node (lf 126457663250626) (lf 9150566962934502342742) (lf 126457663250626) (lf 126457663250626)) (lf 132507192090799) (lf 105563317338123)) (node (node (lf 10403094675) (lf 9150449851752004452406) (lf 10403094675) (lf 10403094675)) (node (lf 16175079633) (lf 16846028880) (lf 16175079633) (lf 16175079633)) (lf 25233924214) (lf 1080983764853276679)) (node (node (lf 10847144912193109417990) (lf 128649974677562) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 122610245066907) (lf 1556528) (lf 122610245066907) (lf 122610245066907)) (lf 3326231) (lf 123155503644744)) (node (node (lf 1396180759362289686) (lf 9150611986836148224064) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 15772442787) (lf 3195211) (lf 7896071249239915102252))) (node (node (node (lf 1220741) (lf 963869282075836468) (lf 1220741) (lf 1220741)) (node (lf 15772278987) (lf 9150612001129799385178) (lf 15772278987) (lf 15772278987)) (lf 17248952559) (lf 1116987273641295883)) (node (node (lf 10256777044239291965446) (lf 1080963973643927606) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 5973385299) (lf 7969885229540465754124) (lf 5973385299) (lf 5973385299)) (lf 1153058959936815292) (lf 864785696656195628)) (node (node (lf 26941055131661) (lf 1035953265466703930) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376087583) (lf 118761215164496) (lf 6376087583) (lf 6376087583)) (lf 3162407) (lf 1053959970750283862)) (node (node (lf 1548461) (lf 1053959967663112264) (lf 1548461) (lf 1548461)) (lf 16040911047) (lf 3178845) (lf 1116987273641525292))) (node (node (node (lf 1269899) (lf 8486484157588052852788) (lf 1269899) (lf 1269899)) (node (lf 129756332376260) (lf 8634112179761805312100) (lf 129756332376260) (lf 129756332376260)) (lf 2056439) (lf 100061195714571)) (node (node (lf 103364428988556) (lf 8634103147273783115830) (lf 103364428988556) (lf 103364428988556)) (node (lf 999917878962176198) (lf 10335076378) (lf 999917878962176198) (lf 999917878962176198)) (lf 3219847) (lf 1026919681288339508)) (node (node (lf 7449468967) (lf 1053947873035092032) (lf 7449468967) (lf 7449468967)) (lf 1843297) (lf 3522861) (lf 810742494819418156)) (node (node (lf 4765294659) (lf 1053968763756265544) (lf 4765294659) (lf 4765294659)) (lf 1630363545429098538) (lf 3457387) (lf 9150566939844758159404))) (node (node (node (lf 1695883) (lf 8855491096656953032756) (lf 1695883) (lf 1695883)) (node (lf 14027448519) (lf 1130512368456482842) (lf 14027448519) (lf 14027448519)) (lf 8121147479) (lf 105558753935371)) (node (node (lf 3422855203) (lf 1080969471201902650) (lf 3422855203) (lf 3422855203)) (node (lf 136904298930391) (lf 393254) (lf 136904298930391) (lf 136904298930391)) (lf 3260685) (lf 119856968712250)) (node (node (lf 12282405043) (lf 8855401031261475225664) (lf 12282405043) (lf 12282405043)) (lf 140752589668560) (lf 3473723) (lf 8412535047308448284716)) (node (node (lf 55531042021443) (lf 1026943867054456916) (lf 55531042021443) (lf 55531042021443)) (lf 16175177901) (lf 3449251) (lf 8043600170231632674868)))) (node (node (node (node (lf 1597579) (lf 8486367063997741006900) (lf 1597579) (lf 1597579)) (node (lf 44535120453701) (lf 9150593984532266614870) (lf 44535120453701) (lf 44535120453701)) (lf 1080995317913796782) (lf 131951596797963)) (node (node (lf 1220629) (lf 1008906378532159542) (lf 1220629) (lf 1220629)) (node (lf 1728595) (lf 16846274670) (lf 1728595) (lf 1728595)) (lf 1153058410315284696) (lf 1035951066443415563)) (node (node (lf 58827831894059) (lf 1026938369496236090) (lf 58827831894059) (lf 58827831894059)) (node (lf 1126021967331803290) (lf 13289111622) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3277083) (lf 131951596798024)) (node (node (lf 16510279858) (lf 8855491103254022799424) (lf 16510279858) (lf 16510279858)) (lf 195719848542244) (lf 3178833) (lf 8486367059599694495788))) (node (node (node (lf 13221666949) (lf 1035926877187506228) (lf 13221666949) (lf 13221666949)) (node (lf 129207314800843) (lf 8855491117547673960538) (lf 129207314800843) (lf 129207314800843)) (lf 17248952529) (lf 963869282075574283)) (node (node (lf 10404368998033136959498) (lf 8855401025763917086774) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5973385237) (lf 107762072190996) (lf 5973385237) (lf 5973385237)) (lf 25636552798) (lf 981879286968041516)) (node (node (lf 1351106279510458380) (lf 1053968763756265530) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 123710025195735) (lf 1071964476205285444) (lf 123710025195735) (lf 123710025195735)) (lf 3309863) (lf 1080983767537811546)) (node (node (lf 105565935550622) (lf 1035947767908483144) (lf 105565935550622) (lf 105565935550622)) (lf 16712081639) (lf 3514795) (lf 1026915279752036396))) (node (node (node (lf 1206988890263601156) (lf 8412724202890844700724) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 129756332327052) (lf 9150639028225121796196) (lf 129756332327052) (lf 129756332327052)) (lf 2056419) (lf 4832313355)) (node (node (lf 2214846487) (lf 8855473083357955145782) (lf 2214846487) (lf 2214846487)) (node (lf 1108007568553951430) (lf 13153894432) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3285391) (lf 1116991673835913268)) (node (node (lf 35737416622125) (lf 981890277923520576) (lf 35737416622125) (lf 35737416622125)) (lf 53332690018337) (lf 3309873) (lf 8043591158634331406380)) (node (node (lf 5033746499) (lf 1117021358502264904) (lf 5033746499) (lf 5033746499)) (lf 131407411765419) (lf 3408241) (lf 8855446056262632734764))) (node (node (node (lf 927837191354318986) (lf 100061195747382) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 14966972619) (lf 2007076) (lf 14966972619) (lf 14966972619)) (lf 974903) (lf 1035933474257109003)) (node (node (lf 15235113123) (lf 119852807815226) (lf 15235113123) (lf 15235113123)) (node (lf 136354476007638) (lf 13556596774) (lf 136354476007638) (lf 136354476007638)) (lf 3211535) (lf 131951596798010)) (node (node (lf 12282388627) (lf 8486484164185122619456) (lf 12282388627) (lf 12282388627)) (lf 7181475939) (lf 3408193) (lf 9150404810258172526636)) (node (node (lf 15369543875) (lf 1117015860944044116) (lf 15369543875) (lf 15369543875)) (lf 1957999) (lf 3187075) (lf 8855256909476329340980))))) (node (node (node (node (node (lf 155653) (lf 981883680853540916) (lf 155653) (lf 155653)) (node (lf 56630151028807) (lf 1053968763756265556) (lf 56630151028807) (lf 56630151028807)) (lf 7584210991) (lf 3408255)) (node (node (lf 1543675923) (lf 1116992771199549494) (lf 1543675923) (lf 1543675923)) (node (lf 1712209) (lf 2007088) (lf 1712209) (lf 1712209)) (lf 16712130775) (lf 136347495497739)) (node (node (lf 55528894341157) (lf 131948912115770) (lf 55528894341157) (lf 55528894341157)) (node (lf 136354476007576) (lf 11408900138) (lf 136354476007576) (lf 136354476007576)) (lf 3195157) (lf 1026926278358106176)) (node (node (lf 169328347742228) (lf 8486511185782886891584) (lf 169328347742228) (lf 169328347742228)) (lf 15772459235) (lf 3178821) (lf 1008900880973905964))) (node (node (node (lf 1409392645) (lf 981883680853655604) (lf 1409392645) (lf 1409392645)) (node (lf 1477229061188665412) (lf 8412724223781565628506) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 1974385) (lf 94562832187399)) (node (node (lf 12147925139) (lf 1116992771199664182) (lf 12147925139) (lf 12147925139)) (node (lf 5839151123) (lf 93467883945996) (lf 5839151123) (lf 5839151123)) (lf 2056381) (lf 1053968763756265483)) (node (node (lf 783720904639398026) (lf 1080983764853276730) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 191321466421332) (lf 15973466222) (lf 191321466421332) (lf 191321466421332)) (lf 3244321) (lf 125354526933076)) (node (node (lf 172627285327898) (lf 123151745450056) (lf 172627285327898) (lf 172627285327898)) (lf 1892455) (lf 3162451) (lf 963864884029227052))) (node (node (node (lf 1253521) (lf 8412679166894570913844) (lf 1253521) (lf 1253521)) (node (lf 14027415693) (lf 9150612004428334268512) (lf 14027415693) (lf 14027415693)) (lf 811059) (lf 1053941275965161479)) (node (node (lf 10403094669) (lf 8855419040162426601526) (lf 10403094669) (lf 10403094669)) (node (lf 52232775720983) (lf 12750946326) (lf 52232775720983) (lf 52232775720983)) (lf 17248952545) (lf 1116987275789402156)) (node (node (lf 129754989961356) (lf 1117024657037197370) (lf 129754989961356) (lf 129754989961356)) (node (lf 122610245099679) (lf 8781560015069509140550) (lf 122610245099679) (lf 122610245099679)) (lf 3260715) (lf 1053967667331678308)) (node (node (lf 21475369008) (lf 1053965465221333064) (lf 21475369008) (lf 21475369008)) (lf 2040037) (lf 3539301) (lf 8265105209906579554348))) (node (node (node (lf 1417357) (lf 8486529193584326639668) (lf 1417357) (lf 1417357)) (node (lf 7449747535) (lf 9150666053121420951658) (lf 7449747535) (lf 7449747535)) (lf 1728691) (lf 126450682773515)) (node (node (lf 12819095707) (lf 105557948629050) (lf 12819095707) (lf 12819095707)) (node (lf 53332287348809) (lf 11408850980) (lf 53332287348809) (lf 53332287348809)) (lf 3482023) (lf 1026920780799967286)) (node (node (lf 1466419) (lf 1080969471202066496) (lf 1466419) (lf 1466419)) (lf 123710025179345) (lf 3522869) (lf 9150395803058917769260)) (node (node (lf 15235326147) (lf 1080981565829988436) (lf 15235326147) (lf 15235326147)) (lf 9224444022773874507946) (lf 3391859) (lf 8634112148975479734316)))) (node (node (node (node (lf 548883) (lf 1116991671687921716) (lf 548883) (lf 548883)) (node (lf 98531217821735768159698950) (lf 1117021358502264916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7449927759) (lf 3539327)) (node (node (lf 1812127763) (lf 8412580088802280210486) (lf 1812127763) (lf 1812127763)) (node (lf 1513271053890756686) (lf 16443293766) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16577650871) (lf 131948912214027)) (node (node (lf 10846928735012479320070) (lf 123151745450042) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6107586587) (lf 130853293113386) (lf 6107586587) (lf 6107586587)) (lf 3211543) (lf 10201235528)) (node (node (lf 1499191) (lf 8486529200181396406336) (lf 1499191) (lf 1499191)) (lf 15504007363) (lf 3342663) (lf 1116987273641410604))) (node (node (node (lf 4630683653) (lf 1053941275965325364) (lf 4630683653) (lf 4630683653)) (node (lf 12175256455500754599946) (lf 9150593986731289870426) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1657386792661942320) (lf 1035922479140667403)) (node (node (lf 810731505810817156) (lf 1026920777310175286) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 14430134419) (lf 114358605185036) (lf 14430134419) (lf 14430134419)) (lf 2007277) (lf 1117024657037197323)) (node (node (lf 1053937981793255562) (lf 1053965465221333050) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6510338135) (lf 130855172161606) (lf 6510338135) (lf 6510338135)) (lf 3227941) (lf 136349643374676)) (node (node (lf 1581245) (lf 1008923970718318664) (lf 1581245) (lf 1581245)) (lf 13208400238163494748198) (lf 3359063) (lf 1035922479140896812))) (node (node (node (lf 352267) (lf 9150548929844295155764) (lf 352267) (lf 352267)) (node (lf 14027366541) (lf 8855491120846208843872) (lf 14027366541) (lf 14027366541)) (lf 2007267) (lf 1080962874132037643)) (node (node (lf 10335977612) (lf 8634085132875273601078) (lf 10335977612) (lf 10335977612)) (node (lf 103367511432038939215151174) (lf 13959299094) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162371) (lf 963869286505037876)) (node (node (lf 7449485359) (lf 1008911876090298432) (lf 7449485359) (lf 7449485359)) (lf 1008928926708908190) (lf 3391789) (lf 1080992563630833770)) (node (node (lf 17181450430) (lf 1053967664244621384) (lf 17181450430) (lf 17181450430)) (lf 61030076801099) (lf 3359083) (lf 8486484153190006341676))) (node (node (node (lf 1695889) (lf 8634112153373526245428) (lf 1695889) (lf 1695889)) (node (lf 6375989319) (lf 2007062) (lf 6375989319) (lf 6375989319)) (lf 2007221) (lf 131950724382778)) (node (node (lf 1297089473536073758) (lf 1008911876090232890) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 66526963769429) (lf 13959299108) (lf 66526963769429) (lf 66526963769429)) (lf 3178765) (lf 10201137210)) (node (node (lf 3691405347) (lf 8412679173491640680512) (lf 3691405347) (lf 3691405347)) (lf 1153045214564909264) (lf 3359035) (lf 7896026213243641315372)) (node (node (lf 14161633475) (lf 1053962166686400596) (lf 14161633475) (lf 14161633475)) (lf 15906726061) (lf 3375481) (lf 7084369478396991160372)))) (node (node (node (node (lf 1335429) (lf 8043645206227906461748) (lf 1335429) (lf 1335429)) (node (lf 126458200121538) (lf 8412724221582542372950) (lf 126458200121538) (lf 126458200121538)) (lf 131407411994831) (lf 125354526933003)) (node (node (lf 12013707411) (lf 100061195862070) (lf 12013707411) (lf 12013707411)) (node (lf 15101206673) (lf 16443441240) (lf 15101206673) (lf 15101206673)) (lf 206716307161176) (lf 1080983764853276683)) (node (node (lf 1400875) (lf 131948912214074) (lf 1400875) (lf 1400875)) (node (lf 122610245001371) (lf 13959299120) (lf 122610245001371) (lf 122610245001371)) (lf 3162395) (lf 125354526933064)) (node (node (lf 11437512780695877238806) (lf 8634112159970596012096) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 8634112179769926238370) (lf 3244363) (lf 8043645201829859950636))) (node (node (node (lf 1613957) (lf 981883680853753908) (lf 1613957) (lf 1613957)) (node (lf 14698504387) (lf 8634112174264247173210) (lf 14698504387) (lf 14698504387)) (lf 16175194321) (lf 98959939239947)) (node (node (lf 14563877013) (lf 1116992771199762486) (lf 14563877013) (lf 14563877013)) (node (lf 5704933445) (lf 7969903243938975268876) (lf 5704933445) (lf 5704933445)) (lf 7986864223) (lf 94568201125932)) (node (node (lf 24741897609229) (lf 1053967664244621370) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376054863) (lf 130855843250256) (lf 6376054863) (lf 6376054863)) (lf 3211559) (lf 1080981568514555990)) (node (node (lf 106115691372719) (lf 1080981565829988424) (lf 106115691372719) (lf 106115691372719)) (lf 1108016365720846534) (lf 3211615) (lf 963864884029325356))) (node (node (node (lf 1400971) (lf 8634058110177997701172) (lf 1400971) (lf 1400971)) (node (lf 114362766885004) (lf 8855473108646722584676) (lf 114362766885004) (lf 114362766885004)) (lf 2023651) (lf 1080963973643681799)) (node (node (lf 12617678988) (lf 8855464076158700388406) (lf 12617678988) (lf 12617678988)) (node (lf 1108007568621101266) (lf 114359544709146) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3227907) (lf 1035926880543096884)) (node (node (lf 12819226795) (lf 1080969471201968192) (lf 12819226795) (lf 12819226795)) (lf 6510338137) (lf 3178801) (lf 7084360466799689891884)) (node (node (lf 5033730115) (lf 1080990361923141704) (lf 5033730115) (lf 5033730115)) (lf 1630363545428901930) (lf 3539307) (lf 8412724198492798189612))) (node (node (node (lf 1433759) (lf 9150639001836842729524) (lf 1433759) (lf 1433759)) (node (lf 14966989007) (lf 1130514567479771162) (lf 14966989007) (lf 14966989007)) (lf 8121147447) (lf 963875879145439243)) (node (node (lf 6644080675) (lf 1116998268757737530) (lf 6644080675) (lf 6644080675)) (node (lf 123709622509721) (lf 1556518) (lf 123709622509721) (lf 123709622509721)) (lf 3293453) (lf 125354526933050)) (node (node (lf 12148170915) (lf 9150548936441364922432) (lf 12148170915) (lf 12148170915)) (lf 140752589619408) (lf 3522875) (lf 8486322023603420708908)) (node (node (lf 55531042054213) (lf 1035951066443415636) (lf 55531042054213) (lf 55531042054213)) (lf 1941733) (lf 3473785) (lf 8264961099116549947444)))) (node (node (node (node (lf 1335443) (lf 8633941016587685855284) (lf 1335443) (lf 1335443)) (node (lf 48933166964805) (lf 8486529212276024311894) (lf 48933166964805) (lf 48933166964805)) (lf 8855513644349823500462) (lf 810742494416699403)) (node (node (lf 46732801122323) (lf 1026920777310076982) (lf 46732801122323) (lf 46732801122323)) (node (lf 5839167571) (lf 138001864179780) (lf 5839167571) (lf 5839167571)) (lf 2056427) (lf 1035953265466703883)) (node (node (lf 90067113590792198824411146) (lf 1035945568885194810) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1126020317460381850) (lf 13557547082) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3293467) (lf 136349643374664)) (node (node (lf 16510337207) (lf 9150639008433912496192) (lf 16510337207) (lf 16510337207)) (lf 1603336999258325028) (lf 3211601) (lf 8633941012189639344172))) (node (node (node (lf 188423) (lf 1053941275965423668) (lf 188423) (lf 188423)) (node (lf 129207314768067) (lf 9150639022727563657306) (lf 129207314768067) (lf 129207314768067)) (lf 1153054011731837136) (lf 981883680853491723)) (node (node (lf 14698143899) (lf 9150548930943806783542) (lf 14698143899) (lf 14698143899)) (node (lf 48933972254741) (lf 108861583835156) (lf 48933972254741) (lf 48933972254741)) (lf 25636487262) (lf 1008900884732313644)) (node (node (lf 1351104630041640972) (lf 1080990361923141690) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123710025195727) (lf 972888582937837642) (lf 123710025195727) (lf 123710025195727)) (lf 3326247) (lf 1117012564556841050)) (node (node (lf 105565935485086) (lf 1053962166686400584) (lf 105565935485086) (lf 105565935485086)) (lf 1974503) (lf 3375461) (lf 1035922479140995116))) (node (node (node (lf 147335430619140) (lf 8486511179185817124916) (lf 147335430619140) (lf 147335430619140)) (node (lf 1695823) (lf 9150666049822886068324) (lf 1695823) (lf 1695823)) (lf 2056403) (lf 5637619723)) (node (node (lf 6375612447) (lf 9150620988537844842550) (lf 6375612447) (lf 6375612447)) (node (lf 1777753) (lf 13959299104) (lf 1777753) (lf 1777753)) (lf 3293443) (lf 864791194214334518)) (node (node (lf 62126769446959) (lf 1008911876090396736) (lf 62126769446959) (lf 62126769446959)) (lf 53332689952801) (lf 3375413) (lf 8264952087519248678956)) (node (node (lf 5570650179) (lf 1117024657037197384) (lf 5570650179) (lf 5570650179)) (lf 9224444023324234498250) (lf 3441009) (lf 9150593961442522431532))) (node (node (node (lf 1187981) (lf 1008906378532044854) (lf 1187981) (lf 1187981)) (node (lf 16040714443) (lf 2007078) (lf 16040714443) (lf 16040714443)) (lf 7986798679) (lf 1116998268757737483)) (node (node (lf 124256760709283) (lf 123151745351738) (lf 124256760709283) (lf 124256760709283)) (node (lf 123159866687640) (lf 13959299110) (lf 123159866687640) (lf 123159866687640)) (lf 3244303) (lf 136349643374650)) (node (node (lf 1482805) (lf 8634058116775067467840) (lf 1482805) (lf 1482805)) (lf 7181492323) (lf 3440961) (lf 864785690750566444)) (node (node (lf 15369543813) (lf 1035953265466703956) (lf 15369543813) (lf 15369543813)) (lf 62129856929895) (lf 3219847) (lf 9150404814656219037748))))) (node (node (node (node (node (lf 548871) (lf 1008905279020417076) (lf 548871) (lf 548871)) (node (lf 56630687899719) (lf 1080990361923141716) (lf 56630687899719) (lf 56630687899719)) (lf 7449960551) (lf 3441023)) (node (node (lf 1812111379) (lf 864791188845625398) (lf 1812111379) (lf 1812111379)) (node (lf 62128917192777) (lf 2007230) (lf 62128917192777) (lf 62128917192777)) (lf 16712130743) (lf 117653516222475)) (node (node (lf 10773348923200854310916) (lf 136347495497786) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1794139) (lf 12752076842) (lf 1794139) (lf 1794139)) (lf 3227925) (lf 1053947876122378304)) (node (node (lf 134153036538034) (lf 8634085138372831739968) (lf 134153036538034) (lf 134153036538034)) (lf 15369789635) (lf 3162439) (lf 1026915279751823404))) (node (node (node (lf 2483134469) (lf 1008905279020531764) (lf 2483134469) (lf 2483134469)) (node (lf 1477229061658452038) (lf 8486511200076538052698) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 62129856716849) (lf 94563637493771)) (node (node (lf 10268876933) (lf 963870381587464246) (lf 10268876933) (lf 10268876933)) (node (lf 102157552558725185994768402) (lf 9395634188) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2105589) (lf 1080990361923141643)) (node (node (lf 8633859947400709554314) (lf 1117012562409111610) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1826911) (lf 114362363281476) (lf 1826911) (lf 1826911)) (lf 3277089) (lf 126454038577236)) (node (node (lf 1414162721943142426) (lf 125351037141064) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 61029808136231) (lf 3277139) (lf 981879282807144492))) (node (node (node (lf 10201727108) (lf 8486466143189543338036) (lf 10201727108) (lf 10201727108)) (node (lf 13624713357) (lf 8634112177562782056544) (lf 13624713357) (lf 13624713357)) (lf 679987) (lf 1053941275965161483)) (node (node (lf 12684845205) (lf 9150566945342316298294) (lf 12684845205) (lf 12684845205)) (node (lf 48934106488855) (lf 311318) (lf 48934106488855) (lf 48934106488855)) (lf 17248952513) (lf 864790094702706740)) (node (node (lf 1433647) (lf 105558754000960) (lf 1433647) (lf 1433647)) (node (lf 1008928926708973774) (lf 8191291228506517274698) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3309867) (lf 1080989265095950436)) (node (node (lf 21475368992) (lf 1080987063388209224) (lf 21475368992) (lf 21475368992)) (lf 2040049) (lf 3359079) (lf 8486466138791496826924))) (node (node (node (lf 9961593105864873558022) (lf 8634103146174271488052) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 5302214727) (lf 1130496974353940492) (lf 5302214727) (lf 5302214727)) (lf 9224480056518695862450) (lf 128649974464523)) (node (node (lf 14966579355) (lf 105558753935418) (lf 14966579355) (lf 14966579355)) (node (lf 66526963769431) (lf 393252) (lf 66526963769431) (lf 66526963769431)) (lf 3514795) (lf 1053942378564239414)) (node (node (lf 3691421747) (lf 1116998268757901376) (lf 3691421747) (lf 3691421747)) (lf 141302345490649) (lf 3359031) (lf 819749694074175532)) (node (node (lf 13624729795) (lf 1117010363385823316) (lf 13624729795) (lf 13624729795)) (lf 16175177963) (lf 3424627) (lf 9150620983040286703660)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864790089333997620) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127008023044291) (lf 1117024657037197396) (lf 127008023044291) (lf 127008023044291)) (lf 132507192090855) (lf 94568200896523)) (node (node (lf 5570224147) (lf 8633941017687197483062) (lf 5570224147) (lf 5570224147)) (node (lf 15101206735) (lf 16443326538) (lf 15101206735) (lf 15101206735)) (lf 2039929) (lf 1080981565829988363)) (node (node (lf 10847144907794593103878) (lf 125351037141050) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 52232909840411) (lf 972881984525893674) (lf 52232909840411) (lf 52232909840411)) (lf 3227927) (lf 117657945423944)) (node (node (lf 30239992635415) (lf 8634103152771341254720) (lf 30239992635415) (lf 30239992635415)) (lf 15504007331) (lf 3457353) (lf 864785691287486508))) (node (node (node (lf 4630814725) (lf 1080962874132201524) (lf 4630814725) (lf 4630814725)) (node (lf 12175328513094792527882) (lf 8634103167064992415834) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 202317723467824) (lf 1053936877918584843)) (node (node (lf 10256632915856606773254) (lf 1035927976699134006) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14698569923) (lf 118756651761676) (lf 14698569923) (lf 14698569923)) (lf 2007229) (lf 819749700382408748)) (node (node (lf 1417261) (lf 1080987063388209210) (lf 1417261) (lf 1417261)) (node (lf 6376087639) (lf 114362765934666) (lf 6376087639) (lf 6376087639)) (lf 3260709) (lf 1008923974476496982)) (node (node (lf 12685058221) (lf 1026938369496236104) (lf 12685058221) (lf 12685058221)) (lf 16040911075) (lf 3424599) (lf 1053936877918814252))) (node (node (node (lf 614411) (lf 8265123228703135580212) (lf 614411) (lf 614411)) (node (lf 15906513037) (lf 9150639026026098540640) (lf 15906513037) (lf 15906513037)) (lf 2007251) (lf 1080962875944468532)) (node (node (lf 12617728148) (lf 8855446061760190873654) (lf 12617728148) (lf 12617728148)) (node (lf 103367511405016791359471638) (lf 15972810774) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3187075) (lf 981883685014552628)) (node (node (lf 3154468903) (lf 1026926274868215872) (lf 3154468903) (lf 3154468903)) (lf 1008928926440472734) (lf 3440941) (lf 1117021360649863274)) (node (node (lf 17181450428) (lf 1080989262411497544) (lf 17181450428) (lf 17181450428)) (lf 61030076604459) (lf 3391851) (lf 8634058105779951190060))) (node (node (node (lf 1302667) (lf 8855473082258443518004) (lf 1302667) (lf 1302667)) (node (lf 7449731143) (lf 137999044362266) (lf 7449731143) (lf 7449731143)) (lf 991351) (lf 136347495383051)) (node (node (lf 2617548835) (lf 1026926274868150330) (lf 2617548835) (lf 2617548835)) (node (lf 66526426865737) (lf 14496235556) (lf 66526426865737) (lf 66526426865737)) (lf 3195149) (lf 10201235514)) (node (node (lf 3691405331) (lf 8486466149786613104704) (lf 3691405331) (lf 3691405331)) (lf 123709958062288) (lf 3391803) (lf 8043600165833586163756)) (node (node (lf 8338874188302428700867) (lf 1080983764853276756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175177957) (lf 3408249) (lf 819754093060210740)))) (node (node (node (node (lf 1597573) (lf 8265006135112823734324) (lf 1597573) (lf 1597573)) (node (lf 126458200178887) (lf 8486511197877514797142) (lf 126458200178887) (lf 126458200178887)) (lf 131407411994799) (lf 128653061865479)) (node (node (lf 14161191059) (lf 963870381587365942) (lf 14161191059) (lf 14161191059)) (node (lf 16174948497) (lf 16443490398) (lf 16174948497) (lf 16174948497)) (lf 25233924184) (lf 1026943867054456839)) (node (node (lf 32438747504683) (lf 136347495596090) (lf 32438747504683) (lf 32438747504683)) (node (lf 1126021967331868874) (lf 14496235568) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3195163) (lf 126454038577224)) (node (node (lf 12752183474) (lf 8855473088855513284672) (lf 12752183474) (lf 12752183474)) (lf 1876069) (lf 3260747) (lf 8265006130714777223212))) (node (node (node (lf 10000375941) (lf 1008905279020630068) (lf 10000375941) (lf 10000375941)) (node (lf 15772246211) (lf 8855473103149164445786) (lf 15772246211) (lf 15772246211)) (lf 141303419363537) (lf 864790088797028363)) (node (node (lf 14496768148) (lf 8412679167994082541622) (lf 14496768148) (lf 14496768148)) (node (lf 5704933397) (lf 9932423188) (lf 5704933397) (lf 5704933397)) (lf 210014640652382) (lf 94568201224236)) (node (node (lf 26941055082509) (lf 1080989262411497530) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376054815) (lf 122060286967896) (lf 6376054815) (lf 6376054815)) (lf 3227943) (lf 1117010365533585494)) (node (node (lf 106115691372703) (lf 1117010363385823304) (lf 106115691372703) (lf 106115691372703)) (lf 16711999717) (lf 3277151) (lf 981879282807242796))) (node (node (node (lf 1663115) (lf 8855419039062914973748) (lf 1663115) (lf 1663115)) (node (lf 129756332376204) (lf 9150621013826612281444) (lf 129756332376204) (lf 129756332376204)) (lf 2023635) (lf 1116992772475125814)) (node (node (lf 1302559) (lf 9150611981338590085174) (lf 1302559) (lf 1302559)) (node (lf 1108004270019068102) (lf 7969885237237047148570) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3252619) (lf 1053941279052611636)) (node (node (lf 16040452267) (lf 1116998268757803072) (lf 16040452267) (lf 16040452267)) (lf 6510338129) (lf 3211569) (lf 810742495758942252)) (node (node (lf 5570601027) (lf 1117019159478976584) (lf 5570601027) (lf 5570601027)) (lf 1630361895557480490) (lf 3285391) (lf 8486511174787770613804))) (node (node (node (lf 1695903) (lf 9150666023434607001652) (lf 1695903) (lf 1695903)) (node (lf 16040730831) (lf 1130534358689366042) (lf 16040730831) (lf 16040730831)) (lf 974951) (lf 1026926274868150279)) (node (node (lf 2886000675) (lf 5637734458) (lf 2886000675) (lf 2886000675)) (node (lf 136903762043033) (lf 13153894438) (lf 136903762043033) (lf 136903762043033)) (lf 3326221) (lf 126454038577210)) (node (node (lf 12148170899) (lf 8265123235300205346880) (lf 12148170899) (lf 12148170899)) (lf 1859683) (lf 3350935) (lf 8633895976193365557292)) (node (node (lf 55531042021381) (lf 1053965465221333076) (lf 55531042021381) (lf 55531042021381)) (lf 15906676909) (lf 3506553) (lf 8412535051706494795828)))) (node (node (node (node (lf 1597587) (lf 9150449850652492824628) (lf 1597587) (lf 1597587)) (node (lf 48933703852103) (lf 9150611998930776129622) (lf 48933703852103) (lf 48933703852103)) (lf 1080995317913600174) (lf 819749693805658123)) (node (node (lf 46732801122309) (lf 1035927976699035702) (lf 46732801122309) (lf 46732801122309)) (node (lf 6107603027) (lf 9395535884) (lf 6107603027) (lf 6107603027)) (lf 2056411) (lf 1080989262411497483)) (node (node (lf 90068884478223274941366282) (lf 1008926169741606970) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 794715) (lf 13960200272) (lf 794715) (lf 794715)) (lf 3326235) (lf 117657945423956)) (node (node (lf 135252682399922) (lf 9150666030031676768320) (lf 135252682399922) (lf 135252682399922)) (lf 195719848296484) (lf 3244369) (lf 8855301941074556616748))) (node (node (node (lf 319495) (lf 1080962874132299828) (lf 319495) (lf 319495)) (node (lf 8634058124478159274122) (lf 9150666044325327929434) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 974947) (lf 1026919677798285319)) (node (node (lf 14698111123) (lf 8265123229802647207990) (lf 14698111123) (lf 14698111123)) (node (lf 5704818709) (lf 114359142055956) (lf 5704818709) (lf 5704818709)) (lf 17249018097) (lf 1035922482496585772)) (node (node (lf 103915460059277) (lf 1117019159478976570) (lf 103915460059277) (lf 103915460059277)) (node (lf 123710025195679) (lf 972891881472720976) (lf 123710025195679) (lf 123710025195679)) (lf 3162411) (lf 1026943870544150624)) (node (node (lf 864796144030826654) (lf 1080983764853276744) (lf 864796144030826654) (lf 864796144030826654)) (lf 2040039) (lf 3391845) (lf 1053936877918912556))) (node (node (node (lf 1187981) (lf 8634085131775761973300) (lf 1187981) (lf 1187981)) (node (lf 5436465227) (lf 8855491124144743727206) (lf 5436465227) (lf 5436465227)) (lf 2056371) (lf 117653516009483)) (node (node (lf 2080595991) (lf 8855491097756464660534) (lf 2080595991) (lf 2080595991)) (node (lf 53332287348821) (lf 14496235552) (lf 53332287348821) (lf 53332287348821)) (lf 3318163) (lf 100065759264822)) (node (node (lf 62126769446957) (lf 1026926274868314176) (lf 62126769446957) (lf 62126769446957)) (lf 6510288929) (lf 3391797) (lf 8486313016404165951532)) (node (node (lf 13356277955) (lf 1008923970718318676) (lf 13356277955) (lf 13356277955)) (lf 9224444023324234498218) (lf 3457393) (lf 8634103141776224976940))) (node (node (node (lf 14026940557) (lf 1026920777309962294) (lf 14026940557) (lf 14026940557)) (node (lf 14966972615) (lf 2056230) (lf 14966972615) (lf 14966972615)) (lf 7986798647) (lf 117653516124167)) (node (node (lf 29140078338083) (lf 125351037042746) (lf 29140078338083) (lf 29140078338083)) (node (lf 1117015867454570648) (lf 14496235558) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3260687) (lf 105563317403712)) (node (node (lf 29140480991253) (lf 8855419045659984740416) (lf 29140480991253) (lf 29140480991253)) (lf 7181459523) (lf 3473729) (lf 94562832302124)) (node (node (lf 125357547602052) (lf 1053967664244621396) (lf 125357547602052) (lf 125357547602052)) (lf 7584211051) (lf 3416479) (lf 864790088797077556))))) (node (node (node (node (node (lf 155659) (lf 1026919677798334516) (lf 155659) (lf 155659)) (node (lf 56630687948871) (lf 1117019159478976596) (lf 56630687948871) (lf 56630687948871)) (lf 7449960527) (lf 3473791)) (node (node (lf 3422724115) (lf 864791189650931766) (lf 3422724115) (lf 3422724115)) (node (lf 1513262256791076936) (lf 2056382) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16577781975) (lf 125351037141003)) (node (node (lf 56628540137507) (lf 117653516222522) (lf 56628540137507) (lf 56628540137507)) (node (lf 6376087579) (lf 107763548586026) (lf 6376087579) (lf 6376087579)) (lf 3277077) (lf 1080969473886650432)) (node (node (lf 1098981675319574676) (lf 8855446067257749012544) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 15369789603) (lf 3227975) (lf 1053936877918699564))) (node (node (node (lf 4630618117) (lf 1026919677798449204) (lf 4630618117) (lf 4630618117)) (node (lf 1477229061658452036) (lf 8634085152666482901082) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 202317723713616) (lf 963864884028997643)) (node (node (lf 12147957909) (lf 981884780365381686) (lf 12147957909) (lf 12147957909)) (node (lf 14698602707) (lf 12751831052) (lf 14698602707) (lf 14698602707)) (lf 2105581) (lf 1117019159478976523)) (node (node (lf 1053937981860438154) (lf 1026943867054456890) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 53332690034775) (lf 114362497499206) (lf 53332690034775) (lf 53332690034775)) (lf 3326241) (lf 128653061865556)) (node (node (lf 12953559221) (lf 131948912214088) (lf 12953559221) (lf 12953559221)) (lf 13208400242012121219142) (lf 3391829) (lf 1008900880974020652))) (node (node (node (lf 106507) (lf 8634040095779488186420) (lf 106507) (lf 106507)) (node (lf 15906463885) (lf 8855473106447699329120) (lf 15906463885) (lf 15906463885)) (lf 1666396739890462770) (lf 1053941278180196404)) (node (node (lf 12684845197) (lf 8412724203990356328502) (lf 12684845197) (lf 12684845197)) (node (lf 47834326425623) (lf 1556502) (lf 47834326425623) (lf 47834326425623)) (lf 17248821441) (lf 98966247637044)) (node (node (lf 3288719403) (lf 963875879145504832) (lf 3288719403) (lf 3288719403)) (lf 8265145767599913156766) (lf 3326251) (lf 1117018062114979940)) (node (node (lf 12953567420) (lf 1117015860944044104) (lf 12953567420) (lf 12953567420)) (lf 136355549855972) (lf 3424615) (lf 9150548925446248644652))) (node (node (node (lf 1302673) (lf 8855464075059188760628) (lf 1302673) (lf 1302673)) (node (lf 6375989323) (lf 16442818572) (lf 6375989323) (lf 6375989323)) (lf 2040053) (lf 131948912001031)) (node (node (lf 14966841503) (lf 963875879145439290) (lf 14966841503) (lf 14966841503)) (node (lf 66526426882121) (lf 1556516) (lf 66526426882121) (lf 66526426882121)) (lf 3547567) (lf 1080963976328511542)) (node (node (lf 3959857203) (lf 8043744292016778559552) (lf 3959857203) (lf 3959857203)) (lf 141302345490641) (lf 3424567) (lf 819749695013699628)) (node (node (lf 14161600707) (lf 1026940568519524436) (lf 14161600707) (lf 14161600707)) (lf 15906726117) (lf 3539315) (lf 9150638997438796218412)))) (node (node (node (node (lf 1138821) (lf 864790090139303988) (lf 1138821) (lf 1138821)) (node (lf 117661570228418) (lf 8486484176279750525014) (lf 117661570228418) (lf 117661570228418)) (lf 132507192090831) (lf 10201022475)) (node (node (lf 5570256915) (lf 8855301946572114755638) (lf 5570256915) (lf 5570256915)) (node (lf 16174948559) (lf 16443375696) (lf 16174948559) (lf 16174948559)) (lf 206716307161176) (lf 1035947767908483083)) (node (node (lf 10847144912192639614982) (lf 126450682986554) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 122610245066955) (lf 1071961176328224810) (lf 122610245066955) (lf 122610245066955)) (lf 3277079) (lf 119856968712264)) (node (node (lf 1396180759362289702) (lf 8855464081656258527296) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 15772442819) (lf 3162443) (lf 864785692092792876))) (node (node (node (lf 1155205) (lf 1116991671688036404) (lf 1155205) (lf 1155205)) (node (lf 14698537163) (lf 8855464095949909688410) (lf 14698537163) (lf 14698537163)) (lf 16175194349) (lf 1116987273641295879)) (node (node (lf 10256777031044682629126) (lf 1053942375477051446) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 14698569875) (lf 130851279847436) (lf 14698569875) (lf 14698569875)) (lf 1941693) (lf 94568201011244)) (node (node (lf 26941055131685) (lf 1117015860944044090) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376087631) (lf 118760812511306) (lf 6376087631) (lf 6376087631)) (lf 3309861) (lf 1026938372986011734)) (node (node (lf 1548469) (lf 1035945568885194824) (lf 1548469) (lf 1548469)) (lf 16577847527) (lf 3490135) (lf 1080958476085690412))) (node (node (node (lf 1155211) (lf 8412697181293080428596) (lf 1155211) (lf 1155211)) (node (lf 15906414733) (lf 9150666047623862812768) (lf 15906414733) (lf 15906414733)) (lf 2007219) (lf 1116991671687872523)) (node (node (lf 12617728140) (lf 9150593966940080570422) (lf 12617728140) (lf 12617728140)) (node (lf 122610110881991) (lf 104463939665946) (lf 122610110881991) (lf 122610110881991)) (lf 3195139) (lf 1008905282778824756)) (node (node (lf 7449468971) (lf 1035933474257174592) (lf 7449468971) (lf 7449468971)) (lf 1004422578034032798) (lf 3457325) (lf 1117024659184746608)) (node (node (lf 1597507) (lf 1117018059967332424) (lf 1597507) (lf 1597507)) (lf 1630363545429098570) (lf 3441003) (lf 8855419034664868462636))) (node (node (node (lf 1433739) (lf 9150620987438333214772) (lf 1433739) (lf 1433739)) (node (lf 7449862223) (lf 1130496975293464602) (lf 7449862223) (lf 7449862223)) (lf 8121147495) (lf 105557948629003)) (node (node (lf 2885984291) (lf 1053947873035026490) (lf 2885984291) (lf 2885984291)) (node (lf 66526963769417) (lf 11408850982) (lf 66526963769417) (lf 66526963769417)) (lf 3244301) (lf 117657945423930)) (node (node (lf 3959840787) (lf 8634040102376557953088) (lf 3959840787) (lf 3959840787)) (lf 140752589668568) (lf 3440955) (lf 8264961094718503436332)) (node (node (lf 1613893) (lf 1117012562409111636) (lf 1613893) (lf 1613893)) (lf 1974509) (lf 3424633) (lf 819754093865517108)))) (node (node (node (node (lf 1335435) (lf 8412580087702768582708) (lf 1335435) (lf 1335435)) (node (lf 1035945575865442498) (lf 8855446079352376918102) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1080995317913796814) (lf 128653061865483)) (node (node (lf 14161240211) (lf 981884780365283382) (lf 14161240211) (lf 14161240211)) (node (lf 1080987069898670224) (lf 16443621486) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16712130777) (lf 1026943867054456843)) (node (node (lf 58827831877675) (lf 1008923970718318650) (lf 58827831877675) (lf 58827831877675)) (node (lf 1126021967331868826) (lf 13154893892) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3244315) (lf 128653061865544)) (node (node (lf 135252682399922) (lf 9150620994035402981440) (lf 135252682399922) (lf 135252682399922)) (lf 195719848542276) (lf 3342667) (lf 8412580083304722071596))) (node (node (node (lf 13221601413) (lf 1026919677798547508) (lf 13221601413) (lf 13221601413)) (node (lf 15772377291) (lf 9150621008329054142554) (lf 15772377291) (lf 15772377291)) (lf 16175177937) (lf 98961684070411)) (node (node (lf 1269787) (lf 8634040096878999814198) (lf 1269787) (lf 1269787)) (node (lf 5973385285) (lf 12751896596) (lf 5973385285) (lf 5973385285)) (lf 25636552814) (lf 963864888458526764)) (node (node (lf 1351106279510458404) (lf 1117018059967332410) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 105784551419033653416149022) (lf 972885284402954308) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260711) (lf 1026940572009267290)) (node (node (lf 105565935550638) (lf 1026940568519524424) (lf 105565935550638) (lf 105565935550638)) (lf 1892581) (lf 3318163) (lf 1008900880974118956))) (node (node (node (lf 1155085) (lf 9150566944242804670516) (lf 1155085) (lf 1155085)) (node (lf 129755929673868) (lf 8855491123045232099428) (lf 129755929673868) (lf 129755929673868)) (lf 2023603) (lf 105557411708939)) (node (node (lf 2214846491) (lf 8634112154473037873206) (lf 2214846491) (lf 2214846491)) (node (lf 1108007568621101254) (lf 311328) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3260675) (lf 1080962876816883764)) (node (node (lf 16040583343) (lf 963875879145603136) (lf 16040583343) (lf 16040583343)) (lf 6510338081) (lf 3260721) (lf 810742496564248620)) (node (node (lf 6644342851) (lf 1080992560946430024) (lf 6644342851) (lf 6644342851)) (lf 131407411962027) (lf 3375473) (lf 8634085127377715462188))) (node (node (node (lf 1695919) (lf 100060390441014) (lf 1695919) (lf 1695919)) (node (lf 13893198023) (lf 2007072) (lf 13893198023) (lf 13893198023)) (lf 974935) (lf 1026926274868150283)) (node (node (lf 12013887651) (lf 117653516124218) (lf 12013887651) (lf 12013887651)) (node (lf 136904298930329) (lf 13288128550) (lf 136904298930329) (lf 136904298930329)) (lf 3162383) (lf 128653061865530)) (node (node (lf 12282388643) (lf 8412697187890150195264) (lf 12282388643) (lf 12282388643)) (lf 6913040483) (lf 3375425) (lf 8855256905078282829868)) (node (node (lf 11953868501719538221060) (lf 1080987063388209236) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1941677) (lf 3539321) (lf 8633895980591412068404)))) (node (node (node (node (lf 1597603) (lf 98961684234292) (lf 1597603) (lf 1597603)) (node (lf 48933703852101) (lf 8855473100950141190230) (lf 48933703852101) (lf 48933703852101)) (lf 1080995317645164718) (lf 94561892663303)) (node (node (lf 1243039678052057092) (lf 1053942375476953142) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 6107619411) (lf 9395552268) (lf 6107619411) (lf 6107619411)) (lf 2105595) (lf 1117018059967332359)) (node (node (lf 129204227498147) (lf 1026940568519524410) (lf 129204227498147) (lf 129204227498147)) (node (lf 745557) (lf 14497071192) (lf 745557) (lf 745557)) (lf 3178785) (lf 119856968712276)) (node (node (lf 172627285393450) (lf 117653516222536) (lf 172627285393450) (lf 172627285393450)) (lf 15369789637) (lf 3260753) (lf 9150449846254446313516))) (node (node (node (lf 581639) (lf 1116991671688134708) (lf 581639) (lf 581639)) (node (lf 14027415749) (lf 8634103170363527299168) (lf 14027415749) (lf 14027415749)) (lf 974899) (lf 1026919677798285323)) (node (node (lf 120407194820755) (lf 8412697182392592056374) (lf 120407194820755) (lf 120407194820755)) (node (lf 12544182333624451366932) (lf 130851816718356) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 17249018081) (lf 1053936881006100524)) (node (node (lf 129754989961386) (lf 1080992560946430010) (lf 129754989961386) (lf 129754989961386)) (node (lf 123710025162911) (lf 999917877283504216) (lf 123710025162911) (lf 123710025162911)) (lf 3195179) (lf 1053965468308422752)) (node (node (lf 105015575691422) (lf 1117012562409111624) (lf 105015575691422) (lf 105015575691422)) (lf 16712081637) (lf 3424613) (lf 1080958476085788716))) (node (node (node (lf 11611021453) (lf 8855446060660679245876) (lf 11611021453) (lf 11611021453)) (node (lf 5436465223) (lf 9150639029324633423974) (lf 5436465223) (lf 5436465223)) (lf 1859795) (lf 125351036928007)) (node (node (lf 6375596059) (lf 9150639002936354357302) (lf 6375596059) (lf 6375596059)) (node (lf 48934106603593) (lf 15972810784) (lf 48934106603593) (lf 48934106603593)) (lf 3350935) (lf 100065759363126)) (node (node (lf 1369129474381430828) (lf 1035933474257272896) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 6510223393) (lf 3424565) (lf 8633886968994110799916)) (node (node (lf 13624713411) (lf 1026938369496236116) (lf 13624713411) (lf 13624713411)) (lf 9224444023324234301610) (lf 3482023) (lf 8855464070661142249516))) (node (node (node (lf 1712273) (lf 1053942375476838454) (lf 1712273) (lf 1712273)) (node (lf 16040714439) (lf 16443064362) (lf 16040714439) (lf 16040714439)) (lf 7986667575) (lf 117653516124171)) (node (node (lf 55528357404707) (lf 126450682888250) (lf 55528357404707) (lf 55528357404707)) (node (lf 136354006220952) (lf 14898937894) (lf 136354006220952) (lf 136354006220952)) (lf 3293455) (lf 105563317502016)) (node (node (lf 169328347856932) (lf 9150566950839874437184) (lf 169328347856932) (lf 169328347856932)) (lf 7181459491) (lf 3522881) (lf 94563637608492)) (node (node (lf 1630279) (lf 1080989262411497556) (lf 1630279) (lf 1630279)) (lf 7584211047) (lf 3359103) (lf 98960878813236))))))
set_option maxRecDepth 524288 in
private def p20476 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x55c0dd45e987d212c2279c11d0a8a13cc02c45e78afe07122f2c1e303c211922f0c5650ab514ae29585408bbf052401281350bbd066e0a4802501da04d4085853309da01620cac19508ae066a28ac03d0a29133606f84cc800b013400245df808e2ed22eac04717d113fe01e84fe8ba300f45b645cb88e62f32056c0d9015917260a68bb8821700f4085411d8096047205cc049017101660238058845b01341164209807e0822105c03f0415043e01e810e822300f408840af807602ba058c03b016108ae026822a80b7011c02d45c78be217922e2c5f10b8d16b62f885ac8acf17c42b345bf8be216fa2a5c5fd0a95134e2f484d28a5717a429545058bd2141226dc5f909b5163e2fc8be2899717e426545818bf2163a2bfc5810afd15ce2c085728ac716042b145518b0215422e0c5df0ba116de2ef85c88b1b177c2c645b58bbe17022d1c6010b4516c630085ca8b4318042e245758aea1682297c5b70a5d0a962ea82a48b4b17542da45258baa1492267c5fb099d111e2f384468b47178422343238b620c8a152c5a50549136e2d182a4801b136c00644d789ae0032269c4d30019133e267800c8997132c0064bef807a2fba092c0530249160e029858296c301fc5b043dd89360f72095c0530255048e0298122824f014c093412980a604a218bc49d062d0f8624d83e08633127418c431b893a0c6a18ac49d06290e8623483a087bf126c1ef43e389360f8a1edc49b07b5061e2358186831311ac0c4418588d6061224cc46709312dae0f28b6a97f7027c19080e897f30fcc2584ba7871e0082304c5610a9f177c2a74555835204fa29fc3f7027d14662aa853e8397182428c41c7839612a40e345978aea165a289c5f90a2514565d381170a292fde13a825497eb011c09a802500b102b604180ac97e707740fe4bf180662d7a5f2c155084113f613e83b2821b00f4086406589fa0192283c5d50a0d13de0328be509ed2db65b6806497df05345d345918bf616425d2c065174a02ba5f6c49d093608f602a823c851310941444beb8486033a5f4c50100b12f9e029849b02aa04ac00f849d04f608f25f2c5f90b320a225f1c4f700c913fe27f810c8bc717f42f1844696db2db40884be18a1a145a268c00d00ca134426745458b6e15122c5c5750b15140628080648237012c08d4bdf8c0615b62fe856c8c1317542a145ef8b4215d427a45a98b7215ea26fc4df0b41139627285a88b7317c42f745af8b5e16e430445a78bfa169a5eec16703012e2e03181428ad7070c5c5856a97b72e540bf4bd9852210ea5ebc477065612e25eac16702fd2f4e028849b0252049c00d807317052f462368490979f05a40d045ff8c0217fc5cc4bcd82ce06842b586010bd612425d8c09117612f2e0b38bca8a7b17e429e45358bd214d25e5c17f16fe06825e4c6010ad52f1e03a81be978b2e542484bc38a7e15540b04b97972e1242276c5fb09d9154e2a9816097832d342dd4bbf87322ebe2238baf0b752ee6025803d01ea2ee408e85330bf614fa5b6cb6d0a692ef601e8bb89777035c032805b0a0313dc2fc84ea89bf019426f850089f713ec03245878bd2161a5dcc0f502192ede251849f08ba11440cc81cd036d2ed602c815f176713b42aac5fb0aa915662ac80648a1b17a42864ba58a1a2db62f484fa8ab313f428780ac89bb13742ac45098bf21422266c03b099916562ea85188b0b04745d2853e8a2b2db40af44f98bf6145226cc5f90b0913462fd84f8800b02e428a851909a2136427c859500ca001411545318a3e03a226ac5310bf2147a266c08b00ca13dc27c84fb099a134426a851f0a2a143407480b9064e02ba5d8c0e31705140e29085fb0a052ebe30085e0975b126c5d4c05317512eae0278051019d173630185398bfa173227fc53900ca137427f4ba982a6049a5d3c0f50215154e03285530bf213da5d2c4d1174713e403245dd80ce01a40df44e389c617725d0c46d09d212da5cfc7a5063e1e825c1c49d018301440604b4f88da2d3a0dcc27d06d506de0dc8073036d15a603a81ba89cf139c2b44b7f970615aa2facb7f0fa5139627285f4973b2e24274c4e90bfd2e6e237848e973311b425c4b7d96fa15aa5cbc181172b17b42aec5fd0ab913862f784e10af6070a274c4e90bd6124a5c9c1af09612e4623d820505952e3e2428467098212625c6c46d09252e2e2748576971311e425c4b87838a06442bb85658c0215922afc55f038a13842bd4b858bfe2e0e300855a970305940c04b7f86421ee22f2c5e5088d2df630085ea96f713842b381908b5718042d54b798be2157a217c42f09610e4e00d801d0725049607c815502492dde22c844b16ad160e0a9812283ef07dc00685830bf2132a5bac3e9046e09425b9c4b5084e17fc30085d696e311e40c74b6f80aa09dc0f2823c96db14c42fc85528a1f17542874b6b84ee083a5b4c28100f12d9e229845f05a52d9612e828a85af09cc14b42d185ae1154168436786ce12c25b1c271069307741084345869201d41a24b6184e20a5a5afc07f00892d76138820e96b706c42584b5988b611345abc1ab09612d56248839916a717b42dec5fd0b792d46231845503312d3e24884b70bd62d3630085fe942f2d344fb82e1142d2d3617282eb13c52d2e2398492969305742164b4782d2067a09bc15d026d) (ReplayFast.packedGroup 6 0x29b6024849b093a01345398b6f14e2012c5378a6d17ce29d422c84511a75312e1f38c4a812f039404b43d7897e32a2092c3d70249350e3308d418092012c61c4d3f850234f60aa80789a770e941d985d2985b09f41678c2c9a73040c09d4d378b72124269ac3250bfd34ce31d831f0c6d34c661b86449a5f004400e81fc9a5b09ec0aa83d9083534ae14080e706950b36170829b059927461ff83fd13a10c462458198812f025c1884b6980f62da2694c38d004113a623684e89a4f07745ae4d25898a10ea66dc3b119b5341e1f4838f046a0f6a20cc1b10986341a20bc41700ee1062691c3ff096e18142b385c5031e110c1d44d21806601122c3c587092133761d28cdc981712a406944e989d212d2011c0231815042e299810a9a3f138424a4d1d81b214621b4c36909612a86023804d1541346e22a84630339346607082c9015d345e18380b89a2b03640744c018046016a2d2c0231801019619b85a500c9137e26f828a9a2703b40854d11822e2d1a687c3ff074d139627284949a1b0ffc63d4d0b88e2124a64fc4c706dd0e7664f839c977b05345de4d09884a2e822ffc5ff17a1341e1f884b09a0b06a40a14d03978a2e02680c5ff091d33fe1fc8ba099fb17b42ae8b8099f70edc0fe4589891e161e2d185ea800f16242c3850f09f6001c0574cf988be114c16a4bbb80922eea67bc5910a6533d623684b499e708dc1ed4cf187ee018c12c4cef81da337a676c1d9045531f606e8c7c99d70ddc1cb4ce982060e72600c05b1802027a673c29b17212fa60b28be898c7318c3524b7388ea0ffc5b945958b2a02e2672cb8919c7070c670c57f0c151a9e0d886a698c331840c24cdf829213fa5c3c0dd170d33760a8810c805f00bc03d804499b709fc108442180d601a42104cd9829613ea188c3110181335e1178340976b03740458bb499ab0134669c0f509fd334661e8494999f06c406780d301220302666c2a7087e10f418b8315016e08a40d08c91079d332e05b82290631332602e8254998f0a4c1b84cc58986330e14883729983122c2324cbf83e632f61bc83969977126c54c8157083132e611b8256996f0fec1bd83ce8a7f06c429f4cb580aa014c6074cb395de2be41e68b00996316fc2ed4caf86f20e64631cc630b852a8e09a8aa2995b01540288318995707642684ca985e2320a653cb4d096d328e02a80531806013c00c800f07d2328a1f1c3e107c60f9420f4ca587f212da64ac3ef1929328e0fe825699430e6464fc5b50ac13276027805101a1326e0d58baa80db01c4036805500a232241a6831899332de45ea4c978bda15745ea4c9580aa013c1488254875b0eb42324c93835a0502648c5c10ae1322e0c88c8b0921323e1bc8398991b11cc6464b7b96f61812646c1910926322e27385f69913015402882a70635321e0d580ce990b12bc0674b9388d62e4a641c483093132062e3860498ff03dc07c846498fb022c28c4c7b88ea12da63cc27f042928de51b831f140d17fe2ff85ea98ef0c7c4df4c7596a61242639cc3307a131c62148c6f89c617ca636cc3d169531ae186822a98cf0f3411645958b2a13c402d4bb3804a2eca5e1c02b1785316e029815300f12e961f483dc8a3300ec5d2415f828e057c28c811a9893051c077812f02392ece09a80591766058261dc2cf182709f410a4bbf84ee319a197c32f080e12d2353c06301a51a961bb83988d4716842dd469b86ee2efa34cc2f706dd1a2605381868cf313042584641854e0c5a315c3fd096d174e3448c490d4e119c24e86410ba61a6425845d387ee18ac35184a70d361a9432085d30aa2316c0e686788d37190424e8c490d4e198e23384bd1825190662486a70092011c02581b1035e18ac320866302ce06942b8854f187604ec3528103077e1a6a634c3e509611a6625f869898cf07941084c65897a12c2631c56302fd318623083a098bf08dc6114c5d8bda2f42624cbd10bda15b4624866298b7011c025868e98b3130c2584c5782ca064262ac2370635314e2b78b7917b931461928316989f0ff41e94c4d80be0952625c38307b53126024804b0345311e11b8314988b13140e64c4388d22fe2620c4c5096130fe0f78396986b0e1c1c280208d3330d434c4c3d8b52071261dc047009606ac0d886790c561a3e0ae81388d131a3c18f86889873059c0d246a387d20fcc351869b186f01340258c30986b0c843444c338b72173a618c37907a930be2578250985b077410740ad804600ec02c80ad0a1213aa615c38907b50d061a08c29854e0c52613c3f704ad3096035806917720e2420e4c0780b2301c0744c23854e0ce418a4c0387ce300a610c12f01de17ea5d3c063019d0e461c88ba6983f06bc0c24c1d84e2084260dc17103093066130858e982f0fa41f04c1586ee0e6a609c3ef096130460738b688a5703bc08e852b0209303e1c483e0981b0744104440f881e01e2605c0e91813016c603c4ed0a4117962f281fc980b0a045dc4b6982ae2da2601c38307c1300628284ee97ff0f941f044f3804613ca5fec167033d13ce09884f297d305fc5f1c55d0af2070a21cc36101d110de21c843709612f86034806703752f3629280e897870aec04f45318b1e14c25dcc157083d2ed60578be101712db604f86018a0e135a2fec3eb027d17ee0a38bc3023917e60d580cc8be3)) (q (ReplayFast.packedGroup 6 0x224c44c82eb1145398608b8d6a9cbf122466a84649b3336644b24dd581063472396cdd50e59397617788f49cb7202c08b88729cb3122c6aa4e578146008272ac7a705d61e82729c17302ea008266ac17719a90ba63d887db05d21f0266ac17900411c4638582eb0e2128460a88cd486570cac5084e51817a0c6a5c8c4b917be068a155c48b055605e4232429f853e0cb45c84e4f864a1cd2726c06304a937760538188973b2e740d149ab9bba22ca4c4c9ab12aa25941748988935726ac17682eb1295392e17688f69c931b3419686ca9c8f02ec18d4e45833e2f7c25d4e43920e0cb448440958ace1812049c093012a119270ac46d1c2935ae6b58bd49c83059c0b2887a9c7f325c5e84d65855e0c5a430c83f0642218267ac3251a891cd66b28cf48e571cd43954e3d88da38ee15b8c749c731ad417686b29c6f1c9c17687168e3b0bb438e4e359c660bb417087a29c671ecc17387a09c63251417389569c5f09042584e2d8532178a715c2df0d951cd638d82df0e690e761ce817e9c53044c7114e27884a137a712c4751441388e11483d49c431f94081886e9c3f077410943cf86f20f3a70ec31f0f9d386e18f885490a70c7c4294d4b87f6352a2f7c5ef051538663f4810310e935862de8d608f270c7c3c94e1782ba373270ac47708f222ea4f2c06b069d0a7614e829f13c9384e17289de9c23121c2328d29871634a26e7cd651b9d34062368d0093d30c844f44e0f865617fa706c2e505d61eca705c3ef04b138262028a069c0f290c1908a009c0b16042754d7b9af615422c4c4730b112d4e2478b53191d329e65385d694530ff46ce49f794520c7c4fb4ce382ba338a3e4c7c9063e1eda701c06101a538061fe85c29bff0c844fe459389a609a42c9822a9bfb0bd464147b5863a0c843da4d4597122e146c745c39a8a15461bc83d08277040c674813b0aa2170a4f3c32113cd27e619089f89bf70594657c103195d37ce6f981c29bf30c8441d49e7863a279a6fbc279068d37d601a80aa93eb01ac1a649eb93d627d26f9c4e30af937c615484649bdf0ff46e44ded845207bc1284deb87fa35c26f4c475135d379e0ae84288b4316842eb4de587fa11e425a4c6f87fa05746e44b9b9b8e31bc5cd4de3816e03326d8c2eb05da1c42639cc73092122f618f83211179369e6d38db09bc30dec20283d09a4711e46914ddd919e0ba44514d5787fa2d3a272c4e5057d29d60b28473031d26ae4d5895a94332864417886105d220fa50cca1914ea0bbc40f4a19904a0bb441a49ab85de2512454c8a905da2262419c321063e25d23a0c7410e360ba439542e39bba213418e883285bb26ac16e8d5705c527e618e89ec93bb26ac16e8dd50e5526ae4ee89ab143127764ee89f905ce268a4d5c2e105da26aa6efc31f0d91377642688349433271c16f8a189bb705942c342e393ca0b8c4d4473b8e760c7c3954dd9870e0e826ebc37b07f60f426eac2e505de1c32396c71105ce1cb203ec25700fa0a5a6e9c15d0385374604f850301d1373e1fe8cf49b9b338c25b4dcb865a33d26e4cc7117a1371e1ff84269b8b09fc1074dc387fa0f3c21e84b69b8337044f5c321063a27aa6e0ca2713e936fe1028a709b7b040c6cfc46d1b3d35d60ae8d749b3f367c5e8438d89120e342324dbb865a0ca450c4db996a6123a6dbc48708c936d66da835d06a633860e28ce1171136d65a58c6d0bd60d5c5a68b888b9b10146c685cd18f5229e453831d1151138627084909b670fe421d4d7582062fa263acc75197925666ba89589b6327bc18e89f89b5f279c18e89f09b5b0a6c5084a27863e0c845134dab852235426d4c40508ea12d22c4c1650b11369e190831f1455213618f832110990e9e10282e7074e124a6d2c5a10bd50e9e2f985b7074d328608183771942363a5aac10306ee11bc5aa4da382ca11f42d14da186f610146a54d9f8bda15740bf844316a9313e1bc8c4e9b3b338c6b84d9b891206626ccc3211311365e1908a4c9b2b040c5edcbdb1695364e1768b4a9b23040c6c7c16502fd284e17082eb142536361bd8405079d362e13785529b1302dc3204d87880a31ea6c2c5e70c152f6e0b28bda9b072f740c0816510f9360624a85ed0aba2f740c0816510fd35fe03a81bc9afb06a433c4d7b8b9e16fc65e401b8036007409580770479359e03980751acd35e60a980e3037530e605b8c389aef007400a80aa9aeb0c744ad4d7388ce12fc2584d7188f212da6b7c291098610ea2c3c37b08de161a6b6c28306e135ae5bf8bfc9ad32f445be8bfc972b2f745ca8bd09acf04ac00f823c9acb343c3024d6387fe2e8269bc46d1a6e173a6b0c5d9084d357e23a83ff0969357650483ff1405274e1fe840513a5356e1fe8405148d35661fe84051409355e17282ef133d355615584649aa716a42484a23863e288a632c46718c9354626183709a9f1124258467988ce19e26a6cc3916fe2f526a5c205074d13a61fe84e893a327444eb4d49969a34326a3c3fd174133f667e8b4a9a8b170430384b69a7707ec1d04d0f8b722f42654c2e905d6273a627c46d16a930ce6198c4e85bb0ba417582dd13692f9e5e78b9d97be12da436c40510d92dbe1ff8b4e96d3055420e4a7585d20bac4174a7388f22e72538c4751a1d13ce0a384f2859b11c41664a6f809e2da2344c1af0d11) (q (ReplayFast.packedGroup 6 0x336a77ac1690bc50d4e2ff835306ae3342711c1030b7a157477a8398994b0dd421e8ca507b936b6793845f18a9179e5c68d010bee0d5c2f34c99992e2e32643cc990b9d30962218e2297ff131474c4bb187222ffa04bc097094a3d04217c1ab0399025e0ab80e7037e3d040d58281012e3ca426381cc812f055c0738c871e8206ac0698bb1012e131421740978916055c0738c871e8206ac06980911ce2025c79f8bb1180a3b4461283b11b5a0b540598f42925f2454190892e949f28341908a4e9e8736ec65c4f4182ae039c0dd4f3f81ce055c6088051190f321c0dd439d82ce0e72633c26918cd35de01c8d7703f904c602b81311545028e05480a31a51140e1fe8550887310e42818bc298d7099c6354cab809a32aa6ebc1171bad06ce0d9819499230f44648819e98d3130c6344e5f890e0664231845d089e118416a820d0082397a0a0c3e1048a0502679c3e919e53cf600f8123025205546834595804e165279dc0b31e1131661f78c5898d3126c6344b859b1e2e146b8440f8822103a79cc0990d4d3cde089819e9be706c406644299be610a26fbc0e51bed3cd607280c09e670e241c183c69e63126c7688a9899630ddc6584c53829a314a797c0b7063608a42e646098c1205fa796c19105862e220e5cb47179e04740e580b89e5734444854c51979e02dc6288d009e53039c1a64f27846e305a726c3f71c9931060d58c4098cf074c6334f25882e107c13d83e09e4708c478c4f2185ca0bac4ab4f1f876231e2669c14719a53c7603c80190421336e1c183a088370ec41a48cdb08360f1c0f483e707413c6e0ee8cda868f09cc1b183469e330fa46154007800e082278bc0150089303610c8c0c825731fc0954f1584ba074c11644f7884a13da789c389174928461348a109b6307945ae4cd3825e05820f5c27903d5314e0258cd28e8304bc2e4472198a63aaa1d6c3af07591c463a087111b620bbc39045b38b661b0a788c2a7188d14b624582d28a0f141c2964f0f8a32001c786c00b04113c2e3f9876f0206231a784c07f1d2d37a623b8de89e0f004c00f81fc96fb2d2c5be8b469927013c0298c929e0b0e2460b4cab84ca32aa1f1c07100de015402983e29e0716441154c1d977e307412a4f0187e231926dccdb9197907260d881c8867708bc19d83149dff014c02a8c029dfb09ec5dc4efb84520f3a77cc3b3078d3bde04180e1015d2f162398bc51b1d3bd6221817e975f2ebc1cb4ef38206318a778c0ed021b05240864eef89da3002776c25f050d3aee1bb8eba987b11cc61e4a43940232a45214ee785da3b9a775c9c119522692774c56d179d3b9e17789f09dcb00cc5f947478db2040c3a34ee382ce045c0d24ee187120f72639c37b07f631ca187c2cf16d507ae0f5830f0479306e0d78c1a9cb339640104edf850209e46154edd893a12c26e8c08301b2374276dccbf05da36e276cc3fd07a13b461408ed08513098c1444ed78a6613b45fa4ed585220942206c40d18553b4e13882148ad715ac5a34ed182ae10722abc5250aad13e627c80b89d9f022c0574ecd811602e22c1cc7f0b053b2e11483149d9313e42904ec783620fac6b94277897e0dca055c0310155085e13b81e5042d3ace1f38eb2832700ec01e81928aab0fc42aa4ec58a1a134c1508e6a988b06ac6224ec3864a3392640cc8109713b0624e8c648d77118c22b82d28b671aec17586b4866f0cdc05c84f90b653afe24d83e90cf135861fe8d61191d32c62138cb1072d3af60898bfc836b06d40e34ebb872e35266a485ba9d7316dc30341a7834e306a11dc23b06292f066868bc10d493a7e2e08e9e8bc311e42f04eb793020c844ae4b7b88f22dec5c44127810a035c05c40f9824e048c07c83da9d6b0f645b44eb387060f72758c0b71d553abe5e7856d0af20712756cb23074a2c62755c16703413aa614d82ca9d4f02dc5e74ea58ada067a751c1670b453a860b4818e9d3f1544089813e984f018c6134ddd835e377274ec4c706e129be0738a6e99730fa465c4699897e1a6274ac485170f12fc74a45598076156228ac0d7170d046608c8514899b012426640078076001a74dc0d91cd531f60248c7c9d3306ac0e44e97806201120c2c1ad03093a5617b849896b70fdc5ad4c3d987a1242749c0370072032a748c07300ea10722efcb1515da2ab42ef8afc9d1f013c02a82569d1b014402a831a9cb3335472c4387870e05dc07d4e8b870e03ea712c46d1c493a260d580d293570c941b74341862a0c6c1a080e500f122a645489aa9b7700e4055432b9b760cac5154e87855207b26f8c48b1be12c0e0d780d3019e028c5814e85822e068a718ce3105c20bb44a34e8386721902740c325097139fe09781c29cfb0bcc73dc33906dd39e60978bfc9cef0fe419284ba9aab121c6aa4b0380a20082571c3210fb52a8e5818aa315c539b602a8e6c998312746604e758226068a660ccd5198139ce3c783210f29359605e8d6499830a9c6604ae7822e067a553cb11154e04d45734e7181c60302737c0cf01a62ec45434e6d83be008272ece5d11f60bb44854e5d85d63972735c083015d396e72d8762915322a41778e628abf157c0bf49e580ce2792712c4771c4939a613e82109ccf11e462b4dad82e233024f7c23304a10a7614e8dad13dd17866c785e118ad399605d83169cc7) (ReplayFast.packedGroup 6 0x2e345d08d0102d231b42f6826f191a15b45e78b47029e13324a7cb8d1a8e2e846b185ed0bd617dc1fc856d0aca15fc236894f1cba2d1c0e18ea102ba172272ec89f1d2e22724ddc1af030a23d44818e5d13753dfe1fe8e9e9eb7180c3154f138486034a4a7c94f1d2e254272ec2db05c2397437588f7193f029c19c8c2301a6324e121836c9377351c5d08d6312020fe474b88fe830b31dc0c288f91373225c6498473091e17b42b68bcf137226841838a72937305a4239848f0bda15b40cf81130bd62d345a783f9063e26f45b7862b13723c4c4dd4c939eb623d247cc2db0c8a1c443d2c0a70169115e64f85fe835b022c19b41859efe1e940c281b718ee2f4447c85f7014e15fc55b82b91f01061616d81ad030a118c22b817307ee0b541e38c93041a395a47ccbd10bee15fc7c0831f0e1d1e9663b84950bee15fc7a588971f020c7c4de89490f4a23e27c0c9a7128a374c3d0489791260c7c44b44158826105403c4f7f9bba3dce0db870d05fe2c7a615cf73185531fe63f81289efb045c2a845b18b7616c42a84f7b82ce32ba7b4c9051ef22f2a4e2c103073923ee2fb857f0bda15b447d89c512963da444c4f799ef220ba6f9c8fd139e27344a6889b1be6209a7bcc1030f613dde6bb80d29eeb0ef438a4b7f96fe36427b9cb6b07653dc619089c49edf044c29f4f6d9b5a0a644eb83791de93dae1598ef49ed32d1c0e1811302ba14fc3d34df388e6059c5cb85cb09c2026405b815d1be61ea27b3c32111f53d960d586629ec715842da86a499530bdc13b49c1995227027b0c38907653afe0d58ebe9ebf0fdc6be4c2f850630ba7aec16718ea0af45cb4c2f845230ba3d2c473092217b42fb856d0afe2d1c0e1811302ba14fc3d24f5b863e23e27a1cf4316e93d662ec8de684772d0c11d80209eaf0fac2584e578152395a6a5c37b1a950dce2638372993f0c9464f4f5587f6379a73fce7f168d3d4e0d8813e9ea311bc1fd86429e9f17b42ae8f4d9e722e027a5c1b100c60fdc0a14f4786ee08141cb86a314e13836679845f188d04ae0a9812a8f8738343e182e10f6d3cfe0698f0f895e09625a2ca3f022e249a0e6c4a5095a073254ec26304de09a45a24a25825e2a724f9ca25063e27ca72cc9bd063e269a63bcc7713510026718897305be2592003cf0f0012001a6f8cdf11cb13cc624e846516870abc156802084bb097c131825d1685378e6f18cb09e033cc454343d1892217b429c8643025e0f42639c46f18e52b3e23786429587276c4168d6912050536014852a81eb03d40a6811c95832b0406e80d9159d2b0656080d7158506b60d681889dab093c0694ecf9ab6292a0cbcba9032d34fe170872899f3014c69f4c97992e123a5b3ccf916cd3b1e17682eb0f4d3ae615382d289ef098c27b4d859b0a34325f6c0e504f22e0c00e8bec9d6b047c07d4e97846e3c6273dc3f919e539be254860313562e626fcc47302d22e5a296c33f0a5906e62548271037116a60e285a917a137de40082ed0ffd33e67348cf89bc710546154dc780de06ea3f5c7fd179e1faa6b6c56d034934f658e8b11084a2c8a693c0830b49345e0a3852a8257115c227845d08c604aa676c0d701d1331e23a8f3e98e3037c68b4c0d84ca33b25cdc25f18192e2e0598e9690e70fbc76a487189363b1a13dc27b1d6910361f2840c90d705e40cc486588e20e9a42ec4a31cdd1cae2548e7a8e1b1c34395438d82ee0e32423c4c7198d20ee5b58d2704a920ae1ed83e104fe34f240dc3131bed1fde06e8ece8ebf129c12846d581c6316a323c0c704a9127e0d88f00885b10b46fc885c885b127c43984bf085a0c9441d88710c8e211c17883bd06e621ac1418b728c8f127c43983bd1056127c439842d064a20ec438886b040a3ae41e188648c8b131c217464398e212422ebc2810839174604c8de2893f34d4216c75f093e211c36a883b0bae12fc43984c7103621c41a886430c8a191c5e885f30bd617dc2718b4d0afe371c216842710d6056c2008b8b0fee2e246b680db0389127e41d85d7097e21cc415846d098e206c438864505ce123c5cd85f309c610b4213815b08023d1c0c5849f0ba20cd4680449f8952129424f84a715f60da457e4f478bae12fc439846d05ce123c2fb857f0bd62d34263881b06a2190c32287f717120cd46b6c58f0a3e03a40e24b8b85e6397a3afc83b10e2175c25f8873098e206c5e885f70afe1d7c21281c28ebf12fc5a788728baf175c217881a8baf20ec43885d710e635b41b782db08da124c2f984e30ebe35b41b785d71e8e06c45c54f47907621c416d887308da124c2f984e31e951d7e5a4875e8baf0dbc17888471e9a20ec43884770bae2d347a384b69e9b20ec4388d6d084e3d1e1ff8f469e972d241fb875e9e930ffc23a8ca68903120424c4f47877a21aa41dc83b1b553d1605b8e8290a73a842e48b4690770f144398f4510760b84423833910a53d161e28873171a17b42de83c107762194415886b06ee0e5c0f9883a9e8707f401b82549e833d04530840514c53d061fe83ff14bd3cfe1bd84050751399606d8d0086830d0411c807906870d0c7324eb986ee357c75c8a7099630f841ed8155083d329e65384268e3b0ffc658470d8e1a0b9c38e470d8e160b843864585809616126dbc03903f90e061c08db69e530ffc6e44cdb87ce)))) (q (q (ReplayFast.packedGroup 6 0x1c9c190873e8147377405142219aa6374a051c0a3090e12340d683a30e2219145c685ed0bee16f42bf82210dc6242c513ca270ee9242e65f890b0ed108865c685f70afe17cc2c685ed0ada271c6a389eb063e07cc4f48e83198602dc0ff8bcf0442342447749e992f623e449049c7971a17ac5a6846d0d02351c4f4471185da38e44e38e370dbe1bb408b84731c01028e6ee81af091a0c0c3888487035a2eac6d982a7014605cc64f820d1cae380c72940a3893a06bc5d5846b08ca028c0c34df3807206226d9c909114e1ed4239848f0bda16f42b68db31b8232fc6e2cd110dd936ce5be8927063a247a513cdd3111927ae48888f912c1242e637888692131ed44848a27022e23ea484c9eb022e22f6484831d1215229e45e88a69a1334240e14bdb82ba1f5a463c3fd1bcd1a5e2368c748d2b02543154529918e0c8445544cb88e60c8442c86950d2e28fc5ed8cfd092600a415a809b0bda16242b6837f06fa132c2948105124e2d145fe4d95919a0c844584d899a7e2822661c33919851aa63548c370d3902f605e8e8290db21b42164d3f8f7e344448947339a7e1cca687c7f305d61fba420c2eb05c22102620c8ab05c222d220ec2750839284e5ea8d8f10f91f263e488aa93fb27f4486494f9426253a4fec8ab13fa34443dc43ed87da11a46204ccb820635aa465c8cb064222ba661c2a705b1327e23182d4815306bc60f81890152394a64cc06900ce06fc5ff4c8d8f1e2394688896091a722b419088c88fbf295c46987df13e224d24f2c9e506e1314e072834c97d31e5c4c68d1111d92f8e7528602975f23e43794b578132360a55bc46d096d29ce74881be948f0c94141836c9483292c46687d913e224b242ec24b10ba270a4efc2e705da277a4fac1b7163d27c608b8b7c8aa72d2c2fb857f174209bc63681c301b6154a032c40700c927a647c893293ab27fc1908a40938f0bb439147c9863e22fa3dac7b50f910f4e08b8ee319960f4a4e1c4c716ad27062028ba093770c9476542ab88d2126c1c182aa852b3c844b482e112b50a3e14a828f00f10e4e1c98092934b2e342fb857f0bda15b464c8e790385268e18e89e88e7b1cf4175872290b7216c19088389343260c190895e86870a9c1a140f981f20f7a1a5c06700d60d2a4cfc06713e9253e70989f0929307746e2491d935a0b844d248fb863e0c8448e48a385da1b1a341c68310b1225e190883c912b291c1908a04904720f4190885e8f4f2f8c5ea4683864220da340c62b1319172e6d98d7085530aa470844f7903e0c7c41141ad86b206b4322818586b206140d6c9c7064226a20c2c3590b9620bc4aa8905036e228c0b489cf0d021a0c0c281ad137e12741488a85163a10643d88f791ed22fa45c2855f01ae056427b45cb88d606141ac81af035a172c4df45f986723ae222bc2a718a10d7616d845686b30d64622818486b317e423981b7030a225444b894f06b226244a58a730926383c19283290bda251c4a4856d1d4e19021acc7a71346383c646899f06b20d746704359864a0d641948eaf1b1226823d3cc8d05d61c4447d882518ba15742b68d91168e1e9c089895387e23d4a47dcc8d014e23ea4a7c9a5129a27046464897830a17e4449c4c31126225a44cc55d1b21225e3f68a72912b061447a8f6710ef130c43b889385b6330a442c1b1174d17e60c288850bf21b742618893112e226473e889491330b8443bcd010fdb0c946d545f99cc6179c44c45cb893a3162281c1170a050ac62638e98830b06144ed8905114611e44e789a9035a253c4df41ad863e26a20c2c1ad030a0ac44d28893134e207c5e885cb1b3e36f45ca8b4f0bfe17b406f83070202021420183fd0ada072a158c1ad030a17e43f6887702d2254c170846d05720adc1588baf06f22e5c50c88211373317c216495388da2e3468085ed0bd60c942b68565179e2d1c05b8113062e0a6477a837706f2254c6ca85c914e9254e6d6842c90ef06140d687ed02d211b44dc831f05722e5c41147ed830a06b445087ed112e21dc15c8b9490ef351c6b18ba107f239722fcc185035a226c4138b950b9637cc04c80b70bf106b60c288fd10ee1ffc23c81651b7a2e5c79c877c830b06140d689cf13b6228c48289a908f2253e4a98573129d254e30584b71a1a18ac1fc89d51d2e27624a7c479179e2d1c05b81130642271c7418dad136a276414d862b06f23bd430148fb85722ada47cc16908da2e845a58c6d0bda17ac53980db0ada15941378b4718a6063a0d6c94f11f2253c4dd8185060a11b447d8893128a05a461e8b4f17a217fc1ae80db04de17b42f5856d169a15945e78f2d035a064247dc185129e0b844e182eb1376254c6878bcf016e327c47d8bd0993f06bc64f80a70199343e687856e993f1c3462f8e3d1c6d270e16d81af11521b7464f889492a70b6c0d789a513820b842ff8713135a0c941b680a71e26308a4a7c9bb030a253c4a989c3114211b45c685ed1a0215b41928bcf168e02dc0898f6d062d270e5c685ed0bd615b45a689c311262f3c5c480b7064a0c5c23186890e15270e5c685eb169a17b42b681af08d60c847c08bcf168e2e246a380b702260c94320831708c61a2417f84571b5a270a7c0c49d1132131c6ab85e9113d254e4e68d631a8e2e844e489cb07f23a5a4a7c9bb030a253c4508953191b) (ReplayFast.packedGroup 6 0x16ac2f985b706b23b6c0c6898a8c2b02640538473092217b42ae861517021c1c40b829b06f21afc2f1461588e6157429c8b81102e204417083aa89af050c239861509ae06bc06680b70d4e38c424788e513d617b40b48d6c89af050c71884730c2a1a9c24785ed0aba135a30ac4730132029c681880e852b0a5436e861512b625a4239848f129617ac2d585f30b6e06341db89828c2b050c190829508e6123c2f686150ada1c146ee880e8e0b1a9c4f58bfd11c91b966ee81428dbb1b742398295091e17b44ad896913020a6c1bc8ef511d51b7614a81431bba3adc30bc473091e17b429c855d07560c8426b46158132029c67e82eb8642203a0a1c6dd0dca1b740a1872705d611cc38284910bee15fc2f58b4d0c2a185c6b88b8904de070c61e814b01b614c23a5c42d0132340a36ec1430e961b7c17686dc8ecb10145a7474b9e9611cc0a184910bda15b43a582ed1c723444375474b9b8a1ad2383c8110f2237ec4b546ff88e612442f6855d17022f142f5856502ca064c30046e791461b22300c029092217b429c8379186e31d408085e3011207543008bc28dc71b2417586ce8db712442f685390ca70de43298c748d7f059448546ad91721e1a22bc20d06060b52152ccf11cda39320a1c2a50dca0a940a180a308ae2e342f58b4d1a8e361c46c4457828627040a180a3054a115c7a582cd092a17cc27186df06421dbc4668f551191115e1e082a51e96050c05184950bda1b8c29c86df06421dbc464887b022e10142a84143854a050c22b86db0d5a351c3fc46ad892a17cc27186e70d7e269435646bf918e1d9222bc3c1054a050c24a85ed0b7a223c440440b892a17b42de85291102323c1fac3211e15050e0d8840b07ea050a205c2a50dfe1b8a166c8890642221a152c457054a0b34239848f0bee15fc2f58b4d0fba3d2c35f80a30e961c1c2058dd31a1a1f8a205c35108e6123c2f58565169a17b42b682c114ba24fc0b48bcf17122e840c8840b01160c7c19b474b88e6123c2fb857f0e4e1d2c1908bdb03851afe7a586be90db2444190892a8e0f28246868a0288af0a9438242cd87821f7415282cd0e0e028c4368457138306bc23588f998b21d0e0db8a8688af1d0c239848f0bee15fc2f6856d0b7a23e4239848f0bda15b41908dc108ae24aa47cc7bd1406244473f86a490db1c1c05182a5132625841e08473091e17b42de898d06ee33ac7b588ee8e0f0b3435fc473054a123c2fb857f0bda15b42ae842d02ca05fc38286bf1cfe1bda166c1b111a10a966a389fb0e0e0a9405189c111f224ea152c9fb054a0edc239848f0bd62d342f6855d1a8e21b45c08b4b056a0b325a5c9c1140921b64368d709483351c3cec79d1a2223c2513c78f12c6257c6eb88e48e0f27ec6a38706942f0edc4af49fb87820a924f5c8e5022e1e3a485c1690ff90a967a58473054a123c2f6856d12162fa24f4c4c307de0a442e542a5854a11cc24785ed0b7a32fc1ac46a9969617ac23981650dc10a9615280a30d522d2c2f6856d1382271e3dd8d11121d26162b68c8c8d530a9405186a9138227ea485c9c1175d0a963ee82a50e4611cc24785eb0aca17b429c856d0aba16f41608cbd191e046c3ab8d111001046e6c8811a89af25743c78d91101d0a96239848f0bda1574354890a823700b461b837908e605945c081010b12064c0ea8089001a135c2a282a506120c2c1e78c31179e053c08d490b9e9a20da354c4730d5123461f881429173374c49f488f86b232fc37148818fde22ac6de8768831b0a6c239818c90cb12341e347dd891a0bfc4fa474986f6356443243a786f63d541fd87a1074e1eca1d5c3790ca636e2166c7491bb61b5a0c6c37b0b0e08141d5818d05991cb64af89630e5a2512354c6a9091d1c4638887dc8eef0ffc6f347459ede31ca0a1c02f02851cfe24e85e88e670a44705473189820722046c08d1d891cbe01f8caa883709fc20d433781be0cda1a0c2a70681160e06d8c1885d32eb42c141ad835a0ba2396c47b1a951c4673f89328dff1254354c5ed0a7216f41bc8cbd0ca707bc329466791a236f43ba4359891a0d62329c53f1c52309a220cd8108590bbe6a38866835b395476382ef0f6d05c637f82ed0df905b64c2832112c1028e7a580a282b3121c23084411ca5028e1db83bb1bba028a07fca170e21028e0b880a3074611b40d68733091e17b42b680ff0e5e0c84322872c81ff11b4399848f0bda14e435485f70afe17ac5a6856d0e5e1f7c0b688dd0ca6223c3bb88b911021a5c5a986e1173203fc0e18cd103ea07c40b7833301b60564268416d82da24fc47c899882db123c2fb857f0bd631d437081f503e205a40b5816d11e2199c2698ba118da070c2038e6519b11b861bc8c750566168a0d6c0a308da12442f6856d091a1cbc18f87310fbe1b8415381ad1db62374628893e8e630adc3a58c750e891cbe6c488b08e5b1f6452588cd1a2224b2388ca41064222c450487bf13e2244a370ca391186248c4f887ce8147028c0b8c1711b35110610683b28147377405183a30e2212340d6864508da1b8424785f70afe351c51386e11a8e11b424785f70afe17b42d3856d0b7a271c4f581f3063e0e5c4f48441057e02640d7818708c631444778dd30f0d1b8617386ef0dc21adc397873102d2045c1fe837919211c46051872d1a8e)) (q (ReplayFast.packedGroup 6 0x7b215bc1170f810a8603b8bc68443292c1908a08831b122c17985f882873694248411d8f020c7c3bf41058b7a14e465e8ded079d028e23683fd07a101966c689bb1b5100360a18ddd001a019405183c111ba11b4446810504421dd2082c065001a22bc353889f01320bb422040a380ca003408e8143031a22bc08288b713820b8446e8d630146235a0c6c065001a10b45e886670bda1a9c2ae809917ba21fa08ec00d1196019603283b7001a04745a783fd080a236208ec3c100c9041617987a480cb1b94032800d020a1fd408e8bd10bda15b43e48e831d6221f208ec105001a1fd444588b508e212442f6855d188204740b1c771134a21f208ecb570d4d0416006810511020d640f98696820b11b436d406582863774006848d115200340328f4b092a17b42b6855d020a0c843f9887b1c822f7415a83b70b0e2322082c7690fde21e4046c16715cd01960a18ddd001a3d2c03285291a1e22041fa8d9e80cb3d2c205800d828637740468065001a10b408e8395020a11cc24885f70afe0f04356411d801a02341db83c113262dbc4cc410588e612442f6855d1b1e17dc2bf856d1cfe0412046c6e5011903363eb83210f7902360668065001a10b45e28473092217dc2bf85ed0ada1c4423984910bda15b42f5856502ca2e5c5e28029032636f4080862d0f0e2f3c5a38ea109c2064428a8147023a17242a08377011a3a8a066c00d131a0634006814308e6058c4b080a7035e23bc06980cd016e0c7c4bd82b712de0b842478ee90bd90636006816c82c70034032879b1b7a10b2082c473092217dc2bf85ed0ada2f140b28b9700522d1c68b81c280cb003423981431bba1d2c353400d82863774006816302860bcc0828473031a12442f58b4d0bda15b42ae82c100ca1cac15b8e8301a602dc04c8bcf170237ac404406586a211cc24885eb169a0a846f5831f08e612442f58b4d0d261a442d48d711712102403242a188e612442f58b4d1bd611cc24885f70afe17ac2b28b4d0d1620f44f68165178a070c6b88b89080a0cbc1988cef16e1058e23984910bd62d340828f4b1bd611cc24885ed0ada34fc190892d1a221f62082c3c1054206bc0a180a7001a0dfc1d38473092217b42b6810502c60c84203416388e612442f5818702c61b82150c143001a0e9c1bf8473092217b42b6810506420a84203c9271a221f4a150c4731c760a82082c143001a0dfc0c683a708e612442f6856d1b6a04121d3c00d074e050a032c0db00c90e9e23984910bda15741bf8f4d0db63774341418d8286377426583a7001a050c20382f308e612440c68473092217b42b6879c880f0e9c26586bf080e11cc24885ed0a72135c1908795130e23ac1db8dd71305135e23984910bda14e41db8a26880f11cc20384910bd61b8475b44cb80c606c406780b701a6026423984910bda15b435f8b970fd5101e407816508e612442f58565032617b42ae880f12ba256c5cb8d8f0c02185a1d3c3c1074d0eae4198958874f0e9c006847302860dfc24886bf0bda17ac75b86e113090e9e1e0800d028611cc1bf84910bda3adc29c848d13120eaa1bfc2f319890ade1798c230672324a0c6c5eb169a17cc27183fd1bca291c21341059e561eda006c1431bba003204fcdaf13ce288a006c473092217ac5a6800d013e0414172411b82360bb4173883082372084170881e820b0b6c26582e1198a37ac42440ff91ea0b9c483409f88e6063424885ed0aba2e0400682b71e9a0ae404f80ff1c65027e4f182e7134d003604f811b031a00341e08d4706a211cc24885eb169a1924424864b17422e24203840918da0cd4298400d82360e54239818d092217b42ae816517020adc1d3809b056a16242c3837d06fe0edc23984910bda15745c08bc5005217ac2b281650326174c006852f020a27c407f893a874f0adc08d83b708e6063424885ed0aba3d342f984e309ae0e9c07f87ba89af278c4d38749140903fe2398220813f0adc08d809f09ae208c3a283b710b5027e08d82b7072a11cc0c684910bda15b42ae8f4d01fe027c1db89c706421f544f88928813f11cc24885ed0aba2e042f984e30bd60dec7aa8da3056a027a26bc29513e20bbe3ab83210eb50ade1e0811a813f1dfc5e28473092217b42ae8b81005205942f585650ada27c45e78b7d0322022c07781050a0e027a08dc11b05de0adc42182e1106d0ade2398c75056e132e41882e7103d0b96420883105ca20d2177c6ff0547277c48e411b8236132c1518473092217ac5a689e905dd132e08d8473092217b429c83ab06b23b6c3ab89f11001046e23984910bda157408d84cb1e9a351c3ef44cb91260a8e1508683054211cc24885ed0ada15747a684cb13f90a8608d8473092217b429c85eb07560a540b489f10dc21d5a14ac8010642201208dc47316a636e401684910bda14e461b83790bd615942b6855d02ca2e0408085890d52064c08d82a105462db20c6c1431bba0a5426b84731c62123c2f6856d031a0f043538a40831b11cc24785eb0b5617cc2db85ed0aba02645c08811101a06341db881889af255c23983c11c62123c2f985b7076e1cb214ac29508e6135c30a8e31091e17b42f585bd169a2704340461589ae11cc718848f0bda17ac2de8b4d0c2a1a061ac8cbf0d02263a30ac14309ae185471886a70e0e0eec239848f0bd6) (q (ReplayFast.packedGroup 6 0x1744300cdbd0f691746426862c86bb1e0c190877e85630ac416cc06307ee3412158c35d0ba206ac0e082b105b212542f6855d0ada388c2e586970f0d0b6615883950ba211b421682d91db60d62158c601092a17b4711856d0aba131c1f48b770d7e06fc15846bf898e0fa45ac81ab188e172c08e460188da123c2f984e31a6a18020dfc0e7037e054c0ab8ba48c03131c1f48b5916ee17440d58e9d108e311c141828d08d6109c1fc82b1174a0f6c36a8bea8ba336ac14883ef193634941588c1100ba025a2e5cbdd0ba23aaa2a1cca50731103e2168dbd019905d65d081751a010e2e1278cf30ae60fe430040f588e612442f585650bda15b47508b47071630f407a85430a4a3452147cd7102ea2e2205fc0bf063e17ac5a685cb0fdd02fe2f58b4d0b961fc202fcc950522130c1f48237051e2dd412a803700be04f421d8dad176202fc20746ad8d5a172c3b346ad8d7e0b9c35646bf8b961daa356c5cb0eda1dcc14f876a820b0fe4082428f87ee08dc39f844d08960c5418d8cf301ca1044207828f18991aa60b386e08d2f2f442f685bd191e0de429c87890ea237bc76c810102bd1a4e41281f310691a0639f844d08961a02344c8011b7a1dfa340ccf3188e0fe4727466797a217b42b68b4f168e0fe40898ba48c5b20f45b788388c2f37440c846018c1635c22fcc80f1b7a1e3a2dfc1131ad116c61bb8dbe847732b411d459581ae16522ccc3f9169d161e0a58e26835b123450c8dbd03590a8e1518e351b7a046a07fc0ff05c2392a2b4c0770ad10b662c3842c85530aa40108463041a0b622c3cd57107911ae70d883c886b03b476b8cdc8283131c76e411f823e0502218cc351e610fd61c48c2a87c716c4647438b88e605a4645433f867e22ec23d88da867f11f423f8a20867736dc65c40178722005a197c04300f1003e60d800e85fb0a0465842ad85062dd212ec2830209093e5e78187168d08ce190892683cb24b4190891283c723ac19088e483c3268c4f941b993f227da0c4c23719920d020c3c113016e36b2034c0690d2203e20bac32507f238320b9cce31ae102a637880a7863e1bb2027c7d906421efa018c3891d69003e0d7800e803b06e410a40199cda095200bc2fd0041003e033801d08d623e400c80a9002e003a00cc019003a11ac0b983d7097e00c41568edd014e013c0c382331daa0792053c1e318260c52027c0670032013c0b9801d07ae00c405382ad060a073c00a8417036e0d44119833b042a2d7c58e825d163608ac2c085991a7a2d92018c173003a00c405382f7016900c60c4801d02e60f5c25f803082e70064027841700ce00340db8616806300c478489e4809f013c60f41598b221482027c01908c20f8c0548015003a013c4388600809f006423083e301520fd41e380199bba0ef400c80671ee5006660f804f02e6006400a815882e70edc243801d0762013c661801500320f5c0ba845d08c6121c16a82d906ca0cfc5c980c1190a093c1238666809f05cc054800f801e013c581418580ee35fa00ec431003a019c0db846b07de06140ef8a87086e095402e8ddd1a41061600e83ef003e0cbc03381e11a0e04a400683c1078a06141dd81b708d6381c1c5843503e62a6c21b89ef1b4d10d67048a0a87172ce458781f3056d0cbe6ee88d0803b0784683801d00ce06dc591832b83da0c847678d5b0b7d0ade50582b7122907b66ac8d5c803b0edc03381e11a0e00340db83bd030a00740f181dd041a309c16e82f91e7a381c3168b3703e6282a00ec06703c2341c00683bd076e061426481b708d607b40ef8a8717262d6c1248f3d149e007416e82f90c5a2cf41428a4c803b005400e80190b0d07b61de838b002a006400f832f1d0e07b45a1832a865f0ef400a801d003208cc2c3832a83cb118c19741e180ce06dc0f081e3150e2eac05481dd0bf207941f78b93086a09420f2c067001a079c0db8417041a0ef40f24431975602a20f2c6930655078e02a81e50151078603381b7150e07841f784311725078634b81e103c60ef420b41e3878617e46f981fd003e078c7a5868a8bf30fa47478c270152115e1c782fd9e7a17e20f0c067036e1a5c543846b099217a45c984171d220bf412781e1014e034a0f0c697175602a4067801d03c2030422b869285fb0bf434480a708c6118464e81ed01510bf65d580a907163a1c17e86808d2f1a5c1e280550152019c11a800d0466369a34bc055015208d4119801d082e3a4435483bd00ce132434b8b928d5303041238c848d2f117460f4693862a0c6c1408c528d2301a4035841e868b3bac7738a4286570be416e834506562cfa345c3e9182e101c1ed468193ba2c7a333c1ed1a520f1a24cc4bf093118b659d8b0d079a2d022f4c49b0bd1185e7a08b228c2b30ec1b846019ca63cf423085f91ca516fe1ff8a44881716fc22183988247048c20545c9868a17222fcc235182d175e518831f140117261958b34834f38743df4031808a00c40c44067834e377464d80a9002a01140348067037e071a22bc48708ad16262eb8587890e34a41d942a99aaa0aa40104541816a00ba297c8c5063e22ca283c8b309af0c8446744cb96d631e4625444193a62742205cf2507b9101e0aa812287eb0fcc0fc8c6087a3055c53943a787fa329a198cb33165a0f34584410d81da3b5c086432f88c2) (ReplayFast.packedGroup 6 0xd2e0a48d128123024406942d585aa0b44153834a87a70954128806103f9023632a88b3011a23841f784c50642233c1488dab17fe3264608843a811b023419f852e811b02343bc433f9166135c11b83d311c2103446d83e90936317c261805f10e622ec19f8b930ef207bc3fd88b311060a6c1e088d509d20ddc75185ba87a7220c00787fb09320c941e985068933126400787fb02ce391425d81130c0615b475580b71b5a02344428778811b237c28388b307fa04b418f88c5001e1fec04683d2820b0a4426183ef020a10ea274c103182902363bc84e90c06220c2b6808c89d30c9419c8e1509690f4e441849907a6180c27484b711be317c70a43d382ce15b429c8eab033e02dc0898dad11be0f4c29f877889d3220c25b84bb1c2a0c94666449987f20ff41ff88df1d2e236a135c50909b20b241358f0d1a31124e35886c51b7a1c0a247c215042601ac78b4487890a12620cdc18b005e2ab458a819b15d9103e29980dd011613e21f1c02f01210e9e13a841e860319140bc83c303820c044ee802f0bbd0a060d58bf884b31d1c361420d850213f20bcc259035631141e3802f1b3605e4106438f957a2ae410c8aba84b3191412c4235864a08d219ec48b10d50a7614c80f50539085e1738d6283cf304c10b821303ce0c5217fc5af1abd0bf610b8ed31c3e094217dcbe3096d0bce24d83e713850aa65c685ed0a7215b415442d987f20a8c19542a989d20ff419283d2854b115c01081fb19b50a8e1c18cf284730eac0ae87b481f308e407c429383f207ec66a428d9b2e282a0c4c3e90311096617d8b8e846b389425c422782060f8a106c0ab01a507fe23d8cbf0d4636820d6c457044902960d580a4802f005c01082a9041a16220b8cb6b1076095a08fc38f16cd047625783dc8237311c6798f2718aa267c0728cf881ff303467b8bee81eb0fa46238237038d033e11880f8818305dc18840bf89363d5a018c2f3032a2d442968dc71cbd00467a581bf001a00440188bd10bda16f405f8237093610cc679845f06ea112c18d8437018e30fc65c40bf801e0044018829105b100c600780c1023e0e540df800d006200440078457044a0fa40db846d0986108c1e4848f0bda02fc2b68e23023a325c5fe81010bf62c42060c011077600c40088cc505b606fc007800d098611b424785eb0b562d342f6837f07d20e5422b8225017e388c35640a18aba15b42e54031837e003400783e9072a115c05081fd00c200c2050c1bf001a2dd416c403184aa08dc16c4011818204b400881ad06a206fc00683c9072a00c41ac817105da1b7c07a86ec806306b40df800d1946030403181b1001e004416d8395014a1a9c067809901420d6417682e701fe317c66780e50d760b445f98c27046a2efc018802081ff046c4528df901fd047e71c8dbd0dcd03060d6801105b603042548d3506dd03060d681bf001e00441ca80c1001a0b6c24683c71e6611b4151849118be34d42f6811f0ada3c645d282430226033c05b81a3023a36f46fb411f87620b42060c1ad00220b6c69a836c8023004400781bf001a328c060806303621a9c048c0cf012202aa060c1ff0022018c0d8812d035a0d440df800d07d2126c1ca80a50d4e033c0488391023e0a0c146829306b22a4c1b384950cce17cc060858d01aa2ab456e8c07004e089a08fc1b107d233c408f82a483ff004403181b1001e06b40df800d07d2126c35380cf01220e9c6dd8cf1197239c45428368819710547914011837e27d4007833d002206fc246800d035a0cf41ca83590bba0bfc007846d092617cc271858d18be0bf42438283084e0fe40ff4011837e003422b81ad091a0bfc62f83e9072a00bc12c840f1aee07f425480cb00223cd41b845dd872a0f1a207cf7704b10cf60d681bf001a0e542ee82371946115c112828d0526103c1c48f190cce0cf420a4225846e0fa47a141ff9ec207fc11245dd837e27d40df800d035a103c1ca8359001e0bf424a85f309c616342f6856d07120bcc2ee8283084e0fe478c8ba50486044c0598227019607cc05b81a31c8617fa2eec1ad05e60e541ac81bf001a103c24a85f309c60e8c1f4860109520dc422b8edf041e0d3c07285dd1d2607f22eec1bf001a0fa42ee82508c030e8c30080a5037e0e54006845703f918060d682f3072a0d640df800d07d209445b585dd837e11b400683c90bba0fe413d84270c8618045748af50e822c1a300c1b704322c622eec1bf036e34f2207c39510c90bf60d38dbd08d5071e17e83da835b003c0d681bf038e1234006860109360c0c54984c916b5071e16c81ad038e103a0d6c5dd035a18060d881bf091a0034300869709921a02300c48d0c011a5e24888a71e9e0b8a0d6c1ad0bb9180623988a88bbb06fc006849b091a13242ee8b5b074e2a4a2eec2d9081f06fc0ba800c874f02cc35342d98f6a36f417141bf801e06fa11dcd65047509761fe862b074e097430142b1849221720dfc2d9037d0a861f784c516ed06fe0df82b1188a103c6ab82a1104517462288d4e814b0294701433b80ba0cec74442a19b7a013a0e3c48d0b6636f437141bf99360ac462283e9038e0a842ee81bf08be112c229838905d22ee41ef82370ba106fe0df82a10c02199e1f4823719e618b420a8cb085cb36f417246018c020a5433388a68c5b08dc05d83188ba3))))) (q (q (q (ReplayFast.packedGroup 6 0x8cc00f8ab7049e180c08d856d1a21007e00f81fb001e089c0d5849d0cf20fcc7b28ebf011a007c027842d1046045c1fe80cd064220dc2a883bd0a72216c23a8f5a819b045c42c88351af607cc412408d88ca007e113849d03560234234801f02aa24ba00fc227093a02341f68189149e0a7414680cd003e0cfa14ec04f022e059c0924189844e127423481ab02ab13045fc408d811a381c1198167044e013c1198ebf0236045c24e8f6513aa04961fe819f192215cc21e860b0c55046e6ff8a3e811b06ac113849d05de19e4027892f011a3dec146408d8236089c027812d05de115c19d82270356127433c8125011a3ccc67941259e663c9a046c3f9044e06ac24e8679046e013c096892f02ce014c0aa8125080e0d0407b81891c8e18b422a80e7033a093c0464189809e040c09182ab053a11d434d411b8356089c24e82ef0cf2013c49784c505422d647468f7b051a33cc08d841108660622195ca450642280a177c4a7085d097643c832110f5089e00782e3009e089c6d3825d03c20edc6de809e84bb003c17182271b4e013c5aa809f07822dbc0dc4227801e0b8c027812d1d7e0ef46e08909078a0f0c1958227013d08ce119890c809f3d2c02740cd85460fe4127404f809e003c177404f809e09740668bd10bda15b42ae835d0356172a259cbb70e61034606881131871013e7a5804e88cb003c14a440d83622f442f6856d174e02dc73a853e84af003c41b41fb801e2182010cb431ca20082027c25d019a39cc0fd804f0b5107ee12e85ff019b2b8c3e0404f83f6003c1778465009e1034066835d09660d5c3db87db07823d742fa41fb8f6a0d7400782ef08ca013c20680cd099607ec12b44cb82ce11d4202837b18f6180c2b685e31d560a64797440d87de1ed41ae83c1046e17d4206825708ea0ddc26583f919e638341ef845f064a044c62a80b71721132e23a835d02ce31ec301855d0bc62d3c5ee82b50f8111963da835d001e0bbc0b3846504ae136c066823707123c6479383f902262d3c2658e4489b7003c177846504ae0ff40fdc1fb156e12ec265c3570fb507ee00782ef0f6a0d7430186050ada14e47558bfd016e044c0fd82a70996122e23b846d0f8d07ee0fd848a89970d7400782ef02ce0a642e3837909170edc2fa44658f6a0d740b384751a1a180c2b68eab17fa02dc0898dad019a0dec7168f2e882b0284301425d9e9610541de83c504ae013c00782ef06ba11d468686030ada02847558bfd095e02dc08983c31b5a17d412e80cc882b1ed41cb82a507150fd61bc85c3087e32421cbc8fb11790e2e00782e284af1f5419087ba83f71ed46d6831b1df60332030c06103f6095a127c479096e180c2b6824e85e70b7c673423184622fdc62542eb9ace2e0a172c39101e90aae0bb893c854b1a9c04c8bdd0ab62f2412dcf6f17f905de0bb825b132e05ec15582e517aa35ac2b0855b022616d45a6853f054a1f94257811702ba297c5308ca507820e6452a42e5855605ec12d89971e961f94710815d14aa0f0453042ab84b6265c0e185790ada2ff475580b7022614fc3f2811705550a9612d899710de3d2c15281c3014215e2152c25b132e21bc3f2815d14c20a946b58bcb1cc2044c05b82ab94be36b451b42a59c420f0452a427b88d20bca12dc42f098e29241908a0682ef003c437415988d20e842508464824732d420a4121801e10b207cc2eb1029025e537809681831f0c172894e803f3d2c77f800f01820c0415582a51dfe003c06083010916004c00f838a81830f0c77f8645038203041e083b7024606d40bb8e8b02420cbc1f381771d1604841c184cb01f205641fc82dd05f22d3c2e4415987ce033a07cc12101f20c14090827b083e0e9c0e3825b05ba0be45948b3115ba2cbc59a835b03b2036c115815901d5048e1e083b707ce0e0c0d9812281830f9c1c183c1036603041db8122871733540cc43238dc61cf46de85b286170c8c1c589db169e0fe41cb89d71d66003c1854397876e274a191c38b13b6003c191438b934e3dc41e189cd12060e5c450847902d20fd40e487190d32269c192829b063e32044de837506f20e2c4eb43f588ce12fc1788e5906d7127461183390e5638bc1b543cf88f2063c04a8b88872f3a5438c4323939a20b46de87af091a14fc185c113158507260e483f4850311a414041c9861607244d683c3136626d41e78b6f135d0c2e0e483c1135907261e789af1bd223dc0e480890a5a26ca044c16706ee34346c28f490c060d7c2de855d0ada178c1cb8bdd1d56022415981d50616136c191452d8cfa19fc1e789af1bd223dc0e484fd078a26d227ec5a91ad236f45a785ff09c2036c0a783ff1b15072647b8167079e37a44d78947039226d42488dbd0bda1e8c2b68b6f13663cdc2aa41c991ee059c1e789af09820f144d983ff18c6040c3d181c919763d7a27dc1031ec62f5227cce231eb10f3e1de83ce87eb003c41043cf879e0fe45a789b4879f0ef44da800f10420f3c3d183b71b7a26b21e7c3cf07d60edc1de89b5079e0d6424483f4879f0ef44da83cf09f20edc4d644f9989e26c21e7c3bd136a26c40078821076e26b408187a308da2f442f685f318ea14e427181ef07ee0eec4d983fd084e3dfc61783ce89d311e434a818e89af1fcc19087ee84db0e941368cde893300fc026826509f5) (ReplayFast.packedGroup 6 0x1ae57f807f15f60984035859b09da2bc403d804f153d01ae00b807f050e2bea02ec03b1589005e03f8afb002e2bf4578821d15ee087c57a8f1b1602052c1318ad706c201ec54f8047084a2b1401d80d909bd005e00b807f15f601ac02e8f1b1e3e0ec457a82cf177e2b1457f807b15f22a8401d8af1153e2b5c02784eb0b02160c78a814707922f94577405d9602017457f807f15f6098c03d8af1153e2b5c212804f06b617ba02ec07f15f6098c00b830f15f2013403d8ad715e22a7c562804f029600ec06c8500802f01fc57d8af700f600fc12f821915e22a7c56b8af5008e013c27680171602052c5d1802581b22b1200bcaf1007e01fc57d825f00f62a7c02784eb15e613d42ba8581002e2bfc0128af903b230341168305079234ac768835100b3108c5b2402595e22b5c03d8a9f15e629ec53e81df00b22bbc0128ae0802f2bc403d8a9f00fe2bec56b804f09ea15d412f835b01b60a2c211801680b30f6409581eb075a1082012c0250a7a011c03f8afb00d6051c6248bbb0b060f245688aff062608f2027cbf515c1005e03f8afb04be00fc0278af9006601ec54f804715e22b840128135002e13ac02c401794f629f42c78af3028e2bbc1ec8d2d02560ebc00b404f80f62a7c578807f15f6097c01f806b03b22b840128bf5026a13ac2ea8581028e08b457783c916d1005e1db85e48027013c0368013078a003c41140138026062c00b805d001a07ea027c06d0026062c00b805d001a013c0608220809f027c046806d009e0174009818b002e0034688856f16f2364405289d481830f1414640a5878a381a04fc3c100da004c0c5801700ba00341e18a4e811b01b402e80130316005c00681e5125e02341df8232811b004c027805d072e01b40f283ef0316005c006892f1d8206bc14a8165195e21b2036c06d08ca005c02e806d0026062c006892f0786004c0b2804f00ba01b44368caf046501b6027812d00ba004c036815d0ad60444484406d802605a4027805d019a03e202ec013011a01b4046805d002e08cc1e083b701f5023602e8397013e0e2c0098479002e0eac027808d02263acc1fc8b85025e3732046c013002e0eac027856b02ba0f040dc405d802e004c027805d07560e5c0b4808d168e2f3c08a800f05c6040c2af8d450bc22e1413784cc811b004c027856f16f236441c5405d80260174036c23707d2093c1fc8e0d07be0c940898b8917be2d1a02ec013009e0a3c007860311320a52009c01302aa013c046801300ba36540ae88a7002e0294283800d002208dc2948c4b076e0fe4567806c814b02941de806c814b004c027825d02ce3bcc1e18528811b004c00b82cc80db004c469405d80260f042948011078a141a009c017009e04b4060800f014a004c0f2882300ba2254265822107d208dc08d405d801e208c02781e500ba08847308103076e275202ec00f1046013c0f28389076e3c9c4ea81131995004e052806d009e04b40468457046e05b41c483b71e4e1a2c00980f702ee01740fe8cb882ef3a5c209838909120fa4091866701ce06720b6c0a5011a08dc027812d07d2005c08dc0fb00d208dc027812d08ae0fa41e982d7052e09d470640f5846e0fa467980f5038e32c4226831904ea191c2f440fb846e0fa423483830786071c65884c9063208c406385e8811b013c052800f002e046c0f180f9011a03ec0b683bd1b322624154416d802e268207dc017009e04b4052811b03c6003c046816701f20ff408b849d074611d41bd8dd718e6105c07d85cf08ce12142e38b0b053231fa08dc0a50223013c0ae800f038615e42be85770a72138c5a68d0d0236044421681170c5610fc092411b90da0ff46e1862b085612ec1148477064a0d5461489168223070c2bc856d009e1e9c5fe8103022e046c1db832a814b06e40528da7002e013c0968239001e0b8c1d583c3013e040c3d38396814b005c027812d0472003c1718dc91b7a0ffc05240f9802e05b2060c0c1009e005c1e283c1001e0eec07c81111d6e08cc7038683068a2692088c04f022224bc0bb84fb10c104460278dbd085a28640ba40f9809e0f2407d846d01f204446de869318e904460278233168a35a442c40f9802e03e41a98eb681f724bc0bb84cb10c103e60278dbd1432179c04640c1878a013c6d3800f05c636f406040cb876e0aaa060c3c1013d029604f83b703c1023600b80f8803f11f41ff8dcc802f06241dd82a103120234244801f0316089c03683a3009e04b4246800f002e03040bc80a5036a21ac69482f915fa2b74088806b045e032c10680fa82230d3459a8b1506ae036c0a480e909aa044200bc08d0312089c03681ab0686335c19e842f094a005c0cb8e031a51005e0c4808d044e01b4153800f0542007c027812d091a12741c6801706460c0c0cd8afc802f0cf424480a50366005a0cbc33d001e02ac0d9832e811b06241db82270312065c74b83f9003e06fc0464197803e06fc0cb82a1011b02342944197803e065c26281bf03120edc14e42a1876e062214ec9d507fa046a0cbc01f037e0624113804f091a12740d58c43046614a404683f91d2e046c6888bc90bd60d145c64189988a062207dc31508be003c18a8c2908aa118c1808197014a03ec5a141898312219400f4189803e089c16c8b4e82ab003c26b40cd822e0492046c227009e)) (q (ReplayFast.packedGroup 6 0x3d2c3b08117092a17b429c856d107a0a6c0288229004207bc2728ba108e220f414d84950bda15b42f5842d060a09a41e585a3010e34047428409066a0012028c3d50886067a010c3f30c9a01841d08dd9070a0082027c83d0c92192c433805110920b8414d84711a1617b42f585bd0a7211ac1828053085a013c1bc8c8f0ca607d40f885a30ec203c440481171efa05bc2c983d480a711ac0288849107a0b840ba405190ce225c42f830b107a0bb424a85ed0b7a32fc4dc846a809f31d4216403b822e0fd201cc3bd0da500d61a880128057317c00940258362018c068853e802f11bc0a183a8801712f4641400786f6101408b81691921000e56b805d0016005c57d835b000e2be413380db009a14c45628af100062ad4041802515ea002c00b8afb06b6001c57c826701b601342c38b0100560a2c2ce850d1d363464160894915ed00ae0018ab50106009457a800b002e2bec1ad80db02b603ac78d852315ee143468c4025802e01ac54f800b15f60d6c0038af904ce036c0268003156a00bc012821f04322bf457b8ac515e200ec041858716023c7c160805b05ea146428881450aea016420d4025850e2f342cf40178016036c0018ab50056005c54f8c01004613bc193850d00a5005e01a800b01b6001c57c8003156a005c57b84990a1a00e200bc051004a00d40038af900062ad40058267009a005c53d8a7d009e01e2015c051004a001c57c802b15ea074c0018ab50016099c03d8a9f01162bdc78180548117001c57c8267002e29ec53e807900b63c0c285407b83a63004702822a80f309c412680c706d212c414b84bd05f1015601a800715f2002c13380db009a00fc5d14051800e2be40158af503a6002c0018ab515a20c34093851d0b2e31aa012c02b004900d65788051000e2be400b814702962bcc5778b01006a09d41a8829680a310cc04f402595ea000c55a8afd05762b1405a8083005e169454f400b95e6000c55a800b15fa015457a82bb15fe005c0128b0114de304454f80510b4a0214568402580aa2bfc0738017004a09cc62d800715f22bbc1e68af515e22b8462485470b2e319a02acaff004a039c00b827318b62bbc0038ae115e20154580843302ae10747828c0480ab03bc0038af900062ad41e684f304962a7a027c2c11baa2b12012c00b00d62a7c001854080172bfc0038af9009a000c55a800b15ee00fc13281d9009e01ac54f802515e22b84562802901062bcc5378b010296156468e84d108fe0b1c0b580f31901013e57f800715f2002c57b81d904ca00fc0268003156a005c53d8a7d04e60d8c14b802508662bc4580814b17461644276822d18020f246598a9f086e04f45d48af28057001c57c824b009e2a7a005c01700160b3c0158c3b077a00de16782f8801709f41b18297077630ea003c007153e2b5c03580370015001e56b800715fe036c1218afb00aa001e0038af7061e002a02acad715fe022c046400795ae001c56880d70092025c052824315f6015400b807b028a01e40738af280f7097c01f835f0a61001e04b80a504862bec03d8af50432097c56b82470016015400b8a7b14fa039403c8145018e12c41b2881b05822b1406c8006812f090c57d809715ad02961218afb15ae09e404bcaff0116036c046c35b01d1022e28f808b011a147c045809715fe09ac562409780f62bd410c808d96d62bda045c2c100f62bd400584d90a122e6c57b82cf00b62bfa03dc24500f62a7a005c08d15f62bf40458a9f048a2bd4001800b156902360458243153d022e57e8003156a01ac11f8af50576349c562407b847e01ae57d8003156a2b5c56280d906be008a02dc003156a0b0477b8ac4809f000c55a8ac501b2013c1608c01004613ac1a88581063a303457b8b6107763b4a027c003156a3a6c777850a806f000c55a823f048600dc57a8a9f09de13c4286852500d62b44027805b1b6101ae0018ab5010a33b418e8594809f000c55a804f01ca0c4c1a3805b8582014e74d8ac4809f2bdc0018ab515fe00e606d808d1cd62b1201bc003156a090c6008a9e806b005c0298c1115fe000c55a827515ae1b5406d8ad1061a03a47648126805700ac0ee8e1f041e09f401a8171094e0dc201ac1dd006e33ea015caf500062ad415e8351158a2b5c0018ab515ea00ac6e8400b958a020c56b80d90871000e0058af5006a2bec0018a9f15ae030c56880d700260d4407485270aea00e457e836d043e0a1c1318b0114de2bca01cc017171500d60018a9f01862b4406480131e762bf4562808b06a229ec53e8243049a2be41b38aff061a0b0c13383368017000c54f824b15f600d457b825f15ae004c1a8801700f62bf410e800a806b000c54f80350026005c0ee807b06da39a41db8bf280172b1406c8d15058a002c28f40038026025c57a801700f62bf41a88ac515ae3454291850d00062bdc0ee803900d6013a001c09715ea2b14009835115ae345429084ed0a46143406c801700f62bf416280af0006016a04fcb0102962bc204bc013158a009c1a88ad718123452005c4d90a12082400580ae80f702cc690403980722fcc0ee83f301860edc60e406b85820b0c107827d15fd013e3fb8ad0802f01ac03d8a9f00fe2bec5788017012e2c040278288812f025c579406b80d62bfc03f8afb06b62b5a027c59b09da013a046c2c91589) (q (ReplayFast.packedGroup 6 0x414325400187ae03d400e8d7301f212fc1a8800100923a546548699064a031c08a8d4102ce15bc2b88b790ace16b42a7812b0ca219c4342847f1d5e185c5c0412b8096011c1f784810ba604ac17986730d1e1a32095c047009619bc347830a822b0134023865b0cb2197416f8241049a2aca00ec047009603e474a8699064a0f5c06381150cb6196432e82df003a0ed433081f30275045634c8325008e012c6a0856f0ae216b42a78d39022a19cc33b866f0ce20bcc1da85d2822b011c0258d410ae2153c3478047009635042b8854f1a720452063c0490096189c310861d08fe2e4200ec6590cba012402385d3003a081455880c715a904561e283c30d3903d617b82f1022a03d431b41158092012c07c86350c72186c31981050c960f0431f831f0c7611dc0d18b91173a15c419283f90b82383469841058092011c025868f0a922f240d140f9808e012c308860d0c1e35042b8854f1a721a3c30983c10c3103d6024804b0c4a196c6a6810307861a1a00dc01b01f1033e007864e8187003c40740bf80ee033a054c3ef17b1029e057882e813f003c422408d83e63d1a036c00f01d501ae007883880b3004c02c83c300bd01660078039011a1bdc05486ed00ce017c3798059020601ac17886ef03fe0ef437a406b80be12fc233836b00da1bbc37c81ff00d501b603685bd0bb20ff46b08de705060dcc374408d811a1bcc1e0805f097e02a41c183b501e90236007803900b2019c04681f30dd9016602f83c500b21be2046c395001e00e402f812d19d2115c2de85d90dda0c7c3788ebf044a1ba4141829116921be2044c1b1017d01b6647800f020600e2035c3b90de9017e04485eb169a017c37c86fb08da01ac31586f680d7019c37d806d0dde0b9c05381750de1017e1e080130de6017c37b8089020a17b202fc3e50de602242f58b4d00da1bbc37d806b0d5e017c3788dcb07f235ba035cdbd00d502265e886fa80db01b437b80890de61bec1e086f90dda019c1768d4680db004c3768c5f00d9022600786fb007236f47a586ae80db0c7c378405980da0fdc1e28059010f12cc6be405987ae0fdc03383bd05fa016415286f480b311d402c86ef01121c0202cc08d1abe0ffc1028f4700b20cb459581ef03e60a0c20b8b750e3d01e60468d0c80db019c1e286c1077a1af46a486b503e633ac1de86bc80cf01b418580c300ce01e437e80870e2e01b418583e5093606ac6324067813e1acc03c86fd00ce00e46de871a813f01e437e8067007201b418581150e362f4437585ed0ada027a03cc0790e360456036811a80f301b403c806b17a217dc2bf80870dd6070c6108d6880f3003c6cf803880db01ac03c871b00da025c5e885ed0ada36f435986eb172a009604c802480db021c38b83e708d201e438d849b0e1601b418f870f18be3d2c4e186eb0e1a1acc4d286fc80f30f0c23381150982021c38b80790d661bac033803902ce025c7798f74823f0f0c04b41158dfa0454359815d001e00e437586b30dfa1e9c08180ae822b06c4043871707d6126c6b98012810f04541e18f4b010d046e1e2830a810f1acc0078039012e046c18580870dd5046e1e2811580d6045418583c10e36025c5e88dbd0be61acc0d883f107763a7c2028714822b355c38d411188e6315a07dc3e7046103e624e82ea81e70e2408f40f181ba3b32075c02110e90396234843081a3340408b8e85064a2b9c05b8c250631030e1e08096815f02bc04b40c192aa05743d840af8786004c05783c11e96030c1db83c1061603045a783f9088216fc75940c384f60edc2208b4e8183238c3be815d1e520edc47f40af878226a4185890502ce11a41f98f4b0f620c7c4df849d138625540ae80cd038627642bc83831e4e15b479b40a5835619e204bc8fd012e029204fcebd0aa9025e04b80af129a027c4e7846d1c7e35a42708113025e254c3d440af988a025a04fc3c5012f02bc44d8097139e027c009409788da12442f68097129a019c41388fd03560282057c013015e0c940c58359139e1a6438940af812e25340d58067104e2e2430180a111f9025e009809711f902960078826813f3a5438940978616025c3d4815d038610a42bd83ff0b7227245e883bd139d025e185812d012e273c0078b4f104e100c1fe8e3f1ad205345ca409790e2272c00783bd104e27240b384751a1a0dec2e686050b8e132c18489b6811b0ddc1ff86030c0a181c2de85c509c633ac5388219084d022e281842c810f140c0818c8680f306a405f406b801e00e202cc3ff0b621684213403980b201ac36b80790d961b1c04386d10d9207cc7a38038810f01e436480130d8e38ac25f83b50da6021c365806b0dae1b3472482ff053d021e36386cb00d6079c043838301e9021e369820500d61b5c1ff8417165501ee25f801280f3016423386c900260c7c17884bf06d61b3202cc0590db101ae02c83c50db1016601a86cf1bbe016436640618c8a004a02ecd570859016e007882e80b32d3c2ff832507f238346d5842d07fa001202ac4690701014e19f88c480a30b2435b404f88f6081c7544021907a386c002c0050042013c67f82a28043008441e4005907a0014010c2ed0615001624a85ed0a7215b4404842d107a3d2c3b08117000a2124010822907aa110c19081a51e8a217a010cc2300250016404842d009e) (ReplayFast.packedGroup 6 0x23e1d1801d14f22a5c5358a951506000c137808e812f1124233813c803b0074009408988d23b9200eca83003a2a3c04b846908ce0f1c1d183b1000629e4545814901da097c0678a7701b229aa00ec097150611a42338001003a0f1c53c8a8b0746000c0868ef114ce022c29d824303a2086c2c58a8d152609941b180890415025e14884a5012e029454583b10c2902960008a8f08d212ac10c8a89006607f46a881df04aa29bc5424097951e2a4c05280971515029678d8a89043e000204bc21d000100de2338036811f0384082401d88d2119c00e408b9512092c5334089952a0b24535408792860ff44a0405b880a016a033ca5107fa294a02dc3ff14ad0006007811b00b6019c0098b870001016e02d808700260004242889d00ce1a6467a8001002612fc02d808b0ba206c43d58103023d021e02d811b1051016e044805b023a022c000800f0eaa0f14060830b012e021c0b6880c81130294060809701a20ddc23a830b07fe34345e08d230036180c01e81071dea3aec15981d5011e00b4099405b80020f1402d80a502ca047423a83a306160ffc686801b0c0618142ae856d0a72159c6c78bdd17fa064c0c7819100520214077810901ba004c044830501e2072c28b837b196e03d40ed8ef4811302245cf40a5823a3d2c3be40898362022c0008467097e02240cb8d7280b7016c08e81790efa02bc3c6808b0002062405240af82da02ba0c4c4a3031105e61ff84230746022c000846702f206c404484b1032f105c54c417980f600020b6c37707fe31ec6c284291e921814303816d06be171429d8a710aea3bb208ec11d01a20c2c05781031781047600780d106160ffc23a8e1700c22032045c3f70182025c030811d001e20343ff8755032e0c2c0ae81c30af20fa429c808a823b05e408e4197895e1284331800082f30fdc03081790f1a0fa44a88caf02ce238a0bcc4a1000212bc0bc8663061505e61fb817900020ef43d5817907ee12bc3be8189882a34320bcc4f9020605743d383fd07d224020a1c3ff09f102566f580951ccd04761f9809682370ef400040d1878a0002060c3c30001016e08d800180b6000400780c1012e2f442f6856d0a720474216846d103e13dc71e86530eaa03440a1411d80b60004060809708da36f45e885eb1e961eb43d086a902850006009864500b605e45e885f70afe0c2c0078001101a1ffc6e9840d0ea9000602d80c1012e2f442f68dbd0ada15747a58143000235a45a785cb0712044c1fc811c82f3016c0bc80128003003c04b805b0c461d543d581430f1a11b4000417980ce2f442f58b4d06fe36ac0e4832508e212e2060c395015e0f04185800f00b62f442f58b4d1a1a0edc41440a79a1a027a02dc05b120a05ec0bc806112aa0c2c15287b101821e9c08180a6830f11e40508f5a82f331dc02d81790f620f0404b8103120a39846b58bcb030e27620bcc905001e0a9441741778f0a24d40ae88ec82e31e4c0b5405380a6237a01ccaa30072289455240359e9600d204fcd71171209bc0b2857f0ac6139c0e181c51b1e2dc406d8104806b027c0b78a1b0f8a040c01a896d02e2287c0ae87a7123505c61e2816f14361f14155800f1b7a21120b7c7c507860aac0b7809e806b00d43228a1482df27840e482ed07e627842348013063e283c24e89c3123626944b6416b9e96030a0aac155077a257a061c15512be0ef40b5895d0f1e25946de80c282d7285c0aac15512c60ffc5a7896502d60f0c4ae416b82d625120b6c47507fe0ddc2da85b70d4a0d2c1d4416b82aa01e44b1416982aa258c0b48b6f12bd05a61de8965076e00444ae41559e960f040aa83c512c9055600785f912b90536344890c828b2f8454341438efa003c48280971b7a1ffa085c0f9021504f622584691df1000600084fc827700041364133800207da098c0010aa504ae0008530822b00042684105800233ba07cc001099d03d600084d2819f000427f40c7882e0e9c13a823f1bc5018e77082aa80bf0d8c009404d87861cda025c3bd10a1012642a87cf1b7a28ba023c609026d00e6551813102662b9200ec3b1078d006e23c8be6800b004c00286450e11001639d805f001e00e400286c300361d3c1e08259179635ac73080b7022636b43a6401b8d86003c01c815d03861e9c2bb8259169a34340654005801e0a9401c4001800231747a5801b019e152c026801d0002011c0258049002634e4347800f1a66001414881ac809301242b680f8803715b40078105008e00742a5804b0d1e15b41e0801a809b01340008063018e0002026c001009a031e5e880f50bd901360008d37018e00040268bd10bda15b400d404d8002013421e8443092217b42b683c10096067c330404d809a012c1ea40f5801e15b407a41058c3603e66a08620803b018400e40f5885a350433240cf8ada003c6a1863e818f0004026804b18662f4200ec0c70bda15b400e40c797a20002031cd37186d0076007801c8093003c30d401d8c6a350432b401b8092012c0d186688003006c2a48bc90002012402581a30cd9006e0008f4b0c62018433d804700961a3c35583c10d4234e406740018026119c25f800110e22d6c026804700961274536806314ca006c5344001897e0134023804b000229b45e98a651502090c5f683708003018400780f5000218d430d8633198a)))) (q (q (ReplayFast.packedGroup 6 0xc6428b829901ea178c1be823714b1029e19a833300f226441a884770d3e15e430181c5038612dc0a5812a80f3381c0e08645132100d618289370aba2f740938517010a2f5401485130a3e141406b8bfa801300d44b883c5001100d60048001004a25ac1de8079006900961e180098002003c4088973004a25ac1e08f4b12e21e440b58009063e012447382a902ea25ba012c973014e17b42b6855d001e20446de80250f21029e000897300122e32012c02511cd007600e8392814300744e1409f803a106204cc01d1be1025e00e8c5881270074174408f803a2d6a046c01d1981022e00e809280b300741b3401786f6062c63983fb1ea203bc00b811902bd013602c8011009a004c00e800d03560fcc4e1814108b6114422c845d00920564158831f1d3a0dcc5438f01185a0f441d981ec80b3016402480111e96013418f8bd10be6138c04588b10ed2004c13d81690eee0edc456408b80220164024831f17a217ac5a685ed0ada1574007801319b635c45c483f9064a3acc6258113047e09141b88b47181602645c0880080b300441c1859919e501361e0801180220184000800f001a01340b582ed1a022e8419283f9063e3834024404d809a18f43fa883705da364c6368d01174217b42f585f7064a036c137856d169a15fc0e1814b02562f5c1948843009219047538806809b0074026800d00b20b6c176801311561ee4486808b0af239bc6e98c6913fd022e2ae856d0142284c5a384a9025e3b0c1b74059971a17b42f585f70aba15942bf8a131b0605f40b181c5038611cc0888a75032603640a48db517423404137812a809b003424d83c9025a0fac0d8804d171a17b42f585f70ada2d342b2813f02262ff443e865f013e029c53a8d01021204c2026c01d05da004c4868419006e27fa025c31f009301840248001009601644bc83c512fa01344b38155078602344bb404d8002012c02483c512fa0f5c4ba828500b225e40aa804d078625da026c00103e61c72025c00f009a012c057884e8097003c02680490096013402483c50182215203dc3fd08590136047807b01a2012404b80cf009a004c17b8ca90116032c1418f49034d01ee03d804881a30124067804d01a201ec009808b82ca0d4417b869901160c946c78ce119ca2dec1e78d1509aa3bc2068c049012e033c23c8165031601340e0837700f6034400982f719521a640458283064a2e045b98c81056a27b2068c743093d033e024804d019e3a5400940cf809a004c0248ca90d320f141de8283064a230c5b988c0812f004c04b804d009212fc17b808b1702026405a4097815e025a065c08b1b21025e04b88be818301e40004059877a0122026cf4b0d72012402c804d02061e9c0ae83c50e7101360268048815f0f0c0244097802601241e180491d2a1cda047c3c50093023c5e880490bd62d3400987ed173101267a58048804b00945ee4049811e02bc02480c1012e032c6ab87cc8197023c0308dbd12ee31bc5164097819602bc024808f17a217b42ae80c117aa24846f7808f17a217b42ae80c117aa05ec024878102ba025a065c08f009202bc0308bd10bd62d342f6853908da032c1db80cf0c561f32067c15d025e25ec6f089788197023c7948def076e28ca060c049011e0184057800f102610b463787588093012400788548093023c057817b009228e41db8765146902be047800f015e0304024800f0182215415289228183023c06780cb1b7a0f2406081011e9618a43c08bd10bd62d342f6856d1d5635a45cc8b4f01be053c13785848197034400780cb011d0346030800f1026023c5e885f70afe374c3ac40cf815e003c427806112ee0f24047891f006f00dc6b440c1811e02bc06040cb881a200a060ce3f1b3e247a057c061015e25f4030808f076e25e4000816b05da358a057c08f1e96003c05788550f9e00044f682ed134a248a057c08f1e960edc5e885eb0bee2d342bf8dd31a1a1f2a04bc06110262f54474408f812e28f404783c11461023e4928097147a004c261808f0fa2003c42b810317aa156c6d580a9014b2d3473b408f924a0a940474097812e28c40528f4b07e628ec1fe87d10846249405783b719762a1a057c01d07fa004c4e1897f019a10fc70b40a5803a126c04b8a311e961f441f98013138625fc0ae842907fe032a04bc925012e15b405287d1001e388c42b40a584b6023a04bcf4b003a249430185d90fa2003c42b810302ce025c6578bd51476158424d83e90b6a018c1cc84271bce10f44bf84b506aa270c515409790ae1f440898ccb1249023e007885680c70fe41ff80628117156c5a689ab171102260f9800080bf0c7c0b5403788da2d3c5ca8e3f09c2100c014812f0a5500760008037003a2a5c541814b00be2a3c0448a8b0436025c2118a791766022a044c05f151e01fc541801d152e000401b8467011209c45448a790006023c7698b6b041e0b741d18a8d039e3bc413485330b2208ac1828a83006e0b6c252836f020a03541a7408f950629e401b82db003a11a42258449089e12b423384ab089a0c4416981cd150a039c62d83dd027e29fc006812f0fc207cc3e0405f800200dc10e821f151602245444037952600dc047801d094a12ac04b805f0875025e00e8096806f023c2558037185a0c3c1b18250811f11a4233808f078e007425280a90025) (ReplayFast.packedGroup 6 0xe0c24d81070182300c34581c701ee0152080c107196101560808054817711d403d40a1870602dc08380bb182e312c08983f919f2048c5ce80c11c4900ee05e80eb006e00ec065815d063e046c214403b806e005c1f4803b0142004a08fc089001104765558b13026a2baa01dc0370936005e00b803a823703ac1fc801707fe03bc08cc1071e31012608380488003080c000411184360002087c2050001012618c804882130c6c0244107846e012205dc0bb0091041619c804882030a9c02440fd893a012205fc3e9017d039e0898c168077032401580e701d600ec0778de108ea14e47ad40f980f6002201dc3b700760022023c10309f20fe47708113026e011c205854c8173171c302862a81532dfc68840a782ce059402f4097877603ba042c01f00f70edc077402b815202140158049002601ec24e80b9014e0f0404b8009035e10b40818bd51796156c05b8dab169a3a0c1dd82348173018405c815d038615dc5a68d0d01de003c21687a7020603d61db800881530484152807a80570c7c0544009801200aa031c00900c5021e004808680a70024029400580120012078c0090d8503be00482aa81cf002472d40e580123862070c009056d037e0048f4081bb002431740db8012212a068c00911e5033e004899c8197002440e40c98012202a061c0090ff502f6004883e817300244cd40a98012282a053c00914c5028e0048890813b0024459409b80121f0204cc0090fd10236004879e810b00243f3407b80122502033c0090f150196004894280bf0024441405d8012245202dc0090ef1013600488e0809700243e3403780121d8a012c0091419008600487e907fa1f9a00bc07b01d5003602d806680133d2c00980370096005c192800d00120f0405e4017801200341c18e7b0e69003601b8009002e01340064017806e00240268bd10bd62d34236803700120f0418f8049002e008401287890c561e1a012cbd10bd62d342f68539004a19ac49f83f3076e24ec0328de108aa117c23182af022634ec1c380e4804b2f442f984e30eee05746f783b7127100865e885eb169a11b4477862b11e1005e01b831f00922f442f685f70afe17ac5a6856d0aba11b400483c100422f545ee8085056a0ae41db8ea300020fcc1ba8d3b074207e4046802500be01743cd80170f31017e4ca837b13310176154821713250136263831f009212741404037801200dc0b5827b00120edc00483c1009900de00483c1006e00241db804d83da2d3a01bc0090782008402f83c909360f9c1c18eff1a76026c5c685f30bd6138c2d5804d00020edc66d805d0526026434582370092027401b890f07fe0a7c6f387b2813b281414f89e2813700241e0800100120f9c1c18d3b1dfe126c173804d17a217cc27183b719b60a4c02e80990f6605bc3bb89e280bb00241db8bd10be6138c0108387022635a4487877f0eee244a004c0090025004626180a88013003c030800917a217b42ae805f12ba15b42fb857f004217ac5a680850299002600880130c8a0084009805d013a026c5e885ed0aba017c24680a30002029c3cb88ed17aa03f405c800906fe00c41e340b988da017c33a82ed17a217cc2c685eb03160a6c75180b90006043c29980f903ae080411140b997a217ac2d5805f042e0bcc3f6898e814f028c0098001014e017c5e882ed0bd616ac18f8049031a246468f805f02ee36ac1dd832505e624c2053c02100262f442f6855d0bee15fc2f58b4d0ada0212051c05f0042004c5e885f70afe17ac5a685ed0ada157400786f3010a124a02ecbd10bda169c065831f00921274010855d0302111415f81ef0886060c5ee85f309c6004c02f878500ba24d432280a311da24cc1568b4880bb0a4404b8733198a36ac439800101920c3c1c740218026003c053802100ba003c053802101723d2c067875704f6030c0ae8f29076e01aa067c04b002602e400780a70042033c1928dcf085a0e0c73d80b90026029c72780cf801e008405e842d1a8e032e1768000817b359465683e7070609ec69d823b1bb20edc026829305ca0a8c31684550be2067205cc05f04ae003c0538021017a2dbc431831f0172012205ec00f00ba0082027c333009d023664480bd186a0232060cf11009102160428bd480bf3d2c02f40ab862a012202fc061001e017c05580a717a236f42fb80210afe374a057c40f1779017e00780ab00be01240578bd10bda14e405380210ffa2dbc2818819085a02e62cc8e96815f36f4055c0af02e202bc00787530ef62f442f6855d17ba17ac0b580ab057205d2057c00f014e2f442f685eb0ada2d34057875100422d3c5cc846d16de18ac1fc875d085a3a5c1c48049174a0c1c73a40af88da13845e885eb169a2e64053801306a22f442f6855d0ada17ac5a685f70afe367c042878902b6187c5a781c50802036c0954085972a35a475585cb1732070c0428c7109520c9428d836f0a8a137416d8c491a8e334a055c77b0ea61e6c0b5846d0d51029e43b801280f30074055403585be0002015c5d7001e21a449b82a50fc2003c43481670056296406684cb14b60eec155402b80562874703893708ee01e44c8800f10d2059c05384b90c06182c2b6857f034200d40e240a7801e21a40b38477060a1a7c1928335014e15742b6818102fe067c0d08085005203bc05b80b9062e)) (q (ReplayFast.packedGroup 6 0x121c002403190e20012016c277000900ae1eb80048053320c002402785ee0012012c4bf0009008e24280048043120c002401f80c205aa00ec061036d002e1f48100800300141e280050016000456580b3157a020c575802915b6036400e8b2d000603b401e82f5162605241de872f164e31e461d821316662a740e78114803b0014000800b05ea2dac5938aeb000603b40048b1315962b6c06c813b16663bf458e40199e7e034c0198d2f1e0e12bc00c400b800a0ef4030801f00062bac011818b0016007410a400b800a007c5df80011bfa002c253804300820f0c0108bf3004a2c94599800d01e60f6a011c005003e00041e28043008200840128b33004e387c59283c300460032013c0050042009459981511a2614dc287802700ea01c4076803d177e2cb400083c31bfa2fcc2538b2503a600b4006810b105602041c84027842a3c7416080d501622b2a012c27f083d008e0008bbf0046341c1094023800a1d7c6fe4021800a2efc000806f00e601dc10a821106920f0c6fe81e9164a129c415841716660036006808903d9007e5988b2702222c94589801f048a000c5758b2d00422c740ab815316662c2419883a50e8100860308021031609945988b13000605245658b1d058a31f40de80e315a500860308b13000605241a58535163a126406a81ba803f00141e28aab16262bac001814901da3b5c6898cdd1666007c0ab8b1c803f01840c5841f003b061458e4001800a00045988009003a2c9c0888b25005e348455583c50d222c4c0018aeb086a2cca00ec00500120004007802f091e320c25483e318150006009835115b6000455e8acb01b2008c0178aaa800300140078a910036125c00083c3077a2efc129825107d200746fa4001801e2a44593803f00362c940178aab15b62b2c575811d1626009c00180d90292043400085d4803736ec6bb8005092e0e7c045401787860012008cb1902222c7a004c3bd0009001e1e2800580261914002800f1e9600ec7a5801707d2006c00281670012001c04d831f020e01546018c4b0096044c1fc847705f5001e00b8009070600141f4801b0022001c010816b063e0edc083801f038e300c6bc8d1b015500860ae8dd3085215e4031856d1d7900267a58009004a040c04d80050036059c00b8011063e0084077801f1d7602dc15e872080433d2c04d831f0026005c00d80210916025a012c0090036059c00b8bd518c6156c2ae80ef179215e41c48025063e041c75e8c16804b3d2c008816b1ba6026a00bcf4b0056003c00d8005004a005c018801b1ef603d2018c1670056045c07780df06f63242012c02b001e006c008809b006e059c01280ef06f611d468686030aba178c15a8bdc804b004400d809b001e00dc0b380250042004a012c3b70096002414d847706f202e2010c007006203c200dc00f00ba03440028011000e03247a580670036021c01083b709f20022010c02b01a2062c077837b0eee17642ed831f0a7217146f08d8d14e203fc663401b80ce0324068801b00ae008407783ff09f200241c1815d0eee176418f854b020e039c09c402187d2034403380210191006e03380d10192006c1f48021876e011c004401b87d203bc1ff84f900120e0c07d8cb1063e041a008c00500da00140128065002200ac0b383e90036067c0d08113016e0c7c0838c0f003d006e03282a5002200ac0b3817b0ade2de45ea831f01ca008405d80088023059c0bd82a501323984573811701ca15c400485c11bc201ea003c011000a029c02f8007004a05ac04e801306a2006c0d8809f006a044c2fe8187005500d60cf8d6b0ade15b401485670af2399c6e881c48037021404d4007800a017c00880a7014a006c026809908f20c7c010802b000e02a407c402182f6025c1f4810700d2007c05b80a117960394004401f820e0fa4024810908be071a00dc0050022029c02f80a50036016c066831f00a5006e053808d08f20c7c00f803502ba056c0e280dd009e03bc04b802b0042025409284e9015e006a027c321063e11e468683ff0c06181400d855d0ace16b428a8b811cce04ac15c804f1769023606780a3011a11e4066802b07d20c7c04b810701de0ffc650801b001202dc1c181c70091029602f82a50021027e23c81b1025a2f742ad8b4d0aca2f240c38d0d10a5017e008800500ca034402f80851e96019a00fca29003e367401580ef07f20462042cd7502ba02140044011801e004204bc3e9020e0e2478c83e107f2044c17d403588f215e42bb856d169a2f3c5c4862b016e0c940604011800a03ac06580bd01860c7c7a5811b02e600da002c013001e001405e801101360a9402e4011800a003c05e83c100120384081839d00b900160078005063e36ac192810501b60a6c23b8035097218142d682cb021e025a002c0050022156a002c0f7014a0f04004816706a2108c5ee8bd50206001406b831f01fa027c305811f087a3a046d540d782ce15fc2b981c503863aac0cf80d7028e05842ab80e8823f0ad41bf848b088d0296070811f00ce0f04004810302fe110c1cd85bb002336ac052801081ef003c06580d102d6038400983c100120c7c07e809f138a0232070c00f01ee017405e82a501360f04004810307de2f546b585610ab6044c07085b5169a150a08fc09f063e03f207bc3c1023d0306024802a80ab) (q (ReplayFast.packedGroup 4 0x4c00b8009000a065400e800b0006004c0048001004e005c0178f4b0046003c0ca801b176e00e403c80170012006400680148017007c18f8f4b017e002400584610021007e0098017001200ac007801f004220dc41e806b10620ffc1bb810f14e217142ed8de71e961d5a010c021002600940048031082e07b454c808e8043004c00f80170012000401387250e521c8c0a186b4803b00d45dc401b8006008c5a8809303290066001818b15922ae455480ad15b10056001818b159a2afc56f80ad155d004600180230331000e0018012800b0004013802f001e2fc46bb80188007000c0008027005e003c5f88d21006e006c00b8018800700740008027005e00ac007800306c601fc0488045036200545ae802b0002009c5638aa71642014458c40038002009c017800f1e1e0242000c033003a00b40008009000e000c015801116c60012008c0030052129c003802d000200ac004803b04e22efc03e400580420b5416b82d0800700b400080091da600440018bf1162d000e016800100fe001c01e82d7000a114c22880091da6004400b8003162e08fc1248f07038e2c6c02c80c7016a3d2c062812915822c8c7568a11160900f6009802506dd00b6141802d002500ce01980128077004458b403780c2051201ac0610ad100165c380048067) (ReplayFast.packedGroup 0 0x70006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20476 : (runProg 6 (evenMask 217) (s20476,get4 s20476 0) p20476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h8 h12 h28 h30 h31 h46 h63 h64 h68 h75 h78 h80 h84 h88 h93 h100 h102 h106 h116 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u84 (R u68 Z1006 68) 84) 116)
  have u82 := (R u116 (R u84 (R u68 Z1012 68) 84) 116)
  have u92 := (R u116 (R u84 (R u68 Z1016 68) 84) 116)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s20476 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5330 u93 93) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1767,(R Z5777 u106 106),Z1767,Z1767⟩,(R u63 Z2833 63),Z3881⟩,⟨⟨Z387,(R Z5428 u93 93),Z387,Z387⟩,⟨(R u71 Z2023 71),Z6472,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3046 121),(R Z4505 u100 100)⟩,⟨⟨Z873,(R (R Z5528 u93 93) u100 100),Z873,Z873⟩,⟨(R Z2293 u100 100),(R (R (R Z7596 u28 28) u83 83) u92 92),(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3390,(R Z4829 u12 12)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5632,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u121 Z2535 121),Z3620,(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5354 u100 100),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1839 u52 52),Z5809,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R Z2877 u127 127),(R Z4199 u93 93)⟩,⟨⟨(R u78 Z467 78),(R Z5451 u100 100),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u57 Z2097 57),(R Z6965 u83 83),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3197 126),Z4687⟩,⟨⟨Z1062,(R Z5562 u93 93),Z1062,Z1062⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R (R Z7738 u28 28) u31 31) u92 92),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3470,(R (R Z4861 u12 12) u106 106)⟩,⟨⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z5664 u100 100) u106 106),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,(R Z2611 u82 82),Z3696,(R (R Z5248 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z5383,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨(R u102 Z1953 102),Z5840,(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u57 Z2945 57),Z4295⟩,⟨⟨(R Z651 u93 93),Z5483,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z2189,(R (R Z7179 u31 31) u75 75),Z2189,Z2189⟩,(R u126 Z3303 126),(R Z4781 u12 12)⟩,⟨⟨(R Z1127 u82 82),(R Z5582 u93 93),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2438,(R Z7793 u31 31),Z2438,Z2438⟩,Z3521,(R Z4887 u12 12)⟩,⟨⟨Z1606,(R Z5687 u100 100),Z1606,Z1606⟩,(R u116 (R u84 Z2705 84) 116),Z3780,(R Z5275 u106 106)⟩⟩,⟨⟨⟨(R u102 (R u78 Z291 78) 102),Z5401,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u7 Z1986 7),Z5866,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2962 121),(R Z4399 u93 93)⟩,⟨⟨(R u7 Z723 7),Z5506,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2245,(R (R (R (R Z7491 u28 28) u82 82) u83 83) u92 92),Z2245,Z2245⟩,Z3333,(R Z4804 u12 12)⟩,⟨⟨(R (R Z1205 u8 8) u20 20),(R Z5613 u106 106),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,Z2472,Z3568,Z5205⟩,⟨⟨(R u65 Z1694 65),(R Z5756 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2770,Z3833,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5337 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1787,(R Z5783 u106 106),Z1787,Z1787⟩,(R u63 Z2840 63),Z3885⟩,⟨⟨(R u1 Z396 1),Z5436,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z2053 u8 8) u38 38),(R (R Z6538 u28 28) u92 92),(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,(R u121 Z3059 121),(R Z4571 u106 106)⟩,⟨⟨Z935,(R (R Z5543 u93 93) u106 106),Z935,Z935⟩,⟨(R u46 Z2300 46),(R (R Z7647 u28 28) u92 92),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3422,(R Z4836 u12 12)⟩,⟨⟨(R (R Z1340 u82 82) u92 92),Z5636,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,(R u121 Z2544 121),Z3647,(R Z5232 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5358 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1871,Z5820,Z1871,Z1871⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4221⟩,⟨⟨(R u78 Z483 78),(R Z5466 u106 106),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 Z2123 121),(R (R Z6993 u28 28) u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3203 126),Z4711⟩,⟨⟨(R Z1074 u93 93),(R Z5567 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u63 Z2404 63),(R (R Z7750 u28 28) u92 92),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3488,(R (R Z4865 u12 12) u106 106)⟩,⟨⟨(R u126 Z1541 126),(R (R Z5670 u100 100) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2635 u52 52),Z3713,(R Z5252 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5387,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u102 Z1962 102),Z5845,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u121 Z2949 121),Z4301⟩,⟨⟨(R u78 Z695 78),Z5489,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z2207,(R (R (R Z7249 u28 28) u75 75) u92 92),Z2207,Z2207⟩,(R Z3315 u127 127),(R (R Z4789 u12 12) u106 106)⟩,⟨⟨(R u7 Z1135 7),(R Z5590 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2450 u127 127),Z3527,(R Z4895 u12 12)⟩,⟨⟨(R (R Z1656 u80 80) u88 88),(R Z5693 u100 100),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2719,Z3789,Z5285⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5406,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1993 7),Z6080,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4411 u93 93)⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u14 14),(R Z5513 u93 93),(R (R (R Z780 u8 8) u12 12) u14 14),(R (R (R Z780 u8 8) u12 12) u14 14)⟩,⟨Z2253,(R (R (R Z7523 u28 28) u82 82) u92 92),Z2253,Z2253⟩,Z3341,(R (R Z4813 u12 12) u93 93)⟩,⟨⟨(R u57 Z1248 57),Z5618,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2497,Z3579,(R Z5212 u106 106)⟩,⟨⟨(R u65 Z1701 65),(R Z5763 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 (R u102 Z2806 102) 126),Z3854,Z5310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5343,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1814 u67 67) u100 100),Z5794,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,Z2855,(R Z3999 u12 12)⟩,⟨⟨(R u65 Z418 65),Z5441,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u102 Z2070 102),(R (R Z6552 u28 28) u92 92),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4637⟩,⟨⟨(R Z942 u20 20),(R (R Z5547 u93 93) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2334,(R (R (R (R Z7688 u28 28) u31 31) u88 88) u92 92),Z2334,Z2334⟩,Z3430,(R (R Z4842 u12 12) u100 100)⟩,⟨⟨(R (R Z1364 u28 28) u31 31),Z5641,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R u121 Z2551 121),Z3663,Z5238⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5373 u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u102 Z1900 102),Z5826,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u116 Z2909 116),Z4247⟩,⟨⟨(R Z518 u12 12),(R Z5470 u106 106),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u46 Z2137 46),Z7018,(R u46 Z2137 46),(R u46 Z2137 46)⟩,(R u126 (R Z3210 u110 110) 126),(R Z4771 u12 12)⟩,⟨⟨Z1079,(R Z5572 u93 93),Z1079,Z1079⟩,⟨(R u63 Z2417 63),(R (R Z7759 u28 28) u92 92),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3498,(R Z4872 u12 12)⟩,⟨⟨(R u126 (R u78 Z1546 78) 126),(R Z5676 u100 100),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R u116 Z2645 116),Z3742,(R Z5256 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5392,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5853,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u121 Z2954 121),(R Z4331 u106 106)⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5495,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z2237 u75 75),(R (R (R Z7322 u28 28) u83 83) u92 92),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3320,(R Z4793 u12 12)⟩,⟨⟨(R u7 Z1148 7),(R Z5594 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2454,Z3534,(R Z5194 u93 93)⟩,⟨⟨(R u1 Z1663 1),(R Z5698 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2741 u54 54) u61 61),Z3806,Z5290⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5412,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z2010 71),Z6268,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3021 57),(R Z4431 u106 106)⟩,⟨⟨(R u1 Z819 1),(R Z5518 u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z2274,(R (R (R (R Z7578 u28 28) u83 83) u88 88) u92 92),Z2274,Z2274⟩,Z3376,(R (R Z4818 u12 12) u93 93)⟩,⟨⟨(R u121 Z1265 121),Z5622,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2504 u80 80) u110 110),Z3594,Z5216⟩,⟨⟨Z1720,(R Z5768 u106 106),Z1720,Z1720⟩,(R u126 Z2813 126),Z3861,Z5319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5347,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1819,Z5800,Z1819,Z1819⟩,(R Z2873 u127 127),(R Z4039 u12 12)⟩,⟨⟨Z440,(R Z5447 u100 100),Z440,Z440⟩,⟨Z2083,(R (R Z6568 u28 28) u92 92),Z2083,Z2083⟩,(R Z3120 u92 92),Z4655⟩,⟨⟨Z1038,(R Z5553 u93 93),Z1038,Z1038⟩,⟨(R Z2345 u110 110),(R (R (R Z7734 u28 28) u31 31) u92 92),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3446,(R (R Z4846 u12 12) u100 100)⟩,⟨⟨(R (R (R Z1391 u75 75) u83 83) u92 92),Z5647,(R (R (R Z1391 u75 75) u83 83) u92 92),(R (R (R Z1391 u75 75) u83 83) u92 92)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3689,Z5242⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5377 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1911,Z5832,Z1911,Z1911⟩,(R u116 Z2921 116),Z4279⟩,⟨⟨(R Z621 u14 14),Z5478,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u46 Z2149 46),(R (R Z7129 u28 28) u92 92),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z4776 u12 12)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5577 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2428,(R Z7775 u31 31),Z2428,Z2428⟩,Z3505,(R Z4880 u12 12)⟩,⟨⟨(R (R Z1602 u93 93) u127 127),(R Z5682 u100 100),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u116 Z2697 116),Z3763,(R Z5271 u106 106)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),Z5397,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5858,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u121 Z2958 121),(R (R Z4375 u93 93) u100 100)⟩,⟨⟨(R u7 Z710 7),Z5500,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z2241 u75 75),(R (R (R Z7445 u28 28) u80 80) u92 92),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3324,(R Z4797 u12 12)⟩,⟨⟨Z1184,(R Z5609 u106 106),Z1184,Z1184⟩,Z2461,Z3550,Z5200⟩,⟨⟨(R u1 Z1672 1),(R Z5703 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2761,Z3827,Z5295⟩⟩,⟨⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5421 u93 93) u106 106),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z2018 71),(R (R (R Z6362 u28 28) u82 82) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 (R u57 Z3031 57) 63),Z4451⟩,⟨⟨(R u65 Z856 65),(R (R Z5524 u93 93) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2289 u100 100) u106 106),(R (R (R Z7591 u28 28) u83 83) u92 92),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,Z3384,(R (R Z4823 u12 12) u93 93)⟩,⟨⟨(R u121 Z1277 121),Z5627,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u57 Z2512 57),Z3615,Z5220⟩,⟨⟨(R u102 Z1744 102),(R Z5772 u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2825,Z3866,Z5324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5332 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1771,(R Z5779 u106 106),Z1771,Z1771⟩,(R u63 Z2834 63),Z3882⟩,⟨⟨(R u1 Z389 1),(R Z5429 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z2030,(R (R (R Z6494 u28 28) u88 88) u92 92),Z2030,Z2030⟩,(R u121 Z3047 121),(R Z4507 u100 100)⟩,⟨⟨Z882,(R (R Z5529 u93 93) u100 100),Z882,Z882⟩,⟨(R (R Z2294 u100 100) u106 106),(R (R (R Z7633 u28 28) u88 88) u92 92),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,Z3413,(R Z4832 u12 12)⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5633,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u121 Z2538 121),Z3632,(R Z5228 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5355 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1842 u4 4) u52 52),Z5817,(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,Z2878,(R Z4205 u100 100)⟩,⟨⟨(R u78 Z472 78),(R Z5452 u100 100),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z2099 57),(R (R Z6972 u28 28) u92 92),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3199 126),Z4695⟩,⟨⟨(R Z1070 u93 93),(R Z5563 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u46 (R (R Z2370 u14 14) u38 38) 46),(R (R (R Z7740 u28 28) u31 31) u92 92),(R u46 (R (R Z2370 u14 14) u38 38) 46),(R u46 (R (R Z2370 u14 14) u38 38) 46)⟩,Z3471,(R (R Z4862 u12 12) u106 106)⟩,⟨⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z5665 u100 100) u106 106),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,Z2613,Z3697,(R Z5249 u100 100)⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z5384,(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨(R u102 Z1954 102),Z5841,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u57 Z2946 57),Z4297⟩,⟨⟨(R u78 Z683 78),Z5485,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z2196,(R (R (R Z7193 u31 31) u75 75) u80 80),Z2196,Z2196⟩,(R u126 Z3304 126),(R Z4782 u12 12)⟩,⟨⟨(R (R Z1128 u82 82) u88 88),(R Z5584 u93 93),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2440,Z7822,Z2440,Z2440⟩,Z3522,(R Z4890 u12 12)⟩,⟨⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5689 u100 100),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,(R u116 (R u84 Z2707 84) 116),Z3783,Z5278⟩⟩,⟨⟨⟨(R u102 (R u78 Z293 78) 102),Z5403,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u7 Z1987 7),Z5869,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2963 121),(R Z4403 u93 93)⟩,⟨⟨(R u71 Z745 71),(R (R Z5509 u93 93) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2247,(R (R (R Z7502 u28 28) u82 82) u92 92),Z2247,Z2247⟩,Z3335,(R Z4807 u12 12)⟩,⟨⟨Z1235,(R Z5614 u106 106),Z1235,Z1235⟩,Z2485,Z3570,Z5206⟩,⟨⟨(R u65 Z1695 65),(R Z5758 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2771,Z3835,Z5303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5338 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1791,(R Z5784 u106 106),Z1791,Z1791⟩,(R u63 Z2842 63),Z3886⟩,⟨⟨(R u1 Z398 1),Z5437,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z2054 u8 8) u38 38),(R (R Z6542 u28 28) u92 92),(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,(R u121 Z3060 121),(R Z4579 u106 106)⟩,⟨⟨(R Z938 u20 20),(R (R Z5544 u93 93) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u46 Z2302 46),(R (R Z7651 u28 28) u92 92),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3424,(R (R (R Z4839 u12 12) u100 100) u106 106)⟩,⟨⟨Z1341,Z5638,Z1341,Z1341⟩,(R u121 Z2547 121),Z3651,(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5359 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1893 u38 38),Z5821,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R Z2902 u54 54) u64 64),Z4235⟩,⟨⟨(R Z490 u106 106),(R Z5467 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z2125 121),(R (R Z6996 u28 28) u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3204 126),Z4723⟩,⟨⟨(R Z1075 u93 93),(R Z5568 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u63 Z2407 63),(R (R Z7753 u28 28) u92 92),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3491,(R (R Z4866 u12 12) u106 106)⟩,⟨⟨(R u126 (R u78 Z1542 78) 126),(R Z5673 u100 100),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R Z2637 u52 52),Z3716,(R Z5253 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5388,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u102 Z1963 102),Z5847,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u121 Z2951 121),Z4303⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z5490,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z2210,(R (R (R Z7252 u28 28) u75 75) u92 92),Z2210,Z2210⟩,Z3317,(R Z4790 u12 12)⟩,⟨⟨(R u7 Z1139 7),(R Z5591 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2451 u127 127),Z3528,(R Z4898 u12 12)⟩,⟨⟨(R (R (R Z1657 u80 80) u88 88) u92 92),(R Z5694 u100 100),(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,Z2731,Z3801,Z5287⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5408,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1995 7),(R (R (R Z6194 u28 28) u75 75) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4412 u93 93)⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R Z5514 u93 93),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨Z2254,(R (R (R Z7526 u28 28) u82 82) u92 92),Z2254,Z2254⟩,Z3372,(R (R (R Z4814 u12 12) u93 93) u100 100)⟩,⟨⟨(R u57 Z1250 57),Z5619,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R Z2501 u110 110),Z3589,Z5213⟩,⟨⟨(R u65 Z1703 65),(R Z5764 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2807 126),Z3858,Z5314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5344,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5796,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2863,(R Z4027 u12 12)⟩,⟨⟨(R u65 Z421 65),(R (R Z5444 u100 100) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u102 Z2071 102),(R (R Z6554 u28 28) u92 92),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4639⟩,⟨⟨Z1023,(R (R Z5548 u93 93) u106 106),Z1023,Z1023⟩,⟨Z2336,(R (R (R Z7692 u28 28) u88 88) u92 92),Z2336,Z2336⟩,Z3441,(R (R Z4843 u12 12) u100 100)⟩,⟨⟨(R Z1365 u28 28),Z5643,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2556,Z3665,Z5239⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5374 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u102 Z1902 102),Z5828,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u116 Z2910 116),(R Z4259 u93 93)⟩,⟨⟨(R u68 Z587 68),(R Z5471 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u46 Z2141 46),Z7023,(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u63 Z3228 63),(R (R Z4772 u12 12) u100 100)⟩,⟨⟨Z1082,(R Z5573 u93 93),Z1082,Z1082⟩,⟨(R u63 Z2418 63),(R (R Z7762 u28 28) u92 92),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3500,(R Z4873 u12 12)⟩,⟨⟨Z1584,(R Z5677 u100 100),Z1584,Z1584⟩,(R Z2665 u83 83),Z3752,(R Z5268 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5393,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5854,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u121 Z2955 121),Z4357⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z5496,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R Z2238 u75 75),(R (R Z7357 u28 28) u92 92),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3321,(R Z4794 u12 12)⟩,⟨⟨(R u71 Z1169 71),(R Z5595 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u46 Z2455 46),Z3545,Z5195⟩,⟨⟨(R u1 Z1666 1),(R Z5699 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2743 u54 54) u61 61),Z3809,Z5292⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5413,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z2012 71),Z6272,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3022 57),Z4435⟩,⟨⟨(R u1 Z821 1),(R Z5519 u93 93),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z2275,(R (R (R (R Z7588 u28 28) u31 31) u83 83) u92 92),Z2275,Z2275⟩,Z3378,(R (R Z4820 u12 12) u93 93)⟩,⟨⟨(R u121 Z1270 121),Z5623,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2506 u80 80) u110 110),Z3596,Z5217⟩,⟨⟨Z1726,(R Z5769 u106 106),Z1726,Z1726⟩,(R u126 (R u102 Z2815 102) 126),Z3862,Z5320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5348,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1820,Z5802,Z1820,Z1820⟩,Z2874,Z4191⟩,⟨⟨Z450,(R Z5448 u100 100),Z450,Z450⟩,⟨(R u57 Z2086 57),(R Z6572 u31 31),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 (R u121 Z3155 121) 126),Z4675⟩,⟨⟨Z1044,(R Z5554 u93 93),Z1044,Z1044⟩,⟨(R Z2346 u110 110),(R (R (R Z7735 u28 28) u31 31) u92 92),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3447,(R (R Z4847 u12 12) u100 100)⟩,⟨⟨(R (R (R Z1392 u75 75) u83 83) u92 92),Z5648,(R (R (R Z1392 u75 75) u83 83) u92 92),(R (R (R Z1392 u75 75) u83 83) u92 92)⟩,(R (R Z2585 u54 54) u58 58),Z3690,Z5243⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5378 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1914,Z5833,Z1914,Z1914⟩,(R Z2928 u88 88),Z4283⟩,⟨⟨(R u78 Z629 78),Z5479,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z2151,(R (R Z7130 u28 28) u92 92),Z2151,Z2151⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z4777 u12 12)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5578 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2429,(R Z7783 u31 31),Z2429,Z2429⟩,Z3506,(R Z4881 u12 12)⟩,⟨⟨(R (R Z1603 u93 93) u127 127),(R Z5683 u100 100),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u116 (R u84 Z2699 84) 116),Z3775,(R Z5272 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z5398,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1977,Z5860,Z1977,Z1977⟩,(R u121 Z2959 121),(R (R Z4383 u93 93) u106 106)⟩,⟨⟨(R u7 Z714 7),Z5501,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z2242,(R (R (R Z7448 u28 28) u80 80) u92 92),Z2242,Z2242⟩,Z3325,(R Z4800 u12 12)⟩,⟨⟨Z1191,(R Z5610 u106 106),Z1191,Z1191⟩,Z2463,Z3563,Z5201⟩,⟨⟨(R u1 Z1677 1),(R Z5705 u100 100),(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2766,Z3828,Z5296⟩⟩,⟨⟨⟨(R u71 (R u68 Z361 68) 71),(R Z5424 u93 93),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u71 Z2019 71),(R (R (R Z6410 u28 28) u83 83) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3032 57),Z4463⟩,⟨⟨(R (R Z859 u82 82) u83 83),(R (R Z5525 u93 93) u100 100),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R (R Z2290 u100 100) u106 106),(R (R (R Z7592 u28 28) u83 83) u92 92),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,Z3385,(R (R Z4824 u12 12) u93 93)⟩,⟨⟨Z1288,Z5628,Z1288,Z1288⟩,(R u57 Z2518 57),Z3616,(R Z5222 u93 93)⟩,⟨⟨(R u102 Z1757 102),(R Z5774 u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2826,Z3868,Z5325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5333 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1773,(R Z5780 u106 106),Z1773,Z1773⟩,(R u63 Z2836 63),Z3883⟩,⟨⟨(R u1 Z392 1),(R Z5431 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z2047,(R (R (R Z6534 u28 28) u31 31) u92 92),Z2047,Z2047⟩,(R u121 Z3048 121),(R Z4555 u106 106)⟩,⟨⟨(R Z887 u20 20),(R (R Z5530 u93 93) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2295,(R (R (R Z7643 u28 28) u31 31) u92 92),Z2295,Z2295⟩,Z3415,(R Z4834 u12 12)⟩,⟨⟨(R (R Z1336 u82 82) u92 92),Z5634,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,(R u121 Z2541 121),Z3642,(R Z5229 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5356 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1843 u4 4) u52 52),Z5818,(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,Z2888,(R Z4215 u106 106)⟩,⟨⟨(R u78 Z477 78),(R Z5464 u106 106),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z2105,(R (R (R Z6982 u28 28) u88 88) u92 92),Z2105,Z2105⟩,(R u126 Z3200 126),Z4699⟩,⟨⟨Z1072,(R Z5564 u93 93),Z1072,Z1072⟩,⟨Z2401,(R (R Z7743 u28 28) u92 92),Z2401,Z2401⟩,Z3472,(R (R Z4863 u12 12) u106 106)⟩,⟨⟨(R (R Z1472 u30 30) u61 61),(R (R Z5666 u100 100) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2632,Z3703,(R Z5250 u100 100)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u100 100),Z5385,(R (R u68 (R Z189 u67 67) 68) u100 100),(R (R u68 (R Z189 u67 67) 68) u100 100)⟩,⟨(R u102 Z1957 102),Z5843,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u57 Z2947 57),Z4299⟩,⟨⟨(R u78 Z684 78),Z5486,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z2198,(R (R (R (R Z7217 u28 28) u75 75) u83 83) u92 92),Z2198,Z2198⟩,(R u126 Z3305 126),(R Z4786 u12 12)⟩,⟨⟨Z1129,(R (R Z5588 u100 100) u106 106),Z1129,Z1129⟩,⟨(R Z2448 u127 127),Z7834,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3524,(R Z4891 u12 12)⟩,⟨⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5690 u100 100),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,(R u116 (R u84 Z2710 84) 116),Z3784,Z5280⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),Z5404,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u7 Z1990 7),Z6056,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2964 121),(R Z4407 u93 93)⟩,⟨⟨(R u71 Z746 71),(R (R Z5511 u93 93) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2248,(R (R (R (R Z7512 u28 28) u82 82) u88 88) u92 92),Z2248,Z2248⟩,Z3337,(R Z4809 u12 12)⟩,⟨⟨(R u57 Z1239 57),(R Z5615 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2486,Z3572,(R Z5208 u93 93)⟩,⟨⟨(R u65 Z1698 65),(R Z5759 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2800 126),Z3837,Z5305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5340 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1805,(R Z5786 u106 106),Z1805,Z1805⟩,Z2852,(R Z3983 u12 12)⟩,⟨⟨(R u1 Z402 1),Z5439,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u102 Z2058 102),(R (R Z6546 u28 28) u92 92),(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3071,Z4611⟩,⟨⟨(R Z940 u20 20),(R (R Z5545 u93 93) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2310,(R Z7656 u31 31),Z2310,Z2310⟩,Z3425,(R (R Z4840 u12 12) u100 100)⟩,⟨⟨Z1355,Z5639,Z1355,Z1355⟩,(R u121 Z2548 121),Z3656,(R Z5235 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5360 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1894 u38 38),Z5824,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4239⟩,⟨⟨(R Z514 u12 12),(R Z5468 u106 106),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z2126 121),(R (R Z6997 u28 28) u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3206 126),(R Z4769 u12 12)⟩,⟨⟨Z1076,(R Z5569 u93 93),Z1076,Z1076⟩,⟨(R u63 Z2413 63),(R (R Z7754 u28 28) u92 92),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3493,(R Z4869 u12 12)⟩,⟨⟨(R u126 Z1544 126),(R Z5674 u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u116 Z2640 116),Z3719,(R Z5254 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5390,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u102 Z1966 102),Z5848,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u121 Z2952 121),Z4304⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z5491,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z2213,(R (R (R Z7256 u28 28) u75 75) u92 92),Z2213,Z2213⟩,Z3318,(R Z4791 u12 12)⟩,⟨⟨(R u7 Z1141 7),(R Z5592 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2452 u127 127),Z3530,(R Z4899 u12 12)⟩,⟨⟨(R (R (R Z1658 u80 80) u88 88) u92 92),(R Z5695 u100 100),(R (R (R Z1658 u80 80) u88 88) u92 92),(R (R (R Z1658 u80 80) u88 88) u92 92)⟩,Z2735,Z3803,Z5288⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5409,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1996 7),(R Z6244 u83 83),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4415 u93 93)⟩,⟨⟨(R u1 Z814 1),(R Z5515 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2256,(R (R (R Z7527 u28 28) u82 82) u92 92),Z2256,Z2256⟩,Z3373,(R (R (R Z4816 u12 12) u93 93) u106 106)⟩,⟨⟨(R u57 Z1251 57),Z5620,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R (R Z2502 u80 80) u110 110),Z3591,Z5214⟩,⟨⟨Z1706,(R Z5765 u106 106),Z1706,Z1706⟩,(R u126 Z2809 126),Z3859,(R Z5315 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5345,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1816 u67 67) u100 100),Z5797,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,Z2864,(R Z4033 u12 12)⟩,⟨⟨(R u65 Z422 65),(R Z5445 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u102 Z2072 102),(R (R Z6558 u28 28) u92 92),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4649⟩,⟨⟨Z1025,(R (R Z5549 u93 93) u106 106),Z1025,Z1025⟩,⟨(R Z2342 u110 110),(R (R (R Z7693 u28 28) u88 88) u92 92),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3443,(R (R Z4844 u12 12) u100 100)⟩,⟨⟨(R (R (R Z1388 u75 75) u83 83) u92 92),Z5644,(R (R (R Z1388 u75 75) u83 83) u92 92),(R (R (R Z1388 u75 75) u83 83) u92 92)⟩,Z2560,Z3666,Z5240⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5375 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u102 Z1903 102),Z5829,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z2912,Z4263⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u92 92),Z5475,(R (R (R Z595 u75 75) u80 80) u92 92),(R (R (R Z595 u75 75) u80 80) u92 92)⟩,⟨(R u46 Z2143 46),(R (R (R Z7097 u28 28) u83 83) u92 92),(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4774 u12 12) u106 106)⟩,⟨⟨Z1088,(R Z5574 u93 93),Z1088,Z1088⟩,⟨(R u63 Z2420 63),(R (R Z7763 u28 28) u92 92),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3501,(R Z4874 u12 12)⟩,⟨⟨Z1585,(R Z5678 u100 100),Z1585,Z1585⟩,(R u116 Z2694 116),Z3754,(R Z5269 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5394,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5855,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u121 Z2956 121),Z4364⟩,⟨⟨Z705,Z5497,Z705,Z705⟩,⟨(R Z2239 u75 75),Z7379,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3322,(R Z4795 u12 12)⟩,⟨⟨(R u71 Z1171 71),(R Z5596 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u46 Z2456 46),Z3546,(R Z5196 u100 100)⟩,⟨⟨(R u1 Z1668 1),(R Z5700 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R Z2744 u54 54) u61 61),Z3823,Z5293⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5415,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z2013 71),Z6292,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u63 (R u57 Z3029 57) 63),Z4445⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5522 u93 93) u100 100) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2278,(R (R (R Z7589 u28 28) u83 83) u92 92),Z2278,Z2278⟩,Z3380,(R (R Z4821 u12 12) u93 93)⟩,⟨⟨(R u121 Z1271 121),Z5625,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2507,Z3613,Z5218⟩,⟨⟨Z1732,(R Z5770 u106 106),Z1732,Z1732⟩,(R u126 Z2816 126),Z3863,Z5321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5350,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1823,Z5805,Z1823,Z1823⟩,(R Z2875 u127 127),Z4195⟩,⟨⟨Z460,(R Z5449 u100 100),Z460,Z460⟩,⟨(R u57 Z2089 57),(R (R (R Z6949 u28 28) u82 82) u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u121 Z3156 121) 126),Z4683⟩,⟨⟨Z1046,(R Z5559 u93 93),Z1046,Z1046⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R (R Z7736 u28 28) u31 31) u92 92),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3449,(R (R Z4859 u12 12) u106 106)⟩,⟨⟨(R (R Z1393 u75 75) u83 83),Z5650,(R (R Z1393 u75 75) u83 83),(R (R Z1393 u75 75) u83 83)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3691,Z5244⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5379 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1923,Z5835,Z1923,Z1923⟩,(R u57 Z2939 57),Z4289⟩,⟨⟨(R u78 Z632 78),Z5481,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u46 Z2154 46),(R (R Z7132 u28 28) u92 92),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u126 Z3301 126),(R Z4779 u12 12)⟩,⟨⟨Z1110,(R Z5579 u93 93),Z1110,Z1110⟩,⟨Z2431,(R Z7787 u31 31),Z2431,Z2431⟩,Z3517,(R Z4883 u12 12)⟩,⟨⟨(R Z1604 u127 127),(R Z5684 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u116 (R u84 Z2701 84) 116),Z3776,(R Z5273 u106 106)⟩⟩,⟨⟨⟨(R u102 (R u78 Z288 78) 102),Z5399,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u7 Z1981 7),Z5863,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2960 121),(R Z4387 u93 93)⟩,⟨⟨(R u7 Z716 7),Z5503,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2243,(R (R (R Z7449 u28 28) u80 80) u92 92),Z2243,Z2243⟩,Z3326,(R (R Z4801 u12 12) u100 100)⟩,⟨⟨Z1197,(R Z5611 u106 106),Z1197,Z1197⟩,(R u46 Z2467 46),Z3564,Z5203⟩,⟨⟨(R u65 Z1689 65),(R Z5754 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2767,Z3829,Z5299⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z5425 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z2021 71),(R (R (R Z6412 u28 28) u83 83) u92 92),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3033 57),(R Z4477 u100 100)⟩,⟨⟨Z869,(R (R Z5526 u93 93) u100 100),Z869,Z869⟩,⟨(R Z2291 u106 106),(R (R (R Z7593 u28 28) u83 83) u92 92),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3386,(R (R Z4826 u12 12) u100 100)⟩,⟨⟨Z1296,Z5629,Z1296,Z1296⟩,(R u57 Z2524 57),Z3617,(R (R Z5223 u93 93) u100 100)⟩,⟨⟨(R (R Z1762 u100 100) u106 106),(R Z5775 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u63 Z2827 63),Z3875,(R Z5327 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5334 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1782,(R Z5781 u106 106),Z1782,Z1782⟩,(R u63 Z2839 63),Z3884⟩,⟨⟨(R u1 Z395 1),(R Z5433 u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z2052 u8 8) u38 38),(R (R (R Z6536 u28 28) u31 31) u92 92),(R (R Z2052 u8 8) u38 38),(R (R Z2052 u8 8) u38 38)⟩,(R u121 Z3058 121),(R Z4567 u106 106)⟩,⟨⟨Z932,(R (R Z5542 u93 93) u106 106),Z932,Z932⟩,⟨(R u46 Z2299 46),(R (R Z7644 u28 28) u92 92),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3417,(R Z4835 u12 12)⟩,⟨⟨(R Z1337 u92 92),Z5635,(R Z1337 u92 92),(R Z1337 u92 92)⟩,(R u121 Z2542 121),Z3645,(R Z5231 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5357 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1844 u4 4) u52 52),Z5819,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4219⟩,⟨⟨(R u78 Z478 78),(R Z5465 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z2121 121),(R (R (R Z6992 u28 28) u31 31) u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3201 126),Z4703⟩,⟨⟨(R Z1073 u93 93),(R Z5566 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2402,(R (R Z7749 u28 28) u92 92),Z2402,Z2402⟩,Z3475,(R (R Z4864 u12 12) u106 106)⟩,⟨⟨(R u126 Z1539 126),(R (R Z5669 u100 100) u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z2634 u52 52),Z3708,(R Z5251 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5386,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u102 Z1960 102),Z5844,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4300⟩,⟨⟨(R u78 Z686 78),Z5488,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z2204,(R (R (R (R Z7248 u28 28) u31 31) u75 75) u92 92),Z2204,Z2204⟩,(R u126 Z3306 126),(R (R Z4787 u12 12) u100 100)⟩,⟨⟨(R u7 Z1132 7),(R Z5589 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2449,Z3525,(R Z4892 u12 12)⟩,⟨⟨(R (R (R Z1653 u80 80) u88 88) u92 92),(R Z5691 u100 100),(R (R (R Z1653 u80 80) u88 88) u92 92),(R (R (R Z1653 u80 80) u88 88) u92 92)⟩,(R u116 (R Z2713 u100 100) 116),Z3787,Z5283⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5405,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1992 7),(R (R Z6062 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4409 u93 93)⟩,⟨⟨(R u71 Z751 71),(R Z5512 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2250,(R (R (R (R Z7522 u28 28) u31 31) u82 82) u92 92),Z2250,Z2250⟩,Z3339,(R Z4810 u12 12)⟩,⟨⟨(R u57 Z1242 57),Z5617,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2488,Z3575,(R Z5210 u100 100)⟩,⟨⟨(R u65 Z1700 65),(R Z5762 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2803 126),Z3841,Z5308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5342 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1813 u67 67) u100 100),Z5791,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,Z2854,(R (R Z3995 u12 12) u93 93)⟩,⟨⟨(R u1 Z405 1),Z5440,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u102 Z2059 102),(R (R Z6550 u28 28) u92 92),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4631⟩,⟨⟨(R Z941 u20 20),(R (R Z5546 u93 93) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2332,(R Z7659 u31 31),Z2332,Z2332⟩,Z3427,(R (R Z4841 u12 12) u100 100)⟩,⟨⟨(R (R Z1363 u28 28) u31 31),Z5640,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,(R u121 Z2550 121),Z3661,(R Z5237 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5361 u100 100),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u102 Z1899 102),Z5825,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u116 Z2905 116),Z4245⟩,⟨⟨(R Z515 u12 12),(R Z5469 u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z2128 121),(R (R Z7000 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3208 126),(R (R Z4770 u12 12) u93 93)⟩,⟨⟨Z1077,(R Z5570 u93 93),Z1077,Z1077⟩,⟨(R u63 Z2415 63),(R (R Z7755 u28 28) u92 92),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3495,(R Z4870 u12 12)⟩,⟨⟨(R u126 (R u78 Z1545 78) 126),(R Z5675 u100 100),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,(R u116 Z2644 116),Z3722,(R Z5255 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5391,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u102 Z1969 102),Z5850,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u121 Z2953 121),Z4307⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z5492,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z2220,(R (R Z7298 u31 31) u80 80),Z2220,Z2220⟩,Z3319,(R Z4792 u12 12)⟩,⟨⟨(R u7 Z1145 7),(R Z5593 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2453 u127 127),Z3531,(R Z4901 u12 12)⟩,⟨⟨Z1659,(R Z5696 u100 100),Z1659,Z1659⟩,(R (R Z2740 u54 54) u61 61),Z3805,Z5289⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5410,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1997 7),Z6248,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3020 57),(R Z4423 u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z5517 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2259,(R (R (R Z7568 u28 28) u83 83) u92 92),Z2259,Z2259⟩,Z3375,(R (R Z4817 u12 12) u93 93)⟩,⟨⟨(R u57 Z1254 57),Z5621,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R Z2503 u80 80) u110 110),Z3593,Z5215⟩,⟨⟨Z1712,(R Z5766 u106 106),Z1712,Z1712⟩,(R u126 (R u102 Z2812 102) 126),Z3860,(R Z5317 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5346,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1817 u67 67),Z5799,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R Z2872 u127 127),(R Z4035 u12 12)⟩,⟨⟨(R u65 Z431 65),(R Z5446 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z2081 u100 100),(R (R Z6566 u28 28) u92 92),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u116 Z3105 116),Z4651⟩,⟨⟨Z1032,(R Z5552 u93 93),Z1032,Z1032⟩,⟨(R Z2344 u110 110),(R (R (R Z7733 u28 28) u31 31) u92 92),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3445,(R (R Z4845 u12 12) u100 100)⟩,⟨⟨(R (R Z1389 u83 83) u92 92),Z5645,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3670,Z5241⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5376 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u102 Z1905 102),Z5830,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u116 Z2916 116),(R Z4275 u106 106)⟩,⟨⟨Z599,Z5477,Z599,Z599⟩,⟨(R u46 Z2147 46),(R (R (R Z7128 u28 28) u31 31) u92 92),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z4775 u12 12)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5575 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2423,(R Z7772 u31 31),Z2423,Z2423⟩,Z3503,(R Z4877 u12 12)⟩,⟨⟨(R (R Z1601 u93 93) u127 127),(R Z5681 u100 100),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u116 (R u84 Z2696 84) 116),Z3756,(R Z5270 u106 106)⟩⟩,⟨⟨⟨Z247,Z5395,Z247,Z247⟩,⟨(R (R u102 Z1975 102) u110 110),Z5857,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u121 Z2957 121),(R Z4371 u93 93)⟩,⟨⟨(R u7 Z707 7),Z5499,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z2240 u75 75),(R (R (R (R Z7413 u28 28) u80 80) u83 83) u92 92),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3323,(R Z4796 u12 12)⟩,⟨⟨(R u71 Z1175 71),(R Z5608 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u46 Z2458 46),Z3548,(R Z5198 u106 106)⟩,⟨⟨(R u1 Z1669 1),(R Z5702 u100 100),(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2758,Z3826,Z5294⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5419 u93 93) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z2016 71),(R (R (R Z6310 u28 28) u80 80) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 (R u57 Z3030 57) 63),Z4447⟩,⟨⟨(R u65 Z854 65),(R (R Z5523 u93 93) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2287,(R (R (R Z7590 u28 28) u83 83) u92 92),Z2287,Z2287⟩,Z3382,(R (R Z4822 u12 12) u93 93)⟩,⟨⟨(R u121 Z1276 121),Z5626,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z2509 57),Z3614,Z5219⟩,⟨⟨(R Z1734 u38 38),(R Z5771 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u126 (R u102 Z2818 102) 126),Z3864,Z5323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5353 u100 100) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1829,Z5808,Z1829,Z1829⟩,(R Z2876 u127 127),(R Z4197 u93 93)⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z5450 u100 100),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u57 Z2095 57),(R (R (R Z6961 u28 28) u83 83) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3195 126),Z4685⟩,⟨⟨Z1056,(R Z5560 u93 93),Z1056,Z1056⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R (R Z7737 u28 28) u31 31) u92 92),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3469,(R (R Z4860 u12 12) u106 106)⟩,⟨⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z5663 u100 100) u106 106),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,(R u116 Z2589 116),Z3692,Z5245⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5380 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u102 Z1951 102),Z5839,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u57 Z2941 57),Z4291⟩,⟨⟨Z638,Z5482,Z638,Z638⟩,⟨(R Z2160 u58 58),(R (R Z7136 u28 28) u92 92),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u126 Z3302 126),(R Z4780 u12 12)⟩,⟨⟨(R (R Z1124 u82 82) u88 88),(R Z5581 u93 93),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2434,(R Z7791 u31 31),Z2434,Z2434⟩,Z3519,(R Z4885 u12 12)⟩,⟨⟨(R (R Z1605 u93 93) u127 127),(R Z5685 u100 100),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u116 Z2703 116),Z3778,(R Z5274 u106 106)⟩⟩,⟨⟨⟨(R u102 Z289 102),Z5400,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1984 7),Z5864,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2961 121),(R Z4397 u93 93)⟩,⟨⟨(R u7 Z720 7),Z5504,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2244,(R (R (R Z7452 u28 28) u80 80) u92 92),Z2244,Z2244⟩,Z3328,(R (R Z4803 u12 12) u106 106)⟩,⟨⟨(R (R Z1203 u8 8) u20 20),(R Z5612 u106 106),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,(R u46 Z2469 46),Z3566,Z5204⟩,⟨⟨(R u65 Z1692 65),(R Z5755 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2769,Z3830,Z5300⟩⟩,⟨⟨⟨(R u71 (R u68 Z367 68) 71),(R Z5427 u93 93),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u71 Z2022 71),(R (R Z6454 u28 28) u92 92),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3034 57),(R Z4479 u100 100)⟩,⟨⟨Z871,(R (R Z5527 u93 93) u100 100),Z871,Z871⟩,⟨(R (R Z2292 u100 100) u106 106),(R (R (R Z7594 u28 28) u83 83) u92 92),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,Z3388,(R (R Z4828 u12 12) u106 106)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5630,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u57 Z2525 57),Z3619,(R (R Z5225 u93 93) u106 106)⟩,⟨⟨Z1765,(R Z5776 u106 106),Z1765,Z1765⟩,(R u63 Z2830 63),Z3880,(R (R Z5328 u93 93) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20476 ok20476)
