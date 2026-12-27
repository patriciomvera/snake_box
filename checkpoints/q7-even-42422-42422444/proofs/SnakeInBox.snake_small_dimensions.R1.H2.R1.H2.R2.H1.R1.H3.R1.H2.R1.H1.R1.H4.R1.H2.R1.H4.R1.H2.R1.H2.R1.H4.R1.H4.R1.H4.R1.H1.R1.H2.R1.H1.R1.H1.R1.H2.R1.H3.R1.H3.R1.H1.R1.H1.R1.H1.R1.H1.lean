import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s29239 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102263910383674) (lf 8191048005539336503318) (lf 155653)) (node (lf 810742502202318980) (lf 8855446047466539712540) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 62127843418185) (lf 954865381221548086) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211529) (lf 1080987063388291168) (lf 3211529) (lf 3211529))) (node (node (lf 1400971) (lf 123153758814219) (lf 111061680865316) (lf 1400971)) (node (lf 16040452267) (lf 1080969474960392256) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348821) (lf 126450951569462) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211583) (lf 1130511268944838682) (lf 3211583) (lf 3211583))) (node (node (lf 46732801122309) (lf 1008889885857595416) (lf 118760409858116) (lf 46732801122309)) (node (lf 4362510361) (lf 94564711317548) (lf 4362510361) (lf 4362510361)) (node (lf 6913040483) (lf 1035933474257322048) (lf 6913040483) (lf 6913040483)) (node (lf 3187075) (lf 6124985639985762959368) (lf 3187075) (lf 3187075))) (node (node (lf 837755303000948874) (lf 954855490448949276) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 116561924366468) (lf 98964502659124) (lf 116561924366468) (lf 116561924366468)) (node (lf 1080995317645164718) (lf 112158642618444) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 117659019567190) (lf 7674539165976971395084) (lf 117659019567190) (lf 117659019567190)))) (node (node (node (lf 1335435) (lf 123154631229512) (lf 7453277321781414592534) (lf 1335435)) (node (lf 128104447402121) (lf 963864889532268588) (lf 128104447402121) (lf 128104447402121)) (node (lf 1008921229322190992) (lf 105560230330422) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195157) (lf 1130494775062216712) (lf 3195157) (lf 3195157))) (node (node (lf 253969) (lf 756690509505986584) (lf 107763280150566) (lf 253969)) (node (lf 106114751783081) (lf 963886879764824148) (lf 106114751783081) (lf 106114751783081)) (node (lf 123709622493337) (lf 954865382295502906) (lf 123709622493337) (lf 123709622493337)) (node (lf 3342667) (lf 1130514568285077542) (lf 3342667) (lf 3342667))) (node (node (lf 117110136283269) (lf 8855301930079440338968) (lf 8781623070961850581072) (lf 117110136283269)) (node (lf 1126004372998078618) (lf 94565114118188) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13208400238713586335782) (lf 1080969472141819968) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 774702708119928856) (lf 90169080578056) (lf 774702708119928856) (lf 774702708119928856))) (node (node (lf 121506572181645) (lf 7822230220953321111580) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829979639883) (lf 1008905279020531764) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506722107568) (lf 1080980466318475348) (lf 132506722107568) (lf 132506722107568)) (node (lf 954857684640038923) (lf 7674638245168773726220) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 11074084997) (lf 1008922873824018516) (lf 118757322850326) (lf 11074084997)) (node (lf 90068884532266470469812234) (lf 1035926881616838708) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1744981) (lf 112157300195382) (lf 1744981) (lf 1744981)) (node (lf 3522845) (lf 1130507969470382092) (lf 3522845) (lf 3522845))) (node (node (lf 3288473609) (lf 92369178099736) (lf 7453340383171314171946) (lf 3288473609)) (node (lf 8855301943827497287824) (lf 11275157594) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1008927826794610844) (lf 1080966172667314234) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3440987) (lf 1130517867491098672) (lf 3440987) (lf 3440987))) (node (node (lf 117657878806662) (lf 954846690597830680) (lf 117657878806662) (lf 117657878806662)) (node (lf 105565935583406) (lf 963864884297777196) (lf 105565935583406) (lf 105565935583406)) (node (lf 16175145191) (lf 117656200593480) (lf 16175145191) (lf 16175145191)) (node (lf 1008889888475185176) (lf 104462731952136) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 123155772539024) (lf 85770363125788) (lf 123155772539024) (lf 123155772539024)) (node (lf 114912724082885) (lf 8486457135990288580660) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023543) (lf 1008923971389489238) (lf 2023543) (lf 2023543)) (node (lf 963869285632622644) (lf 7453223277486374420500) (lf 963869285632622644) (lf 963869285632622644)))) (node (node (node (lf 9739988966106397196292) (lf 117656200593419) (lf 7453340374375221149722) (lf 9739988966106397196292)) (node (lf 3020201997) (lf 11275321398) (lf 3020201997) (lf 3020201997)) (node (lf 1761367) (lf 1080981565829988406) (lf 1761367) (lf 1761367)) (node (lf 3244337) (lf 1130493676490096662) (lf 3244337) (lf 3244337))) (node (node (lf 1812127763) (lf 7527082313574408159256) (lf 7969930285327948841008) (lf 1812127763)) (node (lf 3557072917) (lf 810742494550982700) (lf 3557072917) (lf 3557072917)) (node (lf 123160269340878) (lf 8855355995265201438784) (lf 123160269340878) (lf 123160269340878)) (node (lf 3506535) (lf 16846274670) (lf 3506535) (lf 3506535))) (node (node (lf 10268876937) (lf 83571340165144) (lf 10268876937) (lf 10268876937)) (node (lf 1017928978064244931) (lf 1035922480751755308) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 827469) (lf 8265105227498765598796) (lf 827469) (lf 827469)) (node (lf 963856087935844363) (lf 8191264170624869285896) (lf 963856087935844363) (lf 963856087935844363))) (node (node (lf 15235113123) (lf 8486457122796149047324) (lf 15235113123) (lf 15235113123)) (node (lf 5436465227) (lf 98964502954036) (lf 5436465227) (lf 5436465227)) (node (lf 2056379) (lf 126450683117658) (lf 2056379) (lf 2056379)) (node (lf 9328869430) (lf 7674728321559367811092) (lf 9328869430) (lf 9328869430))))) (node (node (node (node (lf 548883) (lf 1008911878707740736) (lf 91269531746326) (lf 548883)) (node (lf 1324114368157466630) (lf 1080949679992897564) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 62127843385361) (lf 102261292744758) (lf 62127843385361) (lf 62127843385361)) (node (lf 3326217) (lf 126452293746788) (lf 3326217) (lf 3326217))) (node (node (lf 80999653353768227677749252) (lf 7114358795) (lf 7010528451209908797478) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 117659019165768) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348761) (lf 8456585270) (lf 53332287348761) (lf 53332287348761)) (node (lf 3350935) (lf 1130522264061280282) (lf 3350935) (lf 3350935))) (node (node (lf 117108257235091) (lf 1080947480969265176) (lf 8191291225207982391364) (lf 117108257235091)) (node (lf 171527438237720) (lf 7527109346167288709164) (lf 171527438237720) (lf 171527438237720)) (node (lf 15504007363) (lf 1008911876358930496) (lf 15504007363) (lf 15504007363)) (node (lf 3383707) (lf 7674512142180183867400) (lf 3383707) (lf 3383707))) (node (node (lf 156132597514260) (lf 92369446535196) (lf 156132597514260) (lf 156132597514260)) (node (lf 57730333745221) (lf 837768495193604148) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856913489) (lf 963886875604074580) (lf 62129856913489) (lf 62129856913489)) (node (lf 11275395178) (lf 7969732107153134878732) (lf 11275395178) (lf 11275395178)))) (node (node (node (lf 1597603) (lf 9060728904) (lf 104463671476246) (lf 1597603)) (node (lf 128104984289417) (lf 1035922483570327596) (lf 128104984289417) (lf 128104984289417)) (node (lf 1080987069898653840) (lf 116553870278710) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3227927) (lf 16845438984) (lf 3227927) (lf 3227927))) (node (node (lf 1433745) (lf 8486204919017992585240) (lf 111061815083046) (lf 1433745)) (node (lf 97318390276241) (lf 1035944473802883156) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232909840411) (lf 8265105217603160948794) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391829) (lf 1130500274902138922) (lf 3391829) (lf 3391829))) (node (node (lf 7822230218758660702340) (lf 963853888912949272) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564735) (lf 918828888695078956) (lf 1564735) (lf 1564735)) (node (lf 135805726957799) (lf 112156897542216) (lf 135805726957799) (lf 135805726957799)) (node (lf 837753097467133963) (lf 7453232278088559411208) (lf 837753097467133963) (lf 837753097467133963))) (node (node (lf 6375596059) (lf 810733701544968220) (lf 6375596059) (lf 6375596059)) (node (lf 99740291233317385855918090) (lf 7822338320538517733428) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 679987) (lf 1035944470984310868) (lf 679987) (lf 679987)) (node (lf 94564040146955) (lf 114358605185036) (lf 94564040146955) (lf 94564040146955)))) (node (node (node (lf 13221601413) (lf 116556688949259) (lf 7969903249436533407766) (lf 13221601413)) (node (lf 102815948431523) (lf 102265856147510) (lf 102815948431523) (lf 102815948431523)) (node (lf 1531270608053633044) (lf 116554273030198) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162407) (lf 1130525561656688652) (lf 3162407) (lf 3162407))) (node (node (lf 1187981) (lf 92369178312728) (lf 114360618450986) (lf 1187981)) (node (lf 3959873587) (lf 123156577468512) (lf 3959873587) (lf 3959873587)) (node (lf 53332690001999) (lf 1035930177333149754) (lf 53332690001999) (lf 53332690001999)) (node (lf 3318163) (lf 1130514569895690302) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346069) (lf 954846692342661144) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592305) (lf 94565114265644) (lf 4362592305) (lf 4362592305)) (node (lf 131957033582760) (lf 123152416637000) (lf 131957033582760) (lf 131957033582760)) (node (lf 1080947482513244184) (lf 107761266884616) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 1335331) (lf 864776897073512476) (lf 1335331) (lf 1335331)) (node (lf 112713566560397) (lf 963869282344288308) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798679) (lf 117654858530902) (lf 7986798679) (lf 7986798679)) (node (lf 98965107064884) (lf 7674593213570546450452) (lf 98965107064884) (lf 98965107064884)))) (node (node (node (lf 9740205143287027277830) (lf 6711623691) (lf 114359544709146) (lf 9740205143287027277830)) (node (lf 97318390243469) (lf 1008908582387449914) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151126) (lf 126450683035702) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3473717) (lf 1130507970141470742) (lf 3473717) (lf 3473717))) (node (node (lf 14161191059) (lf 810731502521712664) (lf 111063425695806) (lf 14161191059)) (node (lf 99517749035156) (lf 8264952087519248678956) (lf 99517749035156) (lf 99517749035156)) (node (lf 193520556818520) (lf 954868680830386240) (lf 193520556818520) (lf 193520556818520)) (node (lf 3506539) (lf 1130534361910591562) (lf 3506539) (lf 3506539))) (node (node (lf 972861642219094152) (lf 8855446045267516456984) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 55531042021443) (lf 837768490630168628) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129856929895) (lf 112156897656908) (lf 62129856929895) (lf 62129856929895)) (node (lf 85771235917852) (lf 8781623031379431981064) (lf 85771235917852) (lf 85771235917852))) (node (node (lf 10773348923200854310916) (lf 963856088204754972) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449731147) (lf 1008905281033994292) (lf 7449731147) (lf 7449731147)) (node (lf 1720444884563640414) (lf 126450951569498) (lf 1720444884563640414) (lf 1720444884563640414)) (node (lf 9328951350) (lf 111060607123476) (lf 9328951350) (lf 9328951350))))) (node (node (node (node (lf 1138821) (lf 105561572507659) (lf 8560036930209727168534) (lf 1138821)) (node (lf 1035920284480454790) (lf 1035913684658733084) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 101553901350691461298454544) (lf 102263037575222) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3293453) (lf 1080990361923174502) (lf 3293453) (lf 3293453))) (node (node (lf 112711552868493) (lf 131950724382820) (lf 7453277330577507614758) (lf 112711552868493)) (node (lf 62126769446929) (lf 11275157576) (lf 62126769446929) (lf 62126769446929)) (node (lf 48933972287513) (lf 864793389076840506) (lf 48933972287513) (lf 48933972287513)) (node (lf 3457347) (lf 1130496975964553252) (lf 3457347) (lf 3457347))) (node (node (lf 99516339658901) (lf 8264979098121896673304) (lf 122059750096976) (lf 99516339658901)) (node (lf 34638576050203) (lf 837764095804915756) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778806309) (lf 1008911878103760960) (lf 6778806309) (lf 6778806309)) (node (lf 3506559) (lf 82472499068936) (lf 3506559) (lf 3506559))) (node (node (lf 10537361557) (lf 8264916049926136627228) (lf 10537361557) (lf 10537361557)) (node (lf 48933703852041) (lf 864790091213045812) (lf 48933703852041) (lf 48933703852041)) (node (lf 7583965233) (lf 116555346821204) (lf 7583965233) (lf 7583965233)) (node (lf 94561624227851) (lf 7231889365801174908940) (lf 94561624227851) (lf 94561624227851)))) (node (node (node (lf 2483101701) (lf 1008918476045942860) (lf 8560145016600784257046) (lf 2483101701)) (node (lf 1044928033423917192) (lf 864790095776448564) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5704933395) (lf 126450682888246) (lf 5704933395) (lf 5704933395)) (node (lf 3195163) (lf 1130525561388253192) (lf 3195163) (lf 3195163))) (node (node (lf 1433735) (lf 774711505085366296) (lf 7674755353052736733222) (lf 1433735)) (node (lf 132503030833297) (lf 1008923975550238806) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558295504352788506) (lf 102261695660090) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3539285) (lf 1130514568553513002) (lf 3539285) (lf 3539285))) (node (node (lf 47832447000599) (lf 83569997840408) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823216705591) (lf 918828890439909420) (lf 69823216705591) (lf 69823216705591)) (node (lf 1071984270166999206) (lf 116554944118856) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 918817891967762443) (lf 7231889363602151653384) (lf 918817891967762443) (lf 918817891967762443))) (node (node (lf 12953297049) (lf 810733703289798684) (lf 12953297049) (lf 12953297049)) (node (lf 113263389532298) (lf 8486421107193269551156) (lf 113263389532298) (lf 113263389532298)) (node (lf 2023635) (lf 1008923970718351446) (lf 2023635) (lf 2023635)) (node (lf 94567328989228) (lf 8781559983183671934988) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 1105927) (lf 1008923973335646294) (lf 7453223280784909303834) (lf 1105927)) (node (lf 837765199679471754) (lf 116559507521590) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510599237781) (lf 116555346772022) (lf 121510599237781) (lf 121510599237781)) (node (lf 3309863) (lf 1130496974890811412) (lf 3309863) (lf 3309863))) (node (node (lf 11879456905) (lf 774702704831594520) (lf 7453340386469849055280) (lf 11879456905)) (node (lf 12550840499) (lf 131952670539876) (lf 12550840499) (lf 12550840499)) (node (lf 69825364451415) (lf 954868679756546112) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490145) (lf 1130531062570352702) (lf 3490145) (lf 3490145))) (node (node (lf 1677893641) (lf 8486466127796380549144) (lf 1677893641) (lf 1677893641)) (node (lf 1597507) (lf 8855446056262632734764) (lf 1597507) (lf 1597507)) (node (lf 13355938164155175485482) (lf 8456536136) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 810733703893778460) (lf 111059801817096) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 11208532131) (lf 85768618442780) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301325) (lf 963869283418030132) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023639) (lf 8855473100950141190230) (lf 2023639) (lf 2023639)) (node (lf 105562176487478) (lf 96766955749396) (lf 105562176487478) (lf 105562176487478)))) (node (node (node (lf 756688309476966532) (lf 8456454155) (lf 7453232293481722200100) (lf 756688309476966532)) (node (lf 95119165653132) (lf 918839888374759488) (lf 95119165653132) (lf 95119165653132)) (node (lf 122610110881943) (lf 123152013983798) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227961) (lf 1130522263792844822) (lf 3227961) (lf 3227961))) (node (node (lf 12013756563) (lf 810731504266543128) (lf 127556100358206) (lf 12013756563)) (node (lf 4228309031) (lf 837764092583657516) (lf 4228309031) (lf 4228309031)) (node (lf 123710025179345) (lf 954868682575216704) (lf 123710025179345) (lf 123710025179345)) (node (lf 3482023) (lf 5534653800828964536328) (lf 3482023) (lf 3482023))) (node (node (lf 50031738724379) (lf 83571340247064) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 954862082686631988) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826438324327) (lf 8855446073854818779212) (lf 69826438324327) (lf 69826438324327)) (node (lf 85771236130844) (lf 7453151215494289850380) (lf 85771236130844) (lf 85771236130844))) (node (node (lf 99517413531813) (lf 963856089278496796) (lf 99517413531813) (lf 99517413531813)) (node (lf 16040730831) (lf 98964503035956) (lf 16040730831) (lf 16040730831)) (node (lf 3187075) (lf 8456585306) (lf 3187075) (lf 3187075)) (node (lf 8456159243) (lf 7674755343157132083220) (lf 8456159243) (lf 8456159243))))) (node (node (node (node (lf 1204359) (lf 9060433992) (lf 93468555034646) (lf 1204359)) (node (lf 92919941079177) (lf 810742502201393196) (lf 92919941079177) (lf 92919941079177)) (node (lf 132506252353743) (lf 105559156588598) (lf 132506252353743) (lf 132506252353743)) (node (lf 3244303) (lf 1130484879457419272) (lf 3244303) (lf 3244303))) (node (node (lf 7526974222789667537028) (lf 131948912394251) (lf 7969849215037097885734) (lf 7526974222789667537028)) (node (lf 1369155863667154960) (lf 112161461059660) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 15101272279) (lf 918836583665827898) (lf 15101272279) (lf 15101272279)) (node (lf 3490121) (lf 1130496976098770982) (lf 3490121) (lf 3490121))) (node (node (lf 117110136316053) (lf 864774697379168280) (lf 127557845188696) (lf 117110136316053)) (node (lf 1414164371814563866) (lf 864785692495446060) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 61029942616103) (lf 105561572802624) (lf 61029942616103) (lf 61029942616103)) (node (lf 702645106632753163) (lf 8191029983444245594120) (lf 702645106632753163) (lf 702645106632753163))) (node (node (lf 121506572230805) (lf 810733698457960476) (lf 121506572230805) (lf 121506572230805)) (node (lf 12101532535098593320968) (lf 864790092957876276) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 132506789224625) (lf 1008922871877861460) (lf 132506789224625) (lf 132506789224625)) (node (lf 864785690750451723) (lf 7969759128750899150860) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 2483200005) (lf 1080976068271767563) (lf 7674728322658879438870) (lf 2483200005)) (node (lf 58827831877675) (lf 963869287578779700) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 112156226453558) (lf 14295916739) (lf 14295916739)) (node (lf 3375389) (lf 1130493675819008012) (lf 3375389) (lf 3375389))) (node (node (lf 1187857) (lf 92369177870360) (lf 8781559997477323096102) (lf 1187857)) (node (lf 7084346957107568115856) (lf 117659019493462) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 15101304989) (lf 8855446063959214129210) (lf 15101304989) (lf 15101304989)) (node (lf 3473751) (lf 1130534359763107882) (lf 3473751) (lf 3473751))) (node (node (lf 84023517546408279781031942) (lf 8265060162915189489688) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732696719070832541726) (lf 8486457131592242069548) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1908841) (lf 1008923970718318664) (lf 1908841) (lf 1908841)) (node (lf 963853888912556043) (lf 7969759126551875895304) (lf 963853888912556043) (lf 963853888912556043))) (node (node (lf 12953264273) (lf 1008892084880850972) (lf 12953264273) (lf 12953264273)) (node (lf 44535388921925) (lf 7896161325630509187124) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056371) (lf 1080981565830021206) (lf 2056371) (lf 2056371)) (node (lf 954862086109429812) (lf 7453160227091591118868) (lf 954862086109429812) (lf 954862086109429812)))) (node (node (node (lf 1122439) (lf 1035945571099918422) (lf 7010528444612839030810) (lf 1122439)) (node (lf 3288703019) (lf 11275108406) (lf 3288703019) (lf 3288703019)) (node (lf 990910679573217428) (lf 1008923970718318646) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3260715) (lf 1130514567077117972) (lf 3260715) (lf 3260715))) (node (node (lf 14027202705) (lf 8855211858086892765208) (lf 111062486171696) (lf 14027202705)) (node (lf 12550824083) (lf 126455112515686) (lf 12550824083) (lf 12550824083)) (node (lf 123710025162959) (lf 105560230395968) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359079) (lf 16846028880) (lf 3359079) (lf 3359079))) (node (node (lf 84122774184073) (lf 83569595334680) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161584323) (lf 1080958476085919788) (lf 14161584323) (lf 14161584323)) (node (lf 876589) (lf 954875277900152908) (lf 876589) (lf 876589)) (node (lf 85770967253020) (lf 127552476479496) (lf 85770967253020) (lf 85770967253020))) (node (node (lf 11476983971) (lf 8486421093999130017820) (lf 11476983971) (lf 11476983971)) (node (lf 990906280989769868) (lf 98962758123572) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2015464) (lf 123152013983834) (lf 2015464) (lf 2015464)) (node (lf 112155286749195) (lf 7453340371076686266388) (lf 112155286749195) (lf 112155286749195)))) (node (node (node (lf 352267) (lf 1035951068658057312) (lf 7453340379872779288612) (lf 352267)) (node (lf 12819243183) (lf 1008911880922333248) (lf 12819243183) (lf 12819243183)) (node (lf 1108004270019068054) (lf 126450683117622) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3473723) (lf 1130494776270176282) (lf 3473723) (lf 3473723))) (node (node (lf 29139004497941) (lf 918817891968008216) (lf 8560199081786545356862) (lf 29139004497941)) (node (lf 34638307581975) (lf 954857684640120876) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305049) (lf 963875880487796800) (lf 15101305049) (lf 15101305049)) (node (lf 3473779) (lf 76974940848136) (lf 3473779) (lf 3473779))) (node (node (lf 85232590831888008332066826) (lf 1080947481909264408) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 116561924366530) (lf 98962757828660) (lf 116561924366530) (lf 116561924366530)) (node (lf 132507192058063) (lf 112158642569292) (lf 132507192058063) (lf 132507192058063)) (node (lf 102265856778298) (lf 7674521151578461880332) (lf 102265856778298) (lf 102265856778298))) (node (node (lf 810742502202319010) (lf 85769021243420) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1071978771065200842) (lf 98964503085108) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 3293443) (lf 1080987063388242016) (lf 3293443) (lf 3293443)) (node (lf 102260621656075) (lf 8781650059574266019860) (lf 102260621656075) (lf 102260621656075)))))) (node (node (node (node (node (lf 286725) (lf 102263037575179) (lf 90170020102166) (lf 286725)) (node (lf 1368103) (lf 1008892086894460956) (lf 1368103) (lf 1368103)) (node (lf 44535388905489) (lf 963872580610506806) (lf 44535388905489) (lf 44535388905489)) (node (lf 3227913) (lf 1080987064327864416) (lf 3227913) (lf 3227913))) (node (node (lf 1663115) (lf 123154631475296) (lf 114360215797796) (lf 1663115)) (node (lf 12819226791) (lf 105564391587904) (lf 12819226791) (lf 12819226791)) (node (lf 48934106603593) (lf 1080990361923141686) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244351) (lf 16845586458) (lf 3244351) (lf 3244351))) (node (node (lf 83417800140907063963435012) (lf 83569595039768) (lf 122058944790596) (lf 83417800140907063963435012)) (node (lf 1405158271735988248) (lf 94565113970732) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 7181492323) (lf 105560230543424) (lf 7181492323) (lf 7181492323)) (node (lf 3219847) (lf 7010429355525432049672) (lf 3219847) (lf 3219847))) (node (node (lf 102264984453258) (lf 963862689703706652) (lf 102264984453258) (lf 102264984453258)) (node (lf 48933703852101) (lf 7822257255745224917044) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407076245678) (lf 1080976069211586636) (lf 131407076245678) (lf 131407076245678)) (node (lf 123156577706080) (lf 8191048000041778364428) (lf 123156577706080) (lf 123156577706080)))) (node (node (node (lf 1597579) (lf 9060515912) (lf 7674638250666331865110) (lf 1597579)) (node (lf 97318121808009) (lf 94569275015212) (lf 97318121808009) (lf 97318121808009)) (node (lf 1080978823360118928) (lf 1080969471201902646) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3227925) (lf 1130496974085505032) (lf 3227925) (lf 3227925))) (node (node (lf 9961593097067841011718) (lf 702645109585575960) (lf 7453367402570055188518) (lf 9961593097067841011718)) (node (lf 132503030849705) (lf 116559507570772) (lf 132503030849705) (lf 132503030849705)) (node (lf 14564368537) (lf 954865382698156090) (lf 14564368537) (lf 14564368537)) (node (lf 3178833) (lf 1130517866820010022) (lf 3178833) (lf 3178833))) (node (node (lf 6641530511650192507012) (lf 864774699795087384) (lf 8781650092559614853200) (lf 6641530511650192507012)) (node (lf 1126004372998013082) (lf 1080958476085690412) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 13208400242012188368934) (lf 954875276826345544) (lf 13208400242012188368934) (lf 13208400242012188368934)) (node (lf 810731504870522904) (lf 7453223270889304653832) (lf 810731504870522904) (lf 810731504870522904))) (node (node (lf 990878240020267148) (lf 7896017197248293535772) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829979607107) (lf 98962757976116) (lf 58829979607107) (lf 58829979607107)) (node (lf 974931) (lf 116556689080404) (lf 974931) (lf 974931)) (node (lf 954857688331354156) (lf 7969786150348663422988) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 13221568645) (lf 1008922874092453972) (lf 122055857782806) (lf 13221568645)) (node (lf 10994736881380117200906) (lf 98967321657396) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 48933972254741) (lf 1080976068271767606) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178789) (lf 16845471756) (lf 3178789) (lf 3178789))) (node (node (lf 5435957257) (lf 1035920283473330200) (lf 7969849217236121141290) (lf 5435957257)) (node (lf 1466419) (lf 11275321434) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 102263037919290) (lf 1826911) (lf 1826911)) (node (lf 3490139) (lf 1130525564072607792) (lf 3490139) (lf 3490139))) (node (node (lf 1253401) (lf 8486457120597125791768) (lf 1253401) (lf 1253401)) (node (lf 12886466734) (lf 8486466138791496826924) (lf 12886466734) (lf 12886466734)) (node (lf 132506789404841) (lf 123151745499208) (lf 132506789404841) (lf 132506789404841)) (node (lf 1008889885857349643) (lf 7453340364479616499720) (lf 1008889885857349643) (lf 1008889885857349643))) (node (node (lf 123158188490904) (lf 8264979100320919928860) (lf 123158188490904) (lf 123158188490904)) (node (lf 121510062301387) (lf 954862084163272756) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523800679) (lf 8855446079352376918102) (lf 8523800679) (lf 8523800679)) (node (lf 98962086723595) (lf 7969732111551181389844) (lf 98962086723595) (lf 98962086723595)))) (node (node (node (lf 79791760533807327459983364) (lf 117657073336406) (lf 7969849208440028119066) (lf 79791760533807327459983364)) (node (lf 97318390292645) (lf 864793394311331898) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106587159) (lf 117656200593462) (lf 48934106587159) (lf 48934106587159)) (node (lf 3260721) (lf 1130494776001740822) (lf 3260721) (lf 3260721))) (node (node (lf 10134659219) (lf 7822230218754297856024) (lf 107764890763326) (lf 10134659219)) (node (lf 1387137825643986964) (lf 810742495758942252) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967029966) (lf 7896161332227578953792) (lf 14967029966) (lf 14967029966)) (node (lf 3391851) (lf 1130517869235929162) (lf 3391851) (lf 3391851))) (node (node (lf 14563877013) (lf 1008889886126374936) (lf 14563877013) (lf 14563877013)) (node (lf 1613893) (lf 1080958476085968940) (lf 1613893) (lf 1613893)) (node (lf 827437) (lf 8486466156383682871372) (lf 827437) (lf 827437)) (node (lf 85767946993675) (lf 8781559980984648679432) (lf 85767946993675) (lf 85767946993675))) (node (node (lf 1351717) (lf 954848890023739420) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 1008905279289163828) (lf 6376005711) (lf 6376005711)) (node (lf 2056413) (lf 7114358874) (lf 2056413) (lf 2056413)) (node (lf 123154362794038) (lf 7969876226739257507860) (lf 123154362794038) (lf 123154362794038))))) (node (node (node (node (lf 548899) (lf 1008911876090232843) (lf 7453232285785140805654) (lf 548899)) (node (lf 1324114369164140550) (lf 85770363502620) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 101553310987325458780586000) (lf 1035930175722176566) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178765) (lf 131948912394340) (lf 3178765) (lf 3178765))) (node (node (lf 81000833945388945089052676) (lf 9329000548) (lf 7453250308979743342630) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 11275026504) (lf 1450033) (lf 1450033)) (node (lf 48934106505241) (lf 131949851967542) (lf 48934106505241) (lf 48934106505241)) (node (lf 3408193) (lf 1130525562596212762) (lf 3408193) (lf 3408193))) (node (node (lf 99516339626131) (lf 83571339870232) (lf 8191327254005001420868) (lf 99516339626131)) (node (lf 171528109342744) (lf 837764094731173932) (lf 171528109342744) (lf 171528109342744)) (node (lf 15504007331) (lf 8486511185782886891584) (lf 15504007331) (lf 15504007331)) (node (lf 3408255) (lf 7969660047360073564168) (lf 3408255) (lf 3408255))) (node (node (lf 156132597514252) (lf 1035920283741765660) (lf 156132597514252) (lf 156132597514252)) (node (lf 48933166948361) (lf 864790089333997620) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856913457) (lf 8855401042256591503444) (lf 62129856913457) (lf 62129856913457)) (node (lf 11275427946) (lf 7231871351402665394188) (lf 11275427946) (lf 11275427946)))) (node (node (node (lf 7158066364012550996100) (lf 963882476215304203) (lf 7453340372176197894166) (lf 7158066364012550996100)) (node (lf 792726454291169416) (lf 94569275146284) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1728595) (lf 117653516124214) (lf 1728595) (lf 1728595)) (node (lf 3277079) (lf 1130514566271811592) (lf 3277079) (lf 3277079))) (node (node (lf 1695889) (lf 702645111867277336) (lf 114360350015526) (lf 1695889)) (node (lf 132503030833321) (lf 116559507701844) (lf 132503030833321) (lf 132503030833321)) (node (lf 1558297154224275530) (lf 963872583295090746) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3424597) (lf 1130507971483648042) (lf 3424597) (lf 3424597))) (node (node (lf 7822230220957683957892) (lf 1008889885857742872) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738356244535) (lf 8486421102795223040044) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407277777063) (lf 1035940071326974024) (lf 131407277777063) (lf 131407277777063)) (node (lf 837753102903230488) (lf 7969741112153366380552) (lf 837753102903230488) (lf 837753102903230488))) (node (node (lf 4228112407) (lf 8486313007608072929308) (lf 4228112407) (lf 4228112407)) (node (lf 99740291233317385788735498) (lf 7896125296833490157620) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1666396739890462770) (lf 1080980466318524500) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 94567328858156) (lf 7674755338759085572108) (lf 94567328858156) (lf 94567328858156)))) (node (node (node (lf 11074183301) (lf 117656804606038) (lf 8560199059796312801302) (lf 11074183301)) (node (lf 783720904639398026) (lf 105564391079990) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1531272257522401300) (lf 1008922871206674486) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211559) (lf 1130485979774369812) (lf 3211559) (lf 3211559))) (node (node (lf 11879456909) (lf 6641602569237720039448) (lf 118758665027626) (lf 11879456909)) (node (lf 3691405331) (lf 123156577632352) (lf 3691405331) (lf 3691405331)) (node (lf 69825498701911) (lf 1080966172667363386) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375457) (lf 1130517868430622782) (lf 3375457) (lf 3375457))) (node (node (lf 1677910025) (lf 963853889181499416) (lf 1677910025) (lf 1677910025)) (node (lf 175926223028272) (lf 94566456442924) (lf 175926223028272) (lf 175926223028272)) (node (lf 7449960523) (lf 123153758814280) (lf 7449960523) (lf 7449960523)) (node (lf 83571944439832) (lf 7453367386077380771848) (lf 83571944439832) (lf 83571944439832))) (node (node (lf 2617548835) (lf 864776897476165660) (lf 2617548835) (lf 2617548835)) (node (lf 121509793849485) (lf 8265105214304626065460) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986798647) (lf 1080981565830103126) (lf 7986798647) (lf 7986798647)) (node (lf 98965375500340) (lf 7969741118750436147220) (lf 98965375500340) (lf 98965375500340)))) (node (node (node (lf 6198790635083801870468) (lf 7114276875) (lf 118757591285786) (lf 6198790635083801870468)) (node (lf 792728653582860428) (lf 1035930180151722042) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12618104419557713788950) (lf 7114276918) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3522869) (lf 16845553686) (lf 3522869) (lf 3522869))) (node (node (lf 10403111059) (lf 8486313005409049673752) (lf 114361960628286) (lf 10403111059)) (node (lf 12148048020) (lf 810742497637990444) (lf 12148048020) (lf 12148048020)) (node (lf 1585320401457315920) (lf 8486457142587358347328) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3539307) (lf 1130525566220091472) (lf 3539307) (lf 3539307))) (node (node (lf 1269787) (lf 1008889887871205400) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 864790088797044788) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826572574827) (lf 112157300310092) (lf 69826572574827) (lf 69826572574827)) (node (lf 85769020735499) (lf 8781650052977196253192) (lf 85769020735499) (lf 85769020735499))) (node (node (lf 10773348927598900822020) (lf 8265105201110486532124) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7449862223) (lf 1035926877187637300) (lf 7449862223) (lf 7449862223)) (node (lf 1720444884563640382) (lf 1080990361923141722) (lf 1720444884563640382) (lf 1720444884563640382)) (node (lf 126452897726518) (lf 114359142055956) (lf 126452897726518) (lf 126452897726518))))) (node (node (node (node (lf 1204357) (lf 112159246352456) (lf 8781397859094644441110) (lf 1204357)) (node (lf 1035923583082487942) (lf 1080949679992946716) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 101553901350691461164236816) (lf 918839882200645686) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3326221) (lf 1080990362862747750) (lf 3326221) (lf 3326221))) (node (node (lf 112711552835717) (lf 9060728932) (lf 7674638259462424887334) (lf 112711552835717)) (node (lf 1369129474381414416) (lf 11275321416) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 53332287234073) (lf 8265006138411358617658) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178821) (lf 1130507971080994852) (lf 3178821) (lf 3178821))) (node (node (lf 117108525703317) (lf 837753100688637976) (lf 127557308317776) (lf 117108525703317)) (node (lf 32439015923739) (lf 837764097147093036) (lf 32439015923739) (lf 32439015923739)) (node (lf 57731139018789) (lf 1035933474257403968) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539327) (lf 7453160220494521352200) (lf 3539327) (lf 3539327))) (node (node (lf 10537361549) (lf 774704904525938716) (lf 10537361549) (lf 10537361549)) (node (lf 57729796874249) (lf 8486367063997741006900) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507192074449) (lf 1080980466318393428) (lf 132507192074449) (lf 132507192074449)) (node (lf 94567328563244) (lf 93467883945996) (lf 94567328563244) (lf 94567328563244)))) (node (node (node (lf 4630585349) (lf 112156897542155) (lf 8781505945485701529622) (lf 4630585349)) (node (lf 1044931881915957384) (lf 98967321378868) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6107619411) (lf 7114129462) (lf 6107619411) (lf 6107619411)) (node (lf 3244315) (lf 1130534357481406472) (lf 3244315) (lf 3244315))) (node (node (lf 1695879) (lf 810740302104395800) (lf 7969903258232626429990) (lf 1695879)) (node (lf 106114751733905) (lf 117659019280470) (lf 106114751733905) (lf 106114751733905)) (node (lf 12765570287405265141786) (lf 102263037837370) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3359063) (lf 1130517867088445482) (lf 3359063) (lf 3359063))) (node (node (lf 84022336846697872777953286) (lf 1080947480969412632) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216705567) (lf 7896161321232462676012) (lf 69823216705567) (lf 69823216705567)) (node (lf 1108013067185963174) (lf 116555346772040) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 954846692946640920) (lf 93467615510536) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 15100780697) (lf 864776894657511452) (lf 15100780697) (lf 15100780697)) (node (lf 112163810721930) (lf 918833287144243252) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023603) (lf 117654455795798) (lf 2023603) (lf 2023603)) (node (lf 94567329153068) (lf 5682272796012252938260) (lf 94567329153068) (lf 94567329153068)))) (node (node (node (lf 73735) (lf 1008923970718318603) (lf 6272640667264605274138) (lf 73735)) (node (lf 1417261) (lf 117659019165750) (lf 1417261) (lf 1417261)) (node (lf 119311307415701) (lf 1080980466318344246) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162411) (lf 1130500273425743892) (lf 3162411) (lf 3162411))) (node (node (lf 14026940553) (lf 8264916047727113371672) (lf 7969849220534656024624) (lf 14026940553)) (node (lf 12148170915) (lf 11275321444) (lf 12148170915) (lf 12148170915)) (node (lf 69825364451407) (lf 963875879145504832) (lf 69825364451407) (lf 69825364451407)) (node (lf 3514795) (lf 1130534361105285182) (lf 3514795) (lf 3514795))) (node (node (lf 5972893717) (lf 8855401009271242670104) (lf 5972893717) (lf 5972893717)) (node (lf 5033730115) (lf 1008900882987483180) (lf 5033730115) (lf 5033730115)) (node (lf 925803) (lf 131948912394312) (lf 925803) (lf 925803)) (node (lf 810733698323546123) (lf 114358336749576) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 11476967587) (lf 1035913683047874588) (lf 11476967587) (lf 11476967587)) (node (lf 121509793800333) (lf 8855401024664405458996) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781975) (lf 1080981565830152278) (lf 16577781975) (lf 16577781975)) (node (lf 105557411676171) (lf 7969786154746709934100) (lf 105557411676171) (lf 105557411676171)))) (node (node (node (lf 756688309946753158) (lf 9329164378) (lf 7453250307880231714852) (lf 756688309946753158)) (node (lf 96768634421388) (lf 954868685393788992) (lf 96768634421388) (lf 96768634421388)) (node (lf 1108007568621101266) (lf 1035951066443415606) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3277113) (lf 1130525562327777302) (lf 3277113) (lf 3277113))) (node (node (lf 14161240211) (lf 837753097467379736) (lf 130854635290686) (lf 14161240211)) (node (lf 4228309015) (lf 864785690750533676) (lf 4228309015) (lf 4228309015)) (node (lf 15101321433) (lf 963875879414054976) (lf 15101321433) (lf 15101321433)) (node (lf 3359091) (lf 5682227753418909384712) (lf 3359091) (lf 3359091))) (node (node (lf 32437673615379) (lf 1035911485635477528) (lf 32437673615379) (lf 32437673615379)) (node (lf 97926681079912863791333380) (lf 963869282075590708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030076833871) (lf 1035940071327170636) (lf 61030076833871) (lf 61030076833871)) (node (lf 98967321894964) (lf 7674512144379207122956) (lf 98967321894964) (lf 98967321894964))) (node (node (lf 99517145063557) (lf 8855401011470265925660) (lf 99517145063557) (lf 99517145063557)) (node (lf 14966972619) (lf 1035926877456089140) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 131949851967578) (lf 3195139) (lf 3195139)) (node (lf 864793387331960843) (lf 7969903248337021779988) (lf 864793387331960843) (lf 864793387331960843))))) (node (node (node (node (lf 1335431) (lf 6040387595) (lf 7453250300183650320406) (lf 1335431)) (node (lf 128104447402149) (lf 94569274720300) (lf 128104447402149) (lf 128104447402149)) (node (lf 132506252353741) (lf 1008911876090232886) (lf 132506252353741) (lf 132506252353741)) (node (lf 3260687) (lf 1130485978969063432) (lf 3260687) (lf 3260687))) (node (node (lf 7527046280383705464964) (lf 131950724382826) (lf 8191210143922015158310) (lf 7527046280383705464964)) (node (lf 97318524526761) (lf 1008918477992099916) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709622509721) (lf 1008908577555415098) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195211) (lf 1130500274633703462) (lf 3195211) (lf 3195211))) (node (node (lf 99516339626117) (lf 8265006119719660945432) (lf 130856380121176) (lf 99516339626117)) (node (lf 1414162721943142426) (lf 864785693569187884) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 61029808365607) (lf 8855473088855513284672) (lf 61029808365607) (lf 61029808365607)) (node (lf 92369178386456) (lf 84671522357256) (lf 92369178386456) (lf 92369178386456))) (node (node (lf 10537312397) (lf 7084360458003596869660) (lf 10537312397) (lf 10537312397)) (node (lf 1663051) (lf 918833285130944564) (lf 1663051) (lf 1663051)) (node (lf 132507124957392) (lf 8855446078252865290324) (lf 132507124957392) (lf 132507124957392)) (node (lf 94562832187403) (lf 8191120057635816423436) (lf 94562832187403) (lf 94562832187403)))) (node (node (node (lf 4630683653) (lf 112159515197516) (lf 7969876227838769135638) (lf 4630683653)) (node (lf 10994520700901422022666) (lf 98967321526324) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14295916691) (lf 1008918473160097846) (lf 14295916691) (lf 14295916691)) (node (lf 3391773) (lf 1130494775330652172) (lf 3391773) (lf 3391773))) (node (node (lf 1140957193) (lf 954855490180513816) (lf 8191291208715307974694) (lf 1140957193)) (node (lf 8855301943827497320616) (lf 123156577386586) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832804045) (lf 1008908579568877626) (lf 14832804045) (lf 14832804045)) (node (lf 3490135) (lf 1130507971886301232) (lf 3490135) (lf 3490135))) (node (node (lf 83573018345606) (lf 918817893578801176) (lf 83573018345606) (lf 83573018345606)) (node (lf 106115691405487) (lf 954857686116761644) (lf 106115691405487) (lf 106115691405487)) (node (lf 62129454243941) (lf 117654455763016) (lf 62129454243941) (lf 62129454243941)) (node (lf 963853892469833752) (lf 96766150443016) (lf 963853892469833752) (lf 963853892469833752))) (node (node (lf 15101075609) (lf 85768618295324) (lf 15101075609) (lf 15101075609)) (node (lf 44535388921869) (lf 954862083089530932) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 117656200626262) (lf 1859763) (lf 1859763)) (node (lf 954862082686615563) (lf 7674521155976508391444) (lf 954862082686615563) (lf 954862082686615563)))) (node (node (node (lf 1237127) (lf 117657073172566) (lf 7453250302382673575962) (lf 1237127)) (node (lf 24741897609229) (lf 126455112319030) (lf 24741897609229) (lf 24741897609229)) (node (lf 972894631594852500) (lf 117654455762998) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3309867) (lf 1130525562193559572) (lf 3309867) (lf 3309867))) (node (node (lf 1204243) (lf 810731499434704920) (lf 114361021104176) (lf 1204243)) (node (lf 1482805) (lf 131952670539882) (lf 1482805) (lf 1482805)) (node (lf 123160269340878) (lf 918839883140268096) (lf 123160269340878) (lf 123160269340878)) (node (lf 3408231) (lf 16846094424) (lf 3408231) (lf 3408231))) (node (node (lf 10268893321) (lf 1035911484024766488) (lf 10268893321) (lf 10268893321)) (node (lf 15235326147) (lf 94566456524844) (lf 15235326147) (lf 15235326147)) (node (lf 925797) (lf 8486457149184428113996) (lf 925797) (lf 925797)) (node (lf 85766739034123) (lf 130851011411976) (lf 85766739034123) (lf 85766739034123))) (node (node (lf 12013854883) (lf 918820093004709916) (lf 12013854883) (lf 12013854883)) (node (lf 990904631520952460) (lf 1035926877187555380) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2015448) (lf 1035951066443415642) (lf 2015448) (lf 2015448)) (node (lf 116557292929078) (lf 7969849205141493235732) (lf 116557292929078) (lf 116557292929078)))) (node (node (node (lf 614411) (lf 123154631311456) (lf 7969849213937586257956) (lf 614411)) (node (lf 16040468655) (lf 105564391374912) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568621101206) (lf 7114358838) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3506491) (lf 1130496975293464602) (lf 3506491) (lf 3506491))) (node (node (lf 46731190542357) (lf 954846689523843096) (lf 8781560010671462629438) (lf 46731190542357)) (node (lf 4362526773) (lf 963864884029079596) (lf 4362526773) (lf 4362526773)) (node (lf 15101305041) (lf 963875881829974080) (lf 15101305041) (lf 15101305041)) (node (lf 3506547) (lf 7453115184498247565320) (lf 3506547) (lf 3506547))) (node (node (lf 85232590957989897410068490) (lf 810740302372831260) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 954875284410613892) (lf 1035926877187260468) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131957436235982) (lf 1035940071595622476) (lf 131957436235982) (lf 131957436235982)) (node (lf 105564391661632) (lf 6272586616372495335436) (lf 105564391661632) (lf 105564391661632))) (node (node (lf 774711505958748292) (lf 1008892085149630492) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1712209) (lf 1080962875072053300) (lf 1712209) (lf 1712209)) (node (lf 3318163) (lf 123153758847072) (lf 3318163) (lf 3318163)) (node (lf 102263910252602) (lf 8781695095570539806740) (lf 102263910252602) (lf 102263910252602)))))) (node (node (node (node (node (lf 548869) (lf 105562176553024) (lf 7453223278585886048278) (lf 548869)) (node (lf 56628540137507) (lf 1035913683048103964) (lf 56628540137507) (lf 56628540137507)) (node (lf 62128917192781) (lf 102260621656118) (lf 62128917192781) (lf 62128917192781)) (node (lf 3260681) (lf 126450951569508) (lf 3260681) (lf 3260681))) (node (node (lf 1155085) (lf 126452897726564) (lf 118758262374436) (lf 1155085)) (node (lf 16040452263) (lf 112161460944968) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603545) (lf 126452293746742) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277119) (lf 1130514567479771162) (lf 3277119) (lf 3277119))) (node (node (lf 83418980732527781374738436) (lf 1035911484024471576) (lf 127556503011396) (lf 83418980732527781374738436)) (node (lf 171528109342772) (lf 1080958476085542956) (lf 171528109342772) (lf 171528109342772)) (node (lf 6913024067) (lf 1080969471202115648) (lf 6913024067) (lf 6913024067)) (node (lf 3416479) (lf 81372987424776) (lf 3416479) (lf 3416479))) (node (node (lf 1286173) (lf 92369446453276) (lf 1286173) (lf 1286173)) (node (lf 57729796874309) (lf 8264979113515059462196) (lf 57729796874309) (lf 57729796874309)) (node (lf 1974385) (lf 963886875201421396) (lf 1974385) (lf 1974385)) (node (lf 11275395172) (lf 8781343810401557757964) (lf 11275395172) (lf 11275395172)))) (node (node (node (lf 1335443) (lf 126452897726536) (lf 8781442895090918227990) (lf 1335443)) (node (lf 128104984289445) (lf 1008900885806055468) (lf 128104984289445) (lf 128104984289445)) (node (lf 8855446076609906966672) (lf 105561572507702) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3162391) (lf 1130500272620437512) (lf 3162391) (lf 3162391))) (node (node (lf 1187979) (lf 8264843990133075312664) (lf 7674728331454972461094) (lf 1187979)) (node (lf 132504104607919) (lf 1008922876038611028) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101272217) (lf 954865384040333370) (lf 15101272217) (lf 15101272217)) (node (lf 3342673) (lf 1130525563401519142) (lf 3342673) (lf 3342673))) (node (node (lf 7822122132367603810436) (lf 918817891968155672) (lf 8781650096957661364312) (lf 7822122132367603810436)) (node (lf 1126002723126591642) (lf 7896125292435443646508) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 13208400242012121219110) (lf 963882476215304264) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 83571943850008) (lf 6272640657369000624136) (lf 83571943850008) (lf 83571943850008))) (node (node (lf 2080595991) (lf 810733700873879580) (lf 2080595991) (lf 2080595991)) (node (lf 99739700883462732043010058) (lf 1035926877187407924) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974899) (lf 1035944469642133588) (lf 974899) (lf 974899)) (node (lf 963864887317676076) (lf 7453340366678639755276) (lf 963864887317676076) (lf 963864887317676076)))) (node (node (node (lf 10000375941) (lf 1035944471588290644) (lf 127553416003606) (lf 10000375941)) (node (lf 96218878664867) (lf 1080962877890625588) (lf 96218878664867) (lf 96218878664867)) (node (lf 1531272257522516036) (lf 112158642372662) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227941) (lf 1130514566540247052) (lf 3227941) (lf 3227941))) (node (node (lf 5436219409) (lf 92369178148888) (lf 107763548586026) (lf 5436219409)) (node (lf 3691421747) (lf 123156577419360) (lf 3691421747) (lf 3691421747)) (node (lf 53332690034775) (lf 1035930175990972474) (lf 53332690034775) (lf 53332690034775)) (node (lf 3539291) (lf 1130534360165761072) (lf 3539291) (lf 3539291))) (node (node (lf 13745439023113) (lf 954846691000483864) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819316910) (lf 94564711612460) (lf 12819316910) (lf 12819316910)) (node (lf 15638257833) (lf 8456454216) (lf 15638257833) (lf 15638257833)) (node (lf 83571944226840) (lf 7674701293364533772296) (lf 83571944226840) (lf 83571944226840))) (node (node (lf 123158188490896) (lf 837755299309240348) (lf 123158188490896) (lf 123158188490896)) (node (lf 114912724082829) (lf 8855392017465150701620) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800663) (lf 1008923972731666518) (lf 8523800663) (lf 8523800663)) (node (lf 98962757812235) (lf 91269397528596) (lf 98962757812235) (lf 98962757812235)))) (node (node (node (lf 9740205138888510980100) (lf 123151745499147) (lf 8191210137324945391642) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 963872586113663034) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775720983) (lf 123151745499190) (lf 52232775720983) (lf 52232775720983)) (node (lf 3375413) (lf 1130496975025029142) (lf 3375413) (lf 3375413))) (node (node (lf 10403094675) (lf 7896017195049270280216) (lf 7453367415764194721854) (lf 10403094675)) (node (lf 12148162724) (lf 7896017206044386557996) (lf 12148162724) (lf 12148162724)) (node (lf 1843297) (lf 954868680159297600) (lf 1843297) (lf 1843297)) (node (lf 3441003) (lf 1130525565817438282) (lf 3441003) (lf 3441003))) (node (node (lf 119307280490633) (lf 8486511163792654336024) (lf 119307280490633) (lf 119307280490633)) (node (lf 55530236715075) (lf 94566456573996) (lf 55530236715075) (lf 55530236715075)) (node (lf 630829) (lf 963882478899740748) (lf 630829) (lf 630829)) (node (lf 1008892087766876188) (lf 8191291192222633558024) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 55528894341157) (lf 8855392004271011168284) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449747535) (lf 8486511179185817124916) (lf 7449747535) (lf 7449747535)) (node (lf 2048220) (lf 131948912345178) (lf 2048220) (lf 2048220)) (node (lf 123151745204235) (lf 8191237155624174780436) (lf 123151745204235) (lf 123151745204235))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105559827677195) (lf 7969741119849947774998) (lf 77978150488493595035746308)) (node (lf 783718705347707014) (lf 1035913683316555804) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 101553901283135817486237712) (lf 102261695397942) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3195149) (lf 8456585316) (lf 3195149) (lf 3195149))) (node (node (lf 81000834017446539126980612) (lf 131950455947364) (lf 7231916401692590342182) (lf 81000834017446539126980612)) (node (lf 35737416605713) (lf 123156577386568) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287332425) (lf 7822284280641524072506) (lf 53332287332425) (lf 53332287332425)) (node (lf 3506497) (lf 1130534358689366042) (lf 3506497) (lf 3506497))) (node (node (lf 117108525670547) (lf 7084387477402337886232) (lf 8781623064364780814404) (lf 117108525670547)) (node (lf 171528109326360) (lf 837764095402262572) (lf 171528109326360) (lf 171528109326360)) (node (lf 126459072495778) (lf 1008911876761583680) (lf 126459072495778) (lf 126459072495778)) (node (lf 3441023) (lf 7010438362724686807048) (lf 3441023) (lf 3441023))) (node (node (lf 1279038238836817932) (lf 92369446584348) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729259970569) (lf 7822284277342989189172) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856716849) (lf 963886876946251860) (lf 62129856716849) (lf 62129856716849)) (node (lf 131952670728304) (lf 7453232280287582666764) (lf 131952670728304) (lf 131952670728304)))) (node (node (node (lf 872488965) (lf 112156226453515) (lf 7969849206241004863510) (lf 872488965)) (node (lf 1044931881915957412) (lf 94569275310124) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5839167571) (lf 6040387638) (lf 5839167571) (lf 5839167571)) (node (lf 3293463) (lf 1130517864806744072) (lf 3293463) (lf 3293463))) (node (node (lf 1433739) (lf 8855139800492854706200) (lf 118758396592166) (lf 1433739)) (node (lf 106114751766673) (lf 116559507865684) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558297154224275482) (lf 1008908577555562554) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3473749) (lf 1130511270018580522) (lf 3473749) (lf 3473749))) (node (node (lf 7822230220957885309060) (lf 83569595187224) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 69823350956091) (lf 918828889097732140) (lf 69823350956091) (lf 69823350956091)) (node (lf 1108016365787996386) (lf 112157300195400) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 83571943997464) (lf 8191102041038283653128) (lf 83571943997464) (lf 83571943997464))) (node (node (lf 6375596055) (lf 810733701947621404) (lf 6375596055) (lf 6375596055)) (node (lf 113813212455107) (lf 918833286070501428) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056439) (lf 116556689129556) (lf 2056439) (lf 2056439)) (node (lf 1008900883859898412) (lf 7969903243938975268876) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 13221666949) (lf 117653784674315) (lf 8191291199919214952470) (lf 13221666949)) (node (lf 837765199746654346) (lf 11274879030) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 119311307530389) (lf 116554944118838) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227943) (lf 1130488178797658132) (lf 3227943) (lf 3227943))) (node (node (lf 14026940557) (lf 7084324427007554584600) (lf 7674755355251759988778) (lf 14026940557)) (node (lf 3959840803) (lf 126455112319076) (lf 3959840803) (lf 3959840803)) (node (lf 53332690001951) (lf 102263037968442) (lf 53332690001951) (lf 53332690001951)) (node (lf 3408225) (lf 1130522266477199422) (lf 3408225) (lf 3408225))) (node (node (lf 48929945346057) (lf 8265105198911463276568) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575601) (lf 1008900881242652716) (lf 12953575601) (lf 12953575601)) (node (lf 7181262891) (lf 7114358856) (lf 7181262891) (lf 7181262891)) (node (lf 83572212875288) (lf 7674728314962298044424) (lf 83572212875288) (lf 83572212875288))) (node (node (lf 2885984291) (lf 954848888547246108) (lf 2885984291) (lf 2885984291)) (node (lf 121510062301381) (lf 963869283015376948) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986667575) (lf 117656200708182) (lf 7986667575) (lf 7986667575)) (node (lf 98964502642699) (lf 7453250299084138692628) (lf 98964502642699) (lf 98964502642699)))) (node (node (node (lf 684626317392527492) (lf 9329000538) (lf 7969903251635556663322) (lf 684626317392527492)) (node (lf 96768634470564) (lf 102265856540730) (lf 96768634470564) (lf 96768634470564)) (node (lf 12618104422856315822102) (lf 131948912263222) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3178809) (lf 1130514567211335702) (lf 3178809) (lf 3178809))) (node (node (lf 12013723795) (lf 810731502924365848) (lf 118760007204926) (lf 12013723795)) (node (lf 4228309043) (lf 810742498040643628) (lf 4228309043) (lf 4228309043)) (node (lf 193520556769360) (lf 954868681233039424) (lf 193520556769360) (lf 193520556769360)) (node (lf 3285391) (lf 1130534362313244752) (lf 3285391) (lf 3285391))) (node (node (lf 32437673631771) (lf 83569998069784) (lf 32437673631771) (lf 32437673631771)) (node (lf 55530505183301) (lf 98960878780468) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129856929871) (lf 112158642487372) (lf 62129856929871) (lf 62129856929871)) (node (lf 85771235967004) (lf 7231790286609372577804) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 99517145063587) (lf 963856088875843612) (lf 99517145063587) (lf 99517145063587)) (node (lf 14027448523) (lf 98963160858676) (lf 14027448523) (lf 14027448523)) (node (lf 1720444884563509310) (lf 126452293746778) (lf 1720444884563509310) (lf 1720444884563509310)) (node (lf 131950455947318) (lf 118757188632596) (lf 131950455947318) (lf 131950455947318))))) (node (node (node (node (lf 1335429) (lf 116557292929096) (lf 6494019608349008805910) (lf 1335429)) (node (lf 1035923583015338118) (lf 85770363551772) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123709085573325) (lf 954868679756480566) (lf 123709085573325) (lf 123709085573325)) (node (lf 3162383) (lf 131949851967594) (lf 3162383) (lf 3162383))) (node (node (lf 112711552966797) (lf 126450951569419) (lf 104464745218086) (lf 112711552966797)) (node (lf 1369155863667154988) (lf 954875282463555660) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 123709622509781) (lf 864793389747929146) (lf 123709622509781) (lf 123709622509781)) (node (lf 3408201) (lf 16845668388) (lf 3408201) (lf 3408201))) (node (node (lf 99516071190661) (lf 837753102030815256) (lf 130855843250256) (lf 99516071190661)) (node (lf 1414164371814629418) (lf 864785691287486508) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 13134550210374361710628) (lf 105560230625344) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 9060286475) (lf 7674521149379438624776) (lf 9060286475) (lf 9060286475))) (node (node (lf 14832345243) (lf 8486276978811053899804) (lf 14832345243) (lf 14832345243)) (node (lf 57730333745161) (lf 864790091615698996) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192074417) (lf 116556688998484) (lf 132507192074417) (lf 132507192074417)) (node (lf 837764092583575559) (lf 7453250294686092181516) (lf 837764092583575559) (lf 837764092583575559)))) (node (node (node (lf 1409392645) (lf 112159514984524) (lf 107762206408726) (lf 1409392645)) (node (lf 1044931881915941000) (lf 918833291304992820) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6107586627) (lf 954875276826345526) (lf 6107586627) (lf 6107586627)) (node (lf 3277083) (lf 1130485979237498892) (lf 3277083) (lf 3277083))) (node (node (lf 1695919) (lf 92369177722904) (lf 8191264187117543702566) (lf 1695919)) (node (lf 132504104607913) (lf 1035945573314510934) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101305045) (lf 1008908577824047162) (lf 15101305045) (lf 15101305045)) (node (lf 3408215) (lf 1130525563669954602) (lf 3408215) (lf 3408215))) (node (node (lf 84023517438318590189256710) (lf 83571340017688) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11732417495893935570974) (lf 954857685043019820) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1108016365787996326) (lf 116556688949320) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 954846689523597323) (lf 7453250292487068925960) (lf 954846689523597323) (lf 954846689523597323))) (node (node (lf 12953297041) (lf 85766739247132) (lf 12953297041) (lf 12953297041)) (node (lf 113263322349706) (lf 8855355988668131672116) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056419) (lf 1035945568885227606) (lf 2056419) (lf 2056419)) (node (lf 98965106786356) (lf 7010438369321756573716) (lf 98965106786356) (lf 98965106786356)))) (node (node (node (lf 188423) (lf 1008923973604081750) (lf 7453232287984164061210) (lf 188423)) (node (lf 26941055131685) (lf 11275026486) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330671253) (lf 116556688949302) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195179) (lf 1130507970007253012) (lf 3195179) (lf 3195179))) (node (node (lf 1450129) (lf 774702705502683160) (lf 107763951239216) (lf 1450129)) (node (lf 12148170899) (lf 126455112351846) (lf 12148170899) (lf 12148170899)) (node (lf 69825364451359) (lf 105559827742784) (lf 69825364451359) (lf 69825364451359)) (node (lf 3375461) (lf 16845930564) (lf 3375461) (lf 3375461))) (node (node (lf 5972893705) (lf 963853891597418520) (lf 5972893705) (lf 5972893705)) (node (lf 11880144581317376901187) (lf 1035922479141126188) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 876645) (lf 8456585288) (lf 876645) (lf 876645)) (node (lf 85765531074571) (lf 118756383326216) (lf 85765531074571) (lf 85765531074571))) (node (node (lf 12013838499) (lf 85769021095964) (lf 12013838499) (lf 12013838499)) (node (lf 990906280989769924) (lf 963869284760207412) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16577798361) (lf 117656200757334) (lf 16577798361) (lf 16577798361)) (node (lf 9060286518) (lf 8191147083631627206676) (lf 9060286518) (lf 9060286518)))) (node (node (node (lf 106507) (lf 123154362826848) (lf 7969759141945038684196) (lf 106507)) (node (lf 11879702699) (lf 963875884648546368) (lf 11879702699) (lf 11879702699)) (node (lf 999917878962176150) (lf 1080987063388209206) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3359035) (lf 1130534358420930582) (lf 3359035) (lf 3359035))) (node (node (lf 1220629) (lf 864774695634255896) (lf 7674755366246876266558) (lf 1220629)) (node (lf 3691307031) (lf 94562832269356) (lf 3691307031) (lf 3691307031)) (node (lf 15101321425) (lf 963875880085143616) (lf 15101321425) (lf 15101321425)) (node (lf 3391859) (lf 6124949611188743929864) (lf 3391859) (lf 3391859))) (node (node (lf 50031738740763) (lf 1080947480969691160) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747289283) (lf 98962086740020) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826438324303) (lf 112157300392012) (lf 69826438324303) (lf 69826438324303)) (node (lf 11275395126) (lf 7231799293808627335180) (lf 11275395126) (lf 11275395126))) (node (node (lf 99517413499013) (lf 1008892084881145884) (lf 99517413499013) (lf 99517413499013)) (node (lf 16040714443) (lf 8855473082258443518004) (lf 16040714443) (lf 16040714443)) (node (lf 3219847) (lf 1035951066443448416) (lf 3219847) (lf 3219847)) (node (lf 102259413696523) (lf 8191291198819703324692) (lf 102259413696523) (lf 102259413696523))))) (node (node (node (node (lf 1597575) (lf 123154362794056) (lf 8191120063133374562326) (lf 1597575)) (node (lf 97318121824393) (lf 864785697729937452) (lf 97318121824393) (lf 97318121824393)) (node (lf 132505178579089) (lf 105559827677238) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293455) (lf 1130488177992351752) (lf 3293455) (lf 3293455))) (node (node (lf 7527046286980976582794) (lf 9329164394) (lf 8560145025396877279270) (lf 7527046286980976582794)) (node (lf 106114751783085) (lf 112161461141580) (lf 106114751783085) (lf 106114751783085)) (node (lf 14564384921) (lf 102263037689914) (lf 14564384921) (lf 14564384921)) (node (lf 3244363) (lf 1130507971215212582) (lf 3244363) (lf 3244363))) (node (node (lf 117108525670533) (lf 864774698050256920) (lf 127558247841886) (lf 117108525670533)) (node (lf 105015911276715) (lf 94564711465004) (lf 105015911276715) (lf 105015911276715)) (node (lf 13208400242012188368994) (lf 1035933475868033088) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 92369177477131) (lf 7453178234893030866952) (lf 92369177477131) (lf 92369177477131))) (node (node (lf 14832345237) (lf 810733699665920028) (lf 14832345237) (lf 14832345237)) (node (lf 50032947060803) (lf 954862082686779444) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507124957360) (lf 1035944469373681748) (lf 132507124957360) (lf 132507124957360)) (node (lf 94567328710700) (lf 8781415867995595816972) (lf 94567328710700) (lf 94567328710700)))) (node (node (node (lf 9463472261) (lf 963886874261880843) (lf 8191237156723686408214) (lf 9463472261)) (node (lf 10994736873683535806474) (lf 1008905283852566580) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14430134467) (lf 112156897542198) (lf 14430134467) (lf 14430134467)) (node (lf 3440925) (lf 1130496974353940492) (lf 3440925) (lf 3440925))) (node (node (lf 3288473613) (lf 963862689435271192) (lf 7453277332776530870314) (lf 3288473613)) (node (lf 8855234388183685070992) (lf 11275108442) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14832803997) (lf 1035930175722520634) (lf 14832803997) (lf 14832803997)) (node (lf 3359067) (lf 16845766704) (lf 3359067) (lf 3359067))) (node (node (lf 963853893275631750) (lf 8486421091800106762264) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105565935583406) (lf 8855392013067104190508) (lf 105565935583406) (lf 105565935583406)) (node (lf 57731273498697) (lf 117654858416200) (lf 57731273498697) (lf 57731273498697)) (node (lf 83571944144920) (lf 7453277314084833198088) (lf 83571944144920) (lf 83571944144920))) (node (node (lf 15101075601) (lf 1035913683047727132) (lf 15101075601) (lf 15101075601)) (node (lf 42336231399437) (lf 8265096207105371308084) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 1008923970986836054) (lf 1728691) (lf 1728691)) (node (lf 963869285364187188) (lf 7969669061156398088212) (lf 963869285364187188) (lf 963869285364187188)))) (node (node (node (lf 1368199) (lf 1080981567373705302) (lf 96767358402586) (lf 1368199)) (node (lf 3020251149) (lf 11275157558) (lf 3020251149) (lf 3020251149)) (node (lf 990909030104334484) (lf 1035945568885194806) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3178801) (lf 1130534358286712852) (lf 3178801) (lf 3178801))) (node (node (lf 1543675923) (lf 7084360455804573614104) (lf 118759067680816) (lf 1543675923)) (node (lf 3557187621) (lf 11275321450) (lf 3557187621) (lf 3557187621)) (node (lf 15034212566) (lf 918839883811356736) (lf 15034212566) (lf 15034212566)) (node (lf 3424615) (lf 16846143582) (lf 3424615) (lf 3424615))) (node (node (lf 14563877015) (lf 83569997987864) (lf 14563877015) (lf 14563877015)) (node (lf 14161633475) (lf 1035922479409578028) (lf 14161633475) (lf 14161633475)) (node (lf 925773) (lf 8855392030659290234956) (lf 925773) (lf 925773)) (node (lf 918820090991050763) (lf 7674755336560062316552) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 15235080355) (lf 8265096193911231774748) (lf 15235080355) (lf 15235080355)) (node (lf 990906280989720716) (lf 98963160776756) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16510681304) (lf 123152416637018) (lf 16510681304) (lf 16510681304)) (node (lf 117656804573238) (lf 107762072190996) (lf 117656804573238) (lf 117656804573238)))) (node (node (node (lf 1155211) (lf 1080987064931844192) (lf 107763145932836) (lf 1155211)) (node (lf 11745452199) (lf 1035933478686605376) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568553951382) (lf 131948912345142) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3522875) (lf 1130500273828397082) (lf 3522875) (lf 3522875))) (node (node (lf 46732801155093) (lf 963853888912801816) (lf 7969930293024530235454) (lf 46732801155093)) (node (lf 3691421721) (lf 94564040228908) (lf 3691421721) (lf 3691421721)) (node (lf 15101272273) (lf 1008911876090445888) (lf 15101272273) (lf 15101272273)) (node (lf 3252619) (lf 7674476113383164837896) (lf 3252619) (lf 3252619))) (node (node (lf 85772310036618) (lf 92369446158364) (lf 85772310036618) (lf 85772310036618)) (node (lf 112163408068740) (lf 98963160481844) (lf 112163408068740) (lf 112163408068740)) (node (lf 131957436235950) (lf 8855473095452583051340) (lf 131957436235950) (lf 131957436235950)) (node (lf 11275395144) (lf 7010456379322219577356) (lf 11275395144) (lf 11275395144))) (node (node (lf 810740302977712260) (lf 8486511165991677591580) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 62127843434573) (lf 864793387331960886) (lf 62127843434573) (lf 62127843434573)) (node (lf 3383707) (lf 8855473106447699329120) (lf 3383707) (lf 3383707)) (node (lf 102261292744715) (lf 7010456384819777716246) (lf 102261292744715) (lf 102261292744715)))))) (node (node (node (node (node (lf 286739) (lf 105559156588555) (lf 7010510428015306260502) (lf 286739)) (node (lf 1324087979878400006) (lf 85769021325340) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 62128917192777) (lf 1008908577555300406) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293449) (lf 1080990361923141732) (lf 3293449) (lf 3293449))) (node (node (lf 42334217805837) (lf 126450683117579) (lf 122056797306916) (lf 42334217805837)) (node (lf 16040583343) (lf 116559507521608) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348809) (lf 131948912394294) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309887) (lf 1130517866014703642) (lf 3309887) (lf 3309887))) (node (node (lf 99516071190675) (lf 83569997692952) (lf 130855037943876) (lf 99516071190675)) (node (lf 1405158271735988248) (lf 94566456148012) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 6913024035) (lf 105561572720704) (lf 6913024035) (lf 6913024035)) (node (lf 3359103) (lf 7453151213295266594824) (lf 3359103) (lf 3359103))) (node (node (lf 15944730714125) (lf 1008898685977493532) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120437257) (lf 837768493851426868) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584210993) (lf 8486466160781729382484) (lf 7584210993) (lf 7584210993)) (node (lf 126455112589414) (lf 7453223273088327909388) (lf 126455112589414) (lf 126455112589414)))) (node (node (node (lf 1597587) (lf 131950455947336) (lf 7231979443291280621590) (lf 1597587)) (node (lf 128104447385737) (lf 94569275097132) (lf 128104447385737) (lf 128104447385737)) (node (lf 1080987069898670224) (lf 112155286896694) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3211543) (lf 1130507969201946632) (lf 3211543) (lf 3211543))) (node (node (lf 1187975) (lf 702645111464624152) (lf 8191237165519779430438) (lf 1187975)) (node (lf 106114751766697) (lf 116559507652692) (lf 106114751766697) (lf 106114751766697)) (node (lf 1008925627905638552) (lf 963872580879171642) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3375445) (lf 1130534359494672422) (lf 3375445) (lf 3375445))) (node (node (lf 7822230220957885309074) (lf 954846689523990552) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9224227823600260169882) (lf 8265060173910305767468) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 131407277777123) (lf 112156226453576) (lf 131407277777123) (lf 131407277777123)) (node (lf 837753102634795032) (lf 91268592222216) (lf 837753102634795032) (lf 837753102634795032))) (node (node (lf 4228112411) (lf 8264952078723155656732) (lf 4228112411) (lf 4228112411)) (node (lf 99740291179273090748661770) (lf 98963160629300) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811091) (lf 8855473099850629562452) (lf 811091) (lf 811091)) (node (lf 963864887586111532) (lf 111060070252556) (lf 963864887586111532) (lf 963864887586111532)))) (node (node (node (lf 11074117765) (lf 1080980467862077524) (lf 7674755344256643710998) (lf 11074117765)) (node (lf 102816082665643) (lf 98967321821236) (lf 102816082665643) (lf 102816082665643)) (node (lf 1531272257522515988) (lf 963886874261880886) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3309861) (lf 1130517865075179532) (lf 3309861) (lf 3309861))) (node (node (lf 9731940489) (lf 1080956279747117080) (lf 111062083518506) (lf 9731940489)) (node (lf 3959857203) (lf 1035951070872649824) (lf 3959857203) (lf 3959857203)) (node (lf 69825498701915) (lf 8855473085556978401338) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211615) (lf 16845881406) (lf 3211615) (lf 3211615))) (node (node (lf 1677910037) (lf 8855392002071987912728) (lf 1677910037) (lf 1677910037)) (node (lf 1581121) (lf 1035922479141044268) (lf 1581121) (lf 1581121)) (node (lf 16175145129) (lf 123152013983816) (lf 16175145129) (lf 16175145129)) (node (lf 1035911486239457304) (lf 7969849198544423469064) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 123158188458128) (lf 8265006121918684200988) (lf 123158188458128) (lf 123158188458128)) (node (lf 121509793849541) (lf 954862085505450036) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523800631) (lf 1035945568885309526) (lf 8523800631) (lf 8523800631)) (node (lf 98965375451188) (lf 7453232284685629177876) (lf 98965375451188) (lf 98965375451188)))) (node (node (node (lf 9740205143286557491204) (lf 123154631229530) (lf 111061009776666) (lf 9740205143286557491204)) (node (lf 95119232770189) (lf 102265856409658) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104422856315822162) (lf 6711623734) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3391797) (lf 1130500273559961622) (lf 3391797) (lf 3391797))) (node (node (lf 12013707411) (lf 8264952076524132401176) (lf 7969876249829001691198) (lf 12013707411)) (node (lf 12148162708) (lf 810742496966901804) (lf 12148162708) (lf 12148162708)) (node (lf 1585320401457315920) (lf 8265096213702441074752) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457387) (lf 1130531063375659082) (lf 3457387) (lf 3457387))) (node (node (lf 14563877001) (lf 1008889886529028120) (lf 14563877001) (lf 14563877001)) (node (lf 46734412128323) (lf 1080958477025542188) (lf 46734412128323) (lf 46734412128323)) (node (lf 1957999) (lf 1008918473160212556) (lf 1957999) (lf 1957999)) (node (lf 85768618082315) (lf 8781587002582412951560) (lf 85768618082315) (lf 85768618082315))) (node (node (lf 10773132750418740527108) (lf 954848891365916700) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6375989323) (lf 1008905279691817012) (lf 6375989323) (lf 6375989323)) (node (lf 69826438225983) (lf 8456536154) (lf 69826438225983) (lf 69826438225983)) (node (lf 9060515894) (lf 8781532965983954173972) (lf 9060515894) (lf 9060515894))))) (node (node (node (node (lf 1106053) (lf 1080969472745799744) (lf 8191102048734865047574) (lf 1106053)) (node (lf 8486285992611741450374) (lf 8855473069064303984668) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 101553901350691461298487312) (lf 1080966172666970166) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3244301) (lf 131949851967588) (lf 3244301) (lf 3244301))) (node (node (lf 81000834017453136398098442) (lf 131948912345099) (lf 96768163708966) (lf 81000834017453136398098442)) (node (lf 62126769446957) (lf 11275108424) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287332377) (lf 7896071256936496496698) (lf 53332287332377) (lf 53332287332377)) (node (lf 3547567) (lf 1130494776941264932) (lf 3547567) (lf 3547567))) (node (node (lf 117110136283283) (lf 837753099614896152) (lf 118761215164496) (lf 117110136283283)) (node (lf 1531963) (lf 8486340038001930223660) (lf 1531963) (lf 1531963)) (node (lf 6778806341) (lf 8855446067257749012544) (lf 6778806341) (lf 6778806341)) (node (lf 3473791) (lf 7231799291609604079624) (lf 3473791) (lf 3473791))) (node (node (lf 156132597465100) (lf 92369446748188) (lf 156132597465100) (lf 156132597465100)) (node (lf 57730333810761) (lf 7896071253637961613364) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584161841) (lf 116554944168020) (lf 7584161841) (lf 7584161841)) (node (lf 11275395198) (lf 7010528436916257636364) (lf 11275395198) (lf 11275395198)))) (node (node (node (lf 1409359877) (lf 1008918473160097803) (lf 8191210135125922136086) (lf 1409359877)) (node (lf 8560081976655523119240) (lf 98967321231412) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6107603027) (lf 6711476278) (lf 6107603027) (lf 6107603027)) (node (lf 3162395) (lf 1130522262853320712) (lf 3162395) (lf 3162395))) (node (node (lf 1695883) (lf 702645113209454616) (lf 122056931524646) (lf 1695883)) (node (lf 132504104607917) (lf 117659019198550) (lf 132504104607917) (lf 132504104607917)) (node (lf 1558297154224209946) (lf 1035930175722438714) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3490133) (lf 16845717546) (lf 3490133) (lf 3490133))) (node (node (lf 1237015) (lf 1035911484024619032) (lf 1237015) (lf 1237015)) (node (lf 69823350956087) (lf 8855355984270085161004) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076870068535266394278) (lf 112158642372680) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 918817895927611416) (lf 8781397851398063046664) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 6375858207) (lf 8855247889082935050268) (lf 6375858207) (lf 6375858207)) (node (lf 927853687049044106) (lf 918833286741590068) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023651) (lf 1080980467258097748) (lf 2023651) (lf 2023651)) (node (lf 1035922481624170540) (lf 8191264172823892541452) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 13221798021) (lf 117657073041494) (lf 8781650060673777647638) (lf 13221798021)) (node (lf 837764100167843978) (lf 112161460944950) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510599237829) (lf 1035944469373550646) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260711) (lf 1130494775867523092) (lf 3260711) (lf 3260711))) (node (node (lf 1187977) (lf 7527046284777389129752) (lf 7969903260431649685546) (lf 1187977)) (node (lf 3959840787) (lf 11275157604) (lf 3959840787) (lf 3959840787)) (node (lf 52232909938767) (lf 1080966173606936634) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440993) (lf 1130525565012131902) (lf 3440993) (lf 3440993))) (node (node (lf 5972893719) (lf 963853889852588056) (lf 5972893719) (lf 5972893719)) (node (lf 12953567408) (lf 1008900881645305900) (lf 12953567408) (lf 12953567408)) (node (lf 61030076604459) (lf 131948912345160) (lf 61030076604459) (lf 61030076604459)) (node (lf 774704907143184412) (lf 8781532959386884407304) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 2886000675) (lf 1008892084880998428) (lf 2886000675) (lf 2886000675)) (node (lf 114912724033677) (lf 8486466143189543338036) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023655) (lf 1035945569153761366) (lf 2023655) (lf 2023655)) (node (lf 102258474139659) (lf 8191120062033862934548) (lf 102258474139659) (lf 102258474139659)))) (node (node (node (lf 756683911430455428) (lf 9060728922) (lf 91270471270436) (lf 756683911430455428)) (node (lf 96768634470540) (lf 102265856704570) (lf 96768634470540) (lf 96768634470540)) (node (lf 12618104422856248672278) (lf 8456454198) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211577) (lf 1130517865746268182) (lf 3211577) (lf 3211577))) (node (node (lf 14161207443) (lf 8855247886883911794712) (lf 122058542137406) (lf 14161207443)) (node (lf 3691405351) (lf 810742499382820908) (lf 3691405351) (lf 3691405351)) (node (lf 15101321437) (lf 8855392024062220468288) (lf 15101321437) (lf 15101321437)) (node (lf 3309935) (lf 1130534363252768862) (lf 3309935) (lf 3309935))) (node (node (lf 50029725442067) (lf 1080947480969642008) (lf 50029725442067) (lf 50029725442067)) (node (lf 55531042054213) (lf 918833285130797108) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826572574823) (lf 1008918473428697164) (lf 69826572574823) (lf 69826572574823)) (node (lf 85770362912779) (lf 81373255860236) (lf 85770362912779) (lf 85770362912779))) (node (node (lf 99517413499043) (lf 8486466129995403804700) (lf 99517413499043) (lf 99517413499043)) (node (lf 14966989007) (lf 1080962874132430900) (lf 14966989007) (lf 14966989007)) (node (lf 3162371) (lf 131948912394330) (lf 3162371) (lf 3162371)) (node (lf 9060728886) (lf 127553281785876) (lf 9060728886) (lf 9060728886))))) (node (node (node (node (lf 1597573) (lf 117656804573256) (lf 7010528442413815775254) (lf 1597573)) (node (lf 97318121824421) (lf 1080949680932519964) (lf 97318121824421) (lf 97318121824421)) (node (lf 132505178595533) (lf 963875879145439286) (lf 132505178595533) (lf 132505178595533)) (node (lf 3211535) (lf 1130480481410842632) (lf 3211535) (lf 3211535))) (node (node (lf 6346382602072256233604) (lf 126452897923174) (lf 7453340380972290916390) (lf 6346382602072256233604)) (node (lf 1369155862660481040) (lf 963882481718313036) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14564384981) (lf 864793390150582330) (lf 14564384981) (lf 14564384981)) (node (lf 3457353) (lf 1130514568150859812) (lf 3457353) (lf 3457353))) (node (node (lf 117108257235077) (lf 7822284261949826400280) (lf 122060286967896) (lf 117108257235077)) (node (lf 1414164371814629402) (lf 7527136367765052981292) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1892455) (lf 1080969471202197568) (lf 1892455) (lf 1892455)) (node (lf 702645113813434392) (lf 7969669054559328321544) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 86322065875085) (lf 774704904928591900) (lf 86322065875085) (lf 86322065875085)) (node (lf 12101532535098593321028) (lf 8855301945472603127860) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 132507191877809) (lf 1008922871475208276) (lf 132507191877809) (lf 132507191877809)) (node (lf 837764098019508268) (lf 7674611223571009454092) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 2483134469) (lf 112157300195339) (lf 7453367393773962166294) (lf 2483134469)) (node (lf 1400875) (lf 954862088324022324) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 963882476215304246) (lf 14430150867) (lf 14430150867)) (node (lf 3293467) (lf 1130488178260787212) (lf 3293467) (lf 3293467))) (node (node (lf 927837190414745734) (lf 864783497632940056) (lf 8560199068592405823526) (lf 927837190414745734)) (node (lf 132504104607889) (lf 117659019329622) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101305037) (lf 8486511182484352008250) (lf 15101305037) (lf 15101305037)) (node (lf 3424599) (lf 1130531061228175402) (lf 3424599) (lf 3424599))) (node (node (lf 84023517546404981246148614) (lf 918817892907712536) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11732696719620923932702) (lf 954857685714108460) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1108016365720846502) (lf 117653784674376) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 963853892201398296) (lf 7674611221371986198536) (lf 963853892201398296) (lf 963853892201398296))) (node (node (lf 15101075613) (lf 954848888547098652) (lf 15101075613) (lf 15101075613)) (node (lf 1679437) (lf 918833288486420532) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 117654858448982) (lf 2056403) (lf 2056403)) (node (lf 98960878764043) (lf 82473304375316) (lf 98960878764043) (lf 98960878764043)))) (node (node (node (lf 319495) (lf 117656804687958) (lf 8191102050933888303130) (lf 319495)) (node (lf 26941055131661) (lf 123156577386550) (lf 26941055131661) (lf 26941055131661)) (node (lf 990910679573217476) (lf 117653784674358) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3244331) (lf 16845537300) (lf 3244331) (lf 3244331))) (node (node (lf 1712273) (lf 774702705905336344) (lf 7969876242132420296752) (lf 1712273)) (node (lf 12550824099) (lf 1080990365681320038) (lf 12550824099) (lf 12550824099)) (node (lf 105784551419033653416149022) (lf 1035933474257174592) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3457381) (lf 16845979722) (lf 3457381) (lf 3457381))) (node (node (lf 10268893333) (lf 1008889885857890328) (lf 10268893333) (lf 10268893333)) (node (lf 13624713411) (lf 94565114347564) (lf 13624713411) (lf 13624713411)) (node (lf 876621) (lf 131949851967560) (lf 876621) (lf 876621)) (node (lf 864776894657298443) (lf 122054918258696) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 15235063971) (lf 918820092602056732) (lf 15235063971) (lf 15235063971)) (node (lf 936861435992506508) (lf 1008905279020679220) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16510681304) (lf 1080981566769725526) (lf 16510681304) (lf 16510681304)) (node (lf 112159246352438) (lf 7231979442191768993812) (lf 112159246352438) (lf 112159246352438)))) (node (node (node (lf 221195) (lf 123152013983755) (lf 7969786163542802956324) (lf 221195)) (node (lf 11879702695) (lf 105564391292992) (lf 11879702695) (lf 11879702695)) (node (lf 9076798002144061571222) (lf 123153758814262) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3391803) (lf 1130493676758532122) (lf 3391803) (lf 3391803))) (node (node (lf 46732801122323) (lf 83567715991576) (lf 7969903271426765963326) (lf 46732801122323)) (node (lf 7986405415) (lf 918828887084285996) (lf 7986405415) (lf 7986405415)) (node (lf 123709890961617) (lf 8486466149786613104704) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424627) (lf 7231754255613330292744) (lf 3424627) (lf 3424627))) (node (node (lf 85231410240267290920763402) (lf 83571340296216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111747289221) (lf 1008905279020384308) (lf 117111747289221) (lf 117111747289221)) (node (lf 13503584177088541540430) (lf 1080976068271964236) (lf 13503584177088541540430) (lf 13503584177088541540430)) (node (lf 11275427894) (lf 7453160222693544607756) (lf 11275427894) (lf 11275427894))) (node (node (lf 6641602578041397330052) (lf 1035913683048022044) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16040845519) (lf 1080962874132480052) (lf 16040845519) (lf 16040845519)) (node (lf 3252619) (lf 123152416669792) (lf 3252619) (lf 3252619)) (node (lf 954865381221548043) (lf 8781587009179482718228) (lf 954865381221548043) (lf 954865381221548043))))) (node (node (node (node (lf 1204363) (lf 123151745351691) (lf 96767089967126) (lf 1204363)) (node (lf 128104984289447) (lf 954857690277511212) (lf 128104984289447) (lf 128104984289447)) (node (lf 1080987069898670284) (lf 1035933474257109046) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3178773) (lf 1130493675550572552) (lf 3178773) (lf 3178773))) (node (node (lf 7527046286980775231620) (lf 131950456062064) (lf 8781505954281794551846) (lf 7527046286980775231620)) (node (lf 132503030849709) (lf 112161461190732) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101272277) (lf 918836584605384762) (lf 15101272277) (lf 15101272277)) (node (lf 3293515) (lf 16845684774) (lf 3293515) (lf 3293515))) (node (node (lf 117110136348821) (lf 8486367048604578218008) (lf 130856782774366) (lf 117110136348821)) (node (lf 1126004372998078634) (lf 1035922479140896812) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 108203214782563847118798886) (lf 105561572851776) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 774702701744422923) (lf 7674539163777948139528) (lf 774702701744422923) (lf 774702701744422923))) (node (node (lf 14832345229) (lf 7527082315773431414812) (lf 14832345229) (lf 14832345229)) (node (lf 58829979623499) (lf 963869282075738164) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507124760752) (lf 116555346903124) (lf 132507124760752) (lf 132507124760752)) (node (lf 918828891312324652) (lf 7453277316283856453644) (lf 918828891312324652) (lf 918828891312324652)))) (node (node (node (lf 10000343173) (lf 116554273030155) (lf 114359276273686) (lf 10000343173)) (node (lf 10994736881380184383498) (lf 98967321608244) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14430134419) (lf 1035940071326974006) (lf 14430134419) (lf 14430134419)) (node (lf 3490077) (lf 1130500272888872972) (lf 3490077) (lf 3490077))) (node (node (lf 5435957261) (lf 1008898685709058072) (lf 7969786166841337839658) (lf 5435957261)) (node (lf 8855301943827497320592) (lf 126455112319066) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14832738461) (lf 102261695742010) (lf 14832738461) (lf 14832738461)) (node (lf 3391835) (lf 1130514568956166192) (lf 3391835) (lf 3391835))) (node (node (lf 117657945956486) (lf 8855355973274968883224) (lf 117657945956486) (lf 117657945956486)) (node (lf 12886466746) (lf 954857687458938924) (lf 12886466746) (lf 12886466746)) (node (lf 62129454243913) (lf 1080981565829988424) (lf 62129454243913) (lf 62129454243913)) (node (lf 83568923705355) (lf 7231979435594699227144) (lf 83568923705355) (lf 83568923705355))) (node (node (lf 105563586494608) (lf 1080949679992520732) (lf 105563586494608) (lf 105563586494608)) (node (lf 44535388872717) (lf 954862083760619572) (lf 44535388872717) (lf 44535388872717)) (node (lf 1126035161941164210) (lf 8486511197877514797142) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 963869282075574283) (lf 7453178241490100633620) (lf 963869282075574283) (lf 963869282075574283)))) (node (node (node (lf 1122313) (lf 117656804900950) (lf 7453277323980437848090) (lf 1122313)) (node (lf 26941055082509) (lf 131952670539830) (lf 26941055082509) (lf 26941055082509)) (node (lf 990910679573102740) (lf 117654858416182) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3211569) (lf 1130488178931875862) (lf 3211569) (lf 3211569))) (node (node (lf 1812111379) (lf 810731500642664472) (lf 122057602613296) (lf 1812111379)) (node (lf 3557187605) (lf 131952670654576) (lf 3557187605) (lf 3557187605)) (node (lf 15034212558) (lf 918839884214009920) (lf 15034212558) (lf 15034212558)) (node (lf 3457383) (lf 16846225512) (lf 3457383) (lf 3457383))) (node (node (lf 119307280507017) (lf 1080947480969560088) (lf 119307280507017) (lf 119307280507017)) (node (lf 15235375299) (lf 8855473077860397006892) (lf 15235375299) (lf 15235375299)) (node (lf 925741) (lf 954875279644983372) (lf 925741) (lf 925741)) (node (lf 954848891969896476) (lf 7969903241739952013320) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 12013887651) (lf 954848889621086236) (lf 12013887651) (lf 12013887651)) (node (lf 1695823) (lf 1080962874132348980) (lf 1695823) (lf 1695823)) (node (lf 1900760) (lf 1080987063388209242) (lf 1900760) (lf 1900760)) (node (lf 6040240139) (lf 7453367392674450538516) (lf 6040240139) (lf 6040240139)))) (node (node (node (lf 1269899) (lf 123154363039840) (lf 7969876235535350530084) (lf 1269899)) (node (lf 12819226795) (lf 105564391424064) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 8456536118) (lf 1777753) (lf 1777753)) (node (lf 3162431) (lf 1130507970409906202) (lf 3162431) (lf 3162431))) (node (node (lf 46732801187861) (lf 83568923951128) (lf 114362363281476) (lf 46732801187861)) (node (lf 4362526745) (lf 1008900880973873196) (lf 4362526745) (lf 4362526745)) (node (lf 1013431976714764496) (lf 105559827890240) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3449251) (lf 5534689829625983565832) (lf 3449251) (lf 3449251))) (node (node (lf 102265051635850) (lf 864783497901375516) (lf 102265051635850) (lf 102265051635850)) (node (lf 116561454579844) (lf 1080962874132054068) (lf 116561454579844) (lf 116561454579844)) (node (lf 131957436039342) (lf 1080976068272013388) (lf 131957436039342) (lf 131957436039342)) (node (lf 116559507939412) (lf 7453178237092054122508) (lf 116559507939412) (lf 116559507939412))) (node (node (lf 810742502000967812) (lf 1008892085552283676) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 53331750395977) (lf 918836583665713206) (lf 53331750395977) (lf 53331750395977)) (node (lf 3178761) (lf 1035951068054077536) (lf 3178761) (lf 3178761)) (node (lf 102263910334522) (lf 7453178242589612261398) (lf 102263910334522) (lf 102263910334522)))))))
set_option maxRecDepth 524288 in
private def p29239 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x498c2d685b50a6e47447708ebd132a39e40e7925f0c92192c2f885f50cba195411e854f1d0a477c2cf8e87018a16349324995a4f62654909921b0b5a16d429b8ee11d7a2d1c2cf8b5d16c2499c03e9273012a0ec45b3c0b523b92d8603c85e11dc649b475080c50b1a483c6f58175198d2d1e93d8237132a09b490980792436498c2d685b50a6e47447708ebd019a477c9368b4716ba3a840e7925f0c9617d432a823d04762d849399271161d2d862c5856b1dce37b411381751c5603049074b5d8a9e38442ad8e04968f08dc13685e10b0a16741138b0f0a9e33146f48e0502e2283404a85611af52c3e7508e2b24be03048b44995a42649ec03c921b0b5a16d429b91d11d7a3b842f08b47161e2d745b08b670a9e15d42cf80cd23be3a84742817502e2483c4ca80c124e2452a909cebd24c2474402d85b70b5a02e406280c1017a391c70b913502b649c40369151002613f49095261a39249ec90d91d11d7a3b8493f926096cf2d745b0856b16cd49fe2d6927f0bb549ee90d927b24d23aba93fd1d100b6178c0ae84fd038247ac0d1527d8c2a1c0430552698bc2020413f824d24d247e293dc05b0bc23abc040827f049a09448fc801524f3031c8f0527780fa00f404b52758bc233242b58cc4a4e717846f58cc702e2283a938c05b23c249be2f1803d007e068a8efc3ed23bd49b61f48ed6a4d71864051526980fa178413f824d04ce08aa930d2630b5a16d429b859f24c1499e2c68ed8a4cb17847088cc704720a5a931c0571d3d498603c85e11db20f942c68e111bd6331c11c82970cba17c430a86490146497c0ba8e78a4bf073c104525d80b647828efc07d23bd496e0a1806ca4b3178490a5257804a094292ac27f04a1494e0db84dea4a3089c2ec524f8b6a16b429b51d180fe47425b3cb5f16c615c45b3524d80aa00b405d814b2395458601f9160a45701e412b80bd2455492e06d80e1237e39ea924c0e1245d491e02a80c10296028c30a86190be217dc2ff8629248b01840008132a487010489e5241808201ba91fc089052648f6306923b8e06197a91cc03f00e148de2f08c0f160a08e46435235a462028a917d22f014548ce37e8628a46318a437e8618a45f186c8af8132a45b48b474581ad1cbd48b60d281a91ce548ae8e680551cd548a603b80791cf5489e06280c11c59489617381fea44739ec0d28e64945b01f40cd8a2ca44301541708147060604cc336921f8e0218928e5c0610146472c2ff521d8dda18d2535c5e1047229bc2b88a6aa4370a0c8ee52198aaa2a3a8b3d1670525485e153806ea42b09fc1a2521388e604f2908c3df016d483e02b85e1239a48361a3833ea3cb4794324520b834a04ca904c19323dd481e02c806ca40b086403752038e021922900c05900d547fe8fa91f8a3fb1c0c31851f98bc209bc139808104fe47e28fdc27323f3074c1284eed9dde0f8477651f78e06185a8fac5e123e709e41a68340a3e300f403751ef8bc201fc0bf51ed8be217fc03051eb81c604ea8f4c62b0dda193a8f3c13300c218948f2c7010bfd478e3818620a3af178404091d6a3c3056c03651df878a0ec2776d1351dd947762f08344a2b7020c8ad51db8bc20cfa2fdc5fb0ca11b8e38286e2a3b3194405185fb0c3947462f091d0a3af09fc12651d58b5a080626f84f30bb507e60fc80150401474e0e78206a3a303ac0c151cf836201b28e6c293014619748e5c7010c2928b60228096944b17840588344916316dc2d68a2d144622c426884c71442289424d8476a39317848e3c0a90689471602e828323870744106407180b201c28e0c5ad0bb146fe2f091bd80fe060a8ddc49f0bb546e61438340a36f12ec22b51b5892e176a0eec1db03ba16fa8d9c5450bb146c615a85a0a35f05c40c446678e0a199a8d6c54705711c1e2e484668bfb1c1c2fe86cb09d146ae8ca84e8a337466c1a151a989d210b436791a78d56111a8d2c5d1093a176a8d1c04703f5467621b8497233946862e385eca33f04448cc519d823e11628cdc0b509c1466616882e6a32f139c8cac6a90e0a1b3208cc11905cd464e2178446a32310b4223518f8ade445237bc6f70b5518f631e86ab8dfe1aaa8c6c6bd0e1218e28c5c0d7016d46262a091878b9e17628c2c6c30da619ea8c1c6a723031c2435e517f8a82175a8bec46722f71a9c359c7090d650ade15b82a5016d143601280270a1945e62e6848922ef04c4234442984fa092a20fc41f015610a28bac48322e710b4222517186420c9404081d304fe092a8b7c05901a2088c035516d896e07028b5c15701c6048a8b4c29722cf19248b2c7010cb90c962f083248cff1c0433f5163815607028b0c059019e0584036515f8dda18aa8aec2d105c9075e05780b3005507560ea81d70b7d456e1f983b4a29b016406b914ca2b3033c0ad81bea2af12dc1ec51558b9e17728a9c3e1081d4546067815b0381453e0678059229b059c036514ba26a44e28a4c4b707b9451e27a83ef084d45162f08ccca28715248a0c5cf0bb544fe02c80d1044601ba89ec059044e01ba23dc10703de00aa23ac47b0b6211d289dc4fb0bc944e671584a91c6144de02c80d300dd44d627a83ef09bd44ce02c80d300d944c625f85e4a25f12dc2f2512d8e121c1a079c0f302f944ae21c843b005544a60ec827d0429449e26284330955) (ReplayFast.packedGroup 6 0x39ec040824f049a005401481d303b202a405a827505020ed473b8e791cfa3a34742825f00ae081c03d83e91c6e194404d86c9076e187434f83a706a63a041e78e870b3e03142c680a306663852310c3290c4225dc644832d25024a141a78c20a50f086c2ec52858b5a48da940c2530b7239dc12d8e3705ca4a02941c21f0bb149e61299278a5032df493cc2e124ce39324bbc62106620cac68f897724e70ca41a7821705e239e24bbc5b91cee0b945fc81e51c19188619485b90c420cc41958d1f24e60b945fc807f0bc205fc0d882fd12ed49ce2d6834f246f08942ec462186523224196825318420d3c15a855f246d0b3e18b8319059e0b24163862124f249cc70e928124fe38dc12d82571cee088c73e5281819e49a412991f51cfa095c71b92770b721784933834105ce06c4476527f807a031c02c925aa4f7131c745527984a639fc71386491c82031c0c992768c93096c12b8e9304463aea310c5e124f239fc03f91d11cd2060c90480e51c82395405d814524f6014c03085ff0c021c0438186490c42474c74e927f1c82096c12b8e93042e3aea93fc07f0bc2065c72a8103030a05fa0cbc07f0bc2065a93dc07f0bc200b40178e411caa065e0728197030149e62f0926924e60d041a682531cfa095c12a8e371cee011c03e85b90192499c04b8e4d05ce06c40a888eca4e749a42dc85e100fe38e48e8817f245a0d0417391f50362394c733814711d949a6143827902e9499e0648a2ca4cb19f434786c50959497e31087030c01289e9168a2b0aaa289a92cce7b0a9e3a12929c0cf02b601aa928c15b00e1493689c8e1c96972d945a58b31073e3b5a925d13507ee16842bf5247850e0d1291ec5b50b5a160c2bf85430a6548ee1f880b6a4630fdc26f522d851605d4907c28723b947de06392769c7303948df4c11814647dc32a4a6b8e02194a2fbcc111c7238f22f8c057014618642fb864d0c2a17c432e85e124be483c28b8a6b067e2b741a3856f053148ae040827f0bc20934129920ea4470ec46f583b7005a022a8e4c6fd0c993b9e0a281329cdf030405e8e169823097c12b8e908beb1bf4301458b80ae48f226ac055014648c409c4175a4363a7c2fa81751dc23af42f0833f23ba02d413f84d50b1639aa512c0c50145162e1a382f51d5e015c8e986490be219742c580c5017a37aa26ad21b02ea477413f85e1067e0d1c8e48a2500ae17d426a8ee11d7a39b473782f5039e081c32485f10cba14bc2c580c1017a38ac722822704da49322c5c5e105260a6411c856b182114be2da85ad0b3a14bc2c58ee6a41b1c2433a51698a323b7a75bc4fd038d17d62f0833f0bea477413f8eae9cdf496475845f589aa05d475e921b00f247248ee80ad1cde39b47508055039e0bd48e9864b0bea195411e825304aa095c74b8e45145a011c04b8e590362489a737d21b02ea477405a80ad068e3b8475e83b5004e46fc74f85ad0b6a14dc737859f07f644d49168deb1dba0fac9154e6f9cd60bd47474deb81060ec472183c51db133160e785e1047a194c2f8865d241a0a4a4aec65524760a5a26accc51dc20fa40ba8ebd0bc20cfc8e491dd068e02b405a827f1d6e39942a784d5245638d49048e5f1bd6094c12a8e61008e025c0db84df1ce612a44ae8c6a9bd701ec6f5495d8b7206c40cd895d05ce0bf45ee44d59dc205d48ee827f1d6e39942a780b50bc20cfc75e8e6f23de48240db91f91c6a137c12b8e7316ca13545a44e6f81423b840ba91dd04fe3adc732854f198a0fa403d8ebd1cbe48b489a859f22d239ba75bc17523ba09fc05a85e1067e331475e8ee11d6e06940d682f5248e488c916854f226a167c743858d190d491e8df91ef01ca06dc0d884df1d6a396c2a79227828e241a8b4c58d22d13ade90d817523ba09fc2f0833f068e331402b8ee107d20e6c03d8ebd05ea491c75b924b1c46153c91591d318d6385c32692090bee387430c914b244e028a925d1dd04fe178419f8347239228941f4822704da49348b0924b0a9e48ac5818e3984aa38e2925d24b1d224884728524d807a473c93b4eb78b6a16b42ce852f1d1e153c75b858b8b1614646414e8f9912321c2b78c80998b3b841f4807b02ea3af490d85e10b5a398c92c8e990a9e0cfc8e491dd068e02d46628e8f249a4944710524d80aa03040a580a3239a493430a82531c7617c451685ff1c9e48f601780609d1f06940d68e791d4a494c8f74cc59d3216e41368e8f04560b9412a8aed16060bf417088d702c2393a0bad21b0bc2331490d81751d3d484e91e808c932b1c0c3064175a3a226549098e831d5e48a477081cf1d7a178476b926502ea08f432985f10cba0cfc1a382950526163405e8ed923be390a0bacee11d7a17842b985690ae2499c8ef91f91c862d2c58980bd02e9499e75e85e10b3e3b646f98ccf018a05d60ba920ea4cb3b8428c8edf1d7a178412a82571d2a390c11391df0b3e3b6491383e50b1a45a42b88239199d45a60e780570bc237bc8b485f10cba483414c5213a436484c74f5261a4e24542909cee11d5e47449148ebd04b237aa8b4c6150ca6028c0ba82429bd7073c2a785e1047a194c2f8865d067e0d1c2c382949bd3011c04b4cc5810209fc126926923f2016c01e927896c308f43258b5d8e0619525a3c05724bd265675e927b04b2484c93d80792436)) (q (ReplayFast.packedGroup 6 0x4a867678ecb1c8212a495052a99d6a38f475984a923be3ac22fcc053006207342fc82428017153c004800aa54f39cc2548e6ca54b087c2cd43ab826e496474643a38a9e0eaa005c23f0aca0e9a004c3110012002c0bd83a3048549b69368ee0a547185405152a1a3be3b2294fc1cf23b34764104529d8296479a943d28701451bd638286f50b554a6e1968a48a533073c188825304754a262f0928906560cbc65952978bc23064683833119214a56029803100c14a4e1888334a52317d43304e3b8a2e160a0cbc02d005e38ec0cb8e4ea51f0bcc764528d85e63aaa8f3c053248a1b243288207000e000c8f3524580a6181c3169244a5170fac77052898bc231bc1968c04a50f186c942c6ed0d094a0607081a500f20c4417c81771da649f69198632992f1c4c64b527b8c3a08ec93cc6c90cb549ce2ca857ca28b074c8a25237834e01dc91b525f83fa074c137523f80fa1784132824ca46f0cd40bb86870d9218da916d27d0145489e30b80a2a3d7497c08151c39d520c4475d5165810222aa8a2c5e10102098c1274ed381c204ca744c433098a12b2740c4c51bf539de02e85a28af315e42da85ad0a5939c62f0827304e239a613a82509157178445546778e0a19da72fc6ed0cb13936068806e9c97196c36486109c6f032c13482b894ff01f406582691bd125168fa8e7c9157076413e82508f171e2c07c80fd13c51e2e4a280ff115517e632d800d0d9217e23c4c27704191afe23e815d08e51af602d91ea8d53165c2bf45a384ee470a0bfc70b02931c1435f41378b72178409b878b029229fc0bf818301ca297417d82e7148505fe09b8add0bc229b40a48a7f065a0cfc73f41498d5204dc2f086bd029239fc52e834505ea0a0c73c41498d7a1aa409b8ac115ba1e243c585e1030605fc00980e5036206dc0da88c5159201ac26385a309d205340a48e188b47131c36686d10e0a1b4c35f8711095a168c2f646bd8bc204dc5368add06622972354c1370d7a290c2dc82e701ea1e243548c2182ae47aa400ce7f23a239a235ec2db0bc204dc5368add0f161af472f9209030605fc012801301ca392c1708e6103ee200446281b114fe0cb48ff8e689003392c0a981511ce2453c70d46bd85b604dc5608add0b5a474471b88c50602308453f86a70bb61c2440086bd155603f42178e4d095a038c09384c7036e2b2271bc5ad02ba176a610c137158216b42ed847f10022aac07e9192900304dc5608add093e125c56484dd24f51aa672f8e391c9519d635d86d30e210cce38286a8826f04dc3108333100219d46108e3723a239a402a8ebb0bc2060c0bf9209004a009c07281851c82395403a80bd006a022430687030c2e197c73b8251016a0a041da82971da63b242c683e91d96028c89a81ad1d9d39de2dc826f16360b9c58182fb15d938de75d85e1068e060c0bf920901ca06147208e5500ea02f401a923e98433084389c3470bc21c4a400c3330bc239fc71b83470e27200438991449c6f0ccc73f862118430d3c46b4b618ca6459414948d78bc2235a4bbc58d1995244e5b091d291af200464b4675810201f413787b08c4304dc8fa86210cea39fc46b82a71001235e33a8e7f0c422d941988b029003200419583311a3d2006644832d184119d68e8807f0c42178433a82a716ca2c0c198818302fe39a407281b11caa051c46b46758b5a188433a8c211a3e0cc44008e688ceb188433a832d0656322233ac5ad0c4239a4489923718d616e42d682e51d262df417082dd06020c5c48386750bb6128c384847f18a21a9c8c949138b5a200617a92831d3918862dc85e1228a2c44153829b192e188440091d1181a0cbc73482f505f63a745c3821705c920064898e7e8c4317841a04137866604da167c6fd0c9a474a09bc2cf026e188473f85e11002094c2dc8913192e0a841268e7b12ee49cc73b82e504b62e1c93c8e3692ef17846064913a28a1784389c32f181918868a285b90b5a17848e88c0d0c42325c1978e6905f60bd45c38e9d250e0b92310c5e10b723034400818302fe03940d882e712260bf45c342cf826e0b3c31082530d3e45142f0834f192e30341978ebb12ee3aaa310c137059e178473f8e7d069e0d2464b42cf84a6475c3108e7b1cfa095412b8e771c6e011c93485e10682178440080c9012e06c416789128c4349a42f0880123a238e4916817f0682399c72981470362244a167d2671c9a05440a98e1d229e3a22166c5c5099617b209bc333059e39fc8df82cf0c4239fc8e88e6900aa094c34f8eab1d023a748e986510d9218b464482cd0cfa1a3c38980db01ca39540a38133026e06b42e285ec9d03094c34f8eab1d023aec4bbc25712ed3a062dc82171d260b945be81e518f5188616786211d020ccc8e882f51cd11a7e03f85e10d3d3a0619985ad1d3a3a049438e929d0346fc199807f04a616b42f08025049e3aac12a92831d7525de9048e408c430b3c73f8333a4d24772167c2530bc20ca431082cf06620cac44e8d1f066639ec1268275069d0cce44e82530bc24744199869f849e00948df433385e63992167c6210652094c2f08c89065a0b3c03f91d118420d3c150818302fe093407281b11cca489c72842cf84a6178473d83330102072412742cd859e188418d82cd05920b1c199807f0b7217845be82e701ca060a199c2530bc2) (ReplayFast.packedGroup 6 0x1c0435183110b5a3a7c0e78243073e3b84664857b0b0a454c76c84f10b26175a664c053255d0cde0d38077066d2c4e1fb8ee09157014c002806480170c440d380770015190e2c1852b0b4115de17891d28513069c04780770bc20a2404183f307620ed41db802906ae15dc75792b304a2093c13a82531dc23af476a83e5006637ac9098b128aef0fcc04183b5003a00a402985e11d5e22ac959825104ea028c7708cc91d3d0a26047857705120f941f491351dc50a2695b8577034e3abc144808f034e01dc74f80530146190c0588cc98102186437e864d0c2a1c0432e85ff00a6178475e8b1304a6093c01281c903a6081c74a82f9252a39ac0a1813a96270a5c2c686efa26a3b62321c0810bc2093412882530392074c30a87010cba190c75e8e95006207a42ad82968513020403b80530146178413a914505760934128825303920a2476b468581aa02da144c6170e0617cc30a87010c1601dc0298e951c8600c4144461d87de138a2bbc08f1dc24adc2bb85a39dae3abc1f092ad1db115de1fb81a700ee014c05186190dfa19347578577050238ea2bbc0530bc23a7c7578081050209440e4820887830fdc1cec5b50b5a09ec2bf85830b2a14ca19bc0e105f21352047c08f1db90aee13a923e85134ad4044839d02de0032047c08f07824b1414482bb24363b1a15dc1a900ee0c4415d8277257a020c15d80b5076a00a413b82372516014c2f080a31dc2186c30e85e70dda1b2434286ef0b460cdc66491df04de2c4c667923d0aed333e2f08ccd00ba145c2b48211199e151c2ce42bb8576030c041805d017202dc1f68ed8857708dc94580530bc2028c30d86ed0d0a0aec77085e7066e168c66491df258209bc6678b13247b0a3c75e4cc986923b022d1c5e107f6167c667858d1d790aee94580530146187436486ef0c361bb4342805d0bc232ec77085e7199a0cdc1a382bb0a2e15a410992a5199d0aee02e85b50b5a17842bb8cc90b0a14b491e821f0196168c13882ba854702ac1604289811e4b141e0929f05120a8c06080bb01864a8413c92ba85470f04047929f05124a2c0d480771d8e09e49644289846e0ca418882890b5a16d429b85e11dc2179c6648ccd0ad2333c1518a6ea53f4b1494f92c7018202ec06192a123ea4aea963c08f07824a7c94581a900ee4b1c964cee11d8e3a7c75e81750be14b1e94f92c69977020c65d52c7a3ea3b1a94fc3c10b5a4b142da8537011e06a403b85e106223b842f38cc9199a15a466792c1253e4b0e0618ed8a53f179c94580530146186c3768685253e0ce2960c3ed25914aa61ab80cb07b94a7e1788e9e99770fb406c83c9a58e0ed2047c08f0792459490d8eaa8793023c75783c904fe3b1a1e4ceaf07823b8496292a901061784128802907660edc1da83ed049a094c2d685b50a6e4a2c0d4807700a6028c30a87010c161a8c95a8e43079248fc04a929f098e32ec2078ed8997715ac2b7927502e22832047d2b7258a020c04780b5076a00a405885e11d5e09d41278cbb257b030406192bb9c7e477c7604cbb878216b496285b50a6e020c1da8357004e0ec494581a90bc216dc77085e7253e0fec95d8ccd199215a4667841b19761314655847d08e6057409d52bb80ee014c05186150e02182c041817124454a7e2f185e107ba167c04a929f02e233346648569199d023e96292a9011e4ade8b28eaea553020c2f080b9018202ec06192a904a2006c05b83ed1d8248fc723408f878216b496285b50a6e020c94581a900ee014c2f080a30c2a1c043058ee10bce3abc126825104a600a41da83b307da0edc0478171199a33242b48ccf0b3e48fc72192b5805a0232047c3b704a6014c05186150e02182c2d685b50a6e023c721923f012a167c94fca17142a15a4508523d8bc233342da85ad0582333c10f85690a5a332264ed2b504751de61788ea0881b17d432b43e3a57615fa1e0cedd0ef20a1c76383e30ef20a04142827b016a02b425481a9256e01dc76b83b123be0f047578e3f081a164c20d8c9d1daa0e3476f440d80a63a7c2068ebc9c7f030405d8e3e881b073c2f0857b0a2e08248ec864d09a61bf466786570d0608ec147833687c71de4142827b016a02b425481a9256e01dc91e92bd07620ed41db8357253e145c2bd85851db206a403b805301860f8c0518ed50c2a0e1c38086a308194a7e76c81a900ee014c06183e3253e3a7a95ec0531dc63afc75080c307c6073c05191d90c2a185c28b87010e0615ec32e86550b0a0a5c95ac559048548f63bc82811d5d32762f08c9d098e326a3bcc4a9256e4b041f8857f0b2e4ad475792c907e215fc2cb92b50bc2035c95e80b700ba48f43bc52bd9d7e178495e52b58bc20204128801b25694b062f192c501060fd496083b0a57b01f4722826f04ae1e5a95dc08325760ec295ac5e10102093412880b703a64ad295bcedd256e4b0c95e83f10afe4b14964c08307620ed420e92c7803a02da962c4a91dad4af695b92bd25870a1c76352bda57a020c1fa83b10bc64b061da835707ba007495c52bda56e12a495e52bfa41e3b1a95ec5e1248e3b2295dc41d016d4ae606480b6a56f12a41888eaf25663b5a95ac0cd04e54ace2f092b181020a04128802907ea0ed2957c51723b14ab61f885b50b5a020445582810afe160c2c98532a55715fc75e85971db1))) (q (q (ReplayFast.packedGroup 6 0x142d685b70016138c65984de8ff7482471f416f8bc201fc0c180e523a23944732816f1d31104689a8e868763001402985e1015e0f7c1f883f72586002c66491d10306039476b8e6b1cae01ec017814523950e8e8f6861482df05142c5408f9d8e05bc2f1808f0ff6459413b841107462c4c1fd808307620ed495485d68ff7023c00285e10ff6020c1da8e83004e060a3fdc16f011e001409b8cc9082209d477087fb23a23ac473281ab0c37178403f818301ca036c8e88005026e014c03d83e90a9e3a647288e65028a0be4099862b0dda186c05180bb241238f2659c4f308f110462f08410962700141d543a3800a04dc7438e8d19764962047c005011e02d405781370bc20e8c7418183004a0944757854f1dae32ec76c408f816a02cc057816f0b6a16b42f0808f1992060c0128cb2811f0014047800b1bb9023e05a80af000a04dc58983f30ff6023a6eec0c307be02d405780530bc233248e88183004a036c07282511d5e3a7c7358e5700f20be40a2922e9b6f014c73a8e5d0d0a3a9a664c0051d0532ce10a852d043e1e22657c1ab1cea39b455fc54f1cc91a1617c8ee682df05bc763441180fe060c00c868482df0a24961816f000a2afc741807f08212afe14492c302de0e72533c27b0d0905be00283f700160f7c057816f00f2014c05186150e0217fc00280530bc23a0c8e881831cd6039472b869b805e0ac60a2806082df09ec0b791650561104606a85d68563001473d807f011d0a261f8869a82df0e7413d80af011f00142f08e831d5e495c0c1400b835606bc73991d11d15001600280c11d7a47d400280c30182002c0b7808f051210446ee8ec285133b1c047831100160a242f085ad14cd0a26763800b011e0c440b785e1196632c42da85ad0a6e32bc2b88abf1d4d023e00280c11d7a002c00280bb018605bc144808f056201748b282771d6a190c6db42b1800a02ec061828902de002c1588cc902df05bc1f8869b000a03040058e951d7505be00280c30176030400585ad0bc23b04765816f06223a8c533d28314cd3a8e76585e11d462afe1788c04800b002c0028eb91db63b8490d8175157d3b6e9078eb99d723b1a76ac185037d3ae600580051d2b0d3c723d289252d38ee95985a2957f16d42d68ac3158215c429b8abe9bd716342f38df29bbb3aec6678ec49b6f3ae47558eb30bce036443980b68c87190c75783a31d8e3b74667c5e10622179c65943a387463b82455c3f707e23baa002d1f500091fee2a78ed6800b22ac002827722ca017400585e11d8e3abc18887fb0d0922ae8fa88aa998f37c46ee84cb1b6d32b62f08cb3195a132c6534adf834e3b1a455cec7000a4594455800b0bc23b8456f8eaf062232c42a78edd07e63b5a56fd1650bc2179c65983111d5d22ae0029165001617841fa8ec71d5e22ac76b46ef834e06a47674005a3ea0012354c00300c11a6e13d86a8800b3b1c34d80050ddd1a6e667869b199122ae188854d19611a6e00283a387e23b62002c0051d8d0026381869a800b00141ef83e5073a3b82002c009000a0e8a205c08104ea02da1d1c4e308c20e7403b81a700a6028c30b87030d36185438086a30bfe137c2728e9f1dc20cdc73584711db60e4420583b707463b5c1d4c08307610e8e005807711560eec1d18e4305763aba002c0091d3e01dc0d380530146185c381869b0caa1854380860b07e602d4057800b0bc22c4c76b8adf07520e942a78005198d00267638009199f002c1ce82b18b6a16b42f08edd1dc214dc2f38ded196637c44378569062237cc75782750bc2020412682b1016d333606a81c080133b1c00580530012332605a80af001616d42d685e11dba3b8429b85e7196637c46f683110ad23abc6f9824d05562b0a004c1a707be02d405780770bc20fd476b8e9f0146185430b87010e06182c31886550d362b7c1d280050012331e75782bb049a390c129808c95bf02ac0578077076e0ee41dd8ed51c860aec0248eaf2532026a047ce4105763aaa005c00b0dde023a005cadf2436002a56fccc71dc2002c8fa817507f6167c2da85ad15be3af2005c00b1d8d331e00592be993b020c1da4adf8b1a14dc56bcad715b615c456f46538ca633342b78cca8ca7178493a8cc68017023c00580c30ddd190e1f78ed88baf017413b80b6882344d47604289a26a05be72382bb1d65002e04782890622002c1f984df02de175c20886ef0be70fec1f28ee109e30a1427845d78106023c1f983b506ae3b5403b8e9f0dde073c0198053070e01942ff87010ca63272278c6430afd05be047800b07e6137c2728083076a0d5c1d883b70512069c03b805301461854380860b0d463b54019816f1d3e104475e84f11bd6095c04644f1870e102a208c083076a0d5c00e83b104ee32ec05b80cb229105be0058083011e0fcc1da835709be0ec41db835109c611841448077034e014c05186150e021a8c76a80330c2e1c0c2f9860b09ca073c19b800d1cd605bc23892231db60e44205400b9dae023c00583e10ddd002e14481a700ee014c05186170e0618c432a869b0822002c76b441180ee069c02980a30c2a1c04351808f16263b8420884f11dad104626f84e5050a160c208852b2495104613b828b255615fc2c2859508220e4c76f44f1811e2c4c26f84e5051201dc0d380530146185c38186550c2a) (ReplayFast.packedGroup 6 0x1c0c318865504761366129927724ce061472d80df02ed0eae1f48eb48747178c2f0826f07b20e8c188841107563b04775825709522c2a208ce4907d312a474a43ab8bc20eec5848c9f04ae12a476143a38bc238f475a8eb3095210421cec1a700ee00147108e2d1c46389402b80c507c20c440e780a30c2e1c0c31886550476094c12b82551c2e387c03e804724ce032470c809701be06140bb42bb8a9e325a150c057250102362f08c0d180a0e7c5ff400b9d063b1c0d3807700161784150808104ea094400d808d073a0eac76b85e305760f642d685b50a6e3b8426b82bb07d20e8c63443e99db2390c1dd8c410ae231121d1cc81073e30fa1ceced70bc20a84040827504a2006c126800b00ee069c1d880d10b5a16d429b80b707f20e8c0468015073a0ac426c439d8b5a16d429b8e9f073a31a48b48ee0873b12a4777916907d10236005926d24c61784150808104ea0944012801b049a094c15d9145073a0eac04683c182b604ea1d5c0d907de02da1cec5e10542020413a825107560ec2005ce831d8e01dc00582890542020413a85e1049a094c15d9145046e498c2d1808d1dae0f041ce80ab0bc2020413a8251003600541268edd0952136690b8e4688230eec64f8d6d066230e2046c005011a38aa1d5c025003616b42db813b0282057c239408d800a38b470f8e17006e0eec05f922d01190a86150800b15be0eaa005c4111cfe0f04005441187821bba158c4a9254e0be475242a19d8e3b5c75782b107560a84188841109af135c1798e6289af0be473544118bc230342a78ee087d3152c64042b185620f8e2a68e8485630a847578ec70b6e16b41e0847d06220ac41f18ed6856317847238c05194e0ac40dd890f02620bc473143e389523b721dac3d9007a453a158c5e1180a32b475282f91ce50a8615883ab07620ed406883e902b6034402d813b003e004c05b82a124a50ed61588eaf07620ed40ad80ab00b616d42d685e10a6e0f8c89a84d922a2071c0c2926f068e494c11482b50276036c2088ec91d423ba43bc831122d2302a208c5ad0b6a14dc2088e9d1d963b8476891690a9e162470844118bc20c4491b84110a9e194a208c2f11d4d0f8e1fc83fb1dae3b742548642874708a42cc854885630e7406a827b00b600142da85ad056238740ad83e90276004c929822907c50ac61fb80d51d5e016c00285b90bc20e8c1588ecf1d4a38c4188815b07d20d1c09d82f101b6038c47992371cb60b9c07c8b688747498c06a80051c563b2475083e907461de4207c2cf0d050fa6938915887470d1c3bc929285630f7c06a8eaf245212a41d187030d8e0ec41da84610562135a1f1c2b50a6615f21dac15b027f016c09f43b1800a38a21d1cec707ee195431884a90bc20c44047855919610ac6272926082b30564035408f8476001c0e7817b1d4212a47524005811e486c002416f87ee13c2002c08f0bc200140418cc90306009c5b383b4800b023c2f083a300fe060c01292550bc20e8c03f818300260094158808f000a04dc2088ee102ea38fc90491f9144e17dc0fb82db02de153c12b8e4482df178403f818301b647bc0c28e3923a20ec40508e5102de3994017814523d50e8e04785e1242a023c2f083a287630ec404185e11992060c01383b5016a0f8a1d8c08f2436023c1d883e923ea1fea1f4c0c1011e00144a243b1811e17841d8807f0306009492a840f0562023c002813700a6017c2f084111dc205d471f83e90ae615b42ba8eaf14de08e45874411a41e023a207c08f07c609fc207807900f63ac2207c005026e0ac404783b107c609fc1438e3f1dc249a402980a30c2a1c042ff816f0a9e17c475043e3a3ba023a1d8c2b1000a39f47428e7907620f9c1f084111d150ec60028e8500f6023c2f0922b0747491c58942b1a3ea023e0478ec6832f014c8e5408f811e00140cb82b122ca0ec41d18083000a014c2d685e10b6e3b8475e8e831d5e03048e8818300f2009c1da83b307be0fb41f983b701463b642cf8edd08fa18542c68deb0bce1c046eb86a3098a103a1d8c05d07ea0a141f184f08563065c00282b10747002c1f98cb323a23a0a158c08f032e020c00285e11d7a3a0c74f80c123a232ea0cbc005026e0ec40cb91651626474465783b1032e459458985e100fe060c072808f0ff6474402982b11cda3964758802f028a01e41d180a307be17cc9458ee3226a3b921d1c05307450ac61d8819722ca2c4c2f0807f0306039404787fb23a2014c03d861b0562028a30dc005026e459455f80530c2a1c042ff861b0a9e1a6c728461b8c2a1c042ff80530d3639720cbccc923a2065c0d58e6a832f023c66485e100fe060c07287fb23a237741d8808f1992186c0cb82b187ce0fa477641978d3e01ec2f0807f0306039406d87fb23a2014c05186150c321c0437e85ff0c5236dc342865d032e398c1588e4e8cbb01ec02980a30c321bf432686150e0219743058253000a04dc14b91cd0ad24a248ec820b073e000c0e582f9011a39841338e348d0b014c7338e530d0a3a6a30dc61b1dc12afe55f8e749c7f3afc754854f1d890ec60478005076238fc02e84f1050a3a0c03f918a9977060c0728cba9c7f023c1d88cc900fe47443fd85e10306039474f8cb3197739ac65d8e568a9b39ec2a681369bbb3a847368e5919770be40a291e69967)) (q (ReplayFast.packedGroup 6 0x1641a48bfd011a45947588239056209bc136803d018e4812046c01b23a201ac1a785e100de39b49478ebf1d920d245fe81ab00aa0014715816b026e01fc750821d241247bc0c18e450322036c05e8e59011a48847588e97011e089c140852f1dd102368e9823922cd01be763801b24124744035834f00de0a248b2826f1cd60aec04682190bee0bcc158c5e115e62bc41968b06811b006c8e8806b069e48240b581371cd601bc2f0807f0306004c04682f305610aee00d91d100d60d3c904816b026e0a248b28e6b00de033c2f0807f030600642f18e3f05e60a1415880b707e20f62144c01b02d616b48e8813700d60d3c03785e100fe060c00992090bc6135c158841107b1087617a8a4a811b178c89b83d880df01ec8f78191030a48248e880051c4a386c7378e171c3201540d5803500de022430687030c2e0e8c0518e2d07ce44d4718406f800a094c12b869f1c4501ae00d91d102d601fc00285e100d645940378621042e08747138e2b1c36388c70f81ab0a9e0bcc9048e3323de060c1d0819101b60d1c9108e1880df01ac02e801b00fe17840c180250f1101ae00d816b00fe00142dc85e1241247bc0c18191004a0a24037806b1002389c74e8e411caa3aac111864905ce3a4c73882f507c101ae03f85e10306009414480db002647bc0c8920902d604dc8e885e30b6e023426b82231ce20f8c1d0806b226a453422c8eaf09b20f6c15d8ee91c8a3a5c772825b0bce2d2a26cc02700260dfa035c4d70bc60f6403582bb1cda051c72c43e3a3a205ac09b920900fe17840c18025051247bc0c8808d0026006406a91ce87c30b8457042898bc239a2037c01b241205ac09b85e300de20047648e9d1c823aac2a78ee105120bd476583d90776293a037c5e100fe060c009801923de064406a920902d604dc8e8806f011901ae03585e307b20aec7588ee91cda3b8c7228079035604cc1f280bf24690e860b581370bc60a241ec8ed705630ac4723408d800a178c7108e2b1c363864711808d05f2153c0d881471c6623fc144839f07b223e2046ce47000a178c7108e2b1c36388c17c839f0a9e0234719828907b10e7602c806e8577391c55f839f011a0be474c854f1d4d0ac61cf808d811a304a0b7c041227d01ae02a80571cc5006e00d916507c6006c00285ad02de389c299816f00360ac475d91651d563b240028e2700ba0d3c2b6806b1dc2153c15d8e9304da095451542bb800a389c067805d248101ae75d80051c4e033c8b28eab00ba0a141068213002a0744295806b1d2609b4925814304aa22c476742b1800a389c2a6821d00ba033c8b2839d23e209c20b7c01b0b5a0ac4299816e856315cc188854b0036459402e85e102de0e842b684d907c215d415d82b11cd915d62f08e7506920bcc5fe456da2b249bc92944d9850a017472382130a56492c26c42b1a51e0ac226cc5e10ada29221d0c54b069d05be2b983110a96006c8b280050bc238941d0834f02de0d24648416f800a49348a5816e874300147128e2b1c66136489a859f074115ce95b801a8a97006c02e854b22ca069c2b98575043a15341ce8271007a39321cec21d01aa09dc02e82bd073a00543c445758622459400285b50b5a17847158e3309b2153c89a8575043e166c29686528aeb0014719854f0bc229b22b9c0d50036459402e80050b721784711821d0a9a3a442b9803d24a601ac732814302c20154070928d1da60b94728862500720b843808b6916ea187c0b881028ae7006c8b28e3d000a388c10e8eb101aa09dc2f185b90a9a3a4413882e5057a0e7401f926f0086394475683db030e0b841de899e873b087406a827700ba1e241098021073a15e42eb454b8a96006a2b6c2f3254d153610e8e768a97470413b852b24e514ce11085d889e33044121401b9d06006c7634411a29a176a1d5c043226508ee1408582803701dc0058005034e006c11d9135075638ac7508ebf1dd23b8c02b83e5018a028c30c86fd0c520d3c208814302b639b43bc8ed28823033c02c81bf24de01b21d5c01b00163b841a783ab0a961c4a046c08d065a311215dc5e106220aea1f4cc830ae23a3a1d0c0050bc2388c71683110a9e25da11dc01b0016104411d8ebf1dd23b942f387790692309211dc4110036002c1d083e9047513660028e23249a333c718441180160d3a1f4c34907550f862f08e3f2386325a1d5c54b11ad0e861f48eee811f02042f091fb0499006e00581a700ee1784047823701020a04126825104a6006c0e98273019238ec05b83ab07e23afc771926307410eae005808f01020a042f0824d04a2074c13980c90036094c11b81a700ee38ec05b83f724c608ec74a84a911560e86062834923990e762a1806e811f002c2f0808f1d7e3ac4188834f0ef20ac61a48bfc8403033c903408f8016080489a839d07560e841f08e95007a0eac18880d7226a069c254808f0e061a041a4805901ae44d40d3929323c20ac2047c0770c62195426c808e87c344d40058005249a3a521d0c3110016069c03b85e104de104412b80bd16161e5458884a907423a9405181cf24f50eae89a823a873b44d41d5423b87d23b0a100c00b0b5a08ec1ce83f704010e761f48ea48477002c1ce823b07ee47521d1c3e1144908ee02b81a707460eac18881cf07d23bac1f080cf00ee3b0c06280a30c2e) (ReplayFast.packedGroup 6 0x17e603c85f888f7045423d46a1897e45b234dc5e122e11a6606a81c48d2f01d495a4691800a44e2032c05300c90186029806080cf014c033406380a6018a034c05300d105de03b8176840f015c103424180f2090211ec079047905e603b8178811301d404443a780f60e9a104c0570411082e02b820a8267015409943a580f60e92045c0750115090e03c8242847f01e411f406f80b601ba347c6ff0ded1a2637f86dc8d0f1bfc35b463b8e0a18ea338c6fd0ce1191637e86448c471bf431146858e024a8a006c701001919f6347867c8cd71a3c33546418d1e1902341c6d30da119ce36986c28cbb1b4c35d465b8da61aba32ac6d30d3118fe369863e86ab1bc41aa46538de21b9a328c6f10dbd193637886968c931bc436b45ef8e1217ba323c7090db1190e34486a48c6f1b2432346358dda19ca2d5c6fb0b5518c637c85aa8bdf1bcc2d543558d220d52006c5ef001918be18881a7066918ae02b91d28c53038402a920a8c4b031c01e92008c4301743c4461d897a467230dc5d1236910a604084288c33013c89e461781ae451a04fc07d013d026e03e809a841b017410643af81060eba1d9c0830765085602e821484230174108420f80ba083a109c05d04250946040825084970204125424d81020932127c081049d0c862f083208277016c09d414180b60502039c05900e5026603e8098812f01f404b409d80fa027209ec05b02790c9e2f0832686471784191431f8bc20c7a079c07f01e505f603f817c830301fc0c046158736060a306c5cf22fd180e021914e8bef017489445f3800a38ca2f8c0051c61175e0028e2e8b470014715458b800a38922bbc0051c4515b60028e188a5f001470b4411800a389a1fec07d013244bc0e242bb807a031c9034135850e48ea036c06d21d1028e5b0823c80db04d403684110aee14bc82d8f951e6a15e47e68151030e422c79a80c100ae069c03b802f0b1617fc30086030e021c0c37e86150c1a1984051808b07fa0aec14c43fd876e0f7c2c283fd09ae4332297d06700f215e40d383110ada14ba2c4cf07030e3bea297c0791f1a3f1c12b80df030e08fc29781768af3016c6104411882215de82f9091217a15d603b83110adb073c2b644118822431a2b9c19f0bc915b612185338cae1bf4299441180f201b409a90a9039e10440a181570a661bf432b824306223c747df84d50a57479429545338c9a14ae02b857689ab03042c54411839e016c09d801301b6419c064807d0272061420844d3819201f4208c099225e07021e0c05b078101b6036813487c700dc0f343e1847a195432d87030d92197c308829301120d1c76a42cf85e20f8a146c25704aa3e1a09cc079034e0c44299817680db016c0ad813b0026016c0ad80cf00d904d609c8135212e434483090c12056073c07081a500ee015c1468fa504ae08f432b86fd0c9a0bd48e9428d839e015c17a91d30c9e1bb4326862b0dfa04cc32b8147047a3f641299266826b04d482f9091217a408403b81a7062203840e782f90486195c32a865b0dfa1c0c36486290d0218dc0bd929302ee050c1a38185019e06fa09ac13507c2431c03c81cf059e0a347ff42cf839e01e402b82f908220be40e7807900ae0c4416744119efe095c48943e1a11641548058f8d00f2069c18880e104ae08fc32d86c90c6e05dc0c38339a2c23f1a09ac1350672416c80d83e1007a053c8a790ce87c30be40bd86250e0219b415d830a86730ce47ff81ab05f210440e7807900ae031c8e9864d0dfa195c11e8253028e0f82208c1cf00f2015c06391d30ca2193436486fd0c5a195c099823d01ba094c1f0ca2d1f7d0ce60e78079051b0c4412186570dfa193410ec0570512474a0bdc1a700ae0be47694135807a031c02c908b20aa402c0d3817b018a42c48a690b3043a496c09a421da01603841888079018e08fc0a6828d030a0a2491b413581c2015432b86fd0c5204d423084650c3a42d20bdd00b01c2422c188817b030a0a241a4923682f7031c93b814d04a61954381865f06920a4a09cc13907c2418209cc21d082242448458f2920aa402c1448138829b01e403e8243047e07341298de920e104e607081a70182014c18880790ada05ec0bb8185027242d419c80c902990ce60d380c100a60c4476986250e0217fc0298079248a1b2432d86a9048505360a1814d0a9642ca09cc4cf09aa04e4269862d0a560ce2267c4d1099e4a1c19c456d80a601e431986350dfa1bb431486591da608fc0a2825324ce3f1a208c21d051210422a6c4fd084d104602b84111e3a417c82d8fff018201e40e781ab23a6479c32681450dfa3efc32b926704a608f2208c05700ee104418881cf059f090c16786568823104485e454b89e60702208c1a7082114ce121852f9cbe18d226bc0d70845087610e83e1034e0a2426b909121163ca480583490182052c94992450a571b2434344d7834e135c79e90211f3e052c05d91e689af069c1a483e30823406c79a840f81824a721f1c057034e103c94943e1a12e43447a1902b01820e8e0a583a1834a0bd48f342bb869242f2158cc6b05130bc4179900a843b41548308f1d20be3ffc17c80c1029606ac8f34183a3ea006a0acc6890d410236020916e80df00fc0ac406b8e0218ba00dc0050bc2006c0b591d100d60d3c09b806f1c563b2475f8e6d251e)))) (q (q (q (ReplayFast.packedGroup 6 0x144c85b408984b600dc0e680890c1629ac20682408dbb0d3413c8ea10c4e05847e386b720e2088c71b46b780721b5c357c2530ae647da313c0d10e250ce684590550076425c18886271f1a0ce4838822300824944144832314910ce60e686c90671189e82a9097034e422c188803b0d6e056c0b0900b05123f1c07081330d5e189c83891fd14fe06140bb46b7a116415484b83110076023431290710d5e3f1c933819b054e4564191828911e51abe0e680df007204e437b86d6807700ec86c465f81c6050230cc04f06f5183e9018b4689ab01041ce43e184b61b5a1adc03905c2040a1aac35b06fd0a3e009813a851b0d5431840a38112040c311860e8077431c8548079039e0a3c12b80bd047a195c8e4803b01460bfc315403ba152073c1478257047a195c8e485f5017a021403c803b014618ac1a382f51ffe15e47df83e1006a3c74146818522b10a3e01d8f7f051e050c74280c90d5e3efc0a887131e390a3e854803b1efe3a140e7828f24ce1abc1298157047a3ffc32b82f50d6d0a3e01d8f7f2152186478e828f20a2011c06481cf1f7e13542ff8a6b047a094c04b819f1d0a179230cc0c9007a186401e80c91d0a073c17a862b0c962d7432f823c8c3349747ff4611834217921f1c3e30c55134e17a862887fb096c37d4315858e0c521e8c4bb08b10a3612b86f884b303340d083d1013101b6014837c80d30a1c2c0403b80d200ec06090a900da096405480d7051a050c0dc86e70bfe01841f0802d02ae1fea146c0c1039e0a3426986190de6095c016823d07fa195c93c85f50c220194200869689a7073c26982570dba29ac11e46dd8bfe182c0608257005a1a5c04483fd00ca061c2008ff0851b03040e7828d0dfe17fc535823d04ae1b7237fc061005a3e9a146c3e10bfe0a34373c1cf14d6090c206c30f06790f8606084d500c200b47b8425980d200ec06090a9039e09641f0814302ae1fec12b802d08190f860e783e10dce1bce0a585791eed1b9e0e783e10dbb15e43fd429188a60dfa12cc03b21520a440a18258852342a40e7803b07c201a4269829087c3030403c8257005a0f82269c1511ee10a46854828d038e1e240df428d8182073c03c834701461de412982570ff604ec009870480d300ec06090a9039e01e4064806902860a34933819b04a606fc1a380a2851b05440a180c1000a1bcc1488fc080d303240608005039e0a3412c92670336055c0b182530dfe08f41a386570bea01a42c790490dce0e444004259839e134c2ff8a6b04b208f2269c4d51fd10a3612c80c10dfe0d1c146428f8182095437e428d819206fc0e384b9000a179201dd0a90076134c0a1828d017202f477d86bb1f0e1b748b08f70851b073c03c828d051e3bea146c143019e1aec1464619839e01e47d5828f84ae0a3a146c1cf0ef20a3430c46f3839e09543798619847a0bfc35b865689a700ec0a1927f0b461abc78386dd1e460a4602384d2851f08f4051865723920bfc103403ba15200ec05c80bd051e3bec148804124ba1fea148c0bd1f0e1fec36e85791ee10a3e01d80b921520a3c2d18619008e0a4432fc2530ae6025a148c06d21520a3c30c80c51eba168c05080b9039e08f432c8b5d243a197c2c78f130af23c1c06f88b105220a541a386e7030a05dc187833e852303147ae80a10172161414888d7030a06cc0d88177061e0cf405a8425012a2c6a46bc0470b461b6404c48b1808e168c2694709a276071a30cc6191e0e15e438446198dba3c8a147c0c5017242a4147815b1162067c30c48b182b6200401e809911570f4430c48018b1e411a147c03d0172481a01dd0a900763d448b0828e87c7193c31a8302851f033c1478041240e056c3fd825707c51fee2c78f7687c7073c11e92790c22163c7dc8f77006a061c044428f819e073c3bc8347051a0ff41f1879502b60a3a3cac1c70f1312e40d143e3839e0a341fe8779068e4564147c1cf0ef20a3c11e86570c8a4724103858f05f640141f18f768ef301e437980a304ae3e1a01dd0a90076073c03c80c924ce066c12980a3068e06fc0b081570e13163c78943fd92ba08f201dd0a9019200ec78386dd1e46011c1fe8253012e067c38443fd8dba3c8c2d181cf00f2028c1a38573008e168c06483fc8e13168c2f2403ba15200ec12991f7033e0aec0ad86198b1e1862382c02501da489230cce6d0bc9163e17a82978c5647a4314403b819201b485481cf00f208f4051865716ba188c8e4865f040e0a5c38282f505f61c2406f86dd020600ec2c7871302b6401430c90368e2700f4903458f807a03242c7925d20951c2601e80c924ba3ee2382c1cf00f2028c1a38cc5007a03240c283fc8e0719742d54701818e0e7237fc0790526028c33080030bea018237ec1cd0062103611e840d00c11bee01b81cd0df30224725823c8def094c0c291f68de701e412a81cd01451bc60a880608403010410046ef81520d0a376c0d703811b9e89d81c486b70d6c1ac85be8dbf42e41f583e5216a44d485844d38ae6134a36ec25500721b5a36cc3d10bc91b5e0e682e1047a079c369c6450cad01b600d806c8da3033c0b0803f24011b260c386a88d8f1a0c27346c381ae108235dc041240d1ade8e4862a8d5f01140cd84d28d03090c5ae86808d53037c09c46a58cb24a1419a44cf835e133a351c03f240d) (ReplayFast.packedGroup 6 0x2e01881cf0076000405c808502f2002c12e805702b602340f5c5751fb23e941f0907880af015c0f5425d839e00f42ba8fd9079e195c357823c82f33d0c3548f0680af073c1508056810b0614187808502f2088c0208a7f24a21fea0bcc30f030a02140bc825d02b645641a38313059e3e92189d1f7054e1892187c1cf066e3d0a14bc1cf04a608f432b91c90c560bc436b907884bb0cf412e87fb007247dc146c2530dad09767a18f1305f20a5a0bcc2b91e0d032e06f835b0196187a000c001218d05ce839816d84462972082c08d03621b447e6818712f901be17881cb040e193c8af863502f60c0c80d82e100de3f3206dc16f20e501ae06f835a800300c401d80db000201ac0828f7f005a073c03085ff14d6097411e410580d6001408285ff252a0184828802f14fe18447df410584f20d34373406b80d6041400280672101041613c81cf252a17fc5358243061e0d12045c4550bc901ae13c800501aa0d3437385ff00c200b401787fb09e23dc2000c0db000200c403590611efe00b4295806080d741840e782f10c56192c2fd8b5d0c0e08f40308253005e499c7df40579eee1b247dc400181b600c40e7807900ae00ec1d08001034e01ac7d2802d00c217fc3008a6b132a478c121823d02da05cc12d85790116003483c8fd9076e0d44082844106ce1864872406b834e00140e784f524ce3f6406f802f00c217fc3008a6b23c6090c0b6835b00ce41e2000c03b0062036c1d081cf00f2015c000828d04860c441898fa5005a01842ff8601240626548f1862b168e172c03585791fb101ae0358178851b195c2fa86fe800300ec01880db21d2073c18880010486061432b8a7f0bea4a54840417981be061c006817901160414282843506ce0a321d0c1cf074240ac18880010486061432b85f5252a0184802802d14fe3dda27ac25304d21bf483c40db8076053406d44f1869a055c267c1c7037e104e25c85e4867b163c80240ed867a0f04076832481b700ec06a80db20cd0afe0cd8fbf05e20afc7ff815b011a414431582e10613193c31a8308857f0bc40cd8fbf03560374099862d0bf618aa0e6c1cf23ee094c15f40db806200ec0e681cf010a036c7a186c905423c1c2bc8f1281b70ff406d90790446010492881ea881b09ec2ca82bc81b7073c18881390486036c32b91c907820872042c085039e06140c382b91e86162418882430cae1964919928502f6040c78983eb82ae06fa15cc2b91fb205842c786bd20550ae60e78311034e090c32b865923924a1410e9159047f0d1c15c41eb8b1e40aa0e6c1eb0062073c0e68f431df60c4409c82a10486037c78986591e0e055c942819b020606fa0e6c1eb0062073c0e68fa502720a8406d83c11eed07360f58031007600f40e6823f033615d47ec83cf07d640ac0ad808d05d641e417088ec87d701f402c807900ae0694908926a839b00ec01e81eb006209ec0e6819b0aea43ec7ec80df0b1e40ac0ad9251011a08a483c90f906b61464307861e879f037c311923306b60ac483c822324a10cde188853304850cd60e782bf8a6608f215cc2f1066907ae0f581850062073c03c8057047e3d0c77d8311034e01f4121865716ba48cc913817b07be3c4c02d80b6847f00c40e7807900ae00ec02c823f1f4a0c440d382430cae2d74919922702f60f7c7bb815b016e0c8c395423f839e01e402b91f704a608f432b8b5d2466472411f9159043a0ac6269902a847f00f403e8059054e494405b83df244e069c0d2902a83d7061401881cd807609ec0e7807900ae08fc0e281cd09ea07ac7a18f631ec20c440d383eb09e107ae01d827b038a13d403c805722b20afc7d28fb11f5e3ddc188828905620fac2678336839b00ec13d8079057207ac15f8f43039a3d8a15fd1f7007a0a6c1ce42b9a1ea3d74188915905120c8c606423f839e0d1c14e823f1f4a0c440d382f10d4a090a11fd1f7059e3d0a0f5c0791f4a3ec40e6c311034e0f9427840318076053401840cb80d61032044c0bb005a0182018c0891e52422c84b80311f1a02ec065800120a9032e82a908b01123ca40188f8d017600b401d806101aa061c7e38185212e069c18880bb00a601dc2ff860914d619fc3428643048608fc0e68253010e41c4065810305720afc1128585216e07ac858859721720fac85a836589ea07120f5c393082613940e24103868e18bc2bc8288819709ec36f400789761792000c0070bfe018400080030271001e188806b14d605dc0038242806300ec044908b20aa0d9401881ea80cf15cc53f403181963ca4018819b1f8e037c017813902ee07240e6863320e217d4311804704d2018403381030136030c16d90b103ee0f3c11290a3071a42da0bbc311034e05da1b2c03b0112422c82a8185006207ae84b814d84f20d341a140319e5229fc838803101963a84188814d0cae17d40308067018642c40f58fc704b3011412c41eb829a195c3228031039a037c17086d70bf207ac1298365012e0124851440d881a05da12cc2590bc90ce601e80d114fe09a4898809a83d3073411e86d303d10906092812d01ce0b92044c03b21160ce436e8f8d011205847e3824107c300d41f0460b8b2a177a120c16f20e102261a6827901a202340df9071030a073401b825b011202fc36b823d21623f1c32b83ab0da21914851822903d2)) (q (ReplayFast.packedGroup 6 0x138208ac11505d50e062e185ea86f3033c020920086cf016c23a436587760ee47b6435b8a02140c63d433d89520e9219cc04b02510cde040827f016d0cd60758140863744b42f44319894a177a189c2f320190c3e2168481088d0ac621682b0861310b424084cb2356111a167c481057f132c2fe82cc85731a0c38842b189020b3422382a18d561c3214bc11105cd0a462d982e6851b12d42f24289896a115a096c0e50301049e0968013024d09a613f834282f305e4443425d86f2005c1c042598ba2176a121c4c709d108fe1688324847b13442594223885a0876199844483d70cb418c41e9886e11620f3c33309961b3427341cf898e12ba0e6c07700f6040c0e5c42f035b469c36041a98b520c6a0d3c27f068105ee08e845c82f3155444a417381fe06320b6c2af0b3d0536163831a8273074c1254133854e0d3a082c07700ea062a042c08505120bd484b4103885e12c2078c07d257103b6328863081b7012404c40cb875232741ab91488143032c0d280a08197032c7fe81ad20c9032e0d581a7035e400205cc0d706c902860d481a7205d027606180bb01823e8204dd0dd07164352046c03d01310216144902a80df02ac054857e80d70bcc099406781e20b440c0403781a2010c01b403b81ca06440c0403983f207ec16982e680030004863400b809a0a42000c001007642a400580b90072030c05d8005028601ac0338f7f01b605447df4067800a050c03380db02aa15d47d68fa509fa04e2033c005028601bc03380a1010a3ada037c34d0e1101ae00281431f56036c0654039807201ac8b08f1c80d701ac01cc00b017200040a1803b00de3c747df808d02a6414483680390c061b5c1f082531efe47dc0cf803d229a0272037c00b017242a4000803b00de05340818143061e02340f580ed039e050c08281850135040e0a184fd020604e61a681c68207050c187808d229a00f40f5406f801602e40008143007601bc1a691f5099d01be01d80012152050c187808d03d600ec000814321520c3c0818105030a067c037410586264562081c10500d7002c05c90a90002050c01d8103069a47d40354105a152000401d814d020a15d48154105828e07a2081d161061d03b60768ff3028e4122076c153029e3ee2005c00b20cd02862ba815521ed002e01d80012152002c05080d5000a050c076834d00d503b62ba814b0af240aa06dc0d524ce066c02282690132001c12040a1829a0282065c1511fe102862ba8066810b073c18882430cb24a140d3823e80cf05447ec4057897a1792005d0a9039e00040a1803b01aa002c03391610b463c7402b870880cf03540e78143010a3c747838067030a05e41a681c709fa054c7af406781aa050c033830e810b050c04680851f7e4144050818507fa3dfc01e914d02a641b2050c14702a63ffc83684fd22a102160a1808d01aa02140c280a1069a071c27d8713034502860e781eb007a453404dc1e901be04e40a990f6810b03540df808d069a0c4c0f5400b8076035485481cf0002050c00591610b463c7402b806b806206fa02bc34d1e860c44340810280173d4401d800101aa050c046800b1f7e41440a9803920da1b5c1f0860304a6015c7bf400b807600040a1808d21520354035800b03d60d343ca400b8076002c000406f807600040a1803d011a035485481cf03d2037c09c90790072054c14b90f7076a026a035c143011a035400581eb00cf0d340df4057a3ee00f40b64031833a1792005c1430c4d000601d8031000202e4050800b1d62015c79a80c3017643347ca825920b63ac40338fcd1d6201ac13c834d019644ec0c281c480d7072c7e690c105c20bc4184820680af4584000800b00d63e5482d80a100763f340c3805704f20d3406580da80af002c82d806b1f2a3f3400080b9006200ec037808500ae406a042d0c105f205ec31685fb040e072c0b9406fa182061c17881cd04460412035d161007600c400080b90016416c7588fcd00de09e419c834d20e600e41708085030a01ac30f921f09a603b480d4085839645648fb901b04a60214269406780ce41ca0b6c19f013b0f5404d406fa1820bc47e6806f013a06140b681cda0e6072c03582072406187a04ed15914fe47dc80d907304a605ec0e5803905c202160f386370c5901be7588573068e29fc8fb9073054e01ba005d0670002002c05d8fa70002002c06180b9006200ec04e81cd008a066c0428099115620020e6c09d0062073c9338253047a195c91991c90c5615e414482b0813b00ec0a680010016030c00280b9006200ec0e681e9005e15d410e804720f21b5c12985730139087605c857314fe025c1469078813b001436c809c83d3073c19b8fd8839b073c19b90f48017000405080310076002c78e81cd1efe07a48b08fbe83d30f840f4905105ea088c02092511ffd07360e69061017208741a6819b02c206fa10ecfbf1d0a0ce435b9050839b08740e68f7f02c20234828825b066908760508fbf039a3dfc17881e987c218ac828864f044601048af92511ffe037409941cd857e0732005c03b029a002a042c34d03360faa02bc15b0f2a456201bc2290739002e005803b0062000402b830f02c21b440468229010a3e9483c90f9017e00dc12d81e921ea144c1d590e4810b073c18882430cae47242bc821c80af03d40cd82b9061d) (ReplayFast.packedGroup 6 0x16417a8f1086d3016c02c840706d2151c3ba877f05961e121b4c05b00b2211c3f6888d05970dbc17a8f0e840b15142a0862e80cb101c3f6405189d6030c36486dd08f211fc3738715103a1f5440a88230efa151441285cb040a140436f805100660da403285ff001a0b2c218866909d11b9e1c386df803a003c1bf814b00b640d236ec6dd00ba016c0a590088dbb017402c8f268daf0074007837e8da7016488e83931ead1b262ec864500b601647ab814b20851b1e3ea82fd0f691ade2e885d88d5f03f4225462d8e82101c3a4447988f218b488b462f8efa101c3c6447980b611e43c1862d08ea1e04243877c88f313ac31685db016602c42e785df0a8e1604317911f0722209c412856f105110de2e8805b086e11e2322c0b30ba21382317c0591ead13ae275862d0bbe19142a3862e8c8b1a943ba462d8166096427044eb89d602cc26f44eb80b217c4275814300b618b405380b308421a842f24519a23a146488f462da09a052c7b244eb8c5a13ac23f8645093a1d043a585c309ce1b2c89685e90ade1d24354c5470e351916275862d0166138431785470a2e14e423f86450caf128c38d462f8166029c21391108c5b13ac31687470a821962316c4eb0166029c251849d09c218b432b84270c5d195e2a385410f0d18b605980a700ba016c00e800f0c5a109c2a08825108a22141bf836f214e0bd481e462d80ba016c31644eb8cae13aa18dc31b0d95195e24e84a308fe461c35486570fd51aa6059849d09c21a9602e805b20860bd485746818a6617b2275c47f01661d043a587250bb216cc2e8873709c213ac194868089d71d0402e805b0c460cc4393832102d613ac366873d02923a22340d1a10a671b1c38844f589ea14ca33fd17b088919ae3ba871b05fa1dca334c68f0d9d19663a4855b0e89195e3f187dd0c661f6a325c36f214119163be87870f021dfc3c2842d06de1c1c1cb864d0d71190e413855b104518de2e487030e0d18ce216870709ce18c635986ca8c5f1f6c3ea801d001e1f9c1bf836f21fd18b685d82f5209918ae09481230c4f12f422b461f808601c230cc0ab0152160a0eec1dd04191846073801505a6048a125c27704ca076412545f58aae15546bb45978aae35f22bac5750b2e229c07e89de8b2f03e407f89408aeb23a44d480fb177d14ce38b873301fe1c8a27ac4f50ea203f43af44f581f603e43dc44f1a31a062a267c5e10bc9125626384aa886b025413743fd804612cc1f543cf80fa020415383a583e209aa1bdc4a30bb5008e01184950f2d021681982f12025008e1d283cf004606dc3048611010a1e9c1fe85db06f61ec21fec74f0106007c008807f093e129409287a30e4210b407d813109ea3ecc7dc84a90f550dee1d280af015a173c3d78583068a1ecc2b8833120660bd484f40858c2206dc1d280ad01020dec3b68239068a1dc4198808486f7184430483a5015e02b403f837b02e20d1427183fd086a08e442d84d1113910d6040807f20a60bc482c437b89e20dec11c886c86f718441d280ad01020d14042431181f6144a042d08905ea405a011c3cf074a02bc052807d004600443088311010a10d4267861f04b211fc2cb842106f614cc421882110ce20c4217836b088a1864353918109560eec1f082f5214914ce1d283cf0c220c4421a84cf004600442cb837b015e029421085750c4e17d431585330f3d17d62fa879c8c570ffc1b590a505ea40e2313c5f50f45187e18884350aea1e9c2fad1310be9133e03e807f097a186c0d181b1023e1cec17e87c0886b133c04283110c220f3c1d280a5086a02bc03f884f09b6187a30ccf7505ea3e2a042c311014a021431380a5086a1862313c84f086b46940e040858c4e12fc30883cf074a02b40418345010a18ac21a839f1062131c41d462b90f621b4263889c8c4f15d42f2461990aa131c43143118c320c421f0c3e11ef20ee47ba43e187760ef481c431187c20c441e74597897e165a312c1b1094d0c462308611074a02bc056834509c206c41884611815a008410a8611230d0c46040807f07fa188c19883110e9a04c480e43e188c20f3c1d280af015a008403f84db07c2173c10a83450c320ff4311833109e205c43b84623a05e0bd484d43e1814a176c1f084a30381187e0b883fda0020bd482b43e1874a0f3c1f085d90c22118405784db07fa186630c886709a2220a30cc4c5099621ca1fec3a5015a0ff417a82f3068a426a1fec08100fe400480e823907f918460568021041a151410a43e188c202bc26d82c900fe1eb43a787a30f5605c421784c5095a400417983e10d89183e1ff836b2211182624c82588b1312dc2c44607a25a17aa2cbc08300fa008c00885968c0316ac32d84448bf7196c2d545f9897e0f622fac5650a65165e1bf83da8b1f192433444958ac61ffa0f4c4b5092a07a22c4c08300fa106c1ec4575815a020c1a2801a87fb0ff43b645338ac620d2295c48f2325144e2168485088d13d62e68131090a03ec234917b088d13ce33586b089e321cc19887e0899f1d3c2b18768896701f404082af04dd10d62ac87aa87fb05c443643cf879e1e4a1f5c3eb0ab6155444d43eb9116154c44843e18cfa0c5a1e7c5630fd10ed6347870c874b007c09d91a50281083e13b81d1042e083a0f0caa7152a0db454341df83be07842df43a189e6))) (q (q (ReplayFast.packedGroup 6 0x327401380170256151429487150ee61cac2aa87270aa637947038a09098e15c407f8ff88a533274013801702561c5c38d87690ee232741ab87170e7a1c843a280ff0a511cf67058d531b5637bc39e87aa900b156c706440b8816327400b824903fa1a64139480186860c82294c5291fa11ffe12c849d0fb51e1e2b78da48e7b284c07f8daa8b0f0bec53045298b22161c7fb440b993a007429482ad081514a664e801d04e614a42ec834f0bbe174419b81b9094d14a664e8027002e04ac1ab835f06ba007438b85e10ffe15141a78329063a0cdc0dc85bf0fb6175439e872b0a521c6a39ec73d0e2a1e1c393473d8e361e2c391873d1fd91ffe64e8017049207f23fdc56b0ae237f23f4c56b0ae2369a3f0c0ff01fa22ba39ec48f0e791f6e1ae80270ba21f5e09d847c8f7315ac2b88bf48e372fdc5fc8bf317ba2f9c5d3856f098e101c891423b84761c6c26784b70f5d125621784948f5f02ac0e2443f887e16fa3d6c42f0206460c222475f89a236fa38dc23b0f5e09943af82ab0e363274013801702560d5c3d687b90aaa0bec52c47c185f6319a3dcc55514f51eb63d682fb14b91c6e155871b0aaa28fa38dc39b0e362f745ca8be717f210bc26384950ce62df438886968f5f17841248c9d002e1eba3dac247016d1ece17d8c508f63089c2d047af8bca1e7c1e581fd04e506b607f81ac8f3f1e7c3d347ad9396343468a8d1f19da340c66c80ff0f57131c1b78fe48f4f151c2d0479f878617923afc41b019514a63af8d9884771784157879f193a0d741af84cf0786167c2d0874d063a16fc294823a8f470f2c2f2479f882e1e761fa859e8f2f332c2ad8cbe8edb1db42a847958ad236a22a8c5030ae215423b9c5550ee51e4e26584e8861f03fc187478d86de45d23c4c9f11ba637046ea8dcf1a7a03fc2b784071fed1e1e2aa872b0f0a1e1c07f855314111e1e15887728f0b15542a98dca8eff1c3c2f5477b85f6320a3bcc2fb18bd1dce2a98e0e8ee338342ad8e148edb1a3c37243818ade0e023b4cdf70ab638023afc9ff1bee35246e080ff06de120c7f1475993f6156c500472f8aaa1cba3a8ca070ab6284a3a7c48d09022e7a3a6c2af069d1d260ec827d04a11d162ad8a068e7734cc39d8da48e7b123424089288e77101c8c7472f8aa6345a395c5530aaa37e2393c5530aaa3682391cdab0e43156c6cf471b977e15545e14717850215fa38ac71517da154c5f747158ab615545fb45ff8b8617fa378c3fb071906ae01786f080d706ac035423d886608f2031c4bf00c51a5e19791a0817702ec34b471380ee3a0a384c0b1003a02cc64e91dd003510de24b84368e0300f4380470580ee01e40a6470387ee0a0405b46ff81fa144a37ec545230d09de13b82128df7009400981fc8df3074410846f785a20c8210bc2171ced1bce025812a8beb17d4379855d0ab635d2379c5f51c1615846bf45f58aa617d2373c4b508b1054e0a98efe8dbf2e8c69880ff13a1031e1b8836f15090236063808c8dbb074c0fd46d38a1600aa364c325068910a60ec84288d53033c03944df87e6137a352c02f018201822bec1d1042915ee2bd80b50af919fe785814b1f7919a602192068caf12ec22e4645885e1112316c42f043913de27b85e487270dbc2419100871b0e4c1c3838d22250e4e87f8393220917fe2b7851c8b4b15bc19783808a6b16f42d9847c8a630e247a443958a6244041ca91048a630e2c1c6911889d7114c36b44798c2a168a1b4cf5d077a3bf2165c5350b5e14c2102c5a90b4a119a032c3d30bc9018e04a83dc800b18b4031800508f213ac10285470bfe019417f83690946191420382ca8c8b0074007837f00ba016c423888d06de40d417a90a080cb01943f145ff9012101c40742058eea00142ff84790cae18b4031847908fe13ac38d87830efe127410287850f021e1c1b7842d0cfe1c1a316c0630efa151c32145ff85fe1dea031c005014e018c0a181c680c717fc0028479016602c402e805b068620a43ea88050e5a0cbc24e84e10c450016002847909d6016403184a30e821cb41ff86690e5d17fe27585d90c8a1b4a031c4eb00c6176432286d30d4a1f52031c4eb000a17fc031816308f10c2e21687068597156c43a406380c613ac00e800f05960dfc02842cb80c6001423c847f0e5a207440a849d2352205a031c005068e13ac16580c3005e18b40d8830b0d92018c35486050c6a0c32364c4eb00ba0e1c36b90a0861700bc061805b003a003c03086050c6a0c3418582f506fe1aa41c390348d53205407f87588c5b001427585ff8e360da62a3862d0e590b2e002847905961cb424e83690166017402c84db1e590da63ea80b300b6016417a83688597001427582cb0d5218b2165c479093a02cc02c84e11ead014602883871fb9014602c8f04800b11e4275805b00a20b2c002838702a2052c7db84532069001616580510d9213ac40e80050efa151c4138405000e204a218c11f03810b2e23c8051092e0b2c3ea8431102d0b2e23c8051092e1b24275805905960ffc20385ff08621f5c334c4bb0c5f0ec42f24431826210c22ffc85d0a8e1e02218c479092e02cc02d805906d3138478c42cb80b601643f1885102623c42028c6c900b6016400e800f0dba01441bf83690fc6207442082cb10e90da600e800f09d60dfc1b487d500b6) (ReplayFast.packedGroup 6 0x15543cb423782f6133c031823709720a7a031c4bf00c508de1cd83a907660fd41af852d106a15542ab8d691ade35cc26385c3046e1c2c0e5477197e215845db46e387da216a11bc503085e052437186f5020608dc2a841cb8ae2170c2f4417b8ee205ec3c580ff109e1da411881cb0ac60e6c42a41cb9bee378c1cd81cb1a99216e20d83a890ab2d245a781cb16411d463a8912f0751213e706856316c920062b18aec8ee3061403183b3004e0ea405a83ed07ea05b43b8817b002e04ac0be835705861ba407f873b0556200418e8acf108e0dc47f38fe50bce3f5a423cc4105f6337a161ce0d0ac2360211bc23705851e7e15a879e846312dc267417b830a08c4031817b0bc2211c89780ff0aaa0e6c2ac8b45169a072c58e4847830a08c403185550ab22d6a41dc0c9012d08c63a283b306be009c1d483f507da02d40c2839b02da1dc411b85550a5a20d42ab8d69046235ca41ac5550aae35e2418c0fb11e11e2625b8788858705ac16183248ee305f4413417b830a05ec0318770904f0d0c1914825899617a2411c2c50b9617ba410c5030ae21472409c555166d201640285590ac6367a407c2b5069d201659b855516751ed632e85c5085a1eae26584668f4712742e885dc8f3b03f445147978ab2264a3c5caed0ac62fb23c4c41b09fd1dc62aa87708f0f0fec3bfc5670b351d4605587508ee7151c2ec47718ab22baa3b6c7450ed31da42b1856116591da65ab85651ae91d4605a83ed07ea1cec8d6859a8e8b155c2aa855916511cf602380988b1f163c17140cd819a026239dc3ed0f391cbe1f683ae8e570ca41a7452d8a8214b2393c56113b51c8e15585a08dd32fb42b08bb2853f15542ab89d682f7155c2aa8bae80c7018c37484cf079609bc138829f05560d0c18f832305ae05ec0fe46e98bc20abc3d1826e8dcb15543e2467981fe0732339c8990aaa223a23ac5cf0a6d0f162e98536867312ec26742c18ae20b0218acc9d07da0f7211dc4cb1b6505ee009817c82af12ec1bb817a829b03940914063829a12fc04a83c500c612548de81a3067206c40d9816302ae11d411d8727046e0e6c5e18ca319da36646c88d89224e1b1433e8315065a36b211dc095097e12548de81a30672055c0b18475036606c438a823b012a12fc24a91bd034603d43b985530aaa1cbc395878519820cb41584339867204a413980150a3309d41284495804a009c12880b5193908ee958823b092a1d2404a84bf0bca06cc2db85ad0b6a146429b8673100a19e40b581368cf3068c8b091ff0be217cc2f384108ce710bc7058e15199638446a989751ba60b1c280849109a218da24ac23b073612543b446658ab637da122c027002e04a2031c14d078a025425f80830bca1b942a38063016a091464e8e71011f005c0fe4063812a09440478015005216641bf80628ca70a9c13944958ee2131c24a81490d9a13a4246863f9aa6156c6a6449b887a00aa1e2c1ad029909962e3832f0bd506b625f84ce829b06b411b839b04ca0f140a6849b0aaa154c6d08a090dd2330224dc5550aa637920a6c1ad04ca0f1424d8751078a053228cc49908e71744239414d846e0e6c3cb8171029a19ec33981030e45126e0d68265078a08ee11d8dee878b4ac43a4823707360f142aa849b0a3232846d189df02e2053433c86530aa219946ce4519878a0e6c11b855509364ac43a4842f0a32282c4e282c70c7e2814332c541059518fe28185c30ed914661cd82370aaa1ba4661823707361b9429c8541197a140c2e185710a32154224dc6e50a8e2af21e2c23707360f143328ca31b5a278c0b8814d0cf618fc339823d039e36246cc84b7083613fc24d878b0311199633283c48e4346140814665846e0e6c3728547131a1994374c171020646140a646e5a56216742cd827507da1b92332c54714d90f163a48237196227e46c88df101fe0b1c1e28665241a0c54194832d0e9a340a1e2c2e303c62b041558547045909960d687150106099405a824504ea0a0464e859f0b3a005c1e183c50a8e07f473885e484cb094400a8029193a02ac20b83f50b3e0994157837f22920712372c2510d1f00a464e42318b8615c42a882310ca60ca43bf4231885e140c2e185510dca1ba43478673058608c4081471b81ae109a294c3f50afd08c60b58320835b08c405585e10bca12dc0d681c4839712340e584948477156c6f141ad84620fd41f680ab047606b228cc6e5078f1a2428e42c189a2447a123c5c30ade17a20d6c5e10bca12dc1cd824705821dcc393872b0aa615546f28d4f14121254217848d03590b062a9855517dd091e2f085e5078e12dc12482470582461c38a82150ed21dc42948dab1b2234cc6d284c7080e146485d45298a52049c38bc1630bbd14a62948770858317842f284b70e2a0f1c16085cf0ed21dc43918529024e058c2ed45298e7a14a407f855b1a9a378c20384c71fe914a64fc8a0713aa131c203836f22110b062f085e5096e1da42f085e5096e1c541e38549054e0d3c19481c1234a1dc429480f505821cec6d542c185620b02294c73d0e760b3c3c4440b8f0e36aa160cdd30ab63722131c0d9058108c664e835f04761c5c12482470bc2179425b83cb0786102c294852d0bb2177c2e884a7042a059c1198263046114b62e7852c8a53327400e80830a520aa43da45298e2e)) (q (ReplayFast.packedGroup 6 0x16400c800f0c960074428843706ce12743a0814702963c0401881248c9713ac02e805b20110076275800500ba016423290ad1e4e052c3a084a31082207402e801d001e21d41bf864a89d71f8c17a878309d61d0440487e300ba016411980b100b64114178902906861bf415a881d10f214fc43e48098f0602cc053805b00b200740078547103a109c81f8f11070e0e4481a904109460dfa275c7830166029c02d80591012151c40e8427207e3c441c38151072240d47db84eb208120263c1805d00b21f8c119887505fe202415a855b10f92cde157859c881f0bd420749e38ba22cda448c09513c5193e25e88908413015491740038c9e1814030800304112cee156829d016d2cde24c85dc965b07c41724b2185aa0b9a58dc0d724752c4e25086e6961f07c48ae4b0b885e03ec223863d235d2c261398271053a094257ec4c723412bce1ca8f54889310bc22448f3865a23ca578c4bd0346044c3b84421814e02cc210458b887a0d822bbc1910fb514be2c585770a5d10fe2e9843e95bf0d040e34a27944e439a12fc08315bd096e12f90bf1f46096c83b425f95e2095412f8f9895e33e2412b907487df0fbc2704a27a216179c886427584ea09322bbd1d7144e095c2bb4aed83a6093a33fc67f02a2051c78b4aeb81d604ea56fc35700552afe13f8250951b327400d4a8788ba16f41734583850e160a537ca8705622a32531ca6114de0cac541486790ce4a6c525487fa1a641ec12a90c2868302a41a0410b821600aa437c2d305aa00aa433c32f0662298a42fc87f10de131442f474f8e9e219c5dc4a95886613443834a6b94aa131c52b410d897a44ac015810d08b117e604a85f8945b04441754a25865a0cbc601491586562452447c88f12ae13444a64a1592c2284e2628954940f32341988c14940b355c1ff8d8293ff1da45178a3105fe22ca4fcc0e701d216fa4f8c0ab038d278e25f83da8b0f291c2c38a82926b0cc431148fb867602da471c8fb11c61244241895491f736344a4848b1a69238e6a08485126921ce8ab80cb075a456a255c8fb05f6238a1cfc87317710ce62e68433073e13444e583390955277e2d985da93b708cc35d822c939713444e549d7885e10b46dc49d1885a2aba489c91305c9272e2199176938b15a428e45e999e22f1c17d8c548b5317142d485e890f710cc43d499f894a176a4cbc4b9099d265625e84589327074c8d1472b856a1caa4bbc85b0fad25762e985bf0da71424369494b809e0df44a2c02903f516a633a8468895b16a4256491b86661d12489c1ed03e600aa43dc5cd10f5243e2e385cd1b8921ee098887b0959235e2fd8448916f125c2ee48b185fa25aa457c4d1047a05fc34b47fb89a235821e4c08307911a4e3fd86931c0522ae17e8c529147315c17e894a913b44c43b6489b8bfa17b2160c2c10aa615642aa8b5886370c6c2744895898e132c6dc48918226128c22c488f898e132c4a547698ed20c0417d88b4911b34c41588d3a911706b43b6488785f631b2442c2fb15f9220e17d88fe90f70ce4234487385f6311a436c2fb14f1219e2438b9c90c7173423446318c6213a23a2c6cd0e161d12303c3290c0e1a9a42dc3f3075121561f683a8909f12340f39174908f17642ef85d1094d1d162e284cb0e89204e265824686bf0d7c67247ff85f631ba3edc32504d20c82349c5691bfd14ae1b5917486e703f4295400d801a1a4c1b942d785ae0c7a3d9c4bd0226128c22c85b106f51e7e202840717351e5e3cb8be1098a2f523cbc4cb098e2f22191c3210646020416c478b80fe02041914771814a071a16cc2d705b200aa0d1c07f00fa068a3b4c8b705fa292a3a8c1a30192071a18ac31507b51c9e39389010602306a393c2fb05fa246a371c4a30bbd14b602a9248871f14cc2f4435f85f631221aec54522a90ce634386c085830b042af855b16ad0b06705856316c508de25a84ce80c7018c11b86e9046e0ea41fa83ed00c60b040b6873b0556211c2b08ace8583018c11b876880c7018c16084b5093e1b8c27f42c180c60ce41d483b307ea0d741af852d071e0fd42aa8727058208ec3a88571223d1d462ab8d728e4f37346a887711bf6121c39342c19b7a37d41608dd88e4f379c6e68e0918fe37ec26284330a060b1431b423b898e08ea35fc32f059911ce63b82fb1a210e3e24b8472871312f426742378672018a0ffc38f071243fa0c4c4d11b7905ee31d818880c707fc0bd80631786178411b879f155507fe0bd80630d7e2f0c1d9835f002e00a41d483f5016a07fc2968c51042a0bec676860f15551afe0bd806307520fd41f68bc302da08de3d98cec80c7018c0bd85591025018e03182368c1f151c15a822c846f05ec2ab85551ab108c61b587ac80c7178403185e482f7183c11b817b0bc21afc3a88231036e0ecc4d68997140e276c014801706ae07941b881ff20f91afe307823702f6133c03184b90e4d183e11b817b0d7e1e5c3c381ad07520fb43074787932e158c503460f87660d5c3c3860f0f16440c26884c70ffe37023cbca15035a0b0a35fc237099e018c1d483b307da0d741ab82c30f0e183c3c5910309a2131c6e085d10d7e1f6a3c5c37106de34b2307cdf71aea3534263860e8f0f378c2b08d6a8e4f1c9c50347458bd21e1c273439b891a0dbc222423782f608dc3a281ad053f) (q (ReplayFast.packedGroup 6 0x5dc696451d8576187c28e83dc97f3106c2d046978bfa1a5a5fbcc7d0aaa321a5f6cbed12de15544ba4bed8ab6154c4b64be7843e1d2413549b19276156c49f44f389e60b8a4d5c9ab13612f762d985b90b7a077a233c43309a2119a5e8cd650ac237325d9c4070802359a5d3c109022e00aa09ac0d70269147e2e1851e8a7714ec65647b589061ed2256c547095920962e28824972b12d45d94b67896e32024c9c05916cd099e13389928a5f47e42974b7d855e09b2521c19b1929272e0c88c968dc301d437049ad8b8a272a476cd371a8a132c6a148b78192036a0ccc0e5033205f20bbc177116e0e2c1c18f52916f43fc1c88f4882ef05dc8804801896a127c27f42138506084a374cc1104e51a0626586808a0f174445b438f8a0e23b41c789ad1729141e40086e917ce0e3c5ca91a517a22fe45be84cb0bfa1afa006c5010a0e00321c7c71517da0e3c400cbf7174e2f421c7ca430ee6151c2e88bd10dd22f9c5fc84cb071e20025d3cbdd174d0e3e3748be7071e171c5be41d383a60a02606c4c70d012f763748be709262f725fbc6e917ce121c5d3438f966e31ac2b383fb071d2f768d288ec9767127c22c40ef81de197c22c4b8787ee15fa3e5cc0d06f91ba637487148f9345ec23546e98dd21f243c484a511da12dc4d68b95036e1f2c2f249ad85fe2df23e5c9ad0bc204dc5c3817117b91f265f687c90f9615845d9841b139e151c521417797ee443a035c06b24fa05da28fc5030ae2147a656c501048e32ae10185fe939f273c2d04ca784563296141821493bf277c1724ca3893e177a608d25f03f111c6238813e8cef14f488e44ad8556167218bc70b0cee05242568316953b0fcc60843bb9e9a0eec7a541e187c240da063c0c703c22a72122c04d048a0dfa650c015004a049264fc0a9037d23ae5d1837197360dc45ce41e183c2031c1b58a8e915301341aa40c7818e07821f3c8a907ce03ec07f88ea87cf250c07c8bc0867b0f9c19e449b81d2126a066c0450199325e072817c992b03240228098906b0b5409e42c389760b0c25d8834991b289460b431b898e0c6a4f5c9eb179532062d685e498ef009400981fa98d70abc2d04c6390de0ba2610c3770cad30461ab8c9c981b009c00b812293cb279407d80fd135d27964f280f91789302e6058fbb02a23c52605c14702963c22602c4c71b85300e2628dd697ff36d42658dda97fb377c44a8df2828b413c7b581451ff12fde1c38f54922b31c433fc56315fd06860fa812105d1039e17282eb01ce01140d08099097604920a9c67f029e05540a9490d850e02da418c831122a0cbc198890c8497092c7b7454d81ae164c1f8854c97e70c8412841df83be0942331c6350cc52f0e23f85de976f059c09e8013229d2da6067924296cf033c19b4b63809604925b0c8d51663159449d49e18ac6158459848cf8ac2233a4d8cc7f1a320cac66149ab935630741988c9493570cbc1968c08922b20c448a892291eb23d410948319062242a4a4c0c10186408a47ac57d04690ef63f0894886cb0d947f0420984123fc41de8f7284130efc1dc8f7081bb037410448f3809a04aa450c8b3117603fc450462380860e72275c4eb0c4522a645489e101fa26aa418c8f311e91f863f0883113612c562b18b1496bb3154652832b19e1246e6558c63065633ea150c2a10c891116216891b08892d5e1c2910e904f129424e84dc879f0054014837e834704440d140ad847e0f3c011407f815a020403f8826871b14e41c64b4b8bbe0594148c2910bb12d1e792854f1e5d08fe040807f047d2c7662d855b18c12c6e2ad8dcc95c331c4546c55b18e9299e2af8b00942b158c5704a038ab62fea465c563119527ee2ad8b7893d72f4c2038b9e91c323a42b088e093bb017c50149cf9372166a447c88f142a25aa154c2a904e5271e4e2853683b708340ed82e4938b0a0c0ee406d802a01b24e1c0cf038126e61fb8a66934f14fc4e2405380a6015478847598eb24a524c8ca8d06ae006a4c3c04d08ad23968b988a5885a45f2140c28104a120762a385de8bbb127c2ee4765850e15fa3acd29105251c3e2af855b163903be07781408cab004c32a46e385920c5a370c07900ee3dea32ac02706f9149617a881c8a3b034c039427d91ce239426588f083b3076413e820c878f033c0e343b581c604f2142c28504250e66437802b020e0b9a19dc3b50bd9017e4c3805f0676269c0f8852513f50cee4e389870676270c163839914020ad437e854713fa17642ce89b90b8617442b382fd13d6229437189cf13ba10b44fd8501078e03b6076851c8a4b158c4c8433b938e1d9400e8759056a151c40785a10b3a0cec58d43998ab627ea02fc9c700be261a101c6510e1d017e4fd86fd13fa170c280855b14020ad42a385a10406177c11a83fb0dc211fc02f89cf0caa0f1c1cc42038dfa27f415a85470c1e167410185670a490f1e29e86fd13f90c8e1e3870c81d7016c19180eb005507460e8820c90fb140443cc5c90c0121d6199869490bf0bf43ee474b803a1d2c00248519012176a3f6c7e70ab61fb2425c0c309d921062168466903b0bcc84a48098ba21f8e002864b803a192c42f474b8e96132c39b478380b640a23a0c7090bc9192e26584c7109513ae17982f1201d112e07f844a86cf0b1c2f7401d89d60014261870900ba) (ReplayFast.packedGroup 6 0x149442c485d970e1f5a42cc399004a016a117c2c1161e07c4153822e90af001c2fa405d80ba466208ac1f3022921462b58e0884770b14607418984760622422c32f145d08be5f4822e8e7b1cf45be423391ea08ca3afcbff098e1d7a2bec2b5046a08cc2be8283069d04b609682e683db20a40f981ed003120a617282eb0236149200cc52500320b9a3c3c7871602155458147878ab2158c63d459d85ca0b9c63b8b62853f0a7c3c342e985a60ba209ac59d069e04d42d0438d8e7a09b21c2c38d1e920e147a9481981ca1f6a40bc525102b043c17348098c8a2f7a3f7cadd159229b44c6831715811fb62dc84128fd727e409245978fd6165c70847eb8aa615746bd4425815202d421247e791720784542473d8e7a09ba3f1c4d502d11f7659b8c6b026a1d3220bc41d082e02da3eac563163d1f46014801703f506260c48dd88f7b1e7401547a584461c2a087c121021d1c2625d87a508b2115c1ba87088f4b12ec21c84f50e120ddc22f479d930e116236bc6d70f11043e087802a8f1f157c5aa47838996226a3c0c329113519de21e86768efb0b4417281f30d3646640728124862f0cc457e84c702e20c5a3bad1c703811d2e2aa8c2e8e831584613473791da131c2688d38814f0eec053473384ba0d82278c45105cd0efe27884b0877302a40e24369815606fa0f0c1e10296003e007836907720efc77d472d8aaa2a42387c4310f390ba665082e881030bec57a4005800a0202384c005174d028e00280a2826b001409a46d7800a273a369c00518c5126e002849a8d8f00143694677800a257232cc0051219192e0028b3a873300141cc4643800a26e212fc00504bd14d600288fa821b00140864525800a21ba16cc00505b10cde002833681e3001407842b7800a0ada23dc00508f502de00280b68057001401544f5800a44aa21bc561124910c607f80fb11bd10862ad8d3e877715542ad8d52859f10b443e41478a8e1e8a094c56315c5042e2b18af4820f058c38140d181a2156c2b18b2281a31c3c6a740b3865204ca058c09504e1029e6a780738aa6353202ec10700b700144894059832206fa028c375236d007606880728033001408d810a801f0eec77b40058162014400286090f02017416740058c960064058805101660074007800509861f8c29a82e7024a06743a0401d82520074053805b00b210dc21087370f0207042a3811f10ba101c6054129814e211c2ec85b308620b9a059c005003a2064263882880a3192c02886c70e59014632580b109ea182421b800f003204a436b80b3014e1494213878f00a2051c32c44f58e6e217c3de40b18e1202c427a80a70c96016c32180590cee054c08f87d08cef19dc27a464388c2192c3a584f50e120a32058c4f508c2192c0588019001e1f8c33b85db0b6206dc09186e689eb13d423087e289eb13d42ed87090a0b13e42f244f589ea192c2d9850505cd13d6230864b0e66006400787e30252190c3ba84f51fda13f43d247758e12104a321c4610fc61df43c186428c971dd400291a50c951cce23f88510e1202c4399847f0eea00640db800f0bb616cc173828d0249140e28189a68e6702c423f81b70bb616c412c877500b6016400c800f02462e540a987330e6e120c39647d1851a0702210c709000e10823c7c05b00b240d43c7903e8f4b1b5c028c0511fd514d602d85348cd7171c198889a8a4b20243f18773234a19aa02ec0b100ba016415385248f1f0e1c78847838162029c02e881d056a151c25289da8eeb06ec0584747998240ba392c09504e514960f8822a859f1e942b1885681631f4405882cf06861c943a385470a4a0cbc3c7474781620d0c39287d10e8e0cbc292c05d0a4a1e0a3a3c89f0ab6224a392c7ed059e151c3ba4677893e10dc3f145058e120064007841302490b3e058834300ba016c16785050a4a40a2282c05d00b60bcc28242cf8fa202c41a187e70cee1f54414832f0bbe17642e8881705fe1cb425184a5059e205233bc5df0bb2173c2e8867710b2225c3f5832f05fe1d1c25184a5108a0b3e167801c8cef02cc02d80590a7a43c468f87ef0fba41147ac814b07421c9433b84a50996007268fc05d00b6345617982f12021344625a84fe84af095c84e4d0d885a18023e8c0b100ba016c1a187d11a071494814850585e24022006c505001933ee660902c96b32d642b28d768de31bc48894119823216cc1bd4ce584fe2f7266fc0b506891bc63788f58999f033c0b3862308bd2fa63a4826c97af156c5e248eb91d62efc1b58bae8f2f1e5c5f48bd69997021c7b7421984321352260c4c10bc913ce22580ff09e5332603a807b1efd14b603b852c998b0bcc8784cc388ca437a660d0ef08ca43b21f0d015204a153c81041e187c207847bb83bf208d036e1e980da997b052c0a38f0282a33ed40a88f0c8e0707c417546938d2638021d7c3f5075d0206040870297d32fa42688bca831306246fd48ad898e13146a0425785ea40c206fc9e5115a03fc47740a3867e0b643ed4035806a02f412b80df030e028a06cc0d9084d32ee03c80751f2514ee261853a996711948144cb1804e3272657c6cb09cd18de2438433098a18da585c48f1615279e2ad8c4c89ab033c26a47e187163c121dec7e1077a279c07c8bc6995b009c00b812a8dc705c421792650dc532562ad8bb49903)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x142425283b70052009c1a8835906ae07ec12986d7030204dc2dc85e50cde07741e984750502061c000829d23e62e1c2bf815d07be0e9c34e81590ce2184c18384eb112a331c25480bb0a9a028205dcf8101761a1209bc37f06ae12942e78355026e209c3488cc70be1075e04e82c103ae1b5e0b191988d4b0f741d441d78a9219bc0fa81ef03ad1a167b28f1f0952331a0ebc5cf02c60b9c2dd82d50a6e0f941a7829d0afe16240eb466f842e47141a745bf81520702293d26704b502b60f882c0801345841754003801209ec001833d001209ec00180ac84f71c0c26a81648007000c4ef82e50b7209ec28284a687d745741f24339949a2a4c5448a8b150a0ce445c427b8006032e175816313bd028639b88ed115a352a001c0090142173c2ed8003094e09ec1a781bd09f2032c0fa83eb0a4e0a1c2a7812523ba27e2065c59d0b760b4406543eb80120284001827b07d5153e17385358b7217921f5c5cf069e47142ed84a709f20eb692785e484f702842e785db0006129c1d6827b09f214a423c85e487cb337c3b243ad8b9e176c25384f90bca0a4e2da821708e9082e89785f4816f15844b740038142173c2ed81bb0006082c0b1815d05ce16ec10b847504f6035414983eb016d0a4e1fb8553112a13ac2aa8c7c84170d3400140998aa62432001c0a10b9e176c004834f02c60b9c18e92190b9e176c0b182e70b720d3c0dc91990b76032c0c38cdf03ea094c8e281bb075a05740a18517068e0b6c137807d0132179432c83cb07ca0c3433686710c6a480c3308605000614d41c380c305264232001c00304160bd44a44535a1261a947e443e58a6a1b5c4868407158a0dbc552418784ba17941e9826e819747140118cdf0cb211d2050c0090a91014e27e84f90bca032c00d402d80a600b4030406ba1560e1c850402d805e00b47b740538142014c3708f271df201ac0c380bf060e19b434283e51eb5061e17882f5205101ae8648f151e3e3d14784818700d50e165498a6f1511034679c8f690a9e3d7a004c00901a20cf619e884686a72d1c794433d8bb216b428285de81a30024056403585d600fc1204009806a277c0f8800901a100d637e857b006a129c19e811505c90cf6112834f02ea141201ac009020e0342004c035037606f400485df0bb216b42d982e505ce07cc35d8125004e0dfc182c4f700b70e143784009868e00d40de81bb0dfa0b6c14d877d00b6277c2ed8749044a07cc10d822715da16cc2bd834f05ce00ec66f8125004e0dfc0bb8617084632741db800901360304182815502964102182c34705b60c3433886610aa60a62004c53500120cf434e8671060a3c440a782f51e550026186866f00120cf67a88f571e360d4c19e45359e623d3c2a78f4a80b700d40de81bb0a6a1a8c02d40e9829616fc81a405b8dfa00d40dd8535037a175407480170026004408a805a80c30c3431a860500c202240618fa88b7f0e1c81f450d994e0d3a074c29b012e049412082d501d2143411285bf10b314bc1a74535806a0b9c08ac5b90a09024e026804f05d500d601a84a7108e277c14d89b8806b024c1a382db02860c343368635243e181401a80ad8bbe02762ec85b302c60b9a01ac115079200d42ed80ad0b6216bc42c809d02ed134e64b86c88793089c0b2c9df02ca0baa04ec71b07da0d8201ac3c9006a027408a81b9020e025c1a7852f09810f260dc809d075b0d3c0b1919911f500d608a81b9020e025c1eb808310b20eb401a809d844a019e0b182ea806b020c0a182db069e058c0ae83370a6a019c1e4809d050606ac79d8f1b1e6600d478241ab9de23bd42698ef2812709740d584a7108e024c4ef89b98efa08944d3c775069d1b5e7b38f5d0a9e3cda0d5c6d70581027604e808903563dba4c6c3951eb1244e35d920702420baa292c45306ea1492381d23906f20baa037c11900de0702308c2170c420b9430882ea84eb08fc168919904ea1c0a44ac895122509d62dd850904e9261e2e2882092bb03d48cc49139b86380c2688bfc912b22546018bfc921b155456848fb99be109a332c10705811536203866483bb153438d80b503ba14da47cd1630e351c0e22685be85370a9c3818b0f03e20a6c1204093961e024a47acb670bb121ce20d88730f1112862b58571190507a62b18af8825b07a4250406780ce04b2380c701006e09ca3acc2550eb1128625a8ccf09411b9e2ad8cee8da707bc36944a189421b9c0b4843b0281237e64b83248a4b1494173489f959e156c56d451987fe2ed2138c2710a3209ca387c9030ac223e206fc0df13ca251a218c4310e1e2672193cbf3064d14962de852480bb0b4402e44678b8a119a44bc41b22911e2e03b8cc8863b0c7467240e18182065a035c0e100d51d66060875881d71e2c07545038b92140a449cbf710fb156c2a98c7a902b047c17385b900ad1d261da8b2102790e963818121161e0a9c1d246d78e062c3c0f882a704da1d240b0822a8553156c63f409181220aa214dc045007e2f9c11542518ba616ec29b409383e21c0c59682d301620904049827304a209c2058c0b10e4a094614d8250874b07c41368749165a07c411582bb240e0e940548bdc8b1316ec2d985bd06c214a429b450b8836162436b42758a162052116c275045921be54e847c90bf109c1eb452585a6043c610852490b3) (ReplayFast.packedGroup 6 0x1f9a001c00100c2039400281370002019c2ea847f0006137405085f1001e1f442f88007076604640fd80470e920ce404e40038baa0ec4001800f802a0754226803880071f4403383b1000e0ecc8c48119068e0b6c0fd8121008e1d2437c919915da000c007916309b60342001c06b01d2000a09bc001023216641a785bf22c61b0c8ee8006821f08fc1fe40e5800a0b02068c0d11ead019e027845300710016000800500ce127c4ef40678002001403340d195362a5c2628a9880cf0b9416985b30b7216f48ae81191612019c13685bf03bd019e17285b902320ab407385e4800b0004002828d0b5a46ea002c00500020464033806f855e070406b86190b3d019e002800102320e942a485df000201868e085d90bca16cc27840058002001403081f503de020c40b835709ea127c1444061800a00040f781f50106205c1ab8061055e019a030c00103de07d4041881706ae13d408c8061236e458c1d44067853a07bc0fa808309ea04641d2806705ce195c31085890765019e14e8119074a14a40339143042e0b2a033c4510c5d0016002806700dd02b61ff8407127d019e0f7800100ce0a341a785b923fe0b9c03e88b706ea043a037c00503de000403784b5051a0d3c26785b723fe032455f8289071a13f41ea406f800a019e0f7914100c3000408c85cf069e16fc8b180f104de47fc13a8abe800b00042e785db000a114c227854e800b29fc00082af055a04641d285cf0bb6127c00283d7053a07bc26e820d0e9211e42f2827500de1144161834d00c2078460580ad01a2051427580670ad6310a068c8951766101c3fd4061800204643a484dd111e000408c84eb1169001620f842709760f6c057852480070c3431a8605000a01840448002817b46641a240ad984e34bc64c89351a5e349c2688d2480a71bf4286403589ee177a019c475138e18841a7400380660bd47ba400180a60024001805305d2000401a82b5046a150c286403580a6277c0568003006902ee026837e815b014c0008b7d0e9a0c7417240538006080402980ad000600042ec91870b6615f42ce40ad80a600b400040538176000c00080ad103a014a056c00103ea07c405d80ad000615042ed8749069e16b42d985e505ce049401380e506fe032c0b68177050e160c30c86c907ea1a840688267017a078469184851a49034619c8a90819744ec37640bb815a000c00084a70a8e13e427e834f017600d205ec437125902ee267924702d902b60018001056a0abc01a80538176176a01ac4a709f214d42ce400380060a440018716805b12cc3ee400380062da40b240038002151c001400587c60c0c31a860501123e441c38f968007032c0dd800500060d3c194802d23321fbc52e402d81ea2aac55b8ac905622b72001c0010a820d1c16d82af0b2a166453f820f054a31dc09c800323320b9c8f985b3005a176a001c001055e06ec00280f50096024c01a8d3d000634ca01ac59902c605da002c001037600d423f85db0cde16b42d982e701ea012c068834f0cbe0ca400281fb01261b74933802903920e1423f81430b0a0d1c16d81770b2617940298159015a0c34336867124061984103829905ea030405e8ef0815b11fc04d8f3a80a70f0c3974005869e0ca423f85db0b660b9c32f81b901ea16b40dd81430b0a0d1c16d8253096611ec02980b50e76134c0c0816d000a15540568d51111a351a056c137015a407c66182f518b504de79383912155034623f85db0b660b9c02580f50cde06ec1578599069a024c32f81770e960344178838481a342541799008806b00040dd80350bb619bc2d982e701ea012c0c181fb01261b7432f802903560d3c19483850bb616cc173865f03560d3c2eb81430b0a0d1c16d81770b26179406881990d35034666f8c9d21ba04dc06841ab8b320d340bb874b030f061c17a82f12059061e18990988307050c2c2834705b6094c15790dd015b02b414a41818b5e16c420b873280a712cc15783370cb209bc1c686d902d900d600081430b0a0d1c16d803518ee19bc0b1919900722bb400b804700a60d3c0ae8181068a337c64e828702b2060c186866d0ce2487c3308299018202f40d5418387c20bd4183866d243e18a482e415986a6423c09bc0c1053202b6331830c80a7000401a81630072011c8cc8aed0cde31dc1a382db0b2a16648f9802d82ba06040a18827005900d600082af096607bc0fa874d0372058c1cc82e70b7a16e42dd831d0bca1cf40c3826f07960d82000c00100a600d42ec88470b6606f435d82e4806b014c00080ad044e00d2029c053000102b6000800909aa0002029c27b07922d2a000c053045e0002035c06b1e4d014e000805305360b02029c00100a619944ef4053815a0002001cd5506123522000c0012286177a000c00305ca16cc2ec854902b2000c00082e50b6617642dd84a7026e0d3c0de861100a50566000800305d60904022915d05d22c2209bc00305ca16cc2dd85b90b7a0fac4e340bb8b661672029c40d08e9000e001863f0002129c02985d90b5a2d9c12e830480a700042a480bb094e0d3c27c8a7f0bca014c14983f5030502ee00084a70176178428240bb8002129c27c85490cde0f941d6409d918a078454f4067920e078462040018002019a049c94506fd000604e81d70126050c001834705b6152412e837f0b9e)) (q (ReplayFast.packedGroup 6 0xa7e522855f14310a763dc838e853708940b4429984920b5a14ac04306fd023e014808e8527158c57742918ab6322a146c50110450a1e20384ec850315541c7423b858e08ea13ac56315c9011e2ad8046848309045f7855d175d09be22c879d0f96115a028c43900a1098e0d2852c84a7458466742518b8a1a02120c561192908fe16282c7149103965b080e5119d05d61538174846b20245e2422f828205a2112c0cf0c4508663af856f1129085e2b0856315ed083e2448792841b03442c9817684131094131402b8da600aa103c0470aba35ba100c42f13a107fe62681fb8ab6314a0fac0d918fa157461e41ed8ac2293a0cdc19b03d907ce31e8310808f37e42b08d708007011c00141f1843205a20f6cdf90abe2d320f0c55b0333158c5824019833200620d5c5610ac62c9a0d1c5610ac62c5a0cfcaeb0fb50676251881c8337158c2ad8b50813f438c04f90ec833300242ad88d482cb04f40a940b189fa034a04fc38b1e81014e058819900a60594897405380a607c43b6405380a6027c0584151997a05420ccc199165a0b020ccc0b10fda014a058c05301620b44596888a82b302d41a140b180a6000405881ed033212fc578819b0be902c602981590161066e40e87730336024a056c0ad0fd2102a058c0530bea00a416081f10161066e2d982968333068c3b84181a26205962d6877282b320743b985b3052e0b9c08f809282ab02a4055858081d3246c6468331144a323a056cdaf0f2a36b202ecb1519a9014e074823f015a017401382d10002014a09bd19905a217843ed81990bc9041e09b81ff020e441209bc1372231053e61a8561189904de5ab9100820f0e0c88940e981d207c44ef80e9020e02b2092c55b1b79046e114827281d302b407482c1022b129440e410f96ba281c196832f180103a600080e9021e26ac14f8787100a04542ac8b4516b62d3458684c70dc5045665f8e0d1bee0c5c6f1410f853e1e1c2aa856316222d3c5a4831716c903a608c80ac81cb158c59840bd92e2156c4bc40ad817a000405682d122ba46640f9823710320492056c0ad01ca07c44ef40e5815a02f440e85db0b5a0392056c0bd015a045459640e7936202de2ae80b6815b02f427c854f017a13e405640e5a25e008a06cc5610ab6310a069c0d3205a052c7a340d3829e055478640ad89fa499c000833f06d202b205ec001038502b603785e48127129c2e887728123034c2d0405382fa1f6a01cce811bcd00ce2b488508047008c2af855d0ab62ca2011cb590ac2158c597401991b200262af856312dd000600085b9003245841734001800206c400480188003006401184d50032008c00082270d6d008e00c800105d60b9401f85b30b76469430d87ea8033008c0db8001004600642dc829705ce1adc1728033165a19bc01c8549055e066c42c40398b6a16b42db83c524620592019c001004600642dc829705ce047c08d82e50bc616b42db80330ee6024c3e8819b00720c5409b40338002008c00c85b9052e0b9c35b82e50bc616b42db8159033600e442c886f026e089406c83dc8033008c04880190bca0abc3a6819d033e09bc13f80bc8033043c01180010c3a0244898825d0d6e174400c80530052009c00b843d0a921b1c019858b07ea06d432c864b069d006641481ef03ea0062029c02303da07c4153802900a502962038c428123227401140839212156c481402380021824011406f8bc6006c4c886a4804700048d280230b720b9c172804b0bc200044d384790c36458c65881248073006c2d186150a5d008e00091a50072462403780010ba2186c8d287730b3a0b542de802301d21f5a011c001234a008a01cc001007217442ec91a50302152404185e503e2194c04880e6810700042e885d900721524000861b234a1df400091a50eea0d3c15981c0807300042e8861b04b246940c080a500720b9c17288a9194207d404180ad01ca14248ad88f90356152a0efc95f03bb156c4ac41d798da07562ad8c668393156c6c941b99b36156c6cb40af8ab631c201cc001234a174437e85bd0072029416a85bd0ba2469412891630eca217414e834e814b1bf430d91a50b3a0b4466689a6810701f404180a5015e217a0d5c0c907ad03a691891350b3d036607480d88133026444f41838ab629620c0c0010c3613020b2c6bd08f9008e157802322c60ada0acc579164204ea0a2cc7f02731584622413792ee009c1d9412192de0dbc4a340e9816a02ac15e40e58ba6049424d80e308f9034657983950a622632056c43f0cee00aa050c20906ca3f7a004c201001102762ec85ad0825000600081b70139027e3f682e4813b00040d8809d102a129a04ec5db0b5a16cc1738031000101ae1b7884e80cf12f425f825c80c3001c1be400392662494202892a8003000408c8003019e244a023c0ad12d2100449c400584de03241c640038002000c25a80050a6a0b9201cc611138a0d3a002c0030002039401c880f056a07cc00281bd012e018201cc00501ca0004001804700ce013c4a5803924ce21ca023c0e50006001400084b5150e499c023834f00c314bc14640478fa2225c1d984790519008e11f80228007000c17285b90002001c002876c800703948c48003001f151c2be4003800a000408c80030bb616b42d987490fa2001c173812106fa027c1d980cb02ee) (ReplayFast.packedGroup 6 0x25c8c380011946028c09581710bbe03040438191037b320c2ad8c788323025c8c38001013a328c09380a3025605c42ef80c1010e11fc7f7853f18a6322c28986a70d662a5463640c19946028c2ef847f0182294a043c02d013a000409382b50afa2fe415d808715ee2be41b586031fb905c607d80f916e1021e15a8bf91ede021c61f8fef0a7a30f2095c09d0002049c0538417005a293457a82b50afa2fe415d8ccb184d028e04e8ca3012e0004093918705fa028c05384171466267415a802d0afa2fe457182bb19962e6a051c2fd013a328c04b8001024e17642e085df08fe461c051812b179e268c5ea8bb901f605c45e9853f0ade15ec7fd4171800202744d18ca3024e461c15a802d0afa2fe457282bb19962eaa0b5c6a7225a1ab4328853f0ade17ac1788522825702746518097230e00042ef847f0bb2170405182fd0b6604ac5e38bc113422eec2688a9510f619740b581710e222e0c1238325178a06f42fb857d0d76183a095c42d0262027465180970002177c23f85d90b820bf423586b506660c444d291930f1a15d2051c2fd12f60fac0518a36812f02742ef8ca30bb211fc2e0809700a604ac17f897f14ea29cc1d88311085a1f22095c09700a6294c4be80c194a2298418886a70d66119c52a4097818204ac180899916e22dcc18886a70d66025c420412b96d6305c60a8c250dfe1a9c35984671831030617e82ff13362e345c780a3885a0c4409887c8812f2dcc5c084d116e902461fa890881130d4c35f403191de22cc3b985ad225e00c446d88b30ee623c42e8881d08fe2374473827d0d2d00c64748031055e232a018d189006222cc2a3857d012200ee8c48773103a151c2be85b10126481c3518c208063106c25b84cf0062232c4744031855e08340b64021812e00841e18ecd0da215e406980310042025c1e1803b0da23d1a01dc02105ae025c1e190990076028c869403b812e0f0c07a802105ae0a2c2bc803b030e40b48318a4b12fa18a41a5915f0d16181431d8089031d028e0608579007640b41d19062812f008437b89cb233100f66458c850ad23222010c33f00420b4401e8297233209a446f4041884a2b5a01ec6ef067e00848cc82d10791008601086ef02b2264c1a18279073a00f4020812a80430d0c13f8279004227fc0c880970026028a04bc021068609e413f81fd067e0d0c13f827900421bbc0fb843904b6222c04b4191832207f40fb8527087107f60fe826c8323012c022812b84d610f2051c259045d008600a80250146050c09d81530042048a051c12b0ed2009400a834301460cfa095c025002a0d0c19f88b3014709641178021077208dc09540218052008400a819101450b5e16b843185060d0a16bc43113be10c421a81d905ae21fc136843885af0f0c16b8436887b096c21c42d783b20b5a21cca1914360bec50e4437a282084221ad14104ed10c68a086f8837306e4552843119ce210c09a443198960bec5de8053154910962b7856b15a905d637e83e1026615ec0ba442185f628da0e9c72503a610d220bc431124e273407c8b9c881b260451b80f911750a861508afc875f00044608a5905fe29ea13dca4705fa2982133c94f0ab6254a106d247069d05be029827a814300140298d110f1209ec050400589fe12e46888789081a05bc05080050dbe15541c78d3301fe2752050c25d0419001627f840d097234443c484170bbe151c2ca825d0df6023c0fc80050de6099c1d780a0882f10340b78d110f12105c12e820d1a5105be0b787b109a9105e12e8555103a1354640440d881a177c20b8789151e158454243c5878a33ea20bc4ff0b2a1e24688825d097205dc04682730ed9103630587a68817122c38343fd899614cc41243f591de0bec49043eb94720bf445e42579a2a095a1f2c8130e221a0c3c940738ab601ca1ddc3bb1a9d0f76247838487b70f741ed8b9e87bb34ec1ee8c2b15120bf417d892919a610841f1c81d0a8e059c2be43e18a8e00b209ac2b50a8e04d21eec6fd15110f6e0298a88851f421484183911e4109c651c82fb14a501c61478070849b013c02482708313222c1264039807206246e643d989020f5e26585fd1049006e19f801a87ab140429043cb9af230f41978cdc8073062401c43c980b21f6a1e2ccb30e8d0f0e4338a62854702d41514317862e2b4a1dec1d904ee09aa1d9c9470906254a1d8ca4b026229d21d6c22704e508b6576822c874f0fdc29b43a581be0ef42b783e68733101c3194395a2223d5c1c39102871b131c8cb9192870b090c8ca919286ff121c44d437789960d821bac4cb0573101c15c43658cea091a1b0c5c50396080c41043598b86226a185c48d09960c2a1aac4cb0573139c15c824686170c2c34386cf0f250d4e3da871086a303fc184434594160d145f8434d8ade38321a2c0ff1b45097e12f83d88673120455642bd86de0af219bc555156d0b2e165878c863b12042468a88862f155456e43158aaa2b6a186c55515910c1e2638ab8860b156c44a43038ac20dbc5d442e986de0b0a08ec55b12bd0436028810d06ee047422f42e586de120c16342dd880e0942169c7a510490b2e19986cd0f250b1e2168878858712342e184cb11c90af6356865b0c92145416e85aa856f0ffc42742b3891a10b426587068563128c1ae42ad8aaa2312152c5631199))) (q (q (ReplayFast.packedGroup 6 0x17e02f842d001a06dc22081390bb616cc07a82e70bbe14e42e09141058a03fc07e814f103a06ec45383a50a0203b20a7c1bb0559017e00681b704b2053c07f898304b2207402f414f801a06dc2ed85b301ea0b9c12c89a300ab03ec0dd8030801b176c2d980f505ce096400680551472096440e812f97a604062ad8bcc80ab003412c80ff01fa015440e82670362017e4f6855b13e5015607e80ff001a09644c181b105590036006805501fe03f4080812f04d2003402a80ff01fa04041a3830b0362017a097c81d03620eec50082e91411040622082f1055a20744b481210585015621681390bb616cc07a82e704ae12042658055006218c48bc40558996120421681390bb603d42e091410bbe015407bc63108d10156097816911360ca417c8313044209dc1a7400d8bb616cc07a82e7001a0acc12b400d8272176c2e080ff01ee040407e800d036201cc2ad837512c50036162834713ba15bc21684810996204c1ba82d306aa16a4385840500aa1bd43ad800c8273053c09c81ed040a03fc4df85db0b6603d4173855b07910816102814f03fd04e61d88205029e04e412c81b70782311c62983db03710f060db814f03620ec40f6813904b203f447e83d912010ec610281ed2282313c07f80fd137a06c44824205829e03d42ed85b122820f441028c3f0aba320a102c5db0b6203d41e88b95029e04e412c83b1040a0e8e6218557190d08162ae83a3186d07b62ed85b301ea0b9c0a78b7f0bb616cc17389fa829f176c2d980f505ce177c2a38a2f0bbe151c07a85db0b6209640a783d108b619540b8861f027a054c38741718bbe176c2d883d108b619542a38259040a0f04117414f8bb616b40f6814f226205c44db414f829e07b62ef85470bb616b412c83dd03da30dc2b08c5a83db177c2a3813903da1d0413041ed81fe07b44dd8c3d036e09fc63843dd81fe44c44be41398bb616cc07a82e70b5a16c45c08c7f0272315407f8561138244c4622413987a204e21ecc0fd056606c448442b38ade0f620b8c5db0b6603d4173914104b205c41ee803116e22dcc5c08b7b0376095c265848109d21b3c34382b316d90f7607f8c4d0aaa31421edc37518510f265bc80ff13750ef62ad8c1c8773151c39143b19876158463843af951a0f8433f43a38ab609841bac48706e9007e012801f0e1213621b2c2fb00690d861b582f086a70c54018433d89ca00b42a382ac814313e405043258a8e0aac5fc42f185e224c218ac05305590bc62aa826085c7103407d80fd12f50ade21984d106ca102a156c2ad11810ad6000803085370bc42904279918e09e452f429781f60f72038c15f00e10a2e37c83bc84ff0dac15b410d897a043213ec31515a109e617f82fd15020004522422386761c2c287822284d710bc2fd844884d31cb4130c26904c22e8a134c053151d098661780a705fa0bec4968cd5151e096e8c483e284af0a045f142378ab62f8a119cae90ac62f8a103ca5710da28f2023c047040d083607f81b88407096c5c28203046e095c11985df041a450a11bc23704b7014c534420d8a8e083212bca6900a62e142a382570bbe08cc101425780a608de5c28c0705f6324a119d1a5046617545348773041908ce65484a3037200045c28c9b230e301c65b82370d4e08ca11bcca9037210b44118501196908ce3c68cb48407080c488420d9972156c65a420586f6128c14d85b108b5080e17e8c0683fb15ac1fe41918b9e15142ee403191d2156c01888e0831f144c357812b86d60f6a050c4fb09de02842cf400589f213bc00240e58396080c28f4087945e286c0f28a5880a301443de403b8b8a10b446b402d806a007401d872705fa461c2ec896b117e25942d9892b005a0ca41988911063e0c8440785f715d625a429f8256805b007401d8727006a0bf44b5918712ca24ac2ec85d1129a259c0438969005a156446940878702080c281403b8076007401a88e7230e17642e88bcb02622f945d0813f208a14f45f1405b938608ca01dc01d00a622fc0298035003a0bfc0008a78806b007401a803b0e4e2ddc0298a568077007401a803b005a2b8201dc01d122a00d601a803b010e016a06cc5631435016e02d8053075d030652f805316fd021e2ec85ad006a00ec00e8561010e001c42340a38ab6308a01dc001006a030407285d90ba216b42ad803b005a028c630403b8ac6007450d81e1042e0ad42d0841d0075028e2ad802d01b22dfc00380a318a503962ef847f0bb217442d6918718f2316c0008b790146296462684cb00ae26ec07c820f06b21b3436783290c76199c3438133031e0814580826105c5030663f85d90b5a00744238561000e311205bc563160d02961ff80a48147123c26591ab0dfd027661283011702014c530408798260c045b78053149d016e5bc8301183900d64838903067a23dc485850711fa007448084cb0bb2173c482853d06c1007604388f501ca021c651803511ea249449d825d0ab6007449f4035813a0edc0438ca304ba028c00e85611259007601a85a100b60aac00e40358bb216b401a40a3810e02da04ec0870aca158446a408793c6021a04bd041029645847aa4087812e027465191870002049c0518087136a26f44db899901fa3fbc29e89ba810f028c65180970002177c8c3812b02e203040438191163907de2ad8c5a8323) (ReplayFast.packedGroup 6 0x17941e9865280ab0a9c2ed85b122820974036850d22c2033c4ca845901b609ca01cc55b00aa00e412c80e30072025c02a809b09a20bf44ac4097812e015401c825901c70bf44a740978142026c123870d0d121a1c02a856f0bbe14e42ed85c10a4605c42ff40558ab6096401c800d04c2240c62d848b1fda04fc04b40398072026c05082590376156c1308c5b06ea31c201cc055001a177c2ed85ad0b6209640b580370ab606ec8b080e304ba17941e684dd00723f542c88ff481c7038c22c4123803e08bc2ed85ad0115027e17e82ac81370aa404f809b116209642c282a9013e026c053840702460bf44aa4123890e443c1f782fd111e445a071c455044a056c071409b82460964039809b090e2c6a04dc09f0135048e091816b80aa0b6c0d885db0b5a096400f822f0117022c479401f803e1952091c2a900aa00342ef822522c2056c1108fcb05ea3ef204fc09f036e09648a0805505520b6c00681bb1fda01341da8123004a41040aac2f305ea43b465290ac813f06ec2ed85b105b606dc12c88e3096a2d9c137405580aa0aa42c280a7013e176c02a80a106ea156c638855d16ce30f204fc05504b207da02ac5850142096402a809f014e0dd42ad87851b91027e2ef85db0b620154050853904b22c6c2c280a7080e121c2a9910f090e139420f9101236e053c1b78e0c80ab161416d80a1001a176c2e085b104b2029c17e8055013e055409c81b9024a05ac241919082ab0b6c2ef85db05fa015400685b104b206dc14481bb02a905c617a85a708dd055617e82db024e0ab409f80e384423f1417a8fb6813f015400685db0b62096409c809b036e06ec09388e31fd9026e2ad8dfa80ab161405380a1001a176c2d891410bbe096402a81710ade029c04d814101c63f743f08fec8137029c1a381ed02aa17dc106820521964104179809f0426086c10f809b210908362fb80a71e223ccc78282f3013e084c652821b043e00540128f211e7618ac12a81bb04da2d4a102c5f70716431481a82f3013e084c10d821f20fa026e3ac809a83db0bd48208f11071640d20aad0ad1e4e0e2c8504055814e45040aa817707e2109c02a842282e3446c883838b1eb504e68b0845a814345040f6881d014238242ad8e12814309648a085db0b8202840f6881d02e204e4106855b16aa371c130813306520812106cdd116be0eec26584870f0204ca102c48705b904e609c8df482e3158c0b841eda28207b42b18acc83db02842ed85c1228209645638ad914522ad404c818589961d34134832906fd05c62af8e068273156c6fe40058bca0abc27d80050b3d028609c85db0b5a450402a80a102e22cac2b18d7282e315842b28b54814317940b885611c0e0abc050826082e335f415780a11a5504e68a0855d0ab635cc02acb670bb5003600685db0b6603d4173914100aa0a045f5405582e200348a0813900aa06c41064055830a05c4006914100aa356c0f6855d1b4d07b60b88055228200342ef8547155101560f68185027205c402a800d228203fc0d889d3040a09fc4ec41ed837604e20c2c171001a176c8a0818503da2d9c10241eda28200340b8818503da083650880ff1b51081610689fc83db05c40c28055001a45042ef81ed040a03fc2408a0f07ae15ac50642058bbe45040068171030a07b46d3855b1b3907b62a38aa901fe262a0c2c5db0b5a44c209cc171001a176c2d980f505ce16b48a083e7226205c400691410272356c07e893c827305c400685db0b6603d4173914107ce06dc02a813905fa250c4b9896504fe24ba0b8c00d0bb603d42d891410bbe09641e8845b030a151c0b882250caa04f40a988c2830b176c2d880f507a200348a0859680ab00342ed85b301ea0b9c2d8914104b22f3c02a8d87132a0f444f78d6301f225440b8855d1ba101562ed85b301ea0b9c12c9141001a2f3c07f80fd13de06c44a8400d8bbe09640068055030a151c55085df030a151c02a81390bb616cc07a82e704b205c41f5418584b2015400681390bb616cc07a82e70bbe16c48a08185132a0f4422d85490caa04bc0f68227011a194c01141ed81ea08bc17e8266830b362c05ec55b1b09015600680f500aa207405e80a70bb616cc17385b104b203b45ca825709ba1e5c243911681db2f142ad8bbe817b177c02a881d001a03d429c85db0b6202f407683d10372029c0a7c14f1b5e05962a98dac829f0dd41bb8daa81db02f402a881d001a03b407a8055103a09642ed85b10272177c05e814f0362116c32a822f22a2088411382e120de0bd4801414f883e137417e8003111e4442076c1b9014e03b41ba8da30ac2357a076cd5d0ac2368205ec5db16ce04e417e8055103a06ec0734055801a176c2d980f505ce177c02a8185017a2ab420681bb037214e41bb8aaa817b03d42ed85b108b60f4412c809902e2195430f81650559015602a800d0272176c2d980f505ce26044bd82fd055a017e0b8809880ab003409c85db0b6603d417385b1132a06c451b82fd1175003602a80fd01fe00342ef805f0a8e23240d8898e80bf015407e80ff001a176c2d980f505ce017c0d880bc80bf110450b855b0689015600685db0b6603d41738a47103a2fec2ad8bf0801b003402f8055036e176c2d980f505ce25ec07d814e80ab017c00681b70bb616cc07a82e7103a01544d7855b1351)) (q (ReplayFast.packedGroup 6 0x25c5e984cb0262172c002847f08da1a1c367820e812f001c17e80550dfa022c5fa8039001a2fbc28085cb000a11fc30d80a7178a0dbc5e28bdf046a0a8421786a705da17ba045c00705fa001423f80550dfa00342ad8beb17e2029c15c84c717b1015600382fd147e001c17e8280801b001c17e82570c12003451c80d9000a127c51b842d08fe1734098846b0d6a0ccc18881b712f500b65cb855b1721003600382fd028600b42a38714800f001c0a18035001a151c2a281bc801b050c0038a5b2312060c13c40078216050c0718301006a015407c8547014603e402a814301c60c040068097075e00340718143011611fc01a80f90a8e01541808097000e02940f040f980aa14040a180e30602003404b8007047e295c30d8a530c6e295202ac143006a29642a38892801b001c02a851701c6042c006860901f229245288a5301360c4421686a706ce140452c40f98c1203e40a180350a8e048411d8c611916314c63e836f0247140401d41218c12156c6048c5b189a1724188842d0d4e0d6c1b3400d8216050c02a800701c600d4090854715c203e4091800d0d9a156c31d8c09235e319a091cc0f18a62c2c63640078286038c1808007012e182402a80350a72042c091827b14a6294418886ad0ca2261c52e412382860c0404b8609006a151c0918c7d18fe316c15b8c668247050c01a85390a02156c6458c6118a6170c188842d0579025e01a849f000a025a003c0e30602050c01a8007012f1da42a380f2800f050c01a810b0272186c0038a5704f6294c2e1837504f2025c52c40078bc2001c0914139828600d4071808b08fe01540908547027205161488c7e82732b842e181390ade156c18d8c668273314c14b8c6c8243015452b827b14a20a5c52a410b828600d45268547014d015602a810b04d2038c02a8121021603644be81ad149e050c0458a5702720e24253413987fe036413d80e30286022c23f861b14a203f41c68a548217050c01a8547024606b40854123828600d42a381f48243050c01a81210a8e01544cb810a824301542f0841312f90156071812100aa03640db897c80ab015463f8143006a151c1484055828600d42a380a70c120c0409185010ab6308c02a823b18c2127c62980fd06de00ea091cc1d036e26ea090c0e3060204840918c1b075e31c2091c143006a04842a380a701c60c0424980f3006a151c05281230ab6299a091cb050ac631f205bc0b718fd029601a8547014e04cc0ba83290eea44c40a280a509da1b2c896838107450486071814301b2295c13d808b08fe048452c856314361d341948a6b06b10486071814301b2022c23f827b0b86295c13c856f06362952085c9bb0ab626fa079c3bd1845038e5178143006a151c06dc9fb018103660a189fe8037178400d40cb8532222a050c0f30f3a053422c409f83b209dc136409b8b92173452d400d89260a1a002c2590bbe001404d8547000228e42ef809b0002151c00280a1001a14e412c8a47145e09a404f80310376095c0008377071d026e00080050136032c5bc409b84b2026c002810100a9026e06c80a700aa0284002809b00620dd40dd823681b300145f880cb8ab6015204dc0550ab6050c002800d04b22f3404d8260813f050c04dc131091641041da8fec80ab0004002828117dd00e60008bfa800b096400280390bb6003405080550136027c1dd8d8b1b960dbc28082c50b8209ac6dc409f807200142ef83bb00aa022c0508539013e06ec0a781b8813f028401c80050776026c162808b013e06ec707830b1bf1027e28082e48137001401c8bf680ab001402a80390bb616c412c809b0775022e00280550072176c2d882590776022c04dc289236e04e420f889509ba0e52045c039000a0eec12c809b01160bf41d9409b807200141dd805505b6003404d81b7024e3f8c04f812105fa31f204dc039000a096404d409f9fc604841b788aa8137225426e911681173184484848518a5001604d808b0bbe151c2ed85c104b20ab417e80970116177c2a382ad04b2003402a82690bb616c404f82fd05b616b40db8289000a049c0fc80871f85027e248848b09262a841448ab08137022c2ef8547013e2962045c5df0a8e028429c82590376026c5698ab301162b1204dc5df0a8e0c5c2ed85df0142151c0dd85c104b20c342a385390ac6026c0c28336813728841bb8a2a812f151c06d80d881170ddc56740558bb616b404b805504b2177c2a38225003e08bc0d882db011501562ef809700aa098412c91410a8e0b6c2ed85ad013600142f280670382032c30c816c81370b6c04d83eb18b5026e16d809b05fa230204dc1f9010e240c2459084812f015401c8c7d00aa00e405085df0a7209646e58e0f05fa25bc0dd8df906ee382a02ac039012e026c0cc82590072025c04d8c611916028428083630bbe14e4071805503c6145436a8647130e321a071c0990137025c16d85db0b8216b42ef82590136001406dc54714a629840c28a56813709642ef8547044a025c050850106c60b6c29c85db0b5a07e404385150daa44b404d834f14a629841348329051e0b3489d8a568137177c04b8547044a0b6c0fc80870b320a3c085409785b6177c12c82fd012e151c11282ad0362048a04bc2c5014214041b1800d0bbe14e404b858f0a29025e04c81e3058201562ed85ad00aa) (ReplayFast.packedGroup 6 0x52636d85208273001c1564131956a04e467b805302622f3a09cc1391686158c6e34139956a0f846e8855b1b8d04c617d8c5c81bb33a43738ce901ba06e48c48ceb14e61dcc2e88cf119c6334429e837719d9037606e800714e6045448b40dd80a629ca037c34100dd003600680dc81c30034070412b801a065a04fc6f9013d04861fb84e0821707440ed4105814e1e7c28c41038ab6342207ed1a5056903ee19882c90b8e10b426582cd0902088a07cc30306e1038e24382ca81b3128c00240a5800a4624634807718ce30b4000800711fe469425284a318ae31941748c488147156c67f409799fe0ba467940958ac6288a045c561153101ee24f800480f30bf449b40779a8a01d65618de700ea156c6f9407580ee014c5f08075033a151c3d191891b2a31bc6dd8ded06de0b14167407780a6001c4b040759586014c5f0847f000a1ffc683406380a6001a006c06300ee01ec03a800d10e21dbc03c8849085e0efa03cc00d00c61dbc438807700f601d430d886108660efa006c095001a01dc03d808b00f2202c43280970372028c31c9181047a214c2e887e505fe0dec3a140a3820a022a04bc865001a01dc03d80750882040c07c86c50c8205cc0c6895d04ad01e6045807700ea01e43758641031501e603d80790146154c2a880970ce5028e03180a31112158489788368117018c045409580c6003404a87570ede1d8c07e8754812b003405280d9102202543e640a5814a036603b807b020a18e48c081cf10d2155443540a5801a01dc03d807510e2041431c83bf2302038c215842f086612bc168884910c2130c2e8849706f6067c23b409585f61fc2045c76b0aaa1d9a031c00d011603ec052810b01b2096407d80a5012a018c090812b0f2215940d687d8825703f417d87cc81fb0cbc07e412180ee01ec44087e5115e214a06cc0950bc2015c06c410b8fbe0bec3e140fd80ee01ec0e7817f15f9036623f80fb014a025403180fd021612740d6812101b21ea42b2882c81b301dc03d80d9025615943d082310f3504ae17d87d8824301dc03d88650372207c118882e82171c7c0d685650e6103f600380fb812a0b44173809505a215da052c0630f32158c4064095812a018c00d889c812b137c04a4097a31205e204ac079014a025c04a807503263e6a052c0950326025404b80a500ea01e407d833f1f1d03ee07d832f06621fca07dc7d3065a1f3a052c07500f2064c052833f02163e3a052c803102201d403c8f9d237203f47c74097812a018c34f80fa812b018c04a8189049e02d434740958dc21c4c2b94063812a018c03d80750f16391407d4063812a32ec03192b1034e025c0528063012a01dc03a8f831f0a3df4085c5e71022200c07ec32b0fe1029604a84df00ea01ec7d34063835a17842f28063012a06543c5406381fa467c42d8063014903f607e89f1075103f604a878b0bc203ee0ca85e4812b025407d88330aaa20da07dc5570ac2222207cc07700f601e44058865040606e439081ea81c701dc03c920d01c6201c43881eb0ff1038e906918100ee01ec03c81cf096206a440140a5814a15742ab8898814b20e42a988368117022c2094097892a46f2045c07b00ea01e42f08713012e38f40458e44812f48243894055800e00c2006c00d036e0152045c495237d015600680050002129423f8055011600c43a980fb039a1f0a045c0a3000a1264252847f225e025c04540a3a3de1c4a04bc0970e3219e439f409780ee01d407e81cd031e1d8c358864102e5022e03b80750eba1cc441581f302e501560068005094a127c00080070e69003604b8001000a11fc03b8055014600340038735092e1ce421984c51d121b04343870702f21bf438e400d801a01ec03b81030d8a19f436086ab000a11fc3d681cd06e603fc38287290e3206b404540a380aa001c39f405580aa1f0c00284a3107e206c8d2884d00ea01e443884dd04fe132c3da882d0cf61c4438282cd0ff20ca40d6834f02c61f7c3b1815d09d603fc1258fce80ab001425191a5028611fc03b807b00ea028c36286410cfa036438280a501c620f43d6817300aa06b43b040e3a34a001425180a302921b3423f80e304862122071c4c50866469400284a301461b1433e8705014a190436086870d5611fc03b807502e6038c383817881c74624053839b0a561d9c0d6883281b3028c36086ab0f7e1edc3dd843307361f12052c0a30d821aac3fb87f5085e0e6c3fe40a380ee01ec08191271079025e4328881000a11fc00087e504ae025c4298497234a06e43a180fd0399025e002847f00ee01ec268823d10f61b043a186ab0946207c0dc878d10ed015602a91a501170d843984055825620aa01cc001000d0036372838e800f001c17e8039231201542a3808b0afa0f843b985d1001a13940a1813f071e028c0528131012e2bbc5c48239203210a411640a58ab22b92051c3e11116270a04bc00d011600e402a87730b82132c04b80a30e221cac2f640a380aa001c17e80390a8e2f0c8c4865d135a2f6a04bc00d0996001c09882fd007201541c7854717861dcc2e081cb0e1a1a1c236408b80aa001c17e80390a8e2f0c3b985d10b82462400682ff17262e3c5cc813109962e2c23686b90cba19443888b910bda14f4280829a8073001c17e82ff005a003400382fd00aa1bf40458bf50072)))) (q (q (q (ReplayFast.packedGroup 6 0x54008801300a2005c22d803f0089005e3ce804308aa0054008801300a2005c01585da809713145e8402b8c3600142d9802b045e04f40a980310ed220740734045809a012c022807904e6107c2cc80d083a717140cf878283a3067c12840bb81760b320e7d17310ea025e04b80a4837706ec05141cd833219120e5c5e123b60f0c20841c99df205fc7d441c1a0d205fc78d41bd947e296417d8a7a8147014c00381bd003205d41054089811206ec05181bd8a8e0072051c08900a6028c0024089811206de25280048117000404541a9833e0ff206cc0d90111069e265819f09d10176201805c8343102402e419f890e01720ccc48d00b9065e00a824c8043014c010403b800e00ea0c9c2530d51014625d80508123001c048418f880e01720c6c05d01d2043c1c989aa820f041c02e418b894604e20c4c77302710606263866a82ef0cbc12840738a7a0172019c073006501be05585e100dd0346068805c82af2fc40298ad282472efc0298aa6823b0dac02e40fb89060172015c1a10055038e1ff805c814b0e5c02e40a3894a127c0db80df0ab615d2011c5470045025648182fb1239022e17188a080f305dc02e404f84ba013c26c84b704bd01de67a855519f101ae1568a5705fe29e201dc3650061006e03c805d003600ec0358095036633f42038d0500ee065c06e407780f2006c67f8077183200ec02e806b012a06cc67e83ff19b606b464880fb033101ae03c801b19fe022c682801b00f229dc03b807900ba006c2a380a3022a1e8c0ce8cfd19e601ac06e40a3803601e40318918812b062c00d80790245022e03c801b014501e603c8095011615746f2408b812a0294045811d15790256052808b00f2017404a811d15760ffc071411da31200141f18092814b0004003803b0f66029204ac09500ba01e41db808b083e0db4000800704ba047400291a5104e0c1488440e380ee000402e8139154646940358aae812b022c03c809500b9029603c856112b102561ff84011bbd01e603c808b836e00ea03cc0790002001c01d81b103bd01e603c85d1234a1dcc044c001027101e601d80790c4a001203cc005092e00ec3d984bd00f2022437e81b50302179401d85b702ae01dc26e857b240e17c410c85f28113000401d87b3027101e601d87b3000230e403c8bac8037006c0c6801b014a2f6200dc01b0312006c0528b748037029400d808900a6156c5ef40898ab609f400dc03b003644c4045803b003644c405280530ac22eb200dc089068e00ec2f0801b031e0ee425682ab03a62152044c0a501120bfc1a9408980ee02540528053022a06748d2823300ba2eec0448bc8814b0bec3e080a514aa038c08a819281c7067c62487c100ee029463291a500ba038c62b419f94aa1f04052819d0327156c44340a585b6001c44140978a7e017203ac40100b900ee04b8563014a15842ad803b00ea064c0cf8cdb1a0a0c9453b4193832601d45ef8bad064a28ea0cfc2fb110e29541928c38814b00ec0c98ae7110a2c6204bc03b03262f643e08cfe80eb064c003805d00ea064c0528031012e2eec0ce8a3a812f064c052803116ea01dc12b8097011246945e440a5814a064c0cf800711fd067e17d8096814b025c3e08077012e01d401d80a505f6469452a805d18ae0674071835e833346946794097807601d404b81991232065e0ce8a76812f00ec06e8197007601d48c48d0100ee33f48d2809700b9065e01d81930247001c48c40a585f6319203ac193014a01d45ef40a583ae00ec05282fb19fd029605282fb03ad029601d855b1a0900ee0528005007612940cc833d12bd0296002803b094a02940ea82fd03b902960c980758ab62f6201dc05d0326065c06c91a5024600ec5dd8bc900ea2f7c2038bd900d601da03acbbb23122f645ed836f058601d201dc19f00ba065c091803b014a46946d98de5231237841858076833f01740cb812300764694002847f080e01dc6d981fd1bc5029606c8d8e8077065c06c803b0392158c59a83e1154500ee03b8197024601742ad836f234a029401d89e9130a0c2c37e89f6807701dc2e382c5000a11fc01d84f30402144430040a5814a31b201dc563000a11fc22586a701fe01dc16285c709e614442f7803b13ae0f845a04123832e03648d2805d0326095c4fa8c65037236c416280ff15761bf46ed8dd906de048c03a41978326001c0028197092e0ab404981de832f067c0cb8076833f064c4518bc8832f065c265805d000a11fc0cc82ad0dfa256c15c895f07c225642b188d08333064c00341978326001c4ab41958b8a11942f6419380a606340c7c555158106360298abc831700040298a7714aa0bfc156418980a629520c2c38300b9060e1c5805c82ff0e4402e4173879231320b8c38700b904a61b7805c81770bcc43140a7995a02ea040cc7f0ade31f2039c0730ae215a470740339c0a00cc7034073869a382a02ec07300ba30c40408cd700ba0bec134805317490206130805d014e09a41f087d480bb0174040826907c2029a040c261010215540b9838e810309842aa8c3305f6336202ec26904c204a402e8171010104a6029812880bb01741348001014e001c178851707c501ce0399189077505e6082825682e7014c13441718ac609820b6c007095505ae17f80dc829f26cc07f8b6a829b16142628399014d) (ReplayFast.packedGroup 6 0x2ab404c80190089012602b800f00921a9c35986ad0ca210b402b80510b9a00dc002847f00b62b6423582f515a601cc1ea405b8d6644b426580ba80af014400081b7006e0024002847f158e012c0dc842d088e1a9c1468ac480a306dc52b8051006e003c004800508fe00045288a6112fa026c26588a5061d0126004800508fe0122028d1a514a500de37e8036809b002c00080df234a00244f980ff1b15012e044800f001200041a381b901fe2772024d173061e04a44c44045943e158c5534003800e000a01fc5c30b8a04c2007c1b1001e00e6005802b800e2fb2007c00b036204e400080050146024a004c00f001600e401f825b025e002c01c81b704ae002401f825b020a1bf4000800508fe00ac0228bb51752073c5d84045801600e40db8257005600fc37e8001000a11fc2ae8bc517ea172447284cb17f500fe004800b146a158451f402b8012002c00080f911d5005e0058138801300240d880388013005c005802b23122fbc01586fd002e003c002847f00162f345f8800904ae063c0fe838e805700fc00b800f000a11fc0058bcd17d62fc41f2802a807f00fc00b800f00162f345f78bf107c20114004c1b700110116005801904ad00fe00b800b007e1f1c09a8a3e807f005c007800508fe002c01f81bb04ae2f345f78beb07ca2fc201fc00b053d00e600580548057095c0db80a3001312dc0044019800a11fc3a68329057d005e00582808013002c00081270bca1474004400f8016001c07e40098002022c2b64001801200ac00b8001009220ea000c005002e113c00085e48013002400788570003001400084a302ea04e2007c005002e113c00083e1055e1ba426781968013001400b8001094600241d580070272003c00c4009800a00042518139001200e400284a300c600fc46c40398b0a00142518039003100260008007001200fe2a391b0801300142518008801f1bf40074017800a128c00b802b00f6270a00bc03f000a00ac251807b01b2151c47c801b000a0004251807b0c36137400b403f80560014251807b199a0014251802b00f616fc06c86fd00b5005e00b802e805700ac02b402f9eae44440b89102805700bc25e80050002128c03d861b0b6e006c22e84dd036a1a8c015402f897a001400084a300f6186c2f2801b09ba06d4334802b8be2005e003801680473c441798f408043001c005c0530042002c8d282ac8017014c0058001028601ac01580210c3600bc247802301ea0e1400d402b80a62a0c17f809c804705bc0a1800100460cfc01582e702a20b5409d402f82d62942010c03f0042050432f8b2080430004029804b055a008401782d702c60bac37c8037a3120262017c05300960ab40108001001611fc02280a9038a04440f88a2c8043002c029804b055a04640158037004202340264021806e014c015800100960ab408c8051200e00848cc8fb5005e02145508a65010e060400d408780563ed4029847f088605a41129026810b014c015800100960ab408c8051200e00dc0108fb503a600be1568a8314c22ae455682f7090210b481681671e1a00bc07b84cd099203841a5868d0d06212c0954021806e0144015805300960ab408c8001001604440b187af00421384817808506722ae2042c11900a6132c18e8aa0806f0144015900700a6012c15681190002002c5588a5703720bbc01b816301f6008201bc05300162ac41568119037210b4565890f0056401c17385b30b7600dc261812109c20cec04283a70a362b1a01bc037205d014600580530056023c043808f00a2000400581870f5e0e842758037806e006a047c05100a6002c02582ad0232023400087af09c213ac2328aa103322ac2046ca5314ae1204528405180a6012c1568111145a014423f87e280a3002c029802b00a2021e0268a5680a3002c01582f50036137401b909a809b294c15f8a608097050c02987030056002c000814301a605440e1811f094d0116029810a807f000401f4017802e284c4b5401789a2005a005c02b0015010e8718f41030643b2005c0010016267c011833f0b5a0464029912f04ba031c871400b801600fe011833e801700fc3048053062a002c17388350095002e18a800b007e07bc3048053076a010c24f816f039602c48978a43009e0112005c03f0c12014c63b813d00160ab4025c37902a1002e01f80530fa2182463b813d055a010c24f800b02de072c8978045818e3cfc0a590268087014c36880d2807f277c029800102de072c282403780a600dc1838ab0806f014c26284d1159500ae011800100a60f0a011c001026d004600885de802f131c4a64011805612ec30d8119004600dc2a385db0b62004400b837d08aa19540478701045d00de8a180230bb616c400b8455097a12ec30d8655045e023401b83ac804712d430d8005004600fc26e804314f2001430d8077003613140cf91168087010c30d801b096a137408c84bb03f20114843808705f628fa022c4c70095010e25a8119000a081a01fc01b096a12ec30d80050ac606ac4f081a30ac2085c59284c7033e1a5a011c4bb004500ae00284bd096a070a00bc2890c4e46dc00b802b0bbe01e40468227023500ae40e841e802f0a248db845b0c4e004400b80cd000a177c01f82730056304201fc5990411005e00b845a805704640e140178da201e2008c79d096a)) (q (ReplayFast.packedGroup 6 0x15e000805b00a60154197800b05f6023402f819d0562128c30d805704a243f45e9815900d215bc89040578c36067c0428bd280ab0234251861b00b6014c17d800b00aa2f540d9805700d5014e043809700be279c62983b900a5025e02f808d033a224a02fc001011a002c02f8319012e081a02fc00100b6002c2c38087009a023404a802d05f60004005805b010e013404b820710020234261899f0b9e14e42c38a5b00be039452e405f8002023402d800b010e013402f8095022e128c008916b0c3609c481f81931ea625f488780f50b0e027486d8349081e06540d2817b0e150276000808d00b6002c043804d012e081c400899f0b9e296c3bb85870c8644542b88a5c812f0004005805b010e013430d8271011a0254251858709ca067c12883490d32438202fc4a300bd025625180110c36044c327843b032608ba043c08d234a000402d809500160bec0438a47065e023451c80fb04a2081c252910e810f016c04a82fb0016027437e808717de2fd403980a317a603ec04b40a38016016c04a82fb0146171c197860904ae0664606801a810f016c04a82fb0016021a051c05b012a0bec0ab800b013a016c04a82fb14050276046805b012a0bec00580050a8e177c1dc811508fe095c04e829302ad0276197825104ea2f3204ac00b012a28bc04e83b9142a2de204ec00b01b6025643e8095013a02640028a52813b025404e80050772316c2b18afa813b023404a91a518c1025607d842d011a025418c809d0146322c63a85c50612132c16f84e70d9a0ccc37a91730a1e31f2051c08d06320ee448a80fb0b36159c1fe80b6813b00040468319001602642c382070efe0ff204ac0fb0a72027404a8a58813b14e407d8547012a31f204bcbef17a60256094917310ea0292049cc7905f62faa02dc00100b6023404a849d012601da02dc001011a025425180dd093a129423f800b0b9e016c8d9820680b7000403b80970b9e10b4005805b2366161a04bc0010b9e46cc5254095a21e000404a80970c36182406e81990206343a04bc00100ee03ec06e8011012a03bc81f80f300020bd417990ab086243aa04ac001011a002c8c4800500ee024c40e85df14fa28c453d8a4b013614e428082c5221e067c07d820701ba06cc096811722d640fc23182f50dea0522049c00108fe128c25280dd085a024c60e8d191a12016e02d84cb195d024e216812922e61ab4353864d011e01cc052408f80023474685805b183d02360008021001604e401880390a8e0ee4045803b0549022e0008094807b00f42508c5e806700cc09480ac8113063c502407b80520b64124831e80d7002c000847304ad015e0cf910e80ab00b45f88055005a280a02ac001005a0154251881d0b0d00b602b806b005a127c25d850b0a8e01ea016c099000200b403581910c3600fc04380c117ea2fbc0398501053a0c8c13240878aa60e3a035c06b0e2a067402a40858c360402035c7152312095c03581a70d9644b4412838f0ae22902035c61b1471015e30d805700d602140438bab0ac22f32043c257071e021c0d48571176215845f5408781c628d2042c06b096a01ee0c9862e80d701ac24f84b500f6176c2d8826e80f701ac08a824080eb2ec403a8bf480d7015c30d8055094620740bc825700d6067c14e83fc80d72eac2ae8bd280af46241204009801201240dc801900ae000426580dd033e1a5c0058b7080af00040dc80dd05f6069c365912d104a159c52881ff095a014e0f48c4c809b1084528404980320124026800b146d0126024804d80a6013408a84a506320d7429c8051800203740ff82fb178a2f045df85a50a0232aa026c00100a605b406e4009809a0024626404d8002002406e82fb0245012e6d08d85154e051c4a040498002037417d8a50808b000406e800b0c120e7a00cc001001617a2004c00b0012003e0fd800101ba0bec5eb400980020374005839f000b002c2e891a50311000600780190376000400480050126002c022800712dd01160008019000a06ec0048093001e15540108974801f156c0048553004225b2004c001234a002400780bd000200640dd80090372003c8d28051000200640dd80090372001423f800f031e04cc194825102c9003e00080190376011400481b9234a001423f8d8b1b5e368415f8563065204cc59e400980d601148d280190376003c002847f009200246e1804d070a36e2004c04900d601140078009000a11fc216804b099613a4366833322e60c3c0948a08809700640dd80370012001423f804b1bf231d46fe8447051a1a9a024c0570ab6012202bd1a5003206ec092806b234a00dc098856f007e001423f831b003501260358019037600dc002847f009237d402b80b3057d0126216806b234a00dc01f8019000a11fc1f2856f009601242238607026501ae00291a5003206ec23f806b010a2c6c03d81291bf6053400d407ba2e601ec3564085806e156c704407b8c9a156c04b818f1bf501ae0028045234a00dc004847f1916384c7078dd700c70b142e581290a02343202bc037000a11fc1f2878e80a3014459f85631b45014600080510abe2cca028c001006e001423f83e50abe2ce2024c0190376066c022c25b0033002c09c91a5003200240008aa100a200dc09885cb058a001423f8ab302521404300842f0035006600080570092) (ReplayFast.packedGroup 6 0x4e001800f01fa003440e800b0bbe14e41ae807f234a00a2007c5db0b821824001800d0bbe14e41ae881d001600a4028807f001e0d8c12e84b7082a13fc26188e4801f007c0d9800f001620741ae85df0a720034304802900fe0144001811b002604a408e8023045208840ad818702e6025c7e983491fb5008e001811b00f2010c20a811e8027007c0d9800f001620741ae85df0a720034304802900fe0144001811b21ce008c0a080250026009c075813280473f8c0058169207608a417990d7069204ba00fc00b103a00aa007c00b103a0d742ef8539001a1824014807f000e176c2d980030236007c007810f21d9007e005800d003e18248b085db0b66000c08d81b3008604cc64b80f6803f136412281b311e5003e0558059064100361ae80110c36000c1ef881d0016003400783fb02fe008c0038029008a012c8dd803d0b6216b408b845908ae007c8b0817d1e22070413181a100ba02fc62180650391008e2ef800d001e05fc001811b008a340c1108022801f00342ef835d0c36000c05a881d001600b430b800f023601146818221042a008c0c18029078a012c179841500da40d2007c003005a006c1f8881d0c2e0d7430d800f18c2322c26883e9223d003e001802d00360fc440e861706ba186c00582a90ab6316c04984d10102447a006c003103a046c02290ed00ea0034016861707e2445c88d85e7028900362ef835d0006011403a811b21da002c003861b07be20741fd800f007a03f408981690452088426e800c807b001c0d98d110122240c485853b1209003e02280752082002c00383df022e04644cf85b1162645840848f5502fa030c131906a8007000c01e800f133e16b430d84e322762002007c03d0c36003c40e800b0e3613840169117003604ec02a807713d6063c09a40458022186c077403d8006469400780030bbe14e41ae881d00160114024803d07f6014403a808f0252029434a80a18c5a006a047c0810af6446a03ad04105e60bd487690ad0506034a01ec00b103a0d742ef85390006003c022803d20820554005881d06ba177c29c802d0006003c02280750366028400481610452023c2c890dc811f03044df80ff1fd901d6270807518c2322c63a84cb222d01d60c780ae8093003c2ef853906ba2074005813101260144094842d00921c6c01691730d4e023c02782fb0ab6320a027c257031e2fd2024c35d0262002c40e85df0a72014404981290006003c02281b3009e00b40508161044e01d425b804880eb097403a8fe305c241fa050c00b02d2029c03c404f801620741ae85df0a72014421680930252003c1fd821d0d2a0292022c15b0af2050400f80790e36185c0d9801b220201140288129009d024e04980a2809f445c7f684d10689011602781290089003e00185df0a720d7440e800b018a00b4007846101f60144050804b833e0212007c1430052186c3048085031e0664007804a810b095c04280cb0ab60362065c2fb015d021663a82fb010901fe07d805180a20062014c0290ab6013e03b8c5b05f62f32014c07701ae3182001c259018a000c01484e10016041403c8061048a04fc0a9888e8053031401484b90093138c27f402986ba000c062803d022a085406880f101aa033c115804f00f1000e06280a10006049427080c50092033c014801a809304942708011003600a433486a308bd00a60838061027603a2001c0c5103a00a4050800302020122001c07f005a002c065810d0005028627188008053004400580cd022a46ec06880a101a616cc0148326818b207438d85db0b5a44bc26b400d830e445c82090dd1fda06bc062800c807b0f3c01e4107a1d643b40bf8f40807b00a400a8079073a01e4083802d0a8e08a40b780c9220215ec86a91070b1a02b407d81990d26182401e807701af0bec5e940c98af60614019911a80df43b4875818521c500a606b80cf00f200a41e74061a2223d5c0bf91168053035c0678079019201bc014801500c104ee26284d100d504de1388076826b0bec62c410b821604a408840e781ba04a408e80e6800300040de413380020632037c00100dd04be000814e825700048cd41278002081a048c001012104960008ade82470004151412180020f0a08fc0010795046e000815881d30004074411980021eba08bc00106d101660008058822b000464f4111800226aa087c0011061042e000810e820b00041e3410380021d4203fc00100fd040600086ee81fb00044f840f980021c9a07bc0010fb502e600080b881eb00046854077800201da06ec00101b903ce0008a7081db000467040e780023372072c00113910386000833e81bf00040e240db8002345a06cc0011a11034e000834281a300040df40cd8002070a063c001123902f600089208177000449140b780022e5a059c001172102c60008b988153000448f40a38002344a04ec0011a35025e0008c1c811b000450e40878002306a042c0011a1d01a60008c2480bf0004690405b8002346202bc0011a3901566028dd680a700044228a30809300040e3402d8016016c043805305f600b400c832f00ae0154024825680af016c016808700a60bec005800501d901565dc874f04a100b602d805305f6017c046800b0c360ac402a832f00ae04c401681b303a2095a02bc05b00a6015404682fb0016015c12b81b30059))) (q (q (ReplayFast.packedGroup 5 0x4c23f800b0042316c6388b7909960d4447288411376047432e8c3d0e2206b408582cc8043002401b801f0006007424e803f001e11fc00582fb04ae2f3426586bf0cea2102004c013001100760108001004a17443b9801d001600840188001004a17443b982fb01050096001800f0026129a003c55b000d004e005800309460084018861b003e00dc000800f01f2022c0128547002600ec01a807300ee132c88e904502563312012c003094600e2011c06b083e0224016401f803e31fc2aa8c88803f007c17d800b05022fc200fc001003e01dc2e8877300061274010801c803f00dc001847f0016008403480570162016c05d82c50a02128c06e8129058d007600f80bc802f10b4001847f00161404094855b22e602dc41186a6802b079c8b94007800e00ec06340118006002c24e80908003000c005818b001e000c23f800b0272049c0138001093a04a409b9173085a1a9c359809923120c5c04d87aa801f000c252801d001e151c00184a50071003e00184a5002d000e00882590046000c0058137004a0054093819f099607e4000800f210a43b40f28052802b002c0018139133e16b4000912f0ac200ca008c2590046000c0058137002a00ac00080290022009c07d8129007a4404261878904b900462ed85ad0016000c0118259002a00a420985b1026e04e4008812d08ae133c2bc822501c204841e280b9020d00f62719116805304dc093819f0996138488b40158052046c0058259000604dc00a84cf0bb6000400885b3004e0c8407d83350aaa061c52e4029823602ac00181210052048c2ef8599020e188c037402980060484005811b04b204dc011802907ee006c26890ee8053000c090802304b2450401f802b0b3e1064014403381e628d417d8a4e8057000c04c40298046002c12c8003026e049c26580ab0272037c04a80270902226a00ad1410056000c014807d00460844109801500f60a141098041024243ca015c0030c1a027a014c00322820a2a013c04d01b900960468a1905f6286a011c003062d007e2ad80c68033002c0144013800e00ec054400f8256445a006c09d031e03d2001c35d103a15ec00983630006003c08c811b001a0d7440e801907da107c44880331116042c8794019802600341ae881d019200b2009c003001e0464005881d00320d74006801f010a038c0c7802707f6004c08d857b00460fcc012402782f2310c17d80ec804b17e4160402387f2289c1ab82950036131c030401f80d6063c5fd8c8b05f6017a00cc0130006003c006881d06ba002c016861707e2007c00c806b09da0284366401f810a13b436683330036131c0e680ad2249) (ReplayFast.packedGroup 3 0x5da009c00308fe002c0948015031e1dec027400d800611fc0098017001a028c0948014802f132c1f2802501b5004e07a80d9002e021a000c009006e007c001801d093a00fc0078013000211fc0108077004e00a407a80d900c6021a014c547099600a409480e70e8a2104199865d061e1c4407282cd035a0442014c5470889009e001847f0016095c05984cb004b04a44724021801600841408003003a0024010812900021274007803708fe009409a91730d5a158c32682fb15fe31cc1dc807307f60292012c021000600740048129003e127423f80010a8e11142aa87788043002401b801f0006007424e803f001e)) (q (ReplayFast.packedGroup 2 0x182409f40098002000c0ae80010af2000c0008aeb08e2033408184bf0036019c0118047083e131c01740018006007424e80010032003c00f8001001200dc001801d093a00fc005800d0026095c17d8ae080270034001847f0996004c1f288e5108204a432e8c7d0e221afa009c00308fe004c7038c79031e) (q (ReplayFast.packedGroup 1 0x160038001000a04fa003c0010006002c160800902be003400780070021003e0018001176e0022006c15f00e208a415d83ac801300040018009094a) (ReplayFast.packedGroup 0 0xc002815d0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29239 : (runProg 6 (evenMask 217) (s29239,get4 s29239 0) p29239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h23 h28 h35 h46 h54 h64 h79 h80 h91 h94 h99 h100 h109 h114 h117 h124 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s29239 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4408 u117 117),Z7185,(R u1 Z5 1)⟩,⟨(R Z916 u114 114),Z5039,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z2042,(R Z5421 u91 91),Z2042,Z2042⟩,⟨Z3352,(R Z5847 u117 117),Z3352,Z3352⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4671 u127 127),(R (R Z7546 u35 35) u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5124 u20 20),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2243,(R (R Z5499 u91 91) u117 117),Z2243,Z2243⟩,⟨Z3608,Z6264,Z3608,Z3608⟩⟩,⟨⟨Z460,(R Z4806 u91 91),(R (R Z7799 u35 35) u99 99),Z460⟩,⟨(R u28 Z1406 28),(R (R Z5216 u91 91) u114 114),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u57 Z2509 57),(R Z5627 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3866,Z6735,Z3866,Z3866⟩⟩,⟨⟨(R Z650 u109 109),(R Z4911 u20 20),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5326 u91 91) u127 127),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2876 u127 127),(R (R Z5749 u117 117) u127 127),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4154 u20 20),Z6927,(R Z4154 u20 20),(R Z4154 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4488 u100 100),Z7242,(R u65 Z29 65)⟩,⟨Z1006,(R Z5064 u20 20),Z1006,Z1006⟩,⟨(R Z2078 u100 100),(R (R Z5439 u91 91) u117 117),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3413,Z5980,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z304 7),(R Z4733 u20 20),(R (R Z7605 u35 35) u99 99),(R u7 Z304 7)⟩,⟨Z1213,(R Z5148 u20 20),Z1213,Z1213⟩,⟨Z2281,(R Z5545 u114 114),Z2281,Z2281⟩,⟨Z3670,Z6428,Z3670,Z3670⟩⟩,⟨⟨Z486,Z4835,Z7845,Z486⟩,⟨(R Z1496 u94 94),(R (R Z5254 u100 100) u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2637 u35 35),(R Z5651 u127 127),(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3984,(R (R Z6799 u35 35) u99 99),Z3984,Z3984⟩⟩,⟨⟨Z696,Z4942,Z696,Z696⟩,⟨Z1885,(R Z5356 u100 100),Z1885,Z1885⟩,⟨(R (R Z2930 u118 118) u128 128),(R Z5776 u114 114),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,⟨Z4215,Z6987,Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4562,(R (R Z7274 u35 35) u99 99),(R u65 Z64 65)⟩,⟨Z1048,(R Z5083 u20 20),Z1048,Z1048⟩,⟨Z2136,(R (R Z5460 u91 91) u117 117),Z2136,Z2136⟩,⟨Z3458,Z6068,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4762 u20 20) u114 114),Z7654,(R u7 Z340 7)⟩,⟨Z1233,(R (R (R Z5168 u20 20) u109 109) u117 117),Z1233,Z1233⟩,⟨(R Z2396 u109 109),(R Z5574 u114 114),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3737,Z6516,Z3737,Z3737⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4862 u114 114),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5277 u109 109),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u124 Z2697 124),(R (R Z5679 u100 100) u127 127),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z4022,(R (R Z6849 u35 35) u99 99),Z4022,Z4022⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R (R Z4965 u91 91) u127 127),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨Z1951,Z5377,Z1951,Z1951⟩,⟨Z3018,(R Z5798 u117 117),Z3018,Z3018⟩,⟨Z4280,Z7089,Z4280,Z4280⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4619 u127 127),Z7364,(R Z162 u20 20)⟩,⟨(R u54 Z1095 54),(R (R (R Z5101 u20 20) u91 91) u127 127),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z2189,(R Z5478 u91 91),Z2189,Z2189⟩,⟨Z3547,Z6180,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z398 1),Z4788,Z7723,(R u1 Z398 1)⟩,⟨(R u28 Z1302 28),(R Z5193 u91 91),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5605,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3791,(R (R Z6652 u35 35) u99 99),Z3791,Z3791⟩⟩,⟨⟨(R u80 Z583 80),(R (R Z4882 u109 109) u127 127),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R Z1706 u99 99),(R Z5306 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z5718,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z4087,Z6871,Z4087,Z4087⟩⟩,⟨⟨(R u65 Z856 65),Z5016,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1981 7),(R (R Z5396 u109 109) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z5823 u109 109) u114 114),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨(R (R Z4340 u91 91) u109 109),Z7147,(R (R Z4340 u91 91) u109 109),(R (R Z4340 u91 91) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4442,(R (R Z7220 u35 35) u99 99),(R u1 Z16 1)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z5044 u114 114),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z2049,(R (R Z5425 u91 91) u114 114),Z2049,Z2049⟩,⟨Z3359,(R (R Z5856 u114 114) u127 127),Z3359,Z3359⟩⟩,⟨⟨Z268,(R (R Z4679 u114 114) u117 117),Z7569,Z268⟩,⟨Z1177,(R (R Z5129 u20 20) u100 100),Z1177,Z1177⟩,⟨Z2249,(R (R (R Z5505 u91 91) u117 117) u127 127),Z2249,Z2249⟩,⟨Z3613,Z6280,Z3613,Z3613⟩⟩,⟨⟨Z470,(R Z4810 u91 91),Z7809,Z470⟩,⟨(R (R u28 (R Z1418 u20 20) 28) u60 60),Z5224,(R (R u28 (R Z1418 u20 20) 28) u60 60),(R (R u28 (R Z1418 u20 20) 28) u60 60)⟩,⟨(R u121 Z2547 121),(R Z5632 u114 114),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3881,Z6743,Z3881,Z3881⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4915 u20 20) u114 114),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1832,(R Z5339 u127 127),Z1832,Z1832⟩,⟨Z2884,(R Z5757 u117 117),Z2884,Z2884⟩,⟨(R (R Z4174 u20 20) u117 117),Z6955,(R (R Z4174 u20 20) u117 117),(R (R Z4174 u20 20) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4510 u100 100) u127 127),(R (R Z7258 u35 35) u99 99),(R u65 Z33 65)⟩,⟨Z1015,(R Z5068 u20 20),Z1015,Z1015⟩,⟨(R Z2082 u100 100),(R (R Z5444 u91 91) u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3425,(R (R Z6004 u35 35) u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z321 71),Z4746,(R (R Z7612 u35 35) u99 99),(R u71 Z321 71)⟩,⟨Z1220,(R Z5152 u20 20),Z1220,Z1220⟩,⟨Z2310,Z5552,Z2310,Z2310⟩,⟨Z3708,Z6452,Z3708,Z3708⟩⟩,⟨⟨Z490,(R Z4840 u100 100),Z490,Z490⟩,⟨Z1553,(R Z5262 u114 114),Z1553,Z1553⟩,⟨Z2644,(R (R Z5657 u100 100) u114 114),Z2644,Z2644⟩,⟨Z3995,Z6812,Z3995,Z3995⟩⟩,⟨⟨(R u7 Z720 7),(R Z4946 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1895,Z5363,Z1895,Z1895⟩,⟨(R u57 Z2947 57),(R Z5782 u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4223 u109 109),(R (R Z7017 u35 35) u99 99),(R Z4223 u109 109),(R Z4223 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4587 u127 127),Z7279,(R u65 Z68 65)⟩,⟨Z1054,(R (R Z5088 u20 20) u91 91),Z1054,Z1054⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5465 u91 91) u109 109),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3498,Z6092,Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4767 u20 20) u127 127),(R (R Z7668 u35 35) u99 99),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u57 Z1248 57),(R (R Z5174 u20 20) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2406,(R Z5580 u127 127),Z2406,Z2406⟩,⟨Z3756,Z6580,Z3756,Z3756⟩⟩,⟨⟨Z550,(R Z4867 u127 127),Z550,Z550⟩,⟨(R u28 Z1611 28),(R (R Z5288 u109 109) u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2715 u100 100) u114 114),(R (R Z5689 u100 100) u117 117),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z4038,(R (R Z6856 u35 35) u99 99),Z4038,Z4038⟩⟩,⟨⟨Z811,(R Z4985 u114 114),Z811,Z811⟩,⟨Z1957,(R Z5382 u109 109),Z1957,Z1957⟩,⟨(R u57 Z3032 57),(R (R Z5803 u114 114) u117 117),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4298 u117 117),Z7102,(R Z4298 u117 117),(R Z4298 u117 117)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4627 u109 109) u114 114),(R (R Z7378 u35 35) u99 99),(R Z166 u20 20)⟩,⟨Z1114,(R Z5108 u20 20),Z1114,Z1114⟩,⟨Z2212,(R (R Z5483 u91 91) u109 109),Z2212,Z2212⟩,⟨Z3568,Z6200,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z422 65),(R Z4793 u114 114),(R (R Z7776 u35 35) u99 99),(R u65 Z422 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5201,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5611 u114 114),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3808,Z6672,Z3808,Z3808⟩⟩,⟨⟨(R Z596 u92 92),Z4886,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1720,(R Z5313 u91 91),Z1720,Z1720⟩,⟨Z2826,(R (R Z5726 u109 109) u114 114),Z2826,Z2826⟩,⟨(R Z4100 u114 114),Z6880,(R Z4100 u114 114),(R Z4100 u114 114)⟩⟩,⟨⟨(R Z887 u20 20),(R Z5021 u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1993 7),(R Z5402 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z5828 u109 109) u117 117),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨(R (R Z4348 u91 91) u114 114),(R (R Z7152 u35 35) u99 99),(R (R Z4348 u91 91) u114 114),(R (R Z4348 u91 91) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4467 u127 127),Z7225,(R u65 Z20 65)⟩,⟨(R Z967 u91 91),(R Z5050 u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2055,(R (R Z5430 u91 91) u127 127),Z2055,Z2055⟩,⟨Z3378,(R Z5863 u117 117),Z3378,Z3378⟩⟩,⟨⟨Z289,(R Z4684 u114 114),Z7582,Z289⟩,⟨Z1202,(R (R (R Z5134 u20 20) u100 100) u117 117),Z1202,Z1202⟩,⟨Z2257,(R Z5513 u109 109),Z2257,Z2257⟩,⟨Z3627,Z6356,Z3627,Z3627⟩⟩,⟨⟨Z478,Z4819,(R (R Z7824 u35 35) u99 99),Z478⟩,⟨Z1461,(R Z5231 u117 117),Z1461,Z1461⟩,⟨(R u54 Z2567 54),(R Z5637 u127 127),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3885,(R (R Z6757 u35 35) u99 99),Z3885,Z3885⟩⟩,⟨⟨(R u80 Z679 80),Z4930,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1836,(R Z5346 u114 114),Z1836,Z1836⟩,⟨(R u54 Z2894 54),(R (R Z5764 u109 109) u117 117),(R u54 Z2894 54),(R u54 Z2894 54)⟩,⟨(R Z4195 u91 91),Z6974,(R Z4195 u91 91),(R Z4195 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4528,Z7263,(R u1 Z38 1)⟩,⟨(R Z1020 u92 92),(R Z5075 u20 20),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u57 Z2093 57),(R (R Z5449 u91 91) u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3443,Z6020,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z328 71),(R Z4751 u20 20),Z7618,(R u71 Z328 71)⟩,⟨Z1224,(R Z5158 u20 20),Z1224,Z1224⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5562 u109 109) u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3715,Z6472,Z3715,Z3715⟩⟩,⟨⟨Z503,(R (R Z4845 u100 100) u117 117),Z503,Z503⟩,⟨Z1566,(R Z5267 u127 127),Z1566,Z1566⟩,⟨(R Z2662 u99 99),(R (R Z5666 u100 100) u114 114),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z4007,Z6821,Z4007,Z4007⟩⟩,⟨⟨(R u80 Z796 80),(R Z4951 u127 127),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5368,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2956 121),(R Z5789 u109 109),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4240 u117 117),Z7026,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨Z88,Z4594,Z7314,Z88⟩,⟨(R Z1075 u117 117),(R (R Z5092 u20 20) u91 91),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2175,(R (R Z5469 u91 91) u117 117),Z2175,Z2175⟩,⟨Z3505,Z6124,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z366 71),(R Z4776 u109 109),Z7699,(R u71 Z366 71)⟩,⟨(R u121 Z1268 121),(R (R Z5180 u20 20) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2413,(R Z5588 u100 100),Z2413,Z2413⟩,⟨Z3762,Z6596,Z3762,Z3762⟩⟩,⟨⟨(R u28 Z560 28),Z4871,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1659,Z5295,Z1659,Z1659⟩,⟨(R Z2745 u61 61),(R (R (R Z5697 u100 100) u114 114) u127 127),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z4058,(R (R Z6863 u35 35) u99 99),Z4058,Z4058⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4996 u100 100) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1965,(R Z5386 u117 117),Z1965,Z1965⟩,⟨(R u124 (R u121 Z3047 121) 124),Z5808,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩,⟨(R Z4318 u91 91),(R (R Z7121 u35 35) u99 99),(R Z4318 u91 91),(R Z4318 u91 91)⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4647 u109 109) u127 127),Z7495,(R Z191 u100 100)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5116 u20 20),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2222,(R (R Z5488 u91 91) u114 114),Z2222,Z2222⟩,⟨Z3583,Z6220,Z3583,Z3583⟩⟩,⟨⟨(R u65 Z430 65),(R Z4798 u127 127),(R (R Z7780 u35 35) u99 99),(R u65 Z430 65)⟩,⟨(R u28 Z1346 28),(R Z5208 u91 91),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2485,(R Z5616 u127 127),Z2485,Z2485⟩,⟨Z3830,Z6714,Z3830,Z3830⟩⟩,⟨⟨Z609,(R (R Z4893 u114 114) u127 127),Z609,Z609⟩,⟨Z1729,(R Z5317 u91 91),Z1729,Z1729⟩,⟨Z2836,Z5735,Z2836,Z2836⟩,⟨(R Z4120 u127 127),Z6895,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩,⟨⟨Z901,(R Z5025 u117 117),Z901,Z901⟩,⟨(R u71 Z2013 71),(R (R Z5407 u114 114) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3318,(R (R (R Z5834 u109 109) u117 117) u127 127),Z3318,Z3318⟩,⟨(R (R Z4367 u91 91) u127 127),Z7158,(R (R Z4367 u91 91) u127 127),(R (R Z4367 u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4482 u100 100) u109 109),(R (R Z7231 u35 35) u99 99),(R u65 Z25 65)⟩,⟨Z999,(R Z5057 u20 20),Z999,Z999⟩,⟨Z2064,(R (R Z5435 u91 91) u109 109),Z2064,Z2064⟩,⟨Z3385,Z5960,Z3385,Z3385⟩⟩,⟨⟨Z295,(R Z4711 u117 117),Z7601,Z295⟩,⟨(R (R Z1207 u20 20) u23 23),(R (R Z5140 u20 20) u109 109),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R u124 Z2274 124),(R Z5521 u100 100),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3658,Z6404,Z3658,Z3658⟩⟩,⟨⟨Z482,(R Z4830 u109 109),(R (R Z7828 u35 35) u99 99),Z482⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5239 u109 109),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2620,(R (R Z5642 u114 114) u127 127),Z2620,Z2620⟩,⟨Z3975,Z6761,Z3975,Z3975⟩⟩,⟨⟨Z685,(R Z4937 u91 91),Z685,Z685⟩,⟨(R Z1843 u35 35),(R Z5351 u127 127),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2923,(R Z5770 u117 117),Z2923,Z2923⟩,⟨Z4203,Z6978,Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4543,Z7267,(R u1 Z43 1)⟩,⟨Z1032,(R Z5079 u20 20),Z1032,Z1032⟩,⟨(R u121 Z2117 121),(R (R Z5456 u91 91) u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3451,Z6048,Z3451,Z3451⟩⟩,⟨⟨Z334,(R (R Z4756 u20 20) u100 100),Z7622,Z334⟩,⟨Z1229,(R (R Z5164 u20 20) u127 127),Z1229,Z1229⟩,⟨(R u126 Z2390 126),Z5569,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3721,Z6492,Z3721,Z3721⟩⟩,⟨⟨Z519,Z4852,Z519,Z519⟩,⟨(R Z1579 u23 23),Z5272,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2666,(R Z5673 u100 100),Z2666,Z2666⟩,⟨Z4015,Z6825,Z4015,Z4015⟩⟩,⟨⟨(R u80 Z801 80),(R Z4959 u91 91),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1925,Z5373,Z1925,Z1925⟩,⟨(R u121 Z2960 121),(R Z5793 u109 109),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4274,Z7047,Z4274,Z4274⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4602,Z7334,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u54 Z1080 54),(R (R (R Z5096 u20 20) u91 91) u114 114),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z2185 u122 122),(R Z5474 u91 91),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3522,Z6148,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z370 71),Z4781,(R (R Z7712 u35 35) u99 99),(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),(R (R Z5186 u20 20) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2432,(R (R Z5594 u100 100) u117 117),Z2432,Z2432⟩,⟨Z3784,(R (R Z6636 u35 35) u99 99),Z3784,Z3784⟩⟩,⟨⟨Z574,(R (R Z4877 u109 109) u114 114),Z574,Z574⟩,⟨(R u65 Z1694 65),(R Z5300 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z5711 u114 114),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨(R Z4074 u100 100),(R (R Z6867 u35 35) u99 99),(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩,⟨⟨(R u65 Z849 65),Z5007,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1974 u118 118),(R (R Z5391 u109 109) u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R Z5817 u109 109) u114 114),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩,⟨(R Z4327 u91 91),Z7139,(R Z4327 u91 91),(R Z4327 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4654,Z7533,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5120 u20 20),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2239 u99 99),(R (R Z5494 u91 91) u114 114),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3594,Z6244,Z3594,Z3594⟩⟩,⟨⟨Z452,(R Z4802 u91 91),Z7785,Z452⟩,⟨Z1358,(R Z5212 u91 91),Z1358,Z1358⟩,⟨(R u80 Z2493 80),(R Z5621 u117 117),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3839,(R (R Z6724 u35 35) u99 99),Z3839,Z3839⟩⟩,⟨⟨Z621,(R Z4902 u127 127),Z621,Z621⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5321 u91 91) u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2857,(R (R Z5742 u114 114) u127 127),Z2857,Z2857⟩,⟨(R Z4134 u20 20),Z6912,(R Z4134 u20 20),(R Z4134 u20 20)⟩⟩,⟨⟨(R Z912 u114 114),(R (R Z5032 u109 109) u117 117),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z2024 u99 99),(R (R Z5414 u117 117) u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3325,(R Z5840 u114 114),Z3325,Z3325⟩,⟨(R Z4391 u109 109),Z7171,(R Z4391 u109 109),(R Z4391 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4419 u127 127),(R (R Z7208 u35 35) u99 99),(R u1 Z6 1)⟩,⟨Z917,(R Z5041 u127 127),Z917,Z917⟩,⟨Z2043,(R Z5422 u91 91),Z2043,Z2043⟩,⟨Z3353,(R Z5851 u127 127),Z3353,Z3353⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4672 u127 127),(R (R Z7547 u35 35) u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5126 u20 20) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2244,(R Z5500 u91 91),Z2244,Z2244⟩,⟨Z3609,(R (R Z6268 u35 35) u99 99),Z3609,Z3609⟩⟩,⟨⟨Z461,(R (R Z4807 u91 91) u114 114),(R (R Z7800 u35 35) u99 99),Z461⟩,⟨(R u28 (R Z1415 u20 20) 28),(R (R Z5218 u91 91) u117 117),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R u57 Z2518 57),(R (R Z5628 u109 109) u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3868,Z6739,Z3868,Z3868⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4912 u20 20),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1829,Z5330,Z1829,Z1829⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z5751 u127 127),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4162 u20 20),Z6929,(R Z4162 u20 20),(R Z4162 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4490 u100 100) u114 114),Z7243,(R u65 Z30 65)⟩,⟨Z1008,(R (R Z5065 u20 20) u109 109),Z1008,Z1008⟩,⟨(R Z2079 u100 100),(R Z5440 u91 91),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3415,Z5984,Z3415,Z3415⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4739 u100 100),Z7606,(R (R u7 Z317 7) u23 23)⟩,⟨Z1215,(R (R Z5149 u20 20) u109 109),Z1215,Z1215⟩,⟨(R u124 Z2284 124),(R Z5547 u117 117),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3689,Z6432,Z3689,Z3689⟩⟩,⟨⟨Z487,(R Z4837 u127 127),Z7847,Z487⟩,⟨(R Z1497 u94 94),(R Z5255 u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2638 u35 35),(R Z5653 u100 100),(R Z2638 u35 35),(R Z2638 u35 35)⟩,⟨Z3986,Z6800,Z3986,Z3986⟩⟩,⟨⟨(R Z703 u94 94),Z4943,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1888,(R (R Z5357 u100 100) u114 114),Z1888,Z1888⟩,⟨(R u57 Z2940 57),(R (R Z5778 u114 114) u127 127),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4216,Z6988,Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4564,(R (R Z7275 u35 35) u99 99),(R u65 Z65 65)⟩,⟨(R Z1049 u23 23),(R (R Z5084 u20 20) u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2151,(R Z5461 u91 91),Z2151,Z2151⟩,⟨Z3488,(R (R Z6076 u35 35) u99 99),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z341 7),(R Z4763 u20 20),Z7656,(R u7 Z341 7)⟩,⟨Z1235,(R (R (R Z5171 u20 20) u109 109) u127 127),Z1235,Z1235⟩,⟨Z2401,(R (R Z5576 u114 114) u127 127),Z2401,Z2401⟩,⟨Z3739,Z6524,Z3739,Z3739⟩⟩,⟨⟨Z546,Z4863,Z546,Z546⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),Z5280,(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩,⟨Z2699,(R (R Z5680 u100 100) u109 109),Z2699,Z2699⟩,⟨Z4023,Z6850,Z4023,Z4023⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),Z4972,(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨Z1952,(R Z5378 u117 117),Z1952,Z1952⟩,⟨(R u57 Z3029 57),Z5799,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4283 u109 109),Z7091,(R Z4283 u109 109),(R Z4283 u109 109)⟩⟩⟩,⟨⟨⟨Z163,(R Z4620 u127 127),Z7366,Z163⟩,⟨Z1103,(R Z5102 u20 20),Z1103,Z1103⟩,⟨Z2193,(R (R Z5480 u91 91) u127 127),Z2193,Z2193⟩,⟨Z3548,Z6184,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z415 65),Z4789,(R (R Z7769 u35 35) u99 99),(R u65 Z415 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5196 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z5608,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3803,Z6656,Z3803,Z3803⟩⟩,⟨⟨(R u80 Z585 80),(R Z4883 u114 114),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1712,(R Z5307 u117 117),Z1712,Z1712⟩,⟨(R u62 (R u54 Z2790 54) 62),Z5720,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨(R Z4091 u109 109),Z6873,(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩,⟨⟨Z864,(R Z5017 u117 117),Z864,Z864⟩,⟨(R u7 Z1986 7),(R Z5397 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3198 126),(R (R (R Z5824 u109 109) u114 114) u117 117),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R Z4342 u91 91),Z7148,(R Z4342 u91 91),(R Z4342 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4443,Z7221,(R u1 Z17 1)⟩,⟨(R (R Z942 u20 20) u23 23),(R (R Z5046 u114 114) u127 127),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z2052,(R Z5426 u91 91),Z2052,Z2052⟩,⟨Z3372,(R (R Z5857 u114 114) u117 117),Z3372,Z3372⟩⟩,⟨⟨Z269,(R (R Z4680 u114 114) u117 117),Z7572,Z269⟩,⟨Z1182,(R (R (R Z5130 u20 20) u100 100) u109 109),Z1182,Z1182⟩,⟨Z2251,(R (R Z5507 u91 91) u127 127),Z2251,Z2251⟩,⟨Z3615,Z6284,Z3615,Z3615⟩⟩,⟨⟨Z472,(R (R Z4812 u91 91) u127 127),Z7812,Z472⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u60 60),(R Z5227 u109 109),(R (R u28 (R Z1419 u20 20) 28) u60 60),(R (R u28 (R Z1419 u20 20) 28) u60 60)⟩,⟨(R u121 Z2548 121),Z5633,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3882,Z6744,Z3882,Z3882⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4916 u20 20),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1833,(R Z5340 u100 100),Z1833,Z1833⟩,⟨Z2885,Z5758,Z2885,Z2885⟩,⟨(R (R Z4176 u20 20) u117 117),Z6963,(R (R Z4176 u20 20) u117 117),(R (R Z4176 u20 20) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4519,Z7259,(R u65 Z34 65)⟩,⟨(R Z1017 u92 92),(R (R Z5069 u20 20) u117 117),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2083,(R (R Z5445 u91 91) u100 100),Z2083,Z2083⟩,⟨Z3427,Z6008,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z322 71),(R Z4747 u117 117),(R (R Z7613 u35 35) u99 99),(R u71 Z322 71)⟩,⟨Z1221,(R (R Z5153 u20 20) u117 117),Z1221,Z1221⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5558 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3710,Z6460,Z3710,Z3710⟩⟩,⟨⟨Z491,(R Z4842 u100 100),Z491,Z491⟩,⟨Z1554,Z5263,Z1554,Z1554⟩,⟨Z2646,(R Z5658 u100 100),Z2646,Z2646⟩,⟨Z3996,Z6814,Z3996,Z3996⟩⟩,⟨⟨(R u7 Z722 7),Z4947,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1897,Z5364,Z1897,Z1897⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5783 u117 117),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4224 u109 109),Z7022,(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4590 u109 109),Z7281,(R u65 Z69 65)⟩,⟨(R Z1072 u117 117),(R (R Z5089 u20 20) u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5466 u91 91),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3500,Z6104,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z363 71),Z4768,(R (R Z7669 u35 35) u99 99),(R u71 Z363 71)⟩,⟨(R u57 Z1251 57),(R (R Z5177 u20 20) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2407,(R Z5581 u117 117),Z2407,Z2407⟩,⟨Z3758,Z6584,Z3758,Z3758⟩⟩,⟨⟨(R u28 Z554 28),(R Z4868 u109 109),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5291 u109 109) u127 127),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u54 Z2722 54),(R (R Z5692 u100 100) u127 127),(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨(R Z4046 u127 127),Z6857,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4987 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1959,Z5383,Z1959,Z1959⟩,⟨(R u57 Z3033 57),(R Z5804 u114 114),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4300 u117 117),Z7103,(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩,⟨⟨⟨Z188,(R (R Z4635 u109 109) u117 117),(R (R Z7379 u35 35) u99 99),Z188⟩,⟨(R Z1123 u94 94),(R Z5110 u20 20),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2213 u35 35),(R (R (R Z5484 u91 91) u109 109) u117 117),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3570,(R (R Z6208 u35 35) u99 99),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z424 65),Z4794,(R (R Z7777 u35 35) u99 99),(R u65 Z424 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5202 u114 114),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2479 u16 16) u64 64),Z5612,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3809,Z6680,Z3809,Z3809⟩⟩,⟨⟨Z599,(R Z4888 u127 127),Z599,Z599⟩,⟨Z1723,(R Z5314 u91 91),Z1723,Z1723⟩,⟨Z2827,(R (R Z5728 u109 109) u117 117),Z2827,Z2827⟩,⟨(R Z4107 u117 117),Z6882,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩,⟨⟨(R Z888 u20 20),Z5022,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u7 Z1997 7),(R Z5403 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z5829 u109 109),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,⟨(R Z4350 u91 91),(R (R Z7153 u35 35) u99 99),(R Z4350 u91 91),(R Z4350 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4470 u100 100),Z7226,(R u65 Z21 65)⟩,⟨(R Z968 u91 91),(R Z5051 u117 117),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2056,(R Z5432 u91 91),Z2056,Z2056⟩,⟨Z3380,(R Z5867 u127 127),Z3380,Z3380⟩⟩,⟨⟨Z292,(R (R Z4690 u114 114) u127 127),Z7583,Z292⟩,⟨(R (R Z1203 u20 20) u23 23),(R (R (R Z5137 u20 20) u100 100) u127 127),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨Z2260,Z5514,Z2260,Z2260⟩,⟨Z3632,Z6368,Z3632,Z3632⟩⟩,⟨⟨Z479,(R Z4822 u117 117),(R (R Z7825 u35 35) u99 99),Z479⟩,⟨Z1464,(R Z5234 u127 127),Z1464,Z1464⟩,⟨Z2576,(R Z5638 u114 114),Z2576,Z2576⟩,⟨Z3886,Z6758,Z3886,Z3886⟩⟩,⟨⟨(R u80 Z680 80),(R Z4931 u114 114),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1837,Z5347,Z1837,Z1837⟩,⟨Z2910,(R Z5765 u109 109),Z2910,Z2910⟩,⟨(R Z4196 u91 91),(R (R Z6975 u35 35) u99 99),(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4531 u114 114),Z7264,(R u1 Z39 1)⟩,⟨(R Z1021 u92 92),(R (R Z5076 u20 20) u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u57 Z2095 57),(R (R (R Z5450 u91 91) u100 100) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3445,Z6028,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z329 71),(R Z4752 u20 20),Z7619,(R u71 Z329 71)⟩,⟨Z1225,(R (R Z5159 u20 20) u114 114),Z1225,Z1225⟩,⟨(R Z2321 u61 61),(R (R Z5565 u109 109) u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3716,Z6476,Z3716,Z3716⟩⟩,⟨⟨Z514,(R Z4846 u100 100),Z514,Z514⟩,⟨Z1569,Z5268,Z1569,Z1569⟩,⟨(R Z2663 u99 99),(R (R Z5668 u100 100) u117 117),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z4010,(R (R Z6822 u35 35) u99 99),Z4010,Z4010⟩⟩,⟨⟨(R u80 Z797 80),(R Z4953 u91 91),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5369 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2957 121),(R (R Z5790 u109 109) u114 114),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4252 u127 127),Z7037,(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4595,Z7320,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R (R Z5093 u20 20) u91 91),Z1076,Z1076⟩,⟨Z2177,(R Z5470 u91 91),Z2177,Z2177⟩,⟨Z3517,Z6128,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z367 71),Z4777,Z7701,(R u71 Z367 71)⟩,⟨(R u121 Z1270 121),(R (R (R Z5182 u20 20) u114 114) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2415,(R Z5589 u100 100),Z2415,Z2415⟩,⟨Z3763,Z6600,Z3763,Z3763⟩⟩,⟨⟨(R u28 Z562 28),Z4873,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u1 Z1666 1),(R Z5297 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u54 Z2774 54) 62),(R (R Z5702 u100 100) u117 117),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,⟨Z4059,(R (R Z6864 u35 35) u99 99),Z4059,Z4059⟩⟩,⟨⟨(R u65 Z843 65),(R Z4997 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1968,Z5387,Z1968,Z1968⟩,⟨(R u121 Z3058 121),(R Z5811 u117 117),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R Z4319 u91 91),Z7124,(R Z4319 u91 91),(R Z4319 u91 91)⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z4648 u109 109) u127 127),Z7506,(R Z192 u100 100)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5117 u20 20),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2236 u99 99),(R Z5489 u91 91),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3585,Z6224,Z3585,Z3585⟩⟩,⟨⟨(R u65 Z431 65),(R Z4799 u91 91),(R (R Z7781 u35 35) u99 99),(R u65 Z431 65)⟩,⟨(R u28 Z1347 28),(R Z5209 u91 91),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u80 Z2487 80),(R Z5617 u109 109),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3833,Z6715,Z3833,Z3833⟩⟩,⟨⟨Z611,(R Z4897 u127 127),Z611,Z611⟩,⟨Z1735,(R Z5318 u91 91),Z1735,Z1735⟩,⟨Z2837,(R Z5738 u114 114),Z2837,Z2837⟩,⟨(R Z4126 u20 20),Z6896,(R Z4126 u20 20),(R Z4126 u20 20)⟩⟩,⟨⟨Z904,Z5026,Z904,Z904⟩,⟨(R u71 Z2018 71),(R Z5408 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,(R (R Z5836 u109 109) u127 127),Z3319,Z3319⟩,⟨Z4371,Z7159,Z4371,Z4371⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4483 u100 100) u109 109),Z7232,(R u65 Z26 65)⟩,⟨Z1000,(R (R Z5058 u20 20) u91 91),Z1000,Z1000⟩,⟨Z2070,(R Z5436 u91 91),Z2070,Z2070⟩,⟨Z3386,Z5964,Z3386,Z3386⟩⟩,⟨⟨Z296,(R Z4712 u117 117),Z7602,Z296⟩,⟨Z1209,(R Z5141 u20 20),Z1209,Z1209⟩,⟨Z2275,(R Z5525 u100 100),Z2275,Z2275⟩,⟨Z3663,Z6408,Z3663,Z3663⟩⟩,⟨⟨Z483,Z4831,(R (R Z7829 u35 35) u99 99),Z483⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5243 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2626,Z5644,Z2626,Z2626⟩,⟨(R Z3978 u20 20),(R (R Z6772 u35 35) u99 99),(R Z3978 u20 20),(R Z3978 u20 20)⟩⟩,⟨⟨(R u80 Z689 80),Z4939,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1871,(R Z5352 u100 100),Z1871,Z1871⟩,⟨(R (R Z2925 u118 118) u128 128),Z5771,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,⟨(R Z4207 u100 100),Z6979,(R Z4207 u100 100),(R Z4207 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4552 u127 127),Z7268,(R u1 Z44 1)⟩,⟨(R Z1044 u23 23),(R (R Z5080 u20 20) u109 109),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u121 Z2119 121),(R Z5457 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3452,Z6052,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z335 7),(R Z4758 u20 20),Z7624,(R u7 Z335 7)⟩,⟨Z1230,(R (R Z5165 u20 20) u109 109),Z1230,Z1230⟩,⟨(R u126 Z2391 126),(R Z5571 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3722,Z6500,Z3722,Z3722⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4853 u114 114),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1581,(R Z5273 u117 117),Z1581,Z1581⟩,⟨Z2667,(R (R Z5674 u100 100) u114 114),Z2667,Z2667⟩,⟨Z4016,(R (R Z6832 u35 35) u99 99),Z4016,Z4016⟩⟩,⟨⟨(R u80 Z803 80),(R (R Z4960 u91 91) u114 114),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1928,(R Z5374 u109 109),Z1928,Z1928⟩,⟨(R u121 Z2962 121),(R (R Z5795 u109 109) u127 127),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4275,Z7048,Z4275,Z4275⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4608 u117 117),Z7337,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R (R Z5097 u20 20) u91 91),Z1082,Z1082⟩,⟨(R Z2186 u122 122),(R (R Z5475 u91 91) u114 114),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3524,Z6160,Z3524,Z3524⟩⟩,⟨⟨Z387,(R Z4784 u91 91),(R (R Z7713 u35 35) u99 99),Z387⟩,⟨Z1288,(R (R Z5187 u20 20) u117 117),Z1288,Z1288⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5600 u109 109),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3786,(R (R Z6640 u35 35) u99 99),Z3786,Z3786⟩⟩,⟨⟨(R u80 Z577 80),(R Z4878 u109 109),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u65 Z1695 65),(R (R Z5302 u114 114) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z5712,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,⟨(R Z4075 u100 100),(R (R Z6868 u35 35) u99 99),(R Z4075 u100 100),(R Z4075 u100 100)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5008 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1975 u118 118),(R Z5392 u109 109),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R Z5818 u109 109),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩,⟨(R Z4330 u91 91),Z7141,(R Z4330 u91 91),(R Z4330 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4660 u117 117),Z7535,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5121 u20 20) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2240 u99 99),(R (R (R Z5495 u91 91) u114 114) u117 117),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3595,Z6248,Z3595,Z3595⟩⟩,⟨⟨Z453,(R Z4803 u91 91),Z7786,Z453⟩,⟨(R u28 Z1395 28),(R Z5213 u91 91),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u80 Z2495 80),(R Z5624 u127 127),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3840,Z6725,Z3840,Z3840⟩⟩,⟨⟨Z625,(R Z4905 u20 20),Z625,Z625⟩,⟨(R Z1760 u100 100),(R Z5322 u91 91),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z5743 u117 117),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4138 u20 20),Z6920,(R Z4138 u20 20),(R Z4138 u20 20)⟩⟩,⟨⟨(R Z913 u114 114),(R Z5036 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z2030,(R Z5416 u127 127),Z2030,Z2030⟩,⟨Z3326,(R (R Z5842 u114 114) u127 127),Z3326,Z3326⟩,⟨(R Z4392 u109 109),Z7172,(R Z4392 u109 109),(R Z4392 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4422 u100 100),Z7209,(R u1 Z7 1)⟩,⟨Z932,(R Z5042 u114 114),Z932,Z932⟩,⟨Z2044,(R (R Z5423 u91 91) u109 109),Z2044,Z2044⟩,⟨Z3355,(R (R Z5853 u114 114) u117 117),Z3355,Z3355⟩⟩,⟨⟨Z247,(R Z4674 u114 114),(R (R Z7548 u35 35) u99 99),Z247⟩,⟨(R u71 Z1174 71),(R (R Z5127 u20 20) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2246,(R (R Z5502 u91 91) u127 127),Z2246,Z2246⟩,⟨Z3610,Z6272,Z3610,Z3610⟩⟩,⟨⟨Z462,(R Z4808 u91 91),(R (R Z7801 u35 35) u99 99),Z462⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u60 60),(R Z5219 u91 91),(R (R u28 (R Z1416 u20 20) 28) u60 60),(R (R u28 (R Z1416 u20 20) 28) u60 60)⟩,⟨(R u57 Z2521 57),(R Z5629 u109 109),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3875,(R (R Z6741 u35 35) u99 99),Z3875,Z3875⟩⟩,⟨⟨Z652,(R (R Z4913 u20 20) u109 109),Z652,Z652⟩,⟨Z1830,Z5333,Z1830,Z1830⟩,⟨Z2878,(R Z5755 u114 114),Z2878,Z2878⟩,⟨(R (R Z4166 u20 20) u114 114),Z6931,(R (R Z4166 u20 20) u114 114),(R (R Z4166 u20 20) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4494 u100 100),Z7247,(R u65 Z31 65)⟩,⟨Z1009,(R Z5066 u20 20),Z1009,Z1009⟩,⟨Z2080,(R (R Z5442 u91 91) u127 127),Z2080,Z2080⟩,⟨Z3422,Z5988,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z318 71),Z4744,Z7607,(R u71 Z318 71)⟩,⟨Z1217,(R Z5150 u20 20),Z1217,Z1217⟩,⟨(R u124 Z2287 124),(R Z5550 u127 127),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3696,Z6440,Z3696,Z3696⟩⟩,⟨⟨Z488,(R Z4838 u100 100),Z7850,Z488⟩,⟨(R Z1498 u94 94),Z5259,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2639 u35 35),(R Z5654 u100 100),(R Z2639 u35 35),(R Z2639 u35 35)⟩,⟨(R Z3990 u91 91),Z6806,(R Z3990 u91 91),(R Z3990 u91 91)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4944 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1893,(R Z5358 u100 100),Z1893,Z1893⟩,⟨(R u57 Z2941 57),(R Z5779 u117 117),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4218,Z7003,Z4218,Z4218⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4570,(R (R Z7276 u35 35) u99 99),(R u65 Z66 65)⟩,⟨Z1050,(R Z5085 u20 20),Z1050,Z1050⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5463 u91 91) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3491,Z6080,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4764 u20 20) u117 117),(R (R Z7660 u35 35) u99 99),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),(R (R Z5172 u20 20) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2402,(R Z5577 u117 117),Z2402,Z2402⟩,⟨Z3741,Z6532,Z3741,Z3741⟩⟩,⟨⟨Z548,(R Z4864 u117 117),Z548,Z548⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R Z5286 u109 109) u114 114),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨(R u124 Z2701 124),(R (R (R Z5686 u100 100) u109 109) u127 127),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨(R Z4026 u114 114),Z6851,(R Z4026 u114 114),(R Z4026 u114 114)⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z4973 u114 114),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1954,Z5379,Z1954,Z1954⟩,⟨(R u57 Z3030 57),(R Z5801 u127 127),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4291 u114 114),(R (R Z7100 u35 35) u99 99),(R Z4291 u114 114),(R Z4291 u114 114)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4623 u109 109),Z7367,(R Z164 u20 20)⟩,⟨Z1105,(R Z5106 u20 20),Z1105,Z1105⟩,⟨Z2196,(R (R Z5481 u91 91) u109 109),Z2196,Z2196⟩,⟨Z3563,Z6188,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z418 65),Z4790,Z7770,(R u65 Z418 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5199,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2454,(R Z5609 u109 109),Z2454,Z2454⟩,⟨Z3805,Z6664,Z3805,Z3805⟩⟩,⟨⟨Z587,Z4884,Z587,Z587⟩,⟨Z1715,(R (R Z5309 u117 117) u127 127),Z1715,Z1715⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z5724 u127 127),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z4096,Z6875,Z4096,Z4096⟩⟩,⟨⟨Z882,Z5018,Z882,Z882⟩,⟨(R u7 Z1987 7),Z5398,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R Z5825 u109 109) u114 114),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩,⟨(R Z4343 u91 91),Z7149,(R Z4343 u91 91),(R Z4343 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4447 u114 114),Z7223,(R u1 Z18 1)⟩,⟨(R Z964 u91 91),(R Z5047 u117 117),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2053,(R (R Z5427 u91 91) u117 117),Z2053,Z2053⟩,⟨Z3373,(R (R (R Z5859 u114 114) u117 117) u127 127),Z3373,Z3373⟩⟩,⟨⟨Z270,(R Z4682 u114 114),Z7580,Z270⟩,⟨Z1196,(R (R Z5131 u20 20) u100 100),Z1196,Z1196⟩,⟨Z2253,Z5511,Z2253,Z2253⟩,⟨Z3618,Z6292,Z3618,Z3618⟩⟩,⟨⟨Z473,Z4813,Z7814,Z473⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u60 60),(R Z5229 u114 114),(R (R u28 (R Z1420 u20 20) 28) u60 60),(R (R u28 (R Z1420 u20 20) 28) u60 60)⟩,⟨(R (R Z2556 u114 114) u117 117),(R Z5634 u117 117),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3883,Z6755,Z3883,Z3883⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4917 u20 20) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1834,Z5342,Z1834,Z1834⟩,⟨Z2888,(R Z5760 u127 127),Z2888,Z2888⟩,⟨(R Z4178 u20 20),Z6965,(R Z4178 u20 20),(R Z4178 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4523 u109 109),Z7261,(R u1 Z36 1)⟩,⟨(R Z1018 u92 92),(R (R Z5072 u20 20) u127 127),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u57 Z2086 57),(R (R (R Z5446 u91 91) u100 100) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3428,Z6012,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z325 71),Z4748,(R (R Z7614 u35 35) u99 99),(R u71 Z325 71)⟩,⟨Z1222,(R (R Z5156 u20 20) u127 127),Z1222,Z1222⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5559 u109 109),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3712,Z6464,Z3712,Z3712⟩⟩,⟨⟨Z492,(R (R Z4843 u100 100) u114 114),Z492,Z492⟩,⟨Z1557,(R Z5264 u117 117),Z1557,Z1557⟩,⟨(R Z2660 u99 99),(R (R Z5659 u100 100) u117 117),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨(R Z4002 u100 100),Z6815,(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4948 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1898,(R Z5365 u109 109),Z1898,Z1898⟩,⟨(R u121 Z2954 121),(R (R Z5785 u117 117) u127 127),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4228,Z7023,Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4591 u109 109),Z7284,(R u65 Z70 65)⟩,⟨(R Z1073 u117 117),(R (R (R Z5090 u20 20) u91 91) u100 100),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2166,(R (R Z5467 u91 91) u114 114),Z2166,Z2166⟩,⟨Z3501,Z6108,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z364 71),Z4771,Z7673,(R u71 Z364 71)⟩,⟨(R u57 Z1253 57),(R (R Z5178 u20 20) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2408,(R (R Z5583 u117 117) u127 127),Z2408,Z2408⟩,⟨Z3759,Z6588,Z3759,Z3759⟩⟩,⟨⟨Z555,Z4869,Z555,Z555⟩,⟨(R u80 Z1640 80),(R Z5292 u114 114),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u54 Z2729 54),(R (R (R Z5694 u100 100) u114 114) u117 117),(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨(R Z4048 u127 127),Z6858,(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4992 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1961,(R Z5384 u114 114),Z1961,Z1961⟩,⟨(R u57 Z3034 57),(R (R Z5806 u114 114) u127 127),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4311 u127 127),Z7112,(R Z4311 u127 127),(R Z4311 u127 127)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4636 u109 109) u117 117),Z7384,(R Z189 u100 100)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5111 u20 20) u117 117),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2214 u35 35),(R (R Z5485 u91 91) u109 109),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3581,Z6212,Z3581,Z3581⟩⟩,⟨⟨(R u65 Z427 65),(R Z4795 u117 117),(R (R Z7778 u35 35) u99 99),(R u65 Z427 65)⟩,⟨(R u28 Z1342 28),(R Z5204 u117 117),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5613 u117 117),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3823,Z6688,Z3823,Z3823⟩⟩,⟨⟨Z602,(R (R Z4890 u114 114) u117 117),Z602,Z602⟩,⟨Z1724,(R (R Z5315 u91 91) u100 100),Z1724,Z1724⟩,⟨Z2828,(R (R Z5731 u109 109) u127 127),Z2828,Z2828⟩,⟨(R Z4108 u117 117),Z6893,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨Z892,(R Z5023 u114 114),Z892,Z892⟩,⟨(R u71 Z2007 71),(R (R Z5404 u114 114) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z5831 u109 109) u127 127),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,⟨(R Z4358 u91 91),(R (R Z7154 u35 35) u99 99),(R Z4358 u91 91),(R Z4358 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4474 u100 100),Z7227,(R u65 Z22 65)⟩,⟨(R Z969 u91 91),(R (R Z5053 u117 117) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2058,(R Z5433 u91 91),Z2058,Z2058⟩,⟨Z3382,(R (R Z5870 u117 117) u127 127),Z3382,Z3382⟩⟩,⟨⟨Z293,(R Z4695 u117 117),(R (R Z7598 u35 35) u99 99),Z293⟩,⟨(R (R Z1204 u20 20) u23 23),(R Z5138 u20 20),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨Z2269,(R Z5515 u114 114),Z2269,Z2269⟩,⟨Z3653,(R (R Z6376 u35 35) u99 99),Z3653,Z3653⟩⟩,⟨⟨Z480,(R Z4825 u127 127),(R (R Z7826 u35 35) u99 99),Z480⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5235 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2584 u58 58),(R (R Z5639 u114 114) u117 117),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨(R Z3927 u100 100),Z6759,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩,⟨⟨(R u80 Z682 80),Z4932,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1838,(R Z5348 u117 117),Z1838,Z1838⟩,⟨Z2911,(R (R Z5767 u109 109) u127 127),Z2911,Z2911⟩,⟨Z4197,Z6976,Z4197,Z4197⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4532 u114 114),(R (R Z7265 u35 35) u99 99),(R u1 Z40 1)⟩,⟨(R Z1022 u92 92),(R Z5077 u20 20),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u57 Z2100 57),(R Z5454 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3446,Z6036,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4753 u20 20) u91 91),Z7620,(R u71 Z332 71)⟩,⟨Z1226,(R Z5160 u20 20),Z1226,Z1226⟩,⟨(R u126 Z2386 126),(R Z5566 u114 114),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3718,Z6484,Z3718,Z3718⟩⟩,⟨⟨Z515,(R (R Z4848 u100 100) u127 127),Z515,Z515⟩,⟨(R Z1574 u23 23),(R Z5269 u109 109),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R Z2664 u99 99),(R (R Z5671 u100 100) u127 127),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z4011,Z6823,Z4011,Z4011⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4954 u91 91) u100 100),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5370,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2958 121),(R Z5791 u109 109),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4266 u100 100),Z7044,(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4596,Z7326,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R (R (R Z5094 u20 20) u91 91) u109 109),Z1077,Z1077⟩,⟨Z2180,(R (R Z5472 u91 91) u127 127),Z2180,Z2180⟩,⟨Z3519,Z6136,Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4778 u114 114),(R (R Z7705 u35 35) u99 99),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1271 121),(R (R Z5183 u20 20) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2417,(R (R Z5592 u100 100) u114 114),Z2417,Z2417⟩,⟨Z3775,(R (R Z6604 u35 35) u99 99),Z3775,Z3775⟩⟩,⟨⟨(R u28 Z566 28),(R Z4875 u127 127),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1680 u35 35),(R Z5298 u114 114),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨(R Z4063 u91 91),(R (R Z6865 u35 35) u99 99),(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4998 u100 100) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1971 u118 118),(R Z5389 u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u124 Z3105 124),(R (R Z5813 u117 117) u127 127),(R u124 Z3105 124),(R u124 Z3105 124)⟩,⟨(R (R Z4322 u91 91) u100 100),Z7125,(R (R Z4322 u91 91) u100 100),(R (R Z4322 u91 91) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4650 u114 114),Z7508,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5118 u20 20),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2237 u99 99),(R Z5491 u91 91),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3589,Z6232,Z3589,Z3589⟩⟩,⟨⟨Z440,(R Z4800 u91 91),Z7782,Z440⟩,⟨(R u28 Z1349 28),(R (R Z5210 u91 91) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u80 Z2489 80),(R Z5619 u114 114),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3835,Z6718,Z3835,Z3835⟩⟩,⟨⟨Z615,(R Z4898 u117 117),Z615,Z615⟩,⟨Z1743,(R (R Z5319 u91 91) u109 109),Z1743,Z1743⟩,⟨Z2839,(R (R Z5739 u114 114) u117 117),Z2839,Z2839⟩,⟨(R (R Z4130 u20 20) u91 91),Z6909,(R (R Z4130 u20 20) u91 91),(R (R Z4130 u20 20) u91 91)⟩⟩,⟨⟨Z907,(R Z5029 u109 109),Z907,Z907⟩,⟨(R u71 Z2019 71),Z5409,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3320,(R Z5838 u114 114),Z3320,Z3320⟩,⟨(R Z4375 u100 100),Z7164,(R Z4375 u100 100),(R Z4375 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4486 u100 100),Z7235,(R u65 Z27 65)⟩,⟨Z1002,(R Z5060 u20 20),Z1002,Z1002⟩,⟨Z2072,(R (R Z5437 u91 91) u114 114),Z2072,Z2072⟩,⟨Z3388,Z5968,Z3388,Z3388⟩⟩,⟨⟨Z297,(R (R Z4720 u117 117) u127 127),Z7603,Z297⟩,⟨Z1210,(R (R Z5142 u20 20) u114 114),Z1210,Z1210⟩,⟨(R u124 Z2278 124),(R (R Z5531 u100 100) u127 127),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3665,Z6416,Z3665,Z3665⟩⟩,⟨⟨Z484,(R Z4832 u114 114),(R (R Z7830 u35 35) u99 99),Z484⟩,⟨Z1484,(R (R Z5252 u100 100) u114 114),Z1484,Z1484⟩,⟨(R Z2634 u35 35),(R Z5646 u127 127),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨(R Z3979 u20 20),Z6773,(R Z3979 u20 20),(R Z3979 u20 20)⟩⟩,⟨⟨(R u80 Z691 80),(R Z4940 u100 100),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1876,(R Z5353 u100 100),Z1876,Z1876⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z5774 u114 114),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,⟨(R Z4208 u100 100),Z6981,(R Z4208 u100 100),(R Z4208 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4555,Z7269,(R u65 Z62 65)⟩,⟨(R Z1046 u23 23),(R Z5081 u20 20),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u121 Z2123 121),(R (R Z5458 u91 91) u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3454,Z6056,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z337 7),(R Z4759 u20 20),Z7637,(R u7 Z337 7)⟩,⟨Z1231,(R (R (R Z5166 u20 20) u109 109) u114 114),Z1231,Z1231⟩,⟨(R u126 Z2393 126),(R Z5572 u114 114),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3733,(R (R Z6508 u35 35) u99 99),Z3733,Z3733⟩⟩,⟨⟨(R Z541 u79 79),Z4854,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1600 u79 79) u91 91),Z5274,(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨Z2669,(R (R Z5676 u100 100) u117 117),Z2669,Z2669⟩,⟨(R Z4018 u109 109),Z6833,(R Z4018 u109 109),(R Z4018 u109 109)⟩⟩,⟨⟨(R u80 Z804 80),(R Z4961 u91 91),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1931,Z5375,Z1931,Z1931⟩,⟨(R u121 Z2963 121),(R Z5796 u114 114),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4278,Z7049,Z4278,Z4278⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4610,(R (R Z7346 u35 35) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u54 Z1086 54),(R (R (R Z5098 u20 20) u91 91) u117 117),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z2187 u122 122),(R Z5476 u91 91),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3545,Z6168,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z389 1),Z4786,(R (R Z7714 u35 35) u99 99),(R u1 Z389 1)⟩,⟨(R u28 Z1290 28),(R (R (R Z5189 u20 20) u117 117) u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5602 u114 114),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3787,(R (R Z6644 u35 35) u99 99),Z3787,Z3787⟩⟩,⟨⟨(R u80 Z579 80),(R (R Z4879 u109 109) u117 117),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u65 Z1703 65),(R Z5303 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z5714,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,⟨Z4079,Z6869,Z4079,Z4079⟩⟩,⟨⟨(R u65 Z853 65),Z5014,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1976 u118 118),(R (R Z5393 u109 109) u117 117),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),(R (R Z5819 u109 109) u117 117),(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩,⟨(R Z4334 u91 91),(R (R Z7145 u35 35) u99 99),(R Z4334 u91 91),(R Z4334 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4662,(R (R Z7539 u35 35) u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5122 u20 20),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2241 u99 99),(R (R Z5496 u91 91) u114 114),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3596,Z6252,Z3596,Z3596⟩⟩,⟨⟨Z456,(R Z4804 u91 91),Z7787,Z456⟩,⟨(R u28 Z1397 28),(R (R Z5214 u91 91) u109 109),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u80 Z2498 80),(R Z5625 u109 109),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3854,Z6726,Z3854,Z3854⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R Z4906 u20 20) u91 91),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5323 u91 91) u117 117),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2873 u117 117) u127 127),Z5744,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R (R Z4142 u20 20) u100 100),Z6923,(R (R Z4142 u20 20) u100 100),(R (R Z4142 u20 20) u100 100)⟩⟩,⟨⟨(R Z914 u114 114),Z5037,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z2033,(R Z5418 u91 91),Z2033,Z2033⟩,⟨Z3341,Z5844,Z3341,Z3341⟩,⟨(R Z4399 u114 114),Z7179,(R Z4399 u114 114),(R Z4399 u114 114)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4439 u109 109),Z7218,(R u1 Z15 1)⟩,⟨(R (R Z938 u20 20) u23 23),(R (R Z5043 u114 114) u117 117),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z2047,(R Z5424 u91 91),Z2047,Z2047⟩,⟨Z3357,(R Z5854 u114 114),Z3357,Z3357⟩⟩,⟨⟨Z267,(R Z4675 u114 114),(R (R Z7549 u35 35) u99 99),Z267⟩,⟨(R u71 Z1175 71),(R (R Z5128 u20 20) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2247,(R (R Z5503 u91 91) u117 117),Z2247,Z2247⟩,⟨Z3611,Z6276,Z3611,Z3611⟩⟩,⟨⟨Z469,(R (R Z4809 u91 91) u117 117),(R (R Z7802 u35 35) u99 99),Z469⟩,⟨(R (R u28 Z1417 28) u60 60),(R (R Z5221 u91 91) u127 127),(R (R u28 Z1417 28) u60 60),(R (R u28 Z1417 28) u60 60)⟩,⟨(R u57 Z2522 57),(R (R Z5631 u109 109) u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3880,Z6742,Z3880,Z3880⟩⟩,⟨⟨Z657,(R Z4914 u20 20),Z657,Z657⟩,⟨Z1831,(R Z5336 u117 117),Z1831,Z1831⟩,⟨(R u54 Z2882 54),Z5756,(R u54 Z2882 54),(R u54 Z2882 54)⟩,⟨(R Z4170 u20 20),Z6953,(R Z4170 u20 20),(R Z4170 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4502 u100 100),Z7257,(R u65 Z32 65)⟩,⟨Z1012,(R (R Z5067 u20 20) u114 114),Z1012,Z1012⟩,⟨(R Z2081 u100 100),(R (R Z5443 u91 91) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3424,Z5996,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z319 71),(R Z4745 u114 114),Z7609,(R u71 Z319 71)⟩,⟨Z1219,(R (R Z5151 u20 20) u114 114),Z1219,Z1219⟩,⟨(R Z2290 u100 100),(R Z5551 u109 109),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3707,Z6448,Z3707,Z3707⟩⟩,⟨⟨Z489,(R Z4839 u100 100),Z489,Z489⟩,⟨Z1499,Z5261,Z1499,Z1499⟩,⟨Z2640,(R (R Z5655 u100 100) u109 109),Z2640,Z2640⟩,⟨Z3994,(R (R Z6811 u35 35) u99 99),Z3994,Z3994⟩⟩,⟨⟨(R u7 Z719 7),Z4945,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1894,(R (R Z5359 u100 100) u117 117),Z1894,Z1894⟩,⟨(R u57 Z2945 57),Z5780,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4220,(R (R Z7016 u35 35) u99 99),Z4220,Z4220⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4578,Z7278,(R u65 Z67 65)⟩,⟨Z1051,(R (R Z5087 u20 20) u127 127),Z1051,Z1051⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5464 u91 91),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3495,Z6084,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z361 71),(R Z4765 u20 20),(R (R Z7667 u35 35) u99 99),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R Z5173 u20 20),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2404,Z5578,Z2404,Z2404⟩,⟨Z3752,(R (R Z6576 u35 35) u99 99),Z3752,Z3752⟩⟩,⟨⟨(R u28 Z549 28),Z4865,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1606,(R Z5287 u109 109),Z1606,Z1606⟩,⟨(R u124 Z2710 124),(R (R Z5687 u100 100) u114 114),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z4030,Z6852,Z4030,Z4030⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),Z4984,(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨Z1955,(R Z5381 u127 127),Z1955,Z1955⟩,⟨(R u57 Z3031 57),(R Z5802 u114 114),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4292 u114 114),Z7101,(R Z4292 u114 114),(R Z4292 u114 114)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4624 u109 109),(R (R Z7377 u35 35) u99 99),(R Z165 u20 20)⟩,⟨Z1108,(R (R Z5107 u20 20) u109 109),Z1108,Z1108⟩,⟨(R Z2210 u35 35),(R (R (R Z5482 u91 91) u109 109) u114 114),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3564,Z6192,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z421 65),Z4792,Z7772,(R u65 Z421 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5200 u109 109),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5610,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3806,Z6668,Z3806,Z3806⟩⟩,⟨⟨(R u80 Z590 80),(R Z4885 u117 117),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1717,(R Z5311 u127 127),Z1717,Z1717⟩,⟨Z2825,(R Z5725 u109 109),Z2825,Z2825⟩,⟨(R Z4099 u114 114),Z6877,(R Z4099 u114 114),(R Z4099 u114 114)⟩⟩,⟨⟨(R Z885 u20 20),(R Z5020 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1992 7),(R Z5399 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3231,(R (R (R Z5827 u109 109) u114 114) u127 127),Z3231,Z3231⟩,⟨(R (R Z4346 u91 91) u114 114),Z7151,(R (R Z4346 u91 91) u114 114),(R (R Z4346 u91 91) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4458,Z7224,(R u65 Z19 65)⟩,⟨Z966,Z5048,Z966,Z966⟩,⟨Z2054,(R Z5428 u91 91),Z2054,Z2054⟩,⟨Z3375,(R (R Z5861 u114 114) u127 127),Z3375,Z3375⟩⟩,⟨⟨Z271,(R Z4683 u114 114),(R (R Z7581 u35 35) u99 99),Z271⟩,⟨Z1197,(R (R (R Z5132 u20 20) u100 100) u114 114),Z1197,Z1197⟩,⟨Z2255,Z5512,Z2255,Z2255⟩,⟨Z3620,Z6352,Z3620,Z3620⟩⟩,⟨⟨Z476,(R Z4818 u109 109),(R (R Z7823 u35 35) u99 99),Z476⟩,⟨Z1447,Z5230,Z1447,Z1447⟩,⟨(R u54 Z2566 54),Z5635,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3884,Z6756,Z3884,Z3884⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4920 u20 20) u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1835,Z5343,Z1835,Z1835⟩,⟨(R u54 Z2891 54),(R (R Z5762 u109 109) u114 114),(R u54 Z2891 54),(R u54 Z2891 54)⟩,⟨(R (R Z4186 u20 20) u127 127),Z6973,(R (R Z4186 u20 20) u127 127),(R (R Z4186 u20 20) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4527,Z7262,(R u1 Z37 1)⟩,⟨Z1019,(R (R Z5073 u20 20) u91 91),Z1019,Z1019⟩,⟨(R u57 Z2089 57),(R (R (R Z5448 u91 91) u100 100) u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3441,Z6016,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z326 71),(R Z4750 u127 127),(R (R Z7615 u35 35) u99 99),(R u71 Z326 71)⟩,⟨Z1223,(R (R Z5157 u20 20) u109 109),Z1223,Z1223⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5561 u109 109),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3713,(R (R Z6468 u35 35) u99 99),Z3713,Z3713⟩⟩,⟨⟨Z493,(R Z4844 u100 100),Z493,Z493⟩,⟨Z1560,Z5265,Z1560,Z1560⟩,⟨Z2661,(R (R Z5662 u100 100) u127 127),Z2661,Z2661⟩,⟨Z4006,Z6817,Z4006,Z4006⟩⟩,⟨⟨(R u7 Z725 7),Z4949,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1920 u117 117),(R Z5367 u114 114),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2955 121),(R Z5787 u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4236,Z7024,Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4592 u109 109),Z7291,(R u65 Z71 65)⟩,⟨(R Z1074 u117 117),(R (R Z5091 u20 20) u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2173,(R Z5468 u91 91),Z2173,Z2173⟩,⟨Z3503,Z6120,Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4773,Z7674,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u57 Z1254 57),(R (R (R Z5179 u20 20) u114 114) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2412,(R Z5585 u127 127),Z2412,Z2412⟩,⟨Z3760,Z6592,Z3760,Z3760⟩⟩,⟨⟨(R u28 Z556 28),(R Z4870 u114 114),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5294 u117 117),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2735,(R (R Z5695 u100 100) u114 114),Z2735,Z2735⟩,⟨Z4056,Z6862,Z4056,Z4056⟩⟩,⟨⟨(R u1 Z823 1),(R Z4995 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1963,Z5385,Z1963,Z1963⟩,⟨(R u124 (R u121 Z3046 121) 124),(R Z5807 u117 117),(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩,⟨(R Z4315 u91 91),Z7115,(R Z4315 u91 91),(R Z4315 u91 91)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4646 u109 109) u127 127),(R (R Z7494 u35 35) u99 99),(R Z190 u100 100)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5114 u20 20) u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2215 u35 35),(R (R (R Z5487 u91 91) u109 109) u127 127),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3582,Z6216,Z3582,Z3582⟩⟩,⟨⟨(R u65 Z428 65),Z4796,(R (R Z7779 u35 35) u99 99),(R u65 Z428 65)⟩,⟨(R u28 Z1343 28),(R Z5207 u127 127),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u80 Z2484 80),Z5614,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3824,Z6708,Z3824,Z3824⟩⟩,⟨⟨Z606,(R Z4891 u114 114),Z606,Z606⟩,⟨Z1726,(R Z5316 u91 91),Z1726,Z1726⟩,⟨Z2830,(R Z5732 u114 114),Z2830,Z2830⟩,⟨(R Z4119 u127 127),(R (R Z6894 u35 35) u99 99),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩,⟨⟨Z895,Z5024,Z895,Z895⟩,⟨(R u71 Z2012 71),(R Z5405 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3317,(R (R Z5832 u109 109) u117 117),Z3317,Z3317⟩,⟨(R (R Z4366 u91 91) u127 127),(R (R Z7156 u35 35) u99 99),(R (R Z4366 u91 91) u127 127),(R (R Z4366 u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4478 u100 100),Z7229,(R u65 Z23 65)⟩,⟨Z997,(R Z5055 u127 127),Z997,Z997⟩,⟨Z2059,(R Z5434 u91 91),Z2059,Z2059⟩,⟨Z3384,Z5956,Z3384,Z3384⟩⟩,⟨⟨Z294,(R Z4706 u127 127),Z7599,Z294⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z5139 u20 20),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u124 Z2271 124),(R Z5517 u117 117),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3656,Z6380,Z3656,Z3656⟩⟩,⟨⟨Z481,Z4828,(R (R Z7827 u35 35) u99 99),Z481⟩,⟨(R (R Z1470 u30 30) u61 61),Z5236,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2613,(R Z5640 u114 114),Z2613,Z2613⟩,⟨Z3974,Z6760,Z3974,Z3974⟩⟩,⟨⟨Z683,(R Z4933 u117 117),Z683,Z683⟩,⟨(R Z1839 u35 35),Z5349,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2914,(R Z5768 u114 114),Z2914,Z2914⟩,⟨Z4200,Z6977,Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4539 u117 117),Z7266,(R u1 Z41 1)⟩,⟨Z1023,(R Z5078 u20 20),Z1023,Z1023⟩,⟨(R u121 Z2112 121),(R Z5455 u91 91),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3447,Z6040,Z3447,Z3447⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4755 u20 20),Z7621,(R (R u71 Z333 71) u79 79)⟩,⟨Z1228,(R (R Z5161 u20 20) u117 117),Z1228,Z1228⟩,⟨(R u126 Z2388 126),Z5567,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3719,Z6488,Z3719,Z3719⟩⟩,⟨⟨Z517,(R Z4851 u109 109),Z517,Z517⟩,⟨(R Z1577 u23 23),(R Z5271 u114 114),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R Z2665 u99 99),(R (R Z5672 u100 100) u109 109),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z4014,Z6824,Z4014,Z4014⟩⟩,⟨⟨(R u80 Z800 80),(R Z4956 u91 91),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1924,(R Z5372 u127 127),Z1924,Z1924⟩,⟨(R u121 Z2959 121),(R (R Z5792 u109 109) u117 117),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4267 u100 100),(R (R Z7046 u35 35) u99 99),(R Z4267 u100 100),(R Z4267 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4598 u114 114),Z7329,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R (R Z5095 u20 20) u91 91),Z1079,Z1079⟩,⟨(R Z2183 u122 122),(R (R Z5473 u91 91) u109 109),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3521,(R (R Z6144 u35 35) u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4780 u117 117),Z7708,(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1279 121),(R Z5184 u20 20),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2423,(R Z5593 u100 100),Z2423,Z2423⟩,⟨Z3780,(R (R Z6632 u35 35) u99 99),Z3780,Z3780⟩⟩,⟨⟨(R u80 Z573 80),(R Z4876 u109 109),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u65 Z1692 65),(R (R Z5299 u114 114) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z5706 u100 100) u127 127),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z4071,(R (R Z6866 u35 35) u99 99),Z4071,Z4071⟩⟩,⟨⟨(R u65 Z847 65),(R Z5006 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1973 u118 118),(R Z5390 u109 109),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),(R Z5815 u127 127),(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩,⟨(R Z4326 u91 91),Z7137,(R Z4326 u91 91),(R Z4326 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4651 u114 114),Z7518,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5119 u20 20) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2238,(R (R Z5493 u91 91) u127 127),Z2238,Z2238⟩,⟨Z3591,Z6240,Z3591,Z3591⟩⟩,⟨⟨Z450,(R (R Z4801 u91 91) u100 100),Z7783,Z450⟩,⟨(R u28 Z1350 28),(R Z5211 u91 91),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2491,Z5620,Z2491,Z2491⟩,⟨Z3837,Z6723,Z3837,Z3837⟩⟩,⟨⟨Z620,(R (R Z4900 u117 117) u127 127),Z620,Z620⟩,⟨Z1756,(R Z5320 u91 91),Z1756,Z1756⟩,⟨(R Z2850 u23 23),(R Z5740 u114 114),(R Z2850 u23 23),(R Z2850 u23 23)⟩,⟨(R (R Z4132 u20 20) u91 91),Z6911,(R (R Z4132 u20 20) u91 91),(R (R Z4132 u20 20) u91 91)⟩⟩,⟨⟨Z911,(R Z5031 u109 109),Z911,Z911⟩,⟨(R u71 Z2023 71),(R Z5412 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3322,(R (R Z5839 u114 114) u117 117),Z3322,Z3322⟩,⟨Z4383,Z7166,Z4383,Z4383⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4487 u100 100),(R (R Z7241 u35 35) u99 99),(R u65 Z28 65)⟩,⟨Z1003,(R Z5063 u20 20),Z1003,Z1003⟩,⟨(R Z2077 u100 100),(R Z5438 u91 91),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3412,Z5976,Z3412,Z3412⟩⟩,⟨⟨Z298,(R Z4726 u127 127),Z7604,Z298⟩,⟨Z1212,(R (R Z5144 u20 20) u117 117),Z1212,Z1212⟩,⟨(R u124 Z2280 124),(R Z5534 u109 109),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3668,(R (R Z6424 u35 35) u99 99),Z3668,Z3668⟩⟩,⟨⟨Z485,Z4833,(R (R Z7831 u35 35) u99 99),Z485⟩,⟨(R Z1495 u94 94),(R Z5253 u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2635,(R (R Z5649 u117 117) u127 127),Z2635,Z2635⟩,⟨Z3983,Z6774,Z3983,Z3983⟩⟩,⟨⟨(R u80 Z693 80),Z4941,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1879,(R Z5354 u100 100),Z1879,Z1879⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R Z5775 u114 114) u117 117),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,⟨Z4212,Z6986,Z4212,Z4212⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4559 u109 109),(R (R Z7273 u35 35) u99 99),(R u65 Z63 65)⟩,⟨(R Z1047 u23 23),(R (R Z5082 u20 20) u114 114),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u121 Z2125 121),(R Z5459 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3456,Z6060,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z338 7),(R Z4761 u20 20),Z7639,(R u7 Z338 7)⟩,⟨Z1232,(R (R Z5167 u20 20) u109 109),Z1232,Z1232⟩,⟨(R u126 Z2394 126),(R (R Z5573 u114 114) u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3735,Z6512,Z3735,Z3735⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4856,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),(R Z5276 u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,⟨Z2672,(R Z5677 u100 100),Z2672,Z2672⟩,⟨(R Z4019 u109 109),Z6848,(R Z4019 u109 109),(R Z4019 u109 109)⟩⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R Z4963 u91 91),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨Z1937,(R Z5376 u114 114),Z1937,Z1937⟩,⟨(R (R u121 Z2964 121) u122 122),Z5797,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨Z4279,Z7062,Z4279,Z4279⟩⟩⟩,⟨⟨⟨Z141,(R Z4618 u127 127),Z7347,Z141⟩,⟨Z1088,(R (R Z5099 u20 20) u91 91),Z1088,Z1088⟩,⟨(R Z2188 u122 122),(R (R Z5477 u91 91) u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3546,Z6172,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z392 1),(R Z4787 u100 100),(R (R Z7715 u35 35) u99 99),(R u1 Z392 1)⟩,⟨(R u28 Z1291 28),(R (R Z5191 u20 20) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z5604 u117 117),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3789,(R (R Z6648 u35 35) u99 99),Z3789,Z3789⟩⟩,⟨⟨Z581,(R Z4880 u109 109),Z581,Z581⟩,⟨(R u65 Z1704 65),Z5304,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z5716 u127 127),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,⟨Z4082,Z6870,Z4082,Z4082⟩⟩,⟨⟨(R u65 Z854 65),(R Z5015 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1977,(R Z5394 u109 109),Z1977,Z1977⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R Z5820 u109 109),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩,⟨(R (R Z4339 u91 91) u109 109),Z7146,(R (R Z4339 u91 91) u109 109),(R (R Z4339 u91 91) u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4670 u127 127),Z7542,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5123 u20 20) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2242,(R (R (R Z5498 u91 91) u114 114) u127 127),Z2242,Z2242⟩,⟨Z3606,Z6260,Z3606,Z3606⟩⟩,⟨⟨Z459,(R (R Z4805 u91 91) u109 109),(R (R Z7798 u35 35) u99 99),Z459⟩,⟨(R u28 Z1400 28),(R Z5215 u91 91),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R Z2501 u128 128),(R (R Z5626 u109 109) u114 114),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3861,Z6731,Z3861,Z3861⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z4908 u20 20),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5324 u91 91),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z5747 u117 117),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R Z4150 u20 20),Z6926,(R Z4150 u20 20),(R Z4150 u20 20)⟩⟩,⟨⟨(R Z915 u114 114),(R Z5038 u117 117),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z2041,(R Z5420 u91 91),Z2041,Z2041⟩,⟨Z3351,(R Z5846 u127 127),Z3351,Z3351⟩,⟨(R Z4400 u114 114),Z7182,(R Z4400 u114 114),(R Z4400 u114 114)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29239 ok29239)
