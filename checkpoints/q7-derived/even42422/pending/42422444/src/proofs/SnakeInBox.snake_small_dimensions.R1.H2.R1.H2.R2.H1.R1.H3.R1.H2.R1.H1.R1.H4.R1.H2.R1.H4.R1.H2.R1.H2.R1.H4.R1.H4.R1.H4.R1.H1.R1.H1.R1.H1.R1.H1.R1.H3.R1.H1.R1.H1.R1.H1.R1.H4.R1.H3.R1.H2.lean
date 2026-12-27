import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s18698 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 137997836353544) (lf 90117) (lf 90117)) (node (lf 11879702699) (lf 6272586620770541846548) (lf 11879702699) (lf 11879702699)) (lf 7315742821) (lf 116557561462868)) (node (node (lf 1400971) (lf 138001058578458) (lf 1400971) (lf 1400971)) (node (lf 12953526449) (lf 828759099599880230) (lf 12953526449) (lf 12953526449)) (lf 136905708437720) (lf 774704900767809564)) (node (node (lf 1269787) (lf 138003608961118) (lf 1269787) (lf 1269787)) (lf 6107603027) (lf 3277089) (lf 1144050653250650152)) (node (node (lf 55528357437477) (lf 7453232278088559411208) (lf 55528357437477) (lf 55528357437477)) (lf 14832853149) (lf 3252619) (lf 15301640288))) (node (node (node (lf 1204359) (lf 1130494775330652172) (lf 1204359) (lf 1204359)) (node (lf 11215841098488869093392) (lf 747678908983590932) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 16040911023) (lf 136348770959466)) (node (node (lf 1433739) (lf 138001997414432) (lf 1433739) (lf 1433739)) (node (lf 6778691653) (lf 101166881767472) (lf 6778691653) (lf 6778691653)) (lf 2007277) (lf 136349911810076)) (node (node (lf 1286173) (lf 1103503968992739416) (lf 1286173) (lf 1286173)) (lf 9003002018649834406036) (lf 3350935) (lf 954857686116761644)) (node (node (lf 26940786663461) (lf 1071957875511640072) (lf 26940786663461) (lf 26940786663461)) (lf 1585320401457348696) (lf 3539325) (lf 981886980462428218))) (node (node (node (lf 2483134469) (lf 1130496974890811412) (lf 2483134469) (lf 2483134469)) (node (lf 1368215) (lf 738675003700281370) (lf 1368215) (lf 1368215)) (lf 2023635) (lf 94564442800152)) (node (node (lf 10403094675) (lf 137999715991588) (lf 10403094675) (lf 10403094675)) (node (lf 1630405) (lf 999907975907491910) (lf 1630405) (lf 1630405)) (lf 3195139) (lf 1026915279751708712)) (node (node (lf 2214846487) (lf 828743704423596040) (lf 2214846487) (lf 2214846487)) (lf 66526963769429) (lf 3375445) (lf 12483117114)) (node (node (lf 90068884532267570048622602) (lf 7231790286609372577804) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 107598678076771388835266596) (lf 85771235885084) (lf 119853210615894))) (node (node (node (lf 1237127) (lf 138001058545686) (lf 1237127) (lf 1237127)) (node (lf 17114341563) (lf 122058139484192) (lf 17114341563) (lf 17114341563)) (lf 8121147495) (lf 1026937269984591896)) (node (node (lf 1237015) (lf 1130534359763107882) (lf 1237015) (lf 1237015)) (lf 119860392116362) (lf 3244303) (lf 102261695397928)) (node (node (lf 87046200935750735069642768) (lf 6272586614173472079880) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9224371956933029675162) (lf 3514795) (lf 14227947604)) (node (node (lf 95119232770189) (lf 891789696731185164) (lf 95119232770189) (lf 95119232770189)) (lf 1108016365720846534) (lf 14228185172) (lf 1035947768177016922)))) (node (node (node (node (lf 286731) (lf 1130496974085505032) (lf 286731) (lf 286731)) (node (lf 11745452199) (lf 738671705165398036) (lf 11745452199) (lf 11745452199)) (lf 7315693613) (lf 125353654517846)) (node (node (lf 80999653353768227677749252) (lf 1130514567479771162) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 5033746499) (lf 101166210678822) (lf 5033746499) (lf 5033746499)) (lf 1040507) (lf 94568469331996)) (node (node (lf 50031738707987) (lf 1103500669115629636) (lf 50031738707987) (lf 50031738707987)) (lf 14295916691) (lf 3309863) (lf 119858310889516)) (node (node (lf 125355869642914) (lf 828755799051681800) (lf 125355869642914) (lf 125355869642914)) (lf 53332690034775) (lf 3449251) (lf 17046683744))) (node (node (node (lf 1335435) (lf 1130514566540247052) (lf 1335435) (lf 1335435)) (node (lf 12953460909) (lf 101165002719252) (lf 12953460909) (lf 12953460909)) (lf 16040960177) (lf 774704900767711256)) (node (node (lf 95668115947654) (lf 138003205521440) (lf 95668115947654) (lf 95668115947654)) (node (lf 14295801989) (lf 972886383511928902) (lf 14295801989) (lf 14295801989)) (lf 1941693) (lf 9371810766343270563868)) (node (node (lf 15944730714125) (lf 134705073422430) (lf 15944730714125) (lf 15944730714125)) (lf 52232775721031) (lf 3522881) (lf 981879283881033772)) (node (node (lf 57727649128487) (lf 8781541966586139164680) (lf 57727649128487) (lf 57727649128487)) (lf 6913040483) (lf 3441023) (lf 1144019866924875840))) (node (node (node (lf 13221568645) (lf 1130525562193559572) (lf 13221568645) (lf 13221568645)) (node (lf 32439015923739) (lf 891797393312579610) (lf 32439015923739) (lf 32439015923739)) (lf 2056371) (lf 704536)) (node (node (lf 14161207443) (lf 138001058676774) (lf 14161207443) (lf 14161207443)) (node (lf 14564253833) (lf 1071967769371410506) (lf 14564253833) (lf 14564253833)) (lf 3318163) (lf 12885426216)) (node (node (lf 6375596055) (lf 675614713043927048) (lf 6375596055) (lf 6375596055)) (lf 16711885013) (lf 3490133) (lf 119859653066816)) (node (node (lf 837765199746654346) (lf 8191020978444014092300) (lf 837765199746654346) (lf 837765199746654346)) (lf 1099008066820260004) (lf 94560953106443) (lf 126450683084886))) (node (node (node (lf 79790579942186610048679940) (lf 1103500666028621846) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 17114341551) (lf 111057654333472) (lf 17114341551) (lf 17114341551)) (lf 7986798679) (lf 6443155480)) (node (node (lf 10256777031044682629126) (lf 1103492971191943216) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 5033730061) (lf 3162391) (lf 116554675683368)) (node (node (lf 2885984291) (lf 792708304429383688) (lf 2885984291) (lf 2885984291)) (lf 1810525) (lf 3457381) (lf 786518)) (node (node (lf 8707709976289488486564) (lf 7453223273088327909388) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1108016365720617126) (lf 1106016) (lf 1117018059967332448)))) (node (node (node (node (lf 548899) (lf 1130514566271811592) (lf 548899) (lf 548899)) (node (lf 16040452263) (lf 101165002129428) (lf 16040452263) (lf 16040452263)) (lf 15906676909) (lf 136348770959446)) (node (node (lf 774704907278172292) (lf 1130534358689366042) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 14161584323) (lf 999890383721447462) (lf 14161584323) (lf 14161584323)) (lf 2089211) (lf 105563585773596)) (node (node (lf 120407060603027) (lf 1103500669249847366) (lf 120407060603027) (lf 120407060603027)) (lf 102762974726248130400632900) (lf 3260715) (lf 11543593004)) (node (node (lf 10846892702916925472774) (lf 828759097586614280) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 69825364451359) (lf 3187075) (lf 139653278580836))) (node (node (node (lf 1597603) (lf 1103464382010146836) (lf 1597603) (lf 1597603)) (node (lf 1466515) (lf 101165136347158) (lf 1466515) (lf 1466515)) (lf 974947) (lf 94560953106456)) (node (node (lf 2214731785) (lf 1130494776941264932) (lf 2214731785) (lf 2214731785)) (node (lf 1630279) (lf 111063023288394) (lf 1630279) (lf 1630279)) (lf 69826975227999) (lf 1144000075715575836)) (node (node (lf 846763051944411276) (lf 5460866824533992112136) (lf 846763051944411276) (lf 846763051944411276)) (lf 103367511432038939215151126) (lf 3260743) (lf 9150611975841031946284)) (node (node (lf 57727112224777) (lf 5534689831825006821388) (lf 57727112224777) (lf 57727112224777)) (lf 15369789635) (lf 9060024344) (lf 981901274113589332))) (node (node (node (lf 11074183301) (lf 1130488178931875862) (lf 11074183301) (lf 11074183301)) (node (lf 12550758555) (lf 999900282681540634) (lf 12550758555) (lf 12550758555)) (lf 9224480056518695862450) (lf 15435874328)) (node (node (lf 46731190542357) (lf 137999850209318) (lf 46731190542357) (lf 46731190542357)) (lf 1777801) (lf 3178761) (lf 786472)) (node (node (lf 1302679) (lf 828744803935240200) (lf 1302679) (lf 1302679)) (lf 104576584825608357357961290) (lf 3473755) (lf 12885770304)) (node (node (lf 26941055131685) (lf 6272586616372495335436) (lf 26941055131685) (lf 26941055131685)) (lf 1892455) (lf 136348770959400) (lf 125351439925334))) (node (node (node (lf 9195012228) (lf 137998776467478) (lf 9195012228) (lf 9195012228)) (node (lf 2089147) (lf 6494001601647080685604) (lf 2089147) (lf 2089147)) (lf 17114783975) (lf 119853210615832)) (node (node (lf 13745439023113) (lf 1130525564072607792) (lf 13745439023113) (lf 13745439023113)) (lf 5302214727) (lf 3293463) (lf 136347495612456)) (node (node (lf 12013838499) (lf 74773770272776) (lf 12013838499) (lf 12013838499)) (lf 6241869853) (lf 3391851) (lf 16643981398)) (node (node (lf 8707709976289488437388) (lf 101164465848332) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 66527500754985) (lf 15436177510) (lf 1144050653250650208)))) (node (node (node (node (lf 1204357) (lf 137997836943368) (lf 1204357) (lf 1204357)) (node (lf 35737416605737) (lf 999880487445200916) (lf 35737416605737) (lf 35737416605737)) (lf 69826438324303) (lf 1144034161448697946)) (node (node (lf 647199) (lf 138000118136864) (lf 647199) (lf 647199)) (node (lf 15235342531) (lf 972878685991010346) (lf 15235342531) (lf 15235342531)) (lf 1711434936395595868) (lf 10469769244)) (node (node (lf 8043492070650799079562) (lf 999910175803162698) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 119311307530389) (lf 3178801) (lf 864785692227010604)) (node (node (lf 10847144907794593103878) (lf 909828288926007304) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 139652943790238) (lf 3416479) (lf 16643981418))) (node (node (node (lf 1409359877) (lf 137998641659924) (lf 1409359877) (lf 1409359877)) (node (lf 1515687) (lf 972878684648833046) (lf 1515687) (lf 1515687)) (lf 2056437) (lf 11543085080)) (node (node (lf 1543675923) (lf 1130512369127571492) (lf 1543675923) (lf 1543675923)) (node (lf 12027736550504854511622) (lf 1071978769453793374) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1720444884832075870) (lf 837764092583575592)) (node (node (lf 8117414155484147122316) (lf 6493884492663606050824) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 48934106603545) (lf 3342667) (lf 12482953274)) (node (node (lf 58827831894059) (lf 6124985642184786214924) (lf 58827831894059) (lf 58827831894059)) (lf 1876069) (lf 10470121500) (lf 1026937270387376212))) (node (node (node (lf 188423) (lf 1130494776001740822) (lf 188423) (lf 188423)) (node (lf 12953559213) (lf 999890383049900064) (lf 12953559213) (lf 12953559213)) (lf 2040053) (lf 105558888153112)) (node (node (lf 116558702747794) (lf 1130512369530224682) (lf 116558702747794) (lf 116558702747794)) (lf 58829979639883) (lf 3326217) (lf 16643981352)) (node (node (lf 53328528777241) (lf 675614717875765256) (lf 53328528777241) (lf 53328528777241)) (lf 121510733439179) (lf 3375457) (lf 119860995244116)) (node (node (lf 11068532859376786292772) (lf 738667307118886924) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 61029808136231) (lf 1116987274916986924) (lf 139646433312854))) (node (node (node (lf 352267) (lf 1130494776270176282) (lf 352267) (lf 352267)) (node (lf 1581121) (lf 828759099465662500) (lf 1581121) (lf 1581121)) (lf 13872496543863466164312) (lf 139646433230872)) (node (node (lf 48929945346057) (lf 138002266783818) (lf 48929945346057) (lf 48929945346057)) (lf 7449731143) (lf 3244315) (lf 1144034160575987752)) (node (node (lf 15235080355) (lf 8191093033839028895752) (lf 15235080355) (lf 15235080355)) (lf 761941) (lf 3309935) (lf 126458467762266)) (node (node (lf 7449485359) (lf 828744804740546580) (lf 7449485359) (lf 7449485359)) (lf 109412288176133265261609002) (lf 17046757502) (lf 1144050653250650218))))) (node (node (node (node (node (lf 155653) (lf 1103472077786349576) (lf 155653) (lf 155653)) (node (lf 11879702695) (lf 7305604288900155785236) (lf 11879702695) (lf 11879702695)) (lf 893035) (lf 1117009265149542484)) (node (node (lf 1663115) (lf 1103489671180615706) (lf 1663115) (lf 1663115)) (node (lf 106115490054320) (lf 8191147093527231856678) (lf 106115490054320) (lf 106115490054320)) (lf 136905708437688) (lf 10469310492)) (node (node (lf 32437539397651) (lf 16443179112) (lf 32437539397651) (lf 32437539397651)) (lf 6107619411) (lf 3162407) (lf 105564659515436)) (node (node (lf 125905692565667) (lf 8191102041038283653128) (lf 125905692565667) (lf 125905692565667)) (lf 14832803997) (lf 3375481) (lf 15435874400))) (node (node (node (lf 1335431) (lf 1130496974353940492) (lf 1335431) (lf 1335431)) (node (lf 11215908654132681310224) (lf 765693307493105684) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 17114718383) (lf 139647037456490)) (node (node (lf 1302663) (lf 111058526748704) (lf 1302663) (lf 1302663)) (node (lf 15369543875) (lf 972885284000301124) (lf 15369543875) (lf 15369543875)) (lf 2007261) (lf 139648446742556)) (node (node (lf 18143888236565) (lf 134704670769240) (lf 18143888236565) (lf 18143888236565)) (lf 9002984002601856041108) (lf 3408193) (lf 981879282807259180)) (node (node (lf 22542605918217) (lf 7305793433487435923464) (lf 22542605918217) (lf 22542605918217)) (lf 12986944728738600517664) (lf 3359103) (lf 9371927876426256826426))) (node (node (node (lf 9463472261) (lf 138001058529300) (lf 9463472261) (lf 9463472261)) (node (lf 1107986675349635222) (lf 747682203089240090) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 2023603) (lf 12482723864)) (node (node (lf 12013707411) (lf 1130534359360454692) (lf 12013707411) (lf 12013707411)) (node (lf 14564253893) (lf 8781650087062056714310) (lf 14564253893) (lf 14564253893)) (lf 3219847) (lf 1035922479140667432)) (node (node (lf 6375612447) (lf 8191020976244990836744) (lf 6375612447) (lf 6375612447)) (lf 53332287332377) (lf 3391829) (lf 139650460008506)) (node (node (lf 90068884532267569981440010) (lf 7305577262904345001996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 125909316706469) (lf 1116978478823964700) (lf 1026940568519524438))) (node (node (node (lf 1368199) (lf 1103489670912180246) (lf 1368199) (lf 1368199)) (node (lf 1581231) (lf 12348882976) (lf 1581231) (lf 1581231)) (lf 8121147479) (lf 1035944469373550616)) (node (node (lf 10256524826167014998022) (lf 138001058758704) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 119860392116362) (lf 3260687) (lf 1144016568389681192)) (node (node (lf 87046201075363972919787536) (lf 7305604282303086018568) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 9224371956933029609626) (lf 3375461) (lf 136353669906516)) (node (node (lf 103915728511141) (lf 909804095509102604) (lf 103915728511141) (lf 103915728511141)) (lf 1108016365720846502) (lf 14228217940) (lf 1144034160576118874)))) (node (node (node (node (lf 548875) (lf 1130500272620437512) (lf 548875) (lf 548875)) (node (lf 1433771) (lf 747678904554356756) (lf 1433771) (lf 1433771)) (lf 892973) (lf 126453166162006)) (node (node (lf 774704907278172292) (lf 1103500666297057306) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 5570650179) (lf 8191246172719034187814) (lf 5570650179) (lf 5570650179)) (lf 1007723) (lf 7084324429206577840156)) (node (node (lf 85231410240267290920763402) (lf 1103503967650562116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 14698569923) (lf 3326247) (lf 11543511084)) (node (node (lf 125355399856260) (lf 7305676339897124077576) (lf 125355399856260) (lf 125355399856260)) (lf 69825498701915) (lf 3473785) (lf 126459138850916))) (node (node (node (lf 1597579) (lf 999876090942701580) (lf 1597579) (lf 1597579)) (node (lf 105564995961004) (lf 909808495569223700) (lf 105564995961004) (lf 105564995961004)) (lf 1958065) (lf 10469212184)) (node (node (lf 1140957193) (lf 138003608223776) (lf 1140957193) (lf 1140957193)) (node (lf 15369543813) (lf 999907981276201030) (lf 15369543813) (lf 15369543813)) (lf 1810621) (lf 954848889352650780)) (node (node (lf 18143888187405) (lf 138003608305758) (lf 18143888187405) (lf 18143888187405)) (lf 52232775720983) (lf 3547567) (lf 9150566939844758159404)) (node (node (lf 57727112241161) (lf 8191264170624869285896) (lf 57727112241161) (lf 57727112241161)) (lf 7181475939) (lf 3506559) (lf 1035944469373567060))) (node (node (node (lf 10000375941) (lf 134700107366420) (lf 10000375941) (lf 10000375941)) (node (lf 12685107371) (lf 909811792090497050) (lf 12685107371) (lf 12685107371)) (lf 1859795) (lf 14630469656)) (node (node (lf 14161240211) (lf 1130512369261789222) (lf 14161240211) (lf 14161240211)) (node (lf 1777861) (lf 999917871512141912) (lf 1777861) (lf 1777861)) (lf 3449251) (lf 14227767336)) (node (node (lf 10671579287) (lf 6124994647185017716744) (lf 10671579287) (lf 10671579287)) (lf 16644776148) (lf 3490135) (lf 12885688384)) (node (node (lf 837764100167843978) (lf 666609717644263436) (lf 837764100167843978) (lf 837764100167843978)) (lf 1099004218327990436) (lf 94567328481320) (lf 7114326102))) (node (node (node (lf 9739988966106397196292) (lf 1130522263792844822) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 17114341535) (lf 999917870841004064) (lf 17114341535) (lf 17114341535)) (lf 17114800375) (lf 126450683002904)) (node (node (lf 10671546515) (lf 1130514568956166192) (lf 10671546515) (lf 10671546515)) (lf 1495254456089526340) (lf 3211543) (lf 116555346772008)) (node (node (lf 2886000675) (lf 101164196823048) (lf 2886000675) (lf 2886000675)) (lf 6510321755) (lf 3506533) (lf 15301640278)) (node (node (lf 8707655931444491223180) (lf 738667311682322444) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 9076870067985174806694) (lf 1138784) (lf 1144039658134208608)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1103500665089097736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1958063) (lf 891794094777696276) (lf 1958063) (lf 1958063)) (lf 1957999) (lf 1035947770391609434)) (node (node (lf 139271) (lf 134701180551200) (lf 139271) (lf 139271)) (node (lf 15235326147) (lf 8781650069469870669862) (lf 15235326147) (lf 15235326147)) (lf 2056411) (lf 116558702215196)) (node (node (lf 120409073885339) (lf 1130525565549002822) (lf 120409073885339) (lf 120409073885339)) (lf 102762974726248130400632852) (lf 3326251) (lf 136350985551916)) (node (node (lf 88859811084653856798556166) (lf 7305703361494888349704) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105785658223678075989245982) (lf 3219847) (lf 15435907174))) (node (node (node (lf 7158066364012550996100) (lf 1130485979774369812) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550824099) (lf 972859988789952534) (lf 12550824099) (lf 12550824099)) (lf 974931) (lf 327704)) (node (node (lf 3288473609) (lf 1130500274499485732) (lf 3288473609) (lf 3288473609)) (node (lf 12027664488512300269574) (lf 999917876880851032) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 14093884496544902529118) (lf 1026906484061798428)) (node (node (lf 990878240020267148) (lf 5534653800828964536328) (lf 990878240020267148) (lf 990878240020267148)) (lf 1777753) (lf 3293511) (lf 9371972904725949218860)) (node (node (lf 57727649128457) (lf 5682263784414951669772) (lf 57727649128457) (lf 57727649128457)) (lf 15369789603) (lf 1105944) (lf 1026937269984690260))) (node (node (node (lf 13221666949) (lf 137998775877654) (lf 13221666949) (lf 13221666949)) (node (lf 9224218816401005428890) (lf 101165405372442) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 991349) (lf 868376)) (node (node (lf 117108525670547) (lf 1130534359494672422) (lf 117108525670547) (lf 117108525670547)) (lf 118760544960648) (lf 3227913) (lf 15301640232)) (node (node (lf 14966579351) (lf 7231799291609604079624) (lf 14966579351) (lf 14966579351)) (lf 104576584825608357357961242) (lf 3490139) (lf 136352327729216)) (node (node (lf 26941055131661) (lf 7305604284502109274124) (lf 26941055131661) (lf 26941055131661)) (lf 61029942616135) (lf 11543863340) (lf 1117018059967332438))) (node (node (node (lf 1138699) (lf 1130534358420930582) (lf 1138699) (lf 1138699)) (node (lf 2089135) (lf 747687705076613156) (lf 2089135) (lf 2089135)) (lf 2089207) (lf 1144034160575987736)) (node (node (lf 48929945346069) (lf 138000521297968) (lf 48929945346069) (lf 48929945346069)) (lf 6375989323) (lf 3326231) (lf 139646433148968)) (node (node (lf 15235063971) (lf 6125057697579801018376) (lf 15235063971) (lf 15235063971)) (lf 6510321749) (lf 3441003) (lf 17046683734)) (node (node (lf 1433647) (lf 972854492306014220) (lf 1433647) (lf 1433647)) (lf 66527500738601) (lf 1138794) (lf 1117018059967381604)))) (node (node (node (node (lf 1335429) (lf 1130534357481406472) (lf 1335429) (lf 1335429)) (node (lf 26941055115281) (lf 81370840039444) (lf 26941055115281) (lf 26941055115281)) (lf 69826438324271) (lf 136348770959456)) (node (node (lf 647215) (lf 134701985955872) (lf 647215) (lf 647215)) (node (lf 14161633475) (lf 101166479114282) (lf 14161633475) (lf 14161633475)) (lf 2056429) (lf 125354795368476)) (node (node (lf 8043618172539944263818) (lf 1130525565817438282) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 117112149942421) (lf 3244337) (lf 8043645201829859950636)) (node (node (lf 15503515811) (lf 972878683709308936) (lf 15503515811) (lf 15503515811)) (lf 17047478430) (lf 3441021) (lf 17046683754))) (node (node (node (lf 2483101701) (lf 1103472078591655956) (lf 2483101701) (lf 2483101701)) (node (lf 1515671) (lf 999900282413105174) (lf 1515671) (lf 1515671)) (lf 2007251) (lf 837764092583575576)) (node (node (lf 1812111379) (lf 1130514568150859812) (lf 1812111379) (lf 1812111379)) (node (lf 98531217821735768159698950) (lf 130854232637544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 17114718431) (lf 954857684640038952)) (node (node (lf 990895282651824268) (lf 7305541231908302716936) (lf 990895282651824268) (lf 990895282651824268)) (lf 66526963769431) (lf 3440973) (lf 119859250413626)) (node (node (lf 58827831861283) (lf 6272559594774731063308) (lf 58827831861283) (lf 58827831861283)) (lf 57731139018789) (lf 954848892238331932) (lf 9150611997831264501844))) (node (node (node (lf 319495) (lf 1130496975025029142) (lf 319495) (lf 319495)) (node (lf 12953559197) (lf 91266444738592) (lf 12953559197) (lf 12953559197)) (lf 2007269) (lf 1144019866924613656)) (node (node (lf 116558232961156) (lf 1130514568553513002) (lf 116558232961156) (lf 116558232961156)) (lf 99740291233317385788735498) (lf 3178765) (lf 17046683688)) (node (node (lf 53330676293661) (lf 8781325793804024987656) (lf 53330676293661) (lf 53330676293661)) (lf 121510733373595) (lf 3408225) (lf 14227865684)) (node (node (lf 97318390292645) (lf 747674506507845644) (lf 97318390292645) (lf 97318390292645)) (lf 131407143526567) (lf 12483387450) (lf 1144050653250650198))) (node (node (node (lf 614411) (lf 1130496975293464602) (lf 614411) (lf 614411)) (node (lf 21475369008) (lf 7453277329477995986980) (lf 21475369008) (lf 21475369008)) (lf 1693419988264583272) (lf 1144040757645852696)) (node (node (lf 18143619751945) (lf 134704671424600) (lf 18143619751945) (lf 18143619751945)) (lf 7449862223) (lf 3391773) (lf 136347495694376)) (node (node (lf 12013887651) (lf 738665112659066888) (lf 12013887651) (lf 12013887651)) (lf 6241820701) (lf 3342703) (lf 14630600794)) (node (node (lf 3154468903) (lf 8191029990041315360788) (lf 3154468903) (lf 3154468903)) (lf 109412288176133265261412394) (lf 1116994971498381370) (lf 137998776573974))))) (node (node (node (node (node (lf 286725) (lf 1130493675550572552) (lf 286725) (lf 286725)) (node (lf 1450159) (lf 7453178241490100633620) (lf 1450159) (lf 1450159)) (lf 7315742765) (lf 119856096297046)) (node (node (lf 1155085) (lf 1130511268944838682) (lf 1155085) (lf 1155085)) (node (lf 1597507) (lf 792724800862027814) (lf 1597507) (lf 1597507)) (lf 1121531563521802424) (lf 864776894657396764)) (node (node (lf 50031738724379) (lf 16845832296) (lf 50031738724379) (lf 50031738724379)) (lf 14698586323) (lf 3227943) (lf 116559775957036)) (node (node (lf 125905692565637) (lf 747672311913824264) (lf 125905692565637) (lf 125905692565637)) (lf 121510666338460) (lf 3408249) (lf 868448))) (node (node (node (lf 1597575) (lf 1130500272888872972) (lf 1597575) (lf 1597575)) (node (lf 11879702701) (lf 792714905257377812) (lf 11879702701) (lf 11879702701)) (lf 139654017630382) (lf 1144050654123114616)) (node (node (lf 1433735) (lf 138002265882656) (lf 1433735) (lf 1433735)) (node (lf 125908377182403) (lf 999906881764573252) (lf 125908377182403) (lf 125908377182403)) (lf 2007229) (lf 837755299040804892)) (node (node (lf 18143888236557) (lf 1130534362850115672) (lf 18143888236557) (lf 18143888236557)) (lf 9003002017000365523092) (lf 3440961) (lf 1035922479141011500)) (node (node (lf 57727112241189) (lf 7453376393276635529224) (lf 57727112241189) (lf 57727112241189)) (lf 1585320401457315872) (lf 3383707) (lf 1026922976736215098))) (node (node (node (lf 10000343173) (lf 1130514567077117972) (lf 10000343173) (lf 10000343173)) (node (lf 16711688377) (lf 765696601867157530) (lf 16711688377) (lf 16711688377)) (lf 2056419) (lf 12885426200)) (node (node (lf 14161191059) (lf 1130496976098770982) (lf 14161191059) (lf 14161191059)) (node (lf 1777863) (lf 972888577166475338) (lf 1777863) (lf 1777863)) (lf 3252619) (lf 94565113888808)) (node (node (lf 2080595991) (lf 666607518621007880) (lf 2080595991) (lf 2080595991)) (lf 66526426865689) (lf 3424597) (lf 116561118134336)) (node (node (lf 6862972516324592599178) (lf 7453151215494289850380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 130307497435301) (lf 94560953106439) (lf 119853881704534))) (node (node (node (lf 1630343) (lf 1130512368188047382) (lf 1630343) (lf 1630343)) (node (lf 1581215) (lf 107759119400992) (lf 1581215) (lf 1581215)) (lf 8523800679) (lf 1117009263874179096)) (node (node (lf 84023517438318590189256710) (lf 1103489672657010736) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 6241738821) (lf 3293455) (lf 105559559241768)) (node (node (lf 1335331) (lf 8191047997842755108872) (lf 1335331) (lf 1335331)) (lf 9224362949183415074970) (lf 3391845) (lf 139652204838996)) (node (node (lf 97318390243469) (lf 972854491231813644) (lf 97318390243469) (lf 97318390243469)) (lf 1071983720075411622) (lf 1106006) (lf 9372063002007264231514)))) (node (node (node (node (lf 286739) (lf 138001058430984) (lf 286739) (lf 286739)) (node (lf 16040452267) (lf 765693303332274196) (lf 16040452267) (lf 16040452267)) (lf 1941733) (lf 9060565078)) (node (node (lf 85771370446980) (lf 1130525562596212762) (lf 85771370446980) (lf 85771370446980)) (node (lf 6644392003) (lf 8191327237512327004198) (lf 6644392003) (lf 6644392003)) (lf 1007707) (lf 8043555121041219354652)) (node (node (lf 85232590831888008332066826) (lf 134703328591940) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 14698569875) (lf 3195179) (lf 125355869110316)) (node (node (lf 1026915284114751620) (lf 7453250292487068925960) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 69825498701911) (lf 3506553) (lf 15301689444))) (node (node (node (lf 1335443) (lf 1130525561656688652) (lf 1335443) (lf 1335443)) (node (lf 1532083) (lf 972858890352525332) (lf 1532083) (lf 1532083)) (lf 15973843120) (lf 85767678558232)) (node (node (lf 2214731789) (lf 16845176864) (lf 2214731789) (lf 2214731789)) (node (lf 125908377182341) (lf 108864000032838) (lf 125908377182341) (lf 125908377182341)) (lf 1126034063100707004) (lf 1144000075715493916)) (node (node (lf 10478164982626875818004) (lf 1130534363252768862) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 48934106488855) (lf 3162439) (lf 94565114314796)) (node (node (lf 26940786647049) (lf 8191327221019652587528) (lf 26940786647049) (lf 26940786647049)) (lf 7181492323) (lf 3539327) (lf 1117009263874195540))) (node (node (node (lf 11074117765) (lf 137998642249748) (lf 11074117765) (lf 11074117765)) (node (lf 12550824107) (lf 972862187813208090) (lf 12550824107) (lf 12550824107)) (lf 1859763) (lf 786456)) (node (node (lf 7748434236364146507923) (lf 1130514568285077542) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1613961) (lf 1071978764487688286) (lf 1613961) (lf 1613961)) (lf 3514795) (lf 704552)) (node (node (lf 1302683) (lf 6272568599774962565128) (lf 1302683) (lf 1302683)) (lf 1794139) (lf 3359067) (lf 125357211287616)) (node (node (lf 837765199679471754) (lf 8781316788803793485836) (lf 837765199679471754) (lf 837765199679471754)) (lf 9003074083391570215076) (lf 1138728) (lf 136347495694422))) (node (node (node (lf 9740061023700435124228) (lf 1130525562327777302) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1532079) (lf 118754235842592) (lf 1532079) (lf 1532079)) (lf 16712130791) (lf 136347495612440)) (node (node (lf 86871553228934) (lf 1103500667773452336) (lf 86871553228934) (lf 86871553228934)) (lf 1495254456089526284) (lf 3227927) (lf 1117009263874179112)) (node (node (lf 11208532131) (lf 891787497707929608) (lf 11208532131) (lf 11208532131)) (lf 6241869909) (lf 3539301) (lf 15435874390)) (node (node (lf 8707709976289488486540) (lf 765688909446594572) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 66527500755045) (lf 15301959780) (lf 1144040757645852768)))) (node (node (node (node (lf 1106053) (lf 1130522262853320712) (lf 1106053) (lf 1106053)) (node (lf 1450033) (lf 909808493555613716) (lf 1450033) (lf 1450033)) (lf 69826438324327) (lf 119856096428122)) (node (node (lf 253969) (lf 137999715434528) (lf 253969) (lf 253969)) (node (lf 13624729795) (lf 792726999885283370) (lf 13624729795) (lf 13624729795)) (lf 2056379) (lf 10469687324)) (node (node (lf 120409073868947) (lf 134703462809670) (lf 120409073868947) (lf 120409073868947)) (lf 102762974726248130400518164) (lf 3391789) (lf 139649520484396)) (node (node (lf 10847144904496058220550) (lf 8191147077034557440008) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 17047478490) (lf 3375485) (lf 136354877866086))) (node (node (node (lf 1089541) (lf 1130488178797658132) (lf 1089541) (lf 1089541)) (node (lf 12550824083) (lf 999881586956828694) (lf 12550824083) (lf 12550824083)) (lf 1007715) (lf 105557411561496)) (node (node (lf 3288604689) (lf 134702523777060) (lf 3288604689) (lf 3288604689)) (node (lf 12027736546106338197510) (lf 118759604682840) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1720444884832141422) (lf 1144000075715657756)) (node (node (lf 990895282651873428) (lf 5682227753418909384712) (lf 990895282651873428) (lf 990895282651873428)) (lf 53332287348821) (lf 3342663) (lf 1116987273641803820)) (node (node (lf 1400875) (lf 666609712812425228) (lf 1400875) (lf 1400875)) (lf 15504007363) (lf 1138712) (lf 1035944469373648980))) (node (node (node (lf 13221798021) (lf 1103472078725873686) (lf 13221798021) (lf 13221798021)) (node (lf 12685107373) (lf 972862188887408666) (lf 12685107373) (lf 12685107373)) (lf 958565) (lf 16643981336)) (node (node (lf 117108525670533) (lf 1130500274902138922) (lf 117108525670533) (lf 117108525670533)) (lf 1663051) (lf 3260681) (lf 15435874344)) (node (node (lf 1826975) (lf 7453160220494521352200) (lf 1826975) (lf 1826975)) (lf 104576584816600607743361050) (lf 3244383) (lf 139650862661696)) (node (node (lf 24741897609229) (lf 7453178237092054122508) (lf 24741897609229) (lf 24741897609229)) (lf 61029942616103) (lf 981879286095626284) (lf 1144039658134208598))) (node (node (node (lf 106507) (lf 137999044313114) (lf 106507) (lf 106507)) (node (lf 2089119) (lf 7453250307880231714852) (lf 2089119) (lf 2089119)) (lf 2023655) (lf 125351037239320)) (node (node (lf 18143619768329) (lf 1130534360165761072) (lf 18143619768329) (lf 18143619768329)) (lf 7449731147) (lf 3162395) (lf 1035947767908483112)) (node (node (lf 11476983971) (lf 6493992579054663139336) (lf 11476983971) (lf 11476983971)) (lf 794717) (lf 3457387) (lf 14630518874)) (node (node (lf 3288719403) (lf 1071933684510949388) (lf 3288719403) (lf 3288719403)) (lf 61030076604459) (lf 16644104312) (lf 1144039658134257764)))) (node (node (node (node (lf 1597573) (lf 1130485979237498892) (lf 1597573) (lf 1597573)) (node (lf 35737416572945) (lf 738671709728833556) (lf 35737416572945) (lf 35737416572945)) (lf 13503516619794991923246) (lf 1117018061242564708)) (node (node (lf 81605370723245044590002182) (lf 138000520839200) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15235375299) (lf 972870984980430890) (lf 15235375299) (lf 15235375299)) (lf 2056413) (lf 126454307012636)) (node (node (lf 8043618171440365453450) (lf 138002266128458) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 119311307415701) (lf 3260721) (lf 864785692898099244)) (node (node (lf 15503581351) (lf 999900281473581064) (lf 15503581351) (lf 15503581351)) (lf 139652943790238) (lf 3473789) (lf 139654620758136))) (node (node (node (lf 4630585349) (lf 1130493676355878932) (lf 4630585349) (lf 4630585349)) (node (lf 12416508055) (lf 101165136936982) (lf 12416508055) (lf 12416508055)) (lf 2056439) (lf 864785690750451736)) (node (node (lf 1812127763) (lf 1103500666968145956) (lf 1812127763) (lf 1812127763)) (node (lf 15503777987) (lf 1071964470836527172) (lf 15503777987) (lf 15503777987)) (lf 1148555360443678942) (lf 94563771711528)) (node (node (lf 1302559) (lf 6124985639985762959368) (lf 1302559) (lf 1302559)) (lf 53332287348761) (lf 3457357) (lf 12483035194)) (node (node (lf 90067113590792198824411146) (lf 6493920523659648335884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 107598678076773038304280644) (lf 85771235803164) (lf 9371981933915436531796))) (node (node (node (lf 581639) (lf 1103478675795738646) (lf 581639) (lf 581639)) (node (lf 12684992669) (lf 96764002959392) (lf 12684992669) (lf 12684992669)) (lf 2007253) (lf 116554004594712)) (node (node (lf 954848892909928580) (lf 1130525563669954602) (lf 954848892909928580) (lf 954848892909928580)) (lf 13624688778) (lf 3162383) (lf 981886979388424232)) (node (node (lf 53330676293657) (lf 693629111553441800) (lf 53330676293657) (lf 53330676293657)) (lf 122610245001371) (lf 3440993) (lf 125358553464916)) (node (node (lf 97318390292621) (lf 765688905285763084) (lf 97318390292621) (lf 97318390292621)) (lf 127008828350631) (lf 12886007872) (lf 119853881753690))) (node (node (node (lf 1155211) (lf 1103478676064174106) (lf 1155211) (lf 1155211)) (node (lf 21475368992) (lf 792723701350400036) (lf 21475368992) (lf 21475368992)) (lf 1693419988264583256) (lf 139646433312792)) (node (node (lf 48929945329673) (lf 118759604838488) (lf 48929945329673) (lf 48929945329673)) (lf 1728595) (lf 3178785) (lf 139646433230888)) (node (node (lf 15235113123) (lf 6494001586253917896712) (lf 15235113123) (lf 15235113123)) (lf 761885) (lf 3482023) (lf 136354072559706)) (node (node (lf 7449468971) (lf 675621314945531924) (lf 7449468971) (lf 7449468971)) (lf 109412288167125515646877738) (lf 105562445103168) (lf 1130485978969063432))))) (node (node (node (node (node (lf 548869) (lf 1130494775062216712) (lf 548869) (lf 548869)) (node (lf 16040468655) (lf 7969687075554907602964) (lf 16040468655) (lf 16040468655)) (lf 893029) (lf 9328918614)) (node (node (lf 3020136461) (lf 1130512368456482842) (lf 3020136461) (lf 3020136461)) (node (lf 4765294659) (lf 972878685722574886) (lf 4765294659) (lf 4765294659)) (lf 2056315) (lf 85768349745180)) (node (node (lf 50031738740763) (lf 138004682702958) (lf 50031738740763) (lf 50031738740763)) (lf 14295916739) (lf 3260711) (lf 11543429164)) (node (node (lf 94569074278532) (lf 8781397851398063046664) (lf 94569074278532) (lf 94569074278532)) (lf 1826911) (lf 3424633) (lf 16643981408))) (node (node (node (lf 1204363) (lf 138001058463756) (lf 1204363) (lf 1204363)) (node (lf 12953460911) (lf 972878684514615316) (lf 12953460911) (lf 12953460911)) (lf 1958125) (lf 85764591550488)) (node (node (lf 1433759) (lf 134704670638112) (lf 1433759) (lf 1433759)) (node (lf 15369674949) (lf 107764488405060) (lf 15369674949) (lf 15369674949)) (lf 1941725) (lf 864776896133988380)) (node (node (lf 51129505521691) (lf 122053643272286) (lf 51129505521691) (lf 51129505521691)) (lf 9003002018649834291348) (lf 3506497) (lf 8486484153190006341676)) (node (node (lf 26940786663433) (lf 8191246156226359771144) (lf 26940786663433) (lf 26940786663433)) (lf 1585320401323098144) (lf 3408255) (lf 9371981919621785370682))) (node (node (node (lf 11074084997) (lf 1103500665894404116) (lf 11074084997) (lf 11074084997)) (node (lf 16644571321) (lf 792718200034033690) (lf 16644571321) (lf 16644571321)) (lf 2056403) (lf 14227767320)) (node (node (lf 10403111059) (lf 1130500274633703462) (lf 10403111059) (lf 10403111059)) (node (lf 1630345) (lf 999910174930747466) (lf 1630345) (lf 1630345)) (lf 3285391) (lf 1144008871808172072)) (node (node (lf 6375596059) (lf 5682272789415183171592) (lf 6375596059) (lf 6375596059)) (lf 66526963769369) (lf 3473749) (lf 12885606464)) (node (node (lf 783720904639398026) (lf 7969660049559096819724) (lf 783720904639398026) (lf 783720904639398026)) (lf 1099008066820260036) (lf 94567060045864) (lf 1144034160575987798))) (node (node (node (lf 1122313) (lf 1130514567211335702) (lf 1122313) (lf 1122313)) (node (lf 2089153) (lf 972886377069330464) (lf 2089153) (lf 2089153)) (lf 8523800663) (lf 119852807929880)) (node (node (lf 10256777031044749778950) (lf 1130512369932877872) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 7315480645) (lf 3326223) (lf 116554004594728)) (node (node (lf 2617548835) (lf 747672307484590088) (lf 2617548835) (lf 2617548835)) (lf 9224371956382669815962) (lf 3424613) (lf 14630469718)) (node (node (lf 6936768500368374268044) (lf 76972793528332) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1108012517094375590) (lf 14630871130) (lf 125351439925344)))) (node (node (node (node (lf 548883) (lf 1130512367248523272) (lf 548883) (lf 548883)) (node (lf 1433767) (lf 792714901499150356) (lf 1433767) (lf 1433767)) (lf 1941677) (lf 9329000534)) (node (node (lf 94567463469188) (lf 137999044902938) (lf 94567463469188) (lf 94567463469188)) (node (lf 13624713411) (lf 972868785957175334) (lf 13624713411) (lf 13624713411)) (lf 1007675) (lf 774704904257503260)) (node (node (lf 87421711769747) (lf 1130514570432561222) (lf 87421711769747) (lf 87421711769747)) (lf 981901281160872082) (lf 3244331) (lf 126455380754476)) (node (node (lf 125355869642884) (lf 8191120055436793167880) (lf 125355869642884) (lf 125355869642884)) (lf 69825364451415) (lf 3539321) (lf 136354743648356))) (node (node (node (lf 1597587) (lf 1130534357749841932) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 1071938082557460500) (lf 1466531) (lf 1466531)) (lf 1007735) (lf 1144000075715018776)) (node (node (lf 3288473613) (lf 138004682096672) (lf 3288473613) (lf 3288473613)) (node (lf 1026937276495052932) (lf 972888582535184458) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2089087) (lf 9371927859933582409756)) (node (node (lf 121506572181645) (lf 138004682096744) (lf 121506572181645) (lf 121506572181645)) (lf 52232641372183) (lf 3227975) (lf 1026915280154820652)) (node (node (lf 57727649128485) (lf 999873891047030792) (lf 57727649128485) (lf 57727649128485)) (lf 15504023779) (lf 85771235328024) (lf 981901273442500692))) (node (node (node (lf 13221601413) (lf 1130534358286712852) (lf 13221601413) (lf 13221601413)) (node (lf 12550824091) (lf 972878684917268506) (lf 12550824091) (lf 12550824091)) (lf 1728691) (lf 15301640216)) (node (node (lf 1220629) (lf 1130525563401519142) (lf 1220629) (lf 1220629)) (lf 14564237449) (lf 3383707) (lf 14630469672)) (node (node (lf 14966579355) (lf 6493929528659879837704) (lf 14966579355) (lf 14966579355)) (lf 52232909840411) (lf 3391835) (lf 126456722931776)) (node (node (lf 1417261) (lf 6125012663782550487052) (lf 1417261) (lf 1417261)) (lf 1099008066820014244) (lf 126450682626059) (lf 139646433230934))) (node (node (node (lf 9740061028098951421958) (lf 134700241584150) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1532063) (lf 122052770775072) (lf 1532063) (lf 1532063)) (lf 2040055) (lf 139646433148952)) (node (node (lf 18143619768341) (lf 1103503966308384816) (lf 18143619768341) (lf 18143619768341)) (lf 12249124504285399777292) (lf 3277079) (lf 6443155496)) (node (node (lf 11476967587) (lf 999873890375434248) (lf 11476967587) (lf 11476967587)) (lf 761947) (lf 3359083) (lf 868438)) (node (node (lf 8707709974640019669132) (lf 792710507210866700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 57731273498665) (lf 15435874315) (lf 139646433312864)))) (node (node (node (node (lf 1138821) (lf 1130525561388253192) (lf 1138821) (lf 1138821)) (node (lf 35737416622121) (lf 972858889278324756) (lf 35737416622121) (lf 35737416622121)) (lf 61030076833871) (lf 1117012563684425818)) (node (node (lf 385055) (lf 137999849668640) (lf 385055) (lf 385055)) (node (lf 14161600707) (lf 909828291207708714) (lf 14161600707) (lf 14161600707)) (lf 1007725) (lf 119857237147676)) (node (node (lf 6862900449933387776138) (lf 1130534361642156102) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 119311307530437) (lf 3522861) (lf 837764095804915756)) (node (node (lf 10847144907794660253702) (lf 792708308187611144) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 14967062686) (lf 3391869) (lf 139653412798566))) (node (node (node (lf 872488965) (lf 81372115107860) (lf 872488965) (lf 872488965)) (node (lf 1515699) (lf 82470351667222) (lf 1515699) (lf 1515699)) (lf 111830139851395718072385586) (lf 6442778648)) (node (node (lf 1204243) (lf 138001058660388) (lf 1204243) (lf 1204243)) (node (lf 12027736550504384708614) (lf 1071975470918910040) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1720444884832141406) (lf 11543085096)) (node (node (lf 990895282651873420) (lf 630578716770140168) (lf 990895282651873420) (lf 990895282651873420)) (lf 66526426882133) (lf 3195211) (lf 1144008871808679980)) (node (node (lf 58827831877675) (lf 6051198665889813790732) (lf 58827831877675) (lf 58827831877675)) (lf 15504007331) (lf 9328836632) (lf 1117009263874277460))) (node (node (node (lf 73735) (lf 1130493676490096662) (lf 73735) (lf 73735)) (node (lf 12685107357) (lf 792724797103849504) (lf 12685107357) (lf 12685107357)) (lf 958549) (lf 17046683672)) (node (node (lf 85771907383428) (lf 138001058709546) (lf 85771907383428) (lf 85771907383428)) (lf 7181393995) (lf 3293449) (lf 868392)) (node (node (lf 35736342732825) (lf 8191029983444245594120) (lf 35736342732825) (lf 35736342732825)) (lf 122610379350227) (lf 3318163) (lf 14227783764)) (node (node (lf 26941055082509) (lf 7969687071156861091852) (lf 26941055082509) (lf 26941055082509)) (lf 57731273252903) (lf 1026915282369413164) (lf 1144040757645852758))) (node (node (node (lf 221195) (lf 1130493676758532122) (lf 221195) (lf 221195)) (node (lf 1144019870952046750) (lf 765702103586127908) (lf 1144019870952046750) (lf 1144019870952046750)) (lf 2039929) (lf 136347495694360)) (node (node (lf 48930482233367) (lf 138001998348358) (lf 48930482233367) (lf 48930482233367)) (lf 6375989319) (lf 3195163) (lf 119853881704488)) (node (node (lf 12013854883) (lf 7305649318299359805448) (lf 12013854883) (lf 12013854883)) (lf 6510321693) (lf 3285391) (lf 125358956118106)) (node (node (lf 3288719399) (lf 6124994653782087483412) (lf 3288719399) (lf 3288719399)) (lf 109412288176133265261609034) (lf 16644137080) (lf 9372063008604333998182)))) (node (node (node (node (lf 1138823) (lf 137998104789004) (lf 1138823) (lf 1138823)) (node (lf 91880723694654925561987088) (lf 6494001592850987663380) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 17114718439) (lf 1117019160754192486)) (node (node (lf 1302667) (lf 16845832224) (lf 1302667) (lf 1302667)) (node (lf 1613893) (lf 972878686393663536) (lf 1613893) (lf 1613893)) (lf 2056381) (lf 10469851164)) (node (node (lf 8043618172539877081226) (lf 1130534361910591562) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 9003002018649834406084) (lf 3309873) (lf 9371810775139363586092)) (node (node (lf 1035923583015338118) (lf 101164197412872) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 53332690018337) (lf 3506557) (lf 8486484160886587736122))) (node (node (node (lf 1409392645) (lf 1130494775867523092) (lf 1409392645) (lf 1409392645)) (node (lf 1466535) (lf 8191327228716233981974) (lf 1466535) (lf 1466535)) (lf 2023651) (lf 981879282806915096)) (node (node (lf 10134659219) (lf 1130525563267301412) (lf 10134659219) (lf 10134659219)) (node (lf 126457193447558) (lf 972886378143219782) (lf 126457193447558) (lf 126457193447558)) (lf 3187075) (lf 981879282806915112)) (node (node (lf 2214846491) (lf 6493920521460625080328) (lf 2214846491) (lf 2214846491)) (lf 66526426882073) (lf 3490125) (lf 125356808634426)) (node (node (lf 90068884478223274941366282) (lf 828743704692031500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 107598678076773038304280612) (lf 981870490002604060) (lf 1144030862041235540))) (node (node (node (lf 1122439) (lf 1130500273559961622) (lf 1122439) (lf 1122439)) (node (lf 1581243) (lf 118759604551712) (lf 1581243) (lf 1581243)) (lf 8523817079) (lf 116554675683352)) (node (node (lf 116558702747780) (lf 138000118644778) (lf 116558702747780) (lf 116558702747780)) (lf 14631395466) (lf 3211535) (lf 1035930175722176552)) (node (node (lf 87045020344130017658339344) (lf 6125012661583527231496) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9224371956933029675210) (lf 3490145) (lf 126458065109076)) (node (node (lf 103915460059301) (lf 792710503452639244) (lf 103915460059301) (lf 103915460059301)) (lf 131407143297191) (lf 12886040640) (lf 1144034160576036954))) (node (node (node (lf 1269899) (lf 1130500273828397082) (lf 1269899) (lf 1269899)) (node (lf 175926222913568) (lf 101166076461092) (lf 175926222913568) (lf 175926222913568)) (lf 1693419988130267224) (lf 1144050653250650136)) (node (node (lf 48930482233353) (lf 138003206307928) (lf 48930482233353) (lf 48930482233353)) (lf 5839167571) (lf 3244321) (lf 139646433312808)) (node (node (lf 1351717) (lf 828753600028393480) (lf 1351717) (lf 1351717)) (lf 14832853205) (lf 3359091) (lf 139652607492186)) (node (node (lf 7449468967) (lf 6125012668180596998164) (lf 7449468967) (lf 7449468967)) (lf 1941613) (lf 116557561380948) (lf 1130488177992351752))))))
set_option maxRecDepth 524288 in
private def p18698 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27228ec1fd044113d611c88d6898707f403c849305ea0fd439481bf0a1a130c26f809d016a21d41a788aa898f238c0d6880c831f125424881b70dc6105436f4075892a05d40e640419626007e03a88c30082234c00f81a309e9007e0c7801e82c309e40b0401f91a6010403e84950922131c47a82050a3a007c13b8281037602a200fc01f0082077447081fb00f2016c0aa892d162e1ae604e84e10d1b13142828b248a3b010445780b109eb206c275c04315cd131e03a88c311a6059c020807d003e127c24d8495042a07a410581cd005a14044488077098e0b8405a88ae898f1254105804100fa07340118b170152055449642e183ee016c04e84e1098a14140c840758082007c0f081e5009a238447a807903ea01d4051813d02aa05444968873115e2c5c02c80b5013a138426285051626234c59281a70d7901d602080750242087e026808d80fa02320dcc2e10a0505e60a280e280eb22bc03a80a502f206e440d417980ea083c4698041003e079447a81a703c223840b581f50d1a05e20dcc51d0081058610f8af10321042e2c8850280eb010400f81e511ea0784470804d093e125424882770506131c573881a8083010404f84f4808320bc00f88af015a01d424f849d0936010447081ef09ea05540a8814d125a21cc4488137024a042c07a80ef0d71042e05e8059162e2ca424886bf013a038c27484eb097e130c27e84f702c20434085838b03721ad227ac01f120e081424a849109e91ae6427881b00a22b9a27ac6b904ed0106417801f120e22bc0568b29040a01d40e78495092612440ed81cd118600b401880410a022244092808909b612fc27a8b1b04ee05540a882e3125a21cc48f80bd069e043258dc01f0d72241e24f849b092a07b40f8808104161c8e0b781cc8a5b164429646c58b26137a00fc01f120d1afe05e80590d89046e24a849300fe046a0ddc449087a01840318242803f17244708495092206ec00f802100be028c0528925103609dc4488281115e2c6c26388f483771afc0dd88f5050208aa0ddc5c911c206ec0e888c303a620bc026807d0d7e22bc28e881b098e048404544c780ae02d459481f500f2131c0aa8151029a24b44398891162e03d4363c0bd013a1b1626e84df09c212fc26184c509fa13dc2768161021a0e2407244c783ea12542488277047608e413c887311a603d4263451d809a01c2280c14d1249131e0d380b51652057c28084c70a3a088a35fc5c911c206ec10288f503a2230c0e9882f041e234c0b581f3014e08ec35f88728d1b016c0c88503097e13440598b290d1a03d400180688d7f01340c3802d124a22440a280bd115e1a3435ec07110351a3602d80f5034e038c0c884ef0aee141a2eac0e300d212e627482e18b2213420ddc4b9120e0a0447a81bb05c2062446181a10472234a25cc4b9092a12443468276897312e42ea468d83760b84107820511a623d40d081891185175624985d502aa05440a6892d10e61a3448f8af5122e0cbc39146b98502241a2e4c4950b8f020459545c58992142225cc493013e05540a6892d11220d3c59841bb8926124436386bf0376055435e892c83771b1424a86b90b962cb447081b903760b843868401075617142e385c909261afc24886c7031e2c8413b820f040a234c47a81910a0a131427084b9013a02bc059882f10362cd602180708973121c58b82d909720fdc599c5a70ae316642b84b21920e09e436284950d72172c59688e1037217142e484930d7e063c14088af11ea02d459082d916630b7c48f4b2f8a12027426484e4964712542498b22965b1254595c20b0391063e59488ae8313062400d818e965304f424a8493027e05044488873164f01fc5914b2582d606420bcc17910e52c8e063811e9643087c58fc09d0a322c762c884dc8d1b22444578b1b093e1274249834f0d1a04dc09a804b011d2c6e0908123024a213c4178b198096022a58bc49305ee0bcc48b8af5123d2c56102842c925f1b1c35f86bd871e1af2395c28304ed1c9656a847885c30b8424d844508720b2c1e342e18e4a0b822cac01d0062061a267c5a3099e12062ca849885c3126c2498445087a10e41e3848105461cd439585d905c20b5c48f472582f21c92492c495092601fc08f472596262494222843d10e624bc1f1849309221c94195892d02aa0e72392c72507e21af256bc45f15ad2c4e11c890682f308ec483417782ee05e42284b1188b20d242404b0f88be2c0a265c5870996149413d4b0d874613362af84cd0a4e09f2583cb0707452c2e0b980329613057413e4b078a8616642ad4b0582b609f2581c489096d11f6229847c8a8b16242a24b018a8215362d2854c95ff11642404227844e02a257ec25b09592bee1d08af98b0e16242ae4af788b60f1c253831e83bf2bbc040816f0416071a0e2c16f03be071257ac083052a0b8a579c22115e3140c2c8851884a7125412a825295df12541294aed8a622bae2bb84ee95d312642b385890b3505ce0b8817308a11216236848495cf017c0384ae5893209ec2cb85990a452b8e1b7848d05ae100c1a88ae18932153456fc5a50b292b76229847b077e2b6e2c285658b32159256cc48d06de0b5c1aa4ad788f612d456ac58315a716942d14ad188a6118c19f847c86130c1c1848032959f0dac246838906060d4223cc45308f1) (ReplayFast.packedGroup 6 0x24b2009c013013a1b142604b1980c2054407648b3892a22cc46a872381021c8a40fc16f103d22be030815301d921ae27382b90a6b148429a41dd80fa12540ee81c89073020436b481f892a02040ed81ca900f207c4034835817a038a419c491092a05343ffc20504ed1f2e22987ca8e37086413f46d7892a21aa35ec42b115d168e02b80b10282057c0718b1d09fd10e649280c100ea168c41980fb10a5023e047865300ea10e407d80f50d7910e603a885301e210e441c408f8dae023c43f871b0ffe069c440823910f11c6e38d8b691069023e38d883516d21ffc047885110ea03d4329408f8e3620d405f86d7093e127458c8879034621dc02880d7026e01f40474b1f8356223a58cc23d110124be43b81e583ca08aa465c07d03ca2d42454c5870a491c6e329871b110121ae0ba82090399023e0f2808e907f11ec41ec4990b0a16642cb481f903e214c07f87fc903f03e407b8800900f21ac45480f51029024e05180928f97117c23d471f873e0cac3e544c5898a231a2a7c5990a9d1c6e43a80ef0476214238cc4130859161e2c485868d7f139404e46bd90a210e441946bb80ea22022a5c54b0ac216aa2a1c5990a851a061408880896f119c1c684b68c7f0fb456e4075829601d22d1c0f501e220e21c8c5a50b462c3a021c0430d6d087643d83f51111010e10a821d00e2010c46481a91209041e08383911119087624a82130922087413b8043093e0854141421d8426010c2e48215093e124c248813d029a05440aa842510360a0c59683df0c7e23dc480892f05ee085c10e886111020cbc05e8b608c7f124c248871f0e361c641c789008c6307d40fb88c48a03016446e88d90d7a052435f404380861adc280863104722da440381b311a118ee17b82f3119518c611d8239093e127409a8859112e21e441f80ef024618a2280c501005a006411c8ae7100e061c0d688b0887303042804049813e2c62021cb59163e085424f849d0872111c5738019008601140238049103e140411d8137064a02d4318863f034218ea31fc83d01de215a31dc5c916ea1a0435d80d1108118c631881a1092a18ec249863f008e2d1443b81050c512d6611d85c9163e2d645bb8b7116e92dde404889910b6069c07a863096eb084c0fb805b092210941e88af316712dce452814110cd2dc60d381a910312d565aa8851027e214a5b7c13d113204fc0a0887b00ea216a5b6c3eb15ea2d1a58fc215163d2dae24988db15ea236235cc05b03f21ae2170c081041612540e6816505c12d9e0b583d9033122562c08504903f127c24e80190086011c0228501120e207c09b8895107221d409481d703421a0259ac58109a5203e249881115ea203a01cc05b034e00e2262c23b00e22c8c59a8859098a050444b4b23892a01cc03b807910f223140a68b22966b02cc403805f16691316038885900b201045b181f9013a138426284ed112e2d9c07a80ef100e20fc5b4c04515cd2d9e5af8b6580b2038a5b1c49305ea0be4465c8cd15ea232a5b0c059013a2c840744b35816602bc4038b3510412d7e05b80bd0a0221e25aec49316b7020c16f4b59816a02cc4004b5780fa023a5aac141028a21d258fc49b085900e601c806895bf2c7c110457f892621e444483d915ea221a21bc43709322b7c2bf4b53899e12da5a8c04d01152d3603d8b4d00b6054459488dd169f051c5a5cb4b01392d3605982c710112d2e27084c50a0a065a5a4c05b16712d1e4668811167202cc5794b45893e127402180450271132617a82f9121d12fe2818509097e13242688533105d2d0e270809c9683027426e84e1097e1314268852f105f20bc0364b3f8b0214ba59ec5090aae14ca59dc16503992ce60b58192966f01f4598c49305bd2cb6224843d04852cae144832f05752ca6249849107392c8e492820b005a073258dc20b0399238e24982f505f2210e4758af511cd01d603f8b2280e301d448385c9047201c446b46bd816e02f4280887a80e3010411c820f00c6127c24a849100f21cac1418277048204f40aa814d10c2227c35e8b1b01de01c40228842800701a400180e28e5708e44714093808a01c203ac2390126083c020872b027a05540a8814d00e92c762c084ec80eb01f403a88e3163a013403180708d7b07e4430889f1102016405e80b501c61af4590c4ed0b02138258ec81b10c22c6e406805903f202cc44f88810d7a03d405e84e315d6038a589cb1310191cae107849f092a12443954b1383662412427c84f111a0524428484f828a051c436482f800e0ad240dc07700f221ea405c16d009a061a049c20f093e1254248809304ee201611c82828dbf1054387451d90f6051442d44c78b2213a2049c49f0936083c03e807503d2018c020813d02aa05440a684f500f207f428e809304722cd426342bd857a0f8228ec0631166215c43b8895117e02d417d851d0d8e03bc07a883d100a012c038451d80fa0484091808b009620f2049c041041e01f403a84f503fa01e40a88155027a127c24d81e90126227442f88f105f614744058043011d1b1e02c86c68a3b016401d80b101ea130e034809d163a1342049c041041e01f403a84f502d205340a88155027a127c24d81e903a208e428e807d0926024c05a84c305be229235fc32f01d114760fe80790a3a146425f84dd0d7b2184480805905f6)) (q (ReplayFast.packedGroup 6 0x10de215804287bf08e444f42df84722402146c23910c1010e001814d027a029c02b8491008621fc0a8815500e2227442f88f1084a0a2c07a80bd07a2239c17b832f01ca2bb415c428b89222d4210bc1b3042d09265ae890e842f015c5a04043842e000c0538491084a0f7c1e88043029a20e440d813d00ae055444c88a1115607d40a882f710a60274197886a842f01c400141e595ea246a0f0c0f50b45010e24d80430859065607a883482c7132448b82f1123d010e0ca814d000620e440d813d00ae010c0e781e103ea07440e981e502aa058c416806f166e134448d859116b2137404e41e5800607940a9823d1201079607a881d1016215a037c05700dd0786001819510720782021c003032a20e402181e182aa2372021c49b0006127c41c804303da2cdc0ca81f502aa000c0538491084a0f7c0a68839103604f402b81631226246c1788ade832b000c053809f0926124458b849b085a000c11c800302a2058c41c819503ea235a0cac14d000620e440d813d00ae027426e84e10b221604268852f09da175407a88351101058e001806704722c4a001c1510005038640d887b02d6049a044c4d100d9000e0aa8003029a04f4053809f00ae1254428885910da01dc04486c501c2216c0e6803102de215c0d1816310e607fc0ca8127016602ac58e885e832b028c1e883d9057e21920b1c003029a21440aa886d013e125405380e110b6073442c816f10ae068c362808900ee04f402b8491084a0f440ca812703ee058a093cb2f03250386001815510da1b1442c8089029a214403b813d014e015c24881fb024e21cc21283d101c2064c284855709ca02740cac0b302c710ac42f4127800621640fd815510da1b14044814d10a201dc3fd813d00ae124c2438491092a2cc4433834f07ea1f8c3d084b10492214c058809d09be164c27b850d0a6e06fc16d840b001e0a2c1468437024e0432070c1ab10e10226053809f092a05940b581cd10b5003657882228007000c0a6815510ea00340018089035622b2044c00311560034001808903ee07fc35e889c8113015c05e80e1027a019c26b85090aae13c441a80e9100e0cbc16288a0801b225c001c089001a000c0aa88cf0c762d7c591814d10f203d4058813d014e015c41a85a309de04942bb882109c6077404e88c503fa10ac469408982aa003400188cf16be03d4058813d00ae231c46881b300de134426985910b0213a427f80e50112058a045c1ab11e50226249849107120e3437c4003829a04f4288808910fe22041408002811304f428880f50162015c03b80bd106a168c27484ef024204942c88577000613442718507011613e414080888117015c0d1803b00d1022641388cb116d00d659a851a801b09e407a80b1029a04f402b82df000621e403b883509d213bc2c8857709b61344271800d013a00d4458803b00d206c446840358162027c02b808900d200d401b88211196022c46381e10c6102260a6887900ee09e405880a7042e231c465822b1042073c01b8088801b18ec5b4400381ea02c40a6813d0a22079443f800310ee207c43d81fb163e0032001c0f50162053409e80a700ae12440d18167001a000c0ff8557112214240ca41e5827a14440f280f50162015c03b883509d213bc2c8857709a2138c28384c1104a13e401b81a300d1144607a80b1034e07dc00644c180ae03d409e883509de15dc28384e90b22134405880a709221304460800d00d207fc002803b0a2206560ca83d1084923060d181ab1659022609280888a23238440f88c28983015c07a813d106a13bc2bb851100ee02c4053816b03f608ac0e781bf02aa13020f2c0f5016204f40538057125e01dc41a84e909de16442bb84d109c6141c5ba81a7034606ac27c81e5118113e609e80a7092222cc0b581fb013a066447183d1084a23d216fc279029a127c24e813716e224bc03b849f093a053409b805701ea04f4497883509d2164426884ef0aee141c5ba81a3034e13b42c084f9017a048416f810d069e2ddc0aa88f096ef029c0f28155117d2dd607a80b1027a029c02b8491001a01a40fb81fb03fe001401d88b3032a07741e8842511c124be07a80b1029a04f4053892f001a07dc0fd887f03ba21ea497c14d014e069c0d1892e85bf03d40a6813d00ae124c24882df0aee13bc41a80e711122bd41ca8887065e223216fc0f50162135416f8b76925f24bc43f42df8a0e127c24e814d026e027c24982df0076001405388bb16f2069c5ba4b7981ea02c409e80a700ae1244006819503fe0f44212801e96ef127c24e814d026e029c02b8069034e068c59888bb16eb07944754b31813e2cc25b8c14d024203d409e809f00ae124c43c8077017a20d4276858109f204345b882df11992dc61a78b6982aa233a5acc0a709220bc417a8913125a2d461ef84249677015c01e806a8c77124c31d4b1785e60bec17b8b17084a0f7c16f890e9173027c02b849311762bd417188b9050a0cbc159482f87a2067a2eac0a700ae124421283df07a220bc43244d7814e027c24a8b2503222cec44c400d80ae000c2ab85090322003400285d48007015c26b84f100052d1617d8b16965b230440f88de8a33027426e85910a32088a58ec1dd10391b1624982f305ee219c57a8864898307ec0b580790922138c283809d03320f4420b8425162e) (ReplayFast.packedGroup 6 0x42421581628207010c1118043040620e4031821501120404001849f093a124c2488495020609dc13c8241000e01040dd8109015201f430a813707ea16fc4528125105106ee001889910b603d405e80a90b4601f409288228207010c41c80890006124c248842b008206ec20d839d020506ee02180030406090441c808900ee015c42d810903fa219c04e81bb05be137a20dc0770926124405e832f0f8a1f1c20d8b6083770a24260410382062372021c495040a000c2488277050206ec04484930086042421580a9119a0104040861507ea2312021c0890856010424a82050006124413b82810376124c02188f715ea23e405480810c2a0fd446b4043892a0814001849104ee0a040dd80890926111421e82b1008601041f583d90c2602a221bc0030922081424a82770502227a1efc1fb16490b7e2c9853685b3020410080a8851b015c04e84dd0b2213440368005024d0a1604e8b2101c90226044824989261244001839c844704041208b54842f081408441f98926077604182e2838707e40ff88c68323018c10180a88087111421e8491040e010a083c20d004502265ae8088820724b40ee81fd05f201dc02b816b03860f6409381a711e102260448103016222aa081c103011224b448d82f5032223741fa810703bb0b7c467410782060224496819111ba01dc0808491092a070c47881a70dfe1ae408386e08387000c2488495040a088c13b419180ee015c24a80810dae082c46781cd03fe05940b788bf03460644284855709ca0a1404e4195898a2322084c08309260422044cb5d0111042612482e281130d3c0818b45028e01dc48f80890212236c1078205032a070a084c20b0113040c1a7891f0112236c0fe8b45028e01dc02b8109013a065605888a48213040c1a7891f0112236c0fe81470006015c248849509c21604276850504ee04240ca88cc8113040c1a7891f168a051c03b8089016602ac47581dd1051070e46688eb037b069c35c4195848206f40ca88a48113015c24a80810dae0734466816f03fe22ec04e81a3007613742c880888213015c59281a711f20a04475410389262d6c10981091236040c03b8003085623c4011892b11ba0a140fa81b30166124421283d100ae085c489828b119e05ac59c81270a0a0b642c0850f0385085e05982f1042d0a1609f88aa801b069c0068b2484470a044804109842604220f2c0b305ee0f5c10b4109869e051c03b800300ae124424a842508560f440118b5d11b623ac48e8277016607d40d982790446146c28f85810aae14142728b39013a233417b828b121d008e24a8081039a008c04080a882070414084810303ca084c43680030922125413b827903c222aa124c025015107962498b5b069e040c08481050006124424a81bd042609dc13c81e11149040e081823b1201040e1a7849316b608ec47c4049892a020410681cd0062124c171404387ce1092003c28b0856239a001c00701620f7c00140078006053405384930206001c4438af505161322003c155000620e40038437008207f427a4007886e000c021810303ca08e40a88041050a092444f849315ea05340018839103604f402b809d09be164c29b84dd0b221344024886101ea001c26088f8800f015c003806a850b040c47b4249800620e446b41c189ce02720dec86d069e219a024c155009104365b582f511c101260818043029a000c41c881b027a015c08681e502a210dc02081fd013a13842c084ed009221b40ca88aa809301240018839020604340a68151086e01040fe804303ca206c09e8493069e070457a88a5037a219a0e0c103029a000c41c881b027a228443281bd81ea1b1a024c14d000620e440d80430206079409e8057021a10dc02081fd013a137c2c9850d0926048408280490382244a024c1050242053400188391036010c08181e5027a015c0868151086e01040fe809d09c2160429784df0b261434249834f04922bd44528867024604944228829119601240e781bc84930d3c12441e5892610ac5a2891316b207920e0c8ab15ea048c092891b109220b41fa8049039e0702086cb6b069e2372081c14d000620e440d813d00ae10dc2438103112221ec26b81fd0139040e2498103092a04343d084910f4610dc1588445087a010420a83e10f3d04360aa8151090e10dc0a680031072206c09e8057008212c404e81fd050a02f442d4103820605442438437029a000c41c881b027a015c269810d013a0554249849109c60102086c151029a000c41c881b027a137c2c984f7021a02f414644d382a2121c21b814d000620e440d813d00ae042426d809d02aa0a160018839027a027c02b8493008207f444c885b11ba0cbc1a784d311b613bc1718577050a14c415944db82aa12c6270858109da000c09e80570472227c0ca8151090e000c05380a3013e124c436834f0962219a081c1050206055421b804102a2000c41c84930922136c271c1fd10b6237419787c508361f1a26dc151000608e4243814d1072206c09e8057013a13842c084ed113e2184269832f120106f60a680031072206c0de81c102d2230c45f83f51171135e24384370006029c051809f09261324258c4b105c5134e02b80f501c913260018839029a0876047821d112113061fa82da896313842c0852f050a00c402b882f0569121e21b82f90081))) (q (q (ReplayFast.packedGroup 6 0x3a602c80e881cb016407240e780b2039a18ac45706290c4e22b831285b701ec16d441788a611ea1f5c48909650d56246835486a712341a943df88a611fa188c45706210f3e24484b4877b11541de43bf88aa0efa1e6c5890acd0b762cc82dc8797166428a43c98b3213ea1e3c52b0a510d9e295851686cb15842af43638ac2154a1b0c5610a910d7e2b0853e864f15f42ba43258afa14f2191c57d0ad10c862d2856e863f14842bd42e38aae15e2170c5a109310b7e2cf849885bb165c24c42bf8b3a1262145c59b093109e602d83de82f302f402c81788493122425b422388da2c4210ec4590909071604081c4812301f4048421788b60f220fcc08305b9067e031819e839b02040e641c78102071a0e4c0810391072e04081ca83c3124425e41c388ba0c820dec49306c106ee2498362832b124c1b2418f89260d7a076c06101d9058e22d83c682c3116c1e7415f88b60f2a099c45b079904c622e8326823f1174191411d88ba0c7a08dc45d0649046622c8482822f01fc08c410d80fe045a084c07f0239041e24983668007000c407410388da2bfa071c003102d038600188148137000c40840978006202204ac0031001023e00187fc8117000c40c4089826612ac098407580ea049409189c480eb278c0948a1480e3019415f40678a4214e2024c07f029e02a2021c003101900e610684248047011c57340078152009c0764003800e008c001400780ce000e0018493092a010c04180710086020c0038493092a00e443d820b039a00c417140398092001c43f8879034e124c0218af505aa023c222843d007201041f5857f031e1b0c59b8906807300e404a80970329010e0018493092a010c03f811f005a2c6c02180750112010401c8007011e2dbc1fa8b728113000c2498491092a084c13b8279073a124c24a807f0006047c05b811b024201d401c808903c20524455408990a6050c4364043809200e404a8097000e000c02b8491092a21e443f81a7008602042e4820b039a073c13b816502c1010e0038039012a025c0018491092a0224084887a807300e40458043004600e404580670085022e00182170115010e01c80830006124c24a804300e3047c01782e2808700e4024849315ea001c02b8445087a21e4443887f034e07dc021804107d60be41ec80e10b9e0b8201cc03900e2008e001820f004501c601c80678472001c4404039889210f401c806700ea022c41982810485019e058800710e900e60018493089210f42488495007207cc13b827900ce01fc03a811b023e090c090802d016e0a040e6810300e1019e24a8003092207cc13b800710f207dc340887e8073000c2498495020e01fc08f802d163600e40248007011e015c0338491092a038c020809b05f20bd45b1841708322dac0d386e3036e2d1a071c493092a041c03f8003023e008404ec213015100e608380e3041600e403c807b11b500e6003808f0092041c071820b0426026c0208057013a13742c884d100720fd40de88cc81c7124c24a807f0006047c05b802d0236048403a8057092209dc0e68279087201c403c809d09ba13842c8858109fa13b40af80e310a5041e024800710fe222443c810705e609244464107834e001c444807b00ae027417084e10d1a21ea024c0070006112421e8491092a081413b82810d76090a021c49315ea001c0018057009207e4017828f124a221443f888710f221ec01e80b3034e01b426885910a06010c59c409b91d623541fa88f4811702c4059889c8073124c24a807f0006047c060807511aa210442d88c501e200e2011c493092a008a044c007043901c642d81e11131010e1eb888e804701fc08f801f804202a2006c52d09a1001e00380b10166227400380b1086d001e04480030086001c04d800d008201c400f82f916c6008c08681a70385003600380430006127c2488495042609dc13c808b16ba201404d8249020e003431d88ce820f23ac17988f08117000c0838b5d11b60bcc12488dc803f238c47a400780860224003808b008201c400f81bb02c6070e02b80670926111421e8491092a1b7437c86f7082a06dc1fa8b6d0de906ee021808b00e2007c0208007011201dc080800300ae124c222843d0922008c46281a70df21bdc20a86f507d60ac45b58b4d0a3a2d2a045c0430006127c2488495042609dc40284910426000c24a8007011607d40dd827704f201dc02b824911a2233c0d981470a3106ee003808b03ea06560018491092a0426109827704f2003602b800c8117000c109805716ba008c045828b04822ca408488d88117001c00182130046237c0d98491084a0f445ae88db00ee040402b8445087a231412483e70c622d2c5a6884e800f010c04480030926001c47a8071118e06ec0ca802311aa0fd404586f68047082c01141bb80e2231c47a849f0926111421e849b092a0ac41ec83eb0fc21e7c37a81a3037606d41fa81b711d61c9c59b81ec8377235410588b2800f010c03b800300ae124410988f30046109446a83d10376001c4638249035607ec5a788f08377084c2488425088a10f4158872b07cd0656249884282c7069c0ca41098562237446d885b0512140419784f30a6a0aca00fc1c3003d040e31881fb118d010e04480030926124410a804300c6080c0818109000e0104054861908321852084c2030562) (ReplayFast.packedGroup 6 0x72a42fc01d03f1216e1ec800c90b312a42538857822606f42278aee90a7044c420452987de0604204852890a300b400c818a889311d4121844d07cd0ade14382b6801b0034224419982d60662427c05101b921265588abb07ea2a6a413c2a1078115f6413857d149921163d1899a88d311a423184670fed210e23a83af07c1210618281bc906b11441488833876e00ca392c45f0e4a0faa417c40f04551ede19c833d067e1eda414c40707791ae623083a90d72105a2e4c3d90b910db61b683010621154e1b68301105106861f58ad508f9059e0b381a08997132c1ef424b8aa60e9a0e2c24b038920b60c381329053150c18848278256048c4eb482586ca149a411c14910430cbc072481f8896046a40ec40d0c61206e231847c903305ac09346dd83f62d220d0c1a10db9205e1d58401077d1e7e1d7821687d31e7c4c243e587d210fc1f24815902a292409489e0902b04ac09189d29023116c28c480f88be0faa370c4710dc12036406893702522572406c12b024624d2006c011000a0032405c40d02c50a0e12c82290505202623782450231201e0778970900b1044256480185fe0c4201ac03504411ff653580f500c62a342d881ab15951fee032806100be26b44ab832d134d005600a87e188de2bfa3e3c99b01ee25423e2c0ef12a11e8e3d180f501f627e23d1ca1101e228c2371c0f514c100562d986e301460d241cd87c501460e6c010801501b6018402f87a312ae03bc4a147a380c21e8c07d89fa8f8b018402f896f146a1e8e010801501e203d406d8a188ab315645488a8b07a62a4a2acc55915820f54561455987ae0f64566452b8a5615622d6c3c70b591e7e0d089968e570f5c49e46e38c260ccc1a486e28e4f259c0d489688dff06ac0d98a568df329644b781ab14dd1b8e12286e30bba17842f4837316191bde1c084ac8dc71b8c2f446f5944a24fc0d58a1e8dc717740ae85b28dc30194031841f07d1138625284e08dbb07dc09344498892064a36bc14b01d91b1e1c0813a8b9307fc0c9451394ba069c52d419983f6066210dc07b07ea05ac10d81930b92142a10dc21b037f06fc28985c9863e107210dc21b0b921072362c15d09db13b41ef46c388a21afe14e81f88d7b0afc19383f68aa30c9c2a8400780c2001a35dc063033e00a405446b98b0a15941de468d88d62bfa340c41f08e2078231dc3ab077911e622f847881bf0dcc06f44c58952129c09b84c5026918c61d781628c330dac1c583508c2b0a8c15580328123013c04841b98372015a26bc07d00fe135a309c46b0231004e14480128bdb154c1d1413981b604e22eac07d002e0204014818b03dd173e03e808103da079c20885808b27096403e80810452164a2e4c2e30d7d106e229841a8b7f17340c085ec8b1302042c485bf024a04a450645bf8b1201f404089bb024627722d2c2d707ed168e16b83508b33020c03f837f0b3116862dc85b501a2178a2cfc2ff06720c4a2cec3750515166e16b83fc89b701f4013801700fe136c0444599860a06522cbc0170052061a270c4e103dd164e20781ec8b230afc19183bc8b1301f4040807f13a229140958a008b03005c014818a86a70e2c1a944fd89fa0a2a2bfc515062115f609489e48af708240ba819e8af32cec25c8b6482f705ec0be84508aef153c2ad83a28aeb05b40cf456f815e02d449b456988ca0f3a1c8c3910b05159e56d841687830eac1e04561938e03e44d8455f80a2036a2abc2050455154e1b282de8a93020410580a8817302e405e89b2850b0164142453f80aa00ca29ec3b50a7311d4228453784a2072a297c4a7026914ae56983ea8a530ea41df40df85fe037a290c38d04920e8c28fc3650b55037e19a8249062615142d440d981be006406c451d860a047228cc40d0959145e22c825d081e12b228ac36105bd14461b583a28a1f0c1408d43fb89020c841fd450d857e0c9c1fe4509870e2c3a283c387037914161c085008a07156c1d04501822606f227fc2a715ed13f62a2831289f7117c23e44f9841609da27bc3b3076200ca27ac225015113c612a84ac86ab0db41aa44ef884602a2276c8a904f913a619b84e7907a11f2272c58708f90d56180835489c7016c2998b3f0b8a2d0c0048192886f00640c3408d809e0232006c2b5001a015a074c059065e10dc57680e889c3116c0c544df807a02cc0d9805689bb013c5ab4429885212b214cc38309590a5e14c829708a106e60dc819289b7036c26bc383026d134e03081510151132601680d6898b012c5ab44c184ee095c25e44bf86d60a2a25ec22d15dd12de10284b582aa02a2259c15100c20272258c1f707aa1072097c12f0119127e22c84ac893b07dc1ea8af30325126e1be829289330f5c14382b483d70f1c17041e783d612a40f3429385c20f1c13e429185260a44228448785be0d941d0448585d60d7c16f417981ea05e2241cb3d0569049e02d812688ff016c5a5447b89122d4a0f2c1f703c9112602e84be887301745b3443785e62caa20dc48915ad106603280a880db01440c3405780ae01b2034c05700d101ae02b806a87f7122c1fd43fd89160ff21fcc48b07f10fde24583f686a312341a843c188aa0f020dfc079037d0ade02e82b6856b017415a42b380ba0aca15dc05d05750ae602e82b88333016c0cc419380b6064a0cbc05b032d)) (q (ReplayFast.packedGroup 6 0xe436b830506fe0fec0fc8031004a007443246b786ea0df434c46ab86fa1a6a34fc37f060a1a0e02a8051023516a61c585a9161d15ce10c8ae48ad70e2c17545678802159c31d450d959e1d5a175c6ab16660baa280c40905b90f36206813886b72ba431d42e385c614ca192c3330afd0bbe20382a10afd0bae20a846507d50a76180857e85372b3c3b9424f81a2195a01cc03916b504e614e81dc807309c401c840f0272093c382886d0d260df4043840d0eba11541ff82d50e5d093e01c840d081e0b5419286810536093c177869e849f00e4192835b049d0a6e253850110b1093e25384a1049e1a04206840f07fe0b5414d848b05d615cc3c742eb891615cc34d885906f206d4286429b85d61c4a127c49508d607e435f829b037a093c228435b80720c9416a837b09161a04206840f07fe0d6c42f837b08ae1a0c35c435b86f61a0422b840d081e0ffc1ad871308d6078420986bc86b7103c206868107fe0baa192c039081e0b5409c83250d3e1034207837b10da0d6a1acc3590ad50c962458039081e04e420683ff05aa0f342b9869b010e0de435b832505d90f361e680388e1b0e341f54139894e04e235bc45706f20afa2b9c37910bd0f36206840f0942125416a870d054208b41e684750a8b1afc0fc829b08a10f36207840d0e1a0eac1ff85450e1e0fdc2b983cd10520fbc35b463f8752118431f46bd8d7a1ae2438c15d049521ae1c6847a90af0e341d0482d889a077a3c9c47504851b7e1e3871a8aff115c2bf46c382b6055c32645458dbe1c5229dc46b03c100e6138803885df0dec38884bd0f1a1e4c150808707520bbc29d83cd0a8a20a41f687990d1a0ccc400876e8d73122c3c5878f075a0afc235832703c2104c1fb46838806122c1bd845705d61a0c16f448588c21b0a175c70d0d721c3a01cc48510ae0bac01c83790d250bae1be8039890a215c175869305d61d8401c882d05d600e416a840309161c143ae808708aa1cba175c48510ae00e41758689105a1a7c43682d50d36217e150840308ae0b7c145887706be0f3417781d5104d215e1c0825710ad0bae01c82eb05aa21b4416835a85d700e4175882d83f20a76018801d05391aae1d6841507ed0bae01c840309160b5435584030916115c16f835f05420baa355c45705aa1aaa397c2df06be0bb2355c2df0e1a1a0e1af808705d904e645f885f10d604e225ec40708161cba242c039090904e612b8113027112160fc8031038e080443d435b88ae1c443c6840b0542021c16f835f05dd0a7614e828f105900e644b803903b70de41be83750d5500e612a84950072076c1ad849e8783056c14941db83b61d8444b81db0d26225c0ed825500720f042458745111e100c170875b078e2c120edc27103b511e619b876883b7095444b80390782076c12a845b09e20d6e1ad84bc878308a410fc1e9043e07b20edc03905aa0f043c282550916115c3c0840103b50f061e087990682115c436878d118a1e6a1e0c03905aa11e412a848b08ae1e3c43981db85be0afc150835f06460bbc0ed83c088f3225c1a084850d361a8c1d582a10d0611e2242c341090a1d543a683ab054221c423c448586820b54242845f113912162458457090a1e4223cc82915b611e21acc3610629076e0bf808503dd00e61388359110e00e40ed86bf042d22760ad889d08f922fe01781f8910f0ebc0b18885851e07e21fdc30d022a06f21acc35904c20d640da82d510da0fea361c3ed082d00e601c842c87f7221c22b83fb090b0a84203848487f7115c114878d0e320fea1acc1b504aa0b5446183590d851ae615086b88d871a0444388bf0a1b115c28688850f260a8420386b886b3125422c846b093e09341ac86c28a1b1e343c584030a191fa628a83148fa71f4c3f448c3836a225c16a888708ae21b446187850f1a1a7c3a8879b0ede056c19a838d080e17b2461c45710ee1d343c0876b066a230a462c45f080e139a341c3f30d05230e20188770d361e043b5879102b623061c685ec87f7100c1fd4295852a07e245fc78f110a1e622b4c4150ad1225e1c08113112d22ee20082dc9173122c1d58401116f2ba41df46bd89160eac20086bc89e3125427848b388ce0e3c23d48b18a3e0e82432c0830066035c43247c3871a1f0a311c45308aa1e3a306c60d071a188a429c46310a522b60a68276904b209413f45038a9e140a3e9c3350fa522ae0808354914b091c45a48a186c215aa0bec29d051e058a0b7c17d02de085a448c8910b512236244888c8a1b0eb4286489f803a062a44ecaf9074d22662318772814b02940194897837a10ec24984f09123161c3e5488f88a6115c3b1488d85ba16143e5450d89161432444c45f15b9221e3ae8761110b115443b412d82b604b243fc15d0c5521ee106842c82eb05d410481cc90f30b141f2465d8676197243bc48b08020eac28648758912117c273483d907a0f7a439c78f08021e623a0c48f09161d02438c3f30d910fee24583fa90db1224245879a90a70cec27346ff86820d0c32a46c5868e1b1235cc3ed0d71138625084e08a271bfc28940e9829203a224ec1a90939209e2008826887307f421c46d786fe214a1e0c4010781031e06386d68adf02cc2b741c584160712097c04b025d21ae42f8b5690cf2d6c0fc830510cb0a3c08d450196b607e4018829b0a02) (q (ReplayFast.packedGroup 6 0x1224459451d86fe147228fc3d909061722280c4550a010e861d0851f16051fa622b87e884d70dbc145426984d609a405448d782b60ddc1d148d580fe01f409b48cf80fe020c0ca48cd80fe01f4044472f86ea1cba463c3b1054a058a052c0a10149154e2c285530625231623a83e68ccf100c1ba866691870ecc0c1821682df05bc0e64761876608d2234c4690ec122fe0f781f1044a073245cc1b703b11f1653f89f103aa2a6a3d1c7a312d61f144a048b3891e1d0a455c40b05b9228e03f808115dd22464f48a7b03a629d2443c373074d1dee050822a822304443bd487b873606ea42bc45310ad08d6206821682e311340b88234886f00b421b487780aa058a43ac22903e121c611481e910cb082c0e648578e2221d2429cb19048520ce22384ac905b083c0cf442584261092407c3750f111f461c0830d02221f0e0fc81948f7f11d43cc84508f63090c06484508f3308bc11880328f1b1e3454181b313051e360d481ab13290846108819e83bf117c0ef421b83fe086a0d0c45f034119ce0a882768ce30b2c3f04669933e2a840d38a8883870e0c184803301a6070a2a7c54f0ce20e3c33440c58ce60e2433740c38186031422847598eb22a040d589908ef70c340de476188c21f5a3acc1a9036625fa39ac891101d0fde1d583f68dfb11d41f143eb8912122c3df433188ce0cc41f546df8b5a0f3a333c45310a51866245836f118518361da8832867f0cfc33c454b87e61bf2198c54b0661139622f84e48aef150c1aa43cb8796148a1acc2a106b2209a25ec40908021cd214dc41f0d0212dc2164139897a0a6c09c8780897b0a6c3c2829b08aa100425e82710f121dd43b4872f11650a6e12f84bd02720a6c1ba829d04e220d41ca87770f221f0c2bb878d05ae009448c457785ba18642d382490fa10a6e09c8271097a15dc22a829d106a0a6c30c876f06d61154306429b86d6115441a84810a9a1e6c16b829a8c1b0b742d382488aef04e413884bd106a1d243bf837508aa0a7416e85a70a46092458486668aa30dac19e8577159d14ae29583a28a9f0e2c1c6866687f30eac1fc44bd84e212f4282c50509d305541cd435b89160d6a25ec3050a9d11f62a883f686c70b742918b08853b100c25e426188aa22e209ac48b08ae2ba4413404b826a04dc02580da846b058c02a81868273095c09c8381092a21dc27441df88fa2b541e7413983be09840ef84e90d1a0ccc38888cf081a221c3d7825702721e143ba860d0eb504e638888cf110e1ebc09c87610ea208d4329413989d2077c2068139119e221c3d7829d0eb21d1416b83630c8e0574451429d8d1a0ccc38888cf08ae0a743a488710c950a7634688cf0602115c1998711081a095c14e8481053e1534432882c8c1b0b5c22b829d09020a7c2a688ab10590d4e20983870a7508d622b834310e103be07783a28467114c43a41df846a1e1411a81df0ef6221c3d882570c1a1e6c3b085f30ede08cc19a810106a60d5211ac2350eea08d443d88870f5e20d43ac877f08ae1d9c19a851985ba0d562ad8856846b0d5444387af04ae1d6c22b830104690d561aa88870eca115c18088cb15c50f360ae86df05c10d560ef838b110e100c1aa88d505ae0f341ca891886ab115c201836b106a0d5412b85188bdb05742f6454f82260e0412b854e8c1b183400a430f805a00c4187454f889e0c3435e801b11891466116846f0d7a00c445f44e989d2077a286c48909161fe2274c3810a31077e44387af111e1c440ef877d110e1d6446784e90ecd077e44381df0ec61e1c44783010f32233457141df84e2077a1b1c71105ae0b7c1b1850c83bf221c447854f0e221ebc46388d50682077c226829d053e202a0efc887111e1c4446a88cf0f5e0b7c1b0836303bd0d560808ae106a9235630c8764918f1d843cd834110e9153e44387af0eb61c4446784e90ed108d62f485eb0e22233c16f8363118e0404119c40d11aa20b411982350c29057e1d7815e86a7153c1a944e988c613a2469c40d0f3d1ebe1bc87ae8e4310340b0452f95f611f2189c40b08061c820efc71104ae0c041aa829d0626040414f80cf11a6077c29781328e23100c205871086ab0d4c1aa82d70f351ebe1ba836f0f5d154e2a9887a91ab234c0ef82168a73116c1d78538906b122c41a487b880621ea1a9c30106a51cb6201840b0e59234e22683b30d79231606d88c491a3086413d48bf805a0c3c45f48cf891a122c3bd48cd87121dc2465c8cb0efe0e243b948cb871a0e2c3b348c99192193419f876891930d1c19d8648918f1dd456c8784918b095c09a483d88a620f2461c4810a9a2b6230cc2d70c3122fe22d849504660ecc22847378806102c39b45038712140c567489d95a21f6244bc40308161cd2443c3830a33095c22d84950a3121ee205872885d70b5c1754877881a127a432c10115b120b60b1882d02c118661b5848b090215341c58619086611ea42fc173030d20d6244848d0fc50a76246829c84ff0b74291827e8f630dcc1b587b08b53125401982331069139627285a889e3103c278412d86ee04b23e1c38b0f85080e101842c90b311d41db84508fbf0e3c1c587cc804b00945ad472f86de1dd236bc3f30da91afe20781628d7b2bbc10581c68d731ddc1b5878087f70dd41fd44e788a6139a1fdc36f0fbd00e60c086d0804b) (ReplayFast.packedGroup 6 0x1304044837d06f216ea03ac08300fa01fc03a856f149604ac4ea456f810601f403f80751409061e0c388d28aab0dbc2f344c18b32009c00b80da80cf019c2fb447d85ae100c23e835087830b0440e4277813e020c03f887a80cf019c015827700e10c760d581b3143d09de03382c5020504a61bb83c080cf019c050807d004e005c040802900fe17dc404846f0b9a06ac094831d0b9e20bc0f781190316136c06b827707ce168432c8a0b0b5e03d411d89f687cf11bc5884277814200a413b819e863b173440480a1045606c40d980170052061c18e823914f104a62e6846f101204641f381b300fa009c00b807f04ba035c26081e30bbe16d42dc8157141e277c0948a468983177c00b802701ae06c403e807f0b6a16e40ab89d9148204a450443e784720c721c9c599072d0c760508017005208ac0c38125835606cc0d88a7080270bc4009406780ce04942fb840d08de02bc57f839300fa009c00b802900fe02241ce806d01b60c740b043bb845a228a1c9c5f1002e009c06b80290142067c1c985b8873b097426d4253810201fc1168252872701f403f880d0e560b6a1b8c12913b504960338843024a09de2158842824b028404f88d3083e165c092859304ed0b6e40a865a824b01f4040841102490abe206842c824b09540f640e9936e0eec4e0406780ce02be00b8ae680cf03a403381250be224341e983d7014200a4309819f130e12bc11d84bb129602bc4c140e980ce028404f80e905b60abc30f42db81d20b6c1f785d10142027c15742db8142027c30e82af901209da074c067024a028400b8081005201fc1168253031a17c41eb80e90bae16fc0cf897281d30fbc2e640af80fe257c0a2808313020a24178832f069e0e4c2aa8b3f0565019e23a806680e702f40744067855e0b6c033856f07a20494050809f002e0204014807f073a113441a83e7101204640c58277098208e4129822b015e01cc197860f0c1216dc2fe85bd0c0a1154200815706e20a4a039c08300e601fc4d5896512f2260c4ca82f1028a059a1f3c0830c2e1884308832f05ae26aa1cec3e7047204642b782af05b6189430b861b07162672157c08300fe0abc083844108960f9c11c81190bed019e2b7809f0736019a16dc56f07390abe2b785ca80cf020c040807f00ce25844c6894d131e0d3c16d4067855e019a16dc08300fe11d411d8241118a112c08381190c2d0abe04f802701d9019e092895700ce07f40fa895b0856253a033c08312aa0a2403f894705ee0d3c03e893300e6019c16d82e9055e241c4a94067828e0bdc02e8067038202b44a442af88da020c4aa807d126600ac00b82e912a62c4415745cb813e0e6a2b7c5cb0c26188404180811312266420f83f5134102be03e80af0ade24e2057c0af015a25a22e5c41f04720f92092c083010201fc4d2898b12c6049430e862107ea23cc4d484bb0bea185c2cc85cb0c050e7604f839c8b97241c47a412580fe258c03e893b0142005c04080291012062c4bb85cb03ce20bc0f7896d04ba04942dc45cb80fa24ec040898b03aa1dec2e581af1325243630e83ef0ba1241e0158017055e0b5c2cc861691e7189404f861b073623ca47ac2a1134523ce4d3838d0c211a961ba837d0d491f761ba836f0fb91b7e36f827c91e30ddc16e463b854218ea475c6d10f02060438548e788ba1d6a467c45d0c92233c46fc3450ead236e160890c919f11643b8435b88020d6a33cc4210859153e4678396818b153c06286789123103429d842c910f117414cc25d0531216e0c088168f63090c0a887b101d92106208821687d3103414d41a383460fa44bd41a39082069c0d18a7c908329cc0d68a848ffb1174249837f095914ee25b853a8b470c0c2d147fb88ae191a3e3c3830235048e0958123139d1ea617c885a8d5308340e6465b8cb6270a32cc65913711a9e4e38a07024a285a32dca13024a280a32cc9ff024a282a317c1810f1d18b60d9806e8bf31f1c07f80f5147117d64d3834f134917a607a89fc80d70a2417882b4806f00dc03545e5808e062c35f81868bc31934324838d0cad011602280da8023138c15a800b8016004409345dd8bba05740ad862c8bbb19640ac86a6883b10743d4865b02b21aa220ec41d0d62055c33c441d82ba056c31742e385c6107201ac0b3006a015a288c3890a210c561bd80d10629028e24980a28ab7150c2ad83a68b67114c1be888c877f0eac191832711be0efa0dac1b503aa2242293c33711b613ea292c08100fa079c2e544b580be12d2104c081041202a21d2c37f1081005600a85e481470e0424f40158146099c05180150b660e942f485dd02ba09f419e85250a4e161c1b28ad10bea0d2444385e0874b17a419e82670bba0574032806114660cbc53340158b66028c2f4833d002a17d440d82670b1a17741b2815d0749028e2f480a306661fec2f2881b0b062b4c12485f88ff717942f485f50bf20e3400a40a38bf217a4051839b11ce00542f287fb0bea0cec03087fd147d16b62d6827c91cf17a41c685e491c70dd416e46e394761b8c4ce44f189e204e2470c2a71015201e078880691bf0fe40bf81b503d1237620782290859236e2c285431001207e208881f0265236620688c3854e18c21fbc40107ed0fe620083f890231244408463b880218ea088c381022122ce20888c28b93))))) (q (q (q (ReplayFast.packedGroup 6 0x272c033809c800b273400689c300120014498801900ae26e40d38192801300344e180650032015c4dc80051262069c004807703fe00842b08549137600444e682c1138200f403484d11396042c1ea86dc8023072c00840218436003600680990041003602b89b9028600144988019034e07dc004800c8043006402b89b903ee001449881a7001200841e8802d139a003417b8010805b0014498801900ae26e40fb81a700121ea2010c01900ae26e40fb80051262069c0048021139a0f6417c85ef08fd008600c80571372001449889cb07ae17bc0f280118022272200cc9bd0032272a00fc3f5024d006600289310032018c4dc81ab00c226c4002893103e616c200cc06700ee0814054400b82ee067a002c9cb00ce017c03b80a9047a272c00283d302a5001616389c305f20b344e08287056a14cc2e2800b1372017c03b8005137a0b644dd81a50db9002e00585ef058e270c17c89cb059a270414382b50a6a017403389b500ee15ec4dd81fd02ca070400481911379002e16389cb0826019c02f800b07ca0064023816d00660ed423a83e08033104c16383e5059a017c03b815f0412272c16680e900ce01dc0c8813e802301dc25d839a801700bc07f89c3002226cc00582f705e200b44e4400b8016272400c8009049a26f200cc1ff1362050400c800b139200444d980210091006600589c9002226cc01780b900f226f400f89b903fe26c402c81a900322d0c44a80b5139a08344dd81c904f102d607f89c303520f6405a819680f3007c4dc80ff138607fc4d880590352081c10089cd13760f6403c8b2f033102e603d802d938a0d740ee400b801626e400fc20f0389002e005820b1379002e0ff89b1029203fc4e1832f00b206a405b8009003e24c44da800b139a00b414281c101ee14d405c89c6805b00b403c89bb04a21aa2005c00903fe26c40a480ff13860cbc0d483d9016a002a128c01104a226ca00fc00903fe26c40a480ff13860cbc0d481a70286002e271800b0575004603b8011004e007a008c23d00ae26e40ff89b1028a03fc4e181a907b20be40e2820b137a00140088930841708140e2400180020a32008c205041626f44dd8009034e0042126c021004e12da07fc1ff01fe2bac26a82c712620adc4de824d0ac20b0c14889c0849b002431689ca81ff07fc4d8814103fe26c405b8b65049a0b2407f89b4856f0814013807708310a4626f89ca8393069c0e4423d842627320c9c0770326272a0ffc23b137d0716010802700ee02a20d4c0571372008403b81a8828305044da40ff81ee271a05cc2cf139612644e0407780ee24c44da81c5138e03fc27981511362054c07b80b8838b01dc168893081ff14d44e580771262015c4dc82d1058e0b344e389c313820f5c15b8329065a03fc4e44153858e270a07fc153136101de4e58077016226d203bc057137206ac03b89c301fe02e40dcc4b900dd03fe0a889b501ea26c203bc057137206ac148813d058a0b044e0803d0372273403b81f7038901de07f80571372016c09e84c300ee08f20dcc1ab03fe06e20bdc17b03990a460aa89c903970bdc17981cb138502e609e8151029a05544d880b910422722126c1f3126108f60a689b2844313cc29a82b881ff271c07f89b484370b144e141f381ea26d20e2c42b1379064e0328067015215240f9820f040a26ec4dc89bd02d607140c9850b063e12c41fa81cb852a27120e4cae71261071603383d5013a27320dfc2f5043505960a08164835307dc0fd89bd05b226ea0b3c2910a7d05964df823d1361050e1eb89ca827f26ec4db89bd03ce07440d786c0824f07f40df4057847226fa008c0791031001600489cb03fe0be41ec80b500be0854008813d000a147c144854900ae271205ac1a91395015e4de89bb13960be402b89c9136a02d40a1816680af015c4da813f13660d745ad405787ae06a403c82f9024e002605a89b4800b0f540d4806703ee0594004800502d626ec10581c7039a073c12882211366146c59a8057126207144e482fb028e049a0e2c20b0969059e1ea81a9024e01e403b8009137626cc24e82510416073c0e4412783ee016c093816715be05940b589b7039e26ec0e285370396093435e41b987aa16bc000c001001206e20d2c9cb034a008c4db45bb891616ea1a2c345068e1eca2dfca5f12d603e451845bd8c721a2406887048b77123424787a08b73116411482470b6f0acc47d845908ba0d2a029c05301b9120e22c88a488730be421c83d9090516be0ff81ab05190ace467845908ba0acc19a833b0ec50ace22c88e7066e1e1a007c00f056515f63ac86688a27144c3938970849f093c351439982e2062218ec31d073205740ac868487331b940ab8686863b18dc31a815b0c4d06c61cc82770151068e37a81a3128a069c51041a3863a06a449e4125834606c4092857d034606c409289748363068c0d781b1034a25f22bec1a912e50e8e0ae88250745061e00b8029030d15be20186188aab0ebc20f847107820f82260c4c1066e0d0430344c18bfe0cec300406780fa01fc2aa80890982019c23b80830102179c1ce84db0ba6095c12d85db0be606dc16b8247152d1556033856f0b7216642f185b50982166423b807d00fe0d141a585548adf009c00b80d70bce16e42f982d700e915562be86a68257155403e807f0b32) (ReplayFast.packedGroup 6 0x104c123845d08ea0f440338427085602a426983d3027a05341d28b5b04de11240cd83db047e016c22882b90552011c19982d10632077c3d1801107f6031429740478b920f34209845305a613ac023809302ca04c414e83690902139c56983cf067d016e47c890111ee22040398860809305d40008477048e1a04118823f0482067423a8067015204f40a683a504de0f8402482d1059603e451d899d154a294453086e300b501261d2813d07a206640498049018a28ec5558ab901ce2aca0ccc44b0332081a137c2c7058a0b0402480c5147626745528a5100b62982118c47507c60f94118844b0486054407680bf10f20b0408f426d88ba0ae419241fd842a10b20fbc543027d0706373833b0dd10006000817580ce13a40aa80e984e602a2063c4a90859017e136826e80b702f402f40018d020f3423b80570696091c559847500ce0f4c02d8001033a066c0ba80a91532031c213842b047e11dc02b834b048e23fc47d8ab308a2053407c830b03f206ec255836907020134074829d0465031e47e8ab707c20a541608aaf15460fd40e0837905ce139a000c47507a2019c1f188c5150e108421582c7052a02a454f899b0afa2abc09e80b303ee0bcc000405b87a211341da81f9155e0bcc02d817507ba0f6c54c8aa9156e07f41fa82e300d5016e23a83d104862a1c06381510966293c3ff84f9156e051c54f805b15310f4e23a83d3033a09be13780a887a708b4121826d09a50f3622f84630faa0fcc37943bf8736053c0ca43bd84e213a2026c1e9009a07b21a3c29d05b90cfe19f87cf068e19ba19fc33b067d0e9e0aa80a8834f0e340d343a1891e14020e4c0d303910dee0cd88c486db122424587f486bb122c3d2435b84ca02a21acc4a708590d4e20083be803b00740fc435188120f32196c1a90271093e2b1832107f1088614f824e80cb0bfc0324015802a0882103c015040d072600a81c88417005410541c5802a0712086c01502190c9e00a860c864b00543df431f802a13da0d8c01503610c3600a83e88613005429d4301802a2242134c01504d10bee00a84ee838700540e142f9802a1e62178c0150b510b6600a86148593005427a42bb802a12da113c015044d02a600a80a88067005401942b9802a0c2215bc40f037d03de07b8816856b14a40c0821901ef03dc2b642b1864a040a14dc2d706de0a84180868d06660db42a38541064e15341fb835306a1095e12b86f68523122c0cb428d81322284010428783361bf2128c40704a10a1620185a484fb0dfc287427984ba07a2135c19704ab100c0a94251891a09aa127c3830261093621f8441069213fa0b6c3b302da085a07cc8cb049a1dd207bc3670155039e19680f901cd018607b8a6880af018402b422189261144186830b0065011e023818b075e1792103c44b040d06e619b83410ddd03e617c8220809b01340c540e581f206e4072424d8f120e3c3b4423d83021c52044c773066e1d92020c0890d8e0102105c411041622cc30a4231888611341f1422f897a1cc420287f2803b0074433421b88aa0d6a105c20b02c5083e1278764841b100c2d9420b89ee06140b042098caa1a840688762840f033430642019436201c51b41ff88ae1b2a0ebc15b0dbd074e3c0869b02b61d32005c2470015040608085068287042c0ca40f382ba050a071c38301e50386233870c8157101445c409786de168a01bc0ab006d025623b81d6811f103c0e9404182962c9a001c445087a0f8416383e30922124c120839501c602541588003008220e404b83f5058a038438f808e83e7103c4384135880e04d20f2c37906b106fe370829a80b7016c0df41d788be11a20e9c25910e9072e11788588393014458541c581aa034c30641c18dd60fcc3dc414384fa22a40a141a5870213c20cbc653034a1e141ba81970ea206ae0ae84cd074d06a62078886834b06943b741978f0a065c3b7838d04ce1e6a0cbc76f034a065c3c282670f36119c1d041a788c60d041b9852e834b1e1419e865283330aa408f419786ea1e120c9c45508f5019622b80648323114c446417788b620120b3c71109cd05960f881e704aa1aa2005c243041e002a0a9c453107d050e1a384fa82830cec40d413f866a0082099c4bb09d1049e25d8424821b1134118822f0c2a202a085c10d0212053c0c7407b8d3a1d7c0688650802701ec00940ff851610d41de40fd880e100c3fa401984b2006207bc9e705d22992079c77306fe03f407b80f301fe0b5c1a487f10cfe0e240ac855081ff0d243f240fd81ee0d243fc40f781e60dfc07b87ef0fc619f40ac80fd0aba161c44e40fd866614443ec40f78f120dfc41a86670ee503ce35a837f0d5e0b5c35883690666140c35640e9883a297a05cc38b0a5502d620784c4813b1ddc36787090a521de204cc2a1105101e621a8adc80ef055c24d406988c61d9a032c37b01a213f200ec02f003a035a031c0d10d3101863db88df00c1003600689ef13d607444f640618f6e1f343db83430f59015e02b86770cca0cd4336405f816215e202cc84500b227e407e895080b303e4079894080af015c23c865e80af0d0432e400980c60022024c5f90b7d00b6208813280430bfc15083790621006620787fc8023152c3f5400d801a2a540ea8a7c801b075c0e98a76801305b40b34005800a00344e1806500ee)) (q (ReplayFast.packedGroup 6 0xf241b281010f11041600081a6812b00040cb8741012a1adc203800108a6086c0a9883d053e10cc23183330a3a1ce43b381050add025620381db0436054c1508094834f101c0ed8191034e0176229805d086210bc2c8420d86fe0a3a103c24d1621071e00b836e8033099c00c415f860606d2047c3330441006600c86db011e057a0d3c2a10ec9023e114808f050613ac092c2390249026e44c8152803300040af80190f96162c12c840f0452065c38c8352803300040af8015034e071c0cb808f003206a4275877716b60b5c04d41c7802a1a6c1068196834f00543ae8781034e1daa0afc01502be081c0e380010db608f43c4837500f301e41a7815284bf000440b8196840f057c103813d881200043e585850912114c09e81f3800207ca103c0010f96161c2448453080e167438541f38f9616142b2885b032d057e00a815f0f2105de000819082bf000400a829d074a1e0209ec8e30da1010612d833e805b09740bb401591a6057c00a825d00820a9c26d802c808311dc02b8041000211dc123826c802b08fc390801500821d8420681a100221dec1e5401585560a7c0af8001046a04e43b0844d087e00543d7813d03e5005622d802f070209dc00a41f387be154c13741df88c61184305415f847e057a0b8c4150835057e0ed800102da0a440628152827b077c0b8820702a501064698040817f112c16987c6808307cc0af825b04be099414084db04b610343908761027a137416c80bf0081057e131815f054e076c3cf83ff04ce097c2e483af10820de400083bc84c708fc132828104be098c000840d06fa08a40b783b484cb098c132840d0e421d840d080a907970b3418f43bd83b602240b88190876b03643e285bd145107ce12f876103e504f609e8216874b0dd40c8402d870600b4169881e84ab122c12a437d811a1c821bcc00110790ab6156819686e30a4416e41058ece041434a436f813e020405086bb15ce0dba18fc08106dd005618f801486df019c03e800d024a14920ecc1d907962342127c24f102d0d763e987ba8093012437d86f1066a1bb20e3c407038d055e0ae8156869f10c4196415782ae1a3a18ec2150e31071e2058732814f029c0e3831c85df0de417740658672019218ec14d15dd0806100831d12890d161b0813e867f124c37b433b8bb206dc2fd433783f2041a196c455116d081e2448206864f1304301861b066a184206fc67b0cd6037c3314201840203ec2f4431d900e256217ac34f0f81090e416824282ef124c1c08176825b0df4096428f860a0bd41478194862f14f4193832483bf118422f81de80bb105c2c285870aca01720f7c08100fa07ba189c40f0ba904b61b786968203235c080812c82eb05d43ab833b0eb50c2e245845311750bd618287c285e7122c0a942e788060642171c1590e390b4e06a80d3063d0ae60d68034830318cc0c08638855b122c41e42a98d92060438142a58d6e0b7213dc6c304f50a5624881a8850f12541964257892a095a03cc42f00f103fe1db8286805f00bc3e8405d88aa03fa009c05d002502e61b580b883e709640f94079892e01e20dac36f08f9021604281b4826b0de409a427b90fe1a62137c0010b761ebc41e426d86962ad2120c2bb03c108fe1538720803f0bd400f4231881e10b20ddc4030fcd009601281ba8423103c03382c905f610b2091c65902460dc4521420789160fac1a087ee83fb10540cb41df8f7a0d043f640e7868a039a0e4c40d08b62bf20e0c37506f21d6a0dcc17f0e41067622f83ce8333104c0fe827a82cb0dd43a5415188b60f0c0b2414f891e122c38b40ed84ba05da062c46308c21db204ac4630ead000600080670021011e152804680f70dd426780e0809306e40e04047875e0ab4136400b80ce0b6418f816280030004206845b00ce002c0768047054e2384463844b088a10fc0e487c6808f01240058001008e025406284770696091c47e814f00ce0544105802f0fa20e5403d415190ae1cdc273414f86ea0de40cc40ed8016012423b8001081a058415382a3033a1f440628395008e091c1a5807b81f22aca005c0490002103423b806700f60a9c47087210896111421f800b029e047c08d833301c605440ef80ed082610dc101c2c906b1002e033810d08b6011c005407b809211dc1a58047018a11dc03d41a1833e0844101419d881a019c0b0876105b103160ce80c5067606620cec341066e1f241f886ee83331ed41f886e8818b1eac1f886e680930004206863108ea234c01182ab075e2364033810d08b611dc0248247008614e43d8834b00ae066c0048015018603241ca8059018a2aca024c40d04ca01220bac34108f105c63968341062505b6201819682cb0c5c228414f817e035c028814e827b113409e414f80ce058410b82ad063d050e2268142827b10fc09e407b848e03645138a5f00f60fc418e414382e2085a09ec24302da20b2098c2a10fd1039e33a83410cc101ce20388e2800300040394093891e0d72039c0730f160fc4369407387da1b5a02dc30506fe050c06081948003011c000404980ce089c33c80a8808f019c00ec26504c602a2008c27501d1000600883870002012420f83cd0842104c033842701520e541de814f09260c141bf85c9032a007444288870a3a0a7419984e70342203a008c4770002012420f83cd0842) (q (ReplayFast.packedGroup 6 0x17ac00840b18e1606dc1dc86d111d60fbc15a824f0e9610541338788812b1c2c0cb84050916000405880f70f06118404a40b18e16102c07b8783016204a41b48101092203dc3c184610e16000420b858f078e07243a588d10da104a607b878308c204ec0cb410182021c2c205878901ee1e0c2f580010322070405f80b181621e0205fc40d017d03de00081290f021c2c36888eb02ee099c3a5827104321cf407b819682ef04a4368870b0f0207cc3c441298bd60c34094881c826304e435b41298e16098c0cb840502ee1e22080c70b032e10143c484890d6e09ba027c267032e0eac2038787009e1e22058c8eb0c7d02ae11d8200811f091c1214041811e0104094864e8083010405585b5011e0c34328865508c219341ba8255032d02ae02086550b6a023c186865107e218ca020c2070081023e047865701561954098864f11b21784464865100020602055c20702f6193a020c041011f040432b4041832e122c32685b50806062c327830d0602194420983ad0082192c0478648808316d42068459008202c413486448083010412b80aa816307043fd80b08317065c20184590382191c3fd848b0536099c32586450156069405841018382191c326864902020bfc0c5864f054215dc188418b8c9210341aa854310020a7c3188651032e1054070418183fa1c920bdc64908ce12bc2f0864d06ea101c0c9413188ee04c40cb83ab0802099c32b804f809e0112094c1970c9a124422a848b080209c413381810c8a02ac094862b02f606a431c417b8ae618ca098c65502f604c4328417b832e1954242858315a605ec32b8415033905ee0cb83ab080200042308add02fe062c0bd801505420a5432341b590ee085a0d6c40502ed069e133877a8337065c20a879c8333017445a418b832e00042b3418582b613b2055c6450156190a0c0c3750c9905ee00084170b0a15c40cb83ab080218e40bd83fd036e09c4321417b832e00042b384170b0a18e424582e50a0104c600084770c8a16d4123813111a629fc3278181081e06fc32b87cb0b06163c56983c703320672098c1970b6a05fc098864f031210041d5840f008a06fc32b4131800216d418686570f96160c569813108260672098c81d075e11d416083e0815719343fd86470382123c2408ad30262192412486570d1a02ac14941318dfe04c2055c15d0ff6191c13d83330382123c16f82e109020d841b38ad30c92092432b849102f62004325829f07020a8432780ed0c72065c3198219037202aa0bdc389090d04c632a8001107a1952068c16d08de123c069811915fe0704122833301a204c40bd875b04421da20bdc1c1091e05ec0c287450e8e145409f4185891e057416f8647068a19220bdc1c1091e05ec0cb829309221d143a3829b027e1d242a383810646145c154882682f707040bd87450e8e1d5409f838d160d05ee24782928263123c3c0874d049a0a4a068c16d1012070424780d302f602c434886450e961d340688343026105ee0e0874503d61d6c58286928237112c1e1811a827700041794137957a27d41748ac8823b0efc1ca40b5816a127a082c84d109612b2070c38d11620382080c339066a193206ac40f04f1034e22a823c816309ec149408f860606d200dc01b099101be1a6839480bb1b64317871280ab16b4124404f82fe0062022c001111100f60c28183006500ee058806e806b04ec09b80c10089000e0008475000500c602a804f117d000e001829f006a124c01840358e5e101c02e403188ba00c42078298800700c412e840f00060e0c22e8833023500c61dc829d000600c41dc8197091600d41ba88ea806b0174047883c80630ee40c4801908ee091c53f400388ee000c12e825b048e0ee40c48a7f14c60aa40c0815d11d5000e06980d508ba0ee423b8031063600f40808247006a000c0e5888510ca21240cb403588ee0ee4018831b0202091c22e80d501a600f41c18421120a072c214817b0316041453f8a9b1542267c0e881f5035a00ec01a410581aa2b9a080c101084209da018c383077211dc018811d088e041400c81a9031104161c1811d060e111c06a845d048e08a40cd88d5038500c606980d508ba0c6401880030396135c0e282bd0065040608080188063117406a80d3063200f41dc8477084209dc018403d892a0eec0d34031848e107c21083b9050600c408281cd01aa0e0c22e8ae7008610a44cf8aa7153629fc550803d03ea074415c42838706235406980d505f200cc0cd86730f2509de00c858106b509be000845f02a503be19a838d06e60bfc07083310b4e16ac2a1836501de167a007c4c70a5a0cbc17b800f104505ce187817284db0a5c03841d98432076208bc42b0611029e05381170d7908a6220822884cb000420d41638676188205fc2a7017e058a0dac3890369098e15381c084b30c14249845d0d3e217a088c387022203e2126c74d02ba193a11ec4570eb908e638083ef0fed01ce22a8072845b122446042298896113c3d8422185fe0bba10dc4890a31069e116831682bf0b2c55a41058062227a080c8dd0311025635b8152802b025400a86ab002a0254000816d03221dac2318153091e1e44138873e81370e3c0af4095812a09c435b80010032041420381910d461d5402e829f01361234217877f082e0dfc182851d04fa16142c68333019e) (ReplayFast.packedGroup 6 0x104401e803300620582004c05f08a604842c285870012004c35287410515004e24782a48013000424b88c90201001e00480070021002600e800901fd001e004802b00e222cc0138017014a007403a80130d7e10fc22680a1013e001c047401380ce020c03e8027010201fc153832700a60d2c5478abf13e62a7452a8acb14da2b1451680ad007e07ec0b581470176004a004c01d048e002203dc33702fa041a03ac1550736155402f8069011a10440aa807503de0b240f4407582aa104403d807500fa02a203ac15500ea0e5c04688110922043422d835708e6114203ac41100be01a404681ed02aa22cc0d0881106d2043421f83c3016e0e5c10880270b3200b44578027109e020c03f845b092209b41c3842b026e025c193811d0b1201d409180f1051210e208ec5c303be14bc2e0409780d6025a046c05f082212ac12e8069024e21040b0844b087e047404681e7085604c404f81448263153c05b411d910a0472093c41103c604cc216410d821a04c418684110886049c0a24131813e0e5c2cc802d046e04c2080c101032d04362e5810c80bf094c02f4145848210b2094c0770071040635b8403107903fe3ca879d08ca00e435087530336075a078c07d05b500762c9801c81970a5402740c985a2144a062c25d09b60042061c48d097d02de05482fb162901ae235805985a22bfa01dc27300761a340358128807702dc138803b009e171c06180108077013c0e088c90076031402c40c380ce0c9c0b18a9c816f013c1a5406b80d61034014859703420584167826702a501ae0c3830c80b31d040b3404f881a11cc021823f085a108c470844d1186040413384370aea091c429404388e610ac0f08155040a0e4c1d3403b875e23842aa81c10242161c229803b07fe21b4145403b824207042c285430076065c00082e680771dcc044876510020a7c318403783120052005c0f5007500261d7880b054600dc03382ab05f211d422d83af0012013c4698023008614e41e2800b0192030c0a84009806e019c23a845b075e0b0c469802300860a8c15582f90a72016416c80ff0012084c2698792806f0ebc11a83c1155a032c1e88023133e207415382cb02be221410e8ab100d614d426c80b700fa184430189f1067200da05bc3c1155a0f4440e8885156201ac2988aeb05560a8c1d78023133e013c482845b08ea0b6405b832480b30324061805881970ebc4648ab50596202a05bc905016e032406580c3147a294c514814501e22d9209ec17f027a055e2c28120814b02940cf41538ef60c7a096c77f013b179c0084069916610340b786a9044a10b2001c0030bce1ddc2dd830d0ef21cbc230800104d5000e39d8001091e101c1dc8069082e054c2c287af025a159414a80030139012e02580d88283000410440878d42021c389413d8aca097a090c00111920f7a03cc1550361008609e812100f21a8c09e80210242055c0ac816506ea05042c283a1050e1e9a0a0c1410fad0596001802082b3055c010813d0242000c3f64157827a04840e78157090a16141d081390e85055e09e8121101d00860908157011200e43b98765028216142a1802082af0704204847700ae08ca090c001007204840ab86c50081055e13381648243232420482ac80f301e40bf8121002901e6000840900f20ddc01c41518f46010209dc039008209ec0ac86908263036403385a1145103e606c80f789d600d2051c8510abd016602c80408137101c0dd409986ea00e204bc2010081022e04586290c7a056c320408b82ae0b8c345407b844a108c216407790120d240ff81c10d9201040ae81970916100c149404f876e0dea023c48900f500e601c8783005e011c1338076808f00bc031878704ce09943c44045875a0a1201cc0630f0e000401780390bd6099c3c487cb0b0a150c027881d11a60a7c16681830116011c022404f80c600bc027878080c7202401740458eb607043b48175100100be0cb848b0072103c01787830bd60adc031878108021da4022810304460ccc3ad804101ee0974051877501f2025c5808020808b17ac01c802f0f060adc3c4819700c61e0420083ab0f0e00043e580450b0a05fc2b28099002a000c3ad40638916100c3b4802f0f0600e420788c30eb62074131829f0bd60adc3c4852705fe0ac43c3402f807217ac03180010f0e1b441f78781040e082c3b4875b008200bc0088788805f065c1d68415032e122404d84030eea00bc07bc0650d3101de0fe878880c7018c07b87870f1205c40cb406381ee1e24244874b00720104031820716221e0421e8455080e06a403b869880c71da401c840f0eb6115c17f806304ba028c3ba80f915c6065a031c74b008209ec031412984ea02a2080c46b1621018e3ad80d900c6286a068c48b0163100c16e40958806166a01cc19701621e0c01c873d0da21c2c0db80950f0e11b408c8405048a1d2c068878111a605fc0ec40d1812a1e1c1dc822301a100e6058878300721e0440e829f012a1e1c20683af036a17ac469849502060ccc236870b032e10142458459086e0e642ca82f102a20bf40e0857f0eb500e609c80b10f06065c38580950f0e040c199803904461d6c020806303c902c6368819702021e0447580b107de0984098873c820302543c381970e161014245820703821d6c22b82dd01ee169c2b4878881ef)))) (q (q (ReplayFast.packedGroup 6 0x1c2cc8010800f001c008840d081e09cc0028029002e06340348809105e071a003c00d002600ec0168006801b11cc006801106260974034806b0232007e00b802701ba019c0558040801b0044033807d04e2171c0c4801f034e0c7c006806b0095007e00281a100520042002c267083e00141578231002200a400b818d00ce020c03e808100fe001420f849106b2031c006804b020602d4165808b00c1001634082bb083e016c2388b1100260f440408017004e01f404180670b02036c46685a1143a28ac5178a23000a07540b4801e80b701a415d8680806b0b5416b800f00b600d2047c6230119008e0118623032e0004200808d80be00f401c846706ea21aa011c00704ba008a000c0010f1d001e0008006810f0004043408980021e5202ec00100b901ee000823880f3000411740778002143203ac001112d01c600087de80d300042fb405f80021dc2029c0010ea5013e00086fa809700042ec404980021f6a01fc0010fe100f6000879c80630004378402f80021c4a012c0010d41008600086d8802b00044394009860a003a001c437087e0ecc08d82590956029a000c16d0006000400480150041008e26d80be804304842c2845310da0b7200ac1c1025602fa004c6b7024200c42c240018006000401087908003065c20180090002008435581908013000c00480230242160c5698015005e003c1c081130a12009200ac021002a04842c2836d08a602c43fa40238006002404d800100421fac3e5858506da114c16e80158382014c35c40098072000c004840f002a003c12e8022802b04842c2836b0042114c01f88c909ca03f2004c1210b0a00e4001802106da114c14e88e2800700e400a80030196002200ac003002a2324133800100420a5401e40158076005409c81210b0a0084229829d06ea00fa00ac1210b0e11cc0018453002a003c061804f053900560018259002900de13e800e804304f401081210b0e114c128800e805f0e2c1c840218042005412e802e8043055c010848f00e600e2010c157006e0ee401080730e7900de09c83b9006d00d6106827c805f103c011400b801605ca011c00b067d006622a8350801f008c0078018804700e404e877f091201cc2d382490ecd0066096877d003201043a480f3005d00663be82670efe00043e58585003a122422980190e521f744554019803a1df4133877f0e121cbc0d6400f80261dda005c00f0016008c00582d1056600d4005801908b6129422c84a1117a017427581f0806b11740018413006a0e1c02580010e6a0124107404b8002012402f84a3094a12840824035806a012622e800b0946129407b40358016017c16882c7006a01244948923122a0ca4467404988ba11640a040358946116c252845908ba1284423810500960fcc024400b80321284216800b094612ec10980788017116422e834b0015003e00c84a10859002e22e84590016015c491400b80d200d400c84a100ce10b425982b310d2248447688a7122206cc07a800b001e1342034c03500321284160842d00d2084c038886311b6242c47289090292019c19580b3036602a4072814d017a220a038c019094210b4209845b08b211740388923125221bc025832b05421eb4001841b011101c600c84a1085a084c21d84a300ce02a40a681bd15ea01c4477885d11da226c43e88e906560e7c17a40718366137c26884c700e221a44538179111501c622e8459009101a611d85b680bf117406c403588b21174159834b1025006601a807d002e020401484e10ef60a0400b8081005201f4270877b08b6160400c805e8097039c1ae4035806a012c0008902809711641408246806b01c422c80410946116c252845d0b72062402e804b100613ac07c8035041220ea025c8930946129422e80fb00d220ec0a580eb009501c622c845b00e216e402e40718b72116c0c48227090501a622d845d01f603d441880a310a9017e22d845903120662029c3050a09011620085ec8007065c00181210b0a0704185400380060114004c0090075011609085850006070422980530006017c01c83410089017e13380010eb61d14464818480a70344359404584ce000401c803d8d3606143a6403188a60dc2001c03d0062097409085850ae20004133847304e609c403a8555005a07844648275082602a42e7821509961d3c0cb8045000500fe04982dc807b09d4018825d062603a2018c453038204842c2813900760d1c010c14f0042024a015c3a907de0a32009c8090026155c3f080130076103421682cb103a1092009c03d007200c406288cb008200ac222803d01da017c206806904ba004c21581ed025e01d421f8aff05a222cc1d781a102521e3437c81a301f626ba009c02b075e10fc57f8411007a01d4222801d00be097426d8013040e0b14062851703820ccc45981a1089a112c01c8203021e03ac06680cf0222156406f81ab0e9d00f60158445087e2bfc1038031070a104424f803d03c60b2c0b0403d807200ac21f8aff082201dc16888b3075e06842168513082600ac10381c1087e2bfc1998039003a00f42ee80e1083900f6103802b087e046406c8275042208ec04b4031882200b4018802b00be01a410f842b087e0894225801d00ea01ec0f088ac806300ac222843f089a112c22d84ab011a15140c7402b8ce21afa009c3b11166) (ReplayFast.packedGroup 5 0x7e0078744803b003c3a6401b801e1d1a006c00d0d250056007875480270f9c000400d8eb6003c3a2875703b6056c00a800100820014009800d0eca1d740398354802b03642448015106d005e23284670ed90056002820e801f2024000400d867a0ce43ad400b8fc20002004c1030001001e1c4838b0ee5000e0098001801600040298007002a010c00f8009001a000c470823f07660ec408d8683001e00ea00ac0070086007c004800d017e000a006c07f005d001e03a80030086001c03380bf002e0014001802500de00f4043800d1056024440e400d800a009404482eb032d001e002804300be00f41c78069000602fc0378927002d000e00a8005011d000600280010c4600340464001800223640214001803a00040218003000e165c21b8051017e035a003c001047e010a001c0010086001400182a7008610344638037032e00b4012806f05ae2b1a001c40d0112010c0338143017e001c00d8721101600dc21b844b0236000c08f80e3005201d401a804280370a9c02140078086019c05f801b00da08fa000c00500ee007403c819701120004311800701120fbc03d8031082a011c027400f8066008c007403b803e002401d40438072001401e81c1111e05b402b821b00bd00fe31d81af026900ee01d800f83f2003a01dc0c103f2042a01ac197007200d42b5402f8106003a012c071007e0e240244017802e1224002803c802f002c01780250072056c0b688f10a46005a016c34d03b900a61a68108801f06540074023822a003a010c381001d007e1bf800e8023124c007400b800a002c0088623007a12240b682dd0b4e00e4124805e8017073c00581c080230044447816d0119004600e8039007a01a402980bf004a056c00840178e360082008c05500bd003600e8074801700bc0028022800f00041d4805d01320cb2002c19704e211cc0088aff1012004c0068273000a002c00b8723031215d400381d301921b4a00bc00b0022004c369801708e6004408c800d0249005e23980590021002e00b8038800f0044239800d081e004c003849104ba0a5406a800b0099005e00b840108aa11cc0088aff06662024003800f091a0dac1258275027609cc1ce80a8802f100400888090026001c0078189003e018c1b58016803f123400f836b0071007e22a803900820d8c3814017800e003c24684550802120419082df06be0eac00682d7012a2d6c04282ec801b00340098010801b09cc00f800d002d009e3a2870500321b2a00bc01f008607040028089032e000402e801704c1007e00f801180d2004200fc117008611cc08c839d015e007a00bc3ef00410036404822a800f)) (q (ReplayFast.packedGroup 3 0x156c0068001000e02e418e83a2801b004c00682a1027e0c5434a40158026008c0128333002200143b2877300561e5a008c013000a1154005800910da065c19984010022070401c804102ba005400d8013000a1dcc3b2800b0bda019400380010d45006e0098455000a00240cb8401001600e4020815d038221b400d8757057e09fc191803e80370ccc22a821a802b004c01c81c10e2a08b4383401180260014436800b038200e400c804080170014001800a80030044000400b803a00540058013003e0ccc0e08039003607dc1aa400180420002007c00f004d00a6007824c8003145c000402595fe0002011c46f0001) (q (ReplayFast.packedGroup 2 0x12243668009038200e40cb833300820e340224001802600040038003038200e400287910ed600a4290400d81de0102003c0130002000c3ae804106721daa000c013002a12240008011001601040e08039001e0064387870703fa03ba000c0410022008c0128015002e0ccc009800b007205740e0840f000a) (ReplayFast.packedGroup 1 0xc00980d300021b4c00286db000e1b540fe80130002001436d86cd0d96003401c40078026002c00080050db6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18698 : (runProg 6 (evenMask 217) (s18698,get4 s18698 0) p18698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h76 h80 h84 h90 h91 h95 h100 h102 h104 h107 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u100 Z2062 100) 104) 120)
  have u112 := (R u120 (R u104 (R u100 Z2073 100) 104) 120)
  have u72 := (R u120 (R u104 (R u100 Z2075 100) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s18698 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5972 u80 80),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1158 71),Z7056,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u62 Z2777 62),(R Z4564 u112 112)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6256 u28 28),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u95 Z1637 95),(R Z7578 u28 28),(R u95 Z1637 95),(R u95 Z1637 95)⟩,(R (R Z3118 u116 116) u128 128),(R Z4904 u84 84)⟩,⟨⟨Z599,(R Z6560 u28 28),Z599,Z599⟩,(R u57 Z2089 57),Z3472,(R Z5192 u84 84)⟩,⟨⟨Z877,Z6812,Z877,Z877⟩,(R u126 Z2384 126),Z3854,(R (R (R Z5397 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z6052,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1205 u56 56),(R Z7105 u116 116),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u120 Z2858 120),(R Z4716 u117 117)⟩,⟨⟨(R u71 Z325 71),(R Z6324 u80 80),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u38 Z1729 38),(R (R Z7695 u28 28) u116 116),(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u126 Z3204 126),(R (R Z4950 u26 26) u90 90)⟩,⟨⟨Z652,Z6690,Z652,Z652⟩,Z2185,Z3613,(R Z5273 u117 117)⟩,⟨⟨Z971,(R Z6847 u28 28),Z971,Z971⟩,(R (R Z2475 u40 40) u64 64),Z3879,(R Z5562 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6124,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R Z7293 u80 80),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,(R u121 Z2956 121),(R (R Z4777 u76 76) u112 112)⟩,⟨⟨(R u65 Z418 65),(R Z6396 u116 116),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z7830 u116 116),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,Z3319,(R Z5067 u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z6738 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2254,Z3707,(R (R (R Z5336 u26 26) u90 90) u117 117)⟩,⟨⟨Z1047,Z6893,Z1047,Z1047⟩,Z2585,(R Z4096 u112 112),(R (R Z5789 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6196 u28 28),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u95 Z1583 95),(R (R Z7450 u28 28) u80 80),(R u95 Z1583 95),(R u95 Z1583 95)⟩,(R u57 Z3020 57),(R Z4862 u76 76)⟩,⟨⟨Z493,Z6492,Z493,Z493⟩,(R (R Z1922 u102 102) u117 117),Z3385,(R (R Z5111 u84 84) u117 117)⟩,⟨⟨Z780,Z6767,Z780,Z780⟩,Z2344,Z3763,(R (R (R Z5378 u26 26) u90 90) u117 117)⟩,⟨⟨Z1108,(R Z6939 u80 80),Z1108,Z1108⟩,(R Z2660 u116 116),(R (R Z4274 u26 26) u90 90),(R Z5828 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5984,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1167 71),(R Z7068 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u62 Z2790 62),(R Z4600 u107 107)⟩,⟨⟨Z268,Z6272,Z268,Z268⟩,⟨(R u1 Z1672 1),(R (R Z7595 u28 28) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨Z618,Z6614,Z618,Z618⟩,(R u121 Z2119 121),Z3505,(R (R Z5200 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6819 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2402,Z3861,(R (R (R Z5402 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6080,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u120 Z1223 120),(R (R Z7135 u28 28) u116 116),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u120 Z2908 120),(R Z4734 u76 76)⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z6336 u80 80),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u100 Z1753 100),(R Z7750 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u126 Z3208 126),Z4990⟩,⟨⟨Z657,(R Z6702 u116 116),Z657,Z657⟩,Z2194,Z3619,(R Z5288 u117 117)⟩,⟨⟨Z977,Z6868,Z977,Z977⟩,(R u57 Z2509 57),Z3883,(R Z5637 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6160,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1464,(R Z7300 u80 80),Z1464,Z1464⟩,(R u121 Z2960 121),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107)⟩,⟨⟨(R u65 Z428 65),(R Z6412 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u100 Z1853 100),(R Z7842 u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z3326,(R (R (R Z5075 u26 26) u84 84) u90 90)⟩,⟨⟨(R u7 Z723 7),(R Z6749 u80 80),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u100 Z2282 100),Z3713,(R (R Z5344 u26 26) u90 90)⟩,⟨⟨(R Z1073 u117 117),Z6898,(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R Z2608 u116 116),(R Z4123 u84 84),(R (R Z5797 u107 107) u112 112)⟩⟩,⟨⟨⟨Z162,Z6218,Z162,Z162⟩,⟨(R u95 Z1588 95),(R (R Z7477 u80 80) u116 116),(R u95 Z1588 95),(R u95 Z1588 95)⟩,(R u57 Z3032 57),(R (R (R Z4869 u76 76) u107 107) u112 112)⟩,⟨⟨(R Z519 u27 27),Z6510,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u38 Z1931 38),Z3422,(R (R Z5150 u84 84) u112 112)⟩,⟨⟨(R u1 Z817 1),(R Z6782 u80 80),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2348,Z3780,(R (R (R (R Z5383 u26 26) u90 90) u107 107) u112 112)⟩,⟨⟨Z1124,Z6953,Z1124,Z1124⟩,(R Z2664 u116 116),(R (R (R Z4286 u26 26) u90 90) u112 112),(R Z5841 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6008,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1174 71),(R (R Z7072 u28 28) u80 80),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 Z2816 126),(R Z4616 u107 107)⟩,⟨⟨(R Z298 u102 102),Z6292,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u65 Z1694 65),(R Z7630 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨Z632,Z6638,Z632,Z632⟩,Z2157,Z3522,(R (R (R Z5204 u26 26) u90 90) u117 117)⟩,⟨⟨(R Z938 u27 27),(R Z6829 u28 28),(R Z938 u27 27),(R Z938 u27 27)⟩,Z2417,Z3866,(R (R Z5407 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6102,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z7192 u28 28) u80 80),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u57 Z2939 57),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨(R u7 Z339 7),Z6352,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1765,(R (R Z7757 u28 28) u116 116),Z1765,Z1765⟩,Z3228,(R Z5041 u112 112)⟩,⟨⟨(R Z699 u80 80),Z6713,(R Z699 u80 80),(R Z699 u80 80)⟩,Z2212,Z3647,Z5301⟩,⟨⟨Z986,Z6884,Z986,Z986⟩,(R u121 Z2541 121),(R (R Z3978 u76 76) u84 84),(R Z5764 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6172,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u95 Z1487 95),(R Z7359 u28 28),(R u95 Z1487 95),(R u95 Z1487 95)⟩,(R u121 Z2964 121),(R (R (R Z4794 u26 26) u76 76) u90 90)⟩,⟨⟨Z453,(R Z6444 u116 116),Z453,Z453⟩,(R u104 (R u100 Z1862 100) 104),Z3351,(R (R (R (R Z5081 u26 26) u84 84) u90 90) u112 112)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z6754 u28 28),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,Z2316,Z3738,(R (R (R Z5348 u26 26) u90 90) u117 117)⟩,⟨⟨Z1077,Z6920,Z1077,Z1077⟩,Z2613,(R Z4184 u84 84),(R (R Z5803 u107 107) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z6228 u116 116),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u95 (R u91 Z1592 91) 95),Z7490,(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩,(R u121 Z3055 121),(R (R Z4876 u76 76) u112 112)⟩,⟨⟨Z548,Z6524,Z548,Z548⟩,(R u7 Z1990 7),Z3428,(R (R Z5163 u84 84) u107 107)⟩,⟨⟨(R u65 Z845 65),(R (R Z6791 u80 80) u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u62 Z2358 62),Z3803,(R (R (R Z5388 u26 26) u90 90) u107 107)⟩,⟨⟨Z1128,(R (R Z6999 u28 28) u116 116),Z1128,Z1128⟩,Z2675,(R (R Z4296 u26 26) u90 90),(R Z5852 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6024 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1193,(R Z7079 u80 80),Z1193,Z1193⟩,Z2839,Z4648⟩,⟨⟨(R u7 Z315 7),(R Z6304 u80 80),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u65 Z1701 65),(R Z7648 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R Z4945 u26 26) u90 90) u112 112)⟩,⟨⟨Z647,Z6661,Z647,Z647⟩,Z2166,Z3545,(R Z5238 u107 107)⟩,⟨⟨(R Z943 u27 27),(R Z6842 u28 28),(R Z943 u27 27),(R Z943 u27 27)⟩,(R (R Z2451 u103 103) u112 112),Z3875,(R (R (R Z5413 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6112 u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u95 (R u91 Z1372 91) 95),(R Z7253 u28 28),(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,(R u121 Z2950 121),(R (R (R Z4768 u26 26) u76 76) u90 90)⟩,⟨⟨(R u1 Z389 1),Z6376,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1790 u36 36),(R Z7767 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R Z3235 u31 31) u64 64),(R Z5059 u84 84)⟩,⟨⟨Z703,Z6720,Z703,Z703⟩,Z2246,Z3670,(R (R (R Z5331 u26 26) u90 90) u107 107)⟩,⟨⟨Z1038,Z6888,Z1038,Z1038⟩,Z2560,(R (R Z4060 u26 26) u90 90),(R Z5775 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6184,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u126 Z1541 126),(R Z7420 u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4829 u76 76) u107 107)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6468,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1885,Z3359,(R (R (R Z5086 u26 26) u84 84) u90 90)⟩,⟨⟨Z771,(R Z6762 u116 116),Z771,Z771⟩,Z2326,Z3758,(R (R Z5374 u26 26) u90 90)⟩,⟨⟨(R Z1098 u30 30),(R Z6932 u80 80),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2632,Z4248,(R (R Z5813 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6244,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1606,(R Z7512 u28 28),Z1606,Z1606⟩,(R Z3092 u64 64),(R (R Z4888 u76 76) u112 112)⟩,⟨⟨Z555,(R Z6548 u28 28),Z555,Z555⟩,(R u7 Z1996 7),Z3445,(R Z5171 u84 84)⟩,⟨⟨(R u65 Z853 65),Z6803,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u62 (R u38 Z2365 38) 62),Z3824,(R (R Z5392 u26 26) u90 90)⟩,⟨⟨(R u7 Z1139 7),(R Z7043 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2741,(R (R Z4310 u26 26) u90 90),(R Z5871 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5974,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1161 71),Z7061,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 (R u38 Z2780 38) 62),Z4584⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z6262,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1658 u80 80) u128 128),Z7585,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R (R Z3119 u116 116) u128 128),(R (R (R Z4905 u26 26) u84 84) u90 90)⟩,⟨⟨Z605,(R (R Z6562 u28 28) u116 116),Z605,Z605⟩,(R u57 Z2095 57),Z3498,(R (R Z5195 u26 26) u90 90)⟩,⟨⟨Z897,Z6815,Z897,Z897⟩,(R u126 Z2393 126),Z3858,(R (R (R Z5398 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z6056,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1207 u56 56),(R Z7116 u116 116),(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u120 Z2860 120),(R Z4718 u117 117)⟩,⟨⟨(R u71 Z327 71),(R Z6325 u80 80),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u100 Z1741 100),(R Z7744 u28 28),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u126 Z3205 126),(R (R Z4951 u26 26) u90 90)⟩,⟨⟨Z653,(R Z6694 u116 116),Z653,Z653⟩,Z2186,Z3615,(R Z5277 u107 107)⟩,⟨⟨Z973,Z6856,Z973,Z973⟩,(R Z2477 u64 64),Z3880,Z5565⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6132 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1391 91),(R Z7294 u80 80),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u121 Z2957 121),(R (R (R Z4785 u26 26) u76 76) u90 90)⟩,⟨⟨(R u65 Z421 65),Z6400,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u100 Z1846 100),Z7831,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z3320,(R Z5068 u84 84)⟩,⟨⟨(R u7 Z714 7),Z6745,(R u7 Z714 7),(R u7 Z714 7)⟩,Z2255,Z3708,(R (R Z5339 u26 26) u90 90)⟩,⟨⟨Z1049,Z6894,Z1049,Z1049⟩,Z2596,Z4116,(R Z5790 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6202,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u95 (R u91 Z1584 91) 95),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u95 (R u91 Z1584 91) 95),(R u95 (R u91 Z1584 91) 95)⟩,(R u57 Z3021 57),(R Z4863 u76 76)⟩,⟨⟨(R Z514 u27 27),(R Z6496 u28 28),(R Z514 u27 27),(R Z514 u27 27)⟩,(R (R Z1923 u103 103) u117 117),Z3386,(R Z5114 u84 84)⟩,⟨⟨Z783,Z6772,Z783,Z783⟩,Z2345,Z3775,(R (R Z5380 u26 26) u90 90)⟩,⟨⟨Z1113,(R Z6940 u80 80),Z1113,Z1113⟩,(R Z2661 u116 116),(R (R Z4276 u26 26) u90 90),(R Z5834 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5988,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z7069 u80 80),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,(R u62 (R u38 Z2792 38) 62),(R Z4604 u107 107)⟩,⟨⟨(R Z294 u72 72),Z6278,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u1 Z1677 1),Z7615,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u62 (R u57 Z3129 57) 62),Z4924⟩,⟨⟨Z620,Z6618,Z620,Z620⟩,(R u121 Z2126 121),Z3506,(R (R (R Z5201 u26 26) u90 90) u112 112)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6822,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2404,Z3862,(R (R Z5403 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6089,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z7161 u116 116),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,(R u120 (R u104 Z2914 104) 120),(R (R (R Z4735 u26 26) u76 76) u90 90)⟩,⟨⟨(R u7 Z335 7),(R Z6340 u80 80),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u100 Z1754 100),(R Z7751 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u126 Z3209 126),(R Z5014 u112 112)⟩,⟨⟨Z663,(R Z6704 u116 116),Z663,Z663⟩,Z2196,Z3620,Z5290⟩,⟨⟨Z980,Z6871,Z980,Z980⟩,(R u57 Z2512 57),Z3885,(R Z5756 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6162 u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u95 Z1475 95),(R Z7301 u80 80),(R u95 Z1475 95),(R u95 Z1475 95)⟩,(R u121 Z2961 121),(R (R (R Z4791 u26 26) u76 76) u90 90)⟩,⟨⟨(R u65 Z431 65),Z6424,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z7849 u116 116),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,Z3333,(R (R (R Z5078 u26 26) u84 84) u90 90)⟩,⟨⟨(R u71 Z742 71),Z6751,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R (R Z2291 u76 76) u107 107) u112 112),Z3722,(R (R (R Z5345 u26 26) u90 90) u112 112)⟩,⟨⟨(R Z1074 u117 117),(R Z6899 u116 116),(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R Z2610 u116 116),(R Z4124 u84 84),(R (R (R Z5798 u107 107) u112 112) u117 117)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z6220,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u95 Z1589 95),(R Z7483 u80 80),(R u95 Z1589 95),(R u95 Z1589 95)⟩,(R u121 Z3045 121),(R (R Z4871 u76 76) u107 107)⟩,⟨⟨(R u91 Z531 91),Z6512,(R u91 Z531 91),(R u91 Z531 91)⟩,(R (R u38 Z1945 38) u40 40),Z3424,(R (R Z5153 u84 84) u117 117)⟩,⟨⟨(R u1 Z823 1),(R (R Z6783 u28 28) u80 80),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u62 Z2351 62),Z3782,(R (R (R Z5384 u26 26) u90 90) u107 107)⟩,⟨⟨Z1125,(R Z6957 u116 116),Z1125,Z1125⟩,Z2665,(R (R (R Z4288 u26 26) u90 90) u112 112),(R Z5842 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6014,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z7075 u80 80),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,Z2825,Z4632⟩,⟨⟨(R u7 Z303 7),(R Z6294 u80 80),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u65 Z1695 65),Z7631,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4942 u26 26) u90 90)⟩,⟨⟨Z635,Z6644,Z635,Z635⟩,Z2159,Z3525,(R (R Z5206 u26 26) u90 90)⟩,⟨⟨Z940,Z6832,Z940,Z940⟩,Z2427,Z3868,(R (R (R Z5408 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6104,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1279 121),(R Z7198 u80 80),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u57 Z2940 57),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩,⟨⟨(R u7 Z340 7),Z6360,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1787 u36 36),(R Z7763 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z3232 u64 64),(R Z5043 u117 117)⟩,⟨⟨(R Z700 u80 80),Z6714,(R Z700 u80 80),(R Z700 u80 80)⟩,Z2242,Z3649,Z5302⟩,⟨⟨Z989,Z6885,Z989,Z989⟩,(R u121 Z2542 121),(R (R (R Z3986 u26 26) u76 76) u90 90),(R Z5768 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6176 u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1498,(R (R Z7360 u28 28) u116 116),Z1498,Z1498⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117)⟩,⟨⟨Z473,Z6448,Z473,Z473⟩,(R (R u100 Z1868 100) u116 116),Z3353,(R (R (R Z5082 u26 26) u84 84) u90 90)⟩,⟨⟨(R u71 Z749 71),Z6756,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2318,Z3739,(R (R Z5350 u26 26) u90 90)⟩,⟨⟨Z1079,Z6925,Z1079,Z1079⟩,Z2619,(R (R Z4192 u26 26) u90 90),(R Z5805 u107 107)⟩⟩,⟨⟨⟨Z194,Z6232,Z194,Z194⟩,⟨(R u95 (R u91 Z1597 91) 95),(R Z7499 u116 116),(R u95 (R u91 Z1597 91) 95),(R u95 (R u91 Z1597 91) 95)⟩,(R u121 (R u91 Z3057 91) 121),(R Z4882 u76 76)⟩,⟨⟨Z550,(R Z6528 u116 116),Z550,Z550⟩,(R u7 Z1992 7),Z3430,(R (R Z5164 u84 84) u107 107)⟩,⟨⟨(R u65 Z847 65),Z6793,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u62 Z2360 62),Z3805,(R (R (R Z5389 u26 26) u90 90) u107 107)⟩,⟨⟨Z1129,(R Z7032 u116 116),Z1129,Z1129⟩,Z2681,(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z5858 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6028,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1194,(R (R Z7080 u80 80) u116 116),Z1194,Z1194⟩,Z2840,(R Z4668 u112 112)⟩,⟨⟨(R u7 Z316 7),(R Z6306 u80 80),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u65 Z1703 65),(R (R Z7650 u28 28) u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z3197 126),(R (R Z4946 u26 26) u90 90)⟩,⟨⟨Z649,Z6664,Z649,Z649⟩,Z2171,Z3547,Z5239⟩,⟨⟨(R u91 Z958 91),(R Z6844 u28 28),(R u91 Z958 91),(R u91 Z958 91)⟩,(R (R (R Z2452 u103 103) u107 107) u112 112),Z3876,(R (R (R Z5414 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6114,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u95 (R u91 Z1373 91) 95),(R Z7254 u28 28),(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,(R u121 Z2952 121),(R Z4770 u76 76)⟩,⟨⟨(R u1 Z392 1),Z6380,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1791,(R (R Z7768 u28 28) u116 116),Z1791,Z1791⟩,(R u95 Z3257 95),(R Z5063 u84 84)⟩,⟨⟨(R Z704 u80 80),Z6724,(R Z704 u80 80),(R Z704 u80 80)⟩,Z2248,Z3674,(R (R Z5332 u26 26) u90 90)⟩,⟨⟨Z1041,Z6889,Z1041,Z1041⟩,Z2576,Z4084,Z5777⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6188,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u126 Z1542 126),(R (R Z7421 u80 80) u116 116),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4837 u76 76)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6472,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1897,Z3372,(R (R (R Z5087 u26 26) u84 84) u90 90)⟩,⟨⟨Z774,Z6763,Z774,Z774⟩,Z2330,Z3759,(R (R (R Z5375 u26 26) u90 90) u112 112)⟩,⟨⟨Z1103,(R Z6933 u80 80),Z1103,Z1103⟩,Z2652,(R (R Z4260 u26 26) u90 90),(R Z5816 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6248,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z7516,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,(R (R Z3093 u28 28) u64 64),(R Z4897 u76 76)⟩,⟨⟨Z557,(R Z6554 u28 28),Z557,Z557⟩,(R u7 Z1997 7),Z3452,(R (R Z5176 u84 84) u112 112)⟩,⟨⟨(R u65 Z854 65),(R Z6804 u116 116),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u62 Z2367 62),Z3825,(R (R (R Z5393 u26 26) u90 90) u117 117)⟩,⟨⟨(R u7 Z1141 7),Z7050,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2743,Z4416,Z5886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5976,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z7062,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,(R u62 Z2781 62),(R Z4592 u107 107)⟩,⟨⟨Z247,Z6264,Z247,Z247⟩,⟨Z1659,(R Z7586 u116 116),Z1659,Z1659⟩,(R Z3121 u116 116),(R Z4908 u84 84)⟩,⟨⟨Z609,(R (R Z6564 u28 28) u116 116),Z609,Z609⟩,(R u121 Z2115 121),Z3501,(R (R Z5198 u26 26) u90 90)⟩,⟨⟨Z909,(R Z6816 u116 116),Z909,Z909⟩,(R (R Z2396 u102 102) u112 112),Z3859,(R (R (R (R Z5399 u26 26) u90 90) u112 112) u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z6060,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u120 Z1212 120),(R Z7126 u116 116),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R (R Z2877 u103 103) u117 117),Z4732⟩,⟨⟨(R u71 Z328 71),(R Z6328 u80 80),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1746,(R Z7745 u28 28),Z1746,Z1746⟩,(R u126 Z3206 126),(R Z4972 u112 112)⟩,⟨⟨Z654,Z6700,Z654,Z654⟩,Z2187,Z3616,(R Z5280 u107 107)⟩,⟨⟨Z974,Z6863,Z974,Z974⟩,(R (R Z2479 u40 40) u64 64),Z3881,(R Z5573 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6148,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z1427 91),(R Z7295 u80 80),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z2958 121),(R (R (R Z4786 u26 26) u76 76) u90 90)⟩,⟨⟨(R u65 Z422 65),Z6404,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z7838 u116 116),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,Z3322,(R (R Z5069 u84 84) u117 117)⟩,⟨⟨(R u7 Z716 7),(R Z6746 u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2258,Z3710,(R (R Z5342 u26 26) u90 90)⟩,⟨⟨Z1070,Z6895,Z1070,Z1070⟩,Z2605,(R Z4121 u84 84),(R (R Z5792 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6208,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u95 (R u91 Z1585 91) 95),(R (R Z7466 u80 80) u116 116),(R u95 (R u91 Z1585 91) 95),(R u95 (R u91 Z1585 91) 95)⟩,(R u57 Z3029 57),(R Z4866 u76 76)⟩,⟨⟨Z515,Z6502,Z515,Z515⟩,(R u38 Z1929 38),Z3388,(R (R Z5120 u84 84) u112 112)⟩,⟨⟨Z811,Z6776,Z811,Z811⟩,Z2346,Z3776,(R (R Z5381 u26 26) u90 90)⟩,⟨⟨Z1114,(R Z6942 u80 80),Z1114,Z1114⟩,(R Z2662 u116 116),(R (R (R Z4278 u26 26) u90 90) u107 107),Z5837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5992 u28 28),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1171 71),(R Z7070 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z4606 u107 107) u117 117)⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z6284,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u1 Z1678 1),Z7627,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u62 (R u57 Z3130 57) 62),Z4929⟩,⟨⟨Z621,(R Z6622 u116 116),Z621,Z621⟩,(R u121 Z2128 121),Z3519,(R (R Z5202 u26 26) u90 90)⟩,⟨⟨(R Z915 u90 90),Z6823,(R Z915 u90 90),(R Z915 u90 90)⟩,Z2407,Z3863,(R (R (R Z5404 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6092,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z7168 u116 116),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R Z4742 u76 76) u107 107)⟩,⟨⟨(R u7 Z336 7),(R (R Z6344 u80 80) u116 116),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1758,(R (R Z7752 u28 28) u116 116),Z1758,Z1758⟩,(R (R u126 Z3210 126) u128 128),(R Z5028 u107 107)⟩,⟨⟨(R Z675 u30 30),Z6708,(R Z675 u30 30),(R Z675 u30 30)⟩,Z2198,Z3642,(R (R Z5294 u112 112) u117 117)⟩,⟨⟨Z982,Z6878,Z982,Z982⟩,(R u57 Z2518 57),Z3886,(R Z5759 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6164 u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u95 Z1484 95),(R Z7303 u80 80),(R u95 Z1484 95),(R u95 Z1484 95)⟩,(R u121 Z2962 121),(R (R (R (R Z4792 u26 26) u76 76) u90 90) u112 112)⟩,⟨⟨Z436,Z6428,Z436,Z436⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z7852 u116 116),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,Z3337,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z6752,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,Z2295,Z3733,(R (R Z5346 u26 26) u90 90)⟩,⟨⟨(R Z1075 u117 117),Z6900,(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z2611,(R (R (R Z4128 u26 26) u84 84) u90 90),(R (R Z5800 u107 107) u112 112)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z6224,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u95 (R u91 Z1590 91) 95),(R (R Z7484 u80 80) u116 116),(R u95 (R u91 Z1590 91) 95),(R u95 (R u91 Z1590 91) 95)⟩,(R u121 Z3046 121),(R (R Z4874 u76 76) u107 107)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z6518,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,(R (R u38 Z1948 38) u40 40),Z3425,(R Z5155 u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z6786 u80 80),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u62 Z2354 62),Z3783,(R (R (R Z5385 u26 26) u90 90) u107 107)⟩,⟨⟨Z1126,(R Z6980 u116 116),Z1126,Z1126⟩,Z2668,(R (R Z4292 u26 26) u90 90),(R Z5846 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6016,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1182,(R Z7076 u80 80),Z1182,Z1182⟩,Z2836,(R Z4636 u117 117)⟩,⟨⟨(R u7 Z304 7),(R Z6296 u80 80),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u65 Z1698 65),(R Z7641 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 (R u121 Z3157 121) 126),(R (R (R Z4943 u26 26) u90 90) u107 107)⟩,⟨⟨Z644,(R Z6646 u116 116),Z644,Z644⟩,Z2162,Z3528,(R (R Z5207 u26 26) u90 90)⟩,⟨⟨(R Z941 u27 27),Z6836,(R Z941 u27 27),(R Z941 u27 27)⟩,(R (R (R Z2448 u103 103) u107 107) u112 112),Z3873,(R (R Z5410 u26 26) u90 90)⟩⟩,⟨⟨⟨Z35,Z6108,Z35,Z35⟩,⟨(R u121 Z1280 121),(R Z7199 u80 80),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u57 Z2942 57),(R (R Z4755 u76 76) u84 84)⟩,⟨⟨(R u7 Z342 7),(R Z6362 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1788 u36 36),(R (R Z7764 u28 28) u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z3233 u31 31) u64 64),(R Z5053 u117 117)⟩,⟨⟨(R Z701 u80 80),Z6715,(R Z701 u80 80),(R Z701 u80 80)⟩,Z2243,Z3651,(R Z5308 u117 117)⟩,⟨⟨Z1023,(R Z6886 u80 80),Z1023,Z1023⟩,(R u121 Z2547 121),(R (R (R Z3988 u26 26) u76 76) u90 90),(R Z5769 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6178,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u126 Z1535 126),(R Z7393 u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4797 u26 26) u76 76) u90 90)⟩,⟨⟨Z484,Z6452,Z484,Z484⟩,Z1871,Z3355,(R (R (R Z5083 u26 26) u84 84) u90 90)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z6758,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,Z2320,Z3753,(R (R Z5351 u26 26) u90 90)⟩,⟨⟨Z1082,Z6926,Z1082,Z1082⟩,Z2620,Z4224,(R Z5806 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6236 u80 80),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u95 (R u91 Z1598 91) 95),Z7506,(R u95 (R u91 Z1598 91) 95),(R u95 (R u91 Z1598 91) 95)⟩,(R u121 (R u91 Z3059 91) 121),(R (R Z4883 u76 76) u112 112)⟩,⟨⟨Z551,Z6532,Z551,Z551⟩,(R u7 Z1993 7),Z3441,(R Z5167 u84 84)⟩,⟨⟨(R u65 Z849 65),Z6795,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u62 (R u38 Z2362 38) 62),Z3806,(R (R (R Z5390 u26 26) u90 90) u112 112)⟩,⟨⟨(R u7 Z1132 7),(R Z7036 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2735,(R (R Z4306 u26 26) u90 90),(R Z5859 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6036,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1199,(R Z7093 u116 116),Z1199,Z1199⟩,(R Z2848 u56 56),Z4688⟩,⟨⟨(R u7 Z317 7),(R Z6308 u80 80),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u65 Z1704 65),(R Z7683 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z3198 126),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨Z650,(R Z6668 u116 116),Z650,Z650⟩,Z2177,Z3548,(R Z5240 u112 112)⟩,⟨⟨(R u91 Z961 91),(R Z6845 u28 28),(R u91 Z961 91),(R u91 Z961 91)⟩,(R (R Z2453 u103 103) u107 107),Z3877,(R (R Z5417 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6116,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1375 91),(R (R Z7255 u28 28) u116 116),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u121 Z2954 121),(R Z4771 u76 76)⟩,⟨⟨(R u1 Z398 1),Z6386,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u100 Z1794 100),(R Z7817 u116 116),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R Z3258 u128 128),(R (R Z5064 u84 84) u107 107)⟩,⟨⟨Z705,Z6735,Z705,Z705⟩,Z2249,Z3675,(R (R (R Z5333 u26 26) u90 90) u112 112)⟩,⟨⟨Z1044,Z6890,Z1044,Z1044⟩,Z2581,(R Z4088 u107 107),Z5782⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6190,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u126 Z1546 126),(R (R Z7442 u80 80) u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R Z491 u90 90),Z6484,(R Z491 u90 90),(R Z491 u90 90)⟩,(R (R (R Z1920 u102 102) u103 103) u117 117),Z3382,(R Z5107 u84 84)⟩,⟨⟨Z777,(R Z6764 u80 80),Z777,Z777⟩,Z2336,Z3760,(R (R Z5376 u26 26) u90 90)⟩,⟨⟨Z1105,(R Z6934 u80 80),Z1105,Z1105⟩,Z2655,(R (R Z4262 u26 26) u90 90),(R (R Z5819 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6250,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z7520 u116 116),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4900 u76 76) u117 117)⟩,⟨⟨Z561,(R Z6555 u28 28),Z561,Z561⟩,Z2083,Z3469,(R (R Z5177 u84 84) u112 112)⟩,⟨⟨(R u65 Z856 65),Z6807,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u62 (R u38 Z2368 38) 62),Z3830,(R (R Z5395 u26 26) u90 90)⟩,⟨⟨(R u7 Z1145 7),(R Z7051 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2744,(R Z4436 u107 107),Z5964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5980,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1165 71),Z7064,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u62 (R u38 Z2789 38) 62),(R (R Z4596 u107 107) u112 112)⟩,⟨⟨(R u38 Z267 38),Z6268,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u1 Z1663 1),(R Z7593 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3124,(R (R Z4914 u84 84) u112 112)⟩,⟨⟨Z615,(R Z6568 u28 28),Z615,Z615⟩,(R u121 Z2117 121),Z3503,(R (R (R Z5199 u26 26) u90 90) u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6817,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2401,Z3860,(R (R (R Z5401 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z6064 u28 28),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u120 Z1217 120),(R Z7133 u28 28),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u120 (R u104 Z2907 104) 120),(R (R Z4733 u76 76) u84 84)⟩,⟨⟨(R u71 Z330 71),(R Z6334 u80 80),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u100 Z1752 100),(R (R Z7746 u28 28) u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u126 Z3207 126),(R Z4982 u107 107)⟩,⟨⟨Z656,(R Z6701 u116 116),Z656,Z656⟩,Z2188,Z3618,Z5287⟩,⟨⟨Z976,Z6866,Z976,Z976⟩,(R (R Z2480 u40 40) u64 64),Z3882,Z5580⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6154,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z7296 u80 80),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u121 Z2959 121),(R (R (R Z4789 u26 26) u76 76) u90 90)⟩,⟨⟨(R u65 Z424 65),Z6408,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z7840 u116 116),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,Z3324,(R Z5072 u84 84)⟩,⟨⟨(R u7 Z720 7),Z6748,(R u7 Z720 7),(R u7 Z720 7)⟩,Z2261,Z3712,(R (R (R Z5343 u26 26) u90 90) u107 107)⟩,⟨⟨(R Z1072 u117 117),Z6897,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R Z2607 u116 116),(R Z4122 u84 84),(R Z5795 u107 107)⟩⟩,⟨⟨⟨Z141,Z6212,Z141,Z141⟩,⟨(R u95 (R u91 Z1586 91) 95),(R Z7470 u80 80),(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,(R u57 Z3030 57),(R (R Z4868 u76 76) u107 107)⟩,⟨⟨(R Z518 u27 27),Z6508,(R Z518 u27 27),(R Z518 u27 27)⟩,(R u38 Z1930 38),Z3390,(R (R Z5148 u84 84) u107 107)⟩,⟨⟨(R u1 Z814 1),(R Z6780 u80 80),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2347,Z3778,(R (R (R Z5382 u26 26) u90 90) u107 107)⟩,⟨⟨Z1123,(R (R Z6944 u80 80) u116 116),Z1123,Z1123⟩,(R Z2663 u116 116),(R (R Z4284 u26 26) u90 90),(R (R Z5839 u112 112) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6004,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z7071 u80 80),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z4608 u107 107) u117 117)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z6288 u116 116),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u65 Z1692 65),(R Z7628 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4930 u112 112)⟩,⟨⟨Z626,Z6632,Z626,Z626⟩,(R Z2131 u107 107),Z3521,(R (R Z5203 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6826,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2413,Z3864,(R (R Z5406 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6100,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z7172 u116 116),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u57 Z2938 57),(R Z4750 u76 76)⟩,⟨⟨(R u7 Z337 7),(R Z6348 u80 80),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1763 u102 102),(R Z7755 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z3211,Z5035⟩,⟨⟨Z696,(R Z6712 u116 116),Z696,Z696⟩,Z2207,Z3645,(R Z5299 u117 117)⟩,⟨⟨Z983,(R Z6881 u116 116),Z983,Z983⟩,(R u121 Z2535 121),(R Z3976 u76 76),(R Z5761 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6168,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u95 Z1485 95),(R Z7358 u28 28),(R u95 Z1485 95),(R u95 Z1485 95)⟩,(R u121 Z2963 121),(R (R (R Z4793 u26 26) u76 76) u90 90)⟩,⟨⟨Z440,Z6440,Z440,Z440⟩,(R u100 Z1859 100),Z3341,(R (R (R Z5080 u26 26) u84 84) u90 90)⟩,⟨⟨(R u71 Z746 71),Z6753,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2310,Z3735,(R (R Z5347 u26 26) u90 90)⟩,⟨⟨Z1076,Z6919,Z1076,Z1076⟩,(R Z2612 u116 116),(R Z4171 u84 84),(R (R Z5801 u107 107) u112 112)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z6226 u116 116),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u95 (R u91 Z1591 91) 95),(R (R Z7486 u80 80) u116 116),(R u95 (R u91 Z1591 91) 95),(R u95 (R u91 Z1591 91) 95)⟩,(R u121 (R u91 Z3048 91) 121),(R (R Z4875 u76 76) u107 107)⟩,⟨⟨Z547,Z6522,Z547,Z547⟩,(R u38 Z1949 38),Z3427,(R (R (R Z5158 u84 84) u107 107) u112 112)⟩,⟨⟨(R u65 Z843 65),(R Z6790 u80 80),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u62 (R u38 Z2356 38) 62),Z3801,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117)⟩,⟨⟨Z1127,(R Z6990 u116 116),Z1127,Z1127⟩,Z2670,(R (R Z4295 u26 26) u90 90),(R (R Z5849 u112 112) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6020,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1187,(R Z7078 u80 80),Z1187,Z1187⟩,Z2837,Z4644⟩,⟨⟨(R u7 Z314 7),(R Z6300 u80 80),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u65 Z1700 65),(R Z7646 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u62 Z3181 62),(R (R Z4944 u26 26) u90 90)⟩,⟨⟨Z646,Z6652,Z646,Z646⟩,Z2164,Z3534,(R Z5231 u117 117)⟩,⟨⟨(R Z942 u27 27),(R Z6837 u116 116),(R Z942 u27 27),(R Z942 u27 27)⟩,(R (R (R Z2449 u103 103) u107 107) u112 112),Z3874,(R (R Z5411 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6111 u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u95 (R u91 Z1368 91) 95),(R (R Z7200 u80 80) u116 116),(R u95 (R u91 Z1368 91) 95),(R u95 (R u91 Z1368 91) 95)⟩,(R u57 Z2948 57),(R (R (R Z4761 u76 76) u84 84) u112 112)⟩,⟨⟨Z387,(R Z6364 u28 28),Z387,Z387⟩,⟨(R Z1789 u36 36),(R Z7765 u28 28),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R Z3234 u31 31) u64 64),(R (R (R Z5057 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z702 u80 80),(R Z6716 u80 80),(R Z702 u80 80),(R Z702 u80 80)⟩,Z2245,Z3663,(R Z5309 u117 117)⟩,⟨⟨Z1032,Z6887,Z1032,Z1032⟩,(R u121 Z2548 121),(R (R Z4016 u76 76) u107 107),(R Z5772 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6180,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u126 Z1536 126),(R Z7412 u80 80),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4798 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z6456 u28 28),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u38 Z1879 38),Z3357,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117)⟩,⟨⟨Z770,Z6761,Z770,Z770⟩,Z2322,Z3756,(R (R (R Z5373 u26 26) u90 90) u107 107)⟩,⟨⟨Z1088,Z6928,Z1088,Z1088⟩,Z2623,Z4232,(R Z5810 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6240,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u95 Z1603 95),(R Z7510 u116 116),(R u95 Z1603 95),(R u95 Z1603 95)⟩,Z3071,(R (R Z4887 u76 76) u112 112)⟩,⟨⟨Z553,(R Z6544 u28 28),Z553,Z553⟩,(R u7 Z1995 7),Z3443,(R (R Z5168 u84 84) u117 117)⟩,⟨⟨(R u65 Z851 65),Z6799,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u62 Z2364 62),Z3823,(R (R Z5391 u26 26) u90 90)⟩,⟨⟨(R u7 Z1135 7),Z7040,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2740,(R (R Z4308 u26 26) u90 90),Z5868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6044 u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1203,Z7096,Z1203,Z1203⟩,(R u120 Z2856 120),Z4704⟩,⟨⟨(R u71 Z324 71),(R (R Z6312 u28 28) u80 80),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1712,(R Z7693 u28 28),Z1712,Z1712⟩,(R u126 Z3199 126),(R (R (R Z4948 u26 26) u90 90) u117 117)⟩,⟨⟨Z651,Z6672,Z651,Z651⟩,Z2183,Z3550,Z5246⟩,⟨⟨(R Z966 u84 84),(R (R Z6846 u28 28) u116 116),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2461,Z3878,Z5561⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6120,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u95 (R u91 Z1378 91) 95),Z7287,(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,(R u121 Z2955 121),(R Z4776 u76 76)⟩,⟨⟨(R u65 Z415 65),Z6392,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z7828 u116 116),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,Z3318,(R Z5065 u84 84)⟩,⟨⟨(R u7 Z707 7),Z6737,(R u7 Z707 7),(R u7 Z707 7)⟩,Z2252,Z3677,(R (R Z5334 u26 26) u90 90)⟩,⟨⟨Z1046,(R Z6891 u28 28),Z1046,Z1046⟩,Z2582,Z4092,(R Z5785 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6192,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u95 (R u91 Z1580 91) 95),(R (R Z7449 u28 28) u80 80),(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,(R u57 Z3019 57),(R (R Z4861 u76 76) u112 112)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z6488 u116 116),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R (R (R Z1921 u102 102) u103 103) u117 117),Z3384,(R Z5110 u84 84)⟩,⟨⟨Z779,Z6766,Z779,Z779⟩,Z2342,Z3762,(R (R Z5377 u26 26) u90 90)⟩,⟨⟨Z1107,(R Z6935 u80 80),Z1107,Z1107⟩,Z2658,(R (R Z4264 u26 26) u90 90),(R Z5822 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6252,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z7529 u28 28) u116 116),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R Z3097 u28 28) u64 64),(R Z4903 u76 76)⟩,⟨⟨Z564,(R Z6556 u28 28),Z564,Z564⟩,(R u57 Z2086 57),Z3471,(R (R Z5189 u84 84) u117 117)⟩,⟨⟨Z864,(R Z6808 u28 28),Z864,Z864⟩,(R u126 Z2380 126),Z3833,(R (R Z5396 u26 26) u90 90)⟩,⟨⟨(R u7 Z1148 7),Z7055,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2772,(R Z4556 u107 107),Z5968⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18698 ok18698)
