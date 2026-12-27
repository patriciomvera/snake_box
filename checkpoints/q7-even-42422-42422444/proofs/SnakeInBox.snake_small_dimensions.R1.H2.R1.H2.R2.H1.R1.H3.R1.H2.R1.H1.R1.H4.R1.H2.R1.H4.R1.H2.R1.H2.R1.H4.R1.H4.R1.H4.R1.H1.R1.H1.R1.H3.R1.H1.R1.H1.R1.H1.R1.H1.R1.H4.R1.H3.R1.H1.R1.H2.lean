import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s16953 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 675614717875765256) (lf 57349) (lf 57349)) (node (lf 7449485359) (lf 7453367408067613327408) (lf 7449485359) (lf 7449485359)) (lf 972894631594852500) (lf 3227975)) (node (node (lf 81000834017453136398098442) (lf 765688905285795852) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 104466155454634) (lf 15369789603) (lf 125351037157387)) (node (node (lf 954848892909928580) (lf 7453178242589612261398) (lf 954848892909928580) (lf 954848892909928580)) (lf 98530627489893313900199942) (lf 132507192058031) (lf 109963242962996)) (node (node (lf 10671579287) (lf 765703198936973348) (lf 10671579287) (lf 10671579287)) (lf 42336231399437) (lf 69826907979838) (lf 125358553464916))) (node (node (node (lf 1597587) (lf 7453232278088559411208) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 936859785516154954) (lf 1450033) (lf 1450033)) (lf 66526426865737) (lf 3342687)) (node (node (lf 1433759) (lf 7010555458514021908492) (lf 1433759) (lf 1433759)) (lf 12819308705) (lf 61029942616103) (lf 16643981319)) (node (node (lf 5972877321) (lf 1071957876451164182) (lf 5972877321) (lf 5972877321)) (lf 57729259987013) (lf 62129856913489) (lf 9371981916323250487348)) (node (node (lf 2886000675) (lf 12348882980) (lf 2886000675) (lf 2886000675)) (lf 7449731147) (lf 3227913) (lf 1144039658134208598))) (node (node (node (lf 13221568645) (lf 8781505937789120135176) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 909831585313407038) (lf 1466419) (lf 1466419)) (lf 122610245066955) (lf 1053928084040663068)) (node (node (lf 10805715085) (lf 7453160227091591118868) (lf 10805715085) (lf 10805715085)) (lf 15235342531) (lf 66528037642341) (lf 1144050654123114616)) (node (node (lf 8043618171440365453450) (lf 792718200034066458) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 57729796874249) (lf 2023651) (lf 1117002666804428872)) (node (node (lf 12416589961) (lf 1071957877524906022) (lf 12416589961) (lf 12416589961)) (lf 62127843434569) (lf 3244315) (lf 139653681234026))) (node (node (node (lf 13490069641) (lf 7010429357724455305228) (lf 13490069641) (lf 13490069641)) (node (lf 4228177943) (lf 1071975465952804952) (lf 4228177943) (lf 4228177943)) (lf 140202699612319) (lf 13422362631)) (node (node (lf 14161191059) (lf 7453277320681902964756) (lf 14161191059) (lf 14161191059)) (lf 117111747289283) (lf 129207784521898) (lf 109962706092076)) (node (node (lf 720662262378037388) (lf 909811794104107034) (lf 720662262378037388) (lf 720662262378037388)) (lf 972891882211803272) (lf 974935) (lf 116561923440716)) (node (node (lf 8633913991695816810634) (lf 891813892698193962) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 1080978823225868432) (lf 3244331) (lf 6272523563778688778248)))) (node (node (node (node (lf 548875) (lf 7453178234893030866952) (lf 548875) (lf 548875)) (node (lf 4228243495) (lf 909823888732012592) (lf 4228243495) (lf 4228243495)) (lf 48934106488855) (lf 3195211)) (node (node (lf 7526974222789667537028) (lf 972854491231846412) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 855786745484361882) (lf 1876069) (lf 14630838362)) (node (node (lf 954862087519248516) (lf 765694402843934742) (lf 954862087519248516) (lf 954862087519248516)) (lf 98531217821735768159698950) (lf 131407411994831) (lf 116560312827956)) (node (node (lf 14966579351) (lf 101166478606372) (lf 14966579351) (lf 14966579351)) (lf 13758980293) (lf 140204243271870) (lf 136353669906516))) (node (node (node (lf 872488965) (lf 6494019600652427411464) (lf 872488965) (lf 872488965)) (node (lf 1369155862660497424) (lf 972891881070067792) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 136903762026697) (lf 3285391)) (node (node (lf 1187857) (lf 891813890684928012) (lf 1187857) (lf 1187857)) (lf 12752191648) (lf 131407143526599) (lf 17046790270)) (node (node (lf 5972959241) (lf 7453376400973216923670) (lf 5972959241) (lf 5972959241)) (lf 44535120453641) (lf 62129789796432) (lf 109963645616186)) (node (node (lf 29140078338083) (lf 828755801064947750) (lf 29140078338083) (lf 29140078338083)) (lf 14027448523) (lf 3244301) (lf 136354072559706))) (node (node (node (lf 73735) (lf 7969885227341442498568) (lf 73735) (lf 73735)) (node (lf 12550840499) (lf 972885278631592004) (lf 12550840499) (lf 12550840499)) (lf 1794261) (lf 900814488306286599)) (node (node (lf 11879456905) (lf 7305604288900155785236) (lf 11879456905) (lf 11879456905)) (lf 42336097181763) (lf 13282196222757368004680) (lf 900805693153017884)) (node (node (lf 18143888236557) (lf 7453232287984164061210) (lf 18143888236557) (lf 18143888236557)) (lf 110514274869385) (lf 1859763) (lf 126457259802696)) (node (node (lf 12349390984) (lf 7674755353052736733222) (lf 12349390984) (lf 12349390984)) (lf 12396716465226540187664) (lf 3178785) (lf 9150621013826612281444))) (node (node (node (lf 221195) (lf 6272568601973985820684) (lf 221195) (lf 221195)) (lf 16711622837) (lf 1144036915530023070) (lf 13691314252)) (node (node (lf 12013756563) (lf 936849887495585812) (lf 12013756563) (lf 12013756563)) (lf 125907571875973) (lf 69826572574827) (lf 11543429164)) (node (node (lf 4228128799) (lf 7453250305681208459296) (lf 4228128799) (lf 4228128799)) (lf 99740291233317385788735498) (lf 2039929) (lf 128656551526476)) (node (node (lf 26941055131661) (lf 7453340383171314171946) (lf 26941055131661) (lf 26941055131661)) (lf 6107586627) (lf 3211569) (lf 7453151213295266594824)))) (node (node (node (node (lf 1204357) (lf 909801896485879816) (lf 1204357) (lf 1204357)) (node (lf 12819243183) (lf 909834889216999492) (lf 12819243183) (lf 12819243183)) (lf 4353827965996922093590) (lf 3178833)) (node (node (lf 81605370723245044590002182) (lf 6494019602851450667020) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 11732696719070832476190) (lf 55531914428452) (lf 1035947770391609434)) (node (node (lf 86871553228934) (lf 747680008495218710) (lf 86871553228934) (lf 86871553228934)) (lf 927851487757353094) (lf 140203773452463) (lf 9150566944242804670516)) (node (node (lf 1297054836638056464) (lf 972870983906312228) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 936861435992506508) (lf 3187075) (lf 14630469718))) (node (node (node (lf 1409392645) (lf 7453277314084833198088) (lf 1409392645) (lf 1409392645)) (node (lf 16174686383) (lf 1071975470918910040) (lf 16174686383) (lf 16174686383)) (lf 16644776136) (lf 3219847)) (node (node (lf 5435957261) (lf 7453340366678639755276) (lf 5435957261) (lf 5435957261)) (lf 1597507) (lf 1108012517094375590) (lf 1053968765970890854)) (node (node (lf 85232590831888008332066826) (lf 8191264178321450680342) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 48933703852101) (lf 16175186096) (lf 954873077937373256)) (node (node (lf 10773348923200854310916) (lf 855785095410728998) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 13893198023) (lf 3162383) (lf 9150639022727563657306))) (node (node (node (lf 1122439) (lf 8191264170624869285896) (lf 1122439) (lf 1122439)) (node (lf 12550824083) (lf 7969930297422576746566) (lf 12550824083) (lf 12550824083)) (lf 1745053) (lf 12080701492)) (node (node (lf 14027202705) (lf 828750302298767380) (lf 14027202705) (lf 14027202705)) (lf 46734412128261) (lf 61030076604459) (lf 126454307012636)) (node (node (lf 88521223397525) (lf 7453277323980437848090) (lf 88521223397525) (lf 88521223397525)) (lf 119311039013061) (lf 8121147495) (lf 139651399532616)) (node (node (lf 58827831877675) (lf 8781559997477323096102) (lf 58827831877675) (lf 58827831877675)) (lf 132505178579145) (lf 3178789) (lf 9150639029324633423974))) (node (node (node (lf 1269899) (lf 693631310845132812) (lf 1269899) (lf 1269899)) (lf 34638576050203) (lf 6913040483) (lf 14227767303)) (node (node (lf 5704491029) (lf 891794097059708948) (lf 5704491029) (lf 5704491029)) (lf 8412670170696942895236) (lf 69826438324327) (lf 136350985551916)) (node (node (lf 6375596059) (lf 7453340377673756033056) (lf 6375596059) (lf 6375596059)) (lf 129207314768067) (lf 16712122584) (lf 8855464088253328293964)) (node (node (lf 11812577450) (lf 7969903260431649685546) (lf 11812577450) (lf 11812577450)) (lf 48384216547396) (lf 3277119) (lf 6493929528659879837704)))) (node (node (node (node (lf 1204363) (lf 828753600028393480) (lf 1204363) (lf 1204363)) (node (lf 16040452267) (lf 909835988728627270) (lf 16040452267) (lf 16040452267)) (lf 5973401685) (lf 3162463)) (node (node (lf 1695889) (lf 7453250294686092181516) (lf 1695889) (lf 1695889)) (lf 17114325167) (lf 15369781444) (lf 15436177510)) (node (node (lf 1543675913) (lf 7453277321781414592534) (lf 1543675913) (lf 1543675913)) (lf 1035941177349128326) (lf 9372026984762365821102) (lf 131953475846196)) (node (node (lf 2617548835) (lf 855780690384781348) (lf 2617548835) (lf 2617548835)) (lf 6376005711) (lf 3318163) (lf 15704342614))) (node (node (node (lf 4630683653) (lf 972878683709308936) (lf 4630683653) (lf 4630683653)) (node (lf 16174686381) (lf 7453376422963449479230) (lf 16174686381) (lf 16174686381)) (lf 51683154083866) (lf 981870490002604060)) (node (node (lf 3288604689) (lf 909804097522712588) (lf 3288604689) (lf 3288604689)) (lf 13356277955) (lf 57731273498697) (lf 1117021359777448042)) (node (node (lf 120409073885339) (lf 720660605190799386) (lf 120409073885339) (lf 120409073885339)) (lf 48933166948361) (lf 811091) (lf 1026930672914841672)) (node (node (lf 15503581351) (lf 936849888703545382) (lf 15503581351) (lf 15503581351)) (lf 16040714439) (lf 3293455) (lf 131956831289446))) (node (node (node (lf 1122313) (lf 972852293282758664) (lf 1122313) (lf 1122313)) (node (lf 12349513906) (lf 1071967769371410506) (lf 12349513906) (lf 12349513906)) (lf 69825364451407) (lf 12483387450)) (node (node (lf 1812127763) (lf 909808493555646484) (lf 1812127763) (lf 1812127763)) (lf 97926681115943860034904068) (lf 131407411765419) (lf 9150638988642703196188)) (node (node (lf 88521223348365) (lf 7453367395972985421850) (lf 88521223348365) (lf 88521223348365)) (lf 972891882211819716) (lf 8523800663) (lf 9371999941716876279880)) (node (node (lf 90068884532267569981440010) (lf 7453277332776530870314) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 941365585509941392) (lf 3309863) (lf 9372063010803357253738))) (node (node (node (lf 42334217805837) (lf 7453178237092054122508) (lf 42334217805837) (lf 42334217805837)) (lf 32438948806682) (lf 7181459491) (lf 1117009263874179083)) (node (node (lf 117110136283283) (lf 909808495569223700) (lf 117110136283283) (lf 117110136283283)) (lf 43435608825923) (lf 140203907735787) (lf 9372026947921477763116)) (node (node (lf 10805829787) (lf 7674755349754201849888) (lf 10805829787) (lf 10805829787)) (lf 8634058124478159274122) (lf 2089087) (lf 9150666036628746534988)) (node (node (lf 11812577420) (lf 1071950177185366058) (lf 11812577420) (lf 11812577420)) (lf 14564368581) (lf 3227973) (lf 7453160220494521352200))))) (node (node (node (node (node (lf 155653) (lf 8781325793804024987656) (lf 155653) (lf 155653)) (node (lf 3154468903) (lf 7453376415266868084784) (lf 3154468903) (lf 3154468903)) (lf 52232775721031) (lf 3293511)) (node (node (lf 112711552868493) (lf 101164465291276) (lf 112711552868493) (lf 112711552868493)) (lf 104466155454618) (lf 15772475619) (lf 125353654517846)) (node (node (lf 954862087519248530) (lf 6272613643467817746454) (lf 954862087519248530) (lf 954862087519248530)) (lf 98531217785703672605851654) (lf 140203907735759) (lf 9150485879449511854132)) (node (node (lf 12819095707) (lf 101166210138148) (lf 12819095707) (lf 12819095707)) (lf 44535388872717) (lf 140204310388959) (lf 126458065109076))) (node (node (node (lf 1597603) (lf 7674593206973476683784) (lf 1597603) (lf 1597603)) (node (lf 1369121227842879504) (lf 972888582535184458) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 5973385289) (lf 3228009)) (node (node (lf 1695903) (lf 7453277316283856453644) (lf 1695903) (lf 1695903)) (lf 12819243169) (lf 57731273252903) (lf 16644104312)) (node (node (lf 2214764553) (lf 7453340372176197894166) (lf 2214764553) (lf 2214764553)) (lf 40136939708425) (lf 62129856913457) (lf 9372026952319524274228)) (node (node (lf 11476983971) (lf 909831583300042788) (lf 11476983971) (lf 11476983971)) (lf 6375989319) (lf 3326217) (lf 1117021358502264918))) (node (node (node (lf 10000375941) (lf 7969876220142187741192) (lf 10000375941) (lf 10000375941)) (node (lf 434227) (lf 7969885260326791331908) (lf 434227) (lf 434227)) (lf 122610245066907) (lf 1116978477548142603)) (node (node (lf 11879456909) (lf 693635708891643924) (lf 11879456909) (lf 11879456909)) (lf 14161633475) (lf 62129454227529) (lf 94568469331996)) (node (node (lf 8043618172539877081226) (lf 101165404815386) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 57730333745161) (lf 2023635) (lf 1144024264971305032)) (node (node (lf 101166882275464) (lf 7453340380972290916390) (lf 101166882275464) (lf 101166882275464)) (lf 62127843418185) (lf 3277083) (lf 136355548954736))) (node (node (node (lf 900799099506311300) (lf 7305577262904345001996) (lf 900799099506311300) (lf 900799099506311300)) (lf 64875347197974) (lf 139652943790286) (lf 13422362635)) (node (node (lf 10403111059) (lf 882806691967041556) (lf 10403111059) (lf 10403111059)) (lf 117111747322053) (lf 1071985919098699946) (lf 9371846803936382615596)) (node (node (lf 1302559) (lf 909815090625413152) (lf 1302559) (lf 1302559)) (lf 1663051) (lf 17114800375) (lf 13690912844)) (node (node (lf 8633913991695749628042) (lf 909828291207708714) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 5839167571) (lf 3260715) (lf 7453115184498247565320)))) (node (node (node (node (lf 548899) (lf 828750301493461000) (lf 548899) (lf 548899)) (node (lf 7449468967) (lf 8781560002974881234992) (lf 7449468967) (lf 7449468967)) (lf 47834326425623) (lf 3244363)) (node (node (lf 7527046280383705464964) (lf 6272640659568023879692) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1564735) (lf 57731139018789) (lf 14630469643)) (node (node (lf 712727) (lf 909809593067274262) (lf 712727) (lf 712727)) (lf 113812943986883) (lf 131407411994799) (lf 9150539922645040398388)) (node (node (lf 14966841503) (lf 855777391849848868) (lf 14966841503) (lf 14966841503)) (lf 112713566560397) (lf 140204243140798) (lf 139652204838996))) (node (node (node (lf 1409359877) (lf 828755799051681800) (lf 1409359877) (lf 1409359877)) (node (lf 11879702701) (lf 114361558171728) (lf 11879702701) (lf 11879702701)) (lf 14564360392) (lf 3309935)) (node (node (lf 1140957193) (lf 909828289194442764) (lf 1140957193) (lf 1140957193)) (lf 12752126112) (lf 135805726941383) (lf 1035953267949748324)) (node (node (lf 1269787) (lf 891795196571336726) (lf 1269787) (lf 1269787)) (lf 57730333745223) (lf 62129789796400) (lf 116560715481146)) (node (node (lf 29140078338053) (lf 7453250308979743342630) (lf 29140078338053) (lf 29140078338053)) (lf 14027448519) (lf 3260685) (lf 139652607492186))) (node (node (node (lf 188423) (lf 891787499989942280) (lf 188423) (lf 188423)) (node (lf 12148170915) (lf 1071964470836527172) (lf 12148170915) (lf 12148170915)) (lf 1794253) (lf 11543863340)) (node (node (lf 14026940553) (lf 7453178241490100633620) (lf 14026940553) (lf 14026940553)) (lf 46734412161093) (lf 13282196226605860044872) (lf 109961632350236)) (node (node (lf 15944730714125) (lf 6494019610548032061466) (lf 15944730714125) (lf 15944730714125)) (lf 119311039013063) (lf 1728691) (lf 128656283091016)) (node (node (lf 101166882275464) (lf 7969903258232626429990) (lf 101166882275464) (lf 101166882275464)) (lf 12396716465226405969936) (lf 3211553) (lf 9150639028225121796196))) (node (node (node (lf 352267) (lf 828744804203675660) (lf 352267) (lf 352267)) (lf 16711622837) (lf 139652943691934) (lf 13691347020)) (node (node (lf 1220629) (lf 101165002719252) (lf 1220629) (lf 1220629)) (lf 8412670172896167502018) (lf 69826572574823) (lf 1116987273641639980)) (node (node (lf 6375612447) (lf 7453277327278972731424) (lf 6375612447) (lf 6375612447)) (lf 113813212455107) (lf 8121139304) (lf 136353133035596)) (node (node (lf 24741897609229) (lf 7453367404769078444074) (lf 24741897609229) (lf 24741897609229)) (lf 6107586579) (lf 3244337) (lf 5682272789415183171592)))) (node (node (node (node (lf 1335429) (lf 999873890375467016) (lf 1335429) (lf 1335429)) (node (lf 16040468655) (lf 972885284000301124) (lf 16040468655) (lf 16040468655)) (lf 1777753) (lf 3211601)) (node (node (lf 1187979) (lf 828755799320117260) (lf 1187979) (lf 1187979)) (lf 12819325103) (lf 15369781444) (lf 1117012563684425818)) (node (node (lf 10134634630) (lf 6494019608349008805910) (lf 10134634630) (lf 10134634630)) (lf 8486430125394151096454) (lf 9372026984762366017742) (lf 125356405981236)) (node (node (lf 10805829789) (lf 93465468026916) (lf 10805829789) (lf 10805829789)) (lf 1695823) (lf 3227907) (lf 1117012562409111638))) (node (node (node (lf 2483134469) (lf 891813890416492552) (lf 2483134469) (lf 2483134469)) (node (lf 1450157) (lf 1071978769453793374) (lf 1450157) (lf 1450157)) (lf 1794139) (lf 810733704162213916)) (node (node (lf 2214731785) (lf 7453367388276404027404) (lf 2214731785) (lf 2214731785)) (lf 4765294659) (lf 1108016365720617126) (lf 1080990363735162982)) (node (node (lf 85232590957989897477251082) (lf 909809595080851478) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 57729796874309) (lf 132507124760752) (lf 116561655005256)) (node (node (lf 10773348927598900822020) (lf 882806693175001126) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 14966972619) (lf 3211535) (lf 136354743648356))) (node (node (node (lf 1237127) (lf 8781559980984648679432) (lf 1237127) (lf 1237127)) (node (lf 1482805) (lf 936857581124190278) (lf 1482805) (lf 1482805)) (lf 1679517) (lf 12080734260)) (node (node (lf 7674638256168252833928) (lf 7010483405318030360596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97926090784102505085681668) (lf 60480320979018) (lf 131951865233436)) (node (node (lf 10805813403) (lf 909828290133966874) (lf 10805813403) (lf 10805813403)) (lf 114912455598217) (lf 8121147479) (lf 9371972920119112007752)) (node (node (lf 90067113590792198824411146) (lf 1071947978162110502) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 132505178579089) (lf 3227941) (lf 9150666050922397696102))) (node (node (node (lf 1400971) (lf 6272586616372495335436) (lf 1400971) (lf 1400971)) (lf 32439015923739) (lf 7181475939) (lf 14228185172)) (node (node (lf 5704687637) (lf 7674755343157132083220) (lf 5704687637) (lf 5704687637)) (lf 8412670172895966150788) (lf 110621361578709332299202606) (lf 139649520484396)) (node (node (lf 4228112407) (lf 7453367399271520305184) (lf 4228112407) (lf 4228112407)) (lf 8043708269824413548682) (lf 16712122552) (lf 9150611993433217990732)) (node (node (lf 96768634470540) (lf 8191264189316566958122) (lf 96768634470540) (lf 96768634470540)) (lf 48384216547348) (lf 3350935) (lf 828744803935240200)))) (node (node (node (node (lf 1335435) (lf 7010510420318724866056) (lf 1335435) (lf 1335435)) (node (lf 12819226791) (lf 936857586492899398) (lf 12819226791) (lf 12819226791)) (lf 66526426882121) (lf 3211615)) (node (node (lf 1302667) (lf 7969759128750899150860) (lf 1302667) (lf 1302667)) (lf 17114325151) (lf 1876164) (lf 15704580202)) (node (node (lf 5972877333) (lf 909828289865531414) (lf 5972877333) (lf 5972877333)) (lf 1646665) (lf 9372026984762097385646) (lf 136351522422836)) (node (node (lf 2885984291) (lf 909823886718533668) (lf 2885984291) (lf 2885984291)) (lf 7449747535) (lf 3326211) (lf 16107044950))) (node (node (node (lf 4630814725) (lf 999900281473581064) (lf 4630814725) (lf 4630814725)) (node (lf 1450129) (lf 7674755366246876266558) (lf 1450129) (lf 1450129)) (lf 50033282596890) (lf 10469212171)) (node (node (lf 5436088337) (lf 1071933684510949388) (lf 5436088337) (lf 5436088337)) (lf 13624713411) (lf 66528037642343) (lf 1144042957541720170)) (node (node (lf 6862900449933387776138) (lf 6272613645666841002010) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 57729259970569) (lf 811059) (lf 1035937872303800392)) (node (node (lf 1035923583015338118) (lf 972878685722574886) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 16040845519) (lf 3326223) (lf 136354877866086))) (node (node (node (lf 1140924421) (lf 5682263784414951669772) (lf 1140924421) (lf 1140924421)) (node (lf 101167217918100) (lf 972891875701358672) (lf 101167217918100) (lf 101167217918100)) (lf 12913148743045081579550) (lf 1035930178205564986)) (node (node (lf 10134659219) (lf 828753600833699860) (lf 10134659219) (lf 10134659219)) (lf 112713432342723) (lf 130857656139978) (lf 98967589650476)) (node (node (lf 10805813397) (lf 7453376403172240179226) (lf 10805813397) (lf 10805813397)) (lf 936859236700815496) (lf 1040503) (lf 9150666034429723279432)) (node (node (lf 129205167038635) (lf 7969786166841337839658) (lf 129205167038635) (lf 129205167038635)) (lf 8855378520966094717072) (lf 3326247) (lf 9372063014101892137072))) (node (node (node (lf 80999653353768227677749252) (lf 6272613637970259607564) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 105015911276699) (lf 15504023779) (lf 1106006)) (node (node (lf 99516339626117) (lf 8781559987581718446100) (lf 99516339626117) (lf 99516339626117)) (lf 56629748359235) (lf 132507192090799) (lf 9372062976718496792620)) (node (node (lf 10805829783) (lf 8191264183819008819232) (lf 10805829783) (lf 10805829783)) (lf 1679437) (lf 69826438225983) (lf 14227783764)) (node (node (lf 3288719403) (lf 891813893100847152) (lf 3288719403) (lf 3288719403)) (lf 14564368533) (lf 3342661) (lf 7674521149379438624776))))) (node (node (node (node (node (lf 548869) (lf 6125012661583527231496) (lf 548869) (lf 548869)) (node (lf 4228243499) (lf 7674755358550294872112) (lf 4228243499) (lf 4228243499)) (lf 65427317923927) (lf 3342663)) (node (node (lf 112711552835717) (lf 855760899175383052) (lf 112711552835717) (lf 112711552835717)) (lf 104466155389082) (lf 15772442819) (lf 126453166162006)) (node (node (lf 954862087049461892) (lf 828750302432985110) (lf 954862087049461892) (lf 954862087049461892)) (lf 98531217821732469624815622) (lf 140203907735727) (lf 112162266251316)) (node (node (lf 14966579355) (lf 909818389160312868) (lf 14966579355) (lf 14966579355)) (lf 43985633099844) (lf 140203773386943) (lf 128657088397396))) (node (node (node (lf 7158066364012550996100) (lf 8191102041038283653128) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11216124826914795126800) (lf 999910180299456586) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 8120901717) (lf 3342697)) (node (node (lf 1695919) (lf 7969786150348663422988) (lf 1695919) (lf 1695919)) (lf 12416589985) (lf 61029808136231) (lf 16643981323)) (node (node (lf 5972959253) (lf 7453367393773962166294) (lf 5972959253) (lf 5972959253)) (lf 48933703852103) (lf 62129856716849) (lf 7822320309438543102010)) (node (node (lf 12013887651) (lf 130849266532388) (lf 12013887651) (lf 12013887651)) (lf 7449731143) (lf 3178765) (lf 125358956118106))) (node (node (node (lf 13221601413) (lf 7453376393276635529224) (lf 13221601413) (lf 13221601413)) (node (lf 3959857203) (lf 891820485338775620) (lf 3959857203) (lf 3959857203)) (lf 122610245001371) (lf 1116978478823964700)) (node (node (lf 14026940557) (lf 6125012668180596998164) (lf 14026940557) (lf 14026940557)) (lf 8338874188302428700867) (lf 66527500738633) (lf 98966515908636)) (node (node (lf 1286173) (lf 909811792090529818) (lf 1286173) (lf 1286173)) (lf 114912455614661) (lf 2023603) (lf 119860189937736)) (node (node (lf 12349472934) (lf 7453367402570055188518) (lf 12349472934) (lf 12349472934)) (lf 12396576851988690042896) (lf 3293467) (lf 139654083887216))) (node (node (node (lf 1138699) (lf 7453151215494289850380) (lf 1138699) (lf 1138699)) (lf 64874541793302) (lf 122610177917086) (lf 13422911560)) (node (node (lf 12013723795) (lf 891813891221798932) (lf 12013723795) (lf 12013723795)) (lf 125908377215173) (lf 1957999) (lf 954857684774584364)) (node (node (lf 2214846491) (lf 828753601639006240) (lf 2214846491) (lf 2214846491)) (lf 58829979623499) (lf 16712130791) (lf 1117004865827684428)) (node (node (lf 1417261) (lf 999900283755282474) (lf 1417261) (lf 1417261)) (lf 6107603027) (lf 3309867) (lf 5534689829625983565832)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7453205256490795139080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449600047) (lf 909831590682116158) (lf 7449600047) (lf 7449600047)) (lf 52232641372183) (lf 3260747)) (node (node (lf 7527046286980775231620) (lf 828753600296828940) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 4228341807) (lf 57181383442500) (lf 14630871130)) (node (node (lf 5838659603) (lf 828753600967917590) (lf 5838659603) (lf 5838659603)) (lf 127007083520195) (lf 140203773485263) (lf 12080300084)) (node (node (lf 8191210140627843104918) (lf 891806189405683748) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 114912724033677) (lf 140203706269886) (lf 9150639019429028773972))) (node (node (node (lf 2483101701) (lf 7010528434717234380808) (lf 2483101701) (lf 2483101701)) (node (lf 1450159) (lf 1071971072872398928) (lf 1450159) (lf 1450159)) (lf 16644776148) (lf 3252619)) (node (node (lf 2214731789) (lf 936849886958714892) (lf 2214731789) (lf 2214731789)) (lf 104465954111648) (lf 131407143297191) (lf 1117018061242564708)) (node (node (lf 50031738724379) (lf 7674755344256643710998) (lf 50031738724379) (lf 50031738724379)) (lf 48933166964745) (lf 132507191877809) (lf 9150639005135377612858)) (node (node (lf 55528894341157) (lf 828759099599880230) (lf 55528894341157) (lf 55528894341157)) (lf 14966989007) (lf 3293453) (lf 9150612001129799385178))) (node (node (node (lf 319495) (lf 8781541966586139164680) (lf 319495) (lf 319495)) (node (lf 12148170899) (lf 7674755370644922777670) (lf 12148170899) (lf 12148170899)) (lf 1794205) (lf 1116987274916986924)) (node (node (lf 11879587985) (lf 6125039689778361270292) (lf 11879587985) (lf 11879587985)) (lf 55530505183301) (lf 13282196226605860028488) (lf 10469687324)) (node (node (lf 18143888187405) (lf 828755800259641370) (lf 18143888187405) (lf 18143888187405)) (lf 114912455614601) (lf 135255098540210) (lf 131954818023496)) (node (node (lf 12349472904) (lf 8191264187117543702566) (lf 12349472904) (lf 12349472904)) (lf 132505178595533) (lf 3277089) (lf 9150666049822886068324))) (node (node (node (lf 614411) (lf 7453160222693544607756) (lf 614411) (lf 614411)) (lf 2039993) (lf 1144036915530023070) (lf 1117004867103031372)) (node (node (lf 46732801122323) (lf 7453340371076686266388) (lf 46732801122323) (lf 46732801122323)) (lf 7822338331541218279556) (lf 62129856897103) (lf 9150566939844758159404)) (node (node (lf 2080595991) (lf 909828290536620064) (lf 2080595991) (lf 2080595991)) (lf 129206375243971) (lf 8121139288) (lf 139651667968076)) (node (node (lf 26941055082509) (lf 7453376411968333201450) (lf 26941055082509) (lf 26941055082509)) (lf 1744981) (lf 3309873) (lf 6124994647185017716744)))) (node (node (node (node (lf 1597573) (lf 6272640657369000624136) (lf 1597573) (lf 1597573)) (node (lf 11745452199) (lf 107764488405060) (lf 11745452199) (lf 11745452199)) (lf 48934106603593) (lf 3244369)) (node (node (lf 1302673) (lf 7010528436916257636364) (lf 1302673) (lf 1302673)) (lf 12819325087) (lf 1876194) (lf 1144034161448697946)) (node (node (lf 10604437638) (lf 7453250300183650320406) (lf 10604437638) (lf 10604437638)) (lf 1035937878814244998) (lf 9372026984762366017710) (lf 126455917625396)) (node (node (lf 10805813393) (lf 1071950177184858148) (lf 10805813393) (lf 10805813393)) (lf 5436465227) (lf 3252619) (lf 15301640278))) (node (node (node (lf 4630618117) (lf 909828288926007304) (lf 4630618117) (lf 4630618117)) (node (lf 16174686381) (lf 130854232637544) (lf 16174686381) (lf 16174686381)) (lf 52232909840411) (lf 954848892238331932)) (node (node (lf 3288473609) (lf 7674755338759085572108) (lf 3288473609) (lf 3288473609)) (lf 5033730115) (lf 62129454243941) (lf 1117019160754192486)) (node (node (lf 85232590957989897410068490) (lf 8781559988681230073878) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 44535120437257) (lf 16174940336) (lf 9150539933640156676168)) (node (node (lf 1368103) (lf 891813892429758502) (lf 1368103) (lf 1368103)) (lf 16040714443) (lf 3244303) (lf 139653278580836))) (node (node (node (lf 1368199) (lf 7969930263337716285448) (lf 1368199) (lf 1368199)) (node (lf 3557179428) (lf 972886378143219782) (lf 3557179428) (lf 3557179428)) (lf 1826911) (lf 1116991671687872523)) (node (node (lf 1204243) (lf 7305631310497920057364) (lf 1204243) (lf 1204243)) (lf 97926681079912863791333380) (lf 60480320978986) (lf 136349911810076)) (node (node (lf 86322065875085) (lf 999900282681540634) (lf 86322065875085) (lf 86322065875085)) (lf 119310502109321) (lf 991351) (lf 8634112164368642523208)) (node (node (lf 90068884478223274941366282) (lf 7010555475006696325162) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 132505178546321) (lf 3211559) (lf 9372063008604333998182))) (node (node (node (lf 1663115) (lf 6493947545257412608012) (lf 1663115) (lf 1663115)) (lf 34088820293674) (lf 7181492323) (lf 14227767307)) (node (node (lf 46732801187861) (lf 7969903248337021779988) (lf 46732801187861) (lf 46732801187861)) (lf 8412670172896167501956) (lf 110621361574202983892762670) (lf 8855473077860397006892)) (node (node (lf 6375596055) (lf 7453376406470775062560) (lf 6375596055) (lf 6375596055)) (lf 8634004080183119200394) (lf 136905708208312) (lf 8855473095452583051340)) (node (node (lf 96768634470540) (lf 909820590197129258) (lf 96768634470540) (lf 96768634470540)) (lf 46734747664404) (lf 3178821) (lf 7231799291609604079624)))) (node (node (node (node (lf 1597579) (lf 7231871349203642138632) (lf 1597579) (lf 1597579)) (node (lf 16040452263) (lf 108864000032838) (lf 16040452263) (lf 16040452263)) (lf 5973401673) (lf 3244383)) (node (node (lf 1433739) (lf 765688909446594572) (lf 1433739) (lf 1433739)) (lf 1144019321196232862) (lf 1892455) (lf 15704612970)) (node (node (lf 2214780937) (lf 972878684648833046) (lf 2214780937) (lf 2214780937)) (lf 44535120453701) (lf 9372022478413690945710) (lf 139650057355316)) (node (node (lf 3422855203) (lf 972874282441244708) (lf 3422855203) (lf 3422855203)) (lf 5302214727) (lf 3178761) (lf 16643981398))) (node (node (node (lf 9463472261) (lf 1071957875511640072) (lf 9463472261) (lf 9463472261)) (node (lf 1974449) (lf 7969903271426765963326) (lf 1974449) (lf 1974449)) (lf 423388398255423514) (lf 10470121500)) (node (node (lf 5436219409) (lf 6272568606372032331796) (lf 5436219409) (lf 5436219409)) (lf 13624729795) (lf 62129454243913) (lf 1117024658312331376)) (node (node (lf 8043492070650799079562) (lf 7453205266386399789082) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 57730333810761) (lf 679987) (lf 1053952271081717832)) (node (node (lf 11879637129) (lf 999900283486847014) (lf 11879637129) (lf 11879637129)) (lf 1712209) (lf 3162395) (lf 139653412798566))) (node (node (node (lf 9740205138888510980100) (lf 6124985642184786214924) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148162708) (lf 1071971067906293840) (lf 12148162708) (lf 12148162708)) (lf 12913288357382577569822) (lf 1053944576715079738)) (node (node (lf 10403094675) (lf 7453232284685629177876) (lf 10403094675) (lf 10403094675)) (lf 117111478853827) (lf 130857656139946) (lf 7822320301741961707564)) (node (node (lf 10805813389) (lf 7674755346455666966554) (lf 10805813389) (lf 10805813389)) (lf 972888033719779464) (lf 7986798679) (lf 9372062992111659581512)) (node (node (lf 6862972516324592599178) (lf 792726999885283370) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1080978823360118928) (lf 3162411) (lf 5534653800828964536328))) (node (node (node (lf 81000833945388945089052676) (lf 7010483400919983849484) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 105015911211163) (lf 15772459235) (lf 704523)) (node (node (lf 117110136283269) (lf 693636808403271702) (lf 117110136283269) (lf 117110136283269)) (lf 56630687899719) (lf 140203907735783) (lf 102266661453876)) (node (node (lf 12819112095) (lf 909815092638990368) (lf 12819112095) (lf 12819112095)) (lf 44535388921925) (lf 69826908110942) (lf 1117009263874195540)) (node (node (lf 3288719399) (lf 909828291610361904) (lf 3288719399) (lf 3288719399)) (lf 119311307415701) (lf 3162439) (lf 7969669054559328321544))))) (node (node (node (node (node (lf 286731) (lf 828747002958528520) (lf 286731) (lf 286731)) (node (lf 7449468971) (lf 8191264192615101841456) (lf 7449468971) (lf 7449468971)) (lf 52232775720983) (lf 3162443)) (node (node (lf 6346382602072256233604) (lf 909804095509135372) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 102816283967642) (lf 15772442787) (lf 136348770959446)) (node (node (lf 7822230220957683957892) (lf 7453205264187376533526) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 98531217821735768226848774) (lf 140203773485287) (lf 9150503893848021368884)) (node (node (lf 12819095703) (lf 792726996127137828) (lf 12819095703) (lf 12819095703)) (lf 42336164282380) (lf 140204243271902) (lf 131955623329876))) (node (node (node (lf 1089541) (lf 8781397851398063046664) (lf 1089541) (lf 1089541)) (node (lf 11216124826914795126800) (lf 111063023288394) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 8120901705) (lf 3244399)) (node (node (lf 7600842271574581133446) (lf 882806691430170636) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 12752191664) (lf 4353927054535982596134) (lf 16644137080)) (node (node (lf 5972860937) (lf 882787997316579350) (lf 5972860937) (lf 5972860937)) (lf 57729796874311) (lf 62129454063665) (lf 900822185827434554)) (node (node (lf 15235113123) (lf 6494019617145101828134) (lf 15235113123) (lf 15235113123)) (lf 7449862223) (lf 3195149) (lf 128657491050586))) (node (node (node (lf 13221666949) (lf 7674737322161552801800) (lf 13221666949) (lf 13221666949)) (node (lf 483379) (lf 7969930296323065118788) (lf 483379) (lf 483379)) (lf 999919527894007962) (lf 1144000076588236828)) (node (node (lf 10805715081) (lf 6272586620770541846548) (lf 10805715081) (lf 10805715081)) (lf 1613893) (lf 66528037642313) (lf 102265050841116)) (node (node (lf 18143888236565) (lf 828753601236353050) (lf 18143888236565) (lf 18143888236565)) (lf 119310502125765) (lf 1859795) (lf 125357748158536)) (node (node (lf 11812520072) (lf 7453376409769309945894) (lf 11812520072) (lf 11812520072)) (lf 101553901283135817486237712) (lf 3326235) (lf 139654620758136))) (node (node (node (lf 106507) (lf 5682272791614206427148) (lf 106507) (lf 106507)) (lf 1515701) (lf 139652943790238) (lf 1117002668079775816)) (node (node (lf 14161207443) (lf 909828289731313684) (lf 14161207443) (lf 14161207443)) (lf 117111478853765) (lf 62129856929895) (lf 116559775957036)) (node (node (lf 2214846487) (lf 7453232291282698944544) (lf 2214846487) (lf 2214846487)) (lf 99739700883462732043010058) (lf 17114783975) (lf 119860458373196)) (node (node (lf 26941055131685) (lf 101166479114282) (lf 26941055131685) (lf 26941055131685)) (lf 6107619411) (lf 3178801) (lf 828743704423596040)))) (node (node (node (node (lf 1138821) (lf 765686706262540296) (lf 1138821) (lf 1138821)) (node (lf 11879702699) (lf 999903583229689918) (lf 11879702699) (lf 11879702699)) (lf 4353854988144777773078) (lf 3342667)) (node (node (lf 647185) (lf 7453232280287582666764) (lf 647185) (lf 647185)) (lf 8523341883) (lf 57181383442468) (lf 1026940571136852058)) (node (node (lf 86871553228934) (lf 7453232285785140805654) (lf 86871553228934) (lf 86871553228934)) (lf 127007486189767) (lf 140203773452495) (lf 119858847760436)) (node (node (lf 1318945) (lf 909820588183601188) (lf 1318945) (lf 1318945)) (lf 14027432077) (lf 3162371) (lf 9150666041026793046100))) (node (node (node (lf 4630585349) (lf 7453250292487068925960) (lf 4630585349) (lf 4630585349)) (node (lf 16174686383) (lf 118759604682840) (lf 16174686383) (lf 16174686383)) (lf 136354006204616) (lf 3187075)) (node (node (lf 3288473613) (lf 101164465848332) (lf 3288473613) (lf 3288473613)) (lf 12349472928) (lf 1108016365720846534) (lf 1144039659006836836)) (node (node (lf 85231410240267290920763402) (lf 7969903249436533407766) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 57729259986953) (lf 16175186128) (lf 112163608428616)) (node (node (lf 10773132750418740527108) (lf 7453277330577507614758) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 16040730831) (lf 3326221) (lf 9150621008329054142554))) (node (node (node (lf 581639) (lf 7674755336560062316552) (lf 581639) (lf 581639)) (node (lf 12550824099) (lf 7969903275824812474438) (lf 12550824099) (lf 12550824099)) (lf 1745101) (lf 954862086377865268)) (node (node (lf 14027071633) (lf 6272613642368306118676) (lf 14027071633) (lf 14027071633)) (lf 55531042086981) (lf 1925227) (lf 125354795368476)) (node (node (lf 15944663597068) (lf 7453250302382673575962) (lf 15944663597068) (lf 15944663597068)) (lf 119310502125705) (lf 8523817079) (lf 136352864600136)) (node (node (lf 1400875) (lf 909818391173873702) (lf 1400875) (lf 1400875)) (lf 132505178595529) (lf 3326241) (lf 9372063007504822370404))) (node (node (node (lf 1155211) (lf 5903651734897633214476) (lf 1155211) (lf 1155211)) (lf 1531963) (lf 1859683) (lf 116557561380948)) (node (node (lf 3557007381) (lf 7453376399873705295892) (lf 3557007381) (lf 3557007381)) (lf 8412634141899923931268) (lf 69826572574799) (lf 128654404042796)) (node (node (lf 4228112411) (lf 972878685319921696) (lf 4228112411) (lf 4228112411)) (lf 129206509461699) (lf 8121024600) (lf 8486529206778466173004)) (node (node (lf 97318390292621) (lf 7674755355251759988778) (lf 97318390292621) (lf 97318390292621)) (lf 48933972254741) (lf 3211583) (lf 6272568599774962565128)))) (node (node (node (node (lf 1597575) (lf 6494001586253917896712) (lf 1597575) (lf 1597575)) (node (lf 12819226795) (lf 1071964475802632260) (lf 12819226795) (lf 12819226795)) (lf 66526426882133) (lf 3342673)) (node (node (lf 1433745) (lf 7305676342096147333132) (lf 1433745) (lf 1433745)) (lf 17114325179) (lf 15369781444) (lf 15301959780)) (node (node (lf 2214780949) (lf 8191120063133374562326) (lf 2214780949) (lf 2214780949)) (lf 1035941177416278150) (lf 8855513644349823500462) (lf 128654940913716)) (node (node (lf 88521290514576) (lf 101166881308708) (lf 88521290514576) (lf 88521290514576)) (lf 5436465223) (lf 3260675) (lf 15435874390))) (node (node (node (lf 2483200005) (lf 936849886690279432) (lf 2483200005) (lf 2483200005)) (node (lf 11879686289) (lf 7453367415764194721854) (lf 11879686289) (lf 11879686289)) (lf 51683154083914) (lf 85771235803164)) (node (node (lf 5435957257) (lf 7969903243938975268876) (lf 5435957257) (lf 5435957257)) (lf 5033746499) (lf 66527500755045) (lf 1144040758518464614)) (node (node (lf 102814874558611) (lf 936831192845123606) (lf 102814874558611) (lf 102814874558611)) (lf 57730333745221) (lf 974947) (lf 13422477384)) (node (node (lf 10847144907794593103878) (lf 909828290939273254) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14966972615) (lf 3260687) (lf 128658296356966))) (node (node (node (lf 1630343) (lf 936823496263729160) (lf 1630343) (lf 1630343)) (node (lf 3557179412) (lf 7969930299621600002122) (lf 3557179412) (lf 3557179412)) (lf 69825364451415) (lf 1116991672963498036)) (node (node (lf 1812111379) (lf 7453205263087864905748) (lf 1812111379) (lf 1812111379)) (lf 97926681115941660810297348) (lf 58830449360938) (lf 139648446742556)) (node (node (lf 10537361557) (lf 7453340374375221149722) (lf 10537361557) (lf 10537361557)) (lf 119311039013001) (lf 8523800679) (lf 9371981927318366765128)) (node (node (lf 90068884532267570048622602) (lf 7305703380186586021930) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 1080978823360118984) (lf 3227943) (lf 9150666053121420951658))) (node (node (node (lf 1155085) (lf 828747003226963980) (lf 1155085) (lf 1155085)) (lf 34088820293658) (lf 7181459523) (lf 14228217940)) (node (node (lf 46732801122309) (lf 8191264177221939052564) (lf 46732801122309) (lf 46732801122309)) (lf 1630279) (lf 132507192090855) (lf 9371981911925203976236)) (node (node (lf 6375858207) (lf 891800694129475616) (lf 6375858207) (lf 6375858207)) (lf 8634058124478226456714) (lf 16711876792) (lf 9150621000632472748108)) (node (node (lf 11611226252) (lf 8781559999676346351658) (lf 11611226252) (lf 11611226252)) (lf 48384216432660) (lf 3195205) (lf 7305586267904576503816)))) (node (node (node (node (lf 1335443) (lf 7305658325498614562824) (lf 1335443) (lf 1335443)) (node (lf 16040583343) (lf 1071965575314260038) (lf 16040583343) (lf 16040583343)) (lf 8120901719) (lf 3318163)) (node (node (lf 1695883) (lf 8781415867995595816972) (lf 1695883) (lf 1695883)) (lf 12819308721) (lf 61029942616135) (lf 16107266160)) (node (node (lf 5972959255) (lf 999900282413105174) (lf 5972959255) (lf 5972959255)) (lf 48933166964805) (lf 1974385) (lf 8855473082258443518004)) (node (node (lf 6644080675) (lf 111063023042596) (lf 6644080675) (lf 6644080675)) (lf 6375989323) (lf 3211529) (lf 17046683734))) (node (node (node (lf 10000343173) (lf 7453340364479616499720) (lf 10000343173) (lf 10000343173)) (node (lf 16174686353) (lf 8191264200311683235902) (lf 16174686353) (lf 16174686353)) (lf 14967070923) (lf 1026906486276390940)) (node (node (lf 9731940489) (lf 828744804740546580) (lf 9731940489) (lf 9731940489)) (lf 14161600707) (lf 66527500755017) (lf 1144046256076603504)) (node (node (lf 8043618172539944263818) (lf 765696601867190298) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 48933703852041) (lf 64877763379250) (lf 1080973869248593992)) (node (node (lf 12416508041) (lf 101166210678822) (lf 12416508041) (lf 12416508041)) (lf 62127843434573) (lf 3195163) (lf 136355146301546))) (node (node (node (lf 13490004101) (lf 6272559594774731063308) (lf 13490004101) (lf 13490004101)) (node (lf 12349513876) (lf 8781650096957661364312) (lf 12349513876) (lf 12349513876)) (lf 105785658223678075989245982) (lf 109960491614280)) (node (node (lf 12013707411) (lf 7453250299084138692628) (lf 12013707411) (lf 12013707411)) (lf 125907571876035) (lf 130857655943338) (lf 900814489246040108)) (node (node (lf 10537312397) (lf 7969903251635556663322) (lf 10537312397) (lf 10537312397)) (lf 972891882211819656) (lf 974951) (lf 8043735291414593568844)) (node (node (lf 8633859947400709554314) (lf 8781442906086034505770) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1080978823360086160) (lf 3195179) (lf 6124949611188743929864))) (node (node (node (lf 81000834017446539126980612) (lf 7453205258689818394636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 102816351084699) (lf 15369789635) (lf 1138774)) (node (node (lf 810733704834072708) (lf 6272586621870053474326) (lf 810733704834072708) (lf 810733704834072708)) (lf 56630151012419) (lf 132507192058063) (lf 900818887292551220)) (node (node (lf 14966595743) (lf 8781559994178788212768) (lf 14966595743) (lf 14966595743)) (lf 44535388921869) (lf 69826908110910) (lf 119860995244116)) (node (node (lf 4228259887) (lf 7453340386469849055280) (lf 4228259887) (lf 4228259887)) (lf 14295802005) (lf 3211591) (lf 8191029983444245594120))))))
set_option maxRecDepth 524288 in
private def p16953 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x684026890b00662b1411281b1096a24ca2eec1ff13562524447806b04e202bc0f485dd03ad18064e4834d138d089e113860114eb098448a46019662068403581ff04e207642f085df0c5a18c42eb85e90c0202f413081a1009a00f405f81ff00a224b40318933069a06dc25189288c0307fc1308afb1215170e05f84ef83e216d2113c03d017e01444d58949121e012c113808f017a02e44e48967150e272c27785e10c5a18040318a7306360d344e289c708120acc18044ef84e201ac0ff84ee844f243c06c816f135609c403581ff044e11a60a2812f0b8618a42f184ee844f02fc0ff85b514ea07942ee4133844e04cc4e189ff12ae27a441f892303fa01a40d080b5023a04644b888ed01822aac0f284598bba075218cc069166904ce1138133135e26ac4108949121e01ac138816f01b20c6409a812f08d2051403581ff018229d422c8467139911662ef86310bde16cc22c4a7580d613be0ec819b13090c66138806b03fe0c62234c11d12cd0c662e186290bc6075c08e811903ca259c56f88dc8267089c026820904c2240448c87f9122a01a40b780b504e206840ec85e10bbe179431686310c3e16842e985d70b6617a42f785c5036e024424e8393026610cc18c893104520a4428f84ef0af224d428d80a108d10c6605a8091162a0e8c4968929068a2494017805d067624ca099c069026a04cc06a800301ae0514460804301fe094c48581e7035d0b262a084e0844f0b245978433063226bc4d588211292223c0ff806b04e2012405a816f005207a40eb85df0bca18c430f85b30bd217bc2d68091160601ec0a4896708b227340ff8291044e15e41df8a751391116605a804903fe024422c829086330984596890085f3015c18c42c9938627fc4ab89e9107e248c458804d03fa01a40d080b502da036401481e903aa2b3c2f085df0bca127431686310c3e164c2d085b30bd216b4006805d0122089403f82c905f20f0451b8a39068a28ea59ac13515d32ba40ec4b3382fe11aa2c6c4f90b192cbe5978949166309844804b2f80d205bc59689af1356243c44781ff04e203640f4813503ae2ba657485c2965b01a4104826112321fe448a886d016a09c40d081e9165717740ec4b29936e2c9e130891a8c1f17cc30745bd8c5e16f2592c62d0c62174c2eb85e9036206dc591c4b504492c86038818516212c7e0bd810e963b05ec0534ac9864e2b2255bcab703b129ce0208a729637086428e4b1983da02bc5564b17809a06da58ac0bd073202422dbc5b701212c4e06883ab014d2c4606883ad014d2aee55d807e961f17f42ce4b0d83ca088a585c5ff0c1318c4304437780ea0dda584c0c3014d2c1e066819686f301d41bc4b058ac214fa00bc01706f12c0e014807e8b2302d41ce8590960318441e34017802e029a2ddc5bb01212bfe04885b10c5e167402e438d812a026c1c64afd95a218522c8c32f0092164257dc1e704452be62d88090955f2abc0db438d871a02222f8c6290be12bde30f85e495eb036c5784af384261472578c053031204422fcc62d0bf12bbe06d8ad88c0b17cc3024abb95760242576c5b3012116fe13880910b7e04ba53dc091079229ec2d84aeb95a216a20e9c27103a52ba631485e295cf185c2f985ae95cb01ec571c5e50c3e16b254ac3e5084a0fca2dcc5b9012117762ee8a9504452b8625b856a84ef091c147827695bf03045554add875e029a56dc0bf0b692b660298187021d2b5e122825495ab075455bc091156e177a569c62d0bad2b4631685a08bcf179c1144abd8bbe2af41124a8f807e2a3a2d3c6310b4d2b3e035804d03422b140ea85d5159b18c42ef4acb809a2b1255dc5b10c5e16922dac06f007a021a2cac5b50121164604885b10b6a16442ca859d0c022aec02e4ac981220c0c2da8ac78c5a18022ecc5d90c3e180a562c1a1036d2b0e0c38ac180a6045255fc07b0446169c55ec6310bd117b603a83a9014d16662cc85ec957700141814aab80de05645554ab98c52170a2fec62f0bf916fe2df8ab78c6216ca09fc071027d2ad606d810e956716642ec4ab188e6134a557c5d9012216642dc414380e2038c0a14aad844602442f3862f0b612aae02180869553025c14e4aa78aae15fa552c07102852a8e2a7856a954313f42c44a9f8ac62a761368572953710a42b845818ab6160254cc5630b112a5e06782ae94ef0a0c142824f03bd211e11f8231014d103e085840e87c3085c0ee43d787ae02641f04779852e0a0a3bbc19702fa0a9a3bac2bd14ed1dce03a83b1057a0de23b8c26704b11dbe3b78771096a13043bb47718ef212dc3ba476f8ee61dc425d876e86570cac42a832710910cae54888570656211a54ac62f0bcd2a2604a809908c915d6544857495270264051819695230cf4192884a8623015c1884a8f80a2031c0314a8d84920962545c05707620c42544c56308c52a1e02880cf06ae018a542c17f08c92a0e063817b032d2a06063805106aa018a30cc62f0c3129fe06d810094fb0f142fe8a7b8c5e184253cc2130a3529de03a83b106e5119e0bf8196868b0eac02b834505720c4a231c4670146118a538c3ab14e129d60bf83ad08d129ce02880cb06a6018a538c34d07bd29be1b2843694db068c0ee4a6b86ca10ea534c553083e15b2533c787082e1e6a532c5550ad9298e0d182150375) (q (ReplayFast.packedGroup 6 0x13be10284ee83a701ac0e9460187320f222fdc4530eed17de02b8b128be7019c58145ef84062b3a2f2c33f15210176024805c825f01a4097407f80ce01fa0eac06b03a904c60348130826b01a409a4305809e0c12181c04f060501ee033807a8603013c1804309809e0c22183c04f060d0d9e036836680fb019c03e408180ce02020ecc06b03b10da603683688bbf18b431145d38c5a174a2ebc62f15f1163e317858e8b9b18bc30345cb8be618922e2c5f30c4116d62f986168b6717cc2fd45a18c3e18aa2cdc6290b99165e31885f6801b166c00645938b2e00322c7c58f00190c4e0b28312871b01141c644698aca2a6a1f0c07307c10dd60658a7086e701d41b9408d80de0232045c06f01150c5e03a8374837701540dd41e380e6078a0eec07303b9077e03981de83c301cc0f0431580e629b2031c05100c502260378088810f01bc043411180a6044209ec071027904ee038813a828301c40a042fb80ae0c520ebc057062d06de2b2857082b30af4545413380822a0208ac05514c5044e0ac81148123148c29389d11392087c56e402780a20e4c053821f13a20e6c1d28600800704cc00189c313fe255c4f481fd00d206842ee8971017229d42ee8971004e20fc09180db11d9009e01e80bf13fe17744b880b912ae05944f481a100d207f4026805300c62b040c48a3f004e16cc31885df150e0752013c091162a0e8c51d834d1471000e0998003004e044c4a889af13b2228c034816f041209c40d081d90bca187c2e281b7044e11a2089c1ff0bba044c4a48879129e24f403381e903422ba2089c1d702260bec417411383fe014c0d08b2b0225075e03481ff135620844b3888f04e202d40a4802903d2075a276c17b021f014c55a40278266009c4a889af13b201a40b78271041206840ec85e50c3e1714087846992d60c4c06d88e0862701a406b8147025d043e029817b021e03542d84027800604cc013882f0bba0bee4b4812301b6237a158c4850049036e06d822980a6044a013c003026611a402985cb004e202449e81230b6a232a013c053045216d4013422983fe01ac0d0827103b2177c31885b30bc218b42eb85a10b2605bc02680d709de051c40680b500560244562800d00ba0e4c24e82b105f60c6c1898974804f07fc03581a104e207642ef86310bde17a42d985e10c5a175c0b7804d00a61fa405a8091158a08a41488393093a147c276857911f6146c04b80a1004e043a2e5c0531042259c09188dd0b6b036c08945b1818213bc0a2819688d3177409941158182065a013c0d5002209c403581ff00de076427785df028a18c404385e91619000e099802712a226bc4ec806902de09c410481a103b2179430f85c5022a228c0db822712d602b40a4800303d6266a113c053163d06de03480d501b604bc0a588e0822b27641048069034209c40ec85df0c6216cc2f0862d0bae05bc0db896b007a02fc026805300c62b1450484a314060d3450280bb01220e645038189022906de029817b08d2043c0a280d509dd009e09981ff044e172c4a7806902de17744b480b9036e22640a485b5004e16c22dac899129e01a402680530b6a036c08780950312018c4f9898f04462c622dac89911be00c44b4894f029202e403485b1957e07b44c741b7929e05bc0ff803d017e25a405c894f00d201340298063036e036c087818913e6170c0a28223012216c431782ff8b920642111c399074627bc1a689ec836f00f4029898f033227d405f806300de25a405c894f00d2237c06b8037036e07942da8453011506de0268223155a17ac31685930ba6175c00681b1036e0bfc24589ed069227aa555c04d0bc22c942ef45cb83fe01ac0d085dd0b962aac43c893d03d22ba60ea85df0c6217a45744b2b81aa036c2778865965605240a38864965721fc0a588d69557068451e81ff00d609c40ec85df0c6217a42f0862d0ba62ba443f80af0006052c555803f11ad000e035827103b2179430f85ad09de000c03d4ae983fe2ba2555c14510fe052c46b80db01fe094c4b18033035d172e2e581a100d607fc4a281e7155607522e5c1a100d607fc0b7827103b22cac2ef86310b96068455581e712c602e40c84b2b817e06840a285b503ca2aaa57dc96d028e239a574c0b904452aae2ef86310bd2178431685d7007a02fc02681ff00a6018c0db8aab017a02e44bc8ae592fa0d342518974955707fc1114a3d83d2079c44345dd80a605ec08a44ef80d605bc1388ae9025d11a606384ee844f07fc4d5894902de09c41138967017209c40ff806b130a066c0f38b2a844f014c0bd810f01aa089a0ebcae503ad089e541806b08d104ce0998227138627fc4ab89e9124607f403481a10bba25c405c8a3d14eb22c40f4814903aa179430f85ad00f600cc4d14a3d92ae17744b88a87007a02fc0fe8051159e047c0318a3d069e29d45204a8783ce268a2eec0690bba22c44d181fd00d206840f481d50bbe18c42f485e10c5a174c0578033159e08940d884b51481177606381fd00a200f42ee89a300c6290405e81e714762b3c1a68a75894628e22eec03d018e06840fe80511346018c52081e7159e128c0ea8a390bbe0d343188a3b0bd2149c1124227844e26bc1308918844f089c2ee8a7503fe01ac0d08261120221b413881d90bc2177c31686310ba6175c2f481e9015e) (ReplayFast.packedGroup 6 0x9620fec51b0a32120c270409185660c02047c1c10007024400189fc8103044401083108007024400189e2806f0edc0eb402788fa1382001c09112a6009c0d081fd000607a40ea8af70b5a02bc035804d0122023c0b28149060a16e401b8081006a20d45088a7314420efc4c240038122254c04888ab011e02440018845106a048c08e822311cd0d1605c822395de246a05cc1a100d6047c511834f06ae289c50c89e91441024600180910172276415088a3135e080c4a8896b029202b44cd819983d618ba01bc029015600da05cc091004e088c0cc80b9129e06840fe887903d207544a28033155625820ccc0b9068a22640a481990066263a1c7c38300f906660fe89f5131e06640f6807b0b5216b42e98ad30b3206c45918b16868b0e3c0d0816500d202e40fe804d068a07a40a4803503aa2b3457680b903d206840fe81d515ee16b40408985077e0e121c7c1fd03420c141a2c887017217a2182c0b9029207a401b42238006088c150893c8447000c04782a112d1009e4a48027135502460018223012220c4182896b024604744708aef12310c16182838f1232046447040918446000c048882f068a237c1c783c112d11326021822487832bbc08e8914871f05f40894345868a048c4b44345860a046448a430582fa2b02112c0c502be0e3c04440918446000c18285c307820c1405c8225000602442648aef023a24cc5778043018a214c0d081fb03aa17bc4c285e1093a128c25e8ad1125201741a2802f12490f062cb80c10446000c2f585c30b2e03042f5822500060f0404848b585720c421e0c1650152068402688b515de047449683c1121522d604a8123023a2b0446045eb811e24f22cbc22300060c142cb85c39012048c4658aef023a24022cbc305044a000c04885970022010c56c8123023a23021e0c1fb00d6079c01681d5130a17845668ad115da0f0402e459789922bbc2cb811d1265165e57781650172068402681fb00d601bc08e892d0682149c4c281e501160dec4478393072e0e6c1cc8929126a170c49844c98246047456188c0860b088c001808f101224f40be811311962b0408c89008447088c18289af13b2080c01e80bf00c629cc18d834d140228244cd8a03091600ec25182b30bde2b2c0f285d50116165c1bd82d4860b088c01e80bf0bd626ac0fe806314e60c6c1ab834d13d627d44c789f113da00ec245819909460acc58b85d50bb6165c30285cb05ae0c1420b84c88bd7088c01e80bf044a2114031834d12c225144ad81e704e7128c2f74225804e2522111c003044626bc502806f00a202fc139895100d22764101804d007a018c18d8a09054225ac0b280bb044a0794045837b0bae23e2139c39904e6062c50342258406068402681d50bde2b341128aed03160e64503427387260e6c053821f1415089625084a3141627245014223800609cc4d589ef017a253c03481fd009a00f405f805100de018c18d89f5131e149c11281e501160dec150896902ca223c11185eb031627ca447c5d7160117ae1c9839b014e087c4fb4225833207f411285eb0ba62b4c58b84a313da0d244f5803b091606c2139c845129225740d080bd12c225142938272908b01640484459908a223a048c003004e023c0488459038d223e2dc8af703aa214e0f2815f010d21161c98399072e0e6c428884510a6170e0c58057111d11660af85c286270e641d1892d149a047c1a78a5684e7079c4c240918122025405f87e9022e27fa048c1a103f602440ea81e704e5024604887e9022e2b0c3fc4091851600f4031809104e7236408b8ac3121502460fd85e115a62b2c0d0855f0bc62ae405c81e7130a024408b831304e6098a047c08f016a009c4e8845903ce258a22cc1a100d61162459cad100b9023e013808f138e02f405787e3116a29cc45981a103f628f444381d5007617842e981b1091622e2310ca270bdd023e01381fb13a2203405f803d00c60c6c4e6808f017a25e4539834d12e625f44ba82b30946188456549cd817e06844b1897d03ce17bc4c289cd0a4e25e2513ca27094628624ffcac10ff127464e8800293d30e5c30349d1854207124e7c2b30605273601e8ae500c5272610f83b9014d271e0d0806b0bd211640f4888693870f4429a498583f62af40ea495788a6022a47cc6110789223e10f80a6812323e429384a311e60d3447740278122259c00180271042048c46e8aef023a243a013c09112ce02e40fd8003004e223c0f48149130a18be019819b006f01ec57181d4804f259c01e80bf017205940318037004e23722f4c06b03ce255a013c0bf00de07ec0358aef130a273c48781e70336012c0ea8acd0bd22bb411280270a4e062c4e489cd069a0e8c4e34037817207ec4c289cf03ce066c01b81d50bc22b342e985e903620894245862e812302444e149c5819e065a317c5270c5d270e4478985015e07a40358957833611623bbc1710bad02460488821000605f43bb811311b91dde0be81191582243a048c00302fa044c04888dc8c63174c2f0409180a20304037817d03f626144e781e7033600dc04881d50bc22b342e985e90362089424580bd0c5f271453989c88c5b052c311462b819e0f62314c3c30709189618d81d68c47035c27746218bb20c0a22cc1fb08b1187e0338abe8c2f019c55d4607809a2aba2c8c06d0b21))) (q (q (ReplayFast.packedGroup 6 0x9ce2a7856c844b08f415742118a0a029a0ecc0f5029d06be0ed84dc834311f424a419983b60a020c6c233054d062623984d681730f9421d4007809a180c5638ab30b2a001c58b40b380da0e842eb408f80de0304053408785720d1c18840818b4e17fa02dc2b7065e0c0c587805c80a7120c26d402d807a0222015c2130a5a0ebc28b4003800600ac48c882f005a25a4091811d11be036c48a402d854a278a015c003011e00ac054802d016602dc02d80ab00a625e443f896d04060684264893d0b32235c040829f12e1020606b827109de07640a280ef0bc2174c4b181af03ca021c008822880a70a944a982a5068a26ac455402d80062114160802b011e000c0168053010220d401580a9011e00fc031834d017225ac13940b9807e0892040c1c1101a02b426487e280a7068410881c100a60d5c0cc40538152018c01e895c805b0b04015800312a200b40e080bb109d00b60e0880c805702e422c802b127a048c465811d01b62402015c4590172023c001802b005a2bbc1df402d8006023c05c8459005a00ac029808101b60632040c10f0b86034410181a1009a020413889c703b20e4c57b85ad062604a408e892f12620e9c1d189351252084c29685f7069601bc1ed886d06f600a40a4807c80a71164001808f017200b4015805303120204189811d031204a449781a1040609c40ec85e115a60eb44998acb093a128c4c28928830f121c1584053821e170c10181a1010209c40ec85e30be2014c2bc829080a70eb4235402d8406013402985b102c6061c0c584a900d625e42f5859515a2258c4be802d068201722d8c0530056043c1dfc3bf0953047414f891a877f0a7c4b640538056036c01580530146170c10181a1009a020413889c703b217845688ad306260474496839712522b2c1df849d005e0be415c8924877f080c565805d093a189218cc02101be038417c8305895212ac2a64053821e170c0d0804d0102271c18280810b86014a189c261120d02064b8811d1245014e10181a1009a09c44e381d90726178c2f882910af211aa015c59906262b0c2cc8203034201342d8827103b2178456880530142062404080d7024600ac31684ef12fa21fc0a2897300b902060d082030b6209c40ec85e115a6170c02689c70726235c1df812911ea2b2c1a5849d03ad014e2e185b1138e0e4c13880d10b32014c04081230c5a21fc18c806f12f6029c1d3821312fd02062e185b1138e0e4c138859911ae04a447a8319077e0d2c040431995e2119406a843306310c4e02681a10406166456185990b8616c44e385d503120c4c09185eb92f20e644bd45d58726166402985d5024618b44bc887f073601bc061897f0426029a2eac3930b32014c4798313073623ec578821300322c245954313862623ca2d8c8ed024625c22ccc599120e048c46045998232047446b4459800620c4001808f068a0a8c22c430584c20c1222cc2a50b3228321a2c2a3054a28340d0834511b10efe47688f711de05bc1d189c6868b06841018b2711ce05ec06b85b086270e6447b4305925a0e6449840b9811e068400182c101722024406821110120c141018345044a0c4a182c84f060a20fc10183bf01860c4a1dfc203068a0594189820303420134035806f08b10d16021831390221f8a182c165034201344e3839910a2098457a87f88423253c45186228173023c00180b90c620324108803f0382018c1a68305062509ce43f896312fa25d40f58272860b03240e083048627080c0d08a27141a2b2c13889af0ba9084610181c10626032401e8063069a18840f2821115b50666473896d024a288a05cc0030382254c001808f0382066400180b9011d0c1601f8063040625b40b28344817302e40af80b903820c140ccc203115625b44cf814903310c16064803f03820c1205cc0c90c6202e40b0803d0423058411989568173032410181c1077e084405c831390ca1fa205cc3bf04060684026806b007a2b6c03181e503aa2b344b681650172214c576818703160c4c49843bf95f618ba160c00305820efc1518599107d0efe047820300062a3c2f5894512c226ac43c803303d60efc2f7848b094625641a4895a8bd7000c2f5808e8fd322ac0cc899e8bd72a3c0e089ab0bd60a8c10188b11346290401981eb077e17bc24584a3146e0d2451c45eb91c22ca2160c003054a20d400182a512a6000c04782a505820514151862f011d0b062f582a30fd1023e04788211392259c091811d11ba036c48742bf85820afc2a649c9939226da302c06b040a271c2dd800b0c0a0c024e4c2a5000516fe03582050b7d271e035820504e22ada4d7cacd03b126ae1198ade92e701bc19d832f12e625d41c685f69337114408249858696075a4b5c0ad1155257645580ad12d925464b680bb14411fa650681a111b1188e41f86230fd1253e3f48147101925261a78062923307044f1490b8732175a46cc8d9115523860d088ab09da236631688e6917314342c348a3853e20d2408c14903322042443c4f909bd214e028806b00de2b6c05381e507262b52422c631101120c615289528c6307044a9462f941a068427780d711cd17ae1198ada8bd3014c58e45c382de05944b84599854a13b4594408f811e26da2cbc295014d0f06108818b16210efe0cd81d50c6206c2182c089089e088e080810901be) (ReplayFast.packedGroup 6 0x13042b7479988ae1e62436c471096a1232434c1bb0391219e21585769073159425747b9821624822f2c4e909e21ee2195c32b0bc913be277883890c308cc0fc4339882e0ce242fc4eb154d08560bc80a68347068c10a81e290b7158c2c54857846a14d2408c3f30a7b14f412b4641816e19022dfc16f0b7d187e057861e899312dc408434386a2132218cc3b906310cb6019834286470c8c196438f81620e3a158c3e70561074e10281d28c0302ec30042b5872a0ad2429c18510111aa601886a8869b12d41a645f3815617ca18ac2150629214629c843a876f0edc043462d81e618b2427c5590af91fa62b28a9c8eb31524258475584920a0a248c2cf09210cfe19f875709ce1d6219fc4eb09d21d52195c33f0655179619f88570bca216219fc7e9067d00b605f802c909300fc53f42b5856a0df41b34515850e0a7216ac03b0666122c16a45138a26029428a484583b607c2418c1ff017a149c53d482f8c2a0f12414c419083e1e22408c5510ad5203e121853e901b0f941f84809888a04f23f9ca33144a13444f246a9829a02b403e434383da01fa19cc5530ad90cb61968a4306862912196c3390d510c8e191832f065a29223f4c32d065e0ca452d47e384062b2a3f0c84910860c8442c46a98676295219fc6a9067e0d0452a46a994a20d0c529469588f61252259c56709651a4615b83668abf090c2af468f84720aba040c08100f919fe2ab84eb0af9196641c811f0fe5193e08b87f28c97192c08e8123117d192e4688119120912ce02b805509fa12ca189c31304b1191e159831f060119061e2863f9166185201ec03d017e018a31cc2bb06e518ce06b814b026116e602581750b7118c607381108c47158c2b845ff89fa159c2c3449388f6124a174c24d01f2097216fc2df05d200922f3c5ef04f309e432c45e3897615aa164c07500e60b222cec0f10c59157e2af84750a7d148e2b38aa084f309e435385230cfd16461e185288a47016c2918591089a17842ce459180b616442f0c5630ae5164602d85eb013e027404d829d08d601cc0388955141e09c408589168a47016c04f809d013601c429184650b22158c14e859d12aa283c14785ff025a191a2cec68d08ae1aa22c8c05b0ae5148e02d8573013e026c03a80710a86158c235844684f3016c325852304f2112431e868d00de01cc038812d129a21dc0f5894284f3192c29182788a8f0b3c2464279848e155403a80730c7a19dc2a3844b0d1a0f9409682790d3a17842704279848e09e22a3c05b0c7a19ac03c867700ea01bc00e800f00e6224c0e8869d004e1a5c17982cf114d148e2288677098f109453243a1847a14d202dc05b0bde192a152c0f304ad0a360378073047207d2059c243016502d6121825680b7016c32c40b381de095a02dc26d0d4e17ac037807300e2099c2a38625054a0a8431185e304ce189415282a10c46027403a806f00ca01cc00d85e70166016c05a81ed10d2098444540b5922609844d3405b837606fc02d40b380de01cc4ea81ed1129016e24e816f051a0a3c02d889910d2224444e87e10096164405a8897095a227c29183a080b712740f68033122620a44ee89d9009602ac02d89d7095a277c05983a10b3a131c02e43a1874213ce27985a10b71179e1338625054a0a84311809d00ea01bc039801b131618c44848881131e261c0b7828d037606fc02580af132612744078591131a12b44ca85230166179a311c06f0c4609c43f1864e8c471a5431145478136024c0cb85468bc721cc4a581ed127d151e00c800f04ce03fc2f5807500e6151c31985e30c72074432080270c7e06b456b46398032003c07f80730c721a4445e4639813e026c03a80730c5e112431c868f12061a4608586368d1f045c48a843508ca245a2f1c07500e601c42f180270c82074447f88c7022e24ea2f1c63300e218fc0d688c31272045c47e454784da1a9c1338019001e03fc31081d10bd6027404d807500de01cc03887e904e21a7409685e3004e137c270829d0b0a151c24184470aaa1a44570868e8fd3006400780ff0c4201bc03887e91012219c08b886e901307ac0a689388fd301bc038885b03d6230a3f1c1eb03ce228234ac06f00e207ac0f388748c9f22140f4899884f3074413c463588e6123a310c0730c4218d40a4814b119d18d6310806f00e6217c0a3887a8c63262c4848261130118be31780f101de193a317c63301e618d2316c3e308320fca312c06f0032003c038899b02c1188e037807300e221c449f81e912811886037807300e221cc49d814d118d17fe14786948bef00a402dc39d00b517be039806f0bdd17c603a8073110d17be11981f48bc7178c469814b10f917ae00c809b0221178e0a3814910c11786237853e8bab011404545c389e22a9a13ac1d104e906960d281a70a9916c606883dc8b5b030c0f7808a8b3305f40534517819a05fc05344ef94260cd451444c987fa10aa248c473092112a608a81c6893310d41b34487957216ac03e445995fa0f1a11bc80309a21fe2041c237010607d20eac1fb0336079c0ea443d874a127c18143bf8302038e0718110875b056c154434d88e2123a17ac233055d0426136857682070424008810285d70bac00a82f4868f150424a434584860952189c54909310b0612482868563115c21e429f847a14c2148c2e50925)) (q (ReplayFast.packedGroup 6 0x11b219cc7af031312d427381888597107c3ca42c794d21e82158c847055d0616212841f0ef502e622880b881ef225437c40b981ee02e40c2878106721e520c2c0f7030a02e43d9424395ce0f120dbc4fd0bfe14c41e0852e831318d429581e7036d03de0c48345048603dc19c88950dd103de0c4834501ee090e0c287bf0f3a1c6c1f184730679062622681850312114c26387bf0f521bc4163876a8313113412487850ef61dfc1f3845303121d820c2c243017211343d28795030a118c165810b0f6a115c45e424384861bbc15888950e2d090e226818508a60ac41bb824307d21ba43b18365092211443bd43e988e615641f3845714de203c382424388e61c3c3c885590486114429f83e30efd06261b2818886ef0ddc37941898876228c0c44377912a1c721a2c709112a1b9a00bc075002d04e62f281390f890cf61218b04866f06b41a642cb877e08a400f825111610b1e1b2849084df09b415441b788e613520d4ca990776216a097c2bf05f102e622680b881d7108c20c8736817302e407581a90c46104c09784510e1e09bc384415781460f62075c2491182055c12e40b988a603ac2b480b90492114416388c10ce619a434481b70d3503b62a78a670ad903ae09780eb0e1e0ac43d440eb88a603ac05c86a3058d03ae22880eb025e0ac438483e501d90ac612482b0858f092446f82c708fe1252158c26b04b104ae1d4837681d7114c07580b90492114416587850f161dfc3b08365119e04ac15842cb81d60cf419b82cb0f7e1da43a5887311e50cde3a283370f510cf624087c68597114407580b904920b2c467812b10a21dac19bc54f11210b2e39788cf036f04ac42840eb88a603ac09784510e0a1d843b6876704920f9446787630256115c21c40eb825e11440db80eb0ef61e143c584370efd03ae19b87450596108c075433787ca0cdc165842307e10cde3a587510e6e115c53742c781f60972075c24907ee03ac12e41b78e3a1c0438b87090e1e0b2c1b2880d036e12c2152c26d044904be129812e84af03cc408425584860a92127c5450ae504be09781a90c46104c2298451089a093c0958337067a090c12b825509360b1c07986e70efe1eec1b281eb070d0cf63b0826f0ecd0cde3c287a704df0cf4406412f825e093e47684948273139c3de412f827204ac2288453025e093c13783370c5a1e4219bc3e514d610e422b876284df1db442887aa849f1dfc3b08a6b07ce1dea097c7850f4e1f041f2812e8357026423541a9889a02e605c871b0172114438480f786721c32076c6510ca6235c09588c10936093c12882de8173114c05c87a901ee0cdc3df83e5028a09bc3b586a50d421bc45378345048606ac0d482570f3a1014076433781ee2034163845111de04ac47a40f788a21e2205cc0b908a21dfc19c87908173114c05c887b01ed04be3cc843881ef114418d8145091209bc33a86710dce1e143b083650486155412b8255035606a4076853907d20fac26b858f03d617d416b838681db29bc29f8a6b02e211dc06b812e8173114c05c845111c203b438387030e1623cc38840ed817211444708a648173114c137814508a203b419b80b90ed61d3c47387a90f7e157c1658a6f0f8611542ff40b994ca1084439872f0e8a1b84330866306ca090c2aa83e50172095c12a8a6f0a7e035c07b81a902e211dc097433788a20cda19ec2c709350cde3b087890e661dfc3c2855506ca15b419b856a81db114419e814504de23dc3b5874f0f8e1a9435088e70f521efc47782430596156c537853f06ca0e1c1fa817108f211dc01880ed025f04bc55c859291ef1204532842110e61cbc3a2836509a61a543a4433d8ec21e243c587330efe1e141b285550ada2a8c19bc337067923d6476849691e70b2c40648ef8ed6239c3d48a6b0f7d233e47688b10026008c176849690a30f9453547bb8ec21dfc3c2836510a112063a887ab0902108440644818eda0b2c3a8447f890211fc467455f8f76239c2af87be91db152424088b091cf1ea41f2878887eb0fd43c448e18e361c042108708913b238444e841491c31dec3c4841b0e65237e038801b116110563a784150f3923064588877050d06162b1829711822a641dd84650136061246ec47509ce135221bc365086d236620f870c91af1c3c3828a6b0e2d234e141828500e6230a468c07100e60a12467c8c3004a04dc45848c7883e109c39b47c38f861ea2461c24f04a20092440c8811181062e14b82a8830b06140c5479794d21e5a460c2970b151f0e3e1876b0e9e0d9431448bf885204221dcc3b906210cf619e8384831702840c58a7685630ac43bd443787ce10da45ec26d123d22ce22b879c91630a1c141821703bd22ae2a48280829f03bc0a748a789021252301c26d047a07122d0c5a10c05228e09581cf050d12c62698714836b06d4258424184820a0243fc5450a9212ba07ac0f5059e21fa450c23d054d227e2978af30a69227620b84210e6d226611e89c287a30f4429748978ac6161a0dbc413036d22560d683449127151454e4491859e06241c381eb0921134e23a84f109a52246210856c911708d40f84885805a07e2440c5450ef121fe29e83f490fb0f8c16783f0810b02140fa443788ae10da43dc0f31529214642884d690ef069c24a487589762a8a439c4210e9521c6145857e90df) (ReplayFast.packedGroup 6 0xd9c18d832106f60bbc40e4261813a006c0dd809b003209842b186b502221a1c251849f0fda209c2068583104909862a08545013a006c0dd809b00e601c428a828904c20bc4184c07500e61382178c6b10d761974251828f103509862f5809d003606ec04f8073099e147413082f105e6128c35b828f0cb50bce40a84d1104d0bc641684d11081098604e801b037601d441f87f904c220820fec09d013601cc038855f00b607f42a2851483fb016c2af809d013601cc03881fd05e612ba0fec55f05e2027c04e807500e607f2179c5490a290bc618482f305e2016c2af8707013a026c14e828d05821fa433d8687081a204a184c05b0abe027404d807500e601c41a18309088d0d0e2af84808613152c28a42f18abe027c04d846b05e10bce2af846c85e301cc17885eb0fdd0bc62f5849d0e0e01d4037801d001e01c43f587dd0ffe1fe421a83a302e20adc1a1820703f6200c3f882f306ce182c3068ac715720c24181863308060c6c19087e50ffa1fd41fe82f085e71ffc03a87f900e21fac21a806f0fba0074007837b06fe0e043fd87f50a5a0bcc17787110d250d0e03a87f9056e01c43f583a3086a01bc3ee849d00ca0d0c1b4836706f60e04179866d0fe90d0e0b883a30ce21fec305860d158e2ae418483030c66100c19087e50ffa0d0c3fa42f38aca01d43fc806f0fba0074007837b07021fd41778a9b05e519c602780b11591120604f848080b7016c2b3466791a21bc22b3c8d1031a09e22afc07300e2157c02d818d050a09e202dc07300e20a1402d455f8abe159c2f086b900ea01cc41588350cce134441e46678ace01d441a8071100e1784356858509fa1af426186670e2219c434942c180e601c41604567852e016a2afc5670906157a388c09f01260074007844908960f74179835a8e0f1c1c3f486a688db027c04d846c8e0f1c1c353826d0e2119b600e800f0cda0bcc1b284490d251c462f08573013e027400d82c90a3a06ec385c84d0942207a383c09b00320444342810b0fed009e0398075004d1c0e0fb80c301111be60f78ada8de30a3413c46ef871a1b5a374ca7d03c1020605881e106fe0202372c37f0c8114162aa856a863f1414298403980720c7a368c52f0da214c2370c179160d1b7613388a0835305fc0bc888083170a5c0d4885b03162a622b0c26d0319062e2b0818a8da70384012455f8a0e12ba046c04301190eee1dd855e8da3225c1e08a988d9b076c14282810a9203a442984e088ab120c22a40078946001a2ecc5d90fc51a96055805c843308640f146a38756075a350c5590b151236166848c8d371a6c43146898d12217234dc8d502922322344c8c50292233233dc6ad0c9a06b432b461f8052187a32cc6590252047448e467581b204c2339c1a503b919c621a883a8cd30ecc31c43e1834a0f82134c2690aed199604a80a307b5198e2d985ae8c0f00fc08243b1958208a404a801100c500261d882bd05f1001e00383030012002c303463d864a0f122f2c41314c913fe1ca83c684d709ac127825889930ecc1b944bf82fa11f6063819688ef13ac42f852b051617921c6c38d0d8611dc369847d0daa2a8c43a84c10da21a54367447d8fd209b42b986d10a8a15043b884950d8a1b3c0d684b5134111de2bc83f50d9e08f41c6853508ee11f436584c90daa12dc25f86d0899309b42bb8357039911f625c84c50da21fa436a44778d862a8c36a826d0cc2073456d847687eb08f434a85350a62125424d83af08fa14741fa821d038e01041a9806287e70a14155817907e512fe3f4847b8daa29a4366438d846607c41c686610da90e3611981f103f211ec367863d00aa2a8c13984c90982131420986d10da61b2c14f853509fe270c10c83d5014e00b41c681c7095a0d7223dc2330af207c433086d51546125423d847d0da212ec25f86d30d960a7c29a83cf163519863f4826d022a0712328c0bd07322ab2327c2390555129625284a11439192e0248afe8c8f0e5c204864683c30e7415b8300834f07840ee81a709b50c7e159831f07de0b4a31ac4f90a6118b627c84dc8c470d8c26d460589b20c5a02ac67b00aa29a4351405584da015402881c88bff08e429845f7811207e22f2c221054d165e0d781db1155164e1728492865b02bc196416f82de1812288c03f00c5140e2b385110b110fce0678adc8423140c10843e587ca03c607883f28ac30a9c2afc2130a2d156614d8299014d135e04b80990a31131e05080a30a310c8e19187e0896302ac2fb4491884e1992240c09b08d511fe27b850103c511e60238104826f009409b88d288ef268445781eb13cd11ce325880b0c9e1f9a22ac4f709b910e60388073050d079e0f389db114a07ac4ce41e78872079c0f6889a887322240f489908847083c0ee4157812a055a1c7c035071d10860c18aa487d31e4c1f487a285870b0c1b9441b91661ea219ec09506790f6629a83d90a6109d615c840e848b091413a40e781ce153220ac327068220ca207c24b049a00921fac097013214721f8c3f507e10f661d783d8880b1db41b287aa87ef21dc0f140e181be03842a642938526165a1f8c41507e10fd61fa8421082e1b7a1fac6e508361b721f8c77d083a1cd21a2c56106890fae15c82fa802f0ed400b43e986ca1d921a2c45706890dde1338224868b0f9c207433d8132)))) (q (q (q (ReplayFast.packedGroup 6 0xecc1614307874a0c1a24cc39506fe0f14573807e89270c3443f43c9873614941e444918aa2178a243c3b50c091206034877684f7060c13d807287bf025405183de88db1c7422b870c809b012c026891080a3014401f86d288d71f543ed84b50f9d11962c483bb0b15100e463874e8787100c1e1445f873a2c2c0f041b18b1e17440d842778162117a096c12d04ed117e1bf83950c2d03c6077853d01e111562128760840b082410289a8834b15142a581a4887f039456c414181d20502178c0cf05e101e62288078836f06dc291439d873a1a42048c3970121084e03a821286fb00a4352406f86ae01ba0c0c15106f9050e0c0814282df013c0b741b7896606da083c321020d10f60bb857b09e5021613f8085118510e61f180f085e30ebc1784405846607c2201c4030fa613c43eb440389d213ac3e843c38faa1f6c27387d881d703ac399841d0ef504764b2890d023a206210dc21b037509d613a858a873f0e5c1e34389806a0b4c331807c855308ec157427585520a9c1dd858880af015c13a42bf857e0c421c3c013003e04021b9c3a906e50e161cf8498827b037409e437d81ba05e409e43798086022203cc79f089e1db42f280790f8e10a43a840798892104c03c87ab07ce1ef417e855d0216104203cc7c10dae0fe42278449092610143da82cd070a0e1c1de83c300f21f1442b86f2815b00d40568149090e04c218fc4f90b1108be117831e868720a41a184250ef50da62128782868720a43ce433d82f211f2184c239054d058632c816084c7098c20385808607107c13942f983b61382179c39902ee175a178c21f0b310bbe01f8948859302ec48541c18a26146c1da84e0805f00bc19a81c0826b00bc19a813484270ed410981fc85830e5c18e89ce8433136410c42a189b20de2144c58506790a1e1bc844b062d09c614181e284c3161c2a084da846f05ac11b4253873608342ca424f802a018a048c31d012106960d281e2816f02dc3254111819a17a2073c11101ca039a11bc39914f507f602880c9014d070605b805c837f02f429383c882c325bc4058121120904d605b863f0139041e159843c816b010c083409d86fa13fa039c0e9027501be065851080cb0324013c04100c500761c4843f0cd1006e11e81cc801f00ac32981350036007405a800f0032094c0a280ff013a019453284490036113c20f868d004e0d943354027803601cc0138683096e1a7422a8698804f009c34e406580ea01bc038886500ca24f40a68878826b094c04e801b026a189420f8636816b0274129800f00320414037807102c218bc05a406580ea01bc03888651195007609a801b00ca006c34f84c1003a107c341401d88261244172809f0126007422783dd09260be41ac413594ca006a04ec5ef026a006c04d8093032e01d403982790872234405c82970a920a2c01384e3013a13942a7857e826b026c0498197051a09e4057c28d087202e42a48308813b006c35f84c10d5d019620f84250cdd006e353801b013e00743f482f880b700a458786a48037006c015c2c10bcd006e0328657003602cc322401b828a00ac04d80190222016404e806f00e6006c02d862505420a8c0e581bb093a02bc4f089fb115207ec0f4861e815f00ac032807500de02bc48d84b110d502be085868680cb027404d807300e22a7402d85450ac61452015c02b0d2a02bc2f7813500e601c402d827904c20194143413580de21840e0807300e2159c130823d04f20a2c143824f0d821ad442f86bc815f00ac013809d013601cc038805b051604d405782970a2a151454e86b90d82170c35a40af80de07e413c406580ca151405741358d2a00aa032c09d0056009c04f851d003606ec38584a300c900ae04e8093001e006c01581350d5a018c0df86b5037612d435e82370cce1af437882c10cae0c6c00c800f038a0a84312864501fe03bc0fe4237826a1ab40df86b5096a08f435e41bf826a06fc11b81c10acd08de09a81bf00de01cc0f988d104f106fe04e809b00de01cc03882370a2a0a7410382c1037e06f40f9864d0cf626244cb81e91105098614b823304f108de14b85e6840f15143ac4135826a003c0498063013e09b42f085730aee15941648357113d07f603780710c421a2434d84a30fc6132c2e585da826b2a742b286990d3e12d434b402b83fa1c1c130802b00ca128c057ca9d0d69019604e809f013601cc03880650a36147418485490a2a199a032c09d003606ec03a882100e60bcc413849f09be1ac2015c09d003606ec03a80730af200ac032881510420bcc413839d056e127c10384f50d561ac43138887158e1acc261830280cb15e404d8075003201cc25186ab00ca0444057810b0fde1fe44018203073a0adc26884f50b4210f2057c07500e6130c35985f10d62042c11b87ee80cb128c342402b8056128c35586850946027400d81bb013601d400c80730222019408587ef0ff20e7415b85d90605019619384c30d66042c3fd852d038d00ae00c809b013a006c0dd802b02221fb2015c09d003606ec03a8821056e0e7403787df00e2201403988150af2013c04f809b00ca03640b68289104a161440d820504e2119421981350b8e2ae430785b706d202bc05884cf102e00ac411428980e220140b6807510420adc1ce801d001e103421a845f0c3a186c56386090602) (ReplayFast.packedGroup 6 0x6d20d1c1a304ce0c4a0dac1b50e9d068e00a8453002a114444e808907ae14f41a081a306660cd442c41a390aa0cec52d412d88a2114c175409f8a620abc17882a6811300542298377047a06541ec401584ce005202bc6fb0dda0d143754025926e0cd44934015802a0094200823b018e0aba012c015067e009400a812d01120dbc17282e904b22a3412f81cd0056092c02b840f0606108c1fe822d04760b841958665013d04b6096801482af0aac347412d8ae6081c2bb40fd8fb21b64396812d0f6103861948818804b005412f83ff002a009422781a3151a09e412e826901c20c0c19183a102ae0eac4e282b0804b005412c824b04be03f40d18a8d04f200941b783fd05720b84134826b06050dbe12e8269002a038422783d7151a107219fc44f06ee08f454984ba81c3038420141a383460052135c3d7065509761358430840f15141ea41b995260aba012c40f00490386463833e802b099c00a825904be15142a4803f01c104860de8206802b005413381cc81d726ec090890c802b099c0758233045a09740fb8259151a097c2a48423044600540dc836f10d102ae05b864b015622b21b7c7e9085e22741918302837305641dc84e2814f029c25084a3143d029e4da849f1381014e28481b900a60dbc053409f87b60ebc28a809f0a850ca64da8329137111fe0e084dc830f137426f8075030d0d065248a470682210a20ec4ef06050aae14682aa81d703ac2b4889d085e01141338a2e85db0bb41eb82b906550a7601080150201028604b80a1032d087e10f829c882b153c3a84263855e098c153440180c603f412f433f883a1e7212dc33f0e990096012825a81d7099c43380eb0daa1e2421c879c87e7287c4e084a31469091e1e1824687ab0fec12d41f9882a07e20fbc1f704bd0f26147885e848f144c518422b8ad2091a05ec0bd0791085605d822a830702ec10a413f830604fa1e7c31f0ea50da60ad83fb02050d6646883f2859305ac164422b872e18f210ac16b032107e650a8a1d063a28aa0fbc0470445069606d8229049a096a0d1c26704be03f410a8233034a068c1ac41f383f207dc11581e2834b09640e1803d00c607cc04b81a486b315640f942f78a1e12c2173c8a1047a14b2172c04704bd0b5e012825e83eb011428241b5808a15ba095c12b06b10616022856a811308cc0e6407985ee06d2022c5550ada01e4044818503ea164c02241c786d22992022c1f5008a155417281c684e303e42b6423594ce29920e3c4970ad9045601684a880f301e4532400d801a16cc16b408989820b2a03cc04501f101561d78518808b061422882e7030a01142278114808b061422782e7046a14d4173818503ea0f5402285ff08a208d4445855f08fd01160fa83cf07aa0b9c11a8553030a003c2ff845111160a4c280855f00aa09c40fc854b011201141bc8401082609cc03c4115846a222c08a81c68abf004c2fb42e7830a07d417282e70a1612dc3cb450b94d21e5216fc5490496093416f42e78a1611440c242dd85ce0b742074185830a299221ec25904be03ec20743a7874e10f2285c56303ea157c1bb82670dba08f40be850a84bb092c12e450b838a2a3428545638d2a158c2c0c55511b215b22b3c531054e14d417882ae8ac702cc36788950d85157e27e85230536003c11e8299083e14ca0fac8c714c9031606281f4882b105441b832f1435156601e81cc853b131c14e4553801e06da296c29d037207120e3c885038d03860708100897718ac29a449786d212ec53343dd839e101216fc2df092d029604b80a507b90c262d88a9707b90aae2ff885705e20c2202ac3af0a5a0f5402a82aa86c311e43038360835702540d5441f879e0f54053402581fa009220bc41f0f3d03e620f879a804b03e401242f383fe0bca181c2470e9d0b0e27b829e84c705f45548196848f154412382630e521124096874484c70b0c2a883030d91091e2a88a65082e091c1478555084a098c3984551863e1d422a7c74508ae1cda161c4510585142e0dc829c8a13142428580a6863f2a7c2a641a789f2069c18f454d8e9e1554201856c874b225436f41a7834e0e9229ec53d0e8e100c2a645178e8e145c260856b0aa61cda2a6c86f0e9d117e21a845e88cb0a8c2324543830e138a29ec5170eb5019603281c48a4b032403141fd838a07f40e4451d84da062a12ec38704b9145e534873e842b09243b8405580aa0852258c0550961119602a8464831701540c542f180aa0bc213ac05504e9021602a80848a2b01542f644ff80aa1a8227ac0550da1084602a8210877701541dd43f380aa0fca09bc055026d0a4e02a8292881f015420742b180aa0ac216fc05505bd134602a8516811f015404743e180aa2c821e0c055108d029e02a80a6804b015401242c3913a299210bc1d109a9069e10b81a705860f821d2c88709a218b2130c05509f214bc31a85f104c2136c1e08541063d0b0e2a182c3074a22e2279c2cf10d90be60ed88ab05f10946128824901fd061e02a818689e3056402944d1890a1322265c4f9053d105e39384170e4904fe13e813e83a700cc0f5819b00f62b8c0e944c388260422169c2b305a5126e260850485cb0b9424d44b38a9a09fc33944b18ab209d2148c541052112be1bf85f2842b01c410a446d88da1c3a188c2b90692026418843a58882)) (q (ReplayFast.packedGroup 6 0x64c22680f90e761d0c39f84150cfd064e05986c8830f12443a0416d82c2015c39c416382c2068439c416182c20c0c07c831f0e86156c39d81630e7e13ac1a681ad04da1b7c438818c82c705b40d6816282db058456b872682c71b7c0abc26d02ad05861d281610e7a07d43a08561051603e439d831f0b861d0a0b0c0f90e76197c011874102be1cfc1a681ad0dbe08cc422415f84da005a07cc7e901f104ae00186fe81f31a540af812b09ee03e2095c695025603e424180030dfe1ce418181af0749057e28b8740825703e424184f1107103e63f48741008a0c7c551874281ef0c741cf40ed83ae0bec04c824e811326d41d189bc80bf11d426a405395d60df2011c505008a12dc0118053058611440e340538a0a130407c8a6480a30a2c42f402380061554011850500a20114262800f00a6130413840538472215c2ff89c3079a0f4c27d822b0526076c1ac405180461414028844f00460114262831f00a6130411a405389f20f42028c023089e141402284c50982008c2b4848900a61f1444c82c300a1014e28284c101da014c2b4827311c222541f840539132008a026c5cd11f100ae02681f28047015c28580f70046017c095802b00a5017e07b80530046017c015c02b0a09017e044823d09fa148c14b829b04f214cc213841f063d008e02f80f70006141402284c1096e008c37a88950e3d0506238815e82570a340db405381ee015c2b780450046014a07bc05701ee0b1c1398057059603de0b08045096e13040b1812b028205b416180f682db12dc44a86f6828329940b084c1008a050407c416394ca058402284c102c60b0c07c4163896e000c1c680b30e290586551841714c9057e0d6848e82830b0c02f412b80061c8c161872080bf08cc02f8860800f1214003412185222a6a08ac20d074d021605d823680e301c404240ad82ca02b2011c2610c6a13e411c8231047e14bc28a829b0b1216342a283e108c21de401141138162126207ec5910c521394311404d8086013207dc475042d01360268379012e078a044c2990a05017e08a81f080af06840fa405588e2129a011c4f900aa150431684db09f218d4297842300460dca02ac4f9034e161a029c5550ada03e424d82ca80a31d5c3ae84b7079d013638181f08057130407c4017847a159a003c36d09c1000e1338015151a097c12c802b0a8a1524125805500a2000c1bb823d0dba05f40e2821b05ce13f4249400384ce097c12c85450056015400a80610006001c25882af02b606e2003c00304ce097c00b800702be2182003c267000d005e00b844d04ce2a3400181c5062a005400b845104b215142b98343085a015402f802b05be092c12680530376013410e818680a7099c54681c5062a097c12c85450a92092c0158051002a01842b9830d10fe014c263821f03ea0ab408981e700ad014e0298193055d005e1338003000f2a34131400384ce097c12c85450a92092c015805500a20054030857305be09342a58a8d037a08b411981dd01f6000c228801704ea12c4577820b085a0d0c517844d008a0c2c1c9831b0842022416282db06a617543b7800707d203f43c7887d0f9903f607e83650dda0ce43d640fd8f1a1f4427987ca800f272c4f8895f116e293c4978a57040605b4058800681130aec1b5812a802f0054001845104ce096402a825f0a8a1524125802b00a203ec2b98017085a0d0c5178045048d01361a1842d0a26118c0da8343085a144c0d14017802a099c12c805504be15142a4824b0056014407d8a8d045a08cc0ee847e8007099c5468259049608b411981dd04be15142a4802b00aa014400a805f00c2152c11182dd000609d414d84b10616082c22482c5002e081a001c2670056005402a805f034a096412f822305ba08cc56d85450a92092c02880fb151a08b40ee81bd0ae60b7c2a58121089e1124231814108fe07040fb812b058a0c2c1ba81fd02c6000c022846b01fa106c3f94003809a000c1e1808902c1000e07c84170006022427584e90f6d02264e98a5d149626944fc88bb011200ec0f582768007000c2748a588257002409541f788c6068c0dac045078611ac20d8a5e834729842b783c28243005413382590a8a15cc015805500be069412f822305ba08cc2a4824b00a203ec546822d03ba018416f854b05de0b141b1847f0a26048402283c308d606d455884d30f91058607e8ab10f65048600a826704b2015412f85450a92092c015805101f62a342b9822d04660774209847f0a2615bc0d140fb861a048202ac2670036099c0e6801504ce0964015822d00aa114421e80fb0a8a15cc186887f085a0d741af82db075e16c202ac267045a03ec00a826704b215142b9802b02c211941168a8d049608cc0ee8549039201540fb842d06860d7425684dd03ea1e7437784390f11058611d822d04ce09642a2802b002a03ec0b084b105ee0c3c43f416184ce069402a842d02c10156133822d01f6096412585490a9600ac00a82d705ba0c341ad887f058a01541d7836d0b61082e2a485450a1a161c1d984e2840f0ecc2c341b58f721e8a0d1c3c3146903ee12c81c9049606ea044c20b040627e2012c0251001005600a826704bd00561338089002a03ec54782a900c5022600a8089025b1144215408984d2005422981a3002a04b4228889d0112068413382e505da) (ReplayFast.packedGroup 6 0xc06f80ec800b001440c8009137603ac093803911b5007601780d113720dfc4db8383003a26ca01cc095021d0016017819901a226e40548095017e031c4468965000a26cc1c18039028a05340a488db128e062c09e89b708660e5402682b4807302fc44680d1137200144d98383019226b40cc80a9071e16bc2da81290795001600283111369001605f888d018e259400489bb005e03444dc80a9007226cc002837b06fe26dc15d8669025610cc4a3814902ca018409880d501b22bc448640618b7a0bfa002c0d113720e5c0638965017e223400489bb005e066404a82150c2a184c56386090b4e1aa446d8061000a0c04204810f1219018605f888d018e259435488db0152025403e8061028a05242198045827a251a01cc0c712ca02fc446819901a226e40548383006a085430a8613158e17e42d3864705a600e403e890d07da236c0a28848801300bc06889b9015200244da804f072e011444680770192031c4d68965010626cc1c18035010a26c44df852701ee18543098ac70c12169c1608061014e10cc1444085818e259406489ad00ce066406889b9015207fc0b48129111d020e03b8355019226b40cc80d1137226fc29385350e9901de0228819111a06640d3802f0126026404b807712ca13444d6861501a226e400489b5072e06640894077831e00da030c0a9012a1aa403e839d0349011601780bf018200de4b281871031002600480831119002604c802f137e0edc4d9819901a226e40548383006e26b406680c912ca2064030805d13820114004812f136e160c04e851f14f101761cd80f8808b26cc06889b9070601dc4df802f012a0c1402e839103562a242f085070866110c02289470eca18c4056810d121901864b286130b4e04fc0b6405d88822a2201bc02f076e26cc06889b9070601dc04c89bf033208842938037069e2064069805d150a04d41cd89b7138200242208304806f00dc15f874d095614ca02ec19901a226e405489bf06fa149c22c40538332014c2f9402f937a00bc4da8083111a01744b280c7010a01844db4085818e206401480bd01a226e41cc81990c8203344d68067009e03444dc83990152026404a837b070606a44d989a9057607ec18b84cf010a2b3457b8aed0b7205c448680e3128d02160ea898280bb019c02780d11372066402e808502c2206406481291359017605e80d113720e640cc8161103203244d681ff03f626c44d4805d0c2a184c56386090b4e06bc4db82b706fe07841c28367081a251c219890d04fa050a0d7c0d1137206a4196898283530dec1c18487057626ca0b0c059031e02540b040bd938202f44d680c9019a064e04a8162817b019c02780d113720e640cc80a9040202f430885d7090205d60ba81928253149c4df4083818602fc0e5402f81a226e44de83990252020c4db82bd0352223405f80c3103226b410081fb00ba27044d48615090e2b441c5802e835326f40948083136e0af40d48819019226b410081fb138226a424384d908961dca0d4c0d113720e640d489ad019a259409f812311b506a60cc805d0c2a069e568837c827f016404a81a8810703444dc8399012a069c30a861315a218242d3813f135a030c06680c9111a25941bf86a9010506a6087811c827f066406889b903fe07ec4d889a90352223409f89b306fa0c4440c413f856a0e3c2198435028a04fc4a341a9817e030440c89650246047457788da805f00bc4d941a7833203444dc80a9078a0dfc44680c3022626b2094c0d1137226f41cc81990002223405f80c3018226b40898819009203444dc839901521844240811d02230efc4a3405d8332034408989b8800303444dc89bd07320664054809900ce0004486804b02ea175c2dd86110b8a0f141bd838306fe26cc4db87750866116c20380871375000606889b9137a0e640cc80a90132025c049800112ca031c0888819135a00a402e85a30b6a044e0df89be80c3206401480d113720e640cc86e48003019c06889b9137a0e640cc8129059201240008819019226b403089b7022605660f6898280c3012440c806102b104a60cc80d1137202a404c8611078a0e0c1bf89b3136e021c0ac89bb069204a440c419981a226e404c831b033226ec1988325136622d44da41a591b6062c4db419981a226e404c8199137e0ccc04389b2833303444dc89b5064e26fa0c9c947077e24320c5c1450292251c06e880881a3032c06881ca830f04740918af511b5020e041811c82db1aa446d416392ca20640b0c11d0246020e08788da80e31fa43c140078332076c2cb82f90d9a001c2a2828501060ed427f8a7900e104ae22284c881db0ff423c402582160c6c09580ed07d60bec351802104520092095c92b0bba036c1d8897711e2048c42540fb8e3212d438940f98a420f1a062c12b032603e439d81870e4e031436f81610e7e0a7c27284f901f61cf20b0c19302c22a7c3a0416181f2124439d40c5818a05b43a040c5830e064c0b087390cbe158414d829902c6062c39f823909ea0314108418b81f21cec0b1873d08ea139c1ee84d4818b14d41fb80c4830f069439f819301f21cec32f81a70316061a0d3c1610e7209b402b8740834b064c14b865f034a193c2ff88570352033c10841a582c21ce40c981a3852e08f414f8535114e08bc31a81df06b1064e0b0873907ea))) (q (q (ReplayFast.packedGroup 6 0x644db80750a2a0ea405283c1013d00664dd8011111a0e043af8455086a1dac2ba89bc802300144b2815d000a259400081970022006440c4011801626e40028965007a00b41ab80031376113c0818a8311b6046c486400b800a2594000800b0022007440c802d15b608cc2fd401d802200144b28001032e002c00cc00512ca05f40bd890d02320a9c4d588da8023002c002815d12c9003e46d81190bba2432005c00b1366006400780a3003a20640758087111a00144b2800f02f2251c0bf89bd136a00741de80e1003224342068021136e002c4d9881901d6046446d83fd02fa26c40e2809b0022028c02580b100ce26fc00f815b1362251c0818387053a1d541438219099e05bc4d4401d800a2594007817d136205fc4de8179128e028c00c890d0096002c4d9888d0162019c00081330082018c4dd89bf0006260c18d83490236101c4da801f11b6007408182e3089218e44db802186fe117a00ec033014602c40a2844d0102074c4db89a905760a82007c019121a071400589b3111a00144b2801d137603ac08d881911b62a3c4df831b0692003c15189b0801f26d4204800f0022012c058806702e600844de83bb1382029c1298ac7060d00864da80b100ce007c10989b706fe1ba200fc9c1014e148408a401d838a00144b28019121a000400589b3003a206408c88db05460eb40cb4019800a17744b2400d937603ac09384ed11b5002e0058333137d002e0e4888d001600fc4c188db137e122c1c180350032174c2fc82d5001a0b6200cc00512ca16a41c7814502960cf44a3400b8002018c4468383006a02c44df89830916002c4e0852100ba185456385f90bbe041c16c84cd136a10941a789ba801700144b289bf001e000403181c5002222344c1848b00060e0c01a83bd0032174c2fc82d505b2002c15983ed036626d4079834f11b60c641b04019870602c4417401187360e644e083bb1379003600580f303650016000800510320044486811f022e26ec46d82ef003a00fc03789b5136626e4159831d072e000c05d8019128e00344468149008d0036008890d022e236c0028819007e000408f89bb003a26cc03789b905de26d4159831d000602ec00c894701b201a4025800d0022243408b88db000a206401f8001023e26ec00e89b300de26e417789b505660c7400180bb0032251c06c8069137e012c4c1803b05aa17d42fe858f01220b040ce819f0aba102c29f400d937e00041bd808b03ca07142d6800d130626a416782d1033606c2006c5ad130626a401d848b0336003200cc0dd01fe04140a2815507da22341c1838880230efc002881901b6236c09289bb000208a40088063069e26d4027835713720e5c05d89bf0636008400c801f003a26cc4a388db01ae051c0b28047111a00a456189b0805301a414588310b7e26b44d4820f03de1be409b81dc803b0d5403240098566016c180400580b2063c09188db01b60472000c095000a000444680bf02c5000601789bd01a226e41cc8199015200741e286130b4e000403e80331305000600488db000a25940008095028a0524022400981a226e401789bd000a25941cc8199015200c40a6804713660024121807c8013000406889b901320dec1bf8639136d001600488db018e20640028119009a2432004c001005e26f40c0894702e2025404b8099011e223403380c7103200a406689ad01a226e401789bd07320664054898306fa02ac0f6859f040207ec2d389c1135212bc03f81a9136d000621980010012251c015888d0292259406380cd038500ae01780050a9610cc004844b0892111c4a38001028a024c0608965028e236c06f8043011a02d4124840f04960dc40154009812a002444680bf0182058a004c005000205140748095027609fc4d4806b04f626c4102802f137a05dc0048819018e25940a6805311b5002606889b9005e26f41cc8199005202da000c0d1137200bc4de8005033202a401c888d00ce00044b280c7019a20644d6804900520024026890d00e619d44a3803700c201ec4d882f30b4901ce0d385c080c3031c40c800504f6054408c88da809b03941134009805e26f40b88174800300e444680d1137200bc4de8399000a06640548001136210fc48680471366045c46d811f001226ea023c38304860e3a000c02f137a03444dc8039111a060c01789bd02d603444dc80670732066405485c90b9e18642da845d0c020f142bc857b0a3e0dfc4e084d7136e136410280010bae013c4da403981a226e401789bd0732001405480bf0186030440c89ad12ca012401c843f136207fc0c185c90902044201cc0c1017e0472017c047009a00e44b28005012a02fc446802f029205344a388db00e6014e01f8250809b011c0a2802f805e26cc002803912ca018406889b9015202fc446838f0b56166c0c8402f8072013440c80531376032400282ad087e00bc486406182d2059c4d8843f1219014e01c8965000a15242a28095023e039c486404d80b2011e0c98039800a15242a28099012a031c40c80391366039c48680eb02322ccc46d83fd0bc210b201cc095012e0264047888d018e206404984d1135a056406889b90706014a01bc0050a9215142a5809703ca07a425989a8805f001401b80c7005e259201bc005103200dc08c88db01be011c1fe8195020100be08b88db0013) (ReplayFast.packedGroup 5 0x8c00f4007803a2a7c227800508a61b14225870f000e1c542b2857108260f92003c51f0e3a003c38b800b0ca612740088051000d00461e48010803b003c38b801d003f0684389401d8e0a003c38b801f003a1c040108547117e0012010c46f0a6e14e429d84710e2a1594234870d000a1064085826500f2104200ec48d059a11bc07e400f801e1c4c00d871b0d2a124438a401b801608cc3308404801f008c38d870d001e006c54f871c8037113c00e8704801f1c3400d800f0e09007e244851f01f61fa438a400f8e1a003c002401b800a130c43e400f88a61674362400b8016006c38c80210e2a1c0425e800e8017160438d826d0036008438a81090bc210a4005401b803e0684010871500361c0438984b9001f003c386401b8b021c6c11e810904da14d41ab801a803f160438d87e9004a1c4c00f87190db61c5c0c48714804b1a542c0871b04da1c54386855d003e1c6438b84e708ea1b6c2c0871b0bc21c742898a35097a1c0409080050afe13541f1828b039e074429f8241002100862c087e90e35007e2c0871b0ca6057a00ec43708921c3a008c0030dfa004400cc2550009004600186fd08a202cc363400f85fa0092006c17d08fa0732005c71d0e3213ac3868005109e11b4226859d0ddd001600587e904da001437381570bc215cc0048541092a1e02005c7890046015c3c04005801e003400e800f000a1e1c03884b500150036001870900320044395800d001d00662828788802300143c380110f1601c41368476802319dc28e400f801e07d43c4400f953e1e143c5855b000a1e1c274857f00e20a2c14788dd0e56073c4498280800b07940078011003202e4002826d054a006c25f88a0800b1e2c2ad800480231cac00887850033006400ec7890046002a00cc23d021209b400d853506ae10aa008c00f0f160a3c00182450e11003e26581e5153e1e24007872b0046068c3c0400f8f0a074433b81b7053e1e0c272805e801b2b5c0d6800b83421e02004c7830f161e1c00586e70012008c3c4400b80060cdc38440098f0613ac2ab88710ac100160c287888003000425283f2800300144b2801910320034008888d0032206400589b9000a2594000800f032e119c0bd89bd121a007418d834b06a226d404489b3081a002200ec019103200144b28001001e065c0bd890d0232236c00a8368801f00144b2815b000a259400c800f1031006600589b9000a2594000801906ae04b40cb83df0c0610c200cc00b137200144b2801911b6000c0ad89c51526040c0be844f11420c2200cc9bb001626e453989b3000a2594000811b07de24340bd8a8308a2114c2268153128e)) (q (ReplayFast.packedGroup 4 0x3c0508a930bc2146c58383df03ae14940de80130846137400180010021005e007845104da00840e6400d801e09b4228823305ea00340c64003942e28b40018a1e801f003c00e80b308f5003e2288018801323ac00488e307d6239400b801b0fce23a406580268013003c00488e90d462392001c31d0005006e1938002802f0cbc001400f8666000a004c3210005001e0fc80038a9a1fa43a480030aa2155c003831f093a15340ab856104b621c2003c551000e06843a34007802e00543a6831f093a001c00d872f001e1d1422684490d9603d4004401b8e9a0054003854d0212104c229844f0d9603c4004400f8e9a003c06240178a9a055c001c0150016153400b80230e9a006c324831f0dc6007c27585570afe14a42be817700aa14ac10480028037153400b854d0036008e3a383471539006e00f81408033006400e401784da005a001c6510006008c012801b0005009602b8002803729a4340400380061a2c33e83e700d201b421d4003804a000c226806900ce006c0a7863a804b000c012844d0c85009632a806900ce11240ec8678802f08f4012853511420a5411280cf032e02bc00b4025847a1bc42b34021854e12fc157401f896a12e43a6401d8006002a008c1390f6d003e22b867e8017006c2c0871a800f001c00787170e36) (ReplayFast.packedGroup 2 0xf003a04242098257000a003c08483f9001e09b400082af001e09b42f087e908a2042421480150476000c2888009001603bc3774003801e00041368003158611cc00783fb0211000e007826f0003003c0068a9d0a82151413687e908a204242148a9303ae005c58382a30dc208f41ef8283000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16953 : (runProg 6 (evenMask 217) (s16953,get4 s16953 0) p16953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h27 h28 h30 h46 h48 h54 h58 h61 h64 h76 h82 h84 h91 h96 h107 h110 h112 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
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
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s16953 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6762 u116 116),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z1139 7),Z7706,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2186 u122 122),Z3645⟩,⟨⟨Z271,(R Z6947 u82 82),Z271,Z271⟩,(R (R Z1495 u94 94) u125 125),(R u121 Z2542 121),(R Z4599 u107 107)⟩,⟨⟨(R Z488 u76 76),Z7182,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1787,Z2858,(R (R Z5356 u48 48) u112 112)⟩,⟨⟨(R u71 Z742 71),(R Z7489 u82 82),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1931,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R Z5768 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6812,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1182,(R Z7754 u28 28),Z1182,Z1182⟩,Z2256,Z3757⟩,⟨⟨(R u71 Z330 71),Z6983,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u96 Z1638 96),Z2620,(R (R Z4665 u48 48) u112 112)⟩,⟨⟨(R u12 Z555 12),(R Z7256 u28 28),(R u12 Z555 12),(R u12 Z555 12)⟩,Z1821,Z2884,Z5411⟩,⟨⟨(R u1 Z823 1),(R (R (R Z7529 u28 28) u82 82) u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1993 7),Z3353,(R Z5806 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6855,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1235,(R Z7785 u116 116),Z1235,Z1235⟩,Z2332,Z4108⟩,⟨⟨(R u71 Z362 71),Z7047,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u65 Z1701 65),Z2677,Z4732⟩,⟨⟨Z650,(R Z7309 u82 82),Z650,Z650⟩,Z1837,(R u121 Z2955 121),(R Z5678 u107 107)⟩,⟨⟨(R u84 Z1013 84),(R Z7596 u28 28),(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2036,Z3445,(R (R Z5849 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z6892,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u27 Z1358 27),(R Z7851 u116 116),(R u27 Z1358 27),(R u27 Z1358 27)⟩,Z2443,(R (R Z4485 u48 48) u112 112)⟩,⟨⟨(R u65 Z422 65),Z7122,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1743,(R (R Z2770 u118 118) u125 125),(R (R Z5251 u48 48) u112 112)⟩,⟨⟨(R Z699 u94 94),(R Z7386 u116 116),(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1870 u116 116),(R u57 (R u27 Z3034 27) 57),(R (R Z5710 u48 48) u112 112)⟩,⟨⟨Z1073,(R Z7645 u28 28),Z1073,Z1073⟩,(R Z2082 u112 112),Z3521,Z6719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6773,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1146 7),(R Z7721 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2198,Z3663⟩,⟨⟨Z295,(R Z6955 u82 82),Z295,Z295⟩,(R Z1499 u125 125),Z2560,(R (R Z4622 u48 48) u112 112)⟩,⟨⟨(R Z492 u76 76),(R Z7203 u82 82),(R Z492 u76 76),(R Z492 u76 76)⟩,Z1791,Z2863,(R (R Z5375 u48 48) u112 112)⟩,⟨⟨(R u71 Z749 71),(R (R Z7502 u28 28) u82 82),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u110 Z1955 110),(R (R Z3259 u125 125) u128 128),(R (R Z5772 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6818,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z7759 u28 28),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,Z2282,Z3823⟩,⟨⟨Z334,(R Z6994 u28 28),Z334,Z334⟩,(R (R u96 (R Z1655 u94 94) 96) u128 128),Z2651,(R (R Z4672 u48 48) u112 112)⟩,⟨⟨(R u12 Z564 12),Z7272,(R u12 Z564 12),(R u12 Z564 12)⟩,Z1825,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z5525 u48 48) u112 112)⟩,⟨⟨Z869,(R Z7568 u28 28),Z869,Z869⟩,(R u71 Z2007 71),Z3375,(R (R Z5821 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6865,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1268 121),(R Z7813 u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u126 (R u110 Z2380 110) 126),Z4205⟩,⟨⟨(R u71 Z366 71),Z7061,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1713,(R Z2690 u20 20),(R Z4993 u107 107)⟩,⟨⟨Z654,Z7326,Z654,Z654⟩,Z1848,(R u121 Z2962 121),(R (R Z5688 u48 48) u112 112)⟩,⟨⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),Z7618,(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,(R Z2055 u48 48),Z3469,Z5855⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6905,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u96 Z1433 96),(R Z2451 u112 112),(R (R Z4526 u48 48) u112 112)⟩,⟨⟨(R u65 Z430 65),(R Z7132 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1754,Z2827,(R (R (R Z5278 u48 48) u107 107) u112 112)⟩,⟨⟨(R u7 Z713 7),Z7428,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1897,Z3071,(R (R Z5734 u48 48) u112 112)⟩,⟨⟨Z1079,Z7654,Z1079,Z1079⟩,(R u57 Z2100 57),Z3546,Z6742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6800 u82 82),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1163 71),(R Z7742 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2213 u171 171),Z3689⟩,⟨⟨(R u7 Z317 7),Z6971,(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1577 u32 32),(R (R (R Z2585 u54 54) u58 58) u178 178),Z4632⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z7225 u116 116),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,(R Z1813 u107 107),Z2869,Z5395⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R Z7508 u82 82),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,(R Z1973 u118 118),Z3318,(R (R (R Z5789 u48 48) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6833,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1217 96),(R Z7765 u28 28),(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R (R (R Z2293 u76 76) u107 107) u112 112),Z3868⟩,⟨⟨(R u7 Z338 7),Z7003,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1659,(R Z2663 u116 116),Z4696⟩,⟨⟨Z621,Z7280,Z621,Z621⟩,Z1829,(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z5663 u107 107)⟩,⟨⟨(R Z887 u20 20),(R Z7588 u28 28),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u71 Z2016 71),Z3382,Z5833⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6871,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1280 121),Z7823,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u126 (R u110 Z2393 110) 126),(R (R Z4286 u48 48) u112 112)⟩,⟨⟨(R u71 Z370 71),(R Z7072 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1730,Z2735,(R (R Z5037 u48 48) u112 112)⟩,⟨⟨Z679,Z7347,Z679,Z679⟩,Z1855,(R u57 Z3020 57),(R (R Z5692 u48 48) u112 112)⟩,⟨⟨Z1032,Z7622,Z1032,Z1032⟩,Z2068,Z3488,Z5864⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6918 u82 82),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1461,(R u57 Z2509 57),(R (R Z4561 u48 48) u112 112)⟩,⟨⟨(R u12 Z453 12),(R Z7156 u116 116),(R u12 Z453 12),(R u12 Z453 12)⟩,Z1762,Z2836,(R (R Z5296 u48 48) u112 112)⟩,⟨⟨(R u7 Z720 7),Z7455,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1914,(R (R (R Z3118 u116 116) u122 122) u128 128),Z5740⟩,⟨⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z7674,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3610,Z6753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6808 u28 28),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1171 71),(R Z7748 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u12 Z2246 12),Z3750⟩,⟨⟨(R u71 Z322 71),Z6976,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u96 Z1588 96),(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R Z4656 u48 48) u112 112)⟩,⟨⟨(R u12 Z548 12),Z7242,(R u12 Z548 12),(R u12 Z548 12)⟩,(R Z1817 u107 107),Z2875,(R (R Z5400 u48 48) u112 112)⟩,⟨⟨(R u1 Z814 1),(R Z7513 u82 82),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1986 7),Z3326,(R (R (R Z5798 u48 48) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6844 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 Z1223 96),Z7776,(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z4092⟩,⟨⟨(R u7 Z342 7),(R Z7025 u116 116),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u65 Z1689 65),Z2669,Z4716⟩,⟨⟨Z635,(R Z7293 u82 82),Z635,Z635⟩,Z1833,(R u57 Z2945 57),(R Z5674 u107 107)⟩,⟨⟨(R u84 Z950 84),(R Z7592 u28 28),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u71 Z2022 71),Z3388,(R (R Z5844 u48 48) u112 112)⟩⟩,⟨⟨⟨Z141,(R Z6879 u116 116),Z141,Z141⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R Z7842 u116 116),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,Z2415,(R (R Z4396 u48 48) u112 112)⟩,⟨⟨(R u1 Z398 1),(R Z7089 u82 82),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1738,Z2761,Z5052⟩,⟨⟨Z689,Z7371,Z689,Z689⟩,(R Z1865 u116 116),(R u57 Z3030 57),Z5704⟩,⟨⟨Z1049,Z7637,Z1049,Z1049⟩,(R Z2078 u112 112),Z3505,Z5871⟩⟩,⟨⟨⟨Z267,Z6926,Z267,Z267⟩,(R (R (R Z1472 u30 30) u61 61) u157 157),(R u57 Z2525 57),Z4583⟩,⟨⟨Z476,(R Z7161 u116 116),Z476,Z476⟩,Z1766,Z2853,Z5311⟩,⟨⟨(R u71 Z733 71),Z7474,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1923,Z3211,Z5750⟩,⟨⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R Z7687 u116 116),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,(R u110 Z2173 110),Z3635,Z6758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1141 7),Z7712,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2194,Z3649⟩,⟨⟨Z289,(R (R Z6949 u28 28) u82 82),Z289,Z289⟩,(R (R Z1496 u94 94) u125 125),(R u121 Z2544 121),(R Z4600 u107 107)⟩,⟨⟨(R Z489 u76 76),Z7190,(R Z489 u76 76),(R Z489 u76 76)⟩,Z1788,Z2859,Z5361⟩,⟨⟨(R u71 Z745 71),(R (R Z7491 u28 28) u82 82),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1937,Z3254,(R (R Z5769 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6813,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z7755 u28 28),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R u12 Z2257 12),Z3795⟩,⟨⟨(R u71 Z331 71),Z6986,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u96 Z1640 96),Z2623,(R (R Z4666 u48 48) u112 112)⟩,⟨⟨(R u12 Z557 12),Z7259,(R u12 Z557 12),(R u12 Z557 12)⟩,Z1822,Z2885,Z5416⟩,⟨⟨(R u65 Z849 65),(R Z7533 u82 82),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1995 7),Z3359,(R Z5812 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z7799,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z2334,Z4115⟩,⟨⟨(R u71 Z363 71),(R Z7054 u82 82),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1703 65),Z2678,(R (R Z4930 u48 48) u112 112)⟩,⟨⟨Z651,(R (R Z7310 u28 28) u82 82),Z651,Z651⟩,Z1838,(R u121 Z2956 121),(R Z5679 u107 107)⟩,⟨⟨(R u84 (R Z1017 u82 82) 84),Z7599,(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,Z2042,Z3446,(R (R Z5850 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z6894,(R Z189 u76 76),(R Z189 u76 76)⟩,(R (R (R u27 Z1364 27) u28 28) u155 155),(R (R Z2448 u107 107) u112 112),(R (R Z4487 u48 48) u112 112)⟩,⟨⟨(R u65 Z424 65),(R Z7129 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1749,(R Z2771 u125 125),Z5257⟩,⟨⟨Z705,(R Z7405 u82 82),Z705,Z705⟩,Z1871,(R u121 Z3045 121),(R (R (R Z5718 u48 48) u107 107) u112 112)⟩,⟨⟨Z1075,(R Z7646 u28 28),Z1075,Z1075⟩,(R u57 Z2086 57),Z3522,Z6725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6783 u28 28),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1148 7),Z7722,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2204,Z3665⟩,⟨⟨Z296,Z6959,Z296,Z296⟩,Z1553,Z2576,(R (R Z4623 u48 48) u112 112)⟩,⟨⟨(R u27 (R u12 Z503 12) 27),(R Z7209 u82 82),(R u27 (R u12 Z503 12) 27),(R u27 (R u12 Z503 12) 27)⟩,Z1792,Z2864,Z5380⟩,⟨⟨(R u71 Z751 71),(R Z7503 u82 82),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1957,(R (R Z3260 u125 125) u128 128),(R (R Z5773 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6819 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1209 84),(R (R Z7761 u28 28) u116 116),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R (R Z2290 u76 76) u107 107) u112 112),Z3824⟩,⟨⟨(R u7 Z335 7),(R Z6995 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R u96 (R Z1656 u94 94) 96) u128 128),Z2656,Z4676⟩,⟨⟨Z599,(R Z7276 u116 116),Z599,Z599⟩,Z1826,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z5544 u48 48) u112 112)⟩,⟨⟨Z881,Z7572,Z881,Z881⟩,(R u71 Z2010 71),Z3376,(R (R Z5822 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6867 u116 116),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1270 121),(R Z7817 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u126 (R u110 Z2382 110) 126),(R (R Z4228 u48 48) u112 112)⟩,⟨⟨(R u71 Z367 71),Z7062,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1723,(R Z2691 u20 20),(R (R Z4995 u48 48) u112 112)⟩,⟨⟨Z657,Z7332,Z657,Z657⟩,Z1849,(R u121 Z2963 121),(R (R Z5689 u48 48) u112 112)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z7619,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R Z2056 u48 48),Z3470,Z5858⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6907 u28 28),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u84 Z1435 84),(R (R Z2452 u107 107) u112 112),(R (R Z4528 u48 48) u112 112)⟩,⟨⟨Z440,(R (R Z7135 u28 28) u116 116),Z440,Z440⟩,Z1759,Z2830,(R Z5283 u107 107)⟩,⟨⟨(R u7 Z714 7),Z7438,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1898,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z5736 u48 48) u112 112)⟩,⟨⟨Z1082,Z7661,Z1082,Z1082⟩,(R u57 Z2102 57),Z3547,Z6748⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6803 u82 82),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1165 71),(R Z7744 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2242,Z3690⟩,⟨⟨(R u71 Z318 71),(R Z6972 u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u96 Z1581 96),(R (R (R Z2607 u116 116) u118 118) u122 122),Z4644⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z7227,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,Z1814,Z2872,(R (R Z5397 u48 48) u112 112)⟩,⟨⟨(R u96 Z787 96),(R (R Z7510 u82 82) u116 116),(R u96 Z787 96),(R u96 Z787 96)⟩,Z1977,Z3321,(R Z5794 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6841 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z7767 u28 28),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,Z2295,Z4060⟩,⟨⟨(R u7 Z339 7),Z7010,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u1 Z1663 1),(R Z2664 u116 116),Z4700⟩,⟨⟨Z623,(R Z7281 u116 116),Z623,Z623⟩,Z1830,(R (R Z2929 u116 116) u128 128),(R (R Z5665 u48 48) u112 112)⟩,⟨⟨(R Z888 u20 20),(R Z7589 u28 28),(R Z888 u20 20),(R Z888 u20 20)⟩,(R u71 Z2018 71),Z3384,(R (R Z5841 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6873,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1288,(R Z7825 u116 116),Z1288,Z1288⟩,(R u126 (R u110 Z2394 110) 126),(R (R Z4288 u48 48) u112 112)⟩,⟨⟨Z386,Z7073,Z386,Z386⟩,Z1734,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z5039 u48 48) u112 112)⟩,⟨⟨(R u110 Z682 110),(R Z7356 u28 28),(R u110 Z682 110),(R u110 Z682 110)⟩,Z1857,(R u57 Z3021 57),Z5697⟩,⟨⟨Z1044,(R Z7632 u116 116),Z1044,Z1044⟩,Z2072,Z3491,Z5866⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6920,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1464,(R u57 Z2512 57),(R (R Z4562 u48 48) u112 112)⟩,⟨⟨(R u12 Z456 12),Z7158,(R u12 Z456 12),(R u12 Z456 12)⟩,Z1763,Z2850,(R (R Z5297 u48 48) u112 112)⟩,⟨⟨(R u7 Z722 7),Z7462,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1919,(R (R (R Z3119 u116 116) u122 122) u128 128),Z5741⟩,⟨⟨(R (R Z1125 u82 82) u118 118),Z7675,(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3613,(R Z6754 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6809,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1172 71),(R Z7749 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2250,Z3752⟩,⟨⟨(R u71 Z324 71),Z6978,(R u71 Z324 71),(R u71 Z324 71)⟩,(R u96 Z1589 96),(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R (R Z4658 u48 48) u112 112)⟩,⟨⟨(R u12 Z550 12),(R Z7251 u28 28),(R u12 Z550 12),(R u12 Z550 12)⟩,Z1818,Z2876,(R (R Z5401 u48 48) u112 112)⟩,⟨⟨(R u1 Z817 1),(R Z7516 u82 82),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1987 7),Z3327,(R (R (R Z5799 u48 48) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6845 u28 28),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z7782,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z4095 u48 48) u112 112)⟩,⟨⟨(R u7 Z343 7),(R Z7036 u116 116),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u65 Z1692 65),Z2671,Z4720⟩,⟨⟨Z646,Z7295,Z646,Z646⟩,Z1834,(R u57 Z2946 57),(R Z5675 u107 107)⟩,⟨⟨(R Z969 u91 91),(R Z7593 u28 28),(R Z969 u91 91),(R Z969 u91 91)⟩,(R u71 Z2023 71),Z3390,(R (R Z5845 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z6885,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z7844 u116 116),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R Z2423 u48 48),Z4404⟩,⟨⟨(R u65 Z415 65),(R Z7097 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1739,(R (R Z2766 u118 118) u125 125),(R (R Z5201 u48 48) u112 112)⟩,⟨⟨(R u110 Z691 110),Z7377,(R u110 Z691 110),(R u110 Z691 110)⟩,(R Z1867 u116 116),(R u57 (R u27 Z3031 27) 57),Z5705⟩,⟨⟨Z1058,Z7639,Z1058,Z1058⟩,Z2079,Z3506,Z5872⟩⟩,⟨⟨⟨Z268,Z6934,Z268,Z268⟩,Z1485,(R u121 Z2535 121),(R (R (R Z4594 u48 48) u107 107) u112 112)⟩,⟨⟨Z483,Z7162,Z483,Z483⟩,Z1768,Z2855,Z5312⟩,⟨⟨(R u71 Z736 71),Z7476,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1924,Z3231,(R (R (R Z5754 u48 48) u107 107) u112 112)⟩,⟨⟨(R u7 Z1132 7),(R Z7690 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u110 Z2175 110),Z3641,Z6759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6766,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1143 7),Z7718,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2195,Z3651⟩,⟨⟨Z292,(R Z6950 u82 82),Z292,Z292⟩,(R (R Z1497 u94 94) u125 125),(R u121 Z2550 121),(R Z4604 u107 107)⟩,⟨⟨(R Z490 u76 76),(R Z7192 u28 28),(R Z490 u76 76),(R Z490 u76 76)⟩,Z1789,Z2860,(R (R Z5366 u48 48) u112 112)⟩,⟨⟨(R u71 Z746 71),(R Z7495 u82 82),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3257,(R (R Z5770 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6815,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1205 u20 20),(R Z7756 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u12 Z2258 12),Z3800⟩,⟨⟨(R u71 Z332 71),Z6988,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u96 Z1649 96),Z2632,(R (R Z4667 u48 48) u112 112)⟩,⟨⟨(R u12 Z559 12),Z7266,(R u12 Z559 12),(R u12 Z559 12)⟩,Z1823,Z2888,Z5522⟩,⟨⟨(R u65 Z854 65),(R (R Z7566 u82 82) u116 116),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1996 7),Z3372,(R (R Z5817 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1242 57),(R Z7801 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2336,Z4116⟩,⟨⟨(R u71 Z364 71),Z7055,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1706,Z2680,(R (R Z4945 u48 48) u112 112)⟩,⟨⟨Z652,(R Z7314 u82 82),Z652,Z652⟩,Z1845,(R u121 Z2957 121),(R (R Z5680 u48 48) u112 112)⟩,⟨⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),Z7606,(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,(R Z2052 u48 48),Z3447,(R (R Z5851 u48 48) u112 112)⟩⟩,⟨⟨⟨Z194,Z6895,Z194,Z194⟩,(R (R (R u27 Z1365 27) u28 28) u155 155),(R (R Z2449 u107 107) u112 112),(R (R Z4488 u48 48) u112 112)⟩,⟨⟨(R u65 Z427 65),(R Z7130 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1752,Z2825,(R Z5268 u107 107)⟩,⟨⟨(R u7 Z707 7),(R Z7413 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1879,(R u121 Z3046 121),(R Z5723 u107 107)⟩,⟨⟨Z1076,(R Z7649 u28 28),Z1076,Z1076⟩,(R u57 Z2089 57),Z3524,Z6731⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6787,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1149 7),(R Z7735 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2207,Z3666⟩,⟨⟨Z298,(R Z6961 u28 28),Z298,Z298⟩,(R u27 Z1564 27),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z4624 u48 48) u112 112)⟩,⟨⟨(R u27 Z509 27),(R Z7217 u28 28),(R u27 Z509 27),(R u27 Z509 27)⟩,Z1794,Z2865,(R (R (R Z5383 u48 48) u107 107) u112 112)⟩,⟨⟨Z754,(R Z7505 u82 82),Z754,Z754⟩,Z1963,(R (R Z3261 u125 125) u128 128),Z5784⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6820,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z7762 u28 28),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,(R (R (R Z2291 u76 76) u107 107) u112 112),Z3854⟩,⟨⟨(R u7 Z336 7),(R Z6996 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R u96 Z1657 96) u128 128),Z2658,Z4688⟩,⟨⟨Z609,Z7278,Z609,Z609⟩,Z1827,Z2914,Z5582⟩,⟨⟨Z882,(R Z7578 u28 28),Z882,Z882⟩,(R u71 Z2012 71),Z3378,Z5826⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1271 121),Z7818,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u126 (R u110 Z2384 110) 126),Z4248⟩,⟨⟨(R u71 Z368 71),Z7069,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1724,(R Z2692 u20 20),(R (R (R Z5022 u48 48) u107 107) u112 112)⟩,⟨⟨Z663,(R Z7333 u28 28),Z663,Z663⟩,Z1851,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5690 u48 48) u112 112)⟩,⟨⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),Z7620,(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,Z2059,Z3472,Z5860⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6911,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u96 (R u84 Z1438 84) 96),(R Z2453 u107 107),Z4548⟩,⟨⟨Z450,Z7139,Z450,Z450⟩,Z1760,Z2831,Z5290⟩,⟨⟨(R u7 Z716 7),(R Z7447 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1903,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z5737 u48 48) u112 112)⟩,⟨⟨Z1088,Z7667,Z1088,Z1088⟩,Z2136,Z3550,Z6751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6806,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1167 71),(R (R Z7746 u28 28) u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2244,Z3691⟩,⟨⟨(R u71 Z320 71),Z6973,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u96 Z1582 96),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),Z4648⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z7232,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,(R Z1815 u107 107),Z2873,(R (R Z5398 u48 48) u112 112)⟩,⟨⟨(R u96 Z798 96),(R Z7511 u82 82),(R u96 Z798 96),(R u96 Z798 96)⟩,(R u7 Z1981 7),Z3322,(R (R (R Z5796 u48 48) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6842 u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1221 84),(R (R Z7768 u28 28) u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2310,Z4084⟩,⟨⟨(R u7 Z340 7),Z7022,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u1 Z1666 1),Z2667,Z4704⟩,⟨⟨Z625,Z7282,Z625,Z625⟩,Z1831,(R (R (R Z2930 u116 116) u118 118) u128 128),Z5670⟩,⟨⟨Z917,(R Z7590 u28 28),Z917,Z917⟩,(R u71 Z2019 71),Z3385,(R (R Z5842 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6874,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z7828 u116 116),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2401,Z4307⟩,⟨⟨Z387,Z7075,Z387,Z387⟩,Z1735,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z5040 u48 48) u112 112)⟩,⟨⟨Z683,(R Z7359 u28 28),Z683,Z683⟩,Z1859,(R u57 (R u27 Z3022 27) 57),Z5698⟩,⟨⟨Z1046,Z7634,Z1046,Z1046⟩,Z2075,Z3500,Z5868⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6921,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),(R u57 Z2518 57),(R (R Z4563 u48 48) u112 112)⟩,⟨⟨Z459,Z7159,Z459,Z459⟩,Z1764,Z2851,Z5304⟩,⟨⟨(R u7 Z723 7),Z7468,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1920,(R (R Z3121 u116 116) u122 122),Z5744⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z7676 u116 116),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3632,Z6756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6810,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1174 71),(R (R Z7752 u28 28) u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u12 Z2251 12),Z3753⟩,⟨⟨(R u71 Z325 71),(R Z6980 u116 116),(R u71 Z325 71),(R u71 Z325 71)⟩,(R Z1605 u91 91),Z2613,(R (R Z4660 u48 48) u112 112)⟩,⟨⟨(R u12 Z551 12),(R Z7253 u28 28),(R u12 Z551 12),(R u12 Z551 12)⟩,Z1819,Z2877,(R (R Z5402 u48 48) u112 112)⟩,⟨⟨(R u1 Z819 1),(R Z7518 u82 82),(R u1 Z819 1),(R u1 Z819 1)⟩,(R u7 Z1990 7),Z3351,(R (R (R Z5800 u48 48) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6847 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z7783,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,(R (R Z2321 u61 61) u173 173),(R (R Z4096 u48 48) u112 112)⟩,⟨⟨(R u7 Z344 7),Z7041,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u65 Z1698 65),Z2672,Z4724⟩,⟨⟨Z647,Z7301,Z647,Z647⟩,Z1835,(R u57 Z2947 57),(R Z5676 u107 107)⟩,⟨⟨(R u84 Z1002 84),(R Z7594 u28 28),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2030,Z3441,(R (R Z5846 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6888,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z7848 u116 116),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,(R Z2425 u48 48),Z4408⟩,⟨⟨(R u65 Z418 65),Z7101,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1740,(R (R Z2767 u118 118) u125 125),Z5248⟩,⟨⟨(R u110 Z693 110),Z7383,(R u110 Z693 110),(R u110 Z693 110)⟩,(R Z1868 u116 116),(R u57 Z3032 57),Z5707⟩,⟨⟨Z1070,(R Z7641 u116 116),Z1070,Z1070⟩,(R Z2080 u112 112),Z3517,Z6714⟩⟩,⟨⟨⟨Z269,Z6937,Z269,Z269⟩,Z1487,(R u121 Z2538 121),(R (R (R Z4595 u48 48) u107 107) u112 112)⟩,⟨⟨Z486,(R Z7174 u82 82),Z486,Z486⟩,Z1773,Z2856,(R (R Z5333 u48 48) u112 112)⟩,⟨⟨(R u71 Z739 71),(R Z7477 u116 116),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1925,(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z5759 u107 107)⟩,⟨⟨(R u7 Z1135 7),(R Z7691 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2177,Z3642,Z6760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z6769 u28 28),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1145 7),Z7720,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2196,Z3661⟩,⟨⟨Z294,(R Z6953 u82 82),Z294,Z294⟩,(R (R Z1498 u94 94) u125 125),(R u121 Z2551 121),(R Z4616 u107 107)⟩,⟨⟨Z491,Z7196,Z491,Z491⟩,Z1790,Z2862,Z5371⟩,⟨⟨(R u71 Z748 71),(R Z7501 u82 82),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z3258 u125 125) u128 128),(R (R Z5771 u48 48) u112 112)⟩⟩,⟨⟨⟨Z35,Z6817,Z35,Z35⟩,⟨(R Z1206 u32 32),(R (R Z7757 u28 28) u116 116),(R Z1206 u32 32),(R Z1206 u32 32)⟩,(R u12 Z2262 12),Z3821⟩,⟨⟨(R u71 Z333 71),(R Z6993 u28 28),(R u71 Z333 71),(R u71 Z333 71)⟩,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z2635 u179 179),(R (R Z4668 u48 48) u112 112)⟩,⟨⟨(R u12 Z561 12),(R Z7270 u116 116),(R u12 Z561 12),(R u12 Z561 12)⟩,Z1824,Z2897,(R Z5523 u107 107)⟩,⟨⟨(R u65 Z856 65),Z7567,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1997 7),Z3373,(R (R Z5819 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z7808,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R Z2347 u125 125),Z4120⟩,⟨⟨(R u71 Z365 71),Z7056,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1712,Z2683,(R (R Z4972 u48 48) u112 112)⟩,⟨⟨Z653,(R Z7322 u28 28),Z653,Z653⟩,Z1846,(R u121 Z2961 121),(R (R Z5687 u48 48) u112 112)⟩,⟨⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),Z7612,(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,Z2053,Z3449,(R (R Z5852 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6901,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u96 (R u84 Z1431 84) 96),(R (R Z2450 u107 107) u112 112),Z4508⟩,⟨⟨(R u65 Z428 65),(R Z7131 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1753,Z2826,(R (R Z5270 u48 48) u112 112)⟩,⟨⟨(R u7 Z710 7),Z7417,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1893,(R u121 Z3055 121),(R (R Z5725 u48 48) u112 112)⟩,⟨⟨Z1077,(R (R Z7650 u28 28) u116 116),Z1077,Z1077⟩,(R u57 Z2095 57),Z3545,(R Z6738 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6794 u82 82),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1158 71),(R Z7738 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2212 u171 171),Z3670⟩,⟨⟨(R u7 Z306 7),Z6965,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u27 Z1566 27),(R (R (R Z2582 u54 54) u58 58) u178 178),Z4628⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z7221,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,Z1797,Z2868,(R (R Z5390 u48 48) u112 112)⟩,⟨⟨Z758,(R Z7506 u82 82),Z758,Z758⟩,(R u110 Z1965 110),Z3317,Z5786⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1215 84),(R (R Z7764 u28 28) u116 116),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R Z2292 u76 76) u107 107),Z3866⟩,⟨⟨(R u7 Z337 7),(R (R Z6999 u28 28) u116 116),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z2660 u116 116),Z4692⟩,⟨⟨Z620,Z7279,Z620,Z620⟩,Z1828,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R Z5656 u48 48) u112 112)⟩,⟨⟨(R Z885 u20 20),Z7582,(R Z885 u20 20),(R Z885 u20 20)⟩,(R u71 Z2013 71),Z3380,Z5830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6869,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1279 121),Z7819,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u126 (R u110 Z2391 110) 126),Z4276⟩,⟨⟨(R u71 Z369 71),Z7070,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1729,Z2719,(R (R Z5036 u48 48) u112 112)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z7337,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,Z1853,(R u57 Z3019 57),(R (R Z5691 u48 48) u112 112)⟩,⟨⟨Z1023,(R Z7621 u116 116),Z1023,Z1023⟩,Z2062,Z3475,Z5862⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6917,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1447,Z2507,(R Z4556 u107 107)⟩,⟨⟨(R u12 Z452 12),Z7152,(R u12 Z452 12),(R u12 Z452 12)⟩,Z1761,Z2833,(R (R Z5294 u48 48) u112 112)⟩,⟨⟨(R u7 Z719 7),(R Z7449 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1909,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z5738⟩,⟨⟨Z1105,Z7673,Z1105,Z1105⟩,Z2151,Z3608,Z6752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6807,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1169 71),(R Z7747 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2245,Z3696⟩,⟨⟨(R u71 Z321 71),Z6975,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u96 Z1583 96),(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R Z4652 u48 48) u112 112)⟩,⟨⟨(R u12 Z547 12),Z7235,(R u12 Z547 12),(R u12 Z547 12)⟩,(R Z1816 u107 107),Z2874,(R (R Z5399 u48 48) u112 112)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z7512 u28 28) u82 82),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,(R u7 Z1984 7),Z3323,(R (R (R Z5797 u48 48) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6843 u28 28),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 Z1222 96),Z7770,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4088 u107 107)⟩,⟨⟨(R u7 Z341 7),Z7023,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u1 Z1672 1),Z2668,Z4708⟩,⟨⟨Z631,(R Z7285 u116 116),Z631,Z631⟩,Z1832,(R u57 Z2939 57),(R (R (R Z5673 u48 48) u107 107) u112 112)⟩,⟨⟨(R Z940 u20 20),(R Z7591 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u71 Z2021 71),Z3386,(R (R Z5843 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6876 u116 116),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z7833,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2413,Z4308⟩,⟨⟨(R u1 Z392 1),Z7076,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1736,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z5041 u48 48) u112 112)⟩,⟨⟨(R u110 Z685 110),Z7364,(R u110 Z685 110),(R u110 Z685 110)⟩,Z1862,(R u57 Z3029 57),Z5701⟩,⟨⟨Z1047,Z7636,Z1047,Z1047⟩,(R Z2077 u112 112),Z3501,Z5869⟩⟩,⟨⟨⟨Z247,(R Z6922 u28 28),Z247,Z247⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),(R u57 Z2524 57),(R (R Z4564 u48 48) u112 112)⟩,⟨⟨Z460,Z7160,Z460,Z460⟩,Z1765,Z2852,Z5306⟩,⟨⟨(R u7 Z725 7),(R Z7472 u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1921,(R (R (R Z3123 u116 116) u122 122) u128 128),Z5745⟩,⟨⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z7677,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3633,Z6757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6811,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1175 71),(R Z7753 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u12 Z2252 12),Z3756⟩,⟨⟨(R u71 Z326 71),Z6981,(R u71 Z326 71),(R u71 Z326 71)⟩,(R u96 Z1637 96),Z2619,(R (R Z4664 u48 48) u112 112)⟩,⟨⟨(R u12 Z553 12),(R Z7254 u28 28),(R u12 Z553 12),(R u12 Z553 12)⟩,Z1820,Z2878,Z5409⟩,⟨⟨(R u1 Z821 1),(R (R Z7525 u28 28) u82 82),(R u1 Z821 1),(R u1 Z821 1)⟩,(R u7 Z1992 7),Z3352,(R (R (R Z5801 u48 48) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6850,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 Z1228 96),Z7784,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u110 Z2323 110),Z4100⟩,⟨⟨(R u71 Z361 71),(R Z7043 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u65 Z1700 65),Z2674,Z4728⟩,⟨⟨Z649,(R Z7308 u82 82),Z649,Z649⟩,Z1836,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5677 u107 107)⟩,⟨⟨(R u84 Z1004 84),(R (R Z7595 u28 28) u116 116),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2033,Z3443,(R (R Z5848 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z6889,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),Z7850,(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,Z2427,(R Z4480 u107 107)⟩,⟨⟨(R u65 Z421 65),Z7112,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1741,(R (R Z2769 u118 118) u125 125),(R Z5249 u107 107)⟩,⟨⟨(R u110 Z696 110),Z7384,(R u110 Z696 110),(R u110 Z696 110)⟩,(R Z1869 u116 116),(R u57 (R u27 Z3033 27) 57),Z5709⟩,⟨⟨Z1072,Z7642,Z1072,Z1072⟩,(R Z2081 u112 112),Z3519,Z6718⟩⟩,⟨⟨⟨Z270,Z6940,Z270,Z270⟩,Z1490,(R u121 Z2541 121),(R (R (R Z4596 u48 48) u107 107) u112 112)⟩,⟨⟨(R Z487 u76 76),Z7176,(R Z487 u76 76),(R Z487 u76 76)⟩,Z1777,Z2857,(R Z5354 u107 107)⟩,⟨⟨(R u71 Z740 71),Z7478,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1928,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R Z5761 u48 48) u112 112)⟩,⟨⟨(R u7 Z1137 7),Z7699,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u110 Z2180 110),Z3644,Z6761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16953 ok16953)
