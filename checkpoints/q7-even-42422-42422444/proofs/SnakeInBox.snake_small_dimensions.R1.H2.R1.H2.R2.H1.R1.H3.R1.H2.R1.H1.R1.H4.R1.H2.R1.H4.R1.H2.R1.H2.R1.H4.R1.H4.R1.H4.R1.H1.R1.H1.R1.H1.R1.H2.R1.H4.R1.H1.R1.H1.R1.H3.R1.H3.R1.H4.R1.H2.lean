import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s13856 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 12349259798) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 7010591510958326464662) (lf 3227913) (lf 9150620972045170425880)) (node (lf 1302663) (lf 109964384813188) (lf 3441003) (lf 1035927978309894198)) (node (lf 6789122479188201341064) (lf 1108004269683425430) (lf 100064887128118) (lf 8456405068)) (node (lf 3288653833) (lf 13355938164705535475786) (lf 126453166194790) (lf 7010429355525432049672))) (node (node (node (lf 11074084997) (lf 107763145932836) (lf 11074084997) (lf 11074084997)) (lf 4228210715) (lf 3457325) (lf 1116987273641558060)) (node (lf 1450129) (lf 14564270217) (lf 3219847) (lf 105559559405632)) (node (lf 6375596059) (lf 16711884953) (lf 109960223211592) (lf 8456585292)) (node (lf 96768634470564) (lf 1949872) (lf 774702707247513624) (lf 91268592222216))) (node (node (node (lf 1677795333) (lf 7453340383171314171946) (lf 1677795333) (lf 1677795333)) (lf 105565935550622) (lf 3350935) (lf 9150620983040286703660)) (node (lf 30238650343447) (lf 1695943) (lf 864774700399067160) (lf 9150611986836148224064)) (node (lf 12953329817) (lf 193520556769312) (lf 136348770959436) (lf 126452293746772)) (node (lf 16040452263) (lf 8523800679) (lf 900803494398197784) (lf 12349177868))) (node (node (node (lf 1400971) (lf 1071975470918910040) (lf 1400971) (lf 1400971)) (lf 5033746499) (lf 3440987) (lf 1035927976699134006)) (node (lf 48929945346057) (lf 1531270608053633044) (lf 1116976279532273688) (lf 109959619231816)) (node (lf 94569074278532) (lf 13134568224772871192612) (lf 126450683035659) (lf 1117018059967332448)) (node (lf 2523156) (lf 16712122552) (lf 1026904284635758616) (lf 7969741118750436147220)))) (node (node (node (node (lf 1335429) (lf 12349292570) (lf 1335429) (lf 1335429)) (lf 9076653869361651826838) (lf 3260687) (lf 8412535047308448284716)) (node (lf 1695903) (lf 127007486189767) (lf 3342703) (lf 900825484630753344)) (node (lf 7969822190145161576584) (lf 53332287332425) (lf 900825487650652224) (lf 136347495645260)) (node (lf 1400875) (lf 7315742797) (lf 126452293746699) (lf 5903633718300100444168))) (node (node (node (lf 11074183301) (lf 828759099599880230) (lf 11074183301) (lf 11074183301)) (lf 21072527386) (lf 3473717) (lf 1035922479140995116)) (node (lf 10134659219) (lf 58829979623499) (lf 3441021) (lf 1116998268757901376)) (node (lf 10805829783) (lf 1558297154224275530) (lf 1035937874518523976) (lf 8456454228)) (node (lf 3288719403) (lf 203417570787410) (lf 819738701508034584) (lf 891813890416492552))) (node (node (node (lf 110511187370117) (lf 909831590682116158) (lf 110511187370117) (lf 110511187370117)) (lf 1581121) (lf 3522881) (lf 864791189650931766)) (node (lf 10268893331) (lf 16040845519) (lf 83572212531224) (lf 105561572851776)) (node (lf 11208532131) (lf 7181492323) (lf 9328918612) (lf 125351037239386)) (node (lf 3288702993) (lf 2040055) (lf 900803495471939608) (lf 7969669061156398088212))) (node (node (node (lf 11611021453) (lf 111063962566726) (lf 11611021453) (lf 11611021453)) (lf 15235326147) (lf 3318163) (lf 1026920777310224438)) (node (lf 10330320810210796666888) (lf 14564352151) (lf 94567328858156) (lf 109959619280968)) (node (lf 1368103) (lf 125909249589412) (lf 136348770959450) (lf 136347495776352)) (node (lf 34638307581975) (lf 69826438225983) (lf 83569326899224) (lf 7305766418486741418004)))) (node (node (node (node (lf 1597575) (lf 91270202834976) (lf 1597575) (lf 1597575)) (lf 136901614297241) (lf 3277079) (lf 900814489111822380)) (node (lf 3288604689) (lf 8486430125394151096454) (lf 3424627) (lf 105558754033728)) (node (lf 1319067) (lf 48933972287513) (lf 105559559241739) (lf 136347495694412)) (node (lf 95668988559498) (lf 7315497005) (lf 136347898544139) (lf 82472499068936))) (node (node (node (lf 73735) (lf 12349390886) (lf 73735) (lf 73735)) (lf 69823350956087) (lf 3408183) (lf 1116987273641672748)) (node (lf 7748434236364146507923) (lf 59928551710733) (lf 3359103) (lf 105560230543424)) (node (lf 12819095707) (lf 1826911) (lf 109959619084299) (lf 136347495694420)) (node (lf 4228243499) (lf 1859795) (lf 864774696976515096) (lf 104462731952136))) (node (node (node (lf 900803498022609030) (lf 972886383511928902) (lf 900803498022609030) (lf 900803498022609030)) (lf 106115691389105) (lf 3457357) (lf 9150485880549023481910)) (node (lf 12282224791) (lf 1728595) (lf 83571944194072) (lf 1117002666804346952)) (node (lf 12013854883) (lf 15504007363) (lf 136348502523988) (lf 125352782102618)) (node (lf 12953460909) (lf 2023607) (lf 83568924131352) (lf 7969714097152671875092))) (node (node (lf 1187979) (lf 46734412161093) (lf 3490145) (lf 1035927976699232310)) (node (lf 119307280507029) (lf 16577667271) (lf 900819990092513334) (lf 1035937872572366920)) (node (lf 127005875298467) (lf 131407143526567) (lf 9060565088) (lf 125352782151780)) (node (lf 105015777091763) (lf 1720444884026638398) (lf 83571340165144) (lf 8191048005539336503318)))) (node (node (node (node (lf 1597587) (lf 7453250307880231714852) (lf 1597587) (lf 1597587)) (lf 1116998273120780440) (lf 3408169) (lf 94564443062316)) (node (lf 11879456905) (lf 13490512009) (lf 3424633) (lf 1035933474257207360)) (node (lf 2214846487) (lf 66526963769369) (lf 1116998270033264704) (lf 125352782102604)) (node (lf 11068532859376786292772) (lf 16040911055) (lf 774702704831594520) (lf 87970057289736))) (node (node (node (lf 1122439) (lf 909828291207708714) (lf 1122439) (lf 1122439)) (lf 106115691372719) (lf 3391803) (lf 1026915280154820652)) (node (lf 10268876933) (lf 5302214727) (lf 3539327) (lf 1035933474257371200)) (node (lf 1318945) (lf 14966964382) (lf 9060483148) (lf 1117018059967332436)) (node (lf 11745452199) (lf 2023543) (lf 864774698452910104) (lf 130851011411976))) (node (node (node (lf 352267) (lf 999910180299456586) (lf 352267) (lf 352267)) (lf 106115624272048) (lf 3473749) (lf 100062672289846)) (node (lf 13745439023113) (lf 46734814781461) (lf 1035911486239457304) (lf 1117002666804412488)) (node (lf 827429) (lf 59930162274341) (lf 6443188231) (lf 8456585306)) (node (lf 12282388643) (lf 206716307161176) (lf 1116976278525280280) (lf 7010501419716539875348))) (node (node (lf 1695889) (lf 46734412128261) (lf 3457381) (lf 1026920777712959542)) (node (lf 101715094462601) (lf 14966907031) (lf 100064618561590) (lf 6443139148)) (node (lf 1035927981531652230) (lf 1108012517094375590) (lf 9060728928) (lf 136347898544234)) (node (lf 105015777091735) (lf 3449251) (lf 83571340214296) (lf 90170020102166))))) (node (node (node (node (node (lf 1106053) (lf 8191210135125922136086) (lf 1106053) (lf 1106053)) (lf 9076653869361651925158) (lf 3244301) (lf 1116976278525526040)) (node (lf 1433735) (lf 125357547602052) (lf 3457387) (lf 1116992771199942710)) (node (lf 7969714099905612644488) (lf 1108007568620961942) (lf 1116992772206690358) (lf 6443188300)) (node (lf 3288637449) (lf 13355938164705535475754) (lf 1117019160485757030) (lf 7969660047360073564168))) (node (node (node (lf 13221568645) (lf 122056797306916) (lf 13221568645) (lf 13221568645)) (lf 21072691242) (lf 3375413) (lf 94566456328236)) (node (lf 1543675923) (lf 972888033719779464) (lf 3375485) (lf 1026926274868314176)) (node (lf 4228112407) (lf 136903761928345) (lf 109960223260744) (lf 136347898544204)) (node (lf 96768634470540) (lf 974947) (lf 7084369463003828371480) (lf 828759097586614280))) (node (node (node (lf 1677860873) (lf 972878686393663536) (lf 1677860873) (lf 1677860873)) (lf 105565935485086) (lf 3375425) (lf 1035922480751755308)) (node (lf 10256524826167014998022) (lf 1827023) (lf 900803497418096664) (lf 1026926276613275712)) (node (lf 12953329809) (lf 1859683) (lf 9060434004) (lf 136347495776340)) (node (lf 16040583343) (lf 8523800631) (lf 900803494800850968) (lf 5903633724897170210836))) (node (node (node (lf 1663115) (lf 14899675230) (lf 1663115) (lf 1663115)) (lf 13356277955) (lf 3490139) (lf 100062672355382)) (node (lf 18143619751945) (lf 1531272257522401300) (lf 83571944439832) (lf 1026930672914923592)) (node (lf 125355869642914) (lf 1603340847750348836) (lf 7114276875) (lf 125352782102624)) (node (lf 20669825044) (lf 136905708208312) (lf 83569997938712) (lf 855785094202769428)))) (node (node (node (node (lf 1597573) (lf 8191210137324945391642) (lf 1597573) (lf 1597573)) (lf 9076653868811560468630) (lf 3293455) (lf 819749697295401004)) (node (lf 1695919) (lf 15503794375) (lf 3482023) (lf 900825485033406528)) (node (lf 1269787) (lf 66526963769429) (lf 105562176585792) (lf 8456454220)) (node (lf 7181017131) (lf 7315742765) (lf 136348770959466) (lf 828744803935240200))) (node (node (node (lf 13221666949) (lf 96768163708966) (lf 13221666949) (lf 13221666949)) (lf 1564735) (lf 3506485) (lf 94565114216492)) (node (lf 12013707411) (lf 113263322349706) (lf 3473789) (lf 105561572671552)) (node (lf 12819112095) (lf 1558297154224275482) (lf 109960223342664) (lf 125351037239380)) (node (lf 3288719399) (lf 2023651) (lf 819738702179123224) (lf 909828288926007304))) (node (node (node (lf 684626317392527492) (lf 972881985465417790) (lf 684626317392527492) (lf 684626317392527492)) (lf 175926223028272) (lf 3547567) (lf 864791190053584950)) (node (lf 100615985504407) (lf 1695945) (lf 83571944144920) (lf 1116998269160849472)) (node (lf 11476967587) (lf 15504023779) (lf 126452897726548) (lf 8456503386)) (node (lf 11879702701) (lf 16712130743) (lf 9150485864056349065240) (lf 82473304375316))) (node (node (node (lf 11610988677) (lf 130855440597066) (lf 11610988677) (lf 11610988677)) (lf 14161600707) (lf 3375457) (lf 1116992771199811638)) (node (lf 10330573015638421438472) (lf 14967054535) (lf 94567328907308) (lf 1026930673317609544)) (node (lf 3691307043) (lf 15369535652) (lf 8456454155) (lf 136347898544224)) (node (lf 1396149973036613654) (lf 1720444884563640414) (lf 1026904284635807768) (lf 7969849205141493235732)))) (node (node (node (node (lf 1204363) (lf 96767761055776) (lf 1204363) (lf 1204363)) (lf 136902151184537) (lf 3408153) (lf 8412616112101741101100)) (node (lf 9731940489) (lf 1646665) (lf 3252619) (lf 105559156686912)) (node (lf 1319053) (lf 66526426865689) (lf 105562445185088) (lf 8456503372)) (node (lf 1417261) (lf 1957999) (lf 136348771008632) (lf 828750301493461000))) (node (node (node (lf 188423) (lf 111061815083046) (lf 188423) (lf 188423)) (lf 69823350956063) (lf 3424567) (lf 1026915279752134700)) (node (lf 1220629) (lf 1495254455082893380) (lf 3383707) (lf 1116998268757950528)) (node (lf 12819095703) (lf 69825498701915) (lf 9328820300) (lf 8456503380)) (node (lf 7449468967) (lf 1859763) (lf 864774697379168280) (lf 7969876220142187741192))) (node (node (node (lf 1138699) (lf 999907981276201030) (lf 1138699) (lf 1138699)) (lf 106115691389089) (lf 3375445) (lf 100061195894838)) (node (lf 6715326495144419672198) (lf 6107603027) (lf 83569326358539) (lf 109957203263560)) (node (lf 15235080355) (lf 15504007331) (lf 136348770959444) (lf 1117019159478976602)) (node (lf 11879686289) (lf 2039929) (lf 1026904284635693080) (lf 8191075026037589147668))) (node (node (lf 1187975) (lf 55530505183301) (lf 3514795) (lf 100062672453686)) (node (lf 88520954929289) (lf 14564253847) (lf 100064886882358) (lf 109959619362888)) (node (lf 819750800901554310) (lf 127008828350631) (lf 9329000544) (lf 1117018060370149476)) (node (lf 101717107957927) (lf 3195139) (lf 1026904284635856920) (lf 828750302432985110)))) (node (node (node (node (lf 1597603) (lf 828759099465662500) (lf 1597603) (lf 1597603)) (lf 136351858475160) (lf 3457321) (lf 1026915279751970860)) (node (lf 1187977) (lf 14564270277) (lf 3449251) (lf 105560230428736)) (node (lf 6375612447) (lf 66526426767385) (lf 105562176995392) (lf 126450951569484)) (node (lf 97318390292645) (lf 16040911023) (lf 8412490000317058220056) (lf 828752500516749320))) (node (node (node (lf 1237127) (lf 972878685991010346) (lf 1237127) (lf 1237127)) (lf 106115691372703) (lf 3440955) (lf 9150611975841031946284)) (node (lf 83572884127876) (lf 6375989323) (lf 774702708119928856) (lf 105560230592576)) (node (lf 53330676293657) (lf 53332690018337) (lf 9328918604) (lf 125352782102612)) (node (lf 12819226795) (lf 8523817079) (lf 864774699795087384) (lf 6051198665889813790732))) (node (node (node (lf 614411) (lf 13557497930) (lf 614411) (lf 614411)) (lf 106115624272032) (lf 3490133) (lf 1116992771199696950)) (node (lf 48929945346069) (lf 48933972254741) (lf 1035911484024225803) (lf 109959619182664)) (node (lf 6778363941) (lf 1603340847750594628) (lf 9060483162) (lf 136347898544218)) (node (lf 12282388627) (lf 25233924184) (lf 83571340050456) (lf 7453223277486374420500))) (node (node (lf 1302667) (lf 125907571876035) (lf 3506533) (lf 9150611981338590085174)) (node (lf 119309428007063) (lf 1108007568621060294) (lf 100064886997046) (lf 125351037141068)) (node (lf 8486322024707295297670) (lf 1108016365720617126) (lf 8456503307) (lf 5903624711100845686792)) (node (lf 101717107859607) (lf 3514795) (lf 8486529178191163850776) (lf 7453250300183650320406))))) (node (node (node (node (node (lf 1138821) (lf 122055857782806) (lf 1138821) (lf 1138821)) (lf 9076653869361651925142) (lf 3211535) (lf 1116976278928293912)) (node (lf 1695879) (lf 125357748953220) (lf 3285391) (lf 1116992771602710582)) (node (lf 7969822190145161576596) (lf 1108007568218308758) (lf 1116992772475125814) (lf 125351037190220)) (node (lf 162730271342600) (lf 13355929156955920744490) (lf 1117019159478976523) (lf 8191020976244990836744))) (node (node (node (lf 11074117765) (lf 130852890460196) (lf 11074117765) (lf 11074117765)) (lf 21072691226) (lf 3391797) (lf 94564443127852)) (node (lf 1812127763) (lf 50033081294923) (lf 3391869) (lf 1035933474257272896)) (node (lf 6375596055) (lf 136354006106264) (lf 1026930675263766600) (lf 125351037190228)) (node (lf 95119165653132) (lf 974931) (lf 819738700165857304) (lf 96766150443016))) (node (node (node (lf 4899151881) (lf 999900284157935664) (lf 4899151881) (lf 4899151881)) (lf 864796144030826654) (lf 3408193) (lf 1116987273641803820)) (node (lf 10256632915856606773254) (lf 1958095) (lf 83572212465688) (lf 9150620994035402981440)) (node (lf 864779649745617040) (lf 6913040483) (lf 6040485899) (lf 8456585300)) (node (lf 1450033) (lf 7986798647) (lf 8412616101106624823320) (lf 6051207677487115059220))) (node (node (node (lf 1155085) (lf 1071978769453793374) (lf 1155085) (lf 1155085)) (lf 13624713411) (lf 3539291) (lf 1116992771199762486)) (node (lf 48929945329673) (lf 14967054547) (lf 819749699509993516) (lf 109958277103688)) (node (lf 125355399856260) (lf 15369781444) (lf 136348502523994) (lf 1117019159478976608)) (node (lf 20669825044) (lf 16711876792) (lf 1116976278525345816) (lf 909828289731313684)))) (node (node (node (node (lf 1204359) (lf 90170691190816) (lf 1204359) (lf 1204359)) (lf 106115288719513) (lf 3326223) (lf 8412580083304722071596)) (node (lf 7600842271574581133446) (lf 15503777987) (lf 3359091) (lf 8412616123096857378880)) (node (lf 10404368998033136959498) (lf 53332287332377) (lf 105562176651328) (lf 125351037239372)) (node (lf 90068884478223274941366282) (lf 7315693645) (lf 8456585227) (lf 7969669054559328321544))) (node (node (node (lf 13221798021) (lf 972878685722574886) (lf 13221798021) (lf 13221798021)) (lf 4362592311) (lf 3522869) (lf 94564443177004)) (node (lf 10403111059) (lf 59928551710789) (lf 3506557) (lf 1026926274868363328)) (node (lf 14966595743) (lf 1558297154224209946) (lf 1117002667811340360) (lf 126450683084884)) (node (lf 7449485359) (lf 2023635) (lf 819738703521300504) (lf 972878683709308936))) (node (node (node (lf 900799099506311300) (lf 999903583229689918) (lf 900799099506311300) (lf 900799099506311300)) (lf 175926223028256) (lf 3227975) (lf 9150449851752004452406)) (node (lf 12282175639) (lf 1646737) (lf 83568923705355) (lf 1026930672914759752)) (node (lf 12013838499) (lf 15369789635) (lf 126450682986507) (lf 125351439925338)) (node (lf 12953460911) (lf 2023655) (lf 900803496814116888) (lf 828747003763834900))) (node (node (lf 774698310208405636) (lf 15235342531) (lf 3408225) (lf 100064014581814)) (node (lf 84122774184073) (lf 16577716441) (lf 1116987274916986924) (lf 9150611991234194735176)) (node (lf 3691372583) (lf 1892455) (lf 126452897726560) (lf 9150621013826612281444)) (node (lf 1396180759832092710) (lf 1720444884563640382) (lf 83569997987864) (lf 122055723565076)))) (node (node (node (node (lf 1335435) (lf 828753601907441700) (lf 1335435) (lf 1335435)) (lf 105565532897432) (lf 3490073) (lf 94563637755948)) (node (lf 1187981) (lf 13490512069) (lf 3375481) (lf 105559559340096)) (node (lf 87971266199692) (lf 66526963769417) (lf 1026926277217255488) (lf 125351439925324)) (node (lf 26941055131685) (lf 69826438324327) (lf 7379472332187444281368) (lf 7969714090555602108424))) (node (node (node (lf 319495) (lf 130853024677926) (lf 319495) (lf 319495)) (lf 4228309039) (lf 3522871) (lf 94565114314796)) (node (lf 5704458261) (lf 1495254455082844172) (lf 3408255) (lf 105561572720704)) (node (lf 14966579351) (lf 69825498701903) (lf 6040420363) (lf 1035953265466703956)) (node (lf 11879702695) (lf 1728691) (lf 864774697781821464) (lf 108860778528776))) (node (node (node (lf 106507) (lf 13289062470) (lf 106507) (lf 106507)) (lf 106115691323553) (lf 3391829) (lf 100062001201206)) (node (lf 1253401) (lf 1728707) (lf 83572212629528) (lf 109957605916744)) (node (lf 1351717) (lf 1876069) (lf 9060728916) (lf 126452293746778)) (node (lf 12953460881) (lf 206716307161176) (lf 1035911484024651800) (lf 87970862596116))) (node (node (lf 1302673) (lf 55531042054213) (lf 3391845) (lf 1116992771199860790)) (node (lf 101715631349911) (lf 16577667223) (lf 100064618512438) (lf 1117002667207360584)) (node (lf 1035923583015338118) (lf 1108016365720846534) (lf 136348502524000) (lf 1117019159479009382)) (node (lf 101717107957911) (lf 3252619) (lf 83569998037016) (lf 7969714098252183502870)))) (node (node (node (node (lf 7158066364012550996100) (lf 96768029491236) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1116998273120780440) (lf 3244331) (lf 1035922479140929580)) (node (lf 11879587985) (lf 13490495625) (lf 3506553) (lf 1116998268757835840)) (node (lf 2080595991) (lf 16711885001) (lf 109960223162440) (lf 1117019159478976588)) (node (lf 95119232770189) (lf 131407076245678) (lf 8486276976612030644248) (lf 90169080578056))) (node (node (node (lf 1368199) (lf 999900283755282474) (lf 1368199) (lf 1368199)) (lf 864796144030826654) (lf 3506491) (lf 1026915281496997932)) (node (lf 1237015) (lf 7449731147) (lf 819738704125280280) (lf 1116998268757999680)) (node (lf 10805829785) (lf 193520556818520) (lf 9329000524) (lf 126450951569492)) (node (lf 16040452267) (lf 8121147495) (lf 900803493458673688) (lf 855785093665898508))) (node (node (node (lf 1155211) (lf 999917876880851032) (lf 1155211) (lf 1155211)) (lf 106115624206496) (lf 3539285) (lf 100062001266742)) (node (lf 18143619768329) (lf 1531272257522516036) (lf 83571944275992) (lf 1026930672914874440)) (node (lf 125905692565667) (lf 1603340847750594596) (lf 6443188235) (lf 1035953265466703968)) (node (lf 100067571941522) (lf 136905775325369) (lf 83568924196888) (lf 828753600833699860))) (node (node (lf 1433739) (lf 125907571875973) (lf 3359083) (lf 1026920779055136822)) (node (lf 119309428007061) (lf 999917878626533526) (lf 100064618610742) (lf 7114227788)) (node (lf 3288653861) (lf 59930565173291) (lf 1117018061242564708) (lf 6124985639985762959368)) (node (lf 135802102669479) (lf 3547567) (lf 1026904285038542872) (lf 855785094336987158))))) (node (node (node (node (node (lf 1204357) (lf 972878684917268506) (lf 1204357) (lf 1204357)) (lf 9076626847213796245654) (lf 3244303) (lf 819749695282135084)) (node (lf 1433759) (lf 98531217785703672605851654) (lf 3309935) (lf 900825484228100160)) (node (lf 7969822186296669536392) (lf 1777753) (lf 100064618856502) (lf 7114276940)) (node (lf 162730942431240) (lf 7315742821) (lf 126452897923174) (lf 81372987424776))) (node (node (node (lf 13221601413) (lf 7453250308979743342630) (lf 13221601413) (lf 13221601413)) (lf 172627486654490) (lf 3424565) (lf 1026915279752036396)) (node (lf 5570224147) (lf 50032947060803) (lf 3416479) (lf 105560230494272)) (node (lf 6375858207) (lf 52232909840411) (lf 1026930675532202056) (lf 136347495645268)) (node (lf 96768634421388) (lf 811091) (lf 819738700702728216) (lf 855785093397463048))) (node (node (node (lf 79791760533807327459983364) (lf 12349472816) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 105015575691422) (lf 3440961) (lf 94566456573996)) (node (lf 100615582834835) (lf 14966972615) (lf 83571944095768) (lf 1116998268758081600)) (node (lf 2886000675) (lf 7181475939) (lf 9328869460) (lf 136347898544212)) (node (lf 4362477613) (lf 16712130791) (lf 8486403077401597247512) (lf 828744804740546580))) (node (node (node (lf 9887652990688889487364) (lf 15973417070) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 14161584323) (lf 3277151) (lf 100064014532662)) (node (lf 48930482233353) (lf 14564352199) (lf 94567328809004) (lf 1117002666804510792)) (node (lf 125355869642884) (lf 15369781412) (lf 136347495645195) (lf 126452293746784)) (node (lf 1499191) (lf 3113068) (lf 83571340115992) (lf 972878684514615316)))) (node (node (node (node (lf 1335431) (lf 828753601639006240) (lf 1335431) (lf 1335431)) (lf 136902151184567) (lf 3227927) (lf 864785693569187884)) (node (lf 1140957193) (lf 15503843527) (lf 3391859) (lf 9150485886046581620800)) (node (lf 86871821664394) (lf 66526426865737) (lf 105562445086784) (lf 7114326092)) (node (lf 94569476931722) (lf 7315693613) (lf 136348502573176) (lf 8191029983444245594120))) (node (node (node (lf 1105927) (lf 999900283486847014) (lf 1105927) (lf 1105927)) (lf 8523358271) (lf 3359031) (lf 94565114265644)) (node (lf 12013723795) (lf 42336231399437) (lf 3539325) (lf 1035933474257322048)) (node (lf 10671579287) (lf 1558295504352788506) (lf 109960223506504) (lf 7114326100)) (node (lf 3154468903) (lf 2023603) (lf 864774696439644184) (lf 12349145096))) (node (node (node (lf 900803497552822404) (lf 12752191550) (lf 900803497552822404) (lf 900803497552822404)) (lf 175926222913568) (lf 3260743) (lf 8412616117599299239990)) (node (lf 12282159251) (lf 13826064528) (lf 83572212580376) (lf 109958276939848)) (node (lf 11476983971) (lf 15369789603) (lf 9329000532) (lf 1117018059967332442)) (node (lf 106114751766673) (lf 16577781943) (lf 83568521478168) (lf 828750302298767380))) (node (node (lf 81605370723245044590002182) (lf 1613893) (lf 3440993) (lf 1026920777310273590)) (node (lf 101715094462613) (lf 14967054487) (lf 864791193073483830) (lf 1026930674659786824)) (node (lf 6912663591) (lf 61029808136231) (lf 126450683084811) (lf 1117018059967381604)) (node (lf 1396180759832092694) (lf 1720444884563509310) (lf 1116976278525394968) (lf 7010456384819777716246)))) (node (node (node (node (lf 1335443) (lf 91270471270436) (lf 1335443) (lf 1335443)) (lf 136352328261814) (lf 3244315) (lf 94564040409132)) (node (lf 10805715081) (lf 110514274869385) (lf 3408249) (lf 1026926274868248640)) (node (lf 2214846491) (lf 53332287234073) (lf 1116998269764829248) (lf 1117018059967332428)) (node (lf 24741897609229) (lf 13503516619794991923246) (lf 774702704428941336) (lf 8191075019440519381000))) (node (node (node (lf 581639) (lf 7010555475006696325162) (lf 581639) (lf 581639)) (lf 8523341879) (lf 3359035) (lf 1116987273641721900)) (node (lf 10268876947) (lf 1695823) (lf 3441023) (lf 1026926274868412480)) (node (lf 14966841503) (lf 12913153249393756454942) (lf 9328869452) (lf 125351439925332)) (node (lf 12819243183) (lf 135255098540210) (lf 8412580072309605793816) (lf 122054918258696))) (node (node (node (lf 221195) (lf 972888582535184458) (lf 221195) (lf 221195)) (lf 106115288670369) (lf 3424597) (lf 1026920777310109750)) (node (lf 18143619768341) (lf 1728659) (lf 1026904286984699928) (lf 109958277005384)) (node (lf 368677) (lf 59930162520133) (lf 8456405003) (lf 136347495776346)) (node (lf 864788446912544912) (lf 25233924214) (lf 83569997873176) (lf 6125057704176870785044))) (node (node (lf 1433745) (lf 55531042086981) (lf 3424613) (lf 100064014630966)) (node (lf 119307817394327) (lf 14967005383) (lf 100064886947894) (lf 6040485964)) (node (lf 1035927981061849222) (lf 1071983720075411622) (lf 136347495694347) (lf 1117019159881777254)) (node (lf 105015777091751) (lf 3416479) (lf 1116976278525444120) (lf 87970996813846)))) (node (node (node (node (lf 9463472261) (lf 12349374500) (lf 9463472261) (lf 9463472261)) (lf 136352328261784) (lf 3326251) (lf 94565114150956)) (node (lf 1319057) (lf 119310502109321) (lf 3539321) (lf 105559156752448)) (node (lf 4228112411) (lf 14564270233) (lf 109960491597896) (lf 136347495776332)) (node (lf 97318390243469) (lf 1958065) (lf 774702705905336344) (lf 828753600028393480))) (node (node (node (lf 1630343) (lf 12349423658) (lf 1630343) (lf 1630343)) (lf 105565935550638) (lf 3522875) (lf 1035922479409578028)) (node (lf 30238247673875) (lf 7449862223) (lf 819738704393715736) (lf 1026926275271098432)) (node (lf 12953329823) (lf 1585320401457315872) (lf 136348502523980) (lf 1117019159478976596)) (node (lf 12819226791) (lf 8121147447) (lf 900803493995544600) (lf 909828289194442764))) (node (node (node (lf 1269899) (lf 14497022040) (lf 1269899) (lf 1269899)) (lf 106115221553312) (lf 3359067) (lf 1026920777310175286)) (node (lf 48930482233367) (lf 1531272257522515988) (lf 83572212711448) (lf 109958277054536)) (node (lf 125905692565637) (lf 1603336999258325028) (lf 9328918618) (lf 125351439925344)) (node (lf 2523172) (lf 16712122584) (lf 83569326850072) (lf 7010510426915794632724))) (node (node (lf 1695883) (lf 125357748953282) (lf 3391851) (lf 9150620988537844842550)) (node (lf 119309428072601) (lf 1108007568621060246) (lf 100064887046198) (lf 136347495596108)) (node (lf 2617548809) (lf 61030076604459) (lf 125352782102539) (lf 828743704423596040)) (node (lf 105015642742935) (lf 3383707) (lf 1026904286380720152) (lf 972878684648833046))))))
set_option maxRecDepth 524288 in
private def p13856 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17402f80f501de0452023c01300f6034c078807d00c601740238139028204a411e83e50a82141428c822d0f7a212412682b10949011e009807b01a603c406a805d00be045405980ef01da0f942a085690aa60b4c031805d00c20784215845b05c209c413c858b05521efc3d588390316011a078c05d00be03c407b811488ef11dc25b48fb83a2097a479c8f305b90f8e1e4832107c523e60dc814f02e923de0da88bc91eb009c03648e58716062c2518437044522f60a481749133027412b81d6895b0f041f6412b8256023204bc097095912c6258849490eb00ec43a4361868e0d8243ac03f05f900a601480ba8b0b11c4255456f806622f2223c899088d158611b886f10ea0fba2a6c87307d5136e1e583e0890323d42b0854d060e15bc2c288e5064202d426d4473816a2392142c473090109fe13f800b050909960138265050123d62b783030b0923ce22d84aa870b0e1c1c248f188aa11d41ad83a7874e0b72113c22f044d15be473856e91df0334476c3d1060916261e882048adf15bc2c483bb07aa0c2c2a648eb846207ba474c3b106ce0d9401682670501239e24b8439045110ee114843b11320782196c3330659239602b805b065e0b4c230845705bd238e1dd83d491c3125c1ea446f88da11bc22a849905be0e941ea48df869e0d3400e48dd82720d02114c05700b208a2206c1cb0819202e468824c870b016c02c83849007232c1ea47f188c212641ea4385868e0e12197c2d3065d1fbe0038160824f00a40b2412382460474401412382461fbc092880a8247048c08f81270fe1200e090811f100509b643d811484d709b413583b685830b0414848cf85a60ca2259c1d7090b022c1674133826600ec242441d883a06321fdc3fb044512be0ef88ad088a092a0c7c2c1059d043613182808187030c0c7810c895b008425044a78152034a252c44907cd126e04a806c89230f9c224824c84d309a413383b6891710bc2114489813e0b3a104c3d1041508061e88202818b08041d7820880ab0294062404780aa011a243c02902c1063602c818c821b015c0864287806e0a1a062c033018911de24d84908867126c2194473893611da225c4a7094911262258448887f112c21f442d889610b2238c47308e1118e239846288b711cc22d44838916120a228c48b08a111e62458478875312cc1d4447d896611f2220c441091111a6234848687cf12bc1f344ab895a0f9a252c4a507cd12a625583e6891b12a41f343a9891a0ea20ddc1bb032121ee049801f094101b602e806c82e700f40b94177807a05da0bac03d02e905e601e8178832301840c84291807e0a42069c03b01a5014601c8050809b00e4026448f878e0f7a0bdc03d02f512160e188c0825300ec09480f501a51086214848b0841119e18e8302883b0294019841c8813056443d40b1818e02c219bc28b060101be0378409090a119c19b4417837a0e72207c0a105860232206c1d301190aae03182aa880b02540d34403881a01ba1f9c4a7091e0ea20c7c40f082d0006000806f080a0fca0a5c14b031d10060a581a283370184467418f80c2066c0c7406783a2068a023c031011e019c0238401080522de01e88b691b704c446cc1b70485235e23f88d5892e1096253842491a708bc1254439894e10e2468c499088d233e0a781b9032123361eb88cb87ce125c25384a48837122c20d48c985160c12463c14104b522de0da88b688ff0eec1eb441d88fe1072462c1c511870e4c1d0449989361262205c40b00dd11562538454896312cc25888b081e703cc02548c1858a0232249c2c90671012e01c804a83f300ec09981f901a5012e04d804a8803124c20040c38066030a1fac03307e910de2598436917f077c457c8af07ad109621281de90fb0ea41f3887d09190ffe1ff83ee880f101c037444d89261132207c493081d0fd6037840707ea103c06244a18072012a202c4a1080922f6037840708ff0fd420780c282cf129c23f416382c600240b3410f80be02b408748bb80ea01dc12348b9807a06fc45bc14902e5013e01c804e916b002c450c01b02c12226011888887ff12c41ff84a389460f9a43bc05f021d09061dd8876847f0904043823e886b022412143fd87fa10d21fdc8a1086d05460a88153076d0f6622d83d907f61272459c0cd040d0fde1f383f7094922c61dd83ee9137226c21b48af892e22b6253842487f312641fc844704950fde1fb846d067922ae25883ff08d60cf2454c3c307dd229e09d824c888709340f78443085f12cc21748a5867a1154253846c884f109c12683f9088d228e25888a18966108a44fc1e1111b0f9c4468426913b05bc0f6449189220ea222bc49b08ad10561fd8414887b118c239843c88a7114c22fc4b308bd226e25984949133126c213489783aa07340464895867a126424d846e91270f0c11881ec8033001c00c828088231214208489180fe021400e488f87ce11dc446c49b09510c0e1e483de85fb0c0c1d682fc91170b0401f829504c60a42444c03901360a740264887825a2216161833891070f9c12584a5094e1112440c3bf06320f6243fc2a907120ca41f3845f10fb12cc251487b87ae0d7424b8475894e11d243cc19907ce108424584aa90ef0f5c1f68875892a21ce25984b090e30c541ed486f877e0f62436c22d044505ee0a781b902f5) (ReplayFast.packedGroup 6 0xfb23edc349077a1f6a483c22f08fe226c111443d887a0cba3f8c3bb06161fc4280490585ae0072481c3b107560bea480c8a307d923fe46a83da91fb125c1eb48dd86960f1c1ba450185a61402463c2d7076d22be18282fb01920c92229c2d3065e114c16e48ab85ae033c476488d86661eea440c76906661d5a0e7c1cf034d12c625883d490fb202c43748498896125c23f484183c60b8a41cc78f0a3906a646583da828f06a40a34561878615821b0c38706c1024e11888a8803f007c04943e384260f8a413c14902e5206e18f82fc903306d40bc4813802e001c0b24805829205da3fdc3b5040d1fce164813706710dfe42d886706fe20fa1b0c27706c11fb61e7834b06e91fae1a9801c813b02740a247e1879a0dd21adc38d06b51f6e1eb83f3092d1346268803f00760c2c27082fd06620fc23ecc2d305b911b623683408faf05540ef458585a61f5a2b7c5850681046608c856e8faf115416e456f812215ba3e9c3b504151f3e01f803d0f970f341bc47c5831621b23dfc03f00760ec41d583048f7b0ccc271436389920d8a3ddc4b108fd1eae45781e08f4b0d1c1c3835c8f2f0d2c1b3451f87620eac180437b8a3e1e821bbc37b07560dda3c7c2930f0b021403982ce8f0305640ef477d810201cc06a81450a9b00ec01c854c8ae70f2c10783e08ad302d4171455f8a8e21d22a9c4c903bd0fc61f883028887110c25e454d8a9215343bf803b0072153e06b878a8a9b00ec2a480390f2515262a480dd01c61f1a2a4c7cf01b21fca1f8c3f10a8f0214040833887e315241f845378a6e151c06c80dd0fa514de01d80390f1e14dc3cb454981aa00e4006800301761edc2a380d90fd9151e01d88048a6f035c3c243f186420fc2235c54d08d50fc61f884d489bb109425a43f189c613441ee830707e214dc260820f097a0f0c26e853d91560faa26ec03f007a0e4c1bd84d9072a137229bc1c509c600fc01e839f06f613641e0822f0a6e0fba29dc231115214de1258533889212e21f8c3f10982083c25e83c3007208dc45484b5096e22b421981df03da05fc28fc17d0f490fc6268822f07420e4c45583f08a27037407187ca888705bc26c441f830205fc40d440b807e00f4152c34b06f1072608e811f0885063640981811021049603c80770739015608e8054806700cc092840a8187047405280d70185024e049804c828f00dc1b7805b06fe051c0e4818d083e11041cb41c983920a941cb447d88fa108a0f1c45d085a078a245c3a50915143e1a58364856b12a422882b48a0b0f4417d450186660ca227fc27b04fa007227bc34b09d70a2c1bc401580ce0052074c3c707c102f61e2834910f9005600a80e9017a13b42c5859309cf08dc47240e981d213561e483e087cb0c741f240bd802a03a405e8504882b161419f40bd80fe01c41f2831d059d00560748015017a018c030853b0abe15cc0c582a910710abe22d82dc817b005415784d5082a0c2c05e4415882a0e2c2a740bd827202f4272c4710681135615882af80ba017c0a081150166078421683e707220aba05ec49d095621bc05e4015802a1392243c31f05fd005627383bf09d60c2c1ea8497093a115423888dd002904a645681e081d303a4243812900ce1352274c1e1085a127c1ea44d589ca0efc27584e706160f5424b845504f2005602e805f022a02cc27984e8800b01740028061002a05940d244cf86ba132623c8428854f0f3419b42a588d2102a000c2a5054e0002094c0e90252121a262c237048112fe0ab84bb911a077a252c34706b9105626484f70a92232c44042af871614f2094c05d00be086c0a0811501660784215842d08b61294094853309e614da074c04700fa00541098173097e084c158825304ae0ac409c805d0026001403080150176068c0b080e90a8e133c27480b502ae1f143eb81e90fb103a60388005094212ec21582af082a116c26a854909d602d4169815701d20b7c07087c4897707840ef84c5016a055c25d44c582ae139a157c42d055e131405a8533094a139a262c42d098a12ec252c39107cd0b861548328855f10ac22d8071000a1284031805d094a132426284bb05a6055c17087db055e1eea252c42b08b6105407484fb09ce01140ab851f0f8a0c7425244fb861a13ce16982de897f12fc27f84f303c210ac22d84f7061a0b7c16984fa89e702d427b44a5894a03840f487e081d303a43c081e90ef912963c080e10fd5121e023850500fa00542798173090e019c27644878ad21504031805d00c2005402f8193090e0454129858b03160aa4252884089e708f427685410ad2018c030858b02ae062c1548818894b1fec0f4882689170b7c1fec1e1085a1172158c05d0026001402f80bb022909e60a0821a847b017403081a4844312a423c835a80cf0174030806681df0efc07740f181da07ba077c1ef07aa03b61fe849e817b0e2c2804047802601ec06980bd01e203b402380ef008e004c03d80d3017a01f402e805f045608f40a081150166088427b84ff09e613ec169830b05be116c2808389095508861df81e1091607ba094c53b061614ca077c8c701dd03de212844481df03dc09480ef0a1e0c2c28940ef877e017402f822d01de07bc09c8431022a22b405981e0825313dc18584fe81ef018402f80f5900e20ec110884a81df0efc116844281db)) (q (ReplayFast.packedGroup 6 0x25dc49c818b10f1058609780ad01a502e603b8484803701ac3c18795005202e40b0801b069e0a041b2479580d6009408a878310ee1e3603a89628f07005c3f746f5805a0d92035c6f502860504192836711d20eac443806a85bb1d1c16e876a8deb00943c18797024a0d9c1b58243069a00640e682810dea0e723c1c02506ce0dac1d0834d0032028416782810deb0224015898681c7038c3e8878301ba1f22347c16f0e59196e0e881a681c7196c3c680e30fe9196e06b80d90f290b763bc86f50e460b743ad4025804a26341b542fb83760972035c18f05f50096035802500d2126e0e88242804b009424d46518cb624b4118867506661942213c42703bd1626066868f0b121e8e0df81748247070c1ce406b8f460094035812302c20d3c1b24807878623aa342c22d0d091e6e1d583b1115e201a345c22f049903de07b894480d71e6c345834f00d601a4091850f00ba0b041d583b1100e067c45748079122250c00e47a382460daa3cdc12306c91a2e091864d869a0d92282c68b0a09090e12183a0883f062c4c242c3845e1932091c2c302460f341a5802700d20a04131837507320b3a132c2650f36107c40a479f845e2392091c12305851b9e11783f8858f0f4446341dd83b20772062c03d01060312161c027093507d60fa83b685230f4406682c70602022414842b78b2a1a02132c79f0f45048e132812284870b14167423387a20a04131868b05f507760ed801c833f0b0c167419d838205d2091c98d033e06740ae806911d2009c14082630032048c19282cf01120b0c3734147828e16fc18c86d4828f0c4c18585c28247009c140826300320b3c0458089056e0b141618175048623bc43b821703ba09a409188070d0e1aa40a3886707d2213a0a3c82f10b220f4432884510a621341198146900f201c41d885710862144416885d10c204840a34123842e0bd4091886710b6215441f8847028e20c24b2c34f06cd193611b864c8dcf141406982fc8d031b9c34089650e6126462428190931f0e2434a498d804e25fe140834d06cd0b761c482dc8f3f060c0be879e9293085c42f48b38aaa163c185857885af0f4416b81db076d1ba63d78847030220c232dc65b0d791aa64bf86e91291032e06581028d1f0f44459468b91de0c92343c6870d1e1aa418486bc8d0f1a1c187830b0d1525fe37a874706121daa374c30f06161ba232dc65b12fd20a611782228f4720a420f87a28cd700ac05d466581a223b232dc6b306661af2328c66b0cb6199432884610ce9262e21984b6931301e40448144930f21dc08a498583be08bc1fd44dd89ba24224c1c22f0a0d26060b7889292ff1a7435986a908c21a3a4bec22f095925ee18588fe92f305bc3b240c58076020412180c48c2301a40d145978be20c4437045958b2e0c3c18985948b2f184418d859692ef25dc18783130b9125de36b831b0bc50cae169832a86c70d8c0ef492f84ee24ba4bac21507c10cae19584a2925f09d436848b1866622c23f5c3cd076e0d443f548b1892a1274439847111620cfc1158139125d12c61dd84b092e70e3c1c3864492e30ccc2f74929877e24a24b7c38f070e18aa4b6c34507e525ae1e3896984220f82235c46b067d154e26e8092894b05642a984a4911f229c223c44703c10ace15482b28e2b02d444f461f8276166a191c32307bd0d8638a861e85ff223c1b042c785fe0c041638338908302d442042e3816a0b8a4b3c365005a05824b2c3170db1258e04482ce92c30b541db432b88be0caa20ac13b082911861388309114a1f6222bc46108ae1f624afc0b509f70ff427d495d89fe0d92450c02d11420a024adc44b096a0faa4acc34b12a1255e05a84fa89d70f3427549558fc2254e0e0817292a30a2c3f042dd85a60aa4184827105ba0acc228845887b30efc1ec494f929e0e441c4860a929f19641c5860687b30f643ec494d84e21f6244ac89507a924e649c8391071218aa49cc6fd07161852104c0cd041116162c289388fe30aa43f8493992720e241c586168c6b18d41c4838b0c3118d638783910c691be637c83890e5d1b9e373868092970c2c18783130b851b9e18683110dcd252639983150db5179e39983190bcd251e1df81ec8d0f1a1c3504945838e092a343c3150d0d1a062fb85cb06121792261c78f09850ad61dd83bf077a1a02032c0650569250e04083390f7d2506038807b028a0ac249fc93f07120e2c311493f8c8e0e44390493d927a0e241c58620927b19141c8871e9277050c12e49398c5e0e44383493782ae077a49ac34b06d124ce11583f8926306d41d0492f8436096a496c66b0d6608c43ad40eb808a03aa37dc389070e1bea1fcc3f907ad24ae44a88e2895f08c4257447b871e112a157c2af08f523ce16988f292530fcc470492784ee23c2492c0b50915248e185866e85c70ff41714921868605541b3491f86420c0a31cc8d510dd12a61de83d6890712a424186388e2b0e1c48f463986920e541c0461f8c720e3c1c6861e8c7318e41c88714923f0e2c1c4861a923b07140d044e98616122e24584e892370e241c3870c92330e241c38716922f0eec1e0876c922b0d1c1c3835d911e0d72489c34b079a0eda43ec22d10f924463c7852c8a131e3c284452b8f1e14aa487c1310485013604d804c921b02d40f0490b819a206a484c3c30462) (q (ReplayFast.packedGroup 6 0x160e20c81848993056425d4485912e0972235c217123e0852203c27706c50b26164812283b30ecc0ed81d912b90fde1de88be855b0ab41fb4337871a0e243b8431b863e0cda17ac33308d5079638483910c6103960ac80e503c9013e010804e85d320d4412817f0f710b1e13b835a81cb13241af40e1858e03843e380e50f15038607080db0efd080e0e8825883870ecc1d582028257070c09541f5890a08dc2c1415182a205d2011c023094103ee07d80d305d20bd40fa41b180b206c420341478d02051c4a5831b062a177a2d1c38f071a188a2c7c31306321caa2c4c6b706161a8a1dbc22f0d810bc611786a285cf0bc417383b68b07121411685ba890b160c2d642c3858612122c3c86f0cf9039e07080e501ce1f0a144c0b50ba5082614482088b0b207c418817f0f5d160e11785a2831b06343cc414d829a058a2bcc175041515d61e589688ae30264028456d852a0d922b0c86f113621b206cc0d90fc512961c384a48ab70efc45f454f82b2055c3194221868a08822a5c3bf096514e605a86008a67056446b44d989b220641d041e9906220040f4884e8a4708b4436824b0a43062448e437b91e223821a8c15906a1099e133801c81db08dc1df889d01da11fa0c0c18106f61e720c0c521030205fc40e4521902e060c415451d82fa1e82283c3d1019a0c021ecc30b07b10a1e11b8222837b01840de854e832306f40c841fd906621a41b7886a82f305e40ba81fd02a1098613082b9050d06e6010836502c905ce09a8884829f053c0dc817289fb209c0108077094113963ae873506161db226cc1c102f10d76066810886a322fc1d1835c851b0d44146837888ef11dc1f744d783a20972260c36f10a912b648c876f05bf0e3438f421986d2135a081c3c902ce0864081830b09b214340b3821902060c2c18383d110ea0cc445984f504621eea081c219060e13640b3803b00720b7c2568139067604ec27081030b1e02cc1e885030126228c0f044ad89b20b7c2c784ad06620f4428182ed812614cc345421989b2086416f84c107e2020c04084ad05da0f44281858f048a08c410b884a8983086419883c9095b0f441e684ad10e90b7e1e4851684331364006800307a6139416f84c107a20864277c0bb0ef90b7e26c84e505be0cc401f803b10361422272c2df02ce1e3c2778507066200fc01d84e5103613f2283c7bd099513be1e883b902ce0f5424f844907a613640408073007a00e406a813b028a093c10c87930302203a272c03f0076206c29744b189ca127216fc4d907a20b7c27785610a350b7e1e883cd07720b7c116898285bf0f5424a842f0962141c2c3816f128d029e05380a305bd13f6199852089b3021404084d9067221d226cc3cd07a20f2426c84ad8b061544006800312220c7c27080bb016a140c2c78083010200fc01e824703c208dc21187df0fd221cc1b784ac89b30ee4183816707aa125c3c783c9079a0f4426c84fd0a460c7c28e800905a625b42924523892e1154458855512ae138a27ec3b9060e0f5424b88ad0f1e150c290831f121a132a26cc30707aa125c456878f0a9614a418f890d09b1035e06c80d70f31131618e887482cf059c2ba878f08ce148a0e4c22d03d9059e0e4856d077a059c47e438183a20e820b3c1c902ce14e42bc856d0ae20d241ca838907020aa42ad41c9807e00f41bb83930af2090411581c9098a13f20e4c03f007a00ec1e780b90766082a000c05b0001045e08b81c88a9f027c46044b390160f5a223c4470d150b7618f8106858f1f9c3d680d90ffd073e19988a880d301a40e742918046013a140c0cf040d099e0ee82c684c708bc2134233851e08261cc87e081fb25fc1b540f5892e161449c40b9879e0de2012c9890911006e1a7815d06cd0026004834b0a1e03d43cb815f0502098c0ae802501721f2c45b839f0fd9002600d8009043e03d40128325041205540ae80b9038a217c340826707761b9c2594009829608cc00480f50036009414882dd06ca153c1a683b302ba03f42c4429186d608ce00480f50522057c00d88e903a60b740cf82330a9f085c11f8651109d121634286ca8013002400d80f5004a0a440aa815f02ba099c25980b903a6153c07a81d306ca0d340c7819f0909153e474854f047e08bc427429181ea0094104c9650a010026004864d0411099e35488fe8173068c05c81908413006c01280f50012099c10b836501fb0ec41d98291029603f407f81cb11ee0454487820889671a1c2594267834a069c1b481cb069e064205bc3d112c102c605b80b08013006c10b80f50012002c133814b03a6153e0cf8232801303d401282810012057c280c1a5034e072c0c8445788ae14022a4c22f1202077a0ccc18b0331065e40f87c1032e20fa23ec5490f26153c3bf4383831624dc23e83828f93231412540f782ae03da3cdc19504951e5646a83d48f0706541114505879a231a259c8d511c512161d883ab069e141418280470f350896116822483af01c403e81d685f7080c104821e81eb03d415bc14b0a1e22843cb414b8486049609283a081eb006c035c0a10965006e03580250036050c07a81d102ba26440d140f58036050c121801b028201ac088825704aa03d415b86811296121207ac14b064a03d20a6c3b3029a259a00dc06b004a006c0e8815d05f6068a242c155038a) (ReplayFast.packedGroup 6 0x255413342dd92361d7a16ac38b0e350b462d483130cb90abe16982e0854b1d04185876682ff19c4185866080f3163c0bf40778cee0c2c333407580ee01d403c8143048e0272148c2910c120e1c305429187160e3c33c427792de189c1c5873684cf0f3427b426587220e2431f425b8c22090a127c3d5092e22b43eb8796848b108c2178892846b062c2b0421987320a3c1bb41b591f206d2026c04d05490816040850e836b05d40da81a0840705d40ce893083d309f40eec08d019e1a120ecc635061624e20c8c3b3032106f6027829106d506461d5819081830e0406082028323081c0c8820482f306d40bc419186021e8a0c6c3890552120a026c04d054505fe2f9830b0bc101b6003806c828b0b2c0a2416d866e1c620a2c2cd007d00ee0a2803b0dd5059e1d882f706e905961d883730609051601d83890d9900060678000817305c405c412b847600fa05dc2d50175044637686d102130e34264410182b20e3420340e786660ffa071c191034500060008266816f000405b40e180021eea062c0010f150306000812a817f00040ec40bb80021faa04ec0010909023600088de810b00040de408380020772040c00109fd010e000840c80830004207403f8002023200ec001003900f613b85bc80770e341c386ce807309dc0f483a3074a0abc1ad402f8a3a2382008c30b0351003e36c892f0dd9000600083f1066213143c2400d876a1a1a000c00112221e3c000852f0a6600242924001843200040b384e1098e132c1d684e300070ccc495400181aa000410d8003001a02ec0b380850102003c2a1855506720ccc01f8536801f0c3405a84e90efa1592000c167010a00f401d8039005e00440068003001e035405d854d02220aac07180830a06154429f8565016a1dfc3ee87c70fca010c020816d02d602fc0608000810703540428011055600ec01c8003001a02ec07083070a9a04e4041803b00720384183854d027213d427c80b508de1f943e68327067d003e0b3800f013a131c270830b09960b4c062825b0456038c25e886f125212541a1842f128e1f3c22140e3810a020419c8100818b059c04280810272031425e8339007d03161858082813b003c0a08108807f003c01f803d007604041e888ed04a61f4a041c4b110dd01ce0b6823503d9003e0628073010202740a2817f031a093c1f88331010600ec122803901ce038c01f8003001e08540b2831d11d223b20c6c0c5001a00a20bfc03d007220343cc817f1021051628482450276059a039c245018a14240408073007a00e40b3814502760632122c083018a130c122821e849f031410f808281cf00ec01c80e70f12036c3bd42458a160fc20c1c22d0f3621b2081c3891199031610c8083018a084448881030f1e056429281550a1200f401d803903060d9c3cb83b3075614a410583bd1265040e04180c5042224443c7810307ee14a2081c78f079e102c29289150a5503163c78103018a247c29641e9871a0ca2081c083042e040c19140c587ea020e0f48083098e031410cc03f0076151c40d4109807600e418f8108810707a40628083007600e412280b305ba040c0b384e1075a086419888950776138a10cc03f0076040418287bf097a0b441df863910de132c0aa849707b2112c1f9826f06ae0862122c083018a07a42af8307063e122c27041e9801a000c06a84ee820300fc01e803b06f623b2062c0c5020202cc0418911007600e40068003107202ec0848307091503160628139010624443c7850909e207a4183824483d321bc24f84490c72093c0aa81c503d1091643a833105d9040601d8039020211f4261408389b6020a0f4c03d00720992041c3e501060204122878f09e200f401d81e88a13142428d450b86621312284c50908ce145c0b385090a160eec286830b07aa225424b833110ea1efc14d83650a3a14521b8c4d902de1e82180c34f02920d9a150c8ad03be24841f941b983161d7a026c02103720132133c3d10602147c1da80b7816e099a0dcc88902920dc415087a70292008401c880502ea031c0b2807d11be06e2150c2a11112052414c851f03711eee18d82d512091e9e0108165069606e227ec33905f90dc601084a100ee22f4444814909fa0dc40dc44fd8f7613f401084a100ee1e9c45e47bb8042128403b88bd111205241b981b88f4f05243f6816481b303643d3476b8e8e0c343b5410f821e04523c5c78b003613fa3d6c9730c760e2c3b74461866611821f7c3c106660fba075c31701d51e4e117879285db1e3c27882ed0a5d1e4e12688d108fd1e2e1b288df02be0daa1fac3d3042d0aee02b8327057601ba15ec2bd07e91df61fe84f28edb0564351475d923e25d2373c7d501ae1fda0a8c3b302a11b2e39583870e5d1a2e35283950d4d0bc6178873a86830d044714687875e0c02342c29b1116147a28ec38d124d04ae04f812a86370f3418d4199871606620c1c1830a390a360e881a0825f0f34146410f825e043a268c38710910bfe1c682fe875b0c1c268418f852a063a1bdc3ad0ff50ca613b830b06f50ab625588f308c60ab41944681871a112a328c7d906662292219c43303d919361e9800883830f1c46e82a50f2e070441345bb861e2532095c2c502550d06468868a8403080406941bf82760d020a8c205040e06fc0a842c7868a0b1a2d6c3bf1199)))) (q (q (ReplayFast.packedGroup 6 0x57c362822f0496112413cc3e704f21c72140c71d085a09e41f3415f8eee1cfc3a9815f0cfe08dc1e182d30eca039c0e78333096a11dc21c828706fa1dd2073c3c3046e039a0afc2810282083412f81c503a219040af877485030a040f0842b08b61cfc300876512ae1d4a140c5390e7d09e61c48774813b02740a1803e84b325c430242558f060fe2128c3fb03c109061e181ed131622a211ec231111d08b617581c08333071c0afc1570332108449b415d82be057400e41f5842a0f2c10f4103822e040a0edc1570c4d009e01680270a0107660aa84ba8133053c0c0403790f602640284031806200dc3d441d78c1a187c319412d83ae018428c859309da04b411781f4825b04b42c541c980c601841bf858a826304c408a41c38666229427941b587a206d205bc36506ce00b405b41bf8dde0ccc36e41b583b60a020b8c0cd063603840b8837a822f045c2f340f58a6603d20d4c495093e21cc22487c907d9066e2e985e104e2171201ec3230079062e1aa81be8243048415d40b1831606a2008c0b101ea02c401c87190ec61cec19b801081eb13241c687130e0205644bd40b18162196c07a887b051a07440cd818081eb02c40e8814109ae08ac4618240816303d4058835081eb00e407a81c9097e18f207ac03901e905462a781de821f19f4116863c81eb0d8442440c384ba09e412c40b186c200e63cb864d007208f4062896506ce043c06183d307560ecc1d881b501ea031c058820b11b6070a07ac3ab02a100e61b5826f00720f6c07a81a8838706ec0d04151819e087c0a8403980720764466418f811610d2087c797021d05ae106814104bd043e0b582d10c9a030c0c7828304a2095415882cd06d625940c888f5010202a4087418f831e0b4432680c307a20d9c166836b12ca070c10183b311ea095c105810f019e19aa0c7c64d06ce0b341b5825d0536063c443890285a3030c10680cd032105461d88150850719341b5896504060a740c041c386ce259410181c284d30e541a48382832306441b34105819a041211ac141041a0d72061c02f02d6030c3cb894f02fd030e01780c302d71e5c11a828c81871e5c1df83d702fe1eac24b893903b211540b5826f05b2030a127c38902fd08d61c082c5082d026604c81a6845b055c2ad41178616045a0b5c16b12721f6430b83890c5d0896076860683eb071c41b415382a6023403e817482ff06a40bf88cc81bb20343fc80dd0f39028605082ce82d724e41c8838b0fb21c1a007c16b001d07be1db87728393168c077417f877a0efc0bf41bf92320b7a077c719072218f2060c0ef01821e1a01ec5bf007a17120c5c5ad01bd061e1e183ed086612da0b5c16b0e7209c413a871682d709cc13a86fe825b062c2764117862617e2081c76b0c0903c61d783b51191036606c87fc81df144c37340db85ce0de205dc5050176007206bc12d0925030606b8790813723ec03380c080ef026c02840738832061a01cc3bd07760a92017c02f00e6196401780730ce6198c1e980390cf2002401780730ce6198c18581be80e700bc03980ef071200bc03b407380e607bc06d40ef8ca60c2c32a40df9246197a06dc02f01b606a403bc84900ed036e1c383890cad030e06d83f2805f030c01783bf07ae125c4568495085e08d417b402f822e030c34d83bf01860f4c03986a70d760c2c017816b0d7d036e1a18368818703bc06183bf01b60f5c24b843901e2037c3e2861881e30efc1eb849708720c2c06f87c50c2903be08b80db81860efc1eb8103092e0c2c4c7844a8187072406d886f092e22b40f085ad10de125c21c8939045a089443e80f101de0b4c06141ef87a605ae0b580088393036c437849f0892125c21c83270ab506fe03983d302d70c7c4a4410382061a4206dc3bf02d6200c1c486910d260b4c06d4043847a010c202803e82d70efc14181030d2d03c61df856106fa0fca06fc3890b59036e1df824f0fb61a62039c0db00e6037c2f1830b0be9037e039831906261cbc06dc07305a2036c0b583bf00e603c41eb8495093e21cc22480df037e07d44a241bf8b2a16844848393072a25642ce40df82d6036c06f838b0b59037e2cd84d10b41036e06f80da82d703c408bc3bf07ae127c2248497087222b419440df80e60efc1eb8495085e08b40f780df0a9503c603980db0b620c2c2da40db877e01cc18986ab0f560f5c11b80db01e101ce0df80730b5624943314073837e0efc1ea8497115a09a403989370b3d01ce0df82690b72064c1df83d5092a10bc24b8439045a08940e4856100e607bc08b816b083909a613483bf07aa12542178497115a08d6116823485ef24dc3074269837e0efc1ea8497115a2434353421d915a1e020dfc21d037e06a41c485a4837f09a41ed849d08e208740df82f684d308744928648846b0efc0ef83f902fa251a10ec23507a6087413481550ab509a6004885f05360daa11ac28304d20efc1ea849f0892125c21c88ad046a0ca60ef832782aa148a141c3bf070e200a134c28304d21a8a141c3bf068e0e1c2044269877e0f5424b88ad121a16da11ac2350f8a166a11ac235045a229c3194165875605920b3c3cd02cd00e61858038826304c443b402b84d200ac141432384ea09cc2e742f785a216a4492865c85db099c4a9895885a30b4418583190b4d0b86145801b0696) (q (ReplayFast.packedGroup 6 0x5261eb83bd090105161eb805680b7015c473847e80b31e94142838480af051402b805b00b215ac0a7855680b301640a4814d0a6a128c1c4856280b3015c02d80590a221574018843d044d052621b8228828b05140a48591028a05242b3814d80ae016c0a6832c829305240a9805b00ae0534196855682a7016c02b814f865e0536232843f045105261f184cd0a8a02d421d41458aee1574181830707c6011c23984d2827f0e9c1af409d825a0272095c239025502ee20081a6810319ec3b0874f01ce1dca026c27d04f6020c145834b017202ea000c3d1051601341338959000202e4010808103f601ec24982fc80f303d403c412d827e0972090c15902ae186a069c1590ba501b60b084a701a601b408a411f902600a208ec2dd12360e3438741058aa608c429d817d048103e613a884081e70ccc29e40e3868a1e040ac84ce80bb172402e84a5003d017607180f3091e143c183826f0b9a170c2e0805d08ae16fa079c5cd0b8e17040c685bc80fb006c03e40e38b96002400f84d10b99034618b831100610006003800081730d4c05c407587120aca026c04d126901c60388074819f15c449d8050815b002400fc0d1003e193c05685730d1902b6377822f01ee184c01d8278803f1bbc11b80cf0d1a02b421181df02aa007c21884390446062414680e2803f02b421181df02aa033c34686ef046e0f0c0f6816902ae184c0e8865b003e0602056c437019e1a340f380ad0a4e01d424d8162819f03cc37784b5097222b421c844903be21b446981550306033a079c6ef012606fc37140ad8dde193c1438189051a02b430940d18dde1bb446b815501a2004434640e382ae184a068c6ef0dda0eec1eb849f0892125c21c88d702aa08bc48388d304aa033e0c481c50342184a056c6eb09ce1bba054c02d00c200b4235801b02ee20c401784d512f219d2016c02d07020b1400d81230137074426b811301c501f61c082c5091201f40dd84d6805b026c287834b0152086c0e0856d005902a61c0839b00ce026c10980a905c21e32054c14500110296059820d0282025e18f8104811f0c1c181407382b2071c23d8072811b09cc1c6815906c501f60e8825a80c7053c45c81a080bb17042e482a90b79015637a836680a70f4417d404f82b2055c31e402382b2008a025c28b079a0c1407883b1017500c602580470d4200c431286f904f1012e02386a1045e1cca023c0550062189432e805d00c61a3c023872b02b2074402984d9102d011e01886250cba018c34780470096177c23386d5008a006c0bb87a1006f013c01b404b8cba018c34780310c4a0174023804b042620c40bd88190341018e0238467008e1cbc252872b00bf143c016c797038200b4086405d80ba1cac0ac86cb0975017602f815500ba011c030c3c70eb9017e32e87970d1e1364235883080bb1a84396865d03be108c21789810e65014e396804700a6097412f822b041e19741e2868f03da1094218405380a601562b9804680a71974402868f0096177c04b80530daa01143d0405388ce011a025c65d0d1e201402382131061011e39887330df22122018c0310e560e3c25f40318062011c35081930096011c35080310ae6197449b84290836055c34784d908ce061441886d5008a084c2ef404b8ae6123c1a587970382053417340318e661cc40188848808f0664397403187161cba011c1570b35008601880d1019a008400986e9004606d405f8201036e0512018c02100460f4405f82068047008441881e70026017c030805300ba018c3e087af107e216c404808f035e1ba4011839f1002219c08e80a50579008e06680130042099c011883100c220fc0d787af00ba1f04047805f1012018c42d803508ce1ba41cf828303920dfc17982f909be217c43183190241008e03180610b021ba41cf837e804300540098293029200841b6828b05da079c018802300be018402e80630f821ebc41f885b10aa202404782610572113c226841100aa20040ff884f023e06c2011c021069600540a482ed05ae0812010c015029223dc0ce83a0802b004c1b583670f2e09f400a80210b0a06440678152804300541b3879706d6004c010818103f61a12010c02108ce00e43cb815f06ce0ec40098179004601f403f858b073a0e5417440238f2e0d9c00a81e906d500560098367069e1e5c0bb858506d600e4233801502e61a1200ac02300c2017403d807d048e069400a812c80470d9c1b5827d00960232010c01306d61e5c13d803908ce0d9c1a78723004205dc2c2818105960aac02380228097086c1d583b10192121a023c1cd042d008e0bb877902be0e7414a81fd05521d6a010c36b0f2e0d9c13e803908ce164c0ee401380420dac1b3829704fa0a7c28f80f30026023406480a9015a09b2009c02106d60a7c1b382970a3e00e42338061002601740d2802309da03e40cb402180960084023808d053a0d9214cc02f002f085c00b4047804201c42508299063e22241b283b10a3e141c02340178586213a000c013002e0002141c4c110cd012e14e804b063e03241b282990a3d012e010804a80470dac1b3827d004601c40464245848a0782140c30112a5057e0af877684f30f9c21f84bb02aa220c290822282bf057c14081de82bf057c362822f0506088c21f82788507055414181c5031206540d086408507) (ReplayFast.packedGroup 6 0xec036801f00be014400580530e4a09c40a6405380da017c01d800b04fe007c139805302c60564410405380da00d40e880710485014602f800b00a200ec036801f011a17aa028c3e300bd00ee37b805f00161c140368303060e007c1f180f90ba100d602f85730042017c0298021094a1ac2010c02100be0c84181805e8043023c01a805f00a200ec010806b0062119c03ec01f01a203e2010c0210cd101ae01a813b011e056413140578462109a028c355011e00ec010805100bd00d604780570b3217b401a815b083d00d601a805e80af17b42e8808f0712016201dc2310076015c2ee806b0862111425a88071126092c126809303560cd419d8119014e028c1fe406b889617441c485ec80af08c402f823d114e02d422288ad00161e04392403b8462156401885e9121a02d421188ad048a21cc22289090126092c12681b302360afc0488056804301ac010807d0076017c2ba872501d617aa01dc03b00bd01f6005805e8043017c31680210e9101b6233805e80d7017c00581990e99017e047806b00be00bc036805f009a01ac02f807d0d5a0e34349407d80020eec11781a880db017c01cc001092e00e40aa842480d7017c04788d702aa0042030c3890895017e02f874f02b21d5c02f874f0e120bfc393405f8e12017c1c4875680bf017c01686b304f208bc047405f83ca017c0af81d90f2d017e31881e5011e09a43ab405d84ea007a029c00b0d59014600586688077119c00f4035801617aa019c3370e321e943904029888211a40a78033006a07aa00fc0510062014c014803b00d6007c4b5805d016a1b941c3889e80a300ec035801f0052014c02886db12d61bcc02e83870e29014601d806b0052014c02f86d30666014400f806f00a625ac24786d700ba0c1c1c3841480bf00ec035801f0052014c02f80610d1225ac24786df00ba0c1c1c3807c80c30144029405f807600a4029896b091e017418380b50385014610780e88053014c03083e300a6017c030803b00a200a4198807f00e2090c0e88257059e022410c823300da0592028c0511176033a014c05300c20c0c0ac807f00ba00a4038824304ae208c17780dc805300a403fc05301d200ea014c06106aa058c409802900ba01fc26b808383f2030203fc06104ae050c121407b866601ea030c05300c200ea03ec13b0add00ee035801f0076056448a86f08077014c005801f0076038a03dc2d308ed01ae005805280bf002c00f4053815a03d4029405586660cf2029c009022100ae07a80b0804f0c3c015401d823a112a00cc34506921dba005c00b0ae6009a005c46700160c0c116801d0112006200ec8850015006616780a10249002e48f846709aa0064013800b0ae6007402f82c0803b009c00e85730032073444c830307ba075447483050f1a01b2013c0b900320f2c1ef831d00d600762338019056d002e00588b501f90066016801907560f8400e82110171007600c83ab002600b41f082151282007200cc91f06ca00b402a846707920c0c4748019021a135410a8013060a199407d4021806200841b3836502aa09bc05481df0796136c108842b07be116c18385690fb217a2010c3ab07c202a4108802d128202a4009801d803a0d2c1a68467058222aa00ec34d0036057400e802706d5005e01680168027006c0168013004201ec0438135026e01f414c80b700a60d2c0ba407d87920c0c26a82e508d6244c2bc402180420d2c1198338802f00bc11f80168043006c010836b004e005407e4021805a004c00d80210672022c0c788bd00a60a62010c3c906060f8410182ef08d6082c46c82c90741004e009807b00fe0ce2009c02d0042247c0098217017e0022009c021123e002418f80c5002603240558106804300b403e821f001203140108013015602bc017823f0586036402d407d876601541d7802d08ce0f8410a808303e604bc0a581d3033d00b6016806700360e04162807d059a04ac04d40b9923e085426a406f8d5600c403783330d3d01be03786a50d4e1aac34583c10172256a037c6a700de12ec05cc3890d2101be0aa87970ed90136465800080570c54018400d809a143a000c3db060e0f5c1de83b908fe0f4c3548117054a0334000828b054e02e4485800d02ce124c06b807b01c20124065802b0545015e02b806e8233015c08c403380ae00ca0a7c0570805053618882e281f3056407c4145861a04ec094846c811f05143ad808f08ce1b820a2c14f0ea200e40aa870b028a1d62047c08f029a1d6c1ed849708ea054c3a8815902c1054e0a68293001105361498173029a05a4287826f02a61ca20b9c14f0ea105a6190848f0299055e0b7821d02b2160a0a6c1570ea205640ab814d0ea105863d2875882af247c2f880450eaa0a4c0de872902ae079c1b841578e9617c433685730d6a03ae09d80b50252104c0754129816a04a2047c08f0eb60c3c39441538be2165c171414f82b2053648a875882931e843da836f0f7105161c484ba82070e3425d409d8476027202dc5d90bde17dc3018389055212ac23185e504b2233a02cc22f04f1015e02d80570206239c02c847f0b19040e0ac805b80ae239c23f857f11ce015c02d87970291016e02d88e700ae12a4240834b028a15ec438853112a20c7c275839b0002209a02dc8e700ae0f4c02d810307b5051602b83bb0289))) (q (ReplayFast.packedGroup 6 0x12400a405983ee005202ac1f10029002e00a804b01fe003c0054035813e025408a4025807a017402980348017002c0124051801607d2027c00b03ad0136005846a8003247c000404b891e0002024c2110001011e1e58000808b002c35c403d801601ba01dc00b0d2900e6005869a806b002c34b403380161ada017c00b0b5d00b600586ba8057002c361402380161b2200cc307002f0f7c00040138016085400a4011894a198a005c00106060c1c00b800b0046004400980310a9e006442040138026008c05a84fb0041004e00080230022002c13b804709750046000800b002a084c009802b023e204c0088253010500460e880110701008e000800b002e0054109802302121782011c001002e0c0c18380230856116c01080190fb1008e000800b002a084c016802303bd00b63eb802b8002074400a8013041e02641464017805600b4215845b002d00b6000800b0056005410980d303bd005e00080150426002c06985cf0ba610a423c8467000200541098303060e005c09f402b80560084000800b02420c0c183802d016a078c279402d8002002c13b84bf0c2900ae0008303060e0e041c98021005602d43be402b800200541078303060e00c43298701078603ca013c00b000100662338052802b1354000400f88ce0002001c38d001e0882000c00307ce10b400a8781000100560018014800f05bc0c3400380d6001c001400d80661162004c05300361f62001c0030072000c026802b005a08bc010805505a601240308009003201ec006806a800700ec01084a308be00bc01382af0005009e01d802f004201bc013822f006900ee1f38449094610dc026802b097620a44698059032a014201ac3ff074a00d2017c02100760ccc0248039094610dc02f822f0446220c13c84bb032a00ba01dc02b00760424000403b8056005401cc3890005005625d8155002900d643f8002805b0004038802d0975005600a8008802f005c0cd403388a201d2016c1590001007e022801e803b0c4400f401b8612007a00bc3550079003600682e08027119c48f8076801f09cc00f4007800e0744016800f02d605040618243012a01a405d8813024e04c2007c007028e0c9401b805b003e00b413f800f008a1eca003c381000e074416581230023135c0968113010a068a003c06703a2001c1c082cd05960e6c01f812d02661fcc14583cd01e20bf418283b100c6036a003c2cd07020e6c03382cb007e074404e4003804200e4003801d00da004401d832b021608bc008803b0922227c02781390166000c08a82db00c9001e03c806b0036007401a803905a6004401d8033002e004c117895f0012016c06280c7000e0064025807a80330f041f782a109690006000801880b7000402d407b8002057a03cc0010959003e000800e80e300040c5406d80022202035c00112790186000854080bf000435e405580021bfa028c0010c41013e000871e809b000434e404980021c4201dc0010d8d00e60008742806b00043b440338002162a017c0010c6d00ae0008722804f00043a3401d80021de2008c001004200443bc802d03a21da43a184ad0e2a039c02d816b0d0500460008645002200640ad87ad097500460008769002200243a18021127a257c44f80a500b5004600087690d0600043bc8021127a039a001c0010ed21de4010888100a1000600080030696004401a89510502099a001c01100060004016801d004e00ac017838b02fd00be15a88cd127e0e440768658805700ac32380ed0c1500ae12782250c45009e01386290c7e187432187f10041009e0bf826505a9007615a86351199004601c80008007000401c802e800300740018011005e000424b80f5004e1afc0308696804f000424b80f5089605b4117888d0041007607a8763077604744664003805605540018001092e11d422588d70065000e0aa80f5005e0744010800300f2037c01383bf04ba01241eb822b0039000e0aa80f50076125c23a80b10066000c08e402b804200ac000804d092e127413b88ad08e2077c0a8804f06160152015c0f500560a44087855b046e22342a74027828200bc0a081390002125c24f84990892009c036830b00de123412682f10d020e1c37e402780be01c4066828f00d60c1c013851f0412007a038c0cd027a017c0358307004e007c14584fc80bf000424b88ad028204e40ef806b02b2017a035c0310002125c22a806b0a3a01c43ec870280e322b40ef8359089501ae0368139028201aa036c13909620002035c6b706821d8a02fc3d309ca0ef42c484b305e20c2c3c9876280a709c400f401d911a007424b40498ab619f200cc01900be016a00cc0210032007c3b087730e72118438b401980a61b042be831f00d6083400c8171009208d200cc773122e057c02986c100d6083401081410e72025c16980b303c2108c00c83a880d71dcc33d823707861d8401080810e7201ec0e784b50872088c1be876e80a709240f7877300a603dc31d405f80421d844af873880a708bc256827880a30b4c156404782b2076a01ac64d006a00ba01dc8e30b0d00d607a80350cfa007c3b18315077e00440aa8794806b007c013801f11c6125c22a80f500061c3402385bb0041000e001802180be002c02f891f007600843568021007616cc036801f008a00d4325805f042a055c07486ae8077) (q (ReplayFast.packedGroup 4 0x4402484a50bc5000e00180090e6a129439e400980060004004800d02b2040c2ea400d80fa002600080030bf6007405a877d0041001e0078007007a01740018009008a00ec0258307005a008400687d88013001c004803d00720e1c0008715005d0026003803d00ba008401e801b0012116422880750ca2008a001c0290006009c003c00f007a00840158033004a006c3284003804e0054024802900320f0400180070042197c337833307d612d422a8657001e002200cc029002a0124010867d0e760b4c3b8816d017900560148015004e013400c873b028a1d8a00cc3c100060144018813b00320bd40104051800604a425a897c809b009c01485ff0bfa00840c685d2800f08c40034029805200f402683c1000605642a4404d8052011e2528744805300a402680b50092011c08085da808f000c1e0804d009200a405a815903be1524214802f08f20b1a014c00f068a0174072401782b2137411880030f020564082842300ae12bc15f842f023606b40488029094a0e5a001c04d0092009c1ca800f002e007c2fe80030bad005e1c9804d008e005c007836d009201dc02a8051029101560238017072601643d883e90f6e0b9402f83a080a30bac3db83e90f62015413582c0802b014400a404d809a005202fc1790029016e0fd80148093) (ReplayFast.packedGroup 3 0xf004e001c004800b0006000400280b5113e03bc117844704a2223c0dc804e800b17fc2fe879f0b35000e00080050006004c0088399073600343c6804280230e840e580a10f1a0104119821900b60592006c78d00060e6c1cc811f02aa002401080050016012c183803f006a042c00680531082114c15485fc801b1c6438682890385002e004805d0006012c18380210fb21174216878080130024023873a80130024001800700421cdc025830700620ccc082865f0092178437d84148013001c001800b0012035400f8073094a18ac01b8799027600c2004c007002e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13856 : (runProg 6 (evenMask 217) (s13856,get4 s13856 0) p13856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h52 h64 h78 h84 h90 h93 h94 h104 h107 h110 h116 h117 h118 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u46 := (R u110 Z2348 110)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u109 := (R u126 (R u110 (R u78 Z2384 78) 110) 126)
  have u112 := (R u126 (R u110 (R u78 Z2390 78) 110) 126)
  have u106 := (R u126 (R u110 (R u78 Z2393 78) 110) 126)
  have u102 := (R u126 (R u110 (R u78 Z2394 78) 110) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s13856 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1388,Z3353,Z4896⟩,⟨(R u71 Z327 71),(R (R Z1760 u102 102) u106 106),Z3805,(R Z5502 u127 127)⟩,⟨Z593,(R u107 Z2239 107),(R Z4356 u117 117),(R (R (R Z5716 u102 102) u106 106) u127 127)⟩,⟨(R u20 Z976 20),(R Z2740 u61 61),(R Z4696 u117 117),Z6739⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7544 u52 52) u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u29 Z1461 29),Z3531,(R Z5266 u102 102)⟩,⟨(R u104 (R u71 Z370 71) 104),(R u104 Z1862 104),Z3868,(R (R Z5610 u106 106) u112 112)⟩,⟨(R u7 Z720 7),(R u107 Z2278 107),(R Z4482 u109 109),(R (R (R Z5749 u102 102) u117 117) u127 127)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z4783 u127 127),(R (R Z6816 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u20 Z155 20),Z7654,(R u20 Z155 20),(R u20 Z155 20)⟩,(R (R Z1602 u93 93) u127 127),Z3613,Z5305⟩,⟨Z499,(R u104 (R u71 Z2010 71) 104),Z3998,Z5641⟩,⟨(R u78 Z796 78),(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z4548 u102 102),(R (R Z5782 u106 106) u127 127)⟩,⟨(R u71 Z1174 71),(R u57 Z3029 57),(R Z4841 u109 109),(R (R (R Z6999 u28 28) u52 52) u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7765 u28 28),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u1 Z1672 1),Z3737,(R Z5468 u106 106)⟩,⟨Z555,(R (R Z2161 u46 46) u58 58),Z4042,(R (R Z5686 u109 109) u127 127)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z2585 u58 58),(R Z4631 u109 109),(R Z5841 u112 112)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z4862 u106 106),Z7103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1392,Z3386,Z5216⟩,⟨(R u71 Z331 71),Z1797,Z3825,(R Z5590 u109 109)⟩,⟨Z597,Z2253,Z4422,(R (R Z5730 u102 102) u109 109)⟩,⟨Z1023,(R u62 Z2780 62),(R Z4707 u127 127),Z6749⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7578 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z3568,(R Z5272 u106 106)⟩,⟨(R u65 Z415 65),Z1879,Z3876,(R Z5615 u106 106)⟩,⟨(R u71 Z736 71),(R (R Z2316 u46 46) u61 61),Z4494,(R (R (R Z5767 u106 106) u109 109) u127 127)⟩,⟨(R u7 Z1132 7),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z4806 u112 112),(R Z6841 u28 28)⟩⟩,⟨⟨⟨Z182,(R Z7735 u28 28),Z182,Z182⟩,Z1606,Z3619,(R Z5433 u106 106)⟩,⟨(R u107 Z523 107),(R u71 Z2023 71),(R Z4012 u106 106),(R (R Z5649 u117 117) u127 127)⟩,⟨(R u65 Z840 65),(R u57 Z2518 57),(R (R Z4564 u106 106) u112 112),(R (R Z5817 u109 109) u112 112)⟩,⟨(R u20 Z1194 20),(R u121 (R u107 Z3047 107) 121),(R Z4845 u117 117),Z7049⟩⟩,⟨⟨⟨(R u78 Z287 78),(R (R Z7821 u52 52) u116 116),(R u78 Z287 78),(R u78 Z287 78)⟩,(R u65 Z1695 65),Z3756,(R Z5482 u109 109)⟩,⟨(R Z567 u28 28),(R u107 Z2219 107),(R Z4224 u109 109),(R (R Z5692 u112 112) u127 127)⟩,⟨Z917,(R (R Z2611 u118 118) u122 122),(R Z4644 u109 109),(R (R Z5848 u112 112) u117 117)⟩,⟨Z1358,Z3231,(R (R Z4876 u109 109) u112 112),Z7138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7421 u52 52) u116 116),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1430,Z3427,(R Z5248 u106 106)⟩,⟨(R u7 Z342 7),Z1814,Z3837,(R (R Z5598 u102 102) u106 106)⟩,⟨(R u110 (R u78 Z682 78) 110),Z2257,(R Z4443 u112 112),(R (R Z5736 u102 102) u112 112)⟩,⟨(R (R Z1075 u93 93) u117 117),(R u62 Z2792 62),(R Z4731 u127 127),(R (R Z6762 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1560,Z3574,(R Z5290 u109 109)⟩,⟨Z436,Z1934,Z3880,(R (R Z5628 u109 109) u117 117)⟩,⟨(R u71 Z745 71),Z2401,(R Z4511 u127 127),(R (R Z5772 u106 106) u112 112)⟩,⟨(R u7 Z1143 7),(R u121 Z2961 121),(R Z4828 u106 106),(R (R Z6854 u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z7750 u28 28),(R Z192 u84 84),(R Z192 u84 84)⟩,Z1637,Z3675,Z5452⟩,⟨(R u107 Z538 107),Z2083,(R Z4022 u112 112),(R Z5661 u102 102)⟩,⟨(R u65 Z851 65),(R u121 Z2547 121),(R Z4582 u106 106),(R (R Z5827 u109 109) u127 127)⟩,⟨(R u120 Z1223 120),(R u121 (R u107 Z3060 107) 121),(R (R Z4851 u102 102) u109 109),Z7078⟩⟩,⟨⟨(R u71 Z318 71),Z1723,Z3762,(R Z5489 u112 112)⟩,⟨Z576,(R u107 Z2223 107),Z4322,(R Z5698 u117 117)⟩,⟨Z958,Z2652,(R (R Z4658 u112 112) u117 117),(R (R Z5859 u117 117) u127 127)⟩,⟨Z1368,(R (R Z3235 u61 61) u64 64),(R (R Z4882 u109 109) u127 127),Z7185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7506,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1443 u90 90),Z3509,(R (R Z5261 u102 102) u112 112)⟩,⟨(R u71 Z366 71),(R u104 Z1851 104),Z3860,(R Z5603 u102 102)⟩,⟨(R u7 Z710 7),Z2261,Z4464,(R (R Z5742 u102 102) u127 127)⟩,⟨(R Z1098 u30 30),(R u120 Z2857 120),(R Z4776 u109 109),(R (R Z6791 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z7646 u28 28),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1584,Z3591,(R Z5299 u117 117)⟩,⟨(R u78 Z477 78),(R u7 Z1990 7),Z3886,(R Z5633 u112 112)⟩,⟨Z758,(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R Z4526 u102 102) u112 112),(R Z5777 u106 106)⟩,⟨(R u71 Z1167 71),Z3018,(R Z4834 u117 117),(R (R Z6883 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7756 u28 28),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R Z1654 u94 94) u128 128),Z3712,(R (R Z5460 u102 102) u117 117)⟩,⟨Z548,Z2145,Z4030,(R Z5670 u106 106)⟩,⟨(R u26 (R u20 Z879 20) 26),Z2579,(R (R Z4621 u109 109) u112 112),(R (R (R Z5834 u109 109) u117 117) u127 127)⟩,⟨(R u121 Z1276 121),(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4857 u102 102),Z7086⟩⟩,⟨⟨(R u71 Z322 71),Z1730,Z3780,(R Z5495 u117 117)⟩,⟨Z580,(R u107 Z2233 107),(R Z4338 u109 109),(R (R (R Z5710 u102 102) u106 106) u112 112)⟩,⟨(R Z968 u84 84),(R Z2663 u116 116),(R (R Z4670 u112 112) u127 127),(R (R Z5871 u117 117) u127 127)⟩,⟨Z1373,Z3333,(R (R Z4888 u112 112) u127 127),(R (R Z7213 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z7262,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1389,Z3375,(R Z4899 u117 117)⟩,⟨(R u71 Z328 71),(R (R Z1763 u102 102) u106 106),Z3806,(R Z5504 u117 117)⟩,⟨Z594,(R u107 Z2240 107),Z4362,(R (R (R Z5725 u102 102) u109 109) u112 112)⟩,⟨(R u20 Z982 20),(R Z2741 u61 61),Z4702,Z6744⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7564 u52 52) u116 116),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z3563,(R (R Z5267 u102 102) u127 127)⟩,⟨(R u1 Z389 1),(R Z1868 u116 116),Z3873,(R Z5611 u106 106)⟩,⟨(R u7 Z722 7),Z2288,(R Z4486 u112 112),(R (R Z5752 u102 102) u127 127)⟩,⟨(R (R Z1126 u94 94) u118 118),(R u57 Z2939 57),Z4800,(R Z6829 u28 28)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z7693 u28 28),(R u20 Z158 20),(R u20 Z158 20)⟩,(R (R Z1603 u93 93) u127 127),Z3614,(R Z5306 u127 127)⟩,⟨(R Z515 u43 43),(R u104 (R u71 Z2012 71) 104),Z4002,(R Z5642 u127 127)⟩,⟨(R u78 Z798 78),Z2507,(R (R Z4558 u106 106) u109 109),(R (R Z5784 u106 106) u117 117)⟩,⟨(R u71 Z1175 71),(R u57 Z3031 57),(R Z4842 u112 112),Z7038⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u65 Z1689 65),Z3739,(R (R Z5469 u106 106) u117 117)⟩,⟨Z557,(R (R Z2162 u46 46) u58 58),(R Z4046 u127 127),(R Z5687 u112 112)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z2586 u52 52) u58 58),(R (R Z4635 u109 109) u117 117),(R (R Z5842 u112 112) u127 127)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R Z3120 u122 122) u128 128),(R (R Z4864 u106 106) u117 117),(R Z7128 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7367,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1393,Z3388,(R Z5218 u117 117)⟩,⟨(R u71 Z332 71),(R u107 Z1799 107),Z3830,(R Z5591 u112 112)⟩,⟨Z599,Z2254,(R Z4426 u102 102),(R (R (R Z5731 u102 102) u109 109) u127 127)⟩,⟨(R u29 Z1032 29),(R u62 Z2781 62),(R Z4716 u117 117),(R Z6754 u28 28)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7586 u52 52) u116 116),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1553,Z3569,(R (R Z5273 u106 106) u117 117)⟩,⟨(R u65 Z421 65),(R (R Z1923 u109 109) u117 117),Z3877,(R (R Z5616 u106 106) u127 127)⟩,⟨(R u71 Z739 71),(R (R Z2318 u46 46) u61 61),(R Z4498 u117 117),(R (R Z5768 u106 106) u112 112)⟩,⟨(R u7 Z1135 7),(R u121 Z2955 121),(R Z4809 u117 117),(R Z6842 u28 28)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z7737 u28 28),(R Z188 u84 84),(R Z188 u84 84)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3620,(R Z5435 u109 109)⟩,⟨Z525,(R u120 (R u104 Z2062 104) 120),(R Z4018 u109 109),(R Z5652 u127 127)⟩,⟨(R u65 Z843 65),(R u121 Z2535 121),(R Z4570 u106 106),(R (R (R Z5822 u109 109) u112 112) u127 127)⟩,⟨(R u120 Z1212 120),(R u121 Z3048 121),Z4847,(R (R Z7051 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R (R Z7842 u52 52) u116 116),(R u78 Z290 78),(R u78 Z290 78)⟩,(R u65 Z1700 65),Z3758,(R Z5486 u109 109)⟩,⟨(R Z572 u28 28),(R u107 Z2220 107),(R Z4228 u112 112),(R Z5694 u117 117)⟩,⟨(R u20 Z919 20),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z4647 u109 109) u127 127),(R (R Z5852 u112 112) u127 127)⟩,⟨(R (R Z1362 u25 25) u28 28),(R (R Z3232 u61 61) u64 64),(R Z4877 u109 109),Z7141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7442 u52 52) u116 116),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1439,Z3433,Z5252⟩,⟨(R u71 Z361 71),Z1818,Z3854,(R (R Z5600 u102 102) u109 109)⟩,⟨(R u110 (R u78 Z693 78) 110),Z2258,(R Z4444 u112 112),(R (R (R Z5737 u102 102) u112 112) u127 127)⟩,⟨Z1076,Z2825,(R Z4732 u127 127),(R Z6783 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z7621 u52 52) u116 116),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1563,Z3575,(R Z5292 u112 112)⟩,⟨Z440,(R (R Z1945 u40 40) u46 46),Z3881,(R Z5630 u109 109)⟩,⟨(R u71 Z748 71),Z2404,(R (R Z4516 u102 102) u106 106),(R (R (R Z5773 u106 106) u112 112) u127 127)⟩,⟨(R u7 Z1148 7),(R u121 Z2962 121),(R Z4830 u109 109),Z6859⟩⟩,⟨⟨⟨Z194,(R Z7751 u28 28),Z194,Z194⟩,Z1638,Z3707,(R (R Z5454 u102 102) u106 106)⟩,⟨Z540,(R u57 Z2089 57),(R Z4023 u112 112),(R (R Z5664 u106 106) u109 109)⟩,⟨(R u65 Z853 65),(R u121 Z2548 121),(R Z4584 u106 106),(R Z5830 u109 109)⟩,⟨(R u120 Z1224 120),Z3071,(R Z4853 u102 102),Z7079⟩⟩,⟨⟨(R u71 Z319 71),Z1724,Z3763,(R (R Z5490 u112 112) u117 117)⟩,⟨Z577,(R u107 Z2224 107),(R Z4328 u102 102),(R (R Z5704 u117 117) u127 127)⟩,⟨(R Z964 u84 84),Z2655,(R (R Z4660 u112 112) u117 117),(R Z5862 u127 127)⟩,⟨Z1369,Z3319,(R Z4883 u112 112),(R Z7192 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7512 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1444 u84 84) u90 90),Z3512,(R Z5262 u102 102)⟩,⟨(R u104 (R u71 Z367 71) 104),(R u104 Z1855 104),Z3861,(R (R Z5604 u102 102) u117 117)⟩,⟨(R u7 Z714 7),Z2262,(R Z4466 u127 127),(R (R Z5743 u102 102) u117 117)⟩,⟨Z1103,(R u120 Z2858 120),Z4778,(R Z6796 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7648 u28 28),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1585,Z3593,Z5301⟩,⟨(R (R Z490 u90 90) u106 106),(R u7 Z1992 7),Z3984,(R (R Z5634 u112 112) u117 117)⟩,⟨Z777,Z2461,(R (R Z4528 u102 102) u112 112),(R (R Z5778 u106 106) u127 127)⟩,⟨(R u71 Z1169 71),(R u57 Z3019 57),(R Z4837 u127 127),Z6887⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1655 u94 94) u128 128),Z3713,(R Z5462 u102 102)⟩,⟨Z550,Z2151,Z4031,(R (R Z5671 u106 106) u127 127)⟩,⟨(R u26 Z882 26),(R (R Z2581 u52 52) u58 58),(R (R Z4622 u109 109) u112 112),(R (R Z5837 u109 109) u127 127)⟩,⟨(R u121 Z1277 121),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z4858 u102 102) u127 127),Z7089⟩⟩,⟨⟨(R u71 Z324 71),Z1741,Z3782,Z5497⟩,⟨Z582,(R u107 Z2236 107),(R Z4340 u109 109),(R (R Z5711 u102 102) u106 106)⟩,⟨Z969,(R Z2664 u116 116),(R (R Z4671 u112 112) u127 127),Z6733⟩,⟨Z1375,Z3337,Z4889,Z7232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7290 u52 52) u116 116),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1390,Z3384,(R Z4903 u127 127)⟩,⟨(R u71 Z329 71),(R (R Z1764 u102 102) u106 106),Z3823,(R Z5508 u127 127)⟩,⟨Z595,(R u107 Z2241 107),Z4364,(R (R Z5726 u102 102) u109 109)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z2744 u61 61),Z4703,Z6745⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7566 u52 52) u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z3564,(R (R Z5270 u106 106) u112 112)⟩,⟨(R u1 Z398 1),Z1873,Z3874,(R Z5612 u106 106)⟩,⟨(R u7 Z723 7),(R (R Z2294 u106 106) u112 112),Z4490,(R (R Z5762 u106 106) u109 109)⟩,⟨(R (R Z1127 u94 94) u118 118),(R u57 Z2940 57),(R Z4802 u102 102),(R (R Z6837 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z7694 u28 28),(R u20 Z161 20),(R u20 Z161 20)⟩,(R Z1604 u127 127),Z3615,(R Z5308 u117 117)⟩,⟨(R Z519 u43 43),(R u104 (R u71 Z2013 71) 104),(R Z4008 u102 102),Z5645⟩,⟨(R Z809 u112 112),(R u57 Z2509 57),(R (R Z4559 u106 106) u109 109),(R (R (R Z5785 u106 106) u117 117) u127 127)⟩,⟨Z1182,(R u57 Z3033 57),Z4843,Z7039⟩⟩,⟨⟨⟨Z247,(R Z7767 u28 28),Z247,Z247⟩,(R u65 Z1692 65),Z3741,(R Z5471 u106 106)⟩,⟨Z561,(R u107 Z2216 107),Z4196,(R (R Z5689 u112 112) u117 117)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z4642 u109 109),(R Z5845 u112 112)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z4866 u106 106),(R Z7131 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7409 u52 52) u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1426,Z3390,Z5241⟩,⟨(R u71 Z333 71),(R u107 Z1805 107),Z3833,Z5592⟩,⟨(R Z621 u14 14),Z2255,(R Z4430 u106 106),(R (R Z5732 u102 102) u112 112)⟩,⟨Z1046,(R u62 Z2789 62),(R (R Z4719 u117 117) u127 127),Z6760⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7593 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u29 Z1554 29),Z3570,(R (R Z5285 u109 109) u112 112)⟩,⟨(R u65 Z424 65),Z1930,Z3878,(R Z5626 u109 109)⟩,⟨(R u71 Z740 71),(R (R Z2319 u46 46) u61 61),Z4506,(R (R Z5769 u106 106) u112 112)⟩,⟨(R u7 Z1139 7),(R u121 Z2956 121),(R Z4812 u127 127),(R Z6844 u28 28)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z7738 u28 28),(R Z190 u84 84),(R Z190 u84 84)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3645,Z5441⟩,⟨(R u107 Z529 107),(R u120 (R u104 Z2075 104) 120),(R Z4019 u109 109),(R Z5657 u102 102)⟩,⟨(R u65 Z845 65),(R u121 Z2541 121),(R Z4571 u106 106),(R (R Z5824 u109 109) u117 117)⟩,⟨(R u120 Z1217 120),(R u121 (R u107 Z3058 107) 121),(R Z4848 u127 127),(R Z7058 u28 28)⟩⟩,⟨⟨(R Z296 u102 102),(R u65 Z1701 65),Z3759,(R (R Z5487 u109 109) u127 127)⟩,⟨Z574,(R u107 Z2221 107),Z4248,Z5696⟩,⟨(R u20 Z922 20),Z2613,(R Z4654 u112 112),Z5855⟩,⟨(R (R Z1363 u25 25) u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z4879 u109 109) u117 117),(R (R Z7170 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7491 u28 28),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1441 u84 84) u90 90),Z3437,(R (R Z5258 u102 102) u106 106)⟩,⟨(R u104 (R u71 Z364 71) 104),(R u104 Z1845 104),Z3858,(R (R Z5601 u102 102) u112 112)⟩,⟨(R (R u78 Z699 78) u94 94),Z2259,Z4446,(R (R Z5739 u102 102) u117 117)⟩,⟨Z1077,Z2836,Z4772,Z6789⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z7632 u52 52) u116 116),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u29 Z1564 29),Z3579,(R (R Z5294 u112 112) u117 117)⟩,⟨(R u26 Z456 26),(R (R Z1950 u40 40) u46 46),Z3882,(R (R Z5631 u109 109) u127 127)⟩,⟨(R u71 Z749 71),Z2409,(R (R Z4523 u102 102) u109 109),(R Z5774 u106 106)⟩,⟨(R u71 Z1161 71),(R u121 Z2963 121),(R Z4831 u112 112),(R (R Z6867 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1640,Z3708,(R (R Z5457 u102 102) u112 112)⟩,⟨Z546,(R u121 (R u107 Z2123 107) 121),(R Z4024 u112 112),(R (R Z5665 u106 106) u112 112)⟩,⟨Z864,Z2560,(R (R Z4586 u106 106) u127 127),(R (R Z5831 u109 109) u127 127)⟩,⟨(R u120 Z1228 120),(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4854 u102 102),(R (R Z7080 u52 52) u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z1726,Z3776,(R Z5492 u112 112)⟩,⟨Z578,(R u107 Z2225 107),(R Z4330 u106 106),(R Z5707 u127 127)⟩,⟨(R Z966 u84 84),(R Z2660 u116 116),(R Z4666 u112 112),(R Z5864 u117 117)⟩,⟨Z1370,Z3322,(R (R Z4885 u112 112) u117 117),Z7198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7520 u52 52) u116 116),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1445 u84 84),Z3521,(R Z5263 u102 102)⟩,⟨(R u71 Z368 71),(R u104 Z1857 104),Z3863,(R Z5606 u102 102)⟩,⟨(R u7 Z716 7),(R u107 Z2276 107),(R Z4474 u106 106),(R Z5745 u102 102)⟩,⟨Z1108,(R (R Z2877 u117 117) u127 127),Z4779,(R (R Z6804 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7649 u28 28),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1600 u93 93),Z3595,(R Z5302 u127 127)⟩,⟨Z493,(R u7 Z1993 7),Z3990,(R Z5636 u112 112)⟩,⟨(R u78 Z785 78),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z4540 u102 102) u117 117),(R (R Z5779 u106 106) u117 117)⟩,⟨(R u71 Z1171 71),(R u57 Z3020 57),(R Z4838 u102 102),(R Z6992 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7763 u28 28),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R (R Z1656 u94 94) u128 128),Z3715,(R (R Z5466 u106 106) u112 112)⟩,⟨Z551,(R (R Z2157 u46 46) u58 58),(R Z4034 u117 117),(R Z5681 u109 109)⟩,⟨Z897,(R (R Z2582 u52 52) u58 58),(R (R Z4623 u109 109) u112 112),(R Z5838 u112 112)⟩,⟨(R (R Z1282 u90 90) u93 93),Z3107,(R (R Z4860 u106 106) u109 109),(R Z7097 u28 28)⟩⟩,⟨⟨(R u71 Z325 71),Z1754,Z3801,(R Z5498 u127 127)⟩,⟨Z588,(R u107 Z2237 107),(R Z4342 u112 112),(R (R (R Z5713 u102 102) u106 106) u117 117)⟩,⟨(R u20 Z971 20),Z2726,Z4688,Z6735⟩,⟨Z1376,Z3339,(R Z4890 u117 117),(R Z7248 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7358 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1391,Z3385,(R Z5211 u102 102)⟩,⟨(R u71 Z330 71),Z1788,Z3824,(R Z5588 u106 106)⟩,⟨Z596,Z2242,(R Z4366 u127 127),(R (R (R Z5728 u102 102) u109 109) u117 117)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R u62 Z2777 62),(R Z4706 u127 127),(R (R Z6746 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7572,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R u29 Z1471 29) u30 30) u61 61),Z3566,(R Z5271 u106 106)⟩,⟨(R u1 Z402 1),Z1876,Z3875,(R (R Z5613 u106 106) u117 117)⟩,⟨(R u7 Z725 7),Z2310,Z4492,(R (R Z5766 u106 106) u109 109)⟩,⟨(R (R Z1128 u94 94) u118 118),(R u57 Z2945 57),(R Z4803 u106 106),(R Z6839 u28 28)⟩⟩,⟨⟨⟨Z163,(R (R (R Z7695 u28 28) u52 52) u116 116),Z163,Z163⟩,(R (R Z1605 u93 93) u127 127),Z3616,(R (R Z5309 u117 117) u127 127)⟩,⟨Z522,(R u71 Z2021 71),(R Z4010 u106 106),(R Z5648 u117 117)⟩,⟨(R u1 Z823 1),(R u57 Z2512 57),(R (R Z4560 u106 106) u109 109),(R (R Z5788 u106 106) u127 127)⟩,⟨(R u20 Z1193 20),(R u121 Z3046 121),Z4844,(R Z7043 u28 28)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R (R Z7768 u28 28) u52 52) u116 116),(R Z268 u14 14),(R Z268 u14 14)⟩,(R u65 Z1694 65),Z3754,(R (R Z5472 u106 106) u127 127)⟩,⟨Z564,(R u107 Z2217 107),(R Z4216 u106 106),(R Z5691 u112 112)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4643 u109 109),(R (R Z5846 u112 112) u127 127)⟩,⟨Z1341,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),(R (R Z4867 u106 106) u127 127),(R Z7133 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7413 u28 28),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1427,Z3425,(R Z5243 u117 117)⟩,⟨(R u7 Z335 7),(R u107 Z1808 107),Z3835,Z5596⟩,⟨(R (R Z651 u93 93) u109 109),Z2256,(R Z4432 u106 106),(R (R (R Z5734 u102 102) u112 112) u117 117)⟩,⟨(R (R Z1074 u93 93) u117 117),(R u62 Z2790 62),(R Z4730 u127 127),Z6761⟩⟩,⟨⟨⟨Z88,(R Z7594 u28 28),Z88,Z88⟩,(R u29 Z1557 29),Z3572,(R (R Z5288 u109 109) u117 117)⟩,⟨(R u65 Z427 65),Z1931,Z3879,(R Z5627 u109 109)⟩,⟨(R u71 Z742 71),(R (R Z2320 u46 46) u61 61),(R Z4510 u127 127),(R (R (R Z5770 u106 106) u112 112) u117 117)⟩,⟨(R u7 Z1141 7),(R u121 Z2957 121),(R Z4827 u102 102),(R (R (R Z6846 u28 28) u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R (R Z7739 u28 28) u52 52) u116 116),(R Z191 u84 84),(R Z191 u84 84)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3647,Z5448⟩,⟨(R u107 Z535 107),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z4020 u109 109),(R (R Z5659 u102 102) u117 117)⟩,⟨(R u65 Z849 65),(R u121 Z2542 121),(R (R Z4576 u106 106) u117 117),(R Z5826 u109 109)⟩,⟨Z1222,(R u121 Z3059 121),(R (R Z4849 u102 102) u106 106),(R Z7072 u28 28)⟩⟩,⟨⟨(R u7 Z317 7),Z1712,Z3760,(R Z5488 u112 112)⟩,⟨Z575,(R u107 Z2222 107),Z4318,(R Z5697 u127 127)⟩,⟨(R u20 Z926 20),Z2632,(R Z4655 u112 112),(R Z5858 u117 117)⟩,⟨(R (R Z1364 u25 25) u28 28),(R (R Z3234 u61 61) u64 64),(R Z4881 u109 109),Z7179⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7499 u52 52) u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1442 u84 84) u90 90),Z3445,(R (R Z5260 u102 102) u109 109)⟩,⟨(R u71 Z365 71),Z1848,Z3859,(R Z5602 u102 102)⟩,⟨(R u7 Z707 7),Z2260,Z4462,(R Z5741 u102 102)⟩,⟨Z1082,(R Z2848 u56 56),(R Z4774 u106 106),Z6790⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7634,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u29 Z1566 29),Z3589,(R Z5296 u112 112)⟩,⟨(R u78 Z467 78),Z1977,Z3883,(R Z5632 u112 112)⟩,⟨(R u71 Z751 71),(R Z2423 u43 43),(R (R Z4524 u102 102) u109 109),(R (R Z5775 u106 106) u117 117)⟩,⟨(R u71 Z1163 71),(R (R (R u121 Z2964 121) u122 122) u125 125),Z4832,(R (R Z6881 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7755 u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1649,Z3710,(R Z5458 u102 102)⟩,⟨Z547,(R u121 (R u107 Z2125 107) 121),Z4026,(R (R Z5668 u106 106) u117 117)⟩,⟨(R u26 (R u20 Z875 20) 26),Z2566,(R (R Z4587 u106 106) u127 127),(R (R Z5833 u109 109) u117 117)⟩,⟨(R Z1229 u84 84),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4855 u102 102) u117 117),Z7082⟩⟩,⟨⟨(R u71 Z321 71),Z1729,Z3778,(R (R Z5493 u112 112) u127 127)⟩,⟨Z579,(R u107 Z2226 107),(R Z4332 u106 106),(R (R (R Z5709 u102 102) u106 106) u109 109)⟩,⟨(R Z967 u84 84),(R Z2662 u116 116),(R Z4667 u112 112),(R Z5868 u127 127)⟩,⟨Z1372,Z3331,(R Z4887 u112 112),(R (R Z7200 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1446 u84 84) u90 90),Z3525,(R (R Z5264 u102 102) u117 117)⟩,⟨(R u104 (R u71 Z369 71) 104),Z1859,Z3864,(R (R Z5609 u106 106) u109 109)⟩,⟨(R u7 Z719 7),(R u107 Z2277 107),(R Z4476 u106 106),(R (R Z5748 u102 102) u117 117)⟩,⟨Z1114,(R u120 (R u104 Z2914 104) 120),(R Z4780 u117 117),(R Z6808 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1601 u93 93) u127 127),Z3596,(R Z5303 u117 117)⟩,⟨Z496,(R u7 Z1997 7),Z3992,(R Z5639 u117 117)⟩,⟨(R u78 Z787 78),(R (R Z2477 u46 46) u64 64),(R Z4546 u102 102),(R Z5781 u106 106)⟩,⟨(R u71 Z1172 71),(R u57 Z3022 57),(R Z4839 u106 106),(R Z6995 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z7764 u28 28) u52 52) u116 116),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R Z1658 u94 94) u128 128),Z3733,(R Z5467 u106 106)⟩,⟨Z553,(R (R Z2159 u46 46) u58 58),(R Z4036 u117 117),(R (R Z5683 u109 109) u117 117)⟩,⟨Z909,(R (R Z2584 u52 52) u58 58),(R (R Z4624 u109 109) u112 112),(R (R Z5839 u112 112) u117 117)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z4861 u106 106) u112 112),Z7098⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z1759 u102 102) u106 106),Z3803,Z5501⟩,⟨Z591,(R u107 Z2238 107),(R Z4344 u112 112),(R (R Z5715 u102 102) u106 106)⟩,⟨(R u20 Z973 20),Z2735,(R Z4691 u127 127),(R Z6738 u28 28)⟩,⟨Z1384,Z3341,(R Z4893 u127 127),(R Z7253 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13856 ok13856)
