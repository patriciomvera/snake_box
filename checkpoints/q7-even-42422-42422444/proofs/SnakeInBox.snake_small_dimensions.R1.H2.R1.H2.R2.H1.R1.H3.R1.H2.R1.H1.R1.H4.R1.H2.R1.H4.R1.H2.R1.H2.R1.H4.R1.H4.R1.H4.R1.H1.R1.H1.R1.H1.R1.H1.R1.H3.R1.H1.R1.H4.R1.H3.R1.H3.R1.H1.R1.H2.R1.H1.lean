import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s28312 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6443040792) (lf 155653) (lf 155653)) (node (lf 6936768500368374268044) (lf 8486484164185122619456) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53332287348809) (lf 765688905285599240) (lf 53332287348809) (lf 53332287348809)) (lf 14093884496544902529086)) (node (node (lf 385035) (lf 9150539909450900865052) (lf 385035) (lf 385035)) (node (lf 101717107859607) (lf 136347495694422) (lf 101717107859607) (lf 101717107859607)) (node (lf 17047478490) (lf 972886377069330440) (lf 17047478490) (lf 17047478490)) (lf 3391797)) (node (node (lf 48929945346057) (lf 8634058105779951190060) (lf 48929945346057) (lf 48929945346057)) (node (lf 5704851525) (lf 138001058463756) (lf 5704851525) (lf 5704851525)) (node (lf 9224444023324234498250) (lf 936849887629803542) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3408249)) (node (node (lf 368677) (lf 12885606464) (lf 368677) (lf 368677)) (node (lf 5302214727) (lf 1103490771497566246) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 7969930279830390702118) (lf 2023635) (lf 2023635)) (lf 15704342535))) (node (node (node (lf 1597579) (lf 139646433148952) (lf 1597579) (lf 1597579)) (node (lf 7449600047) (lf 136347495612488) (lf 7449600047) (lf 7449600047)) (node (lf 16644776148) (lf 1071938082556772360) (lf 16644776148) (lf 16644776148)) (lf 3514795)) (node (node (lf 3288473609) (lf 1116978477548699676) (lf 3288473609) (lf 3288473609)) (node (lf 16644571321) (lf 9371981937213971415130) (lf 16644571321) (lf 16644571321)) (node (lf 15369789635) (lf 828753600296828940) (lf 15369789635) (lf 15369789635)) (lf 3211591)) (node (node (lf 981870491076804746) (lf 105565330604086) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 98531217785703672605851654) (lf 1130514567077117972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941677) (lf 828753601907441700) (lf 1941677) (lf 1941677)) (lf 3383707)) (node (node (lf 6912663591) (lf 17046683720) (lf 6912663591) (lf 6912663591)) (node (lf 8781650092566125297862) (lf 1103500667370799146) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147447) (lf 7305793455477668479024) (lf 8121147447) (lf 8121147447)) (lf 126452897726550))) (node (node (node (lf 13221798021) (lf 774704902646890524) (lf 13221798021) (lf 13221798021)) (node (lf 11215908654132681342992) (lf 1144042956669141064) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610379350219) (lf 855774093314916360) (lf 122610379350219) (lf 122610379350219)) (lf 3293455)) (node (node (lf 10403094675) (lf 11543511084) (lf 10403094675) (lf 10403094675)) (node (lf 1144019871287656622) (lf 137998641561608) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 125909316706469) (lf 7010501419716539875348) (lf 125909316706469) (lf 125909316706469)) (lf 3424599)) (node (node (lf 14832345229) (lf 1116992771199664182) (lf 14832345229) (lf 14832345229)) (node (lf 48933703852041) (lf 1130534358420930582) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114718383) (lf 972878685588357156) (lf 17114718383) (lf 17114718383)) (lf 126452897726488)) (node (node (lf 58827026571307) (lf 14630518874) (lf 58827026571307) (lf 58827026571307)) (node (lf 14698569875) (lf 114361558327376) (lf 14698569875) (lf 14698569875)) (node (lf 25233924214) (lf 972886383511928902) (lf 25233924214) (lf 25233924214)) (lf 85766739034136))) (node (node (node (lf 352267) (lf 10469572636) (lf 352267) (lf 352267)) (node (lf 169328146415636) (lf 8486529211176512684116) (lf 169328146415636) (lf 169328146415636)) (node (lf 761941) (lf 972874282441244680) (lf 761941) (lf 761941)) (lf 3244315)) (node (node (lf 117108525670533) (lf 1144008871808401452) (lf 117108525670533) (lf 117108525670533)) (node (lf 869299194305118384) (lf 134703730999304) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15503777959) (lf 7305793440084505690132) (lf 15503777959) (lf 15503777959)) (lf 3506533)) (node (node (lf 2885984291) (lf 8412697182392592056374) (lf 2885984291) (lf 2885984291)) (node (lf 1053962173196812426) (lf 134702523777060) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 974947) (lf 7969786164642314584102) (lf 974947) (lf 974947)) (lf 100064618610742)) (node (node (lf 26941055082509) (lf 136354877866086) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406036) (lf 1130514570432561222) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 893021) (lf 7969930296323065118788) (lf 893021) (lf 893021)) (lf 1035927976698888216)))) (node (node (node (node (lf 548899) (lf 116554004594712) (lf 548899) (lf 548899)) (node (lf 8707709974640019669132) (lf 9372062987713613070400) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106505241) (lf 936825693675814920) (lf 48934106505241) (lf 48934106505241)) (lf 140204310257855)) (node (node (lf 1433745) (lf 1026906483659030556) (lf 1433745) (lf 1433745)) (node (lf 135802505322663) (lf 1144040757645852758) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690018385) (lf 972891874627551240) (lf 53332690018385) (lf 53332690018385)) (lf 3522869)) (node (node (lf 10330573011789929414664) (lf 1035922479141093420) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 6778691653) (lf 1130514566540247052) (lf 6778691653) (lf 6778691653)) (node (lf 9224444022773874507946) (lf 7305793441184017317910) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3506553)) (node (node (lf 125905692565667) (lf 126456722931776) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731143) (lf 1130517866820010022) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 1071957877793341482) (lf 2056371) (lf 2056371)) (lf 17046757502))) (node (node (node (lf 7158066364012550996100) (lf 1053962166686400536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040468655) (lf 1117012562409111624) (lf 16040468655) (lf 16040468655)) (node (lf 2031833) (lf 101165136265224) (lf 2031833) (lf 2031833)) (lf 3211529)) (node (node (lf 11879456909) (lf 9150638988642703196188) (lf 11879456909) (lf 11879456909)) (node (lf 105565801250972) (lf 1144039658134208608) (lf 105565801250972) (lf 105565801250972)) (node (lf 15504007331) (lf 882806691430170636) (lf 15504007331) (lf 15504007331)) (lf 3490121)) (node (node (lf 51129237069837) (lf 12214599734) (lf 51129237069837) (lf 51129237069837)) (node (lf 126457193447558) (lf 1130534358286712852) (lf 126457193447558) (lf 126457193447558)) (node (lf 69826438324303) (lf 7674611236765148987428) (lf 69826438324303) (lf 69826438324303)) (lf 1138695)) (node (node (lf 1035923583015338118) (lf 125358553464916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416017) (lf 1130507971886301232) (lf 5436416017) (lf 5436416017)) (node (lf 7986798679) (lf 7969903263730184568880) (lf 7986798679) (lf 7986798679)) (lf 1053962168901124186))) (node (node (node (lf 319495) (lf 8633850931400998748188) (lf 319495) (lf 319495)) (node (lf 12953460909) (lf 1053958868151484500) (lf 12953460909) (lf 12953460909)) (node (lf 9224371956933029675210) (lf 972867685371379720) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277077)) (node (node (lf 12013723795) (lf 136350985551916) (lf 12013723795) (lf 12013723795)) (node (lf 21475369022) (lf 137999715434504) (lf 21475369022) (lf 21475369022)) (node (lf 9003074083391570215076) (lf 6494001592850987663380) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277151)) (node (node (lf 4228112411) (lf 8412670160794827784246) (lf 4228112411) (lf 4228112411)) (node (lf 12101460473106039078920) (lf 1130500273828397082) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 140203773452463) (lf 7305793448880598712356) (lf 140203773452463) (lf 140203773452463)) (lf 954848892238331932)) (node (node (lf 10994736874783047434250) (lf 136354072559706) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12544200349672429731860) (lf 138004682702958) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712130745) (lf 972888582535184458) (lf 16712130745) (lf 16712130745)) (lf 1116978477548142616))) (node (node (node (lf 1400971) (lf 128653330300956) (lf 1400971) (lf 1400971)) (node (lf 34638307680279) (lf 9150621005030519259220) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832853149) (lf 111063023042568) (lf 14832853149) (lf 14832853149)) (lf 3260711)) (node (node (lf 116558702747780) (lf 8634031084182186917932) (lf 116558702747780) (lf 116558702747780)) (node (lf 13356277955) (lf 134704670638088) (lf 13356277955) (lf 13356277955)) (node (lf 16711999717) (lf 7969885233938512265236) (lf 16711999717) (lf 16711999717)) (lf 3359083)) (node (node (lf 11208532131) (lf 1026920777310273590) (lf 11208532131) (lf 11208532131)) (node (lf 7315529803) (lf 1103490771363348516) (lf 7315529803) (lf 7315529803)) (node (lf 1007699) (lf 909828290939273254) (lf 1007699) (lf 1007699)) (lf 1105992)) (node (node (lf 97318390292645) (lf 139654620758136) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775721031) (lf 972886379418288198) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056381) (lf 8191291226307494019142) (lf 2056381) (lf 2056381)) (lf 704536)))) (node (node (node (node (lf 1204357) (lf 1053958868151468056) (lf 1204357) (lf 1204357)) (node (lf 3288719399) (lf 1035944469373550664) (lf 3288719399) (lf 3288719399)) (node (lf 53332287332377) (lf 747678904554258440) (lf 53332287332377) (lf 53332287332377)) (lf 1148555360443547838)) (node (node (lf 1433735) (lf 1144000075715493916) (lf 1433735) (lf 1433735)) (node (lf 9076626847213796245654) (lf 1026940568519573594) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457315920) (lf 7231790286609372577804) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277119)) (node (node (lf 10404098780955983101962) (lf 8486529189186280128556) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 116561454579844) (lf 1130534357749841932) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315742765) (lf 7674755344256643710998) (lf 7315742765) (lf 7315742765)) (lf 3375485)) (node (node (lf 1026915284114751620) (lf 14227767368) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966989007) (lf 1130500274902138922) (lf 14966989007) (lf 14966989007)) (node (lf 9224480056518695862450) (lf 855785096081817648) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 9060483144))) (node (node (node (lf 4630585349) (lf 136347495694360) (lf 4630585349) (lf 4630585349)) (node (lf 12819226791) (lf 136347495694408) (lf 12819226791) (lf 12819226791)) (node (lf 52233044189211) (lf 972859988789870600) (lf 52233044189211) (lf 52233044189211)) (lf 3195149)) (node (node (lf 14027202705) (lf 8043600165833586163756) (lf 14027202705) (lf 14027202705)) (node (lf 11732696719070564040734) (lf 1144042956669141088) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1876069) (lf 1071957875780075532) (lf 1876069) (lf 1876069)) (lf 3490125)) (node (node (lf 14832345243) (lf 136351656640566) (lf 14832345243) (lf 14832345243)) (node (lf 48933166964805) (lf 1130496975025029142) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943847) (lf 7305703376888051138596) (lf 16040943847) (lf 16040943847)) (lf 1105944)) (node (node (lf 3288653861) (lf 139652204838996) (lf 3288653861) (lf 3288653861)) (node (lf 1728595) (lf 1130517867491098672) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 972881985465417790) (lf 16712130791) (lf 16712130791)) (lf 128651921014880))) (node (node (node (lf 1630343) (lf 7822239228152575868956) (lf 1630343) (lf 1630343)) (node (lf 1466419) (lf 8634058127770183745620) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 882796790993436680) (lf 1810525) (lf 1810525)) (lf 3277079)) (node (node (lf 1220629) (lf 954857684640268332) (lf 1220629) (lf 1220629)) (node (lf 12953575613) (lf 138000520839176) (lf 12953575613) (lf 12953575613)) (node (lf 13208400242012121219142) (lf 7969741118750436147220) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3440993)) (node (node (lf 6375858207) (lf 981884780365398070) (lf 6375858207) (lf 6375858207)) (node (lf 58829979607107) (lf 1130512368456482842) (lf 58829979607107) (lf 58829979607107)) (node (lf 1958097) (lf 7969903257133114802212) (lf 1958097) (lf 1958097)) (lf 11543863340)) (node (node (lf 8633859947400709554314) (lf 15704342624) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311307530437) (lf 1130525565012131902) (lf 119311307530437) (lf 119311307530437)) (node (lf 1040507) (lf 999917876880851032) (lf 1040507) (lf 1040507)) (lf 981879282806915096))) (node (node (node (lf 80999653353768227677749252) (lf 954848888547246108) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 65424633159703) (lf 119853210615894) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332690034775) (lf 130854232637448) (lf 53332690034775) (lf 53332690034775)) (lf 3522857)) (node (node (lf 84023517546408279781031942) (lf 1026915279752052780) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13624729795) (lf 138004682096648) (lf 13624729795) (lf 13624729795)) (node (lf 61030211084331) (lf 6493992586751244533782) (lf 61030211084331) (lf 61030211084331)) (lf 3309935)) (node (node (lf 11476983971) (lf 8486529194683838267446) (lf 11476983971) (lf 11476983971)) (node (lf 5436383245) (lf 1103500666968145956) (lf 5436383245) (lf 5436383245)) (node (lf 679987) (lf 1071957877524906022) (lf 679987) (lf 679987)) (lf 14630871130)) (node (node (lf 103915460059301) (lf 1144019866924679232) (lf 103915460059301) (lf 103915460059301)) (node (lf 65426780905495) (lf 1130525565817438282) (lf 65426780905495) (lf 65426780905495)) (lf 1941693) (lf 15435874328)))) (node (node (node (node (lf 1335431) (lf 6443155480) (lf 1335431) (lf 1335431)) (node (lf 4228243499) (lf 119852807929928) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769417) (lf 882786895388639240) (lf 66526963769417) (lf 66526963769417)) (lf 3260675)) (node (node (lf 1187857) (lf 9150566931048665137180) (lf 1187857) (lf 1187857)) (node (lf 12886417590) (lf 8634103167064992415834) (lf 12886417590) (lf 12886417590)) (node (lf 7181475939) (lf 7453160222693544607756) (lf 7181475939) (lf 7181475939)) (lf 3440961)) (node (node (lf 120407060603027) (lf 9371981911925203976236) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630279) (lf 1130500273425743892) (lf 1630279) (lf 1630279)) (node (lf 1941739) (lf 828753601236353050) (lf 1941739) (lf 1941739)) (lf 3473789)) (node (node (lf 1368103) (lf 15301640264) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 1103490771766001706) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 936849889374634032) (lf 2023543) (lf 2023543)) (lf 139647037456456))) (node (node (node (lf 11074117765) (lf 1144039658134208536) (lf 11074117765) (lf 11074117765)) (node (lf 3288719405) (lf 1144039658134208584) (lf 3288719405) (lf 3288719405)) (node (lf 50033349713947) (lf 747687700647411720) (lf 50033349713947) (lf 50033349713947)) (lf 3162383)) (node (node (lf 1812127763) (lf 11543314476) (lf 1812127763) (lf 1812127763)) (node (lf 140200551833775) (lf 9372063008604333998182) (lf 140200551833775) (lf 140200551833775)) (node (lf 13134568224772871192612) (lf 828744804740546580) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3473749)) (node (node (lf 10537312397) (lf 100061330079798) (lf 10537312397) (lf 10537312397)) (node (lf 48933166964745) (lf 1130512368188047382) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718439) (lf 855785095276511268) (lf 17114718439) (lf 17114718439)) (lf 9060401176)) (node (node (lf 162730942447652) (lf 15435874390) (lf 162730942447652) (lf 162730942447652)) (node (lf 14698586323) (lf 138001461477438) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 972885284000301124) (lf 16577781943) (lf 16577781943)) (lf 1117019160485757030))) (node (node (node (lf 79791760533807327459983364) (lf 8412535038512355262492) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282388627) (lf 1035944469373648980) (lf 12282388627) (lf 12282388627)) (node (lf 6241869853) (lf 792726996127137800) (lf 6241869853) (lf 6241869853)) (lf 3490073)) (node (node (lf 1946329093) (lf 1026915279751938092) (lf 1946329093) (lf 1946329093)) (node (lf 106115557171377) (lf 134703328296968) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007335) (lf 891813891221798932) (lf 15504007335) (lf 15504007335)) (lf 3375461)) (node (node (lf 1573020) (lf 1053942375477067830) (lf 1573020) (lf 1573020)) (node (lf 129207314768067) (lf 1130525562596212762) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941681) (lf 828755801064947750) (lf 1941681) (lf 1941681)) (lf 1053936880133685292)) (node (node (lf 1417261) (lf 128658162139236) (lf 1417261) (lf 1417261)) (node (lf 121510599237781) (lf 1103496271069052996) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056427) (lf 7969885260326791331908) (lf 2056427) (lf 2056427)) (lf 100061329932312))) (node (node (node (lf 702640716170477700) (lf 1116978477548503068) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 105015777091763) (lf 1117012562409111638) (lf 105015777091763) (lf 105015777091763)) (node (lf 105785658228184424664121374) (lf 936856480001851400) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3391789)) (node (node (lf 12215050374) (lf 1144008871808516140) (lf 12215050374) (lf 12215050374)) (node (lf 15235375299) (lf 1130493675819008012) (lf 15235375299) (lf 15235375299)) (node (lf 58830516477995) (lf 828753600967917590) (lf 58830516477995) (lf 58830516477995)) (lf 3506547)) (node (node (lf 15235113123) (lf 9371981917422762115126) (lf 15235113123) (lf 15235113123)) (node (lf 5436465227) (lf 1130500274633703462) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 7969876236634862157862) (lf 2007251) (lf 2007251)) (lf 15301959780)) (node (node (lf 103915728511117) (lf 105559559422016) (lf 103915728511117) (lf 103915728511117)) (node (lf 53332287348821) (lf 1130525566220091472) (lf 53332287348821) (lf 53332287348821)) (lf 69826975227967) (lf 981890277923356696))))) (node (node (node (node (node (lf 286725) (lf 125351037042712) (lf 286725) (lf 286725)) (node (lf 8707709976289488486564) (lf 1026926274868412480) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526963769431) (lf 792710503452475400) (lf 66526963769431) (lf 66526963769431)) (lf 14093884496544902398014)) (node (node (lf 81605370723245044590002182) (lf 9371900838335818137628) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802102669463) (lf 1035953265466703958) (lf 135802102669463) (lf 135802102669463)) (node (lf 139652943790286) (lf 999907975236206600) (lf 139652943790286) (lf 139652943790286)) (lf 3424565)) (node (node (lf 48929945329673) (lf 9150566939844758159404) (lf 48929945329673) (lf 48929945329673)) (node (lf 6778593349) (lf 1130507969470382092) (lf 6778593349) (lf 6778593349)) (node (lf 9224444023324234498218) (lf 972878684648833046) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3424633)) (node (node (lf 6778363941) (lf 119859653066816) (lf 6778363941) (lf 6778363941)) (node (lf 6375989323) (lf 1130512369261789222) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 7305703380186586021930) (lf 2023603) (lf 2023603)) (lf 15704580202))) (node (node (node (lf 1335443) (lf 119853210615832) (lf 1335443) (lf 1335443)) (node (lf 11879702699) (lf 139646433149000) (lf 11879702699) (lf 11879702699)) (node (lf 1777876) (lf 738672804676943880) (lf 1777876) (lf 1777876)) (lf 3547567)) (node (node (lf 5435957257) (lf 1144000075715575836) (lf 5435957257) (lf 5435957257)) (node (lf 12953559213) (lf 9371999951612480929882) (lf 12953559213) (lf 12953559213)) (node (lf 15369789603) (lf 7969759128750899150860) (lf 15369789603) (lf 15369789603)) (lf 3227975)) (node (node (lf 119857170497674) (lf 12214403126) (lf 119857170497674) (lf 119857170497674)) (node (lf 98531217821735768226848774) (lf 1130517865612050452) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676909) (lf 7305658340891777351716) (lf 15906676909) (lf 15906676909)) (lf 3408255)) (node (node (lf 88859811120685952352403462) (lf 14227783764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712209) (lf 1130525563669954602) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 7969876242132420296752) (lf 8523800679) (lf 8523800679)) (lf 126450683002891))) (node (node (node (lf 1105927) (lf 7822194192156302082076) (lf 1105927) (lf 1105927)) (node (lf 11879702701) (lf 1144050653250650184) (lf 11879702701) (lf 11879702701)) (node (lf 122610245066955) (lf 891802890870751240) (lf 122610245066955) (lf 122610245066955)) (lf 3326223)) (node (node (lf 12013707411) (lf 125355869110316) (lf 12013707411) (lf 12013707411)) (node (lf 139650796011694) (lf 137998775795720) (lf 139650796011694) (lf 139650796011694)) (node (lf 15906676933) (lf 7305649324896429572116) (lf 15906676933) (lf 15906676933)) (lf 3359067)) (node (node (lf 103914386137229) (lf 1144014369366540342) (lf 103914386137229) (lf 103914386137229)) (node (lf 12101460473106039095364) (lf 1130493676758532122) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 140203773485287) (lf 999900283352629284) (lf 140203773485287) (lf 140203773485287)) (lf 136348502523928)) (node (node (lf 10994466657705893576714) (lf 125358956118106) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 981901281160872082) (lf 138002669437008) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 206716307161176) (lf 999907981276201030) (lf 206716307161176) (lf 206716307161176)) (lf 981870486713761816))) (node (node (node (lf 614411) (lf 119857237147676) (lf 614411) (lf 614411)) (node (lf 20669825044) (lf 8634103163766457532500) (lf 20669825044) (lf 20669825044)) (node (lf 6241820701) (lf 104465953177608) (lf 6241820701) (lf 6241820701)) (lf 3277083)) (node (node (lf 85771907383428) (lf 954857684774584364) (lf 85771907383428) (lf 85771907383428)) (node (lf 1597507) (lf 138002265882632) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 7453367392674450538516) (lf 131407143297191) (lf 131407143297191)) (lf 3539301)) (node (node (lf 2886000675) (lf 8486484158687564480566) (lf 2886000675) (lf 2886000675)) (node (lf 8634058124478159274122) (lf 101166076616740) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974931) (lf 855785095410728998) (lf 974931) (lf 974931)) (lf 1026920779659116598)) (node (node (lf 11068532859376786292772) (lf 139653412798566) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9002984002601856041108) (lf 1103496271203270726) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 208915397443676) (lf 8191291225207982391364) (lf 208915397443676) (lf 208915397443676)) (lf 1053942375476805656)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116554675683352) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488437388) (lf 116554004594760) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426882073) (lf 972854491231649800) (lf 66526426882073) (lf 66526426882073)) (lf 140203773386943)) (node (node (lf 1695889) (lf 1035913683047989276) (lf 1695889) (lf 1695889)) (node (lf 7010591510958326464662) (lf 1117021358502264918) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12986944728738600517712) (lf 999913472794427400) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359031)) (node (node (lf 1261056275853246472) (lf 1053936877919010860) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 125908377182403) (lf 1103496267310956556) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941613) (lf 7453367393773962166294) (lf 1941613) (lf 1941613)) (lf 3539321)) (node (node (lf 125905692565637) (lf 128655746220096) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449862223) (lf 1103500667102363686) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 7969903260431649685546) (lf 1859795) (lf 1859795)) (lf 17046790270))) (node (node (node (lf 872488965) (lf 1144034160575987736) (lf 872488965) (lf 872488965)) (node (lf 11745452199) (lf 1144034160575987784) (lf 11745452199) (lf 11745452199)) (node (lf 16644776148) (lf 882787994900283400) (lf 16644776148) (lf 16644776148)) (lf 3227913)) (node (node (lf 14026940557) (lf 100067101294636) (lf 14026940557) (lf 14026940557)) (node (lf 1564735) (lf 1053968763756265568) (lf 1564735) (lf 1564735)) (node (lf 15772442819) (lf 909828289194442764) (lf 15772442819) (lf 15772442819)) (lf 3195211)) (node (node (lf 10537361557) (lf 125356540198966) (lf 10537361557) (lf 10537361557)) (node (lf 126457663250566) (lf 1130488178931875862) (lf 126457663250566) (lf 126457663250566)) (node (lf 69826438291535) (lf 7969759141945038684196) (lf 69826438291535) (lf 69826438291535)) (lf 9060401163)) (node (node (lf 1035927981061849222) (lf 126458065109076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750363153) (lf 1103489672657010736) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986798647) (lf 7969930285327948841008) (lf 7986798647) (lf 7986798647)) (lf 1144034161448697946))) (node (node (node (lf 581639) (lf 9150359765465805717532) (lf 581639) (lf 581639)) (node (lf 11879686289) (lf 1117009263874195540) (lf 11879686289) (lf 11879686289)) (node (lf 9224371956933029675162) (lf 999889283538255880) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162391)) (node (node (lf 14161207443) (lf 139649520484396) (lf 14161207443) (lf 14161207443)) (node (lf 21475369008) (lf 137999849668616) (lf 21475369008) (lf 21475369008)) (node (lf 1892455) (lf 828753600833699860) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 6375596059) (lf 8486457137089800208438) (lf 6375596059) (lf 6375596059)) (node (lf 1663051) (lf 138001058578458) (lf 1663051) (lf 1663051)) (node (lf 9372022478413690945710) (lf 7969876235535350530084) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 85771235803164)) (node (node (lf 129204361732267) (lf 139652607492186) (lf 129204361732267) (lf 129204361732267)) (node (lf 12544200348022960848916) (lf 1130512370872401982) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16711884985) (lf 1071967774337515594) (lf 16711884985) (lf 16711884985)) (lf 94562832187416))) (node (node (node (lf 1663115) (lf 136349911810076) (lf 1663115) (lf 1663115)) (node (lf 34638307581975) (lf 9371981933915436531796) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803997) (lf 114361557975048) (lf 14832803997) (lf 14832803997)) (lf 3408169)) (node (node (lf 47832447000599) (lf 9150539918246993887276) (lf 47832447000599) (lf 47832447000599)) (node (lf 13624713411) (lf 118755510910984) (lf 13624713411) (lf 13624713411)) (node (lf 2040039) (lf 7674755343157132083220) (lf 2040039) (lf 2040039)) (lf 3441003)) (node (node (lf 11476967587) (lf 1035927976699232310) (lf 11476967587) (lf 11476967587)) (node (lf 5436432397) (lf 1130514568150859812) (lf 5436432397) (lf 5436432397)) (node (lf 1007667) (lf 936849888703545382) (lf 1007667) (lf 1007667)) (lf 1138760)) (node (node (lf 103915728511147) (lf 105558888218688) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232775720983) (lf 1130525565549002822) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007277) (lf 8191327255104513048646) (lf 2007277) (lf 2007277)) (lf 14630469656)))) (node (node (node (node (lf 1335429) (lf 1117009263874179096) (lf 1335429) (lf 1335429)) (node (lf 4228259887) (lf 1053958868151468104) (lf 4228259887) (lf 4228259887)) (node (lf 66526426865737) (lf 792714901499052040) (lf 66526426865737) (lf 66526426865737)) (lf 1148555359906676926)) (node (node (lf 1695879) (lf 981870487116922908) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651826838) (lf 1053962166686449754) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401323098192) (lf 7453151215494289850380) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3309887)) (node (node (lf 85232590831888008332066826) (lf 8634103141776224976940) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125357547602052) (lf 1130493676355878932) (lf 125357547602052) (lf 125357547602052)) (node (lf 893029) (lf 7969930271034297679894) (lf 893029) (lf 893029)) (lf 3391869)) (node (node (lf 125355399856260) (lf 704584) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040730831) (lf 138001058709546) (lf 16040730831) (lf 16040730831)) (node (lf 2040053) (lf 882806693846089776) (lf 2040053) (lf 2040053)) (lf 126452897726536))) (node (node (node (lf 1409392645) (lf 139646433230872) (lf 1409392645) (lf 1409392645)) (node (lf 16040452263) (lf 139646433230920) (lf 16040452263) (lf 16040452263)) (node (lf 51133398212635) (lf 999881586956746760) (lf 51133398212635) (lf 51133398212635)) (lf 3244301)) (node (node (lf 1204243) (lf 819749696624312364) (lf 1204243) (lf 1204243)) (node (lf 106115691372719) (lf 1144050653250650208) (lf 106115691372719) (lf 106115691372719)) (node (lf 1603340847750594628) (lf 7969876222341210996748) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3178833)) (node (node (lf 86322065875085) (lf 139650191573046) (lf 86322065875085) (lf 86322065875085)) (node (lf 40136939708425) (lf 1130500273559961622) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718443) (lf 7453277329477995986980) (lf 17114718443) (lf 17114718443)) (lf 1138712)) (node (node (lf 2617548809) (lf 14630469718) (lf 2617548809) (lf 2617548809)) (node (lf 5839167571) (lf 1103500667773452336) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 891820490707484740) (lf 16712130743) (lf 16712130743)) (lf 136348502524000))) (node (node (node (lf 1677860873) (lf 819740899860201500) (lf 1677860873) (lf 1677860873)) (node (lf 450611) (lf 9150566961834990714964) (lf 450611) (lf 450611)) (node (lf 6510321755) (lf 891803990382395400) (lf 6510321755) (lf 6510321755)) (lf 3326231)) (node (node (lf 1946329107) (lf 94563771940908) (lf 1946329107) (lf 1946329107)) (node (lf 106115691389105) (lf 16443179016) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400238163494748198) (lf 7305703368091958116372) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490145)) (node (node (lf 12953297041) (lf 100062001283126) (lf 12953297041) (lf 12953297041)) (node (lf 99740291233317385788735498) (lf 1130514567479771162) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958065) (lf 7969930278730879074340) (lf 1958065) (lf 1958065)) (lf 981879286095626284)) (node (node (lf 1053937981860438154) (lf 16643981408) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119311307530389) (lf 1130534361105285182) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007723) (lf 1071975470918910040) (lf 1007723) (lf 1007723)) (lf 1026915279751708696))) (node (node (node (lf 95118293082253) (lf 85768350007324) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437512784544503578662) (lf 1026940568519524438) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701915) (lf 972881979022753800) (lf 69825498701915) (lf 69825498701915)) (lf 3195179)) (node (node (lf 100065692762246) (lf 1035922479141011500) (lf 100065692762246) (lf 100065692762246)) (node (lf 14161600707) (lf 1130488178260787212) (lf 14161600707) (lf 14161600707)) (node (lf 59930564976683) (lf 828752501456273430) (lf 59930564976683) (lf 59930564976683)) (lf 3482023)) (node (node (lf 12013854883) (lf 8634103147273783115830) (lf 12013854883) (lf 12013854883)) (node (lf 12249124504285802479684) (lf 1130525563267301412) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 13651140118577370775602) (lf 7969849215037097885734) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 786439)) (node (node (lf 95119232770189) (lf 8412670166292385923136) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151174) (lf 1130534361910591562) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1810621) (lf 15704342552)))) (node (node (node (node (lf 1597575) (lf 125351037157400) (lf 1597575) (lf 1597575)) (node (lf 7449468971) (lf 6443155528) (lf 7449468971) (lf 7449468971)) (node (lf 53332287234073) (lf 891794094777597960) (lf 53332287234073) (lf 53332287234073)) (lf 3318163)) (node (node (lf 1140957193) (lf 9371927859933582409756) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261814) (lf 9150612001129799385178) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181492323) (lf 7674521151578461880332) (lf 7181492323) (lf 7181492323)) (lf 3522881)) (node (node (lf 85772310036618) (lf 9150638997438796218412) (lf 85772310036618) (lf 85772310036618)) (node (lf 56629748359235) (lf 138001058529300) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906726117) (lf 882806692369694746) (lf 15906726117) (lf 15906726117)) (lf 3506557)) (node (node (lf 6912532515) (lf 15435874376) (lf 6912532515) (lf 6912532515)) (node (lf 14966972615) (lf 1130512369530224682) (lf 14966972615) (lf 14966972615)) (node (lf 8523817079) (lf 972878686393663536) (lf 8523817079) (lf 8523817079)) (lf 981901276328181844))) (node (node (node (lf 13221601413) (lf 1053968763756265496) (lf 13221601413) (lf 13221601413)) (node (lf 4362477613) (lf 1117019159478976584) (lf 4362477613) (lf 4362477613)) (node (lf 104576584825608357357961290) (lf 765702099425329160) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211535)) (node (node (lf 3422773267) (lf 116559775957036) (lf 3422773267) (lf 3422773267)) (node (lf 105565935550638) (lf 9372063010803357253738) (lf 105565935550638) (lf 105565935550638)) (node (lf 1603340847750348836) (lf 6125057704176870785044) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3490133)) (node (node (lf 12684861589) (lf 100062001168438) (lf 12684861589) (lf 12684861589)) (node (lf 48933703852101) (lf 1130514567211335702) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911055) (lf 891813892295540772) (lf 16040911055) (lf 16040911055)) (lf 119856096296984)) (node (node (lf 162730271342600) (lf 15704342614) (lf 162730271342600) (lf 162730271342600)) (node (lf 14295916739) (lf 108864000188486) (lf 14295916739) (lf 14295916739)) (node (lf 1144050661371723958) (lf 999906881764573252) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 1144040758250029158))) (node (node (node (lf 1138699) (lf 8486322014807327686684) (lf 1138699) (lf 1138699)) (node (lf 100067571941522) (lf 1053958868151566420) (lf 100067571941522) (lf 100067571941522)) (node (lf 6510321749) (lf 101166881308680) (lf 6510321749) (lf 6510321749)) (lf 3522841)) (node (node (lf 5704491029) (lf 1035922479140896812) (lf 5704491029) (lf 5704491029)) (node (lf 12953559225) (lf 138001863180296) (lf 12953559225) (lf 12953559225)) (node (lf 16040911047) (lf 936849887495585812) (lf 16040911047) (lf 16040911047)) (lf 3391845)) (node (node (lf 12886179984) (lf 1116992771199778870) (lf 12886179984) (lf 12886179984)) (node (lf 981897982089117834) (lf 1130534358689366042) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1712305) (lf 828759099599880230) (lf 1712305) (lf 1712305)) (lf 12214951990)) (node (node (lf 26941055131685) (lf 136354743648356) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307415701) (lf 1103500669115629636) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056411) (lf 8191246189211708604484) (lf 2056411) (lf 2056411)) (lf 981884780365135896))) (node (node (node (lf 774698310208405636) (lf 1144000075715379228) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101717107957927) (lf 1144034160575987798) (lf 101717107957927) (lf 101717107957927)) (node (lf 105785658223678075989245982) (lf 972885277557686280) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3457325)) (node (node (lf 100065692762246) (lf 981879283209945132) (lf 100065692762246) (lf 100065692762246)) (node (lf 8338874188302428700867) (lf 1130494775330652172) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133265261609034) (lf 7969741119849947774998) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539315)) (node (node (lf 8338730055520019054755) (lf 9371999931821271629878) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465223) (lf 134702523793446) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 7674737338654227218470) (lf 2007219) (lf 2007219)) (lf 15436144742)) (node (node (lf 130304007577741) (lf 1026926274868330560) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106603593) (lf 1130534362313244752) (lf 48934106603593) (lf 48934106603593)) (lf 69826975096895) (lf 1026926274868150296))))) (node (node (node (node (node (lf 286739) (lf 126450682888216) (lf 286739) (lf 286739)) (node (lf 8707655931444491223180) (lf 1116998268757999680) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332287348761) (lf 882782497342062600) (lf 53332287348761) (lf 53332287348761)) (lf 140204310388959)) (node (node (lf 1187979) (lf 981870486714236956) (lf 1187979) (lf 1187979)) (node (lf 105015642841255) (lf 1144039658134208598) (lf 105015642841255) (lf 105015642841255)) (node (lf 17047478478) (lf 936859778536783880) (lf 17047478478) (lf 17047478478)) (lf 3473717)) (node (node (lf 1261021641035644936) (lf 9371927868729675431980) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 55531042054213) (lf 1103489670241091596) (lf 55531042054213) (lf 55531042054213)) (node (lf 9224444023324234301610) (lf 999900282413105174) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3449251)) (node (node (lf 827429) (lf 12885688384) (lf 827429) (lf 827429)) (node (lf 7449731147) (lf 1130514568285077542) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 7969786166841337839658) (lf 2056419) (lf 2056419)) (lf 15704612970))) (node (node (node (lf 1597587) (lf 1026940568519524376) (lf 1597587) (lf 1597587)) (node (lf 11879702695) (lf 119853210615880) (lf 11879702695) (lf 11879702695)) (node (lf 16644776148) (lf 747680004065902600) (lf 16644776148) (lf 16644776148)) (lf 3383707)) (node (node (lf 5436219409) (lf 8634103132980131954716) (lf 5436219409) (lf 5436219409)) (node (lf 12953559197) (lf 9372063002007264231514) (lf 12953559197) (lf 12953559197)) (node (lf 15772475619) (lf 7305703363693911605260) (lf 15772475619) (lf 15772475619)) (lf 3342663)) (node (node (lf 1286173) (lf 12214517814) (lf 1286173) (lf 1286173)) (node (lf 113263053914246) (lf 972858891627593748) (lf 113263053914246) (lf 113263053914246)) (node (lf 1957999) (lf 7969741127546529169444) (lf 1957999) (lf 1957999)) (lf 3441023)) (node (node (lf 127005875298467) (lf 119860995244116) (lf 127005875298467) (lf 127005875298467)) (node (lf 53331750412361) (lf 1130534359763107882) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800663) (lf 7674737344151785357360) (lf 8523800663) (lf 8523800663)) (lf 136348502523990))) (node (node (node (lf 73735) (lf 8043555121041219354652) (lf 73735) (lf 73735)) (node (lf 12953460911) (lf 116554675699796) (lf 12953460911) (lf 12953460911)) (node (lf 122610245066907) (lf 909817289648668680) (lf 122610245066907) (lf 122610245066907)) (lf 3178773)) (node (node (lf 14161191059) (lf 126455380754476) (lf 14161191059) (lf 14161191059)) (node (lf 1581121) (lf 137999044263944) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 7674584206371291693076) (lf 15906676901) (lf 15906676901)) (lf 3391835)) (node (node (lf 8117414155484147122316) (lf 954863182332723254) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12101460469257547055112) (lf 1130494776270176282) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 140203773485263) (lf 1071957877390688292) (lf 140203773485263) (lf 140203773485263)) (lf 819740903416971292)) (node (node (lf 90068884478223274941366282) (lf 126458467762266) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 134704671424600) (lf 1744981) (lf 1744981)) (node (lf 25233924184) (lf 1071965575314260038) (lf 25233924184) (lf 25233924184)) (lf 1026906483658555416))) (node (node (node (lf 1155211) (lf 10469769244) (lf 1155211) (lf 1155211)) (node (lf 1499191) (lf 9150611997831264501844) (lf 1499191) (lf 1499191)) (node (lf 761885) (lf 107764488110088) (lf 761885) (lf 761885)) (lf 3293467)) (node (node (lf 116558702747794) (lf 8412670155297269645356) (lf 116558702747794) (lf 116558702747794)) (node (lf 4765294659) (lf 134704133701640) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 7674728321559367811092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408231)) (node (node (lf 3422904355) (lf 8634058111277509328950) (lf 3422904355) (lf 3422904355)) (node (lf 5436432453) (lf 138001058660388) (lf 5436432453) (lf 5436432453)) (node (lf 974899) (lf 882806693175001126) (lf 974899) (lf 974899)) (lf 1035927978913873974)) (node (node (lf 11068532857727317475340) (lf 136355146301546) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9003002017000365523092) (lf 1130517868967493702) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056429) (lf 8781623064364780814404) (lf 2056429) (lf 2056429)) (lf 589848)))) (node (node (node (node (lf 1106053) (lf 1026937269984591896) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 116554675683400) (lf 1433647) (lf 1433647)) (node (lf 53332287332425) (lf 675621309442588680) (lf 53332287332425) (lf 53332287332425)) (lf 1148555360443678942)) (node (node (lf 1433739) (lf 1053928081825906716) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651925158) (lf 1144042956669141078) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457348696) (lf 999917870841004040) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522871)) (node (node (lf 1269787) (lf 1116987273641721900) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 1130517865075179532) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315742821) (lf 7674728322658879438870) (lf 7315742821) (lf 7315742821)) (lf 3187075)) (node (node (lf 94569074278532) (lf 136352327729216) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027448523) (lf 1130525563401519142) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 8191327239711350259754) (lf 1859763) (lf 1859763)) (lf 116557292929096))) (node (node (node (lf 1409359877) (lf 125351037239320) (lf 1409359877) (lf 1409359877)) (node (lf 12819226795) (lf 125351037239368) (lf 12819226795) (lf 12819226795)) (node (lf 1794139) (lf 891795194289242120) (lf 1794139) (lf 1794139)) (lf 3326217)) (node (node (lf 1450129) (lf 819749695013699628) (lf 1450129) (lf 1450129)) (node (lf 69823350956087) (lf 1117019159478976608) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772442787) (lf 936849886958714892) (lf 15772442787) (lf 15772442787)) (lf 3391821)) (node (node (lf 10537361549) (lf 126456051843126) (lf 10537361549) (lf 10537361549)) (node (lf 1035941177349128326) (lf 1130493676490096662) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503516619794991923246) (lf 828759099465662500) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 85771235328024)) (node (node (lf 1035927981531652230) (lf 128657088397396) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12396644407632502259728) (lf 1130512369932877872) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986667575) (lf 882809992917844030) (lf 7986667575) (lf 7986667575)) (lf 125353386082400))) (node (node (node (lf 1237127) (lf 100066027552796) (lf 1237127) (lf 1237127)) (node (lf 12953460881) (lf 1144030862041071700) (lf 12953460881) (lf 12953460881)) (node (lf 9224371956933029609626) (lf 1071946878649925640) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211543)) (node (node (lf 12013756563) (lf 8412580083304722071596) (lf 12013756563) (lf 12013756563)) (node (lf 106115691421881) (lf 138000118136840) (lf 106115691421881) (lf 106115691421881)) (node (lf 56631493189671) (lf 7305658332095684329492) (lf 56631493189671) (lf 56631493189671)) (lf 3375457)) (node (node (lf 4228112407) (lf 8634031089679745056822) (lf 4228112407) (lf 4228112407)) (node (lf 6107521091) (lf 1130507970409906202) (lf 6107521091) (lf 6107521091)) (node (lf 1958125) (lf 7674737337554715590692) (lf 1958125) (lf 1958125)) (lf 981870490002604060)) (node (node (lf 129204227498147) (lf 15301640288) (lf 129204227498147) (lf 129204227498147)) (node (lf 12544200349672429617172) (lf 1130514569895690302) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1121531563521802424) (lf 972891881070067792) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 954857684640038936))) (node (node (node (lf 1155085) (lf 139648446742556) (lf 1155085) (lf 1155085)) (node (lf 65425170161703) (lf 9150639019429028773972) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510666338460) (lf 118759604551688) (lf 121510666338460) (lf 121510666338460)) (lf 3424553)) (node (node (lf 84022336846697872777953286) (lf 981879282807259180) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14161584323) (lf 138003205521416) (lf 14161584323) (lf 14161584323)) (node (lf 2040037) (lf 7969930269934786052116) (lf 2040037) (lf 2040037)) (lf 3457387)) (node (node (lf 12013838499) (lf 1053942375477149750) (lf 12013838499) (lf 12013838499)) (node (lf 5033730061) (lf 1103496268921569316) (lf 5033730061) (lf 5033730061)) (node (lf 811091) (lf 972878685722574886) (lf 811091) (lf 811091)) (lf 14228217940)) (node (node (lf 97318390292621) (lf 105559559307328) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106488855) (lf 1130534361642156102) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007229) (lf 8781623065464292442182) (lf 2007229) (lf 2007229)) (lf 786456)))) (node (node (node (node (lf 1597573) (lf 1144030862041055256) (lf 1597573) (lf 1597573)) (node (lf 7449485359) (lf 1117009263874179144) (lf 7449485359) (lf 7449485359)) (node (lf 48933972287513) (lf 101165002031112) (lf 48933972287513) (lf 48933972287513)) (lf 3195139)) (node (node (lf 1695919) (lf 8412697168098940895260) (lf 1695919) (lf 1695919)) (node (lf 9076653868811560468630) (lf 1117012562409160794) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 7674512144379207122956) (lf 1859683) (lf 1859683)) (lf 3350935)) (node (node (lf 10404368998033204142090) (lf 9150611975841031946284) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1026937276495052932) (lf 1130494775867523092) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693613) (lf 828752501724708890) (lf 7315693613) (lf 7315693613)) (lf 3416479)) (node (node (lf 1026915284114751620) (lf 14630469704) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198023) (lf 1130507971483648042) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 891813893100847152) (lf 2007269) (lf 2007269)) (lf 128651921014856))) (node (node (node (lf 2483200005) (lf 1035953265466703896) (lf 2483200005) (lf 2483200005)) (node (lf 16040583343) (lf 1053967664244621384) (lf 16040583343) (lf 16040583343)) (node (lf 52232909905947) (lf 101165404733448) (lf 52232909905947) (lf 52232909905947)) (lf 3260685)) (node (node (lf 1543675923) (lf 8412535047308448284716) (lf 1543675923) (lf 1543675923)) (node (lf 140200686117047) (lf 9371981942711529554020) (lf 140200686117047) (lf 140200686117047)) (node (lf 1603340847750594596) (lf 6051207677487115059220) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3342673)) (node (node (lf 103914386186389) (lf 8633941017687197483062) (lf 103914386186389) (lf 103914386186389)) (node (lf 48933703852103) (lf 138001058545686) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943823) (lf 7674638258362913259556) (lf 16040943823) (lf 16040943823)) (lf 9060286488)) (node (node (lf 3288653833) (lf 786518) (lf 3288653833) (lf 3288653833)) (node (lf 6107603027) (lf 1130525564072607792) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 909834889216999492) (lf 17114783975) (lf 17114783975)) (lf 136348770959456))) (node (node (node (lf 4899086345) (lf 8043600157037493141532) (lf 4899086345) (lf 4899086345)) (node (lf 417827) (lf 9371927890719907987540) (lf 417827) (lf 417827)) (node (lf 6241869909) (lf 936839987327189000) (lf 6241869909) (lf 6241869909)) (lf 3408153)) (node (node (lf 1946361877) (lf 981879282807144492) (lf 1946361877) (lf 1946361877)) (node (lf 12953575609) (lf 16845832200) (lf 12953575609) (lf 12953575609)) (node (lf 13208400242012120989734) (lf 7969786154746709934100) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3514795)) (node (node (lf 12886179984) (lf 1026920777310191670) (lf 12886179984) (lf 12886179984)) (node (lf 129206509461699) (lf 1130517866014703642) (lf 129206509461699) (lf 129206509461699)) (node (lf 16040730801) (lf 8781587017975575740452) (lf 16040730801) (lf 16040730801)) (lf 94564442800139)) (node (node (lf 1053936882281627786) (lf 17046683744) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 117112149942421) (lf 1103490773510832196) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007707) (lf 1071978769453793374) (lf 1007707) (lf 1007707)) (lf 1116987273641295896))) (node (node (node (lf 95118293049477) (lf 1026906483658915868) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437512784544503578646) (lf 1035947767908483158) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701911) (lf 891820483057057800) (lf 69825498701911) (lf 69825498701911)) (lf 3260715)) (node (node (lf 10134634630) (lf 1053936877918928940) (lf 10134634630) (lf 10134634630)) (node (lf 15235342531) (lf 1103472078054785036) (lf 15235342531) (lf 15235342531)) (node (lf 61030076801067) (lf 7969732112650693017622) (lf 61030076801067) (lf 61030076801067)) (lf 3359091)) (node (node (lf 15235080355) (lf 9371972910223507357750) (lf 15235080355) (lf 15235080355)) (node (lf 12249124504285802430476) (lf 1130534359360454692) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 2023669) (lf 7305793449980110340134) (lf 2023669) (lf 2023669)) (lf 786443)) (node (node (lf 130303739125901) (lf 8634031095177303195712) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511405016791359471638) (lf 1103500669920936016) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1126034063100707004) (lf 16643981336)))) (node (node (node (node (lf 1204363) (lf 126450683002904) (lf 1204363) (lf 1204363)) (node (lf 4228243495) (lf 125351037157448) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769369) (lf 936830091722391560) (lf 66526963769369) (lf 66526963769369)) (lf 3350935)) (node (node (lf 3288473613) (lf 1026906483659112476) (lf 3288473613) (lf 3288473613)) (node (lf 16644513974) (lf 9371972930014716657754) (lf 16644513974) (lf 16644513974)) (node (lf 6913024035) (lf 828752500785184780) (lf 6913024035) (lf 6913024035)) (lf 3547567)) (node (node (lf 981870491076804746) (lf 9371999926323713490988) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 56630687899719) (lf 1130507970007253012) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726061) (lf 936849887898239002) (lf 15906726061) (lf 15906726061)) (lf 3539325)) (node (node (lf 3691372583) (lf 15704342600) (lf 3691372583) (lf 3691372583)) (node (lf 16040714439) (lf 1130514568553513002) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 1071957878195994672) (lf 8121147495) (lf 8121147495)) (lf 1035944471588290644))) (node (node (node (lf 11074183301) (lf 1144040757645852696) (lf 11074183301) (lf 11074183301)) (node (lf 3288702993) (lf 1144040757645852744) (lf 3288702993) (lf 3288702993)) (node (lf 104576584825608357357961242) (lf 792723697592205320) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244303)) (node (node (lf 5570256915) (lf 11543429164) (lf 5570256915) (lf 5570256915)) (node (lf 139650863194294) (lf 134699569741832) (lf 139650863194294) (lf 139650863194294)) (node (lf 15369789637) (lf 6493992585651732906004) (lf 15369789637) (lf 15369789637)) (lf 3539285)) (node (node (lf 14832345237) (lf 1026920777310076982) (lf 14832345237) (lf 14832345237)) (node (lf 44535120437257) (lf 1130517865746268182) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911023) (lf 909828290805055524) (lf 16040911023) (lf 16040911023)) (lf 9060483096)) (node (node (lf 162730942431240) (lf 16643981398) (lf 162730942431240) (lf 162730942431240)) (node (lf 14295916691) (lf 138001998348358) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 909835988728627270) (lf 2039929) (lf 2039929)) (lf 1144040757645852683))) (node (node (node (lf 106507) (lf 8633895967397272535068) (lf 106507) (lf 106507)) (node (lf 20669939748) (lf 1117009263874277460) (lf 20669939748) (lf 20669939748)) (node (lf 794717) (lf 891809487940616200) (lf 794717) (lf 794717)) (lf 3162395)) (node (node (lf 83418980732527781374738436) (lf 1053936877918814252) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953559217) (lf 134703462531080) (lf 12953559217) (lf 12953559217)) (node (lf 16040911015) (lf 972878684514615316) (lf 16040911015) (lf 16040911015)) (lf 3424613)) (node (node (lf 1573008) (lf 1144014369366655030) (lf 1573008) (lf 1573008)) (node (lf 1053955576127045770) (lf 1130494776941264932) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 130857723101360) (lf 7305703377987562766374) (lf 130857723101360) (lf 130857723101360)) (lf 100064618414134)) (node (node (lf 26941055131661) (lf 139653278580836) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330671253) (lf 1130525565414785092) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007725) (lf 7674755369545411149892) (lf 1007725) (lf 1007725)) (lf 100062001020952))) (node (node (node (lf 774704907479523466) (lf 8412670146501176623132) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 105015777091751) (lf 125351037239382) (lf 105015777091751) (lf 105015777091751)) (node (lf 140202699612367) (lf 999906875724562440) (lf 140202699612367) (lf 140202699612367)) (lf 3309873)) (node (node (lf 13745439023113) (lf 8412697176895033917484) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 1130496974353940492) (lf 1613893) (lf 1613893)) (node (lf 130307900137643) (lf 7969786155846221561878) (lf 130307900137643) (lf 130307900137643)) (lf 3252619)) (node (node (lf 1351717) (lf 12885491776) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 138001058676774) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 7969885243834116915238) (lf 2056439) (lf 2056439)) (lf 15435874315)) (node (node (lf 103915460010125) (lf 1116998268757917760) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426882133) (lf 1130534363252768862) (lf 66526426882133) (lf 66526426882133)) (lf 69826438225983) (lf 116553870278680))))) (node (node (node (node (node (lf 548883) (lf 136347495497752) (lf 548883) (lf 548883)) (node (lf 8707709976289488486540) (lf 8634103152771341254720) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526426882121) (lf 909804095508938760) (lf 66526426882121) (lf 66526426882121)) (lf 140204310388927)) (node (node (lf 1187975) (lf 85768350122012) (lf 1187975) (lf 1187975)) (node (lf 105015642742935) (lf 1117019159478976598) (lf 105015642742935) (lf 105015642742935)) (node (lf 139652943790286) (lf 972888576092618760) (lf 139652943790286) (lf 139652943790286)) (lf 3506485)) (node (node (lf 1261056275853262868) (lf 1026915279752134700) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 46734143692805) (lf 1130512367516958732) (lf 46734143692805) (lf 46734143692805)) (node (lf 9224435015574619766954) (lf 1071957876451164182) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3473785)) (node (node (lf 6778363941) (lf 125357211287616) (lf 6778363941) (lf 6778363941)) (node (lf 6375989319) (lf 1103496269055787046) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 972878685991010346) (lf 2056403) (lf 2056403)) (lf 16644137080))) (node (node (node (lf 1597603) (lf 1035947767908483096) (lf 1597603) (lf 1597603)) (node (lf 12819243183) (lf 1053962166686400584) (lf 12819243183) (lf 12819243183)) (node (lf 16644776148) (lf 792716001010696200) (lf 16644776148) (lf 16644776148)) (lf 3178761)) (node (node (lf 1187981) (lf 9371972895929856196636) (lf 1187981) (lf 1187981)) (node (lf 12684992669) (lf 1035953265466703968) (lf 12684992669) (lf 12684992669)) (node (lf 15504007363) (lf 7969786150348663422988) (lf 15504007363) (lf 15504007363)) (lf 3457353)) (node (node (lf 15944730714125) (lf 119858981978166) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035941177349128326) (lf 1130525562193559572) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826438324327) (lf 828755800930730020) (lf 69826438324327) (lf 69826438324327)) (lf 3539327)) (node (node (lf 819750800901554310) (lf 14227865684) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6510223433) (lf 138001058758704) (lf 6510223433) (lf 6510223433)) (node (lf 8523800631) (lf 7969885249331675054128) (lf 8523800631) (lf 8523800631)) (lf 119856096346202))) (node (node (node (lf 188423) (lf 774704904257503260) (lf 188423) (lf 188423)) (node (lf 106114751766673) (lf 1035944469373567060) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245001371) (lf 936838887815544840) (lf 122610245001371) (lf 122610245001371)) (lf 3195157)) (node (node (lf 10403111059) (lf 128654404042796) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028272) (lf 134701180551176) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369543845) (lf 7969732111551181389844) (lf 15369543845) (lf 15369543845)) (lf 3473755)) (node (node (lf 2080595991) (lf 954863183003811894) (lf 2080595991) (lf 2080595991)) (node (lf 12101460473106039095304) (lf 1130496975293464602) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 140203773485231) (lf 7969849213937586257956) (lf 140203773485231) (lf 140203773485231)) (lf 85771235688476)) (node (node (lf 10994736874783114616842) (lf 128657491050586) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12544200349672429731908) (lf 138003608961118) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16712130777) (lf 936859785516154954) (lf 16712130777) (lf 16712130777)) (lf 1053928081825431576))) (node (node (node (lf 1269899) (lf 125354795368476) (lf 1269899) (lf 1269899)) (node (lf 34638307680295) (lf 9371972926716181774420) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832853205) (lf 108863999754248) (lf 14832853205) (lf 14832853205)) (lf 3227943)) (node (node (lf 116558232961156) (lf 8486457131592242069548) (lf 116558232961156) (lf 116558232961156)) (node (lf 5033746499) (lf 138002668584968) (lf 5033746499) (lf 5033746499)) (node (lf 1892581) (lf 7674737328758622568468) (lf 1892581) (lf 1892581)) (lf 3457383)) (node (node (lf 6644129827) (lf 9150566945342316298294) (lf 6644129827) (lf 6644129827)) (node (lf 6241787979) (lf 1103489671851704356) (lf 6241787979) (lf 6241787979)) (node (lf 1007715) (lf 891813892429758502) (lf 1007715) (lf 1007715)) (lf 1116992772475125814)) (node (node (lf 11068532859376786243596) (lf 139653681234026) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 9003002018649834291348) (lf 1103500669249847366) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056413) (lf 7969930297422576746566) (lf 2056413) (lf 2056413)) (lf 14227767320)))) (node (node (node (node (lf 1138821) (lf 1035944469373550616) (lf 1138821) (lf 1138821)) (node (lf 3288719403) (lf 1026937269984591944) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769429) (lf 738671705165299720) (lf 66526963769429) (lf 66526963769429)) (lf 1148555360443678910)) (node (node (lf 1695883) (lf 1116978477548617756) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651925142) (lf 1144050653250650198) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457348688) (lf 1071975465952673800) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3211583)) (node (node (lf 50029725442067) (lf 1144008871808598060) (lf 50029725442067) (lf 50029725442067)) (node (lf 125358554259650) (lf 1130525561656688652) (lf 125358554259650) (lf 125358554259650)) (node (lf 893035) (lf 7674737329858134196246) (lf 893035) (lf 893035)) (lf 3219847)) (node (node (lf 125355869642914) (lf 139650862661696) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027448519) (lf 1130534359494672422) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 8781623050071129653290) (lf 1728691) (lf 1728691)) (lf 9060401224))) (node (node (node (lf 2483101701) (lf 126450683084824) (lf 2483101701) (lf 2483101701)) (node (lf 16040452267) (lf 126450683084872) (lf 16040452267) (lf 16040452267)) (node (lf 52233044189259) (lf 936831191234035720) (lf 52233044189259) (lf 52233044189259)) (lf 3178765)) (node (node (lf 1712273) (lf 7822239236948668891180) (lf 1712273) (lf 1712273)) (node (lf 11732417495893667069982) (lf 1117021358502264928) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 8634112179769926238370) (lf 972878683977744396) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457357)) (node (node (lf 12684861595) (lf 128655075131446) (lf 12684861595) (lf 12684861595)) (node (lf 44535120453701) (lf 1130494776001740822) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503584176538181550126) (lf 7231916400593078714404) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 100064618266648)) (node (node (lf 8486322024707295297670) (lf 136353669906516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027440272) (lf 1130514568956166192) (lf 14027440272) (lf 14027440272)) (node (lf 17114800375) (lf 891817192172601406) (lf 17114800375) (lf 17114800375)) (lf 126452897726560))) (node (node (node (lf 1368199) (lf 819740898920677404) (lf 1368199) (lf 1368199)) (node (lf 864788446912544912) (lf 981901273442500692) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9224362949183415074970) (lf 101166210138120) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227927)) (node (node (lf 14161240211) (lf 8633941012189639344172) (lf 14161240211) (lf 14161240211)) (node (lf 106115691421873) (lf 134701985955848) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808136231) (lf 7674593213570546450452) (lf 61029808136231) (lf 61029808136231)) (lf 3408225)) (node (node (lf 6375596055) (lf 9150539923744552026166) (lf 6375596055) (lf 6375596055)) (node (lf 7181393995) (lf 1130511268944838682) (lf 7181393995) (lf 7181393995)) (node (lf 16040960177) (lf 7969885242734605287460) (lf 16040960177) (lf 16040960177)) (lf 85771235885084)) (node (node (lf 783720904639398026) (lf 15435874400) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510599237843) (lf 1130517868430622782) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056315) (lf 999913478834339920) (lf 2056315) (lf 2056315)) (lf 94563771711512))) (node (node (node (lf 3020136461) (lf 8412580074508629049372) (lf 3020136461) (lf 3020136461)) (node (lf 65425170161687) (lf 9372062998708729348180) (lf 65425170161687) (lf 65425170161687)) (node (lf 1826911) (lf 122058139484168) (lf 1826911) (lf 1826911)) (lf 3457321)) (node (node (lf 84023517438318590189256710) (lf 94564443144236) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15235326147) (lf 138003608223752) (lf 15235326147) (lf 15235326147)) (node (lf 16644882660) (lf 6125057705276382412822) (lf 16644882660) (lf 16644882660)) (lf 3285391)) (node (node (lf 15235063971) (lf 1116992771199860790) (lf 15235063971) (lf 15235063971)) (node (lf 7315529797) (lf 1130517866685792292) (lf 7315529797) (lf 7315529797)) (node (lf 811059) (lf 999900283486847014) (lf 811059) (lf 811059)) (lf 14630838362)) (node (node (lf 130304007577771) (lf 1116998268757803072) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232641372183) (lf 1130517869235929162) (lf 52232641372183) (lf 52232641372183)) (node (lf 1941725) (lf 8191327260602071187536) (lf 1941725) (lf 1941725)) (lf 15301640216)))) (node (node (node (node (lf 1204359) (lf 119852807929880) (lf 1204359) (lf 1204359)) (node (lf 3154468903) (lf 1144030862041055304) (lf 3154468903) (lf 3154468903)) (node (lf 66526426865689) (lf 855765297221763080) (lf 66526426865689) (lf 66526426865689)) (lf 3252619)) (node (node (lf 927837190414745734) (lf 8634058096983858167836) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 136902151184567) (lf 1144034160576036954) (lf 136902151184567) (lf 136902151184567)) (node (lf 6913040483) (lf 7231799293808627335180) (lf 6913040483) (lf 6913040483)) (lf 3408193)) (node (node (lf 10404368998033136959498) (lf 9371972904725949218860) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125358554259588) (lf 1130496974890811412) (lf 125358554259588) (lf 125358554259588)) (node (lf 892973) (lf 7969732114849716273178) (lf 892973) (lf 892973)) (lf 3441021)) (node (node (lf 125355869642884) (lf 786504) (lf 125355869642884) (lf 125355869642884)) (node (lf 14966972619) (lf 1103489672254357546) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 909828291610361904) (lf 2007253) (lf 2007253)) (lf 136348502523976))) (node (node (node (lf 10000375941) (lf 1053967664244621336) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 1117018059967332424) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 972862187813158920) (lf 52232909840411) (lf 52232909840411)) (lf 3293453)) (node (node (lf 1812111379) (lf 8633895976193365557292) (lf 1812111379) (lf 1812111379)) (node (lf 140200686117039) (lf 9371999957110039068772) (lf 140200686117039) (lf 140200686117039)) (node (lf 1603336999258325028) (lf 6124994653782087483412) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391829)) (node (node (lf 103914386186381) (lf 954863182198407222) (lf 103914386186381) (lf 103914386186381)) (node (lf 44535120453641) (lf 1130507970141470742) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943791) (lf 7969786163542802956324) (lf 16040943791) (lf 16040943791)) (lf 116557561364504)) (node (node (lf 3288637449) (lf 15301640278) (lf 3288637449) (lf 3288637449)) (node (lf 6107619411) (lf 1130534360165761072) (lf 6107619411) (lf 6107619411)) (node (lf 17114783927) (lf 936856486981271620) (lf 17114783927) (lf 17114783927)) (lf 139647037456480))) (node (node (node (lf 4899151881) (lf 819740900531290140) (lf 4899151881) (lf 4899151881)) (node (lf 12282388643) (lf 1026937269984690260) (lf 12282388643) (lf 12282388643)) (node (lf 761947) (lf 972868784883023880) (lf 761947) (lf 761947)) (lf 3424537)) (node (node (lf 5704458261) (lf 94564443029548) (lf 5704458261) (lf 5704458261)) (node (lf 12953575601) (lf 138001460477960) (lf 12953575601) (lf 12953575601)) (node (lf 15504007367) (lf 882806691967041556) (lf 15504007367) (lf 15504007367)) (lf 3539297)) (node (node (lf 1278096) (lf 1035927976699150390) (lf 1278096) (lf 1278096)) (node (lf 129207314800843) (lf 1130522264061280282) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941713) (lf 8781623046772594769956) (lf 1941713) (lf 1941713)) (lf 1026915282369413164)) (node (node (lf 1053937981793255562) (lf 126459138850916) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121510599237829) (lf 1130512371275055172) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089211) (lf 7674737355146901635140) (lf 2089211) (lf 2089211)) (lf 100060390408216))) (node (node (node (lf 6346382602072256233604) (lf 1035913683047874588) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437512780695877238806) (lf 1053962166686400598) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451415) (lf 909834881834975240) (lf 69825364451415) (lf 69825364451415)) (lf 3309867)) (node (node (lf 100065692762246) (lf 1116987273641639980) (lf 100065692762246) (lf 100065692762246)) (node (lf 14161633475) (lf 738667312957390860) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 6494001593950499291158) (lf 61030076604459) (lf 61030076604459)) (lf 3391859)) (node (node (lf 12013887651) (lf 9150620988537844842550) (lf 12013887651) (lf 12013887651)) (node (lf 1695823) (lf 1130496976098770982) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 7674728331454972461094) (lf 2007267) (lf 2007267)) (lf 1138784)) (node (node (lf 103915728511141) (lf 981890277923536960) (lf 103915728511141) (lf 103915728511141)) (node (lf 1777753) (lf 972891876976427088) (lf 1777753) (lf 1777753)) (lf 2089087) (lf 17046683672)))) (node (node (node (node (lf 1335435) (lf 136347495612440) (lf 1335435) (lf 1335435)) (node (lf 7449468967) (lf 128649974693960) (lf 7449468967) (lf 7449468967)) (node (lf 66526426767385) (lf 972858889278226440) (lf 66526426767385) (lf 66526426767385)) (lf 3449251)) (node (node (lf 5435957261) (lf 1035913683048071196) (lf 5435957261) (lf 5435957261)) (node (lf 136352328261814) (lf 9150621008329054142554) (lf 136352328261814) (lf 136352328261814)) (node (lf 15772459235) (lf 7969732107153134878732) (lf 15772459235) (lf 15772459235)) (lf 3162439)) (node (node (lf 119857237680266) (lf 9372062976718496792620) (lf 119857237680266) (lf 119857237680266)) (node (lf 98530627489893313900199942) (lf 1130512368053829652) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941733) (lf 972878684917268506) (lf 1941733) (lf 1941733)) (lf 3359103)) (node (node (lf 6912598055) (lf 16643981384) (lf 6912598055) (lf 6912598055)) (node (lf 16040845519) (lf 1130517867088445482) (lf 16040845519) (lf 16040845519)) (node (lf 8121147479) (lf 7969849220534656024624) (lf 8121147479) (lf 8121147479)) (lf 9060483158))) (node (node (node (lf 13221666949) (lf 6715389547731715719196) (lf 13221666949) (lf 13221666949)) (node (lf 4362477585) (lf 1117021358502264904) (lf 4362477585) (lf 4362477585)) (node (lf 104576584816600607743361050) (lf 101166075904008) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260687)) (node (node (lf 10134659219) (lf 119858310889516) (lf 10134659219) (lf 10134659219)) (node (lf 139650863194286) (lf 137998104625160) (lf 139650863194286) (lf 139650863194286)) (node (lf 15369789605) (lf 828752501322055700) (lf 15369789605) (lf 15369789605)) (lf 3359063)) (node (node (lf 12684861581) (lf 1035927976699035702) (lf 12684861581) (lf 12684861581)) (node (lf 48933166948361) (lf 1130525562327777302) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114718415) (lf 936849888569327652) (lf 17114718415) (lf 17114718415)) (lf 125353386082328)) (node (node (lf 1400875) (lf 17046683734) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 138002266783818) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161176) (lf 936857586492899398) (lf 206716307161176) (lf 206716307161176)) (lf 774704900767711256))) (node (node (node (lf 221195) (lf 9150404801462079504412) (lf 221195) (lf 221195)) (node (lf 20669939732) (lf 1144030862041153620) (lf 20669939732) (lf 20669939732)) (node (lf 6510321693) (lf 936845484885409800) (lf 6510321693) (lf 6510321693)) (lf 3195163)) (node (node (lf 117108525670547) (lf 1116987273641525292) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526449) (lf 138001997414408) (lf 12953526449) (lf 12953526449)) (node (lf 16577781959) (lf 999900282278887444) (lf 16577781959) (lf 16577781959)) (lf 3457381)) (node (node (lf 1335331) (lf 981884780768084022) (lf 1335331) (lf 1335331)) (node (lf 1053962173398212746) (lf 1130496975964553252) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1007735) (lf 7674638259462424887334) (lf 1007735) (lf 1007735)) (lf 100064618528822)) (node (node (lf 24741897609229) (lf 128658296356966) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406084) (lf 1130534361507938372) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007709) (lf 7969903274725300846660) (lf 1007709) (lf 1007709)) (lf 1026920777309929496))) (node (node (node (lf 774704907278172292) (lf 8634031075386093895708) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015777091735) (lf 128649974775894) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967062734) (lf 936857579513495560) (lf 14967062734) (lf 14967062734)) (lf 3375413)) (node (node (lf 48929945346069) (lf 8486484153190006341676) (lf 48929945346069) (lf 48929945346069)) (node (lf 46734143692867) (lf 1130500272888872972) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407411765419) (lf 891813891356016662) (lf 131407411765419) (lf 131407411765419)) (lf 3375481)) (node (node (lf 303139) (lf 116561118134336) (lf 303139) (lf 303139)) (node (lf 7449747535) (lf 1130507971215212582) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 7969903258232626429990) (lf 2023651) (lf 2023651)) (lf 15436177510)) (node (node (lf 130303739076749) (lf 981890278326222912) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106603545) (lf 738667307118723080) (lf 48934106603545) (lf 48934106603545)) (lf 14093884496544902529118) (lf 5771952152))))))
set_option maxRecDepth 524288 in
private def p28312 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a7e03385db1d3d3c9e03385db005600b45818b1d1d3f030409981209cd3029c74f471f8e421c7c7344f25968e13dc5a94edd846e3b745808f111e493b767888edd1e4b2df40da8ad49c2f385c5624edd846a175c1618f111d323aa42ec828709ba152c0d4837707260e7c0118e8b1dae3b742eb82c3050e0afc1628b35008e2e4c5e1820f014a19f2768c393012d2e9e0238ba317362e9c0a78ed09e4711dc59f427f8bae09fc1614b5d836e2d72773c0c11d153b1e2eb85d91dce152a5afc3630cd30e342ae452b9d8e012431f8669010614ac0d14af996be2be457e4f218bca39ca78fc5db0bb22e7471e8b9a9e3b2cc458b8acd1e3703f40764f198142027455f4f17836206d45644b5f83c207745af462b8dfa18aa78ac04d01f13c4e2ed85d915c638f456f4f119d5e0b54787c08902b93c3627b8b8481e3011c0418ed501e13c2e2ed85d707de121c5c64f09814a020a783c0af02b93c162ed85d91e0701ac1af4f0184ba3bfe73c85c09dfb019403d4af983b62be277dc5d70b1215f4757829105853be65c284cf17c13bde38786309deb176c2ec8b4516a6133c71e8b509c1f15cc2f18e0f0de93bce5f28bf91de30e6c7724eef807601ea774c38d1dd1190e1c2838917c1187635280830c3a190a30bc6171ddb18f40414eeb8092012c5c14ee980ca176c2ec835e9dcb176c2eb84869dc7008c0eb4ecb975e38f45d64ea380ce3a8a70fce3d17d52c0670f8ebd1d523b2c5808b929d93193c0764ba7816602e47458b4696032e9c7558e1f1d963af411885d7057e0b0c1438b01166a013c7648147008e02740ee82c5043601847718ee5012e3b9e1bb867c9dcb1794057855c9dc71764035875909ee2efa764cb4b1d160044011818d1d912e9e7658ba69d9f01ac1c680969d9708c47574e1f8462013c76581691d9e387a769ced301053b8637e864e9dab193c37e863c9da718fc763c4df01d9387e11880a71d9605a40328ec7009e3aac2eb82bf0586025c16282871d823b4c0ec8ed703523b845a58ba7042a0ddc2708b35008e387c050867c9c3f011c1bb85db0bb22b7c5668ed5071a0e4470f8ae315de13dc1f78a769dab085476a867d81061904120861b8c3619f2770cb35028e2d2a76fce130ab93b7676d8b59029e2caa76dc14702962cfa76cc4f716753b5e02f8061168d3b5605280a115cd3b4e0b4803903193a7e03281391d3d192e386864a9d433a843134ed187de03c2767c27d034d3b3637786629d9708c42eb82c304fa3b265b28ba7036e2b52763c5d902e2075a762c5d705a609f415e4ec380ca01e2760c12d1d613afe7598ebd8bd217942ec8207041601a41168ebb82d6075a75cc397090d1a7e386869e9d6f197c75ac70f0c753ace2eb822705ae0afa755ceab17913ac62ed8067023d3a662c4857d009a013c1488e989d573aac757c5d705aa0afa756c0bf01e53aae1138bb704622e3c0da8af08c8f1c3c3234ea98bb23a9e0348ea69c4f01ac7134ea38bb63a8a753c22d03a5065e7098bfc831f063c00981969d4b121c5fe4ea3818e048a750c70d0c713a7e01b80769d3b176c2ec838707063a6e5f68e3d17e53a662eb809105853a5e2eb8e9581120b0a749c169034d380670085be9d23014417483289d1f0054746c027031918962d186010e3e1894388c7110bc53a2e2ed8e8980ce048a743c39b090d380e2cd8e029d0b175c741c235057d1a3629c860e8c47188c3464e8182e605d42c84e7f8792188635d85c30c421c22732c45d1cc939f622f848c9cf716742df4e698b3639a273cc7010d031c54340461f8da2187c38185be9cef1c0c30f8699058d056e057815a9ceb16a418e83f29ce70e8c2ae4e718b66164c14b85cc9cdf169c301468b8e421a2a736c5190be939ae24586b70e2a1b3a734c5d10c05399e30f86989c57097c341c5e31c561a0a732c3a70915398e200831d1bd9398607582749cbf094c0d082729cbb175c2d7860e8cb3188432c4e5b80ae102461846c38e421b0a72cc0ad049d1afe39086be9ca339442c84e578e0a1a0a72ac24d048a025a729c54d0be939460118025095d393e15285f49c9b08b40e74e4b8b7e39262458e478e061c143684e4587f60ecc1e34e43802200941884e41807e0c5a71fc16b03e2073a70cc2f11c3138f6035839505e20d8a71dc0e30046064a71cc08b08fd38de2eb82a30be938d604581569c67014419244df8dde194226bc4d709be1642718c08f012600a2717c4bb1c5b178c36e8e2b8e0a1c5a0b6c16d02de1642714c051072a0c92713c39706c538962d784809c470e7c04b4e21872211fa247c473091d387e21685d71c26385a70ec5930b5e173270dc5d70bb2279a70cc06b072a0d6a70bcae3086e2bba708c06b05d6384270ac38f064f014417483269c270e442414e11871a0d6a707c7210e21383611781d29c1705c40e74e098b8212d438086db8e2a1b6a703c5d508ae145c0f1867b8bc619ec37987189c0b166c2e884e50a4a380e2e086011c031bfc6ffc7210e3d37f62cf840b0b850476067811c9bf710642e24df98b42170a6fbc3bb077a00a26f8c56504b906be0b8822b035d27e622985d508e20edc21d49ed88020e9c6f849eb93d6100c20389ec93d727ac20c89f89beb37d449c841912a537d62018407127537ce4fe8a05080227ba6f8c31d0685) (ReplayFast.packedGroup 6 0x23c1bc80a300be01140a48fc7174608640e3c0830c761c3c339834f06ca0dac0e38bdd161e07647774fc78bb22dce7a281d7171a05ac0d98b729f8b028404d8afe9ec33d841198229012a023421b85db0bb20d7c7e0cbaf1f6706d45c24f618aa2176c2ec8fc11e06175c2ec8fc10a963d8421b8bcd1f66137477d4fc19ec23f0421b814b00be175c1bb839d07322f845e68fb317de0b0c7cc80a304ca02e41f780f1041e3efa7e0c4370bb617647e08f030bae17645e68b9d057e01a47a281d3170a09240da8bae9f831764047839916d62e727dfceb3175d3d862a88f609f5b176403481d700323f127b0c5db0bb23eac7d682191f8210dc0a5805f008a175c2ec8f9917de02e4051837d010618e431d863d0e1a1c3c37e86b30cbe19cc351866702223d842a584cb1f862f842718b8504d6058c0d14f6197de0df4047809301160e745f083371ec23efc0e14fc1886e17a42f2804d1f820e4c2aa8fc51e0a2e745d780af012e0194584820703ba1d427e2c5e90bca176403481d303ae025c0b58fb09f83176c2ec8fad04323eac21b814b00be01142eb85d917de028c1be80830c7218f438686fd0d661a8c7e0854b09963f0c26d8be09f870df40518045066e0eb423883229f83017c21b8bef0146052c022837d010618f437e86a30c761c3c339865f009a023c045839d17c20cdc7b081c31f7e044405980f49ec301140af800902c60c847b08b849f7f04940ec807d00de2c227dec06916d73d145b54fbb8036025a7dcc1db1db93ede13f8bc69f6b0dac5874fb3979a08d413f8bbe9f6302ac1054faf80d2176411781d7004e176c1cc83629f5b10dc2ed85d91f5617645ce80691e8a08bc5b54fab80d60e641af4b6b83ae2e140b581b316d53ea6270832a9f4f138c5d6855517c93e965fe83ef16813e8e2ed85d7172a2cc45d18ba507de17f453d4fa1961e3ba45fc4f9f96223ba45fd4f8997e62fc42fe8f889efb2f445e78b03086e3df27cecba315fa2e7c21b8ee917393e6e5a080b9022d3d962fe8f648bf311642e785d70bb213dc21c816593ce071c0e485f902c93e6659f843716753e4e7b18f929d37176c2ec8e9a9f2f176c2ec8bcb17a238f421b8bcc9f2b3c7c21b8ba29f272e5410d8bd29e7f3b5c2ed85d71396045c05c8f3e9f2313ac1504f8f866e03f402c4f8d81fa03ba7c5c1ad049e099416282ae9ebb0114041863f0dde1a4431e86fd0d4618ec387867306660b9419084cb035206b40af826503863d741574f898bb6175c4e589bf086e0fbc59d4f87823e3c945ad4f8596122c4421b835389ee0d4a7b1c2191ec53e0e13281a682cf3b145e3416582ce059428b8e0e89c7175c2ec84e286a308640038009022e0d440e4426f9e0a2f82134c26f04d2383a7c0ce3d17e13dfe1f780f09d931bf476446438c862fb41c08bf29efb3ba45e64f7b9ece084c5ca4f7989b62eb27bbcf77043e08845bf4f77971e08745e94e1f9c3e2fc27bac55b173d09b62ed85cf0bae17642fe89cb0562279c21b8435086213d42788b8504cf09b41338e0e9ee713dc4e34f7189ee2e527b7c7150def1bdc2b94f6d82c607640e14f6b807a038a7b4cba51d262dd27b3c219041e2ea2271c4e30a953d9627b8bf09d3f00ac0168afb1d3e2c527b1c22117493d8626581a89ebf13742a54e9d87163a727aec2c503b2093a770cba904d62cca70dc0b9028e018413581111c36198677086609d6b002c0418eb50c2919de36586769d7701a475d4e9382d63a4a07bc04d01ed1a4e0a4805f0d253d6e0b58206817f02fc7abc04d01e91a9634a86a49ea701942ec81ed03a51a4e15781110d261b2c3324f4782d6063275bc0831d6e0442794c0691e893afe054824e9d27176403481e903a918ce022809b0c652c6e07e8b1a8c6701c402c862b0c65386e05c80ec96af11c45544b2d809e3a4a589c227057d1e0e03081c2823f1e0c5ab8f531c36047c7948ea300ce17a42c4857d0bca17647458ec1002e3afc14a81991e8a081c11b8225035213ac0dc86710d3a1c2c79c89e4823f2d5c7518f531eae2cb403385db023e04ac58980fd1e8d3d5e5ab8f571e5206327acc23b05953d5e03385db0022048a733ce670cd93d4e0be8b5700ce17647458ec10046060446385e90bca176410582090446075a7a2c5d91e892d5e5628b4b16ae3cb62e5842896af3cb45a481b5168a2d2c3c1828116562d5c0808f469e5b3d447968f510f0616242be8f5305be0a3a7a9cf510f0616242be8f5305be0a327aac5cb05413d4e3c1828116953d46056815c9e9f01441c782e906493d3633b86cb0c6d3d2e7598b489e931c0c34c4f478bb21fca7a2c1710456075a7a1c7011e713d065a281b516911f1e3e380d501ae21fa3e3c81101b61f1a79fcb3f0bfa2d0279ec225034d3c8e2e08ead8bc61c0438a87128cdf1bcc3374ea181063a8402c492f809a3ab23c1c92f1e462cac2ec878301f13c8e4978ea30bb617644e38e1b0bae26ec2408f229cff0ed420b84551cfd3a4e1128e929e77391c246492f8bb224bc3f980eb13753ce62cd85c09e6f3acc7458ec10046004475e818c9e6b13840d646c58e2a1b1230fc61f09191c0e38287029e6719040414f31969a3a8c59b4b35966a3cbe7518b4a8d6f1c5435b4f2d85a62d2a301c5a508ea180a795c0670bb20754794c0231d15)) (q (ReplayFast.packedGroup 6 0xeb4238827e8c2f052c02f8617044a3b6c03585db0bb2185c04a8363004e089410c8e9d008a020c5d3863f0c8217f437786cb0d221bc4158852f04ca013c26581aa8c2f185c04d80a31f3e17f43fb46178432185c7ce878a977f09b47db4ba78bca39cc03585db0bb20d7c5fd46179d3a011404186410d961bc431f86ef0d22013c30b85fd056209945d3852e8c2f3e5474e8045010618fc37786910c7a1bf4351804f0bb2176c71e8bed17f63d8415882650c2e2e9e26581ac8c2f0114041863d0dfa1a8c31c870d0d663f0a218c091174e024430b84310142026c0518f7d1d662efa218c269038e185c21a821b0bb2176c0488e3d00d63a740a5805f008a020c31e86fd0cce10c45e98fbb1f120d7e1c6835e9f773a7402f814b086a086c02280830c7a1bf435186390e1a1acc7dd84cf1f853eee5bf8fab9e222df25e9cb83036a2eb2218c1c71d3a017c0a582690c2e10d410d8045010618f437e86670d4617642ed80911c7a3e547d58fbb00be052c10d8045010610c45e94fbb8bb2176c71e85d71ec22f2c15f82d317793eae7c48be4886310c45b54bd38bae2dfc5e982be8863190436586f1043610c27cac06b0bb617647ca4f89843601142eb8b89179e058c26782c304ca068a5b5ceb31795185e0e3857d0bb2176c0488e3d0b0a1394134814b00be175c10c8f890bfa278c7ce8b6b0146185a5b5c5fd1d3a011404186390c7e1c3437786b30d222dac1584f9d871a3c125b5c5d90bb601ac1af85fd0bae17642be85db1c7a161427289e31d3a0e347ce84cf16d62e227cec1a117052dae2eb833716d60eb27c4cf890136028c7cf4f89971e08642be85d90bb638f42c284e51d3a0114041863d0c7e1bf437786a30d223e2427a4f9985d60d827c4c5d90bb638f45f6806b1d3a3e247b08bfb1f2b0e340588fbb06c53d8602283371ec13e262eb89e303420ac27b0c06b0bb6176423b827f863e09b6171836084d3071c13682691e523cd45ca426984da09fc134822d04462dfc777c1b5175109a613f826901212f4e1698b7c84d3176c2ec806b04d1185e5c484cf17c910d67558bd284ff09b42ec85db012238f40e38e9d0296017c0228ba516ee2e5410f8eef086a185c13f4eef81222e9e03585db0bb23bba13fc64f0bae0b0c1328ba7166209fc5c9426d812201ac2ed85d904da3bbe04a835e9db702840518bbf9f8a3ba45d84b6b88e226fa3c5c5e50ab913d65c781b5176d09b604881c7086a099c13644f18bae2682133cf291d3a017c0a580451ec6020c32086cb0de22e942fe852f0996013c03585db0bb2099c0d4443580d6176404c80a10136028c7ce81d70032025c1c68bb11ea62c32136c1c70bb2176c048806b04da09a42fe81c71d3a017c0a582ab1eee011404186410d961bc47ca8b770863133c297426d80d6176c2ec8ba504d3075c133c02706c1024621b826d1ec210dc3c58b9d04da083404881c717e610c421a8e9d0296017c02285cf0bae17642fe89e709e213d41338225175e0284041863f0dde1a44158826504d22daa133c1c7086e2fcc2fe878b173a09b41068e9d0296017c02282670fee020a5b5c0f91f311fde2eb80530fed099e21b8b850bae17642fe89e709ea13c421884350296173c31f86ef0d22099c158478b838e3a7402f814b04da0834022843704462ebc050808d1e8a2fcc1168bcd0bfa0254048878909960cac77c47898106190436586f10a5d09b613681c7086e2fcc21884351d3a052c02f804516d62e7410d8edb0f122f343c580830c7618fc38786ef0ce61a4479a8bbe8f1702847df47898bae17f43c58789015e025a76dc1c7086e2fcc5b58b9d043609b474e814b00be011476d80830142156c5d74edb838e10dc5b58b9d04da175c5b98bcd057e3b6c79a8b8496e718fc3778691071e2f840498bf30436052c2fe82b11f12099407c4b6b886e2dca136c1c7086e3a740a5805f008a2fbc0518b6b041a020c31f86ef0d223bbc5ce826d1ec32f3411882271f8109b62f2826d044a1572136c43704da2fca777c5e5044615725b5c43717de028c0e38bf3086210d474e814b00be01145b58b73173a086c041863b0c7e1c3c37786730d222efc0278eef179a3cd67598b009ddf2fcc2eb85e50bfa1e2c04b80ad0ab92efe2eb8b85177e2f3476d82be977f2e140b1821b0296017c2e785fd03860724158851109ea099a5b9c5d91f792dae21b8bef0146071c5f98e9d0296017c02285d701260e8418c8b6b173a086c041863f0dde1a445b98f9705860afc76d8b8504fa2efa76dc1b5177e0b4c5d74b73886e2fcc10d814b0bfa0ac41328f3504db052c10d826c96d7023c21b85d916d5071e2ed85d91f56071a1a8c3991e09071e2a88f61038e08a41198eee838f3d845fc85d7038e2dcc5d1835102923b6c5e882c31d660a1c777cbb5036a2e321a8c5d70bb2152c2658f6117e20d445e88eef1f922f761bc804505ce2f721a8c5d70bb2152c26583790146017c0228219010618ec31e870f0dfa197c33986a306a23edc7e4c4db17d53ede0228bdd866e0c825b9c5d91ec201a45b941c79ec22fc45fc808f01162f745e88fc71746071c7db8eda838f175c15f8f6117e2028c02f8045038e083c5da8bc785a62f1a0e3c379038d3bbe5f883790146017c02286a30dfa18f4041820f1d662ed25eecf610116) (ReplayFast.packedGroup 6 0x17640948e3d099a1b244e38f6513951b2602886c917f22e8c0588f208d93014404885db0bae17f43d580ad012e088c7ba44cd8292017c02280830c761c3c339865f0122176c5fd82690162058c3b88115038601bc09281d900fa2c42094cf770122176c2c2857d09ca3de47b4863b0e1e19cc32f81490122017c2ed85cf0bae17645fe826902c6271c4e58115022e070c4e285fb016e02f405d81d90a2213347078b29025239a4588447b88f202442ed85d70aa63ddc23d8f7d071e2fe47b68bfa88f7052402f8045010618fc37786c90122176c2c2857d0bae0c642728f53171a2e3c2fe847b15420c745154f538122176c7a98f69899e27127a9c14900be0114041863b0e1e197c04885db0b9e175c2ec8bfd17f609a41c68b73138e2c1e4e58115022e13cc27c85fb0d43119405e80bb1c1d11e623c86a106ee3b92350cb0716fe11e42ed85d7090e024402f839b073e0e5c5e58435179a133c1738bdd1f7e1a8438786aa960f2c1c1bd837f06f2154c74d4b0788f2176c2eb8b07090d3c860348223012d2f5e02283371ea52c1e0a484790122017c022839b073e0e5c7bb80830c761c3c3558b0717062e145c782e71ed12c1e02f8149008a020c31d870f0ce615f41cf8585073613941cb809317ae2c1c5f04bd780be052402280830c761c3c32f80910bb6045c4e280b30172133c07a8b4088f3024402f80450bb617647b08bd71f3611e45e88bcb0296014471e8bcd0aa63ddc21a80830c761c3c3558f211f7d3e6e2ed85d906fa0de470f447997ae3d8404885531eee11e47bc4f89971a3db45c74bc9815a025a23cc5d90bb638f402f8149008a020c31d870f0d5602442eb8bc91f4211e44e58f890292017c048863b0e1e197c08b80b300a203d47cd44798c7e1bbc3648149012211e41344fa180a23c861718324979317642ed8e3d0c761c3c355865f0292024402f85d71e423e844e58115024a2f247c4c3531f792f267c48bc89f4317642ed8e3d0122175c1348fa11f693e260568f889f87088c2ec806903a63b6e125809697af3d84048805f008a176c2ec837717ae2f445e5814b1c7a0e745e68f77086a020c31d870f0cbe1aac76d8fbe86cf0d9c7074fbf86a62e541b5834d16053eee2638f9780820c4a5ebc3771ec2024402f80450bb6175c2ec814917ae3ddc041863b0c7e1c3c37786ab0d923df471e8f971f3e3eec23c835313963ef62fe8bf088f33ed42fe83a708f13ed65f88ba3069a3ed27ddcf61008a02445eb837700be05247bb80830c761c3c32f8eda9f2f17642ed8e3d0c761c3c35580910bae3c847cf8f971f4317f45154f9786ee0254047809100be3e5a7cfc63b0e1e197c0a4808b011e024402f8e9b06ca0dac08a8bdf1622049401d80789f2f3f1c5f88353174511ee2fe847a9e4318ec387865f1e413e2616f81549efb02447bcc5db0bae2fac5f68f6d8bfa272a5ebc14906ee017c1cc839d17c22e0c10e80830c761c3c3398b07843a022c047805f06ca0dac5eb8b07069a00ec5cd8f6d00f53da61a9836b16ee0d3457d4f6181220cdc2ed89949ea70c6418f832305c60b9c5b58ef917e53cd601283609e430524048805f1db7001c08b4ec581063b540774e998bae176411a854b1ce7136c7bc8bd3836a2e0a5e3c5db0bae384c5e74bbf8bb6175c7098eb3179d2dae2ed85d913bf01ac1b147f79d32025a359c39107362f920b2c67302c9138e11984e28ccf175c2ec8666887306d47bc410f8292017c087443387360e7c5f641658432017c2e785d70bb210e421984f702c9199e1198f5e8c2f0e441cf8bfa8bf3176c2eb8eb881230244158c5db0bae120213fc5db0bae3a1c5c1426d836a2ec2134cba500d23d145c781b31ed1071e109821d16f1068e2eb85d9045e136c2a541678bb6175c1cf8486821f02e413580f08123071c048810f04d2057c5e8827f02cd057e0d1805f0292057a0d1c09b01463e820afc5d90bb601ac0af8f2106be2fe20afc5d90bb638f45fe8beb0712086c02280830c7a1bf435186670346013c31f86ef0d2218ec3878673044a3e545fc826d1f6e132c0d481ad02be09940e48527056109b603585db0bb209b20d1cbfd04362fac02285850afa2e342728163099e068c3bd826504d603e459f42698122043c5d1806b1e8a2e34134806b04463f1a087c091021e02845da80a30ab62fe2218c4cf13bd0d361118f52821f071c0488bf1021e2f441a68167971a059c580434d812209fe13485d7044e2f1c15f410f838e02445fe838500be01140a48221010618ec387865f0ce6043c7948ba309ee17e40e480050221043e0e3809117fa0e1402f8149008a0884041863b0e1e19cc5c6810f174613dc0b181c8821f02445c681c717fa0e1402f8149008a0884041810f04d306d45da410f80d218ec38786150c721c34317809100be01142ec82231ea6074c0eb8b0f03b2057c0158071069a043c0054091838e024413484310c2e09fc04d80a31e6a3df213fc269038e02442188617086a086c0358e9d0296017c02285db0bb2020c31c863d0e1a1bf435986a30fee2c047cb827f06be2f3a3fbc1c71d3a017c0a58269012210c430b843504360114041863d0dfa1a8c31c870d0d6608947ca87f70bb2176c71e8b6b04ff01ac022827e974f01ac2ed85d9177d1fde5e78ec5178509fe2ed85d9066e))) (q (q (ReplayFast.packedGroup 6 0x4360278fa881f313d413f8f2901762e7c5ca837f08f6017c022812901f63dec041863b0e1e197c0278091021a176c2eb82811c2603e479f42819e52176c2eb8281090e3e8a27ac27f1e5202ec5cf8b9506fe2e9423d805f008a04a407d8f7b010618ec38786ab0122176c2eb83911eda057a1bfc0bb08f6017c022812901f609fc7948f7b010618ec38786730cbe0dfc05d809100be176c3b88117022a001405b8125038607640ee81db0aa22c8c5868b6f0cce00f4045807686ff08cc79485d70bb22e7c1c98f5e85633c345c7427f82521dbc27a80bb08f6017c022837f1eee020c32086cb0de213e45c78b8304fe2e24028838f05622e3227ac37f063215f42c284e501f602442ed85d70bb2271c4e589c50a4e13d2297c0ab00ed13e60da812888f705245e387a886ff154409480bb02cf06d45c44129817603ec04885db0bb22ec40948167176e0dfc5d68367071e11ec5c884f7144e015c414447b845a3eb21bfcb0116f22edc2ed85850afa0c6423d4129817603ec5d8805f008a2ea40a48167176e088404186410d961bc40948bad071e01445d48bb704423b945da82b18bfa14bc265832a825303ec5d4814902ce02ec048812917620ac41c88ee482533ca4094416781f602ec2a88bb0825304a45c840bb81760dec1bf83791f36059c74d44f384d6249a1b3c5db0bb23b2a05dc3a301f6179405d855c834706d47d540bb9ec2175c05d82350586068c333827d14f5068e07d80bd0dee3a6205ecbad073a138c74c40bb9ec203ec048805f008a176c2e785d70bb2068c3728f290cce3dec1cf8399073a1ea45f08beb17962e6c041863b138e272c38784f309f217ec32f8117017a02ec1b346e59ec2068c2ed85d70dee3da47b081a30dca1dbe0da8b7e8dcb3d840d1852501f6024402f80450bb6173c2eb85d90426020c31d870f0cbe271c4e58117017a02ec73989c50936168c2688f6f0dc91bde1ce8bd28347149407d809100be01142ed85cf0bae17645d48bad029238f41ce81a3175e138c5c88b79038e271c4e58439010613e44e2863b0b461c3c268865f0dca045c38a80bd01761bda158c3190afa161427285db0bae2ea45bc8bb7176a09be2fe84cf154104a602f804501f63d9c041863b0e1e197c04885db0ede045c05980b9025109a65da83ef166504a607a8b3281f708dc0948f29044a03ec1bb826904de3e9c74e8091177a3bc4364426f84d20ddc1128319070209bc7ca85550c8509be7828bee84d30ddc1bd837f06f23a6c271826e81f703ec13481491d662efc3d442699d6609a407d8129044a3ca4027823701221acc7d38bdf05623d4a5efcbcf086a02c47ca8f65012d1ace35984cd17722f7c1338bbc97bf2f3c1c78bca977313345fd838f17d92dce5cf838f173513361c9839d17c909a675980fb02520894794809100be011413485531f26020c31d870f0d5613345dc8129044a03ec1348553009e0244158c5db0bae272c3b885fd012e02c45fd426981f604a4794805f008a09a43508f9301060ac45e7839117a10ac631d870f0d5603ec35081291e52024402f82b102be0e441cb86170f562fba350c39f07262fe2134c0fb02520894794809100be01143508f93010618ec38786ab04d213365ca8bcf086a3e543d58bcc84d3017c02280830c761c3c339865f08de022c07d8129044a013c04885db0b9e175c2ec8269138e272c7ae8117022a17f42fd8bdf000a02f405d8bfb1c22070c5b9851109f21332134c0910bb6175c7b682688d43017c2ed85cf0bae17641cc839317de2f3c5cf82190106271c4e5863b09e613e42fd870f0cbe045c35081149ed3121c3d44f6588f22f327a9cf290122176c2eb8487177b176c2ec8beb17462ff471e8f7317e12ee631d870f0d5604a479485db0bae2cde243815f8122017c5fe8ba302be1eac5f840fb8252089407d804f0122176c0568771012d03ee75980fa94f70e745de47ab85ce0d4a348caa3152611d453b43238bb6175c4e589c108ea26ca07dc0fb064605243d4839b17950c8e07d81291e52154c04885db0bb20c8c5ca8bcb086a38f47b98bcc864704a479485531f26017c022808301f602442ed85d70bb23e7c1338323138e272c27b8527138a13845f5839717c10c8e5d1839b1735099e2ed85d71ed903ee09482670292051c07d8b3684cf04a479485531f26024402f80450106099c31d870f0d560c8c5e88435072e2f341738fbe864704a479485531f26017c02280830c7e1bbc348863d0dfa1a8c31d870f0ce6197c133808b044a013c04882b1022e001c0028fb70386132c0ec8f8a85633ca41588ba284cf0cdc2a981290122017c02280830c7a1bf43518267086a0c8c07dc0fb17710c8e2ed85d70bb22cdc1f78a770646149c53d426780be0e8c18c846f0742022c0478129044a013c04885db0bae176413389cb1eba17f47cc8bde84cf04a4112826681f7013c1408f3d004603ea3d4c14902962f42094ceb3025113362328e0e88f3176c2ec80691ee21ea2094c4790252156c5e741298122176c2eb812906ee121c26646c98bb60ddc2ec8f030c8513362ed85d90aa63a745fe8389070a3e047bc4129825211e477280910bb616142be839107360e7c30b86b3171211ee2728f68825302442ed85d70aa63e240a4805f008a11e423d85531eee020c04885db0bae) (ReplayFast.packedGroup 6 0x10ce0048b5106fe01447e14321832e176c2eb84870afa154c2c2831909ca3ddc0cb8009008a176c2eb85d9017610cc1a5806b06c6009417182eb1d162d3c5ad8b591dea0ccc1c485fd06421ef435186fd0c7a020c04d827f1dd22bca219c57d0aa6161418c84e51eee065c004811f0b12175c32184cd09ea3a8c1408295044610cc030861709ee3be45f88b3b0bfa11e230bc5db00ce048c0598ea3001202ec5a08fa5171e09ac0788529813613e227ac57d0b0a0c6427280090bae2d545ad8b4516b20dfc05885fd099e01a411187bb012d13362a983190c86002405d8f77032e047c02285db0b1215f405184cd00ce3a8c0918281052a02cc0608223086613d403080830c7a1bf4351864f17ae17ec1f78ed8899b028c18c864300122d6c5a28b53099e0242140c5db05010dfe0048f86832f154c004811f0bb6176404a819708f602ec1bf8f291ec613345dc8b7309ee185c5f0838f17dd133604a80930aa63ca42668ea30bb6023c0918023016611ec1bb83191e7a09942948f9504fe2fe459e8b9f07de018407845298ab60e82266c009023e2d545ad8f951e490dfe004819708f602ec04a808f0aa6047c2ed85d91eee0dfc5dc84cd1d46048c01180b30182075c5b984f70a52185e71e8f9517c914a630e827f071e2f82266cb55071e2d4223dc095011e002408f85db0bb20e4430b839716aa2fbc09184f70046075c5cf437f8afa154c2c2831909ca065c04a80090bae0dfc7ca8bfb16aa2e245fc84cf1d4617f459e847987de2a221bfc0090176154c7bb8095011e047c2ed85890afa17641bf8ea302460a5401180b30182075c30e809b086613e427b8ec1161110ce2be8585063213945d184cd08f50dfe004811f16b62d1423c8f24832f0ddc04a8093011e154c00480450bb61764051837f032e02ec2198f291ec614a47518123004602cc06081a90c820d2c71e8f1f16722c7c03080fd01063cf431e82651d9119061d184e1074110ce004837f032e02ec2a98f770c81065e04a808f0012047c2198ef1072e065c27b8be08c83028c1bb8095011e01142ed85d90a523a8c0918023016603040eb861d069638f478f8b8316722c7c030826b01fa3b4a30ec3770012047c02285f900c2020c31e86fd0c9e17ec27b8b85167614ac59045fb808a2d04594852b171d17e61bb8095011e01140b38b771662018c13580831daa3c72294c009023e176c2ec8b5116b638f47928b53069a0dac579437f812a024c04785530012047c2ed85d906fe3a8c09180230182075c7b182b10352132c29483970a5e0cdc0518377012a023c022809102ce2cec5908061005a03f475045298aa614a41bf42b1812a176404785db0246008c0eb80c101663a8c004811f0b1215f414a8529072e0ac4297c14d16822cec278c4f716610ac67b180a306ee002408f804509e2133403080830c7a1bf432782b1008a133c5a08b290a5709ac78d44f1863215f42c284e501460ddc04a808f008a175c0488bf3170a059c59d8b2102c6018427845298632176404785db024600941d18361074113e67608b1089eb002405d83190afa16142728f63008a175c5fe8ba3171a2cfc5938061099e058c278c26b01fa14ac4bc44cd974a133c5bb447b8bae2e945bb8b310bfa09ac4bc437f866e002408f8b5b06fe3ca4792839716b217f4278437f80122d6c08f8b4508f63c941cb837e88f7002423cce9303662d0a1bfc00916b62d1426783190afa1614272822101460e8c1bb80450bae02ec1d08b590bfa1ef4041863d0dfa1a8c5d3435387de3e32140c0670246005c5e4427f8012026c0518b0d1d822d5207cc009073e02ec1cc8377011e176c07c8b5317e22e147518123167602cc1358f7e83471a7c313415f8012176c2ec8b4d172a019c0af41978012176c2ec8b5102be2e6a0b3c0090bb617645a98b9d02bf3b8c09140f980120d3c08f40bb829a054459f8ea316b1024602280630c3a2f72029c23507263abc3fb4009801202442ed80530fd5002600480910bb6175c2ec80bb1d3a03e44e389cb0a52065a05dc551017504a609281548177002405d85db0bb204a45f28e3d17de0e0c7794129801202ec1c0838717de17e45fc41158bb6176470f40fb8bb6175c0cb40f9801202ec2ed85d917f60e143648e3d17dd002607d8129001203e458081a281f3002409480bb0bae08d416180f9041e13e42a8826500be2e241438667167a133435080b9028e3dfa07cc129017615445cf80691e8a059a004c129017603ec048805f008a176c2ec847b04fe3ca47bd80830c761c3c32f86730d560dfc07c815f022a2f3c21a8bcb1c7a2f3423c84f706a6001c0048113038a04940ec81dd160602ac03e41158d663dec23d805f0bb617644e38771022e04543c58005016e04940e181d903ba076c782828104ce13dc5de8ef117c1057e07c837f017611ec02f8045025203ec13f8f291ef6020c31d870f0d5602442ed85d902be2f3c21a87ab179a0d7e035835e82bf03e41bf80bb08f6017c022812901f609fc7948f7b010618ec38786ab0ce6197c04885db0bae1dc408b8115000e001405b8125038607640ee81db0f16057c1408267166d0a065948b1116ea00f4297415f8bb602443b885d71396017c0458391071a057c7c285fd00ee2ca401e8b7481f302ec13f8f2901222e4c07c86b31736)) (q (ReplayFast.packedGroup 6 0x1ec04885d704620afc02780450bb602840338eb102463b9c0598153012e0ddc07d808300c2018c0b340fb80f6175c11882c304fa0994022863d0dfa193c07d8b1b01d903ee03d85d704620b0c13e8009166903e6759807a814301ec04885d704620b0c13e800916950266050807b00123d2a048c009023e024403d80f101ea08b411a815f1d56026427b8fb281eb3a8c77d807a81e303e4048c07b001216242be85d7044e0afc16182d31e5e0a4203dc0090bb6176403d8b4d00ce048c012809106c22f32048c00900f63cc45a685db00ce048c0608b1d01fa02cc00b8023022a0c8c08f806301222dfc7948b9504da13dc21a823301ea03c40a78bd1073e199a078c04501e2020a07ac3770702138c5e540f1808a18f437e864f1f0603b2048c1151dde01ee08a80090bb6175c03d8091009e3ca4136835101e217642ed8e3d00d600242f280f516a2048c0128b5e81eb17642ed806b01ea03ec79a812281f7002402285db0bae2d245958ed716b602841c480830c7a1bf435180fb16d60b8c1758b4f06660c7c1f7848716b103d607d8b6b004a03d207dc5e50cd103c675c80ba812304542ec85db00f638f41a5809117a60d9a048c11500f602442ec85db00d616242be85d701f23a8c0918295004a0d8c158838d072e2cf45c48bfb17f209ac2fe83ef12b90246004839916d600947458f4080f7002408f807b01223ca41bf8ea30a5e01ec0488f2906fe176c0338123018202cc0128023022a0c8c7518f6301e201142eb80fb17c22cec5908b9d01fa01840cb808306ee3a742438bf0832f013c022863d0dfa193c0cb80ec81f701ec0488f2906fe176c0338123018202cc0128023022a0c8c7518f6301e201142eb806301f6020c1bb8383070a3a9207dc009023e3ca402780450c7a1bf432780fb09ee2e6c78e819784ca069c04a832481f7013c5f684e10651024607881150012176c2eb80f91d4602440a680bb1d0e2ce2048c11501e202447d98366812301ec7bb811501f2019c75183230bb6048c01180b3018202440cb826907060e141bc80fb17f509a679581d900c6176c0338123018202cc758812506463a8c02280830c7218f438686fd0c5e193c13481b51d3e01c457d81f316b909a60228b33163214ac5bc4197899a3b9423c40f180f60454004811f01e23ca41bf8ea3064614bc1bf85db00ce048c0608ea31ec60c6432180450bae09a40cb8b9d16762c84030802d01fa020c31c870d0c4e016419b847b0905065e2ed85d7090e3d8c0228063010618e438686270012047c75185db00ce048c060839108f6065c1b584f709f109a61bf85db00ce048c06080b31d460c643218009023e01141348063010618f437e864f04fe0c8427b8fa51f1a2ca2190c045162e0d4c5d1427f89e22d02134c045173a2cec5908bf100c203f41f78ec482bf2ebc5c884f7176d03c603d8115001203e407880bb08660ac423d40f1822a01ec7bb80f90bb6019c09180c10166008c75183230bae0244243807b1eee045407c80671d460c8c2ed8123004602cc06080910632190c022815f010618f437e864f064201ec08a8f7701f23a8c2ed8067024602cc19183190c8606d4078415f8afa0c642c284e500c62fcc59d8bf11df20fbc3d140f1975e3b84599826900c603c2048c5d9012a075c30e407b80f6199c08a807b012203e403385db0246005c012815f1706136c196415f822a01ec04880f900ce176c0918017004a06d408a8bad08720cb2048c07b0cce01ec13f8433022a0c8c048822f02be3f02219c0090bb6175c24380ba86473b047e2415f85ce0e0403181c70bb6019c09180c101663a8c02280830c7618f438786fd0c2a193c04c815f06432cbc58a8f0b1f19057e2ed806702460304059804502c6002c01681b5163102665c881b516ed02462ed80670246005c2eb85d90a96025c26580990aa2121c0e3800901763f041c0809102bd09fe03d8667022a03e60048f4080f7045400480450bb617640478093012a0ddc1c9839f073a09fc05d807b1d46048c01180b30182075c13680f9175a2f8459c8b1f00c603f4041863d0dfa193c0da80ed1f062e0a07cc115012a023c2ed807b0246008c04980f9050313740d4426d9ece3dec5c8419784fe011458b8b31173e00b47c740f9822a0e4c0af80f91f81057e1368b8881f304540e38009073e02ec1c9827f012a176404785db00f6048c01181d71d4602cc06085f900c203e41b58ec106462c3a03dc009073e02ec1c9827f073a0ddc0458095011e01145a48b5316aa2d44109806301220d941b584cb169e2bcc01d807b03b23b1c162815c822b002408f80450bb617642a98115169a3cc421a806702463c9c01280c1163a03f40af8061043613dc5e68e3d06c62f2c1bb838d072e09fc5e78bd1066e053c750415f822a057c1118b94822b154c2ed85d9032e0454794822505023c0c1bf4115832e00242ed85d9064204540358e3d06c62d440128122822b0c842a98f77032e176c2c4857d0bae10cc7518281052a121c1118ea30012175c05d8479099a04545c28b3b0bfa09ac49944cd8bb6019c09180c101663a8c004811f008a018c1c284f716ee2c5c59880fd04d603b432886ef0c7e020c04d8ec115f911e600480bb0bb6019c09180c101663a8c0228ba517fa17ec0308e9d0ca21bbc31f85290105) (ReplayFast.packedGroup 6 0x19a61c783ae8ccf155c2fa41fd83fe07f42fa466389da063a32fc2e91c65197601383128cb7164c2fa4205840a0aea029c0dd00a6002a32bc0391d8519460b68194864f0e74193464f889619fa102c2350751080610285f1040101de09f80768c9338b425c4643814e3bf2320c4c7062918fe01c80ab1d8518f60558efc8c770ba418a41c580e23d340e24639815e055a319c4cd0b9e0b22318c13f028217d2176c2ef05da1642317c0390c5d01e601c80788c5f07fc77e461d899214ac2454619815e0eba149c50909910a2e01b813900f1087614585830525043e10e810e80bb017431946178ba2380a30ac03d1c75184e4f58df28c2317447374059808a016227dc5d309f510ee2ea843a8223017c08841c580c20712089c05f022501c602e8070863f012c18f40ef808e03ba076c04701d917fe2e885fe887f175421f443d8baa10f2300c5d10c01047e2eb811e8c1f1c14360460d8e0a19b2301c7050cad17ee38286dc890f1c5424345f98e2a1ab22f1c7150cf1173e34e869a8b9b1a7434445738d3a19c2297c69d0cb514ae36a86d28a531b5435d45098daa1ac2283c6d50d51141637986ec8a071bcc37345018de61aba27cc6f30d4d13d637986de88971c8422544f38e421ba2278c6950d69138e36586f088931c3c22444cd8e3a178a264c71b0bc5121e38985e288f71c642f144798e2e178a227c6fb0ae5113637c857288971bd42b9400b8c32002a224c615001510e6116853303ad04361c7810c886b174430144338bae1a32218c0691c990f9e0348e3e86b701ac1ad407f80ca01fa0d3c04f034d0d76035835c86c301ac1b043e58bb2140a0d5c04f035506a602781a8835b013c0d641d780d2075a0e7c069039d074603481d083a701a40e943e380d2382a0eac06903a90f862eb861287bf175c30743a98bae18321c1c5d70c210dfe2cb83e086f3176c22543678bb2141a1b1c5db08990d4e2ed844e86a3176c224407780ca01da03ec06500f90d362ca84c8865b165c1f3432b8b2e0f8a194c59707bd0c962cb83e48647176428243218bb21422171c5d90a010ac62c985cc823b019c08e411b80ce046a090c06702410abe02883288503014419540bb829202ea13fc0091e2509be1788e28835f013c0d7426d80122bba134c00915d9099e0048ae6847f002456f423d80122b6a11cc009159507260048ac8838f002456141c380122afa0e0c4ab0051065e151820280f30194053807882cf014419641659c6a121208fc5330c25045e2f982e0814311d447640839d6600ca024c70d0cb900ce050804900122b8c56b80631d6204ac0928ec11d4600242ed85d715a22b0c78c8abf1582084c023814d0066045c03886310e1e18ec08f808315ce0e0c7098aee822f00240ec81dd1e562b32050c04900123b042ad80a081f7002456a40f9830a3822024c0f90162059c08b804901f504560b481648093045402440fb8012176c2eb85e515e23b7c07d41159e520454053806500122b4402785e90bb61794119816502d22b2410181db117e388c70b41658466013c140411580122b4457185e90bb617942ec8207157e077408a88c6822f012479485531f26059c0a48f291dae00242ed85d70bb22b8c57880fb09ee384c4e381651de21c3c31d811700122b9c2ec8af109ee0ea44ce416780923ca403d415f82d2064a08bc5d90c86020c025878109ee2fb2024c04901f102460348e0c809302c402480910bca176c2eb8edf009203cc07dc0091c2e099c57740f380122bc204cc3910ab901260488049024608bc2ec806903ae05ac040c0091e2e2b2a024c00915c6024407d807b0246176c2eb8e130122071c0a4805f00122b2c04c8e1715de01240b1838301021c3c31d868f010603cc11f898281e701340a4805f058a0abc13280f30166045c33186ef0cea08f40e1412380122b4207dc09101f5047e1bc8f08822b0d3c45f40fb838e052402f800915962b9c5668ad1009202941bc8163010618ec387865f0ce6070c0ec81dd03b62afc5648065007239a40538ac100ee02dc092811081f3002456240bd8092386a048c0910163002456b409181221764034822303ae00641a680bd01620024050c0a115c502c6058838f012d02f604885d900d2088c0eb8019069a154c0048ae3014202f407ac0b101e30e4404b40bd8afa161427280090bb6175c5658af115be385c1378aee81430024573836b157d02662c4857d052a00242ed8acb15862b5c70b84f2812301ec2a980090bb616142be85d915962b8c57884f7138e385c77884e508622b7a040c6730cbe10dc00485db0b9e175c5658ad702c62c1c0e4407b959a002603d8eb300120244040807a801301ec0488f29014203e47608ebd00123b7479b8af88013024403d80f9160202840338231009e3ac42eb82bf0586054c04b839f050e0024599814f1769024603d85db0bb2024403580f11d46048c0128363012a3bea029c6ef0c91002603d800900a603e4040c3511601014e004806b0bb617640788123004a0d8c04a80f4801301ec00480991d660c8a004c07b0122175c11882c3050e0afc79480fb022a019c7588ee7024a03e45808ec102a63af4029815f001208e476e4009810201ec004811f16322e4457f80bd176200b407e81c1066e18ca0afcb33041e2cc208ac07b00122d1c1078f4a81f7)))) (q (q (q (ReplayFast.packedGroup 6 0x2e9e0498dd1174b0ac42d784849747024c15885af090a31ba5cfc017001a039a5cec0fd1a012e6e0438b9582ba0a940ab4a2798de341407e8cde8d9b289c3664b9380a2370a393c5cf0e4d2e46340825e8323172c0c8474183421d025c7c5f508d60c425c6c47f07052e2623485f48323024c04384ed075e06423c9c7931706133c5bf8c708323021c0c8815c970b1d0439a831d0e710646635804f1ad6003400c81b50366366469f824903212e0e0278c4f1ab606dc6904b7f836a06cc6964b798eba06843c94b77836a36525bac00d0032064a5b9c4ed03252dbe027804d056a08725afc09315b7021c1d7478381ae24ca33bc0e701c6199623583288c6b005400d8021004e37dc1954445873a059a190c4a50641083e045815c82230bac1ad40058b6e0f7a001c4451d1100060ee800302220004002820e8007199476686770c6a1e0c0018070841f083c56d4b5d808e053c7994b5985f216425aac0cb01ed2d3e186803d06991b1e37b85c4826b04d407445058a0a1b1a5a6c7010db612ca5a5c539169316d41d44b438a2e0dca59ec51316792d061828b2f893212ca2b1c5630aca2cba59fc5b7056a0e0a59ec30309650f9e24f867507ce0b8a59dc4970a2612cc1b985090dc10dd623d850106e92ce6229847308752c8615682c88ef300ec03f475b989e35941998d668ea335646b484f71ae11ca639d805a833b106422f86ec80b704143a8875b16420234032800f003e069c59c819d03421dfc27387790322060c61f8c9d013633cc0338d1500d634f43bf87290eb6023402d826b1a720b0c0a385f70a720e146a24b398ea201ac032800f00d2007c6ac8ca11ad207740ef8d5b1a42156c0c884c71ad62cde1b28d64966b16ac24d8e0e886716d42194b2780d6019c2348362963f2c7c64d8365192d2c7e1b5836d1a191d5e032801d001e019c3a484690ead1e6e1808b188ee3096c2c8476d959a1232350c5190d4111362268529078d1d66032801d001e019c3abc0e702891d4e23f83e08e9b01ac034874c8e9f097c2e6870b0b851d36289850f0eae19d43ac474b80ca003c034801f032608223a3c4b50e8b13d4342473b854601940348249163d1cce12980d504bd1cb6129825e870b0e143c44105853a2c84046801f034e04143ad806b054a0b5401982df0b260194033872d08d61d242fa814501a2142c129825f0b9a1dc42ea845709991cb6032801d001e01a400f806701ce05142f7845108d2081c0c6872d0f361cec3a980d7030232d465d826b19811cb612987330eda1ddc06b825f16521cb239bc34f08751cb620883b5079104165908737020a1cb406a87328e5b1d1439687490e9a023c3a3874b08fe1d3c02b80eb08e230ca3a4c06b00ce119c59347378e6e0416082875a8e6f1d2406a80db0e6d1d2639680d70e91041600e800f01c6023400f81a70e66094c12f86870cb20b5408280570ed504160828c1704d63042599c5ad1cc12cc61d983ff07912cbe1e48b2b84be2ca62e686bc964f0ee41a94b23801e007c0c64b21803a03da58fc521040d2c7623d84f509652c6e007801f03251a8603580690d41188e2d082750b86188c385443d88e610f258cc7a9078d2c5e299855c962b1b6c243856709692c46115817103512c3e1128b088c4b174428885270c492c360bb81790b212c260b481a8960f18f41538ec2960702b416f824e960302a40f68efc95ff36e419e8dcc95fb336c19e8cd695f70e741404af9844607a4579c16b039d2bc611382d705751c7e38f86fe8973126425c4aef86d60d946484aed86060d3c6ee4ae79d5a37e2571c29905612b6e0ee8ada95bf00f40734adb80e23d343c14ad7828e02e40884ad5844e0aea568c227049d2b3629584c8959701a411680969593011c7624661828e044433080ee958b0104561c4c703252b0606380f68f7b0e543de4abf845a0aea0fdc1fb01523bf2550ce570d3129ee09e85f4944f37fc2ff49eb892e12d2499c3b307f20f22074c0c102350396074801101c91fde1dc832887cf08bc1f347bd85e2059a3ddc5db0be91eae28f85f4862f164c15385210be90c3e1878015062d1ea629484c88f4711cc229848c8f17119c1dc837e8f030ee4192476f82fa0972390c4750806123238ec253055a09d238dc7030b811c662b8825e8e2f127c17147158d6e11d4389c6cf09151c3e2cd85c28e1b08b415f47058946128401446fd87720d4237dc2431db51be62a080968def3d2416446f5899a157c2e146f384921572378c2ab0ddf14cc1ef46ed9d5a170a374c065014e025a373c01103191b9601d8ec28dbf00f40c940f1815e03c236ec4a505c51b563698da7067e3682369c3330672368a08ec44502391b2e0a6826b01d91b2601d8efc8a9f0b5c0ae44ad8a9e17d20e0c4ad038112be25785908d8311ac2fa46bb8b6e0ea217ac2f505e6164235ac06104323ada16ec2dd0be91ace1c781668d6314fc1d446af844e02b416b824e8d5b008c07146ab85b217d2354c5590be91a9e2a283a88ceb146433a46a38a321a8629983228d3b013404b469b84363bb234ac095075d00de01b8ec28d1f0a9c290820881eb089c07a42e585ca0c7a346c535012d1a261cd81668cf30e6c1404675893e0d9a339c2e90ce30e6c71941c58056026c0e244df871e38ca005c4df001519b609f81410ccd) (ReplayFast.packedGroup 6 0x1e840048051009e0eac6668b8117bd0eae18a87a1001201445eb8cd307561b525ebc1b50f43043c0288bd718ce31b41f4833118ca013c627805118ce006c006855106261e846384bd797ae005c049801b16e6199c5b58f1100652f5e0878051009a306c6068c1f07de0cc460c804f1822014460d801b001a15441898c210f43139c3d04315862a156c3d6c0510f5a2f5c674834119cd2f5e19c833719d91eb602887ad18350c5600b83148f43133c3d04add80a22f5c56e833917e70cdc6e64add9b821aa61a08dbe862b0144354831515ba156c5b7833706660ce46f04b6f97c60cf45ea46a996de1aa25f8c515030e098c5f7c74509752fb618a8bda97cb08dc0da8bbe97bf005c333471f8e3e3ce21d5c3ab002f005c006813b01c52f5e0288c6718da0cd46354add80a22ba456e833115b12ebe77f872c862b006c00685970b2a0c525cfcfb900f52dce00b800d0b2e039a5b7c09300362dac041475d990a0db460446d387b62e7a087cb6f021d0fc60d98d3e821f2ebc3ae810f066e0ce45ef86d2821f2ebc08781910f66024c0268be5191a30c43a18bd70f5e1e7c24283f116e616fc028804f0e021b6c3d5853909c92f5e18e879e8e87024c0438c7b065e1d0a369c333066e013c6f08d790ab606d43694baf96de01445d78be519012ebe5eb8093010e01445f28dd9067a2eba5ebc10f03221ecc5eb875c97bf013c00c8bde97d7159412f4be5821e06445f287b297af2f5c5f2c4070f3d2f5e0498087075e006c006831107b62ee4028801919022f745e9c1b316e92ee6028804f1afa2ee46bd4b759a9e0d046a6475d80a2013c00d800d16ea333460d8bd319ce2f5c3ae4be1809e333400d800d17af0c4c26381b319852f4e5ba80511836013c666855b036a334a5bacbd316be0ccc19b8b7497a7064439e8429183d2f2e2df844b0dfd1ec61f687388f5b307c19a8c1c8f570bf424a84bd094a1eb43d8850d09651d0e1d78c888c07126428684b4821f1eac1d38191021e124436887030c06042c6fd87428f73005c006866701c60a9415047ab96de0e9c5e583390f561ee25e7c17d04c52e0e02781b31b011ee65e5833906662e0c1d38191009e00645e987b9179e2f5c5efcbd117bb131c36f4bd79bc215446f24bd3809e006427386df17a32f440d981b71b02156c6b04bd19a4a354c0da855b1a6d2f3e19c8093010e013c26783af1b012f2e0c8810f074e01440278de71afa156c0da8da6975f0ebc6f34bad8d02098a5c1c3a70126021c0288b83075e339a5c1c3a706662d7c5bacce517062eb45ba8cc4975b013c0d98cce9707013c66784c7036633123d5c5c508ba39223cecdbf0ef70ccc6db464180360034320472f96fe2e0a1f9c4c716e90eae00d800d04da0c4a1d2c5710aca0fca136c5950f55087e2cd85fe821f106420087a480870cbc19b833500862dbc63d40438322010c210801b001a010c18a84c709ce0cdc19a8191179631245d6804f18ae2dcc087860b175e1e743dc85c50e1214ac397410f809e315c1ef855303623182021cb93066e0cd41d283ab04da024c027804d0b2e2dbc5e58c3118ae2eb42fb847f0f16119c2fa8135186e017c0a380430a72182c639810f063a1dea021c04f18ae010c6478baf043e1e225b9c04f18ae013461885b70c0a16d43048baf16e631ca136c0930bae176c241826c979b1c045d4c68104b92e960c3851509752e4e00d800d09860c4a5b7c19108511cae3958ac88f272e8c633419183222ea239fc6b70d9e1cbe22d848c83231cbc2e5819100a2003400c84eb09da2e1439f8193030a34ea3b2c3b31ce91d7e19e8d088ebb01443ae8337067a33823aec05118360cbc60c41918e5e172c3ae8b6f0322024c242876917260cdc637475d8e5e172c0c88ba50ebe1d7419b833d00a2013467f8db301fa0f6c66c475d8ebe00243978ba50b96164c0498051009a003400c875d0f1e03ac2768cff1a0a11fc2338765054a17d4275854d0ab2064c3c94765810e055a3afc72f0b96013c627875f0eba2f343c7475f8e5e172c028875f179a13ac3b2831d18cd2f36075872f0b9601346144ba588461cba5d1c337067a36ca5b9c26b0ec91d8e2918e368e6b148c2fa472f8e5e1cd42768ba90ec61cf4027800d00322e8c0c98b73036606d416f8d3696f3035c1e647638e5e1cf40438c8d174a0574738804f18ae0134618800d00322de40c98c49036231841698c7304d606143b1472f8e7a0644027800d00322f2c5d28bad17521cbc62b84ed032631240d88c6105a6154c72e472f9ce2014402783371afa015c275872e9797014464683371bd52f1e1f68cee977f01440278c53177b348c0db8d5c9773014402783350682314a5dbc1b71abd2de62748b78976b06c40d98c6097631d1412e4baf80a2323c2678c80975b024c242419183222ea25d3c1b5020632f23a0cc2701fe304a0c8cba70322013c00680190e821cf462b84ed03262dce69282df036e35823a0c7410e7b1cf45b9879f08361e3a5b9c40508121e4239ec73d0e6a100439c47418322003400c87411912156c63081b116e631223a0cba703222d7c0da82df1b551cbe3a0872e8ebf1d7c0d084eb0f412ea6043815c974f06445d28c6f03222e9402680511ba2370c682833907da1e3a5d2c09317492e8e049804d17462e9c0808ba51a09)) (q (ReplayFast.packedGroup 6 0x2544ef4bd7804a00540734bd384a609825dfc0d704bd2ef606b8e7e977314a43704b298b6a1392392cb290e49287e1fe8413143d1c662e187010d021adc38c4b9d979a171238dc5d1160d1bae2cd871b0dd52e6e24384790e02395c5f585c094ff11dc53f47a98f520f2a57ecafd18292e4e72b8262971f19fc12e4b8581d6396a499c41112652e0e5d6870096730ed459c4b818b5e1ac23dbca1514d21edc5254b7395fe31b25afc01503252d6e1cc855c96a7091c1054b519c8e17125a3c47509192d161828e448c4318841e34b418d7a17343964b3b8dee37e2598c18b06992ca63818f38960f121c7a14add881a103c51f4adb879a2b4e59482628f1b00243c64acd82e208ac0eb4ac38b5e0e0a55cc40d081e0fe45104933881a0fe43ff47b9939e149c4ea47b78a4e398a38cc71907911ece2e8859b0dd91ec675685c48f5f11d4043421388061bb2000c21300011ad60a486b48f570c0c59d46478b3e191a2a7c0ad0a9d1e0e22d878287cf17c41f347a58a1a2d02369c2271791198605c866080bb00ac02e448f88a6123a0b9c1730da512e628684b88ec3031c7ab4611855a18423a1c45b12651c5e0558b0689b3017c2ec85db00c62d4c71e8b5100c22d1c7948b451f5e2d6c2c2857d0e850f8e28d8716809f136402741f584560f8a0e8c4fd03ea1d840e88efc8f433c0c1ae83b90f3b0bac19241d1802600540e8809506b91df604a81d28ec3022404581d1004e0d723afc22f012d1d0e26784e50ef905a60b481a68e7b035c5984739856a0012398c1830a2a27aa397c22503591cae0118011032501de05380768da709ec0d546cb82d206aa35dc0ab00f9191e1fe83b307e9033e2d4859f0b4a2ae2001c0cf000519061dc8378895312a401440878b36021a297c4db08890c565de81b506290fce15f86bb057509c6290824e809f15fc2bb85850b163a0411281a8809b0ffc202840b14b9006628984b2802f167424b8b4d0b81002600c8009002e09c419c804d066e344c0278cfb0ab606d467e4271809a013c6188c25066a0cc46178c2b0ab6309c1f981918362308a004c00900333cb400c4129865e322a049c455076a0f1a043ce010bfd01465668492808706341a6401b8b2e164c210400d87861642004c093010e0ebc00b800d066e0ce41998de1009e360400480d10126006c1f78def08fe1e2c32081b31aa5006e004800d01fa1ce2006c009001a005c07f87b0801b005c3a18ae904d2021c00d800d02ae2e6c5c98b8e8033002400c804300a203f407f8c6c80a3010c00b804d18520ce468140438012006400b804d008630a419b8b5f1739010e004801901fa010c00b8c65065e2d7c635404380360034188831307ae130c00c8009173603f4569803581f617d200cc0190012013461480b516be2b74635801706f60cbc6328043029e0fbc0288c5b0a5e19343238ad301f6021c00d800d06220c4c1e283d70986131c16e8c3f006a04a406e4051809a30a40278c4f0422029439540438032005c5af8c6b065e319456e83f7009e313c028804d18de010c0c887b304e21d8410e82ab0e3e1edc305860918e20a44267858d09ca1eba138c1910f6631bc0268c29009e313c028826b04e2318c38f85bf0f6e1c0430586090db631c426787af0f561392297c019002e2d7c635832f18ca2b741fb8009009a30a405a804f189e01443658c63075631bc02181910f661c7c3db860b0c1231c426787af09ca16343d5829109ea1d8438382710b7d006600b833700a2013c00c879d1ad606cc1f98d3e8033005c199804f0a5e00646b2452f8ab60fcc39743ab829e0fbc07740198ab606d46c940178126021c0288017075600645d183af1b7d006602883ab002e013c6b3800d003206cc5618d3a87571b4c00b852f07e60eaa076c14f01d91b4e00b800916be1b4c07e87308da70144026875f1a1d14be16f855b1eaa014400d800d177214bc18984c717a514be2978341067e375a297cdd9067a379a1d5cbe500a22efc18ac1b31a61043e2c58324802f014463380510e7a3cb464040098126021c1d780090a5e014400b8c6718ca0cbc63540179e5a0c52004c31500a2013c08780091e5a359a004c09315b61e84369833d021e14bc0288ce716de002400b83ab0be91e86369833d021e01442ac855717011b4e087852f062a01447968db2821f0cdc19980090a5e0c54087804d0da62dcc3d085cb084e0f6402b873907de1ee468647a1866e14bc049808700a20ebc3ce46d396be3392297c01b001a0c4c369852f09ce015c5c2452f862a1e842e5800d00360c441ed86d3021e013460683ef07ee1ce43d2810b0a5e1c2c2e246d38da601445f08c1a96eb04b476146d38da60c523d6c5cd04c51e865af83150f421b4c66d47a18f420c5419b86d318291e8618a80510da633623cfc79f18ce0cfc6d9479f86720cc463243eb8b3e170a18acb5f062a1eb41d5c087027a055a18ac10f009e006418a83ab0f5a1e841f5873d18c2322462b832f18f62f740d88c4887d701440268c7f190230b424483eb0f3d1e8602887a117722dd41a08b81836a36925bac051177200646f38da7067a37645ee81b116e91e8600c833306720cdc6f08bdd1706354a1d5c3ab062a1e84004833306722e045eb81b519a92f5e19c833317da00245ef4b8197da013c5ef8cd08757) (ReplayFast.packedGroup 6 0xab44984f65935e27244e98f1f133d26964d1847713493d8e2d9828c8187030c06285908e7f035c39f428d84b20a323b4c0090ed13d86234835091c7268447189b09ebf147415385950bb2154c2fa8141040d3d765ce8ab28b7716ec2c84f5588e6294c7a9ca2911c70e9c4714ee984ba17343858a489caf06845564a8985423b82524c5c11e72395a476c59d1511238e180840d1bc11c96392821e91ab01cc1034247854e01cc12382068fab23b446a84090fa101360268ee90fa92026209841f10112346468841307fa234a468c8e3080e234250fca1f1426101c52447d5900e0fec40f43ff91d623dc1ff87d49e9b115c23c4e7f830e39fa7a5cd2b1aa213dc6ab4d279a4e351427b8d3c9e9311ac1bf4f4585560b82349c0b70d252ec620189508c470aac31144a9976212d2253c4a7095123be23b88ee9e87015c61f4f418806107440b4bcb8b422f2a6afc54102a6025a52fcd5f14bd3cfe561850508fd2efe1298bbe94ab116c2298a549e7b141c3704e07830208ec70341e38476078a67ec0fd19f91b36366848c814311cc0504f3788e611d440b4ce7830a339a54cc5d50ba62a6279ac22f1cb93cce1318f318d021952282ce5d073e2b0a27dc50509f518761d3861c9e4f0d3c1b94f258fa603ac47849138a1e244a6efc301196737846ef836b1965113624d844c94173c9450584050ff9286e7938a1b07fe2002797c095045e1d4a795ccef0999368e1cb8f028dd7368c3754f2787f6105440c4f258802106c4044715881a1c547224f1f86020e9c2068e6b9cd6024a78ec5711d413c6e0c0823b1a693c5e779803b02893a360208e8d06213b6676c83529e27008c01383c29e2317442e98aba9e1b0e5c1ae4f0b86023912784ceab0f65357620b8d5c9e0b11bc1c14a4f88c2293a280c3b5069e103418083a7078e0dcc28086b89df716847914ef98a2e143c45b4ef58a2e143c4744ef38c860512778c013004e0c42527c45d08ae293a763c45d14193a4e2e98e928deb1bd42e68ec704b93aae2878eaa887b0ed421e490b8a1e145c48546218ae215943104eef8b4216744a54ee9882210545184ee794be107440a4ee584a616841394ee384760b1a6f6ca95076a2972676ca3115662abc5408aad063a149c6f647b78842297453787b714d92ae66768ab90ffe0136409804d149533b67728ced1dc53b965228a5d080e2832771ca3107f62a02770cf570439010e01380150942010a76fc397073233a276dc42906513b661cb84849daf1f5420288f69dab0e7c23f47ff883a100c20c87fe9d9b02140ae4ecb9d96102c20f8a1a9d97200420388189d930514053815c92cb17542e989648deb1c2c37a4ec78ad615943764ec5812a11fa5a1c2eb06b90a4e1498b429d83143c28b891c9d730e9c5a14eb7880610645114eaf8a1e145c48d4eab8a2e2402752c25104b93a8e28f865a9d43060412e4e9f88ee087a6d1cf390e361bfc6ff842f885e368a74ec45712bd3a6e0be8f009d3305b40c64e938ba217545514e8b830233626d0c5d51b411cfe1fc873e9d0f11d473e4e7f9e72382670487010ade2ea25d8c5651761378e6f18de90666322a73bc0d107ee39ce5c185c49cdf1d144f54e69830e23fa5fcc47317f1398e22b845d15293986054855c914311dc2398a809133226454a845911412266229845f1131396e02b810a952f117422b8a9693ff117422b89fe9caf16742cf8a889c9b119c1dc83290f1639261758e3f807e0c4a375c6eb199d334e28f8cd29c77126c6864e2991ae101c4774d158a1a3452711c46508ba228270fc45d08ca227270dc45d1551385e23383b9008200f41924cc58a3e3312707c51f1e060d841c683990de633126d2c50d1b49383629086f29c1739dc2e04e0388ba1c6a700c515090d37ce0d384e49be3035c1e44ddd8b9a37c26d3c40d060a0f1a34cc5fb0d31369624c81850969368e29385a30bfd36861da8b189797094c5e54a7d88ee29f26c9cb5b1e05357e22a845b152d357606b85629a47144c2434d158a222332689cbb113d52cae59583cc9a1f11d42ff4d0d863a101c2e187070a061342684c2530b56112a682c74504c533be2e78f5899db0ff42098a1a8f83035c3e04bcd979a37e2674c5af0751339e1298ce70d0a0972673c49909ea12d2669ccc519a533861d185250ab901fe01c807e99b3094c12e4b5985ee2d6266bc1870ba21eb63d684cc99a733341ae4b078ba6143c5834cc5804e00546624ccd812a022c6664ccf8936149c27d42618b9a0982489c5130a2e244a666c24f16b5079633d81e4998b0be4175804299830c441a64cb5881e327606d85629937094c3b74c978e8a098200cc30900311c6620785638ac61c62648c50f0f6132162ce85c098c3036c2b18c08986f17f41634b5b871a2d6a619c18513d530be2e8859b0a263c8a3d5c3a70f5530b61c6835c87971a1c2e68529099a15a41e54c2b8b6e0e0a39fc4750e7e1d0a610c4750ed930762e9850f090d306e00487909833061460bc5d309321434606ce2d09692f361298bcc98132e0c2e14bfd80d637dc194837f05d6037c014479d80d600a4071879c97f72fec516841f10592fee20c841d10052fe623a8a7297db0a8c32d4beb8182038a5f2c0090f311e5e004879697c30ab459d479580121e52109c59f04252f7e011802503ae))) (q (q (ReplayFast.packedGroup 6 0x8623bec90b0e3508662158a6f043214942a88c1b0b4e1edc0c08d51193e0dac6a945a7810e11cc755871a84330b142ae83a31c260ebc3be8e930e3e306c2d382191d5e0142529ca53132e104c4d34a53881e297a349c36109421896175834c87ff2f947738de51b1e0ffc349862514a52f96537871f98361c7c5f24ced99da0f8a6f2c90b0e36274a6c7c40f1dea1c6a537ce9314873b043d88a6f14862aca38fc71f1b1b11cc7844ced8a3e127c7da8c378026009c6604c1b9632274a5f2c69313912e7e28f8e0f198a127c5b58cc106b6004c04a81ce96d7127c28f83e506ce14d455dccc506b52abe124820a94872aec521850115491a4e2398f64887b2abc5b58f4a83e708b40eb404d9dce3e9c0f9804c84333a4c58c8f390e021b142cd82190dda3bd475585630d2610f23dbc90311d63e943db4b6b8302243259ccfa9117e11cc3924b1992161eca556c5d91d4e2e7a52acab904d1010e021814114a92a561d78e0c94ab0a9428f85950bea17642ed80fb1c1e0b540194a4185ee0d6a50fcf57052126962358eda828737dc76d40438b2a3dec021851f028610a423583291317161c2fa48e387723b6a45ec5531d0a17d45ad8b6a8287010c2358f7b028610a419647bb914229e423a8a948f6f3c7c46f479598da366c0da8d6c8bff3e042ff46439ef22c6209bc2190d2501b611881a8808701b4321804280eb157411a854a80873dec3ca80750086147c2ca834d0b1611a409b812d06f104de23485db1e1a04dc1a9479580da3dec28f849f069a190e01c86428f1b3ce438585cf1eb2230423a88bc8e3b108447145a79b1e17f46c643198b4e1c7203ac07500720c6403684e70a3e18f477e844d81523eda03ac31900ea293c22640759ef6139c036804306321e3403a851f1ef6010c18c834d028216142ca87950aba04fc333479586c204fc7424075846e02a42a9824f157202540b384210f2a33b403a84731f191e5679c87b90e1626942e78c371bda37923c6c31900da0e867738a551d263b043d889e88633010c0368f7b0a3e127c1a6803905e23bf4045835a85e3127c28f83e306ce05ac7da404380da3dec28f804283e7287c288871a80eb293c7b2406d957201b424f84a305e201d403281f3023200a45f287950f1a1e5c60d850f08b61eca0f9c06d097e0bc4036849f06c2128c03982a709ce019428f81f30406090c2ad8553055e12041d08f7083e701cc15381ed03ae08bc7c1411988d20462036cab90a3e3dec1a681f31ebe06241788075054e139c0328595063201b21bacdb11ba217f46e943198bb611a4333842111c60dd43cb802902330f0408c83190c433c341a943758f7211bc18c83c106871da4014406d82fa293c03683431dd2293c03683430f7226943108b9c8687293c1ba8b3914810c662348f6106f20d7408c8e3085e32ae428f84a11ef60d340f98f5f02fa139c03687b705e20bcc4c58319149e2ab41a147b78b2a147c7bd84e709420d340be81f31ebe050415387bb149e1edc556caad149e2ce43dc89a50c4337b43104aad9dd229065278a41154a29bc559850115751ede527806d0f6e0ec455647b780da0bec7818399071a1eda774cfc11ec937b61808f74967315947498f870dd92ab61ba8b9d04ba19fc3438dff0a523e042ff8f79078e26923dbc7bd0696108455c8a4f06ea3ba43db8ced04ba19fc3618b391ea5262e33c8f608687293c1ba8343173a3de2226c97f12fa26144c1850113150d0e7498343173a2abc5568a5d1bda168c2264343973a09747d0868509f20e9c1a143759eba3ddc5ce83749f87147c2ca8e8507c53e8650a8a3f1f4228a27b3cf6713193f064e984751379381e28b81e698b706047a14b7f98b630fc5bf8d20941328247038aa48fff1ffc7654add87723d8251dc181037118962068add0c4a28ea52fc4191321295652a8a5e9f7f0a447dec0cb0b213ee604482be9f6f3e3c2ae4fb586ce14dc0e74137826e17d27d9c70709f23eb645c88c5118227b445e4f9f84ae3e7a742ce850be93eae01d863c9f53231429388c69f1f0224045854a9ef73e3c7bd4fa791a201327d2c90d08e6240a7d1c72511913dee05386c8920b243c482847111f1316e7bd8c5a9ebf3d7c1f24fa18a1e36827cfc25900513e6e1c883ae9f3308cc0d44e859d0a00ca520ca1714662904521845b0a1e1bd22ffc5ff0b4627821bacabb14863c441ba413388d60ee41a981330f153e5622e8f93874e124a7c7c07302b93e3623a8a789f1735b46a08f89836631b27c1c2030aba1a540eb47b99e72021c384852b0f7211747c1848a9f0f143c4f34f85875e15723dcc7b913a13e0e2e8859b0dda0e9c287899c9f03279429389e086eb143c1d383749eff1714384852b08ba122c7bec3a71341140628785009ef706dc0d88c4e9ee31da404b4cb389da176428e8595054e1b046594f6f88d637dc01480df06fd377e6578dc906d63732659cf5f09fe0a9c2ca851d0bb215442a985f50856050410584c711c62ae42928cb31ef2021c7ba8ddf13493b9e7b88f6f1dcd3dde5ce8f7691c7238c4ea4f79935e0c044cf4f7794860c045374f75932a3dce23b89929ee3290c537840d15653dbe2098f6d881e28ca79bcf37104611dc40c4a0b9266282a415c82b08e2208262dcd5b16fe316a7b4c25b05d9039e01f80e69ecf) (ReplayFast.packedGroup 6 0x14942a887ff0e3d04f63ff80bd9192272422b813c80f7048c03d81c2810f139c04380bd13d23b0409887b108ba2752098c5d313cd02f605e851f093e169c098834c8b4f021c05e82fd0dd627a42d389d50bf20d2c56e846f1efd17e62e287010bf2145c22e8f7d06e5169e48f890f123223842e2870709f2169a375c009010e0bf45b58a97037e1c443758a09123d1bae2e287030eda1baa388c5d513951bae38384f9121e246447085a793da23e2043c4e7010d0e8622e84571381078e29883e4810f021c2e8800903c60a4e4648eaf131a274c22e8f2a827b17444f289c9069e04f20f1c1e3010e02f413f88e30b4d078e04385d1017a0bf40f188c91d5e1bac4cf89d3074e0a4c22e834b090e0e8456e46eb8ba227944e989c9069e0a4a0f1c0bd010e078c2d38add08de1ee22d3c5a70f1a242c4e889c10dd6273a0f1c009010e147c6668b42810f127c05e827f0a3e1c4c0438009131a1c441f182f10aa615444e981e311911c7e4c689d303c63e947d1471185fa0d2c464864393a61744149c99f074e145c22e829283c7267c1d38f1a810f021c28f849f069a02f4098c27f0e21021e13f80bd0c861c7c04381e30ce9021e004827f017a190c38f830d0efa04c41dc849f0a3e078c1f28525010e11bc097837883c706fc0c081e28f1f17f469c41e38e1e1c042f1851703c51e3628b8e02826304c42ff477d84fe13fa38fc2fd001209fc05e86430e1e1c0438185d10e3e0d2c1f18525010e11bc56e89ff0edb145c23c471f8bf226144be845d1d71190e24f851f0c861c4e1a6871191c604de5b58af9026d190e17e8fb30e1d17fe28f80bb087913fe2ec826c874311bc389413d93ca144438884f3199e278205ec0bd13d213fc05e83a11e223abc38f84e7027a17fc1d88643135d17fe7888eaf0e3e121c3918f6108de17fa38fc46108ba297238ec51f186d13fe1d0800919a5120e058855c8743120c24f80090086147c1d08e8d173e13fc2a8842105422c62312c45d00a10e8624184e7093e002428f8ced0c4a004c5cf83a08de701ac3db46258a3e1894660467d8c02361465381df1a6d180630081db03c2328a300cc9f03ba34aa2d3cb39118108665e883488393048c0198aad039102f600485c5017a263c0c688ca817b086405e813d09ce09fc2d387b908de0d8e09783628b4f1654004821904fe02f409e85db0cce010c21582a11bbd086605e8219049f147c5ad84d8831b33bc38540bd817a009c00a8cc5031a33b205ec27f0012147c2ca80bd07c622f41f38cec817b127c10c851f049e02f42d38e8d09fe154438e45a78012139c24f851f1982004c1d0c3a11f320a845bf40bd849e002424f82190a3e169c05e84ff0a4a021c3c6867c89ff0e840b583e4817b166c2e286ff1bfe139c24f851f069a33047218013007e0e847cc852509fe1804155812f084204941508f570179169e004849f04fe147c2ca88bd07ca169c0b58f0f039d19f64c284751301169e273851f0012171438585cf069a0bf42d38f591f65169e384852b12fa26144bf84611f25093e10c851f16b50236042808d049d08660048483043202c426c803304fe147c2ca813d0bea04bc242836289b333141ae40b1812a02c209eca4f0279124e111822907c9120e24f851f14f233b4662855319820f9400983898446073a13fc46b157209fc235846908a204f6273813c84ff11ac234800904fe04dc1c443a18aba0f941d78089039d04f61d0871f09061ee42fe813c89073abc4d78f791b4227221c4cb9f157633b213fca79017508667dc8ad082633d1c5b540f38a2e1eca05dc49f0a3e0d342a983e307ca0bac111835b0163022c1274009854a0b14021851f0b2a002423585f50bb2176c09881d904922abc75e8207031200cc79481d71f5e2f7c1a58e3d16b63bac10680f31d12048c058827f09060e2426c8f19017619f2098c5950a3e0a9423585f50bb617640e181310432048c03d803316b633144ef407b9d523b740ee807a84333acc0198f9d04ce131c1b8823c8263176c2ec81c90d2600cc16b8aad02450026152851f0b2a00242fa842b14a901360b581d48013086415280430a3e054c02682490312081c098800903ad04c604a822f1529002628f82490e76072c5cf83af012e1bcc3cb80090a4a2ae43c787990f5e1e42026c21908d2114409884c70a3e04dc0268e93085629bc2498eaf13a61db402883a31ea9124e38787090a56124c292813d8b4e1df209bc2f1173e2aea098c219026204f409282df05ae2ae416286e715f210ac59682651a3e361c66e81371b612cb659680f7017b31b468f8d6d1b0e33746d88d0301fa02f25cfc51f0a6a2d6c1f14b19995e37341b88db89517022404a8f8494f32be452fc51f093e154c1f246e780461b9a521ca79069e2a2a122cd7f190e06d46d44219854a010c28f8595155e08642fa85d9085609a40e181c91f4e07840ef812300f609140e947b785d600a2249c55d0746124c58c443d85d60ffe5ad835a8433054c23484510a3e010c1528aaf024a2e7c676804d0a3e2abc5cf8ced1d26290c28f8aaf173e33b410c84e7087a154c7a283fe887b2e7c676842b09ce3a4c1ff82ab05c209140e9843d14be3abc3db81811aae17f43b64a5f8e1e1c242958d8d091910f648587b30879086628f82df053a09945cf8ced009a)) (q (ReplayFast.packedGroup 6 0x41e06a81071e621cb273dc2f5055d1b3623986cc91fb145c28988fc9cdb145c4814e3186ce0e640884e138f762aca3a2c1850e8a098a346c5d91cd914de29b868c8e8b1d1425b4cb9804a0054071409780d60e5c04b4c298be20b820e2c1c51c2632e40818c289c27040407f8c149c133e641f24e0384920b82647cc8d191e17f46394dfd9aae0cf464041e58a2e01bc23281e48d071a0c7454ded87fa37826f2c42906fd37861d9830908c20f1a52ac25314aa1c046fe4ddf8a422ce26d4c235012d368655c8cdc89b7136c57d4d8f9d0206a26c6c49f0699111e1cb8446817b096406580bc9b0b2c340eb469d815a1a726bfc0c91f792a867718aa11d41026604b821301321ac26abcd5718f60cdc6f04d57865e0ccc6444c958ba632526a8c417083a295a681c987055a24aa675c989055a24b2672cf6713d12bd66fc89748f9b2db45b3837115e91efe3df80d501ae210a3dfc7cd01b61efa64ac5d5138d2bbe5778ce49927324c675836d1929324e1b883651925057e2ca815e986f02d43754bf5986e2fd25f1cbe317b30ccc5ec4cef8492092c0ae4c5987fa28725ecc30f17b12c1618f842717b518ee1878b04863f00ec31d4007800e0c7a066c0cd0235300e1568922980317444d047a788822a8a393c5d30f091a3e1d983fd079101a622b845d0f4d019603280690d1d1846393861089f70d3c28784fb08750c86035806906412ffe3408cd883b7300462c8bff03b6300a62cc1dd03be30f2600cc011876078462c4b83830a2e0c79c4ced804e009412d4ce78a42196a666c46b054a09b2659c5d30a1e11942434caf8a1a339a653c5e116d5270665389c108be218a653c45908a62192651c45d08ca219264bc06900d619d2598c523061a2cc2027cb11009e0f92643c45f090d30de19b8be697532ea42b784b6888f111c23f44a98a2612a260dc5a11dfe3362604c1850302241a5f2c56f04b9243e0c085950b2e061447241a38346243a5cfc515173d2f7e24b8b1c8063028c018463b8b2a165c31d4bc981ae2202415cf37105620ca5d3c07304151b062cb82a70d812e961488fbf1ead2e7e0c384a8850b16442728e8105092e4662383391a991976009865c850b08c414281a696d706142544209873e08225a9c39f072e1b720e4c5e90bca080c0e44b438b36145473f4b398b2e176c23385f481eb33a407a8e5c843f11cc10f4b358b3e11c47254b2f8bde17cc10349df88d6277a596c18511852c3e01f83288e6f0edc39b41e3894a078a062c0c1018a0de257cc46b06492b7629886dc95a308bc0eb438f871e0a02393c727164122d60c2818111692aee015807081df02e407746df82da1b7a558cb0d039d2ab6203859f0b7e39e47504aa3872e0442090c42d02412a5e5868430951b0c4c01280e294f739341a94a7980560162537c01114dd130628586ec832b13040ca4a6f804a0c4a52ec027004a3da247ccc971749227e6b3826b1b5d08ae42b81a1113d05c60b8822b034d065e28d88f8829b14840cb400b84ee0534023800a846708cc0d64a5581ae2e42254ca550ac212a252ace090b81282606d84630ac527fe20e8c08832b01040ca42738b160de41a982f91e1905361398277029a03ba465c5db1195279e1cb835a93bf37dc19449d196b614d4171498f88ca1ec248cce810355243e1c082e7063d05e60e981cf02f20b8a47cc49f07c923b629983e48c83119c32048e383421352465c4690cb522f62908e368fef0aac78247b98b7a10a238cc45b0e311ede22e84868f5f036c396479988d6393a3cbc4191e7639ea3c8c45b081e187a3c6c46307991df66b383ef1add1c7e62784cf18cd1c7629983e2821f043c1a641e38a32078a136c5d704d91c562868b2e8e27174438841318ba204c237cc4670fed1bde2e98b34870b018c1c246eb808e3b4a321c2a514f517fe0d98ba680630cf401880588a9316bc1d48235158513fe2da854907bd0d562308f0a852700fc188427f815e3b42114c6f70b81084e29f86f8841308a45e441f5856e025a0e2ccdd18da03f468141c380e62d4a0a1c3e503ea139209bc45b0e2902765468ab108e22a8a000c09d0001021e2308ec680870e341d7403588ba084a004c769010e010c15381370386062400480351d9a062c235814282c70d840194137810e0a9c01a804308d60c2c28f8595098e082c2fa84ff0bb60d84041403589ce00241508087054e147c2ca803500120a8404382a703b2010c28f812508d207140c4813704fe07a458782090856154c55c81628413083c781413788d2071428f849f1ebe082409b8cb306aa2be410bc6190ab90716153851f0386083c088829282c7361c6e48d6d195e31b46e9821702c613dc0e245f99ac606cc63145a79e0600ca149c137027a0a0e251871c84ff081c0eb8089012a08bc7c2420988d2147c7af813715f20ffa0e1c51f0412082c1a682430946127c0eb40cf819e23b209ec2090416090c0eb413799660f8a043c4e7010d02f61418590817714dc249855c810f021c05d89e91d6e275205dc08707ee09fc05d80bd0fee2ae205ec5d1001202f40e18292817b02ec04383f7017a1e2c09d808700120bf413f8fc303860d2c3218ed7121902f655c80868177021c05d813d0a3e127c09b834c8177002404380bb017a070e3ff8086817704dc05d85ff07c6) (ReplayFast.packedGroup 6 0x3aca04bc769012d14de3b485369d9f1da47674da98ed236a204cc76901311c163b4870481eb1da407a49df8ed2277a0fac76903e909fe3b4827e84271da410946f38ed21bca79ec7691edd3c863b48f9e9abf1da46af4aaf8ed22aba3cec7690f3939563b48f2095971da456546d38ed21b4a37dc7690df51ba63b486e881e31da40784df78ed239526aec7691bed2b4e2308d5c8e7b2b4c39e4e6188e20faa35dc6bb1cc201f279bc26f09c939f63b482a508d21a8434685751c061bbc0a981f49be714cc08f83a90afe16dc55f88ec9bc326644c884611aff144c684c5df1da12e3e0c2849704a634245c74b2983ae2b4411683de828712940a1476b84de050a353c22d0bae05e43538a968bdb1a8c3b588ec82bf1da45a584330a7216d42eb8519094a2b740f18b531c321a9c1ad8acb1652050c14280150496057c2f68fb10ab9300628c84a515ba2d4c70c835b004e37ca451c76902a6228a052c0a51d691a9e2c08a4107821a9a51bca15061228da164c2c91cfa0aac237811e9443127c47641c18ed20702403c019177237823b5c4ab13cd1b5e4038a208cf714cc28c82168bbf1da42ea89951802177c4be85d3133a35fc4cf85af0cf61dac29985190dde33a415b81f5049a03c42ae45df8dae26444cb8c011afe267c2d785df0ad61f9406b84111dfe097a775c51d0be91b5e3f286d7132e30046bf899f0b5e177c34b840513251b5e2ea89950ad61a0412f80d10f160fdc4cb8d7f133e174c4ce8c010dae11bc77546d7980235fc4cf85af0ba626742ef848d0dae173c37882c89aff17544ca856b0abe16f46bf89910fca265c20e874f01a23cc6214878a9aff177c6ae87e49693150c5a44c779afe3d5a602cc771809374e6e08d6d099e374a62fc5590d55311e62a8c470362317a664c51d07c932f620b8c9c9827332460981b319791e06233878099fb33f466a41918322309267bc1b319ed1b0629186c09e5f143c7914f2b8baa3d326c5c40307d51bde28886f697bf144c5ef40e787b6039a685cd0b1a7534462d882b09a17133c6a24c99836e315a451c1f51d6515ee116857a8f5334b42e58d3687970f2c12f856b0ae21ea2443c46b065911de449888708ee228a221c3a905850f06221839714810efe2ed859100530f041df8028963f2c7c6858c9906e23442227c06100c6362a130c18504c2113a78fc3f307c13c6e2e889e89e3310a47264a7d94fa2aa2511c47308e2288a788cf5705293c2e232846110e108261ef82090705201e3ff8a31080a201a510c7ff103e288420d8a809e13144c28b89148f4332e43d0486b854e21aa1ffc5f103c62b740f583fe82ab022c0aa4b3d892e2cf2782ceab09c93bfe34086969dd714cc6744e5b8836396a740c5130f89394628984b49807300c4d047f7870614ac2378e7c8bf7144c2fd46978d9e1a5c16487f70919376606a87ec9a07218406a87e497930e641ad486d8a263b42409c86d01b626c23e4c7c901aa2f223e4c81301b61f22148c58d052116260668e51023509ce2f985f1069a363413945839a0627722bdc5830af616242c78d849b4f046c1a94aa58f762a92687c45b1b4d16962d28d0e8e6f115c39b49d18a32274208cc0230231070e15281c2800305240004bed8aee3baa143c5d917d906561438e8080f73af403d416f82de065253cc09b14f10536124814c91db146447640cf8b7a033a515c52114551bf623386fc95bb146456e4dd781561b9212cc2591f7d362628c8fb49a1b148409e4cc18a3e330265ac59f1a1931862318c608233004408c4bfd856e3cba557c46b17f902ee28c80ba819f166c0674a2b85462aba280c4550a0128962318cb48f5711743d54a1985d20bcc192475f943228ac23a8a24873b0b8c1b3839d0ebd355e05386e496eb029c5ba4c7f81c6039401f86f881df051c0774abb83ba2aea63cc2a707111e2601d82eb06250b3e16785f482a305442fe878898eb31d46ab8339066a0cc463c4c759b1231d419f833b18fd31d66eb834118e936266c48dd88f271e4c6df4eeb8afe16342c28e7a894f038406f84a69dd308c40d64b51883a2d4473e45fb88f21bb42fd856116793ae675c820a9dc73cf44f64edd8a421b0276dc5390e7138b6666800887d73cec1f54e0388fa1ac25a6c52104923ae455744398872091a2b3c6ed0b7e159c5a646998e621a647ac4dfd801213ba471c5ad063a238a3cdc4610f35379e02b8c1e8e6b165439a452d892e144c7168b3c89c7138c2964d899bfa379a328ce170ca129161518e028f1b036c3c64a1b9b1232c40ee8d9c941b143428a88ce8cf711f435341e780de119433d81e694172b4410048098a2e321a203c4071011202e5058a1b141a202c2048a449da70f6c7204d0599da0bd2083c0eb020d23660688ed309da13ac46c88db030a34144f54291851e0a441188d8e9daf125c00c4ed38a2613b446c4eb39d660e0a6c6c51b1b193b460c284b588f6133427a85cd09692f9628a81870db61a0425acbe5096927fe2cd89fe9d8f100c1f54ec187f2378275cc18f032614847ad444f892e16a42274eb789ba08ca759c2e104120f7a63bcc7906d631da685cb1f1a153aae17a8e329d1b029c03e4e858a661ce2102c20507053a0611882ba9cff0e341ad4039807a00e40a244b388f2159c2594bed8a3a2fb26efc2a31bbd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ee613a85a10b7e1c0434085bd171e281c5998bbf13e91ede0c28cd88b070b2c06a87b704c509d62c182750f7106360c685c48f7324842e2870b0b9e3d64455458384ea160c2e987b9131e21323dcc5c50e0232cc6a847b7836e042a2c1c50f0b7a09d43db8b331ece160a3dbc2750b8a1c042e9850f16d61edc4b4429f8b42336470581b11dc909d64fd827481bf038406f870484eb09d42de84e70a3e0a7c3dc8d411f1235b45f0c72f035a08cc5454b33854e2956235826c93f705f460d49f3854e09b218cc1b51b2109d64f982750b4216fc380868110ce1ccc3f7427584ea27cc2d085d30a1e3dd4376427593e609d42d085bf0dfe1a2c380868104a627ec75088f10fa63c94599831904ee0aac48b81a1086624424fdcb350ba632445f08e1a84eb16842df87010d0209d44f98a550ff527ce2d08f048b07174c3d842758b4216fc38086db0d0209d46d28f6884eb16842df86ff0d163c144fd87fb13e603ac1298b350b0609d2782c5bf0e021b6c6d249f393e627ea754c45d14b52956399886e94a33cac5284a178a0a285a4f9ca5513e538c62888c86966b175c76e4abb8a2e231a179c2f3065103e62de80f8952f026c55d4a3988062cd208cc025023125ee2828a3892db38c41f246cd88a61b3227dc45709f525667548a9687d725644b683eb12f521a606a886881270c041aa809314e52d362c08f04961f2c3c1ae80e916993e1664a8a4f0f610a4e2c882ed07aa0a4a7c1c0690f613e06229845f11293dfe4e6845313853df61c8839308853dee2cf85a112a92fe641c87df055a1fea53ecbf914f93de62d0859d12e13dde66c892a99d7270c23889b6995b0a8c2908cad0299278e67589e29eeb11844d44f7388c23dca7afc59d1ebd3dce232887c9edf25ac207894a9aa3143c42e4cab9aa232aa7b6c9d9136e1cdc4e14e4f8a3e16547274f699d1623327b3c45d08c2251a7b2c29d05c134562328f6482a30e2c0a84a0d941a34545034f6588ba215a7b0c46108ca21427afc59f0b42255a595ccad0405118e23180db165509b613680089ebb029c1034f11961e1e2a785c5170a1e237243dc46510f53bfe05582069dcf11744e645698ad20f1a3a7c1811799105e2d0825301ae105c3a74e9b883e104c4064e618ba6231a704c2a70e6902a62228689075100de05480369c03065c33a854506b537e62db8f109bc30ae42a0800494b311742308a58859b0b342fa407b80f600ca6d3cb111c1132be28b8840995b195c10343eb88ea0faa655c82d081e203262cc5130f6d300e5418aa70e86298253eca7d15212d363208397161d05e60bc8322961f0ee42338a7f9b4e03041a94a7b85462d3251ac5970bb60ee42c8407b810601ea348ca7f0d21287628785131469283e587837e93e3244c243493d8b36114c2398e4a8ca30ee4328439f967e0e7c39c46a788a61a9a0f3c51703cd19462cb85db0ca121862e885d3156d1e462e989d88dbb3c842c8463384a63a6a308c0f9133d102e74a815681f303e430886330f221b7420587e48dbb1c3c384852b0e02177c4cc899710e6380445c8ddf0f462652319c92301f2283a308c0f9127a248c50789230a0a1b744f883f712fa2664308863308de3d4c4304a0f8a0a28e443d85a10bbe144c2328f22927b03e449e8a1d141e144c785871a941f316450746338bbe144c3194a1d927a14147b68a16927b248c28286dd127a27c65f0897c927b2cec4f840f9943a1e44152893d08d6165c3468999133a1264286859b01f11e4653d8c030b42265c4c8879108ea264a601c50514723b9c5c7c185179929ee28289430b3624ec49b879108ea24e2516cf730ebd2876491893d12fa1f9420587e51bf21bfc345899301d60c6249ec505134121d622e89968dbb300c4be454d9e6e1b72282c5d71bc2165c65585af195a21d47428297056a2cfc39c8505086615342a98799022e11fc1dc858906a61e863d08f0c90eb37846558cad0b5e24f443a87291c0637dc1dc8a2d143a063c2cb85d714f613ac48c8b7e94f716bc2eb84670772165c27585cb0b1229ea43ac93d195621d42758b8e945b28746558cad031e37842d785970bae14cc28c86ef0ed633a415b81ad0bda119c59c82cf059a2dfa50ecde1195632b449e84eb1bbe2e3c43a493d9bc2165c2358cad054a1a34657899890eb24f44018875145a041c50e4cad995632b44cc84eb12fa22e434c899a8bdb14cc28c85ed0ddd32b62eb8de1195616bc76e8cad133132be4918caf133932b64be8873132e340c3f28993030a101477f8262971f248c2ef8993132a266c1db8b8e9957267c654c9990a262dac4cc476b8a3214cc2da84a50ed62b7263fc15f09dd1e662cb87988d4f100c730440b8816264a2f6c6a70bd9041e2028106980f1ba410040c5818a31fa430c86108b22652439c46510e5301676282ba90e71174439400380063d72104c2d704110db61b68c0506d60d946544c059b6a0dc4655475d980a1d741b28371180d0db66568dc706da36da257ca5d04b612ba0a2ce8902893b561c18ed507bd3d7637e8e889eab10a44434b3588a62cd2714ce290806234a7a9ce4d0df93b263b08ec89e9b33b47554f058b16163c78247c181b61f027a2c47d07c11da62cf8f22877f1da41df40298ed200a2104c76904110e763b4839c894f1da42534eb38ed2) (ReplayFast.packedGroup 6 0x6842ec849f1b1a0c9c2ad817e81a7145c069417f9446207c1eb86aa8017139c005817f09ab0fdc6e2831b0abe16742d08d1517d10c6e2e087010d023a2c7508d150ad63c8a0bfc00b1ac205fc460845d0b8a1c2429583a71cca11bc2e2870709f2002c0bf86f50f622edc730417f8016034a06cc59d0b4225aa069c5c51cf2366a005cd790a2e38a41fb84e70a3e106420f890b108e22cc3aa8909093e36342d08253175e321406880d901a61c043c58681087a3364171817f0a4a068437f868b0e0e140c26a88e30636002a10ccd8d189a08626bcc5171172171428b88c10e1214ac7ca4bb79b1a31346bc82fd069206cc5db4dc59b8a10642ef88731df622b26e2c847116611942d08baf1df603442ea878b11f5366e0c08e8b1a2a1bd26bcc49f1b1a274469c8551075e19040cb80890236008c0e7464f8936193a5fbcd4118da06dc6cd4be99df625ac20c893e95d7177c5758be9066e2fda2fcc2bd0bf135de2a98b7e98a714cc62982eb07c535862ef88730f61314e2998d7707c519d64218e8b10a115a62998d608a8f15a424345458a36363424f8ef11c86314c2a38545039e19d203ec07d1f1e1aea6b0c3e30a3634e42ae80b1022134e62a88e1107c52d462398b5098bb145c4614abb8a1e2aea0a1c5190285297e2028e8687130e2452f45f98bf234e2629c19707c6073c04a811097bf154463a4b2f8b2205ec6ae4b178c7e2cba351c5331af21a8a516c1a114592c361c9839107c112b62eb8df7095a3d12543c31518a606c462e454d894a15321b4ca3906d227e23eec1a10fb900e601c8ef28def0ecc37b40658a420192476c8ed0f6129a628c8b1692ef175c5868b2889ff0adc27f48ed9ac23c8a2d5c30917bd16a62d5895b0b5225da2d5c5ab0b5a2a1a0bac1ab02e205d447643578a66127c0cb83e314d20d5c04483af017529a65798283039d11667c0845894cb0b545c64a4b97fa2bca1bcce891e2d03a653f8f0d01d20de250aca4b14d20c7450a4a3794ca28da6c8c5f104e60d34033870486870aec377402980520d0a147c5b71eae0a3a6c4c5d313c935ee0488ea707bd151600a80130a8e15140e7835b06cd0036176800c8a6f167441a42fb8a6e0f92014c02905f52bbe2898aee9af311041d44d7793ce3c7a0e0c749038135862ce85a11edd17b629985ed07512c7e23089a695df145c48b41c1838228d21a7ca3f069e28a23aecaef0eba03f458f43278f7a0c9c1714cfd8a961572255c7bd19fa009c2554d518dfa20aa67dc7fd0612200a5c4c4091b81159e2af856690ef176c5c444ab895633ea0f2c5df11b6079443b43598a26354217dc35905f52996181830114c9354628b88e48e9b145c3a64cfd82ce11143de809502f133ee28c8d8905c5338e20087dc96af17544e44a9d96ae2a72552ced906f11eee3dd8e13154a11c45474cd18a3e0d3264cc201041614746c24a578602295a62ac4c709dd298e62a8a628bc71c0438385e30cde06e464c806f1c0d326646d81a11159324e3de844507c52bbe6498aef19c5303e60781b118213246235830e89bf137c27241438a62050a5f9c51f09460d32354c6a917e531f61378afb07c531360b88eb7032d207e6268c4e8daf1b5c3ff881e988b31ec60583711911284e2408c448f3f1e7c5094c5198a60cc462846759b1a1bcc33a4c5598fa315419f8d7698fb0d0419d8c5097e737045f98c6c989b359c19b8d6a825331f40948c82988b099c6e84c3b87ca0c8c03581c0976b30ec5da8c49036a34da61dcd61193234925e8cc491aa60cdc6a74bbf97a206cc19e8d4a974f2e9c0da8cfc974f334407e8cfa97470c3c63a4a6394c6315a5c7cd3b066e34fa531cd79067a3602519c2b7013128b65168c55066a314a516c339068235ea3c9c79318ad288e62b8d7d066e3602418cf5f0dd91b5636a81b50f2735e41998d7c8ebf02240ab432f988a313427b8c3a84cf28b43af8a23146508f6133823d065e08fa3bdc79314c61dec635481f9062106c200881e906320c42048a808d531aa4635833518cd1aa619c86a896670fbc6e24ad38cf22bec6744a13942636e2084c0570211298e5d1832f18c9294604a82c2942731b41998dc093f734fc63589f5836635aa49ac66b037924862ed84690e6923d618680e10f01000e1de8002908b119422b884491d30ee414f82eb06a523762cf8e3a918f10647ca8e471bf522de22e8e9c90df1184528486991d223d41aa88dc90bb118475444b38b821c0438186db0965125617e84950699213628887b08e9714843a5421985fa08623f9c45d1e45019603286fb174e3dc2087c5f30be2043a034c74900d11166548845911391f8e22e89b48f73140c2694583996621ba1f5c5d31c610a7e1dc86210c8109d62d085c10e021a04745418d8ffe09d414f893507d6063445b43eb84ea0a7c3f189350b8a1c2c2e787090cb21c0434083eb0b0621721f5c275053e1f8c1f58ad312990fae2de8b3304ea0a7c4b98ca7166a0faa14fc2750fe60a7c13a85a10b7e1c0434088690e590a7e14f85a10b7e1c0434082751d16231a14fc5a10b7e1c2429587010d0209d42de8bbf053e2ccc52d8f9514250a7e2d085bf0e021a043dc8bbf04ea0a7c3db8a62853f16842df87010d021bfc3458b35053e1edc1568ab68f7316842df87010d0209d43dc8e8b119d)) (q (ReplayFast.packedGroup 6 0x4662ac8798821f0c241818a1681bf106473240c18a262daa043c2a51ec901f61818a5680df33b45ac4053854a21da017c2a71241000e273800280170c2c18687491e4204643828a3480070a440ce85d7049e165428f8003054e3b7414186311a19000e28f8291001606742db824f0b7a021c52a80c1192a000c1a6810f01be0344034874d1735000e28f82910016093c0ce85b7010e16f452a80c10d2637840e987ff0b7a01bc150830d0616067474883c50522093c00585b70bae04942ca807d1e4210a42278d4118da37246c38dc11e7a12f4022802f02c20b9c011817b0b220a4c1478195000633740e28d1f016e014a03ec74d00f9030608c874911ea1c146c88a3506163c82043c2910b7a2ae40bf85bd033a147c00585b7049e01bc2ca8877010e0d34060827282ff171414685bd1572143c7c240878522093c2de819d001616dc70184d91572171417e870709f210842ca851f10ee37840e98087032e182c0bf885d1e9606047d6417f80de06740058de105220a0c2db8e0305fa021c15581a90b7a2ae42e2870b0b9e0a04210817f046e156c1638aeb03aa1ec20cbc46906c5021e141819d001637840d485b71c060a0400285250aa60a440bf885d14b2021c46e87e282ff16f455c85c50e0e13e438082911576065c0bf4291801606741278d8d093e146c2db85d70b2a3784510853305c60ea43d383c11c122ac2146c7010d6e325443485170e061c044378486833b0674127c06f02b1080e21486f881831d8406041d58a2e143c46740c1854203020cbc6b70a8d05fe4d1899113560c7418a8344828b03942e987c7164904c618a8a871885037e2c580df15f103062c58585052101be3ff806e8123242c20c8f0a80df002c060809100dd03060ce80c0819f11ac00880e102890306037824d02ad02462a9873880df139c037407d8e921c9c7c1406f8b7a0304716806f001601f429182a30406082c0488739073e08bc37440918a4604c203ec0c100de002c2de807d01220ad459f839f022e1e840bf847e812301bc28f813080fb002c060807d05b60e7c2db851f1672299203ec06f0a3e024412780c10b7a01f40bf80ce8123074c0488a8a82ff10a478841318ebe38d430c8cfc819f10a4067867d0262211455d8f228183030400585bd08560a0c0bf8008818301bc06085230546065c10141bf851a3b820cbc2830ebe075a060c51f0b7a002c215806f05060754060817f9bc206a45da40c180de01f4072867d0f7e335460f81b7198d01be3ff84e70b7a10a40058d8d1d0a127c037851b064e030416f8d39090237446e08dcd18da0cdc13340c19b1a127c28d806f087a0d9c58885bd08522ed2037c5bd1b1a05fc1858c9700160c3479083b908ce01bc24f8a350b6e3cc407180c1154905fe52985bd032e01bc0bf419789ce36342de842b1de2127c28d8da707122ed20bfc3491b19034e15a85b71d65002e06985bd001605fc716818c81a705fc00581970b7a139c0378a5500120a9c6f9846f1ebe37d42df87090a5637d449480d30a2e22aa0bfc00b02fe063415285950b7a147c141887707fa06fc0a643fd82fe065c2ca800b031a0a9428f887712ca139c7b38ef911d905fe6c684630b7a002c0bf851b093e0ff2231c00b0b7a11a44f9817f8b7a05fc00543fd92da072c6c6806f18a600221abc2a708d209b210ccbfd03a506762de8008832f002c2de851f032e00246668b35031a0a6c626849f16fe124c72c4197801616f41418197054e06740c6814d124206fe0048bfd03ad067615384e7050606ac28f8d8d093e01bc004829b16fe24842498c52832f165400585bd02fe063428f82a510ee293c0cb850f14a6325457341978b2a002c2de817f031a147c1528877149e325477d8a4f0b423bd448585170b82103c4808701076a1adc5e58495078d05fe6c6806f00120d5c2b440d39cca11742ef883080df146c2ec8799054a363428d8595001221dc2998d391c1a1512005c00b09ce06fc77780d31ec201bc4a685d31e5d01be00581bf01a621442738eef02b236341a48779126e22bc28b818100de2bdc0ce894681a7065c0ac817f09ce002c1418249035616f4069417f8432139c00581bf1dde16fc38086810cea11942df8ef50e0605fa10cc4e7001606fc77785bf0e021a040ac8d8d06921cb43a787be837f08641fe8413037e24e210cc00b09ce0a0c0d581590b7a086400581bf1ec2139c231856301b60c04427446389aa1c042df85650b3a118c42d44d58d021adc3c683c71e3a20fa1a4cd571455086612480d283cb143c42441bf8016139c14181ab02b2065c2de81bf049210845da41bf8e9e16842df87010d021ebc42088c7108d065e0058a5282ff11e42e989ac8017002c0ac80d98b7a0534124817101a70a745bf400b81a6002c11b84e701b2106420184d51e1632bc2a98197037e05fc0c088d282ff178c64281e481b3002c273872f0a3e034c06c85c10e021a0426a890b093e3634193855b02fe145c459417f9d16235c516890881a7034c0bf88b3118e22b20bfc0d3001605fc6b088c102b211741d384e70e5e147c2d085bf0e0e13e4380868119b23bec7308349043105fe2d085bf0e021a04069800b02b2139c397817f118e32bc39987ca869316542ec8d8d05fa0f5c2ad83490d5627d20bfc4e70a16165446b89091216) (ReplayFast.packedGroup 6 0x147c2768379053606340ce877b133d0de61518754834b06941ae43259d1e13640d2cf0d07320f820cec4e70f7904460c28181119903866cf8d73036a31ca067c0cf022216e4070413d808200ec09e419388d61e2c7a48887077a0de20a1c1d50625038607082fd194e144c23140e182860a9c29080e108d6165c4c583248287033c258819c81c304ec0d28597019e04442de84b102860a8407d80e107b611ac333831305d21aa450e8b6a828703840c9853d0a76050a0d2c0cf022211ac25885bd07fe0ca42c381a501023b740c741a588d60ca41dd858701c2165c15085e3034a3b3479e419381c2020458d818f03aa064c2538e0d034a137a1ffc5bd07a626920a1c0811636063c53d80731ee104460bf818c819f033c2ec8edd0285033e252853115ba078c25885bd02e21f2c06783db0a3214c40f181710a9a2692067c5190a62078c0b8854d09622b74235832514de19743c482eb0de620a4088809503c6033c1ff81ce90532b742de8f188a9b16042a647cb88d6393470c84e50b02283c194865d155d1d366348c6f086e30d2331ca9f0342259a17ac2f514fa2a12026c16b08620134331874d0a6614c46fe474d809a198c0b5874d08d2063c004826d07c231e453487cb1f351d36331804d031e00241f1874d07c11076289841c8f97022457947ad83021eb234fcf4d1c6517fe32e8ac4870f12941f281e9031d0c5604482ba83fb13b428240078c961a7c1f78387000e0eaa0b6cf1302d900e60fe803885eb29f454e41b18f960bd418a81b1150e0fb4612431598860fb461142f5862a06dc0da8bc68203040c2ff8101196d02a617a80a88f971f2c1f68cf119ee309a2b3c0f716aa004401285668aab3aac63a40f58aaa03d2401cb591859043e087897a8d2b022434a47e398ea172473d47cb950e34c23d7cee904663972305c60b055d1e9e33c8afb07511e862db82b5037d1c362348aa48bc716042f142078e1a2c4c10341e790f2079c46f4483871e0a0457d848283cf08ec0f3478d80da3e6472e41298252378a26ac47309a904a60948337067a376a251c523094606241a647598b162cc46ae4635997218d23aacf5d1655132628384c88dbb16dc2eb8595097a1b7227dc47109f51d3666289e68e7b16542db85330dde28841d483e30782256217dcaf305f5034e15280d2873b0ee42ed85971c2e3a621cac39507391c9e0d48f131b1d1b7618683d106161b72382c8a901b629b2355c8eb01b6212a33ac51519ad006600c8bb91d8118ce15180d289ef13dc69446178ba23082305ccb914310a3e0118257051d0d865ac83608bf70e7c23f8b3e8bdb3d8c77045e38b16163c5d245ab882a2de22c4c4610b5515a61818ee31679159e189832a8acb1ba41034137874e04da1b1c30906c515862db85ec8a8f176477540d981b22f9a0eac02716bd05fe25485bd0962151c04085451636092404382b703aa05fc29082490132091c0b58b288a8f12a42de84b10102151458d8249010e054c5288da9152915160c780808a6f20a452f8a768a5b0a74522450d8a1a321a26ac475110912ce2d08633095912a6256817d095112b60408158892b100c16444938182219a231c4b30ac2157c58e444f8baa14b21fec41907f9107628b890687fb144c2fd83030acd0d8e1818a10869320341808802864f0c0c67d431b9596301a173c37f141e2a3419442db81ae1cf2087c4b1021d0a7e23388e88527119c14f42918bae1e62146ceb10b1108862988c00843f0a8c4514151844205420e1c249195905ee15a8df8818b119c062878a802f0c0c00b40d986662f6a040c08101b20a940bd839f1bc20194001808101b205ec1cf87391d0a3b6c0e1819d192a000c48989cd08ba1ec4791841d0a6d070e15284691abe1d243ac417b8006020406c85bd02f61484124873b0386021c15b809902ff16d4277417b810205ec06c872902a6084a0bdc003043e067410f800302fe32544898f7b02f505fe040800301b2087c0bf805b051a16d4701824e851b000c10f891316d63d7c001821f122609ce3c8817a849f054c0fa417f80b6244c2de808708660f7c2ba824f16d6244c7bf817e849f0a9423484ac843f000c04080d90b7a075673e8c7e832f104c64e40d9832e020451580d9073e378437440d981b2065a0cec91316d5065e06080810006065c7428edb1c3e244c3c88f23099a15942ce85cd1d4224420cbc0031ef6000c62e831b118505fe7bc8a991e45048e5fd874e81030304040800313b90206091817f0546000c2de8521049205340e180810b2e11ac76e8ddf0d1a15f42c28f291b2600cc15586170a4a15743348e0509dd0206040819d1e721c040cb859b0ba2144c3f941978db617440cb84611a4506760bf8123010206740a681cb0a42070c39d824900a615dc4e88f70833b293c61741979b4a296a040c17f024602040bf81230a42092479c86ff1bfe000c2de8cab139a06544e18053084a2ba45d981b716e1048e0bf800301823ce4384852b1c3e048c6ef871b032e22747408895083a1e8a0cbc7ef139a2d444e141239ee61fbc4338cbd135102062358597054609240a6868d1dba2b340408122832b087c670893c82ff0304001817f15de245c0c08aa91c361bd42018a8482ff000c2e8859b18ba05ea0a1c5b915ba09bc0a1417b9dce3c8a0b0c5bd09dd))) (q (q (ReplayFast.packedGroup 6 0x171415587f70e1101360d08006808b31c40da8d9c80771c7c638403184921484151839f0b6e3784742867b0ac900ae19f83411a5e385469a401183021f4a003c0071ad600443748668800f001c6b48b3700220ba4719852f1d222dec5be80b30056032426b402b80220e6c6b78c4f1e9e35ac0518d7106ee132c02280071ad2018c0158cf9029e00ec0188d5b042a05441c286eb1ac617dc1328a508077313c0518d71000e35a40318d590ea2086c2718b5c806335c4008839b1ade313c05184cb008a001c6b480630dd200c40a88d628063025416b86af04e207ac0f68b4b040d0046374815700223d5c3b080cb1e2a1ba40ae87a10e1a0132008c039199633e405a80071ad2359c1c0802b0dd200c46b580111aca1d6c0638f9b1add004667c80311ad6359c01d8ca1189e026c01c8ccb016a001c6b4838100c600ac3748f9b034635bc0a78011159100ee67c80311ad62dec5be866d1bad00c60038d6906d60d946508d650076355c5ba81251a3200c40518c4e80630e8c01c8ccb0056313c40f802d00b204b431340118ab6154405f4007842e35ac02e802b013e359462780310c56028c022800719421ba40898cf91eae1d8478a80111a32017c030814b029235bc6b18397012e0ae4242406186f601ac3748eed041a3dc41cc8d7100c208546ac8b011ab5044e1bd80b30056027c6b28c4f0062189c325862b0146011437483ab1ade111c04b8d19041a017c0a38eec816700e466580b3016a2102063c3ab07de194c35282e4813f027c6508007842e001a04fc03b0dd23b0c36482eb16fa0c44360878880bb09bc6b340079ad600ac62783711aca049c53c86270c5a0dac2788d6900d609bc6b380071ade111c5518d19085a044a003c09f06f60eb4015800719f23d5c063805c824f35ac422881e822700e46658127016e189c31480491dee044c01c8ccb024e1ba40a581491ade358c1cb8acb0da604fa02ec03919963464093802b074e313c02e81d900721ba478a8f57172a055c0ae80111de61e84234804c83471ba43348f9b0ef905062168e10827f356454b8d5a825b012456b40bf9ae208546ad40718c1a11e201cc0710072202c6b640718072108a023c4ef0ab620fa01cc02b007235ac0238d6d017e20040388d67025a0ba401c8d6b008e35b424486711add04b601c8d6b00e21f046b340bf8682313a038c0471ada00e46b5833513260fb44184047807235ac1ed8d6506e2011a01cc6e9007235940388669075e3e6c1c98d6f0dfa02fc3ad826719d210a205fcd6f1ace35b419883e9132501c63748042809b00ac240882b1add011e1458ca080731ba43348d6707b635b41ee803f00562dec5be86951f363b3c6b78d6907d2199c38b8ca1189e0ce40d18a7880571ba40ab8125008e3284627802b013600e46b585510ab635c46ad8215009a01c431b861b048202e61628f06809b07640ee81e11ab20134690404b9eaa10aa023c047027e050401c8d6b16f62df433340398072011e37481568073011c09f81410dd22dec5be85f50072359401d862f03f62dfa01cc76516fa011c0a08b7b027e17d462780a30272332c0968d19016e049405c8d6706f6012c0e880391ab22dfc35a854f1ac502e662787c1008e2dec5be828b199603f42f18cf8808f20a47a88829017e33e45bd86e90f96359462780fd1996153c6b180471942027c5be8157024a04ac3218d19017217b46b7837d06d61ad46b48d5909fa088c0f781d28bdb027c37486731ace0dec35a8d590446025c3fe40bf905202fc6658c4f020635b42148f150a9e17b2422c26f0ff9178e17480c9055e135e78a85e309ad20a65bf87cb1aca20a46b482eb1f7521067ab8cf88217195408540c981923d5a41fc4c716fd1ba6044808b015e35ac3748ca1015a20fc6b483711aca0bac7dd8b7e907f02bc6b5808901161ba44144831817e33e2414c36b19411ff61b58d688f970dc465047c184de35943b2c3651ad10f0e74786e707851bce22e8b1e8d5b0fec3b2469b854e1a322d3c68d0b4e17d233dcde1073e2ca46bd816b0c231ba451545e99baa2ccc683454d9746141229ecf0b1d5914ee6c08dab036a322227dc7c110e203543fe44df898e0c3a26cc85f01b6253a0d8c1b11769129e1c88f70876f0edc27d435f80261ab2030c0610d3509b62168480847b10ac6d041c99a8a36740f08cb08387054c7b840f9830a060448a4083804e17642eb80f9047a00cc04182bd1d2e07cc0e481d51d1e17a42f384ed04da070a11ec5db0bb2005401280271c7a1bcc1af823c81f303e401384a70c2213ac0d58239124606844cd44a789da267a07cc0f90bae268425384cd82fa000a253cf390e022ffc4914463899a377479143ff88b6035c2088697064b1a0435b832481a70a5c069438d8b3a3cba192c25f0ae237c218ccbd117220d0419a8c4285f730f469883391a6d0be627682f90006267a17cc17d033a13b400484e71336267c64287010d02340c13142f78b823ce42ce8a3c84b70d6c04a808b05f5085e1c68618834b0c6463140ed816a03b20cec19d1442047c1cb867b015a39520cec43300d6147c2ca81a5004e009417582f905ee0d340ce84ed072e368c26c84411c6e1bec10b8de116122a2210bc5d704b616443028216833b147c1a68325031230ac1f0855107322b442a98f03005e) (ReplayFast.packedGroup 6 0x45c0d78a4d0342001c17b82a500ed06be00c82b101a216046888e7105fd045e00c82b101a216046888e7105fe045c0928e1d1026045c09281a300323444738804d00ef3adc0d78ee90d9606ac39782f70026008c61482a300ee30ec3e38527039222ea08bc1a3056203442c08d111ce20c1c18483111d6e06bc77481ab0e5e0bdc00980231852045c151807718760dfc421887f0a4e286a188c04d00310c2600c8d111ce20a9417b804c860f068c00c82b101a2160470e83071e92269c40a840504b50c1e0d18019056203442c08d111c3a39c444182ff86fe06842f9800705ef3ba439782e08347068c06b82f71c3a208217bc0d70346387417b83f910650bde00c825b9a2239c40d080070d961cbc5fb41a381ae036c0d183c51016006412d82f709da222217bce1d0226206a12dcd111ce206840c280070d9635020d1c01901ae0f146888e710fca202c18e81a1000e370475b8ee90cf20dd200cc4ed01a20ac42c08d111ce200641958a6f00aa03dc0e287e10fb2096c3ef401989da39c400c8949126e34444a589450ad2269a00cc4ed1ce2035c18787d909da0bdc6888e1d1ce2006449f813700a9006617f81a3092e006449d42ff85fe04dc4b442ff87f60c146dc42f79a223874738895d12f213b44a189750ad20152178ce7109d609240cd8bb485d71b2c15782490daa30c464683ef190102860c088f0813b270404e870f0e02028417587b30a221a42175c8ef11f502767498905109a0272174c4711135028626a847508e602841f58a768323084c7b883df044e1572080c2eb02020ba407f819085d7304c60781b7036a32ea174c1010e810b961f88c6a85732b4c3bd42438a4202242a482430a823e6c2ae42898a260c2425d86e30b9a09742b5858884e314840c741bd8476015c0de8e671eb109562e8820c806b015401a82550fe100d6275803484ab1fa412a87ef04b715a43f2425589da00d2120cedf06b900d63fa80550fd23b1c38086b7006a1f9c3f483550fc900d63f482410fde10a43fa800302fa015476387010d8a1a04131825d01a215ac3c587eb06d200d2120c7f500aa10a43f48ec70e02090435387eb0f1603440c28bac84831fa42cf87e714a6170c38086b71bd908ae24b87b7030a1d1a10dc50f0b36174c3f942178b9634ea10ac593063217fc3f1421183aa0aba106c51308ba3b42103c6db030a2ea201fc03f1972038c71f84bd018507ee2ec8edc83c315e40f04137860204da0eec45703b907be0578f9a83db3d7c2d4406980d21bca0f5c199177d07862c38b4c80cb0a9c03241dd8a1e3c9a0e9c0951ef9074628c84aa82c7154471083a8810717642ed808302c506e62768998834726643eb8943127613b40048941109e035426689fe8327395c4b7404b89da139c025896f13c2068414e8192833f131c3728a2a832f1bcc0cb89a6809716f412482a3053a29142738ee9032603ec39a819f12d628bc41785a1083e2dfc2df8795098e1c0421583d900961a04399822a833f1f742de8b7f0342131c49d841f00ae1e5421583d90096305406a885683371b2c0d7814c832729147748006829f0a5c319414b971e30fa0a4c49f0a360bc4662825a81db144c1e540d38b2a1d8a05ac6f91cee1e02052c17d095901560d189d30296294c4cb81d3139e16742df86ff0d7e1c1c28184f90cde1c0435b80d30de6269c3b98775136a1a3c18e86ad1c8a191c17f8307016a053c02a80ed03760d1c0de821103360df405240ed816a1dcc3ba805701da193422482551739015618e81a111c606ec0dc84d3042a0e2c02a849d1d69034e0be80d3000605220a5c0d30346274c26689970346274c0c981d103a6273c2ce85bf0e0e19bc0a581bd00ae01540dc819f0dfe1afc380868104ba098c2b785710b3a09943ba89b5063a39d40ee8cb4829707840d189d3132e064c0e989cf0b3a16fc38385030e021a040f5825d0ade15ac0a588650346274c4cb819303a6273c2ce85bf0e0e13e44da898f063a0d1c1b7834483d72cd40d1800901a507860d189d3132e064c0e881d3139e16742df87010d02034c460826303c208ec4c287ed01aa38b4432414b836a052c26941e18b3a16fc380868111823a842b8856f04c61bfc35f87070a0619bc1328775037206f40cf805700aa26d418e8e7509a207761fa838b029e30da0e9c4e701a507460d189d30326034c49485a10b7e1c043408c9b0005068e27680d28327034c765814989da274a0a3c18504762f9449a40d38326034c0a489d3132e27341818513030a12ec370850709d6273c0a38e7107ee1fb402b834502970c744da41478a260c0c4ea8185097613d42e8898508f6328c1d085db028d034e0a489d3132e273418185130eee175c0a5819301a626140a3c18509761b8c2b985cd04c61fb402b80d7037a269c11d846b028d064e4cb89cd125205461818513030a2fbc3db414b90ca265c4e683030a26061425d86e30b9a37641314149818227320a3c317118104fe2fd8728825b3164380412794ba38fa08ac2a50325044e27680088197154c1f040c989ce04541418f98818f0c7436a8c80817f331471340b397be267a051c2a106d9027e3c78d42813711943b64097933e0bdc37f8dff13423a7c4ca4063830a060448b406181f22d82008c1850021017e1448d8e80bb0fe430b40598d8e)) (q (ReplayFast.packedGroup 6 0x9241bc406987ca2f241b34041933e1c944d0403983522c245f9401984fa1aa200ac0690efe1e1c1c68784800313ac2768001061e000400a8e7100823c544058695071e06b400c80790e56063c58d8adf0492020c01c8ba703de09fc0708e5d191e30c462b82eb04d6250a041c18f000239c400a880b0fca07bc17540799ce200540208f15071e1a540d6855b0361006600c800110162f5c0ea81a301061f92020ce711e2a000440582691ce2164c02086cb0e56063c0ea80a115be00f429d8c750fca07fc5d3812718160dc463d40418032172400a8001101609a4738859305e2010463a8d05055d010640586f30fca26640c28cf51a963124075810f01fa045a000c015003239c42c98041054a11ac78a8079013e1be433288870762161c06884ed05aa3cfc38984eb1dba1a340f58001026e04e204fc0411ce2005478a809f09d2130c74881c70f31027e738809f0cba05c204fc4eb00f2010473880151e2a3a440e38119036101e6020846b00f2027c2638328813f01e40208587098a1e6203cc041031e17fc33285871db9010608080790082131c0a1407989da39c408081690c6a027c06286150ace38d403c861906b61d720b4c0190202164c3f284ed0c2a0cb419585e70b92163c71a86190aa9040601a8101003239c40b4832b16aa020c3af823882d30d7c65c8e71125e0722080c01905be040208ec47708ea0ba2080c11d09d639c4080411d802a39c478a8e350cbe06c204fc09f08ce38e40ab409f8032164c08e858718be04741dc8ec509020eec738809f02d2069c12d835f0659027e08e83bb077a161c130809f047d098600a86711ce23c540d8425b802a39c478a867103621ebc27484ff0cba069a11fc18f1ed6131c196411d8032047400a8e711e2a0ca4507837f01c608fc14f8353050e0e5c373825b05ce197c62681b084b7164c16c868c847f0dfc19485931c4a12042eb803e823b04745078beb06fd08e627581ac838f09a40e383ed047d07fe3f284fb174e307a0f5c011030222d45c288d88393005400c8e7105be1d7c71a81a71c6606c20b8c4eb035504e609c840919c504e63f28405127504de2d6825317a61a1433f84f50d16112c09c81370c062aac202883a8273094c2d681a104c2126c13b80eb106d000600c8e71024a0b5416f81390256351c5da8d37193e345c0b880011a55049e0ff8630822b0c042d5401589d60052041c2df010503fe263804114f6063a050c249031d01d62628270802b00d44c980a1002a39c402b8075022a0684738810118ae03fc78a8c24822b035442940759326028400a80191ce2045465c82af06be06ac03a81a112a6106c72d865505be1a045e78bb480eb264c2c980750472172401f411580ae307c20d895303423044080c75f035902864c98e710142255a00ace71002a13ac4ab8993014313b40a88a82810704045da4077830a028201ec52f0d66383200ac4cb010600f404180151ce2132c01381ab0042264c1408afb1d220e3c04589df1c1a298c276880b1dfa063c0f58c44807b0064738803d13260a942c981c91c9e0c5c03b830f022a172409341c99ce2009c0d5846b1016068c0d7c4ed061d068e63a84ed0ab607545da4083899600f44c982af010611a427680190996264c01e82af010611ac4058e710b26324463a85c90ab61a5439380750daa068463d830312a9020e15285931c9e0c5c03b830f1c7e045203bc66718e900f600c8e7105aa020a01cc2d5003301dc15885811a22387473884ed0032202c19583290df2199430a8cb90be6120415782f716fe00e42ad86a904cd006601e84ed00ee00646888e1d030a068c5098cdd1a821be43958ade83471e7c1c78b72807b13b44cc803d1a22387473881a312aa25d43ef8969063a11d42048dc10cf237420d1c077007a0ac42c08d111ce2068412d800710160bdc2f9832880ef13b403b89991a223a447388e1d007a0ac42be81a3148a027c648840a8347063c0d1881b18b623c20d1c18f063a2e240088d3a822f19d4456409f8546339a03bc03d092e0bf400c874480eb1e4c628833f067235d201ec4ed0562160403a809f0032344470e8e71007a07640c7807712f22ad403182530a2a2d8c71540778ba2076433a897100ee1a0a04fc45106521bca01ecd111ce224b402a81a3030a344470e803d035e101441e81a3030a00645d6872317a61a1c29481af0e8601d468882b1086a16941558a45031e239c08b809e835f34444dc403d9a821cac00c8cdd007a01d415885810ced068e03a80190562344470e8aa715062ad423a81a31ba2389437c8b411805068e5418137954e10044cc41178df2389203ac0191a2239c417e807509da045c0c78137122223cc46d81850802350209bc07509da063c7388d1100320bf408b818117e226646a084011505045e4b58aa71212094c0c388f880eb13b41878e1d1ce201d4143846b0816291203ac1171a2238742908a450492186403a40398072350c0d98c6e822f0ac42be8edd1c6901de289851709da244200cc01900ee344408b8e1d09da202c187813701ae29841b18db8826f203c41e882f026e201200cc07700320ac406885811a2239c419584ed14de03dc0e2880502a220d208bc077056203442c08d11022e291c7a4888b01aa207208bcd1100ee035c40e40778032344470e8e710346) (ReplayFast.packedGroup 6 0x2c40458df70031007600f801d164606a40bd808d176901c62db858d0a3e03a4058808b00e237dc03f40718b6e139c3d380f7098e16542c7817d00162ae42eb8de11b1e1e5413c800500e202ca07bc51f00162ae42c7858d0bae165427385b71bc2363c07480b1003209345da40e98016003c0108b23198102c66f085b71ee202641cf80b0817f002c212407f8a3e01fc1d7819080ff002c276842100321b9c01a8adf1eae0a840e24071801613b455c811b0de605ac2ee86f48033022400584ed09ce0a0c0d48ab908420a847c5400b817e13b4026803f0236147c2738483001600641ce81630aba14940bb899508ae01fa00cc51f007e002c276834d0b1626940ac400b823600fc669851f09ce120c27680bf009a0c3462a800313c203a403887790c7a1b24099800b0aba398c71c82330a4a01fc00c838280e3139c28f848318aa334c0018eaf13c20bf40058199162201c407b8eaf11ee243448d85d308ba13244f640f78cfa076c3098339047632946c181df1a6101c62ef89ef11be28c411d8a3b08ba01c2005c00301ee177c4f788df16fe08ec0c0829b1a66079c005834e81ef03dc47b89fd030208ec17d40f7863a04c2074c4ed085102fe276804d007e046c28f855319a6023405883df075211fc113846707722ce41a982a9026a0aec4d286dd1e9101fe4c985df1e161da405f89e0809b147c2da803f0906046c2db818d0b5e16047578cd300fe119c1a986fd158211bc3048be1053627840268007032603a418e81a1128103a65dd8cff113e25040c3845d0c3901fe08d803f19a6147c2da84830b6e16bc14d818d0b0201fc2da85af13c216dc2928605046602fc0268007063a050c6e1407f8a3e120c14d818d13c2038c26386cb0dce2694026800700fe050c0418e2101ee17a42678dc281c727840718d3d1b7a372c63484cf036e001c3978d9681c72784521834f063a34ec63381b3036e001c3978d94817f264c51f849b026d00fe05f830d0236175c2ca84e709da12f462a8003007e16042c783b9047e08643c38b2f0bf606b201fc03f09da3cc427680bf097a00d401f830b061a175c2ca80e307ae03a42db8591027e3c82074c29d1e2a0712071c4ed1bca00fe05f84e709da315428f82910616046c2eb859507ba0f541ed80e9047e0d7c01f81a90b6e1b5c14e8f8a817f147c148811b017e119c1dc878114fe331458740bf817e154428f80e3052213b474682d50dae10a458c40e39daa147c148811b017e139c2d78afb1382038c4cf817788522f7a071c7ff04b502fe28f824319a21ce402d84ed017e07042c082910dce038c0bb41c1847e0702121c73900b608fc28f857f03830f7c1d48e3905ae026205fc11b038215fc1d480bf07be1ce402d823f0a3e0a4471c8099094e0b4c35d836c83831ce4276851f047e2d3c12182d70aba38840e0844284b732540b542438a3e2d3c27683df038316040bbc429065505ae55d87b08237127c510816b0486046c6688f4715e6385c5fe411b8486147c0b582910e3a2884186819d0862008c0bb811b05ae10f432086090381090e39e8a210e3a2afc0ce416b8e3a288424f824319a205ac218819c848713b451084e718aa090c53482830711090e34a8ef1039d08fe04a82b70a821d4a11ec00302922aea11ccea50b21087e08c8701090e1c6c3884215831e12b2105c4630abe15ac78041c99b6e131c69f41bf957208f463687c909f612b426f8afe836300c4296418792de256c200894081eb128c6c681f2805712c40df818f09d6061401581b1037e023407a899515a6052c07a85cb063100ae0df8185005626540c384b1031e13ac0d88ad30392082c2048057028e27da105c7f9102e08ec18e8d308393265427581bf030a00ac0c38ad30962063c0d887a9041607246a7420b837e12c40c781850f522654275802b030e2b4c0d885cb1a76072618e823b13ed061e0df81870fa2172c0df81850962063c7a18994830f06fc3ea81850962063c4ca87d100ae3122015c4eb036206fc4ca84b1140223fc0c3818f028e08ec69685cb0f5200ac17d41b18b5e13ac0df84b1031e17ec3d781b10e5208245bf41c78b961dea0dfc1bf1e7e07240e3829904f213ac4ca85d709622b4c0c285cb042907ae1d78f9b1701071e0e381c98aa2388467441c7838e2654258830f09d60ae20e3cb3502b106fe29085af0bae164c0008249117a0a8c39d82430132022c0d8821f018a11b431c83cf14d236120d8c5cb0001069e0008ae282e30a5c15a817083470204018818e82e316bc147878d037d05a606b83248273146c1f184410be9032e23e8df6815b032c17080ad0b6e1ca41098f451bed032e09c82e108de032a0a1c9e10cc6064c238804c827316d42db85af05ee001c5228139028606842d781690b6e24c20b4c5b50b6e0bdc52285af0272050c00381a100aa22dc6c541438b5e16dc2da89e1028625ac3538962828716d42d789e104a6050c4848aad145d050e35384030e9e23fa09cc2f70272050c4f088f304ea255a0a1c007009a06844a984530f2e264a026c04d12b504e653a804d12a104de5148a3f076e28c205ac4c70169049e32b863f09ce113208cc7ff0b89045e5c9876c821f117402a410185663dc2070c2490a4228ca062c52104921d52050cf5b0415027e026876681070a6c1b640798a42)))) (q (q (q (ReplayFast.packedGroup 6 0x9247068eff01c100a6014802f008e01046ef804b0c0a1944256404b80521ce40bf8bfb00aa00a439c817f008e387c01780290e7205fc7bd85bf0e1214ac0208749019611bc24583a314d215743c884c0808300bc23780290de60104018817f1ef632ac30f8054808f054c02382a50eae00bc23e85bd03ea3dc46f08086808f0a943ab80cb005d01060148544805f00bc01485bd169213ba017c02f00522cfc0bf8791008215d42cc87ff009612b470f817d008e1bb2025c4691179010659f817f00520e0c1d480410a7e2c9c1274041895a387c020817d008f306c287897280831e4477d892a805f00a459f817f16963de40148913167e05fc13940298b2a000c01484c500a500a601785bd084a00bc5298029008e000a014c02f14a600a408d81450081011e0be8e7280831bcc3df884d0f8d00be23380d3007d005608e847709aa2242002c041006e00f400284bf0312062c0be8595005e063408c85b70e021a0402a80150f0a26744dd825d074e094451c83bf138d005601b803d005e063408c87010d0213b4002817d008216dc25f81890316139c2ca85d3002a011c75283be808f0e84287820a805f010401b84ed008e00e401789e500aa36244cf89af1392143c1da840d0f35011e27680371c46362402a89e5133e26f428783a70802014201bc0370bb2001401e85230b2a0104510871d0a6606740f481cb16b629a41d783f3027238e2020c05509da0014263817d09ce01044f0899f13d2011c36786d10d02183c12e8571137a3f042008e74808f0e9c7ca848f07ee10344e486f9135d0106089805509ce2924384852b194601044c987211341010620c8f94806f139c00284ed007a131c25f83e703e231f45108cc90aa200dc1018e83084231d417c4037800a12fc0f88cc90aa2149451084e718fa07dc4e883e7054e17cc0c484ed098e062c1ad8a41008200943ce842118e9003637d855c800b13b42738003006e011c1538a55001200bc1418ab90842175c2db8de10f4e058c0d48bb50aa600144cf859518ea1aa425e8e4304f20032023c03d02b100de276803d0536148c2738be1006e000c27684e7000e064c00389e10342011c4a083a705c900de27384ed0006278401e84a303560a6c0038d77006e1ef468581b3007500de27384a3035613b401e829b0096000c039815b1aee001c4f0852300f215740fc8037167206844a084d915f901e627384a3035613b401e829b1aee13b42738003007a334425181ab053615fc2c685851b1a165403c8ce50bf101e605480e280e7012c27384ed0006278425181ab007a3344250829b013e15fc2c685851b1a16541ab800900e60d8410983a90d12038a025c03d09da128c6c68523009601e42ad808300fe00bc349407f8a46128c6c6804b00f2156c66884a109da00f4041815506b901e610080b10ab9012e2a98a0a8083025c4c9403d8a46165439d82a30492012c014807909da139c089807f0aba023404481010b4e11b40cf84290c6a00f402040898a46092403f855d009613b401484db01120106292842917be099c0204089811202342638610811b148c124807f0aba012c08982a3011614d45958ad100263b0c050407f8096044c12482a30a46154405384a30d2a18640458b5b16560f8c0eb407989da02cc03f84ed0a5a0234706804b00f20f8c74a804280f301e4014804b0226148c2ca82a30bea023470680b3097e029c25184e709da1cec2bd846d0eb216ea059c08d1c1a029c25180791b1a02c634a81d6814f012c08984c71bae28aa046c4ed053a012c03c822f0586291203cc04b0492148c0898378805301e40148551005e377c276842b01ca06fa014c2d5005101e6706802f0c7100a62ed8595005e01e452285231bbe012c124873b011a0a5c55c842101ca38d43af86190aba139c064854b15f6127c0e68157014e28ac07f818b17be00a405e81fe8097007c025808d89da14b2025c0c509ce092429184ed003e012c046855d053a10a457d86a9133d012e29185d700961e6439d84e70492165445e84ed0362007c0f6823f095a02cc0be818b03123aec3ff8d5d01d216fc25f855d0e02181c3408238811b012c1248595117a148c2eb879909da06c411f80e9011a03dc75d408d9456375c07a404b803e0924099808d0b7a012c043408d847e1cec00f82490a4602342ae8a6909da14fc04381f5017e091a046c23f0e76023458681c2811b08fc124812709ce007c0cd838f0492053451084ed098e383c55c842113c209141a780c71485012e06282ab003e012c27385230266000c0c4808d01623832099c59508da22f2062c2b70b2a22f41248ddf005e03140748127817e03de24f89d10c3103a61248b17029903160178ddf056e09241518a69018a02fe0f98ebb050502ce2de81b10556139c00f804b049229a4058c3a30b7a07b42e086ff0d1602c451c89b91cbe2492058c9271cbe2712046c73b0872084a03fc2490a4617642eb85db1c1e002401981271d7901c62db805880732cd4005401f8062006200ec2530de6223c38286f70d55006627680bf1bc216dc005851f1572139c038801d0162006458486e702f6022c03f40199bc2002c55c84e700e200742db85d70b2a007c00c82b50e7200e425e8c7701920a5200cc0711bc2002c55c84e7003a147c00c80b0807300e45da401f8a3e) (ReplayFast.packedGroup 6 0x164c2cb8089010d023604480610bd615742c9859709b6021c03c85930b2e109c5fa40898b26165c55c408180c22b3c19f8baa80c3020403085950b26165c677818f158e03e44688087884e2ba2040c55b011209bc2ca85930b2e33bc0c78087061e1f3407c80810145022603c85950b2e156c044830f16dd02262ad80790b2a165c19b8bd880c316540ec818f03b201842ad80890b2a164c2a984ef0aee15d455e8ac701f2023427282250a8a3afa046cae504de0c7c570836515b1022603c85950b2e021c585833d0c75021e2ca859309de021c5b6808909c206cc5c3408980f216542cb8be2810f01e42c98597066e0cf41a08087084e2f9a043c5930b2e2c12030c01b03b2021c1118b0300c201e45b08bc50826243a043c5950b2e0c3c04385770bd60234044826f06ce16542c98597146e1ffc0ec891300b604643808be510c21bcc3d8408d80f20cc42c98597011a077c2138b70811b164c2cb8427174102265b481df1731021e5b381df172d01862ca8593031e0182041c5cb01f501e603c8083133501e62758078810701e427689991afe0234043808308ae2652041c08908a2020c03c85db0cb60a9c43d408983fa01e2043c0890a0a00640434089810e023447082650111021e0468079010e07f44a1408d811a178403c84ed133222e461981850db21b8c6ff84f30b9a098c681807908a217842c983170d36176c4ce8995085e333a046c087011301e427689990e621b8c2e6818303b211440418263031e248c34c897d052e2d9432d82a51a05021e03c81b90bc208aa041c5f10bde179403c808310ea142c68440839d46266203cc875133e01e404185df0a7a0462041c083000a2662041c99f00f2046438084b10bbe287443a848680f3267c654899f0bbe0464381807900a20024439876c80f3001445c40658846000202dc07900b6019403fc04d000a0062032c05b02321c0400686f3010601943ff8a0880cb007c02589a712fe1ffc02c405b80ca007c025805100f2016c4bf8a610b3a1bc4114405b80f2014402d4079801a12a2032c4e7001a1bcc282806502321c0403c807f01073074452407f803e101c0258197144a01644bf407980ca1414203801f009601e44d3897f00b200343798c1910fd01e603281190e021adc36d8505080e00343798b4514121e9444640658a0a101c00686f302321c0436d86b700ca01fc1828079078d01fe37983fd134d01e62b680a5096d019608c870b0b9e1c24295850500b6007c203800d134e25fc164887c80b7003428284070de6158c06d88668083046438086f3090e1774105400d803e0034060804d00a2012c29986ef068608b40f18f790b821c2429583a915aa29a41d1846f0de632ac03c400d8096016c29983a908de014437782ab02321c2c2e787090a561bcc00f800d134e25fc163823714d20e8c020848a801b016c006806480f3122c02a400d809614cc1d4846f00a21a8428c81190e1214ac37985bd00aa103c24583a3001a2d4c27740658096016c29983a908de046438086f300ca121c2af805514a6187a032c05b00a2012c29983a902321c2429586f306b20144237841d081e123202dc065000a016a039c791090d019602d8de1009601cc0328e030d6211bc02a8c9502321c043628f6d025a0462039c05b054e1d2c3ff8de102321c2429586f300963aec02a80730df61ac4237848c80e7148415388d50131016e37981190e0200644f88e61173e1e42026c01f0319012e026804b0182016c4d4404b8de6012c02685b7018201cc2cc85c30e021a0435b805b00fe01e47bb407f8126265203cc17d095a16dc00f818d0a3215d443b82a70302230a039c5b7003e063402883b50b6e007c0c685990b861c0435b86c50792015428c83b50b322ef406d85b70afe14cc171834b087e10ec4fc846f12aa198408f82530c45016e02685b7003e01440c6404d809a016c02885af0b6a27842db894f034216640028a6d11d6126c7458685142a1ee202dc04d0b5e16d44f085b70b3201440028931137a094c6c483b3119227943278e8a80a3001408d404d809a16bc4ed404d809a16bc2da89e10a2608aa026c5af0b6a278424b804b0b6e253c403895a809716bc55c40478b1e03346768620807f13b401f84eb000200a433c81ef0a0a071c2d780010b26175c32e830f14de0f440b884ae807f13ac01f84ed15860b5467485510572141201fcac300020b4467485930bae13b418783d71ca500be26e8738805300a42da8543064208245a484ff005d00a601f802909dd00fe29987391cba33a439482b715e200be0788a68805300f408d401f805e00f40178003008e00a45258e8f1c0200fc273801f192a2704476809102d500fe01f802e808f00bc00f802f000612fc0178003008e13141484047805200bc00186e7008e16542eb816d07861dc2023c02f023616643ff802f009a1bcc2db8029192a016c11e86ec805f00bc2a2404188321412017c041034600bc014804700960adc0e9815315e207d458d831a80972c345c6404783461ffc2cc8041074605fc014805508ba33ac72540418052011c76a8047005e068c0a982a500960b84082804080970b7c0564047834600bc0a980470e5207d2023c02f02a6023c020c2131c1900be0b081a308661ca429c8b4b09fe16d401484ad0442151475d82a30a42)) (q (ReplayFast.packedGroup 6 0x3d1c186808d0251007e00f84e700f9007e00f82570006129402081e3039e1a5405d404189ce007c00181e300822b74298851d0b720324026827b00b2092c1c384ad08d2386403c804319221dea02cc01f000616e408c87010d0209440f1804103962b74298851d0b1e17642ae8b5b075e02ac3b780c4809b2b7429884a51e6d01060f882a70959007e00184e7003e010402a84e70182013423a89b6809b016c27380c113b9010600184e70232007c37980c119563cec02a401f894a16e42ec80930762046438086c5018228d40068f7f15ba057c1a582f50875000e0208003009a001400f890b0e32036c28b81e4803f013400280410006046400f8ef500f2024402c890b0e1214ac04e80de8083007c089804c800716f400f804d0006010408c87010d0216f410f84870e360d5c038404180721bca001c04d000605f4020820b016a2702038c56b0ba63a8448e4059809a000c0be80b4809b007c02680590ffe0304542859f0b7e1c044538cb3156d016602c80c113b10166287804d0182387c38d404d80aa01342908059001a0a9c061405982321c0422980c100e6030428789d8809b0464380810700a9007e02a807f00b604143ff804d02321c0400f80c1166a01c42c180c10b6e016443340718182007c02688a500e2281a082c10502321c04083c0c11226117403941058016016a080c781001903fe1a8800c81ef190400640f5801a241423988ee803b007400580db135d007600584e713c2006426c801d110103ce180807881e321ac29080c281d736ec6da84371a3503a66a483391a95038e63a807880df3dc45658f34807300e4004401b803601ba02fc01b00bd038600d8e5281b3006c34f40d38036200a067c01b1b1d032600d854680a7006c02940c7803625da062c01b1931030e00d8876817f006c16640bd803631da059c01b051902c600d82ce815b006c14240a980361b7a053c01b1231029600d82588147006c06140a180360b7204fc01b0ccd026e00d82ec8133006c71b4097803617d2049c01b0b2102362a88e7f07c501f6060807d130e24ac0918093011a12cc59a88c281272774495809311860ab41298aa08127024c259892a8127023403e81fb0319023603e80791d36016c049808d0fbe2fe459d87fa811b016c046870b0b9e025c4bf8b211291025e02d808d0e0211840b4409380b625d441c841714cd02363878af480fb15140bf807900fa12b40be808d0832306c4b4408d895a05f400f817f011a2f344ba408d895a05f40bf870f0e021a040468c6119b225a44a483a71bbe24f4006408d895a05f45e6885880fb05fc03e8079003e2aa46fd87090a561c0435b85bd0126037a03ec17f0b7a0a745fd80fb1dba1c3c37f8dff0b7a01e4187842b1b72023403e409388de386c03c8839022a299c2148f5305e9023600d82a5049214840ca8877001900ae3bd8078801b0034276800d138600ac0c285130e260e8425a401799020abc74882f2802b106c03c400d803600544e480931396003401c8b35002e02344b081190e06158447e8a991efe11e200bc097002e005404989cb1392003459a80cf1cd2306a00bc0150126272c4e4800d166a265401c809711fa005a04bc0150126272c4e4800d0072270a049c0150bee023400489c2811b03044e440898a2617447174087860601e2040c30500f100560438893002a13b444a808104aa272a043c0811396174400a84ed010e024c411408780aa0054043807901aa06147998e5a810300540158086802b00544c180551392020408c870b0b9e1c242958863138226cc2018495168e272a040c015031a04643808081000a00644e58e931382121c08c8701011a02244048900811b143c44b408988be2c1a040c1190e02218c64a89c70a1a270a00ac081002a272408c87031126007c4e585d10112026c47d4089810200544e4801f139600f44498a91104603545c14081810200544e481190e02007c4e585d1011211d401e8c5914e50226040801513920464384852b003e272c39285251c1a0e8c7a08490810300544e481190e1214ac00f89cb0112086c0404089802a27240448c97029212b2044c8bf002a272408c87090a56007c4e58b4308b21c84539408789da270a00ac065010e0a5c000807909da13ac01780151046205c41385691049005600a848100f2035404482f500ae061460a8615187d022603c8cdf07b20f6c3058dbb18de0ccc6e14015890201e400a87c300ae31ba017c2970f4200bc0b840878112021c25484b312c1021e04480871536021c4b38151132902260448087113200f448189671cda2d5c3414089803e272c256817d007a306c4e0895f11622ec4079408780f200041fb808d010e02244e5802b012e13b44124097939600ac04b84ed12c1025e4e5802b020e13b444a408d80f225445388885102e1ccc06a86870cb2396a043c08d0ba2021c04b80d509da083444a40978ba213b4049c20d1049021e03c80870fb611d400083f70e5a1a1c2958e64810f01e400083f70126215407580870e59024e0838926811b01e400083f70113224c4af882301aa1ccc07580878d0e19640844081912e14dc5494061867601e200dc5950b2e021c03c801b00c20c3c06c833f06722f52030c0610036021c0468089021a06d45c54061803601e403085950b2e2ecc1878080810f) (ReplayFast.packedGroup 6 0x10a402f405b8852000c136805d006a1b5c0218c8c8043007c010404d80fe11d4020400f8006016c026805500e6003c05d405b81ca145c02d406787a604ac0338020811b30fc67980fd197d022e033808781d6012c3a640859c7e0ca203cc03718cd01c62e782ca80cf019c6e3406f8116023c1ca406b88c200fc07983cc801300241a440699a7630fc0298d3e80cf373c21b8d1c8043008407f405f803e00841bf405d819201a4238807080b30cd403c4057866601e2029c33700f1014619c807880970cf403c4047867e01e2021c05700f100fe20a807880730cc403c4037868201e2018c40900f100a618e8078801b11a4006402188ce003200dc5db0019004e009813c8017002c774401989da00e2007c45b00b9002e118805e801312c419340058012000e00780031bc2002c1628005004239645344005801e006400284ed1225003e002801b166a13b4187800f00422b4c21180e2804302e4005401980aa002c00c800500f216bc2768021006a106c018845d005100c64618181037900a60148be50d2d00a65968b150d2d0086002807909da006c00785d70a420a9c18b8b35119611444d489ab089e003200cc005001601542d783ff0069001600180050032003c08680db0042044c2b5805b0302344a010c003000a0064007810d0226125c07c810f1819001600d8125000a2cd4078811301ea008410689a68043006c09280f101ea0014089800f0b120432005c00b013a006c0018de1073e010c0e1400b803613b401082a70e96002c0a780028017006c0108b350bae01e4005830312fe0c5c228800f005239144c040298d7213d476b89888017006c0108b3512fe13b42d78a0300161fea010c4ed000600bc4c38055001e006c27680031bc200bc01080290a3214cc0bc834b0f5601e2014c98700aa044450689eb0dc617343708529031e01e412e85711a1e2b4c4bf846b006a260420d8057063a085c00b4021801e262200dc0030036003c00c84ef02e2056200ec00102b1006e001803102b1002e1ff89868007006c00580030b5e3b546028204803700fc001400b800616bc0d380030016397401f831502b9002e001800b003616bc276800f0bae108c1dc846706a602cc09780e0803716bc2eb801b0481002e00185af0dde1a84701800b00de00a418a400b800616bc37785190bae1a8c00e8a69001607ac04c8314803b02c456a400b800613b40c785af0d461bbc00585190bae29a40f58315017e2dfa005c00f02e9000e007801d0a3e2f8402a800f003a0144002800b004201e401b850100060032010c04b021a02340d087a70212108455c8d7c80070074002800b00f20e9c010851f001e0434180840d00060a6c0e48483084215446e94003803a014400280790602008400586f30a3e014c0018ada80430074002818100b5007608981850226144c007810d1cde044c3db8058801f10cc00782b50b6a2d2c2eb801d07220364010401d89d6007429c84e701f2044c3b580370c061b8428485b51af6063c06d807900aa0c0c22e83a706e613dc6aa4021803a16d4219800f0ed635ec275853909ce00dc07c818f056a2d2c2eb85571c42014c01080bf008e034c693402180f2119c220830f020e1084074832e803b003c275803c801f14e42da84331696175c0078add094a0f0413780ac801f14e400784e7003a148427580210aba2d2c7cd80ab02260e442da8037182e05f410080c7159a0782010c5d70de63b74061401d9f2213ac07c818f001e2d2c0f78079029613845bf400f846e2d2c03c800f09ce0074065847d0df613ac3b580db022603e421982ab006e0c0c25c86e30b9e12642e98649058e1174048401d8ab200345a584e700f211bc275811300422d4c01b80670e2a1b6437086c30a1200741d381dc80cf021c0894021801e139c2758113018a00342ea80790df6036c07c83031c5d003e03c800f004201ac042808f0d420ebc033800d09d6139c060803702260c4c1d38aec80cf023c04283af004238cc27380670d420a4c27584210a9903960028513022503561d38078816b148475c403d816a01e401a842b157200f406a80e51bcd00f61518521016a2ae42158269012e00d403c803d1922041c02b8c7a816b377c05a80310902041403c803508521b5c02b8c8c816b092401e85210a5a02d42ae823509de14e416140b58a5a02d45288e95075d02d66ef803d1c422d2c277401d8e6e02d2001c0030039044e00189da81e3000c078410d8006278207cc00301f104260018a14820f000c51b410580061eea07ac00316ad037e0018f1a81b7000c78440d580061f22064c003114103160018e628187000c71140c180061ed205dc003137902d60018a80813b000c4c6409180062812046c003129d01fe001890c80fb000c48f4073800627a2038c003151d01a60018ab280b7000c4644059800624c2026c003135d010e00187868083000c47b40378006279200fc3b90019000e00185bd006e00242de801f09dd00de00f85bd008613ba001c04d008200dc001404d82321c0434080c1092612b40be826301aa1fba021c0510005010610a80410302046438087030d020974651856b0ed90106256817d0006007c0288a490e021a0413187bf02fa007c001805114921c04340826301a23a3c2de8c931e6201e40288e8f093e146c03480f50902))) (q (q (ReplayFast.packedGroup 6 0x44006889d1352229c39f8888801300640018011001e00343e28839000e20b4379880d12660014239800900c500460928024801f0064007803501ae003c00e82630d0e14a4035400f801a001c00c89a8801b003400880250a26003c2e88ed1002f115c0024011800e021434c88ba801f00340038003136100360c28288800b006c0024007800601540208091090a0a040158017011e00f40118473137d000600684cb0a4a001c007802f003214640c781d10002004400f8033188606640148039037619ac103881a803f063c2ec80270056011c01b80511a92029c2ad8131005a2c4404d83230282007c18740018996001c007802f03a200640c7802b006201dc0008103008e01446618d4900423902000c00f000e00bc00c803100ee149426581d1031e14640198001009e31042ae85fd03de312a017c00f000e00ac265802f00321464008818f189200ec0e88d4e807700ac2658525099e00a402980571a4a028c6a58b11009e3eac69b86010f9d00be007802b0032063c0218c49003b0604596400f800e147401a802b0996003c0178043003900be1408bed00dd003e0078019136d003e00385d9005617442c489a31dba003a00ec02900623202003c02b0a4e132c017801d006a26ec0218031000d00ce61c84cf188500be00c85d1005e20dc2c48810805f00644ec89ad092e020406b8744800309f4000402d84f60002015cf2d0001009e045800c804300640104023814a00f2010c08f07aa0074173813b1c7e0bbc724828b0cba0104011807b0042156404b4023800202340b9806d0066024a010c65d17ba008200bc05f00b603da006c02f0001001e01480168003000c020808f000e00b4211808b01f600040068023004e095c1578a1f00560f44067400d8352003400380491ead003604f8006800b003400240078082001a005c78305b601cc35e81b700e1001e00c800b0076063c0ea85211f2e0114003802b088a1572003c0030d2a1acc2a88083000d011600c8f970ab601f201dc019001602845bf400b835a06ac04a8695004e19740054007800e069401d809c805b0114025855b0059012e020804a808b0114043807e808b0264022807f0116019404e805c808b011402c80950032013403f808b03561b2c32e80a917ed016602281ad011601fa022c05916fe00ec00c82108077001c022803b099e2dda02cc551005a012e02580591d2201e46e0404b8096018401b8c64809736e40258c6c80b301640298c6c815302a463380471b6502a601c805118c9027e04f821c807b00f40548c8300b23232054c03700a637aa052c47100a9008605280211769029e6a980511a99029629d813100a2311a051c02d1e5a354a000c0011e1d02860008f50813f000415f4005862e001204ec00113c5026670e800481230004107408f80023c1a046c5c90009022e2d98004810f16c40024085800225fa041c001058101fe158800480eb00044c3406980022622033c005003613b443e88e5001a0c5a02dc00100b5019600082bc803f007400f808500bd01260028001004606a415f8f62805b00b46e68065009236fa032cc6b008200b46e680471d2236da024c05118d500b600284ed009236dc01680650011012600281af005b010403a802b000a000402080751b7e0f140338cdb07ee01941eb85c718d600b40ac8125010600a441780691a3a02dc06e8645009201fc56b8d0080ff00040ac8ecd1e1e083c5e1807e810700040ac8ecd024a3c3c1078cdb005a0f140328bc3103201a468e80b701ba191432580ef1a0201fe34e8ec9017a3664153816f036e34fa034cbc1178604bc04b850b0c49019e0028bc300ca019c6db806909da0022034c00500d2171c5e183d300ea13a427080a913f501d6002826f00ca19e45698d511b9d01a65e1802b00cf039c76980050b8e12f40514065808631aa031c0d51cd500be0008298804b00040ac402180b204c2009c08101d9002e0b3802a8003001403280050002172c00980250016355a009c021000a000401283d7050e0a8c27685210492004c05a4021800a0094000802101f60f5c04f8021015e2e52010c021000a009400084eb09da063c07d83d707a2171c0538b7f0ab20282010c005004a13ac748802109da063c0088068804300142758025000200bc2d980fb07b60f4400584ed0ebe033c010858d14de287a010c00502ca063c2d980fb012602940668f57004203da012c00500c6040427580010b96002c001826d00ce00ac13782af004a04840454067801618e2031c0050016000471a84eb19720abc2e58619005500860468a2700c611cc604400b800a00042e580fb0f32155c002800108d6172c275800b005609bc33c82af00422864015826f0256021c033400b800a11ac15280010016020c32d400b800a179400083d10b9613ac2ac80751852002c5bf407d855e00aa039c0d702d2042a02ecc631b6201440238daf1d2236b202dc12b02b1013600284eb050101062758004807b37a46f7805119150076002846b003900662768004801f0074002c005001e0064087800301be21b4089400582b2000c00280df0226083402a400589ce00f427780050186016c068800301be043402680410302045a026c0290dae030c02e807d00fe013406a848b0d9e1b44340860f074a097a02ec51701861eb202dc00f00b6) (ReplayFast.packedGroup 2 0x4a008c00113ad001e003880e801f001c473400d800e2982005c00714d50026020806900030034000801900e900060038011001e0034001801900121bcc00d800113522aa4208800b1509000600381d90b46000400e89a7002a1b34033401d807e001c37981690d9e01543d180048037001c00480190006)) (q (ReplayFast.packedGroup 1 0x3401281850086051c00780171ca10016001800100220204002883d030a043c04440058022020401280d7002600140008bf11189004e06b801108aa) (ReplayFast.packedGroup 0 0xc804100020014003800900020014001800b0ba2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28312 : (runProg 6 (evenMask 217) (s28312,get4 s28312 0) p28312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h38 h64 h68 h76 h79 h80 h84 h90 h93 h100 h102 h107 h112 h116 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s28312 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4842 u76 76) u100 100) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1123,Z5627,Z1123,Z1123⟩,⟨Z2247,(R Z6719 u68 68),Z2247,Z2247⟩,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z309 7),Z5019,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1375,(R (R Z5800 u107 107) u112 112),Z1375,Z1375⟩,⟨(R (R (R Z2450 u79 79) u107 107) u112 112),(R Z6865 u68 68),(R (R (R Z2450 u79 79) u107 107) u112 112),(R (R (R Z2450 u79 79) u107 107) u112 112)⟩,Z3564⟩,⟨⟨Z555,Z5288,Z555,Z555⟩,⟨(R u38 Z1723 38),(R Z6064 u28 28),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2766,(R Z7252 u28 28),Z2766,Z2766⟩,Z3859⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R (R Z5512 u29 29) u93 93) u107 107),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u7 Z1990 7),Z6422,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z7623,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4405 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4875 u76 76) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1149 7),(R (R Z5678 u100 100) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R Z6747 u68 68),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,Z3337⟩,⟨⟨(R u7 Z340 7),(R Z5040 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5831,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2541 121),(R Z6961 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3644⟩,⟨⟨(R Z650 u93 93),(R (R Z5418 u29 29) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1788,Z6148,Z1788,Z1788⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7491 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3881⟩,⟨⟨(R u20 Z926 20),(R (R (R Z5531 u29 29) u93 93) u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2024,Z6478,Z2024,Z2024⟩,⟨(R u57 Z3022 57),Z7705,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4925 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1206 u56 56),(R Z5704 u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2323,(R Z6797 u68 68),Z2323,Z2323⟩,Z3388⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5228 u29 29) u93 93) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1604 u79 79),(R Z5960 u68 68),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2596,Z7086,Z2596,Z2596⟩,Z3719⟩,⟨⟨(R u80 Z693 80),(R Z5452 u100 100),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1836,Z6232,Z1836,Z1836⟩,⟨(R u120 Z2860 120),(R Z7527 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4030 u76 76)⟩,⟨⟨Z1027,(R (R (R Z5559 u29 29) u93 93) u112 112),Z1027,Z1027⟩,⟨(R u121 Z2128 121),(R Z6551 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7750 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4739 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4967 u29 29) u93 93) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5774,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6835 u68 68),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3445⟩,⟨⟨Z484,(R Z5257 u100 100),Z484,Z484⟩,⟨(R Z1654 u128 128),(R Z6006 u68 68),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2649 116),Z7145,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3782⟩,⟨⟨(R u1 Z817 1),Z5482,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1922 u102 102),(R Z6362 u28 28),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z2939 57),Z7584,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4342 u112 112)⟩,⟨⟨Z1088,(R (R Z5579 u29 29) u93 93),Z1088,Z1088⟩,⟨Z2185,Z6632,Z2185,Z2185⟩,⟨(R u62 Z3191 62),Z7808,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4808 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4859 u76 76) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1127,Z5652,Z1127,Z1127⟩,⟨Z2251,(R Z6726 u68 68),Z2251,Z2251⟩,Z3256⟩,⟨⟨(R u71 Z321 71),(R Z5023 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1385,(R Z5810 u107 107),Z1385,Z1385⟩,⟨Z2459,(R Z6874 u68 68),Z2459,Z2459⟩,Z3570⟩,⟨⟨(R Z570 u28 28),(R Z5293 u112 112),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u38 Z1729 38),Z6080,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2771,Z7265,Z2771,Z2771⟩,Z3863⟩,⟨⟨Z897,(R (R Z5516 u29 29) u93 93),Z897,Z897⟩,⟨(R u7 Z1996 7),Z6432,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2960 121),(R Z7651 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4418 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4879 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1165 71),(R Z5685 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R Z6754 u28 28) u68 68),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,Z3352⟩,⟨⟨(R u71 Z363 71),Z5052,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5842 u112 112),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u121 Z2548 121),(R Z6993 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3658⟩,⟨⟨Z661,(R (R (R Z5424 u29 29) u93 93) u112 112),Z661,Z661⟩,⟨(R (R Z1815 u100 100) u107 107),Z6168,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2839,Z7507,Z2839,Z2839⟩,(R (R Z3918 u29 29) u93 93)⟩,⟨⟨(R Z966 u84 84),(R (R Z5545 u29 29) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z2043 38),Z6500,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u57 Z3032 57),Z7719,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4636⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4933,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1223 120),(R Z5757 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2342,(R Z6802 u68 68),Z2342,Z2342⟩,Z3417⟩,⟨⟨(R u65 Z427 65),(R (R Z5233 u29 29) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5976 u68 68),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2611,Z7096,Z2611,Z2611⟩,Z3754⟩,⟨⟨(R u7 Z719 7),Z5467,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1844 u52 52),Z6252,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2869,Z7539,Z2869,Z2869⟩,Z4084⟩,⟨⟨(R Z1049 u29 29),(R (R Z5564 u29 29) u93 93),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2159 u58 58),(R Z6568 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u116 Z3106 116),(R Z7755 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4975 u29 29) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1353,Z5781,Z1353,Z1353⟩,⟨(R u126 Z2384 126),(R (R Z6842 u28 28) u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3503⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5273,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1689 65),(R Z6014 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2694 116),Z7154,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3801⟩,⟨⟨(R u65 Z840 65),(R Z5488 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1927 38),Z6374,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u57 Z2943 57),(R Z7591 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R (R Z4374 u29 29) u93 93) u100 100)⟩,⟨⟨Z1103,(R (R Z5586 u29 29) u93 93),Z1103,Z1103⟩,⟨Z2194,Z6639,Z2194,Z2194⟩,⟨(R u126 Z3199 126),Z7824,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R (R (R Z4817 u29 29) u76 76) u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4864 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1135 7),(R Z5667 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2255,(R Z6735 u68 68),Z2255,Z2255⟩,(R Z3260 u128 128)⟩,⟨⟨(R u71 Z328 71),(R Z5028 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1391,(R Z5817 u112 112),Z1391,Z1391⟩,⟨(R (R Z2479 u16 16) u64 64),Z6893,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3610⟩,⟨⟨(R Z620 u29 29),Z5298,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6100,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u62 Z2781 62),Z7278,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3873⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5522 u29 29) u93 93) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2012 71),Z6452,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2964 121),(R Z7688 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4486 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4887 u76 76) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1172 71),(R (R Z5691 u100 100) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2299,(R Z6760 u68 68),Z2299,Z2299⟩,Z3373⟩,⟨⟨(R u71 Z370 71),Z5214,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1579 u29 29),(R Z5849 u112 112),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2560,(R Z7000 u28 28),Z2560,Z2560⟩,Z3677⟩,⟨⟨(R u80 Z682 80),(R (R Z5429 u29 29) u93 93),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1820,Z6188,Z1820,Z1820⟩,⟨(R u120 Z2852 120),Z7515,(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R (R (R Z3994 u29 29) u76 76) u93 93)⟩,⟨⟨(R u20 Z971 20),(R (R Z5550 u29 29) u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2083,Z6516,Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R Z7737 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4658 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4956,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1235,Z5764,Z1235,Z1235⟩,⟨Z2348,(R Z6810 u68 68),Z2348,Z2348⟩,Z3427⟩,⟨⟨Z440,(R Z5248 u100 100),Z440,Z440⟩,⟨(R u80 Z1635 80),(R Z5988 u68 68),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2634 u52 52),Z7103,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3760⟩,⟨⟨(R u7 Z725 7),(R Z5473 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1888,Z6268,Z1888,Z1888⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7553,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R (R Z4200 u29 29) u93 93)⟩,⟨⟨Z1072,(R (R (R Z5568 u29 29) u93 93) u112 112),Z1072,Z1072⟩,⟨Z2164,Z6592,Z2164,Z2164⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7763 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4776 u76 76)⟩⟩,⟨⟨⟨Z268,(R Z4992 u100 100),Z268,Z268⟩,⟨Z1361,(R (R Z5789 u107 107) u112 112),Z1361,Z1361⟩,⟨Z2402,(R (R Z6847 u28 28) u68 68),Z2402,Z2402⟩,Z3515⟩,⟨⟨Z519,(R Z5279 u107 107),Z519,Z519⟩,⟨(R u65 Z1698 65),(R Z6028 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2723,Z7204,Z2723,Z2723⟩,Z3824⟩,⟨⟨(R u65 Z849 65),Z5494,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1937 38),Z6386,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z2947 57),(R Z7596 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4392 u29 29) u93 93)⟩,⟨⟨Z1107,(R Z5597 u100 100),Z1107,Z1107⟩,⟨Z2209,Z6664,Z2209,Z2209⟩,(R u126 Z3208 126),(R (R (R Z4821 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4869 u76 76) u107 107) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1143 7),(R (R Z5672 u100 100) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2259,(R Z6740 u68 68),Z2259,Z2259⟩,Z3323⟩,⟨⟨Z334,Z5034,Z334,Z334⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5824,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2512 57),Z6911,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3616⟩,⟨⟨Z632,Z5306,Z632,Z632⟩,⟨Z1765,Z6128,Z1765,Z1765⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7322 u28 28),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3877⟩,⟨⟨Z917,(R (R (R Z5526 u29 29) u93 93) u100 100),Z917,Z917⟩,⟨(R u71 Z2019 71),Z6466,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,(R Z7692 u28 28),Z3018,Z3018⟩,(R Z4510 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4893 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1183 20),(R Z5697 u100 100),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2313,(R Z6793 u68 68),Z2313,Z2313⟩,Z3382⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5223 u29 29) u93 93) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1597,Z5868,Z1597,Z1597⟩,⟨(R Z2585 u58 58),(R Z7043 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3712⟩,⟨⟨(R u80 Z689 80),(R (R Z5445 u100 100) u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1827,Z6208,Z1827,Z1827⟩,⟨(R u120 Z2856 120),(R Z7522 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R Z5554 u29 29) u93 93) u107 107),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u121 Z2115 121),(R Z6536 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),(R Z7744 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4702⟩⟩,⟨⟨⟨Z163,Z4960,Z163,Z163⟩,⟨(R u121 Z1277 121),(R Z5769 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2358 62),(R Z6818 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3437⟩,⟨⟨(R u26 Z457 26),(R Z5252 u100 100),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨Z1643,(R Z5998 u68 68),Z1643,Z1643⟩,⟨(R u116 Z2643 116),(R Z7130 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3775⟩,⟨⟨(R (R u80 (R (R Z807 u76 76) u79 79) 80) u112 112),(R Z5477 u107 107),(R (R u80 (R (R Z807 u76 76) u79 79) 80) u112 112),(R (R u80 (R (R Z807 u76 76) u79 79) 80) u112 112)⟩,⟨Z1914,Z6284,Z1914,Z1914⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7568 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,Z4240⟩,⟨⟨Z1076,(R (R Z5573 u29 29) u93 93),Z1076,Z1076⟩,⟨Z2175,Z6610,Z2175,Z2175⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7799,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R Z4804 u76 76) u107 107)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z5000 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1368,(R Z5794 u107 107),Z1368,Z1368⟩,⟨Z2425,(R Z6858 u68 68),Z2425,Z2425⟩,Z3528⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z5284 u107 107),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R u65 Z1704 65),Z6048,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2738,(R Z7217 u28 28),Z2738,Z2738⟩,Z3840⟩,⟨⟨(R u65 Z856 65),Z5502,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1981 7),Z6408,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),Z7608,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4400 u29 29) u93 93)⟩,⟨⟨Z1116,(R (R Z5618 u107 107) u112 112),Z1116,Z1116⟩,⟨Z2243,Z6680,Z2243,Z2243⟩,Z3229,(R Z4830 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4843 u76 76) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1124,(R Z5632 u112 112),Z1124,Z1124⟩,⟨Z2248,(R Z6720 u68 68),Z2248,Z2248⟩,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z317 7),Z5020,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1377,(R Z5802 u107 107),Z1377,Z1377⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z6866 u68 68),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3566⟩,⟨⟨Z561,Z5290,Z561,Z561⟩,⟨(R u38 Z1724 38),Z6068,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2767,(R Z7253 u28 28),Z2767,Z2767⟩,Z3860⟩,⟨⟨(R u20 Z877 20),(R (R Z5513 u29 29) u93 93),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1992 7),Z6424,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z7636,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4406 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4876 u76 76) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1158 71),(R (R Z5679 u100 100) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R Z6750 u68 68),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,Z3339⟩,⟨⟨(R u7 Z341 7),(R Z5041 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1541 126),Z5834,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2542 121),Z6978,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3645⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R (R Z5419 u29 29) u93 93) u100 100),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1790,Z6152,Z1790,Z1790⟩,⟨(R u126 Z2816 126),Z7494,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3882⟩,⟨⟨Z943,(R (R (R Z5542 u29 29) u93 93) u107 107),Z943,Z943⟩,⟨Z2030,Z6484,Z2030,Z2030⟩,⟨(R u57 Z3029 57),Z7708,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4603 u107 107)⟩⟩,⟨⟨⟨Z88,Z4927,Z88,Z88⟩,⟨(R u120 Z1212 120),(R Z5707 u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2332,(R Z6799 u68 68),Z2332,Z2332⟩,Z3390⟩,⟨⟨(R u65 Z421 65),(R (R Z5229 u29 29) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1605 u79 79) u93 93),(R Z5964 u68 68),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R u116 Z2598 116),Z7088,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3733⟩,⟨⟨Z695,(R Z5453 u100 100),Z695,Z695⟩,⟨(R Z1839 u52 52),Z6240,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2862,(R Z7528 u28 28),Z2862,Z2862⟩,(R Z4042 u76 76)⟩,⟨⟨(R Z1044 u29 29),(R (R Z5560 u29 29) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2131 u107 107),(R Z6552 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7751 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4971 u29 29) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5775,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2367 62),(R (R Z6839 u28 28) u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3446⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5268 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1659,(R Z6008 u68 68),Z1659,Z1659⟩,⟨Z2658,Z7146,Z2658,Z2658⟩,Z3783⟩,⟨⟨(R u1 Z823 1),Z5483,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1923,(R Z6363 u28 28),Z1923,Z1923⟩,⟨(R u57 Z2940 57),(R Z7588 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4346⟩,⟨⟨(R Z1098 u30 30),(R (R Z5580 u29 29) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2186,Z6634,Z2186,Z2186⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7809,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,(R Z4809 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4861 u76 76) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,(R (R Z5663 u100 100) u107 107),Z1128,Z1128⟩,⟨Z2252,(R Z6727 u68 68),Z2252,Z2252⟩,Z3257⟩,⟨⟨(R u71 Z322 71),(R Z5024 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1388,(R Z5812 u107 107),Z1388,Z1388⟩,⟨(R Z2475 u64 64),(R Z6875 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3572⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5294 u112 112),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1746,Z6082,Z1746,Z1746⟩,⟨Z2772,Z7266,Z2772,Z2772⟩,Z3864⟩,⟨⟨Z909,(R (R Z5517 u29 29) u93 93),Z909,Z909⟩,⟨(R u7 Z1997 7),Z6434,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z7674,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4420 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4882 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1167 71),(R Z5686 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6756 u68 68),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3353⟩,⟨⟨(R u71 Z364 71),(R (R Z5208 u29 29) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1553,(R Z5843 u112 112),Z1553,Z1553⟩,⟨(R u121 Z2550 121),(R Z6995 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3663⟩,⟨⟨(R u80 Z679 80),(R (R Z5425 u29 29) u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6172,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2842,Z7508,Z2842,Z2842⟩,(R Z3939 u107 107)⟩,⟨⟨(R Z967 u84 84),(R (R Z5546 u29 29) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2048,Z6502,Z2048,Z2048⟩,⟨(R u57 Z3033 57),Z7723,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4648⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4935,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1224 120),(R Z5759 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2344,(R Z6803 u68 68),Z2344,Z2344⟩,Z3422⟩,⟨⟨(R u65 Z428 65),(R (R Z5234 u29 29) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5980 u68 68),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z7097 u28 28),Z2613,Z2613⟩,Z3756⟩,⟨⟨(R u7 Z720 7),Z5468,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1871,(R Z6256 u28 28),Z1871,Z1871⟩,⟨Z2877,Z7542,Z2877,Z2877⟩,(R Z4088 u107 107)⟩,⟨⟨Z1053,(R (R Z5565 u29 29) u93 93),Z1053,Z1053⟩,⟨(R Z2161 u58 58),Z6576,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u116 Z3117 116),(R Z7758 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R (R Z4772 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4977 u29 29) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1358,Z5782,Z1358,Z1358⟩,⟨(R u126 Z2393 126),(R (R Z6843 u28 28) u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3509⟩,⟨⟨Z503,Z5275,Z503,Z503⟩,⟨(R u65 Z1692 65),(R Z6015 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7158,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3805⟩,⟨⟨(R u65 Z843 65),(R Z5489 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z1928 38),Z6380,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z2944 57),(R Z7592 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z4376 u29 29) u93 93) u100 100)⟩,⟨⟨Z1104,(R (R Z5589 u100 100) u107 107),Z1104,Z1104⟩,⟨Z2196,Z6644,Z2196,Z2196⟩,⟨(R u126 Z3204 126),Z7827,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R (R Z4818 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4866 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1137 7),(R Z5668 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2256,(R Z6737 u68 68),Z2256,Z2256⟩,(R Z3261 u128 128)⟩,⟨⟨(R u71 Z329 71),(R Z5029 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1392,(R Z5819 u112 112),Z1392,Z1392⟩,⟨(R (R Z2480 u16 16) u64 64),Z6895,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3611⟩,⟨⟨Z621,Z5299,Z621,Z621⟩,⟨(R (R Z1761 u100 100) u102 102),Z6116,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7283,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3874⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z5523 u29 29) u93 93) u100 100) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),(R Z6456 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7689 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4888 u76 76) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1174 71),(R (R Z5692 u100 100) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2304,(R Z6761 u68 68),Z2304,Z2304⟩,Z3375⟩,⟨⟨Z387,(R Z5215 u112 112),Z387,Z387⟩,⟨Z1584,(R Z5852 u112 112),Z1584,Z1584⟩,⟨(R (R Z2581 u52 52) u58 58),Z7012,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3689⟩,⟨⟨Z683,(R (R Z5430 u29 29) u93 93),Z683,Z683⟩,⟨Z1822,Z6192,Z1822,Z1822⟩,⟨(R u120 Z2853 120),Z7516,(R u120 Z2853 120),(R u120 Z2853 120)⟩,(R (R (R Z3996 u29 29) u76 76) u93 93)⟩,⟨⟨(R u20 Z973 20),(R (R (R Z5551 u29 29) u93 93) u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u57 Z2086 57),Z6518,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),(R Z7741 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4666 u112 112)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4957 u107 107),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5766,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u62 Z2351 62),(R Z6811 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3430⟩,⟨⟨(R u26 Z446 26),(R (R Z5249 u100 100) u107 107),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1637,(R (R Z5990 u28 28) u68 68),Z1637,Z1637⟩,⟨(R Z2637 u52 52),Z7121,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3762⟩,⟨⟨(R u80 Z798 80),(R (R Z5474 u107 107) u112 112),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1897,Z6272,Z1897,Z1897⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7557,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z4224⟩,⟨⟨(R Z1073 u93 93),(R (R (R Z5570 u29 29) u93 93) u112 112),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2166,Z6600,Z2166,Z2166⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7765 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4778 u76 76)⟩⟩,⟨⟨⟨Z287,(R (R Z4995 u100 100) u112 112),Z287,Z287⟩,⟨(R Z1363 u28 28),(R Z5790 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2404,(R Z6852 u68 68),Z2404,Z2404⟩,Z3519⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5280 u107 107),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u65 Z1700 65),Z6040,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2729,(R Z7205 u28 28),Z2729,Z2729⟩,Z3830⟩,⟨⟨(R u65 Z851 65),Z5495,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1945 38),Z6392,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7601,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R (R (R Z4393 u29 29) u93 93) u112 112)⟩,⟨⟨Z1108,Z5611,Z1108,Z1108⟩,⟨Z2210,Z6672,Z2210,Z2210⟩,(R u126 Z3209 126),(R (R (R Z4822 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4870 u76 76) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1145 7),(R (R (R Z5673 u100 100) u107 107) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2260,(R Z6741 u68 68),Z2260,Z2260⟩,Z3326⟩,⟨⟨(R u7 Z335 7),Z5035,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5826,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2518 57),Z6912,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3619⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z5308,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1768,(R Z6132 u28 28),Z1768,Z1768⟩,⟨(R u126 Z2803 126),(R Z7354 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3878⟩,⟨⟨(R u20 Z921 20),(R (R (R Z5527 u29 29) u93 93) u100 100),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u71 Z2021 71),Z6468,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3019 57),(R Z7693 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4560⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4894 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1193 20),(R Z5700 u100 100),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2316,(R Z6794 u68 68),Z2316,Z2316⟩,Z3384⟩,⟨⟨(R u1 Z404 1),(R (R Z5225 u29 29) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5871,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R Z2586 u52 52) u58 58),Z7082,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3713⟩,⟨⟨(R u80 Z690 80),(R (R Z5447 u100 100) u112 112),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1829,Z6212,Z1829,Z1829⟩,⟨(R u120 Z2857 120),(R Z7524 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4020 u76 76)⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R Z5555 u29 29) u93 93) u107 107),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u121 Z2117 121),(R Z6543 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3069 u107 107),(R Z7745 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩,Z4706⟩⟩,⟨⟨⟨Z194,Z4961,Z194,Z194⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5770 u112 112),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 Z2360 62),(R (R Z6829 u28 28) u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3439⟩,⟨⟨(R u26 Z459 26),(R Z5253 u100 100),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u80 Z1644 80),(R Z6000 u68 68),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2645 116),(R Z7132 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3776⟩,⟨⟨(R (R u80 (R Z808 u79 79) 80) u112 112),(R Z5479 u107 107),(R (R u80 (R Z808 u79 79) 80) u112 112),(R (R u80 (R Z808 u79 79) 80) u112 112)⟩,⟨(R Z1919 u102 102),Z6292,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7578 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R (R Z4316 u29 29) u93 93)⟩,⟨⟨Z1077,(R (R Z5575 u29 29) u93 93),Z1077,Z1077⟩,⟨Z2177,Z6614,Z2177,Z2177⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7800,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4805 u76 76)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z5001 u100 100),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1369,(R Z5795 u107 107),Z1369,Z1369⟩,⟨Z2427,(R Z6859 u68 68),Z2427,Z2427⟩,Z3531⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R Z5285 u112 112),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1706,Z6052,Z1706,Z1706⟩,⟨Z2740,Z7223,Z2740,Z2740⟩,Z3841⟩,⟨⟨Z859,Z5505,Z859,Z859⟩,⟨(R u7 Z1984 7),(R Z6410 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),Z7613,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4402 u29 29) u93 93)⟩,⟨⟨Z1118,(R Z5619 u107 107),Z1118,Z1118⟩,⟨Z2244,Z6688,Z2244,Z2244⟩,Z3230,(R Z4832 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4844 u76 76) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1125,(R Z5636 u112 112),Z1125,Z1125⟩,⟨Z2249,(R Z6723 u68 68),Z2249,Z2249⟩,Z3254⟩,⟨⟨(R u71 Z318 71),(R Z5021 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1378,(R Z5806 u107 107),Z1378,Z1378⟩,⟨(R (R (R Z2452 u79 79) u107 107) u112 112),(R Z6869 u68 68),(R (R (R Z2452 u79 79) u107 107) u112 112),(R (R (R Z2452 u79 79) u107 107) u112 112)⟩,Z3568⟩,⟨⟨(R (R Z567 u16 16) u28 28),Z5291,(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨Z1726,Z6070,Z1726,Z1726⟩,⟨Z2769,(R Z7254 u28 28),Z2769,Z2769⟩,Z3861⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R (R Z5514 u29 29) u93 93) u112 112),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u7 Z1993 7),Z6428,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),Z7639,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4408 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4877 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1161 71),(R (R Z5680 u100 100) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z6751 u68 68),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3341⟩,⟨⟨(R u7 Z344 7),Z5043,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1542 126),Z5837,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2544 121),Z6985,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3651⟩,⟨⟨Z652,(R (R (R Z5422 u29 29) u93 93) u107 107),Z652,Z652⟩,⟨(R (R Z1813 u100 100) u107 107),Z6155,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2825,Z7497,Z2825,Z2825⟩,Z3883⟩,⟨⟨Z958,(R (R Z5543 u29 29) u93 93),Z958,Z958⟩,⟨Z2035,Z6492,Z2035,Z2035⟩,⟨(R u57 Z3030 57),Z7713,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4929,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 Z1217 120),(R (R Z5754 u107 107) u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2334,(R Z6800 u68 68),Z2334,Z2334⟩,Z3412⟩,⟨⟨(R u65 Z422 65),(R (R Z5230 u29 29) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1606,(R Z5968 u68 68),Z1606,Z1606⟩,⟨(R u116 Z2599 116),Z7090,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3735⟩,⟨⟨Z703,(R Z5464 u107 107),Z703,Z703⟩,⟨(R Z1842 u52 52),Z6244,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2865,(R Z7530 u28 28),Z2865,Z2865⟩,Z4064⟩,⟨⟨Z1046,(R (R Z5561 u29 29) u93 93),Z1046,Z1046⟩,⟨Z2136,(R Z6554 u28 28),Z2136,Z2136⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7753 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4972 u29 29) u93 93) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1341,Z5777,Z1341,Z1341⟩,⟨(R u62 (R u38 Z2368 38) 62),(R (R Z6840 u28 28) u68 68),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3447⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5271,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u1 Z1663 1),(R Z6010 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,Z7147,Z2665,Z2665⟩,Z3786⟩,⟨⟨(R u1 Z828 1),Z5484,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u38 Z1925 38),(R Z6364 u28 28),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u57 Z2941 57),(R Z7589 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4350⟩,⟨⟨(R Z1101 u30 30),(R (R Z5582 u29 29) u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2187,Z6636,Z2187,Z2187⟩,⟨(R u126 Z3197 126),Z7814,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R (R (R Z4814 u29 29) u76 76) u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4862 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1129,(R (R Z5665 u100 100) u112 112),Z1129,Z1129⟩,⟨Z2253,(R Z6731 u68 68),Z2253,Z2253⟩,(R Z3258 u128 128)⟩,⟨⟨(R u71 Z325 71),(R Z5025 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1389,(R Z5813 u107 107),Z1389,Z1389⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6878 u68 68),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3579⟩,⟨⟨Z599,(R Z5296 u112 112),Z599,Z599⟩,⟨Z1758,Z6084,Z1758,Z1758⟩,⟨(R u62 Z2777 62),Z7267,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3866⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5519 u29 29) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),Z6440,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z7682,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4883 u76 76) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1169 71),(R (R Z5687 u100 100) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2295,(R Z6757 u68 68),Z2295,Z2295⟩,Z3359⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5210 u100 100),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1560,(R Z5845 u112 112),Z1560,Z1560⟩,⟨(R u121 Z2551 121),(R Z6996 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3672⟩,⟨⟨(R u80 Z680 80),(R (R Z5426 u29 29) u93 93),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1817 u107 107),Z6180,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2848 u56 56),(R Z7512 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z3976 u76 76)⟩,⟨⟨(R Z968 u84 84),(R (R Z5547 u29 29) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2055 u56 56),Z6508,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3034 57),(R Z7733 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4952 u29 29) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u120 Z1228 120),(R Z5760 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2345,(R Z6805 u68 68),Z2345,Z2345⟩,Z3424⟩,⟨⟨(R u65 Z430 65),Z5241,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1633,(R Z5984 u68 68),Z1633,Z1633⟩,⟨Z2629,Z7100,Z2629,Z2629⟩,Z3758⟩,⟨⟨(R u7 Z722 7),Z5469,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u38 Z1876 38),Z6260,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7547,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z4092⟩,⟨⟨Z1056,(R (R (R Z5566 u29 29) u93 93) u112 112),Z1056,Z1056⟩,⟨(R Z2162 u58 58),Z6580,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3120 u128 128),(R Z7759 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4774 u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z4978 u29 29) u93 93),Z247,Z247⟩,⟨Z1359,Z5784,Z1359,Z1359⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6844 u28 28) u68 68),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3510⟩,⟨⟨Z514,(R Z5277 u107 107),Z514,Z514⟩,⟨(R u65 Z1694 65),(R Z6016 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7163,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3806⟩,⟨⟨(R u65 Z845 65),(R Z5490 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1931 38),Z6382,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z2945 57),(R Z7593 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4384 u29 29) u93 93)⟩,⟨⟨Z1105,(R (R Z5591 u100 100) u112 112),Z1105,Z1105⟩,⟨Z2198,Z6652,Z2198,Z2198⟩,⟨(R u126 Z3206 126),Z7829,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R (R (R Z4819 u29 29) u76 76) u93 93) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4867 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1139 7),(R Z5670 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2257,(R (R Z6738 u28 28) u68 68),Z2257,Z2257⟩,Z3319⟩,⟨⟨(R u71 Z332 71),Z5030,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1393,(R Z5821 u112 112),Z1393,Z1393⟩,⟨Z2507,Z6896,Z2507,Z2507⟩,Z3613⟩,⟨⟨(R Z623 u29 29),Z5301,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R Z1762 u100 100),Z6120,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u62 Z2790 62),(R Z7310 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3875⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5524 u29 29) u93 93) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2016 71),Z6460,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7690 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4498 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4889 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1175 71),(R Z5694 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2308,(R (R Z6769 u28 28) u68 68),Z2308,Z2308⟩,Z3376⟩,⟨⟨(R u1 Z389 1),Z5216,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1586,Z5856,Z1586,Z1586⟩,⟨(R (R Z2582 u52 52) u58 58),Z7039,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3696⟩,⟨⟨Z684,Z5439,Z684,Z684⟩,⟨Z1823,(R Z6196 u28 28),Z1823,Z1823⟩,⟨(R u120 Z2854 120),Z7517,(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u20 Z976 20),(R (R (R (R Z5552 u29 29) u93 93) u107 107) u112 112),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u57 Z2089 57),Z6524,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3055 121),(R Z7742 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4958,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5767,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u62 Z2354 62),(R Z6813 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3433⟩,⟨⟨(R u26 Z452 26),(R Z5250 u100 100),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u80 Z1638 80),(R (R Z5992 u28 28) u68 68),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2638 u52 52),Z7124,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3763⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R Z5475 u107 107),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1909,Z6276,Z1909,Z1909⟩,⟨(R u120 Z2914 120),Z7560,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4227 u112 112)⟩,⟨⟨(R Z1074 u93 93),(R (R (R Z5571 u29 29) u93 93) u112 112),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2171,Z6602,Z2171,Z2171⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7767 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4782 u76 76)⟩⟩,⟨⟨⟨Z290,(R Z4996 u100 100),Z290,Z290⟩,⟨(R Z1364 u28 28),(R Z5791 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2407,(R Z6856 u68 68),Z2407,Z2407⟩,Z3522⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z5281 u107 107),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R u65 Z1701 65),Z6046,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2732,Z7211,Z2732,Z2732⟩,Z3833⟩,⟨⟨(R u65 Z853 65),Z5498,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1950 38),Z6400,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u121 Z2949 121),Z7605,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4395 u29 29) u93 93) u112 112)⟩,⟨⟨Z1112,Z5613,Z1112,Z1112⟩,⟨Z2213,Z6674,Z2213,Z2213⟩,(R (R u126 Z3210 126) u128 128),(R (R (R Z4824 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4871 u76 76) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1146 7),(R (R Z5674 u100 100) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2261,(R Z6743 u68 68),Z2261,Z2261⟩,Z3328⟩,⟨⟨(R u7 Z337 7),(R Z5036 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5827,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2522 57),(R Z6949 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3620⟩,⟨⟨(R Z647 u79 79),Z5309,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1773,Z6136,Z1773,Z1773⟩,⟨(R u126 Z2807 126),(R Z7357 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3879⟩,⟨⟨(R u20 Z922 20),(R (R (R Z5528 u29 29) u93 93) u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2022 71),Z6472,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),(R Z7696 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4570⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4897 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1194 20),(R Z5701 u100 100),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2318,(R Z6795 u68 68),Z2318,Z2318⟩,Z3385⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5226 u29 29) u93 93) u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1602 u79 79) u93 93),(R Z5954 u68 68),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R u116 Z2589 116),Z7084,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3715⟩,⟨⟨(R u80 Z691 80),(R Z5448 u100 100),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1831,Z6216,Z1831,Z1831⟩,⟨(R u120 Z2858 120),(R Z7525 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R Z5557 u29 29) u93 93) u107 107),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u121 Z2119 121),(R Z6544 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R Z7748 u28 28),Z3071,Z3071⟩,Z4707⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4962,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5772 u112 112),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6832 u68 68),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3441⟩,⟨⟨Z462,(R Z5254 u100 100),Z462,Z462⟩,⟨(R u80 Z1646 80),(R Z6002 u68 68),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2646 116),(R Z7133 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3778⟩,⟨⟨(R (R u80 (R (R Z809 u76 76) u79 79) 80) u112 112),(R Z5480 u107 107),(R (R u80 (R (R Z809 u76 76) u79 79) 80) u112 112),(R (R u80 (R (R Z809 u76 76) u79 79) 80) u112 112)⟩,⟨(R Z1920 u102 102),Z6352,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R u120 Z2928 120) u128 128),Z7581,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R Z4322 u100 100)⟩,⟨⟨Z1079,(R (R Z5576 u29 29) u93 93),Z1079,Z1079⟩,⟨Z2180,Z6620,Z2180,Z2180⟩,⟨(R u62 Z3181 62),Z7803,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4806 u76 76) u112 112)⟩⟩,⟨⟨⟨(R Z297 u102 102),Z5015,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1372,(R (R Z5796 u107 107) u112 112),Z1372,Z1372⟩,⟨Z2441,(R Z6860 u68 68),Z2441,Z2441⟩,Z3550⟩,⟨⟨Z548,Z5286,Z548,Z548⟩,⟨Z1712,Z6056,Z1712,Z1712⟩,⟨Z2755,Z7244,Z2755,Z2755⟩,Z3854⟩,⟨⟨Z864,(R (R (R Z5509 u29 29) u93 93) u100 100),Z864,Z864⟩,⟨(R u7 Z1986 7),(R Z6412 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2954 121),Z7614,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4403 u29 29) u93 93)⟩,⟨⟨Z1119,(R Z5623 u107 107),Z1119,Z1119⟩,⟨Z2245,Z6708,Z2245,Z2245⟩,Z3231,(R (R Z4839 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4847 u76 76) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1126,Z5639,Z1126,Z1126⟩,⟨Z2250,(R Z6725 u68 68),Z2250,Z2250⟩,Z3255⟩,⟨⟨(R u71 Z319 71),(R (R Z5022 u107 107) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1384,(R Z5809 u107 107),Z1384,Z1384⟩,⟨(R (R Z2453 u79 79) u107 107),(R Z6870 u68 68),(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,Z3569⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5292 u112 112),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1727,Z6076,Z1727,Z1727⟩,⟨Z2770,(R Z7256 u28 28),Z2770,Z2770⟩,Z3862⟩,⟨⟨(R u26 Z882 26),(R (R Z5515 u29 29) u93 93),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1995 7),Z6430,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),(R Z7648 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4416 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4878 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1163 71),(R Z5683 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z6753 u68 68),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3351⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5046,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u126 Z1546 126),(R Z5838 u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2547 121),Z6988,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3656⟩,⟨⟨Z657,(R (R Z5423 u29 29) u93 93),Z657,Z657⟩,⟨(R Z1814 u100 100),Z6160,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2836,(R Z7502 u28 28),Z2836,Z2836⟩,Z3886⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5544 u29 29) u93 93) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z2041 38),(R Z6496 u28 28),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u57 Z3031 57),Z7714,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4930 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1222,(R Z5756 u107 107),Z1222,Z1222⟩,⟨Z2336,(R Z6801 u68 68),Z2336,Z2336⟩,Z3413⟩,⟨⟨(R u65 Z424 65),(R (R Z5231 u29 29) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5974 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2602 116),Z7091,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3738⟩,⟨⟨(R u7 Z716 7),(R Z5466 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1843 u52 52),Z6248,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2866,Z7535,Z2866,Z2866⟩,(R Z4076 u100 100)⟩,⟨⟨(R Z1047 u29 29),(R (R Z5562 u29 29) u93 93),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z2157 u58 58),(R Z6560 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u116 Z3105 116),(R Z7754 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4973 u29 29) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1352,Z5778,Z1352,Z1352⟩,⟨(R u126 Z2380 126),(R (R Z6841 u28 28) u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3501⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5272,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u1 Z1672 1),(R Z6012 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7153,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3789⟩,⟨⟨(R u1 Z830 1),Z5486,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u38 Z1926 38),Z6370,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u57 Z2942 57),(R Z7590 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4364⟩,⟨⟨(R Z1102 u30 30),(R (R Z5583 u29 29) u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2188,Z6638,Z2188,Z2188⟩,⟨(R u126 Z3198 126),Z7823,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R (R Z4816 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4863 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1132 7),(R Z5666 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2254,(R Z6734 u68 68),Z2254,Z2254⟩,(R Z3259 u128 128)⟩,⟨⟨(R u71 Z326 71),(R Z5027 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1390,(R Z5816 u107 107),Z1390,Z1390⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6880 u68 68),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3608⟩,⟨⟨Z606,(R Z5297 u112 112),Z606,Z606⟩,⟨(R (R Z1759 u100 100) u102 102),Z6092,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z7273,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3868⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5520 u29 29) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2010 71),Z6448,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),Z7684,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4884 u76 76) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1171 71),(R (R Z5688 u100 100) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2297,(R Z6759 u68 68),Z2297,Z2297⟩,Z3372⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z5212,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1574 u29 29),(R Z5848 u112 112),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2556,(R Z6997 u28 28),Z2556,Z2556⟩,Z3675⟩,⟨⟨(R u80 Z681 80),(R (R Z5427 u29 29) u93 93),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1819,Z6184,Z1819,Z1819⟩,⟨(R Z2850 u56 56),Z7514,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z3990 u76 76)⟩,⟨⟨Z969,(R (R Z5549 u29 29) u93 93),Z969,Z969⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6512,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u121 Z3045 121),(R Z7734 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4954 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5761 u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2346,(R (R Z6808 u28 28) u68 68),Z2346,Z2346⟩,Z3425⟩,⟨⟨(R u65 Z431 65),Z5243,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1634,(R Z5986 u68 68),Z1634,Z1634⟩,⟨Z2632,Z7102,Z2632,Z2632⟩,Z3759⟩,⟨⟨(R u7 Z723 7),Z5471,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u38 Z1879 38),Z6264,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u120 Z2908 120),Z7548,(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R Z4096 u112 112)⟩,⟨⟨(R Z1070 u93 93),(R (R (R Z5567 u29 29) u93 93) u112 112),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2163,Z6584,Z2163,Z2163⟩,⟨Z3124,(R Z7760 u28 28),Z3124,Z3124⟩,(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4985,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1360,Z5788,Z1360,Z1360⟩,⟨Z2401,(R (R Z6845 u28 28) u68 68),Z2401,Z2401⟩,Z3512⟩,⟨⟨Z515,(R (R Z5278 u107 107) u112 112),Z515,Z515⟩,⟨(R u65 Z1695 65),(R Z6020 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7202,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3823⟩,⟨⟨(R u65 Z847 65),(R Z5492 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u38 Z1936 38),Z6384,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u57 Z2946 57),(R Z7594 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4390 u29 29) u93 93)⟩,⟨⟨Z1106,(R Z5596 u100 100),Z1106,Z1106⟩,⟨Z2207,Z6656,Z2207,Z2207⟩,⟨(R u126 Z3207 126),Z7843,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R (R Z4820 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4868 u76 76) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1141 7),(R Z5671 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2258,(R Z6739 u68 68),Z2258,Z2258⟩,Z3322⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z5032,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1427,(R Z5822 u112 112),Z1427,Z1427⟩,⟨(R u57 Z2509 57),Z6909,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3615⟩,⟨⟨(R Z625 u29 29),Z5302,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1764 u100 100) u102 102),Z6124,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7316,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3876⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z5525 u29 29) u93 93) u100 100) u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z6462,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7691 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4890 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1182,(R Z5696 u100 100),Z1182,Z1182⟩,⟨Z2310,(R Z6775 u68 68),Z2310,Z2310⟩,Z3378⟩,⟨⟨(R u1 Z392 1),Z5218,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1588,Z5859,Z1588,Z1588⟩,⟨(R (R Z2584 u52 52) u58 58),Z7040,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3708⟩,⟨⟨Z686,(R Z5444 u100 100),Z686,Z686⟩,⟨Z1825,Z6200,Z1825,Z1825⟩,⟨(R u120 Z2855 120),Z7518,(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R Z4012 u76 76)⟩,⟨⟨(R u20 Z982 20),(R (R (R Z5553 u29 29) u93 93) u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u57 Z2095 57),Z6532,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3057 121),(R Z7743 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4670 u112 112)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4959 u112 112),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u121 Z1276 121),(R Z5768 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6814 u68 68),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3434⟩,⟨⟨(R u26 Z456 26),(R (R Z5251 u100 100) u112 112),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u80 Z1640 80),(R Z5996 u68 68),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2642 116),(R Z7129 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3764⟩,⟨⟨(R (R u80 (R (R Z806 u76 76) u79 79) 80) u112 112),(R Z5476 u107 107),(R (R u80 (R (R Z806 u76 76) u79 79) 80) u112 112),(R (R u80 (R (R Z806 u76 76) u79 79) 80) u112 112)⟩,⟨Z1911,Z6280,Z1911,Z1911⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7563,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,Z4232⟩,⟨⟨(R Z1075 u93 93),(R (R Z5572 u29 29) u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2173,Z6604,Z2173,Z2173⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7798,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R Z4801 u76 76) u100 100)⟩⟩,⟨⟨⟨Z294,(R Z4997 u100 100),Z294,Z294⟩,⟨(R Z1365 u28 28),(R Z5792 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2413,(R Z6857 u68 68),Z2413,Z2413⟩,Z3524⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5283 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1703 65),Z6047,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,Z7216,Z2735,Z2735⟩,Z3835⟩,⟨⟨(R u65 Z854 65),Z5501,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1977,Z6404,Z1977,Z1977⟩,⟨(R u121 Z2951 121),Z7607,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4396 u29 29) u93 93) u112 112)⟩,⟨⟨Z1113,(R Z5617 u107 107),Z1113,Z1113⟩,⟨Z2242,Z6675,Z2242,Z2242⟩,Z3211,(R (R (R Z4825 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4874 u76 76) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1148 7),(R (R Z5676 u100 100) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2262,(R Z6744 u68 68),Z2262,Z2262⟩,Z3333⟩,⟨⟨(R u7 Z338 7),(R Z5037 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5830,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 Z2538 121),Z6955,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3642⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z5312,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1787,Z6144,Z1787,Z1787⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7358 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3880⟩,⟨⟨(R u20 Z924 20),(R (R (R Z5530 u29 29) u93 93) u100 100),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u71 Z2023 71),Z6476,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3021 57),Z7701,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4594 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4922,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1199 20),(R Z5703 u100 100),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2320,(R (R Z6796 u28 28) u68 68),Z2320,Z2320⟩,Z3386⟩,⟨⟨(R u65 Z415 65),(R (R Z5227 u29 29) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1603 u79 79) u93 93),(R Z5956 u68 68),(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨(R u116 Z2590 116),(R Z7085 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3716⟩,⟨⟨(R u80 Z692 80),(R Z5449 u100 100),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1833,Z6224,Z1833,Z1833⟩,⟨(R u120 Z2859 120),(R Z7526 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R Z4026 u76 76)⟩,⟨⟨Z1023,(R (R (R Z5558 u29 29) u93 93) u107 107),Z1023,Z1023⟩,⟨(R u121 Z2126 121),(R Z6548 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7749 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4964,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5773 u112 112),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2364 62),(R Z6834 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3443⟩,⟨⟨Z473,(R Z5256 u100 100),Z473,Z473⟩,⟨(R u80 Z1649 80),(R Z6004 u68 68),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2647 116),(R Z7134 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3780⟩,⟨⟨Z811,(R Z5481 u112 112),Z811,Z811⟩,⟨(R Z1921 u102 102),Z6356,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z2938 57),Z7583,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4334 u107 107)⟩,⟨⟨Z1082,(R (R Z5577 u29 29) u93 93),Z1082,Z1082⟩,⟨Z2183,Z6628,Z2183,Z2183⟩,⟨(R u62 Z3182 62),Z7804,(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R Z4807 u76 76)⟩⟩,⟨⟨⟨(R Z298 u102 102),Z5017,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1373,(R (R Z5798 u107 107) u112 112),Z1373,Z1373⟩,⟨(R (R (R Z2449 u79 79) u107 107) u112 112),(R Z6864 u68 68),(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R (R Z2449 u79 79) u107 107) u112 112)⟩,Z3563⟩,⟨⟨Z550,Z5287,Z550,Z550⟩,⟨Z1714,Z6060,Z1714,Z1714⟩,⟨Z2761,(R Z7250 u28 28),Z2761,Z2761⟩,Z3858⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R (R Z5511 u29 29) u93 93),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u7 Z1987 7),Z6416,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),Z7619,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4404 u29 29) u93 93)⟩,⟨⟨Z1121,(R Z5625 u112 112),Z1121,Z1121⟩,⟨Z2246,(R Z6717 u68 68),Z2246,Z2246⟩,(R Z3232 u64 64),(R (R (R Z4840 u76 76) u100 100) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28312 ok28312)
