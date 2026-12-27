import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s40275 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008900880973791239) (lf 972886378143219782) (lf 57349)) (node (lf 11476967587) (lf 8412634126500250615852) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 1130493675819008012) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 91262015455240) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1400971) (lf 1008908580441292858) (lf 1400971) (lf 1400971)) (node (lf 102266125508746) (lf 8855464075059188760628) (lf 102266125508746) (lf 102266125508746)) (node (lf 5167939596) (lf 1130534358420930582) (lf 5167939596) (lf 5167939596)) (node (lf 7584153648) (lf 855760899175301132) (lf 7584153648) (lf 7584153648))) (node (node (lf 14161207443) (lf 1008926172627337306) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 8486484160886587736122) (lf 12148170915) (lf 12148170915)) (node (lf 48384216547348) (lf 1130500274633703462) (lf 48384216547348) (lf 48384216547348)) (node (lf 17248952545) (lf 7969849206241004863510) (lf 17248952545) (lf 17248952545))) (node (node (lf 15944730714125) (lf 8043600157037493141532) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 8855473099850629562452) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338139) (lf 1130514569895690302) (lf 6510338139) (lf 6510338139)) (node (lf 3244351) (lf 999900283486847014) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597573) (lf 918833289358835764) (lf 1597573) (lf 1597573)) (node (lf 12148056227) (lf 8855464070661142249516) (lf 12148056227) (lf 12148056227)) (node (lf 15369543875) (lf 134699570495500) (lf 15369543875) (lf 15369543875)) (node (lf 1108016365720617126) (lf 891803990382395400) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112710479093893) (lf 981890281211904064) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577741) (lf 8265006136212335362102) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 134705073340442) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 8781415867995595816972) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670547) (lf 1035951068658057312) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098979476296319140) (lf 9150503900445091135552) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6375923735) (lf 138001058709546) (lf 6375923735) (lf 6375923735)) (node (lf 3211529) (lf 909820588183601178) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 8265060165114212745244) (lf 4228128799) (lf 4228128799)) (node (lf 4362592311) (lf 8855473106447699329120) (lf 4362592311) (lf 4362592311)) (node (lf 1008928926708908190) (lf 1130514570432561222) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3318163) (lf 7453277332776530870314) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 837769590141796363) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 8264979113515059462196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6912794691) (lf 1103490770289606676) (lf 6912794691) (lf 6912794691)) (node (lf 7382581290) (lf 12348882952) (lf 7382581290) (lf 7382581290))) (node (node (lf 1187975) (lf 954875280248963148) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 8265123229802647207990) (lf 1450033) (lf 1450033)) (node (lf 1843407) (lf 1103489671583268896) (lf 1843407) (lf 1843407)) (node (lf 2039929) (lf 765693303332225044) (lf 2039929) (lf 2039929))) (node (node (lf 10671546515) (lf 1080990363466727526) (lf 10671546515) (lf 10671546515)) (node (lf 100617327796375) (lf 8855464081656258527296) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885013) (lf 1130507971886301232) (lf 16711885013) (lf 16711885013)) (node (lf 3195157) (lf 8191093047033168429088) (lf 3195157) (lf 3195157))) (node (node (lf 35736342749213) (lf 8486529180390187106332) (lf 35736342749213) (lf 35736342749213)) (node (lf 105015844192414) (lf 134701180551176) (lf 105015844192414) (lf 105015844192414)) (node (lf 1859683) (lf 1130534362850115672) (lf 1859683) (lf 1859683)) (node (lf 810733704162213916) (lf 855780693203468336) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 319495) (lf 1026920779927552054) (lf 319495) (lf 319495)) (node (lf 11812520100) (lf 8043735278220454035508) (lf 11812520100) (lf 11812520100)) (node (lf 6107553867) (lf 1103478675795738646) (lf 6107553867) (lf 6107553867)) (node (lf 909415) (lf 6051198665889813790732) (lf 909415) (lf 909415))) (node (node (lf 10805715085) (lf 1008922871206674439) (lf 10805715085) (lf 10805715085)) (node (lf 12953460881) (lf 7822284280641524072506) (lf 12953460881) (lf 12953460881)) (node (lf 6107603027) (lf 1103486373316771876) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 8781650059574266019860) (lf 2056413) (lf 2056413))) (node (node (lf 972878685320429716) (lf 8412490002516081475612) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 136902151184567) (lf 8486529206778466173004) (lf 136902151184567) (lf 136902151184567)) (node (lf 1126021967399051474) (lf 134703463465030) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3227941) (lf 1071957877390688292) (lf 3227941) (lf 3227941))) (node (node (lf 12953329821) (lf 8043600165833586163756) (lf 12953329821) (lf 12953329821)) (node (lf 1153027620231119024) (lf 138002265882632) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 55531981545509) (lf 855760899175186440) (lf 55531981545509) (lf 55531981545509)) (node (lf 1035913683047514123) (lf 1071967774337515594) (lf 1035913683047514123) (lf 1035913683047514123))))) (node (node (node (node (lf 548869) (lf 1035922479140667399) (lf 1071967769371410506) (lf 548869)) (node (lf 12013854883) (lf 8265096202707324796972) (lf 12013854883) (lf 12013854883)) (node (lf 46734412128323) (lf 1130500272888872972) (lf 46734412128323) (lf 46734412128323)) (node (lf 495452590436827174) (lf 108856348983304) (lf 495452590436827174) (lf 495452590436827174))) (node (node (lf 42333143965709) (lf 1080966172666970123) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131685) (lf 9150666023434607001652) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 137999849668634) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 6272613637970259607564) (lf 811091) (lf 811091))) (node (node (lf 46731190509587) (lf 1035947767908483083) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282388627) (lf 8486511182484352008250) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 1103489671985922086) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 8191327228716233981974) (lf 3162371) (lf 3162371))) (node (node (lf 15944663597068) (lf 8855256896282189807644) (lf 15944663597068) (lf 15944663597068)) (node (lf 32438948806682) (lf 8486511200076538052698) (lf 32438948806682) (lf 32438948806682)) (node (lf 6510338127) (lf 1130525565012131902) (lf 6510338127) (lf 6510338127)) (node (lf 3195205) (lf 8781505954281794551846) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597575) (lf 1008905281637974068) (lf 1597575) (lf 1597575)) (node (lf 12148121765) (lf 9150666019036560490540) (lf 12148121765) (lf 12148121765)) (node (lf 14295867589) (lf 137998641610772) (lf 14295867589) (lf 14295867589)) (node (lf 66528037642343) (lf 792726996127137800) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7527046280383705464964) (lf 1026926277217255488) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062944631225090188) (lf 7822338321638029361206) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695943) (lf 138004682096666) (lf 1695943) (lf 1695943)) (node (lf 1859795) (lf 8781442889593360089100) (lf 1859795) (lf 1859795))) (node (node (lf 14295474325) (lf 1080987065200279648) (lf 14295474325) (lf 14295474325)) (node (lf 1098979476296204436) (lf 8855392024062220468288) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 51682550005782) (lf 1130512369530224682) (lf 51682550005782) (lf 51682550005782)) (node (lf 3326217) (lf 104465953177626) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 8265096193911231774748) (lf 6375596059) (lf 6375596059)) (node (lf 4228341815) (lf 9150621013826612281444) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018337) (lf 134703462809670) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342697) (lf 891813892698193962) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4630683653) (lf 918834388870463542) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 7822284277342989189172) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503777987) (lf 1103503964429336596) (lf 15503777987) (lf 15503777987)) (node (lf 16175177901) (lf 972881979022753800) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695883) (lf 1008918473160097803) (lf 1695883) (lf 1695883)) (node (lf 62126769446957) (lf 9150566945342316298294) (lf 62126769446957) (lf 62126769446957)) (node (lf 1974477) (lf 1103492970118201376) (lf 1974477) (lf 1974477)) (node (lf 8121024600) (lf 1071938082556821524) (lf 8121024600) (lf 8121024600))) (node (node (lf 10805764245) (lf 1117019159478976523) (lf 10805764245) (lf 10805764245)) (node (lf 135801968320663) (lf 9150666030031676768320) (lf 135801968320663) (lf 135801968320663)) (node (lf 2040025) (lf 1103492971191943216) (lf 2040025) (lf 2040025)) (node (lf 3293463) (lf 909828290536620064) (lf 3293463) (lf 3293463))) (node (node (lf 53330676293649) (lf 9150666010240467468316) (lf 53330676293649) (lf 53330676293649)) (node (lf 4362584112) (lf 134701583253512) (lf 4362584112) (lf 4362584112)) (node (lf 843875) (lf 1130534363252768862) (lf 843875) (lf 843875)) (node (lf 837755301926486044) (lf 891817192172601406) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1630343) (lf 1035927979182309430) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 8855392017465150701620) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 1103486372377247766) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192058063) (lf 828743704692031500) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1319057) (lf 1026937269984591883) (lf 1319057) (lf 1319057)) (node (lf 1080969475564863632) (lf 8486367067296275890234) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 680003) (lf 1130512369127571492) (lf 680003) (lf 680003)) (node (lf 2007277) (lf 8191075027137100775446) (lf 2007277) (lf 2007277))) (node (node (lf 32437539397651) (lf 6715425576528734748700) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953526453) (lf 9150621000632472748108) (lf 12953526453) (lf 12953526453)) (node (lf 15101305051) (lf 134704671424600) (lf 15101305051) (lf 15101305051)) (node (lf 3260711) (lf 7969849213937586257956) (lf 3260711) (lf 3260711))) (node (node (lf 123708011454621) (lf 8855256905078282829868) (lf 123708011454621) (lf 123708011454621)) (node (lf 1597507) (lf 16442523656) (lf 1597507) (lf 1597507)) (node (lf 55531914428452) (lf 82465117093896) (lf 55531914428452) (lf 55531914428452)) (node (lf 1080949681804935196) (lf 122058139566174) (lf 1080949681804935196) (lf 1080949681804935196))))) (node (node (node (node (lf 286739) (lf 1116987274648551468) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 9150539918246993887276) (lf 1351717) (lf 1351717)) (node (lf 55530505150469) (lf 1103489670241091596) (lf 55530505150469) (lf 55530505150469)) (node (lf 135805726941383) (lf 101165807435784) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 42334217805837) (lf 1116994970222805003) (lf 42334217805837) (lf 42334217805837)) (node (lf 26391299309604) (lf 8264979114614571089974) (lf 26391299309604) (lf 26391299309604)) (node (lf 13758931085) (lf 134702925594650) (lf 13758931085) (lf 13758931085)) (node (lf 2023669) (lf 7010501415318493364236) (lf 2023669) (lf 2023669))) (node (node (lf 46732801187861) (lf 1117012562409111559) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 8855464078357723643962) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 1130514568285077542) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227907) (lf 101165807435802) (lf 3227907) (lf 3227907))) (node (node (lf 87971467526284) (lf 8412553052910864777244) (lf 87971467526284) (lf 87971467526284)) (node (lf 137451705688234) (lf 8855464095949909688410) (lf 137451705688234) (lf 137451705688234)) (node (lf 6376087631) (lf 1103490773510832196) (lf 6376087631) (lf 6376087631)) (node (lf 3293511) (lf 909818391173873702) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 1035926877187244043) (lf 1335443) (lf 1335443)) (node (lf 15369412773) (lf 8264961099116549947444) (lf 15369412773) (lf 15369412773)) (node (lf 14295801989) (lf 1130494775867523092) (lf 14295801989) (lf 14295801989)) (node (lf 1621361844068098150) (lf 909820588183601160) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 385041) (lf 1035933474257109003) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 8855355989767643299894) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 1130494776672829472) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 1071957875780075532) (lf 2040053) (lf 2040053))) (node (node (lf 99516339626117) (lf 1035953265466703883) (lf 99516339626117) (lf 99516339626117)) (node (lf 30239992635415) (lf 8486484164185122619456) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120967257) (lf 1130525563669954602) (lf 8120967257) (lf 8120967257)) (node (lf 3260685) (lf 891817184522125338) (lf 3260685) (lf 3260685))) (node (node (lf 10805829783) (lf 9150539909450900865052) (lf 10805829783) (lf 10805829783)) (node (lf 106115691405495) (lf 137998104625160) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510280736) (lf 1103503968053215306) (lf 6510280736) (lf 6510280736)) (node (lf 3219847) (lf 7305766430581369323562) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 954863185889493046) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298467) (lf 8486367063997741006900) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564253893) (lf 137998775828502) (lf 14564253893) (lf 14564253893)) (node (lf 1080994217999302828) (lf 999907975236206600) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 927828394321723526) (lf 1035940073810214988) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 11216124826914795126800) (lf 9150593966940080570422) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16174915729) (lf 1130525562998865952) (lf 16174915729) (lf 16174915729)) (node (lf 1153058410315284664) (lf 8781370836397368541204) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14563942551) (lf 1117024657037197323) (lf 14563942551) (lf 14563942551)) (node (lf 9076626847213796245654) (lf 8855392030659290234956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 1130525564072607792) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 8191327234213792120864) (lf 3277083) (lf 3277083))) (node (node (lf 10625756967207516225552) (lf 7822230229749414133804) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691389105) (lf 16443179016) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 675616911396012040) (lf 15369789635) (lf 15369789635)) (node (lf 954848888546885643) (lf 1071961177267748926) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 145136138895364) (lf 1116992772475125814) (lf 145136138895364) (lf 145136138895364)) (node (lf 3959791659) (lf 8486484157588052852788) (lf 3959791659) (lf 3959791659)) (node (lf 981897982156300426) (lf 1103490770423824406) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16108085454) (lf 7453151215494289850380) (lf 16108085454) (lf 16108085454))) (node (node (lf 1812111379) (lf 1035944471856726100) (lf 1812111379) (lf 1812111379)) (node (lf 3557187619) (lf 9150503897146556252218) (lf 3557187619) (lf 3557187619)) (node (lf 14295916691) (lf 1103503965503078436) (lf 14295916691) (lf 14295916691)) (node (lf 7449862207) (lf 8781442895090918227990) (lf 7449862207) (lf 7449862207))) (node (node (lf 50031738707987) (lf 8264952078723155656732) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622837) (lf 9150566961834990714964) (lf 16711622837) (lf 16711622837)) (node (lf 15101305045) (lf 16443179112) (lf 15101305045) (lf 15101305045)) (node (lf 3195179) (lf 828755801064947750) (lf 3195179) (lf 3195179))) (node (node (lf 1335331) (lf 9150422824656682041388) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 1103463281961631756) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260004) (lf 101165136265224) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 810742500255236140) (lf 7969885257028256448574) (lf 810742500255236140) (lf 810742500255236140))))) (node (node (node (node (lf 1106053) (lf 819754097556504628) (lf 1106053) (lf 1106053)) (node (lf 55528894275589) (lf 8412724198492798189612) (lf 55528894275589) (lf 55528894275589)) (node (lf 11953940565910645915652) (lf 1130514566540247052) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1108016365720846534) (lf 855774093314916360) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000834017453136398098442) (lf 954868679756480523) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390292645) (lf 9150422830154240180278) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 138001997414426) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 828755799320117260) (lf 2007219) (lf 2007219))) (node (node (lf 10537312403) (lf 1026943867054456839) (lf 10537312403) (lf 10537312403)) (node (lf 29140413874196) (lf 9150666026733141884986) (lf 29140413874196) (lf 29140413874196)) (node (lf 6376071191) (lf 134701315325990) (lf 6376071191) (lf 6376071191)) (node (lf 3293443) (lf 101166210138138) (lf 3293443) (lf 3293443))) (node (node (lf 990879889489035404) (lf 8265006121918684200988) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 35738356244527) (lf 9150666044325327929434) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025195679) (lf 134703328591940) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260747) (lf 999890383721447462) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1089541) (lf 1116991671687872519) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 9150404814656219037748) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 138001058529300) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449698347) (lf 104465953177608) (lf 7449698347) (lf 7449698347))) (node (node (lf 647199) (lf 1080969473014235200) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 8412670160794827784246) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 134702523744288) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 8191210129628363997196) (lf 16712130791) (lf 16712130791))) (node (node (lf 7822230220957683957892) (lf 1117018059967332359) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 30239925518358) (lf 8486511185782886891584) (lf 30239925518358) (lf 30239925518358)) (node (lf 136904298930389) (lf 1130534359763107882) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244303) (lf 1071965570347876378) (lf 3244303) (lf 3244303))) (node (node (lf 14966579351) (lf 8412724189696705167388) (lf 14966579351) (lf 14966579351)) (node (lf 864796144299327646) (lf 16441884680) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101304993) (lf 1130534361910591562) (lf 15101304993) (lf 15101304993)) (node (lf 136348502523915) (lf 8781505956480817807402) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 882795696851353733) (lf 1008906381418037302) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12416589991) (lf 8412634130898297126964) (lf 12416589991) (lf 12416589991)) (node (lf 1663051) (lf 1103473178237517846) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 1071978764487606280) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473613) (lf 1117004865827602443) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 8855473083357955145782) (lf 11879686289) (lf 11879686289)) (node (lf 16175079569) (lf 1130496975964553252) (lf 16175079569) (lf 16175079569)) (node (lf 2056411) (lf 8781442893991406600212) (lf 2056411) (lf 2056411))) (node (node (lf 14564139157) (lf 7084324429206577840156) (lf 14564139157) (lf 14564139157)) (node (lf 12416639157) (lf 8412724216084984234060) (lf 12416639157) (lf 12416639157)) (node (lf 51683154018330) (lf 1130534360165761072) (lf 51683154018330) (lf 51683154018330)) (node (lf 3244321) (lf 7010555471708161441828) (lf 3244321) (lf 3244321))) (node (node (lf 12953329823) (lf 8855247897879028072492) (lf 12953329823) (lf 12953329823)) (node (lf 141300197744801) (lf 134703328296968) (lf 141300197744801) (lf 141300197744801)) (node (lf 1035953273856082082) (lf 747674506507681800) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 1008892084880637963) (lf 999907981276201030) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 221195) (lf 954865384912748602) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 8486511179185817124916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 1103503964563554326) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913457) (lf 8781316788803793485836) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659219) (lf 1117009264881107028) (lf 10134659219) (lf 10134659219)) (node (lf 3959840803) (lf 8855392020763685584954) (lf 3959840803) (lf 3959840803)) (node (lf 1744981) (lf 1130534359360454692) (lf 1744981) (lf 1744981)) (node (lf 7382745150) (lf 972878684648833046) (lf 7382745150) (lf 7382745150))) (node (node (lf 85232590957989897410068490) (lf 6863008536317934354460) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 9150593983432754987092) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 1103489673596534846) (lf 14832803997) (lf 14832803997)) (node (lf 3211569) (lf 8781442903887011250214) (lf 3211569) (lf 3211569))) (node (node (lf 2886000675) (lf 8412580083304722071596) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 137998104739852) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 972859988789870600) (lf 1892455) (lf 1892455)) (node (lf 918828891043889196) (lf 8781650082664010203198) (lf 918828891043889196) (lf 918828891043889196)))))) (node (node (node (node (node (lf 90117) (lf 1008900880973791243) (lf 8781623065464292442182) (lf 90117)) (node (lf 12013838499) (lf 8486421102795223040044) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 1130494775330652172) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365607) (lf 93461307146248) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1663115) (lf 1026922978950807610) (lf 1663115) (lf 1663115)) (node (lf 837764100167843978) (lf 9150611980239078457396) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13758980293) (lf 134700912082970) (lf 13758980293) (lf 13758980293)) (node (lf 17248952559) (lf 909804095509053452) (lf 17248952559) (lf 17248952559))) (node (node (lf 945853788350218387) (lf 1026940568519524363) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12148170899) (lf 8855419042361449857082) (lf 12148170899) (lf 12148170899)) (node (lf 46734747664404) (lf 138001058676774) (lf 46734747664404) (lf 46734747664404)) (node (lf 17248952513) (lf 8191210135125922136086) (lf 17248952513) (lf 17248952513))) (node (node (lf 18143888187405) (lf 8264961085922410414108) (lf 18143888187405) (lf 18143888187405)) (node (lf 34088820293674) (lf 9150621005030519259220) (lf 34088820293674) (lf 34088820293674)) (node (lf 6510338127) (lf 1103500668712976446) (lf 6510338127) (lf 6510338127)) (node (lf 3277119) (lf 101166210678822) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1138823) (lf 954862086109429812) (lf 1138823) (lf 1138823)) (node (lf 15369281699) (lf 9150611975841031946284) (lf 15369281699) (lf 15369281699)) (node (lf 117111747289283) (lf 1103512759985618956) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 909818389160312840) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552966797) (lf 1008911878707740736) (lf 112711552966797) (lf 112711552966797)) (node (lf 792728653582860428) (lf 8412580088802280210486) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731143) (lf 138003608223770) (lf 7449731143) (lf 7449731143)) (node (lf 2056419) (lf 7010555458514021908492) (lf 2056419) (lf 2056419))) (node (node (lf 117110136283283) (lf 1035951066443415563) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296319124) (lf 8265096213702441074752) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51682952757318) (lf 1103486373719425066) (lf 51682952757318) (lf 51682952757318)) (node (lf 3227913) (lf 1071950177184858138) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 8412634117704157593628) (lf 6375612447) (lf 6375612447)) (node (lf 4362592303) (lf 9150621011627589025888) (lf 4362592303) (lf 4362592303)) (node (lf 123160269275294) (lf 1103500669249847366) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211625) (lf 7969786166841337839658) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2483134469) (lf 837769595577647158) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 8486340042399976734772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6912860231) (lf 1130512368053829652) (lf 6912860231) (lf 6912860231)) (node (lf 6577274922) (lf 130854232637448) (lf 6577274922) (lf 6577274922))) (node (node (lf 1302673) (lf 954875280517398604) (lf 1302673) (lf 1302673)) (node (lf 35737416622125) (lf 8412697182392592056374) (lf 35737416622125) (lf 35737416622125)) (node (lf 1974479) (lf 1130511269347491872) (lf 1974479) (lf 1974479)) (node (lf 8121024600) (lf 101165002080276) (lf 8121024600) (lf 8121024600))) (node (node (lf 12282159251) (lf 1080990361923141643) (lf 12282159251) (lf 12282159251)) (node (lf 105015642742935) (lf 9150611986836148224064) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 1103489672657010736) (lf 16711950553) (lf 16711950553)) (node (lf 3162391) (lf 8781415878990712094752) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293663) (lf 8855464061865049227292) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 137999715434504) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 134705073422430) (lf 6913040483) (lf 6913040483)) (node (lf 819740903148535836) (lf 8781541988576371720240) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 581639) (lf 1035927976698888199) (lf 581639) (lf 581639)) (node (lf 12349391012) (lf 8265096207105371308084) (lf 12349391012) (lf 12349391012)) (node (lf 6107521091) (lf 1130500273559961622) (lf 6107521091) (lf 6107521091)) (node (lf 7449927759) (lf 6124985642184786214924) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456909) (lf 1008922873824018516) (lf 11879456909) (lf 11879456909)) (node (lf 16174817457) (lf 8043645209526441345082) (lf 16174817457) (lf 16174817457)) (node (lf 5704933443) (lf 1130507971080994852) (lf 5704933443) (lf 5704933443)) (node (lf 2105589) (lf 765694402843852822) (lf 2105589) (lf 2105589))) (node (node (lf 118759605059732) (lf 8486276978811053899804) (lf 118759605059732) (lf 118759605059732)) (node (lf 1515703) (lf 8855464088253328293964) (lf 1515703) (lf 1515703)) (node (lf 1126021967399051466) (lf 138001998348358) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3162407) (lf 7231979450987862016036) (lf 3162407) (lf 3162407))) (node (node (lf 15100813469) (lf 8264961094718503436332) (lf 15100813469) (lf 15100813469)) (node (lf 1153027620231119008) (lf 134704670638088) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 57731139018789) (lf 999876089398525960) (lf 57731139018789) (lf 57731139018789)) (node (lf 1035913685531148316) (lf 999917876880851032) (lf 1035913685531148316) (lf 1035913685531148316))))) (node (node (node (node (lf 548871) (lf 1035922481624170540) (lf 8781650096957661364312) (lf 548871)) (node (lf 12013887651) (lf 8412670155297269645356) (lf 12013887651) (lf 12013887651)) (node (lf 55530505150531) (lf 134702523580428) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143526599) (lf 111055640674312) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 42334217707533) (lf 1080966174479351866) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055131661) (lf 7084387493895012302902) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871693) (lf 138000118136858) (lf 130305886871693) (lf 130305886871693)) (node (lf 811059) (lf 828750301761896460) (lf 811059) (lf 811059))) (node (node (lf 46732801122323) (lf 1035947770391609434) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824099) (lf 8855446063959214129210) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834406084) (lf 1130511269750145062) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3187075) (lf 972859989864153110) (lf 3187075) (lf 3187075))) (node (node (lf 17594132365324) (lf 9150404801462079504412) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015911276715) (lf 8855446081551400173658) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338079) (lf 134702925938750) (lf 6510338079) (lf 6510338079)) (node (lf 3162439) (lf 7453376409769309945894) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 1008905281906409524) (lf 1204363) (lf 1204363)) (node (lf 11611185285) (lf 7527091336166825705524) (lf 11611185285) (lf 11611185285)) (node (lf 15369609413) (lf 1103472078591655956) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642341) (lf 101166478606344) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7527046286980976582794) (lf 1026926274868150283) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693858444) (lf 8265060179407863906358) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1827023) (lf 1103472079396962336) (lf 1827023) (lf 1827023)) (node (lf 1859763) (lf 855785093665898508) (lf 1859763) (lf 1859763))) (node (node (lf 12147925125) (lf 1117015861950873696) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 9150539929242110165056) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1130514568553513002) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 111063023042586) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 8412670146501176623132) (lf 4228112407) (lf 4228112407)) (node (lf 4228341791) (lf 9150666049822886068324) (lf 4228341791) (lf 4228341791)) (node (lf 6510329944) (lf 1103512763877933126) (lf 6510329944) (lf 6510329944)) (node (lf 3285391) (lf 999900283755282474) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 954863182198259719) (lf 4630814725) (lf 4630814725)) (node (lf 12282290339) (lf 8043645206227906461748) (lf 12282290339) (lf 12282290339)) (node (lf 15503843527) (lf 134700107366420) (lf 15503843527) (lf 15503843527)) (node (lf 15906676941) (lf 999903577189629960) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302663) (lf 1008918476045942860) (lf 1302663) (lf 1302663)) (node (lf 62125695672337) (lf 8412724203990356328502) (lf 62125695672337) (lf 62125695672337)) (node (lf 1679505) (lf 1130514567882424352) (lf 1679505) (lf 1679505)) (node (lf 141303956299993) (lf 6272613642368306118676) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12416376981) (lf 1117019160754192486) (lf 12416376981) (lf 12416376981)) (node (lf 7010591510958326464662) (lf 8265096220299510841420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 1130514568956166192) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 101165808025632) (lf 3162395) (lf 3162395))) (node (node (lf 10625612834976808796176) (lf 6715425585324827770924) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362584096) (lf 138000118136840) (lf 4362584096) (lf 4362584096)) (node (lf 811075) (lf 134706147213416) (lf 811075) (lf 811075)) (node (lf 864776894657298443) (lf 909831590682116158) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 1188959098322862084) (lf 1080963975187660854) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3154485291) (lf 9150539922645040398388) (lf 3154485291) (lf 3154485291)) (node (lf 120410416439491) (lf 1130507970141470742) (lf 120410416439491) (lf 120410416439491)) (node (lf 131957436235982) (lf 7010429357724455305228) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1450129) (lf 1026937272601968724) (lf 1450129) (lf 1450129)) (node (lf 1466419) (lf 8855301948771138011194) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 1103492970386636836) (lf 6107586627) (lf 6107586627)) (node (lf 2007261) (lf 7305658333195195957270) (lf 2007261) (lf 2007261))) (node (node (lf 50029725442067) (lf 7527082315773431414812) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953526453) (lf 9150666036628746534988) (lf 12953526453) (lf 12953526453)) (node (lf 14832853205) (lf 138003206307928) (lf 14832853205) (lf 14832853205)) (node (lf 3309863) (lf 8191210142822503530532) (lf 3309863) (lf 3309863))) (node (node (lf 12953329809) (lf 9150404810258172526636) (lf 12953329809) (lf 12953329809)) (node (lf 4765294659) (lf 16845176840) (lf 4765294659) (lf 4765294659)) (node (lf 57181383196708) (lf 720658405899026440) (lf 57181383196708) (lf 57181383196708)) (node (lf 1116978478555529244) (lf 1071978769453793374) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 548883) (lf 1116987273641295883) (lf 548883) (lf 548883)) (node (lf 29140078338083) (lf 8265123224305089069100) (lf 29140078338083) (lf 29140078338083)) (node (lf 55531042021381) (lf 1103490769752735756) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805726941351) (lf 999887084514967560) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 80999653353768227677749252) (lf 1116994971498381370) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26391299309580) (lf 8412553067204515938358) (lf 26391299309580) (lf 26391299309580)) (node (lf 15906480269) (lf 138001460477978) (lf 15906480269) (lf 15906480269)) (node (lf 2056437) (lf 7453223273088327909388) (lf 2056437) (lf 2056437))) (node (node (lf 46732801122309) (lf 1117012563415990362) (lf 46732801122309) (lf 46732801122309)) (node (lf 29140413874196) (lf 9150611983537613340730) (lf 29140413874196) (lf 29140413874196)) (node (lf 9003002018649834291348) (lf 1103500667102363686) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3252619) (lf 855771894291628058) (lf 3252619) (lf 3252619))) (node (node (lf 120957017759892) (lf 9150422815860589019164) (lf 120957017759892) (lf 120957017759892)) (node (lf 137451504287914) (lf 9150612001129799385178) (lf 137451504287914) (lf 137451504287914)) (node (lf 778319) (lf 1103500669115629636) (lf 778319) (lf 778319)) (node (lf 3342663) (lf 8781559997477323096102) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 1035926879670681652) (lf 1597587) (lf 1597587)) (node (lf 15369281669) (lf 8412535051706494795828) (lf 15369281669) (lf 15369281669)) (node (lf 15369543813) (lf 1103475377126588436) (lf 15369543813) (lf 15369543813)) (node (lf 1621361844068098148) (lf 999892582073188360) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 647185) (lf 1035933476740448320) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 9150503894947532996662) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 1130496975696117792) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 7231979437793722482700) (lf 2007269) (lf 2007269))) (node (node (lf 117108525670533) (lf 1035953267949748324) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307581975) (lf 8855419045659984740416) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 134701583761450) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293453) (lf 909831583300042778) (lf 3293453) (lf 3293453))) (node (node (lf 12819112095) (lf 8265123215508996046876) (lf 12819112095) (lf 12819112095)) (node (lf 106115691405471) (lf 134700106678280) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321433) (lf 1130525565817438282) (lf 15101321433) (lf 15101321433)) (node (lf 85771235328007) (lf 7453340383171314171946) (lf 85771235328007) (lf 85771235328007)))) (node (node (node (lf 11074183301) (lf 981884783653765174) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981061849222) (lf 9150449850652492824628) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1777863) (lf 1103469879702585366) (lf 1777863) (lf 1777863)) (node (lf 1957999) (lf 1071965570347876360) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 1080976068271767563) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491191824) (lf 8486529194683838267446) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1974497) (lf 134700912672800) (lf 1974497) (lf 1974497)) (node (lf 9445854497302812229816) (lf 8191093040436098662420) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14564139159) (lf 1117024658312331376) (lf 14564139159) (lf 14564139159)) (node (lf 9076653869361651826838) (lf 9150539935839179931724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 134701986414640) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293467) (lf 828755800930730020) (lf 3293467) (lf 3293467))) (node (node (lf 10805829789) (lf 8264952087519248678956) (lf 10805829789) (lf 10805829789)) (node (lf 106115691389089) (lf 16845832200) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789603) (lf 76967558873096) (lf 15369789603) (lf 15369789603)) (node (lf 954848892238331932) (lf 107764488405060) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 145136608681990) (lf 864793387331960843) (lf 145136608681990) (lf 145136608681990)) (node (lf 32438747488291) (lf 8855419039062914973748) (lf 32438747488291) (lf 32438747488291)) (node (lf 981896882577490058) (lf 1130512368188047382) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131957436235982) (lf 7969660049559096819724) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1812127763) (lf 1080980467862077524) (lf 1812127763) (lf 1812127763)) (node (lf 3557187603) (lf 8265096210403906191418) (lf 3557187603) (lf 3557187603)) (node (lf 14698569923) (lf 1130525563267301412) (lf 14698569923) (lf 14698569923)) (node (lf 901214) (lf 855785094336987158) (lf 901214) (lf 901214))) (node (node (lf 85231410240267290920763402) (lf 8412526031313100505116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 8412724220483030745172) (lf 16711622837) (lf 16711622837)) (node (lf 15101305037) (lf 16845832296) (lf 15101305037) (lf 15101305037)) (node (lf 3244331) (lf 7305676356389798494246) (lf 3244331) (lf 3244331))) (node (node (lf 2617548835) (lf 7822284272944942678060) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1130484879725854732) (lf 13356277955) (lf 13356277955)) (node (lf 1099004218327990436) (lf 855766396733407240) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 819749699509993516) (lf 8191246185913173721150) (lf 819749699509993516) (lf 819749699509993516))))) (node (node (node (node (lf 1138821) (lf 837768496066019380) (lf 1138821) (lf 1138821)) (node (lf 10773132750418740527108) (lf 8855446056262632734764) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11953940565911115702276) (lf 1103500665357533196) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1108016365720846502) (lf 999889283538255880) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 95118293082253) (lf 954868683447631936) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 7527136373262611120182) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 134703730999322) (lf 5302214727) (lf 5302214727)) (node (lf 2056439) (lf 7010528436916257636364) (lf 2056439) (lf 2056439))) (node (node (lf 12147925139) (lf 1026943869403299936) (lf 12147925139) (lf 12147925139)) (node (lf 3557064724) (lf 8265060184905422045248) (lf 3557064724) (lf 3557064724)) (node (lf 5973270551) (lf 1103512761730449446) (lf 5973270551) (lf 5973270551)) (node (lf 3318163) (lf 855775192826560538) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 8412580074508629049372) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 8486529217773582450784) (lf 4362592315) (lf 4362592315)) (node (lf 123160269373646) (lf 1103512763743715396) (lf 123160269373646) (lf 123160269373646)) (node (lf 3293515) (lf 8781650069469870669862) (lf 3293515) (lf 3293515)))) (node (node (node (lf 872488965) (lf 1116991672695062580) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 7084387492795500675124) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182341) (lf 1103486372243030036) (lf 125908377182341) (lf 125908377182341)) (node (lf 6644391979) (lf 108863999754248) (lf 6644391979) (lf 6644391979))) (node (node (lf 647215) (lf 1116998269764829248) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 8486457137089800208438) (lf 4228243495) (lf 4228243495)) (node (lf 1695949) (lf 138001058627616) (lf 1695949) (lf 1695949)) (node (lf 16712130743) (lf 855760901994168332) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 1117018060974129252) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 8855446067257749012544) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272277) (lf 134702523875376) (lf 15101272277) (lf 15101272277)) (node (lf 3260687) (lf 1071967769371164698) (lf 3260687) (lf 3260687))) (node (node (lf 14966841503) (lf 8486511165991677591580) (lf 14966841503) (lf 14966841503)) (node (lf 105565935583414) (lf 16844537864) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101272225) (lf 1103503968992739416) (lf 15101272225) (lf 15101272225)) (node (lf 774704900767711243) (lf 8781541985277836836906) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1105927) (lf 1026920777309929479) (lf 1105927) (lf 1105927)) (node (lf 12416589989) (lf 8486421107193269551156) (lf 12416589989) (lf 12416589989)) (node (lf 5302231115) (lf 1130494776001740822) (lf 5302231115) (lf 5302231115)) (node (lf 7584210991) (lf 5534689831825006821388) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731785) (lf 1117004867103031372) (lf 2214731785) (lf 2214731785)) (node (lf 16174686381) (lf 9150620988537844842550) (lf 16174686381) (lf 16174686381)) (node (lf 1080987069697327248) (lf 1103478676735262756) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 2056379) (lf 972878684514615316) (lf 2056379) (lf 2056379))) (node (node (lf 14564139169) (lf 7527046286976412385308) (lf 14564139169) (lf 14564139169)) (node (lf 12416639157) (lf 8486511192379956658252) (lf 12416639157) (lf 12416639157)) (node (lf 50033282596890) (lf 134702926594110) (lf 50033282596890) (lf 50033282596890)) (node (lf 3277089) (lf 7969786163542802956324) (lf 3277089) (lf 3277089))) (node (node (lf 15100813471) (lf 9150395803058917769260) (lf 15100813471) (lf 15100813471)) (node (lf 106115288670369) (lf 134703462531080) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 765688905285599240) (lf 1876069) (lf 1876069)) (node (lf 1008892087766876188) (lf 108864000032838) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 352267) (lf 981886982408585274) (lf 352267) (lf 352267)) (node (lf 102815948431523) (lf 8855446060660679245876) (lf 102815948431523) (lf 102815948431523)) (node (lf 5167988804) (lf 1130525562327777302) (lf 5167988804) (lf 5167988804)) (node (lf 7584202856) (lf 675616911664529420) (lf 7584202856) (lf 7584202856))) (node (node (lf 12013707411) (lf 1117009263874179083) (lf 12013707411) (lf 12013707411)) (node (lf 3959840787) (lf 9150539925943575281722) (lf 3959840787) (lf 3959840787)) (node (lf 46734814781461) (lf 1103475378334548006) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018097) (lf 999900282413105174) (lf 17249018097) (lf 17249018097))) (node (node (lf 1286173) (lf 7084369465202851627036) (lf 1286173) (lf 1286173)) (node (lf 2039993) (lf 8486529211176512684116) (lf 2039993) (lf 2039993)) (node (lf 14832738461) (lf 1130511271360757822) (lf 14832738461) (lf 14832738461)) (node (lf 3244337) (lf 855785095410728998) (lf 3244337) (lf 3244337))) (node (node (lf 3422871587) (lf 9150449846254446313516) (lf 3422871587) (lf 3422871587)) (node (lf 13624729795) (lf 1103469879031496716) (lf 13624729795) (lf 13624729795)) (node (lf 57731273482279) (lf 999881586956746760) (lf 57731273482279) (lf 57731273482279)) (node (lf 918828891312324652) (lf 1071961172301643838) (lf 918828891312324652) (lf 918828891312324652)))))) (node (node (node (node (node (lf 155653) (lf 1008900883859898412) (lf 999907975907491910) (lf 155653)) (node (lf 15235063971) (lf 8855355984270085161004) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 1130496974353940492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 56631493189671) (lf 12348243976) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1155085) (lf 1035930175722176523) (lf 1155085) (lf 1155085)) (node (lf 102266058326154) (lf 8855473082258443518004) (lf 102266058326154) (lf 102266058326154)) (node (lf 14832738507) (lf 137999446966298) (lf 14832738507) (lf 14832738507)) (node (lf 16175194289) (lf 999876089398640652) (lf 16175194289) (lf 16175194289))) (node (node (lf 1220629) (lf 1026940571136852058) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 9150566947541339553850) (lf 12550856883) (lf 12550856883)) (node (lf 48384216432660) (lf 1103486373450989606) (lf 48384216432660) (lf 48384216432660)) (node (lf 17248821441) (lf 891795196571336726) (lf 17248821441) (lf 17248821441))) (node (node (lf 17594132414484) (lf 8412535038512355262492) (lf 17594132414484) (lf 17594132414484)) (node (lf 34088820293658) (lf 9150666041026793046100) (lf 34088820293658) (lf 34088820293658)) (node (lf 794719) (lf 1130522266477199422) (lf 794719) (lf 794719)) (node (lf 3309887) (lf 1071957877524906022) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1204359) (lf 954862086377865268) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 8855473077860397006892) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840311491) (lf 1130534357749841932) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 999890383049900040) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 6346382602072256233604) (lf 1008911876090232843) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693907620) (lf 8486367065097252634678) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449862223) (lf 16442523674) (lf 7449862223) (lf 7449862223)) (node (lf 2056403) (lf 7453277316283856453644) (lf 2056403) (lf 2056403))) (node (node (lf 10537312389) (lf 1080987064931844192) (lf 10537312389) (lf 10537312389)) (node (lf 9002839869819446395028) (lf 8412670166292385923136) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51682952757270) (lf 1130507971483648042) (lf 51682952757270) (lf 51682952757270)) (node (lf 3260681) (lf 855780690384781338) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 8486421093999130017820) (lf 2080595991) (lf 2080595991)) (node (lf 4362592287) (lf 9150666047623862812768) (lf 4362592287) (lf 4362592287)) (node (lf 122610177917086) (lf 1103503967784779846) (lf 122610177917086) (lf 122610177917086)) (node (lf 3228009) (lf 8781442906086034505770) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4630618117) (lf 864791188308672523) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 8855274923874838855732) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027736546106338197510) (lf 1103492969312894996) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177957) (lf 891817184522125320) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695889) (lf 981896874993221643) (lf 1695889) (lf 1695889)) (node (lf 62125695688749) (lf 8486484158687564480566) (lf 62125695688749) (lf 62125695688749)) (node (lf 16175079631) (lf 1103490771094913056) (lf 16175079631) (lf 16175079631)) (node (lf 991336) (lf 855765297221812244) (lf 991336) (lf 991336))) (node (node (lf 12282224791) (lf 1080990363735162982) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 8855473088855513284672) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843417) (lf 1103490772168654896) (lf 1843417) (lf 1843417)) (node (lf 3227927) (lf 882806692772347936) (lf 3227927) (lf 3227927))) (node (node (lf 35736342732817) (lf 9150611967044938924060) (lf 35736342732817) (lf 35736342732817)) (node (lf 35738356162593) (lf 134701314785288) (lf 35738356162593) (lf 35738356162593)) (node (lf 827491) (lf 138003608305758) (lf 827491) (lf 827491)) (node (lf 819740897712504843) (lf 8781560002974881234992) (lf 819740897712504843) (lf 819740897712504843)))) (node (node (node (lf 1237127) (lf 1035927978913873974) (lf 1237127) (lf 1237127)) (node (lf 12349472934) (lf 8412670159695316156468) (lf 12349472934) (lf 12349472934)) (node (lf 99739700883462732043010058) (lf 134702523662358) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 909391) (lf 6272559594774731063308) (lf 909391) (lf 909391))) (node (node (lf 1187981) (lf 1008922874092453972) (lf 1187981) (lf 1187981)) (node (lf 16174686353) (lf 8265006138411358617658) (lf 16174686353) (lf 16174686353)) (node (lf 5704933395) (lf 1103489671851704356) (lf 5704933395) (lf 5704933395)) (node (lf 2105581) (lf 855766396733440022) (lf 2105581) (lf 2105581))) (node (node (lf 118759605141654) (lf 8855211860285916020764) (lf 118759605141654) (lf 118759605141654)) (node (lf 16711622839) (lf 9150611993433217990732) (lf 16711622839) (lf 16711622839)) (node (lf 1126020867820241098) (lf 134703731900490) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3211559) (lf 7305766427282834440228) (lf 3211559) (lf 3211559))) (node (node (lf 106113677893777) (lf 8412535047308448284716) (lf 106113677893777) (lf 106113677893777)) (node (lf 1153027620231053472) (lf 134705073340424) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 57181383442500) (lf 675621309442588680) (lf 57181383442500) (lf 57181383442500)) (node (lf 1080949681536499740) (lf 118759604682840) (lf 1080949681536499740) (lf 1080949681536499740))))) (node (node (node (node (lf 286731) (lf 1080958477897957420) (lf 1071975465952804952) (lf 286731)) (node (lf 15235113123) (lf 8486457131592242069548) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 138001058463756) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 122052099129352) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 24740957888517) (lf 1116994970222804999) (lf 24740957888517) (lf 24740957888517)) (node (lf 24741897609229) (lf 7822257256844736544822) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738501) (lf 138000520839194) (lf 14832738501) (lf 14832738501)) (node (lf 679987) (lf 7010483400919983849484) (lf 679987) (lf 679987))) (node (node (lf 29139004465157) (lf 1080983764853276683) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550824083) (lf 9150593969139103825978) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406036) (lf 1103490771497566246) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195139) (lf 8781623039076013375510) (lf 3195139) (lf 3195139))) (node (node (lf 88521223348365) (lf 7084387479601361141788) (lf 88521223348365) (lf 88521223348365)) (node (lf 1126004372998078634) (lf 9150593986731289870426) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6376087631) (lf 138001460822078) (lf 6376087631) (lf 6376087631)) (node (lf 3211591) (lf 7969885243834116915238) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335435) (lf 1026919680147488820) (lf 1335435) (lf 1335435)) (node (lf 15369347237) (lf 7822239241346715402292) (lf 15369347237) (lf 15369347237)) (node (lf 13758931077) (lf 1130493676355878932) (lf 13758931077) (lf 13758931077)) (node (lf 1621357445551800420) (lf 855777391849848840) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 7527046286980775231620) (lf 1026926277485690944) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 8412634131997808754742) (lf 3288719403) (lf 3288719403)) (node (lf 1958095) (lf 1130493677161185312) (lf 1958095) (lf 1958095)) (node (lf 1728691) (lf 972878683977744396) (lf 1728691) (lf 1728691))) (node (node (lf 14295408773) (lf 1117015860944044043) (lf 14295408773) (lf 14295408773)) (node (lf 34638307680295) (lf 8265123235300205346880) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288981) (lf 1103500667370799146) (lf 6510288981) (lf 6510288981)) (node (lf 3195149) (lf 118759604551706) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 8486457122796149047324) (lf 6375596055) (lf 6375596055)) (node (lf 4228309039) (lf 9150666050922397696102) (lf 4228309039) (lf 4228309039)) (node (lf 53332622901280) (lf 1130534361642156102) (lf 53332622901280) (lf 53332622901280)) (node (lf 3252619) (lf 1071957877793341482) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 954863185621057590) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 8265006135112823734324) (lf 15503515811) (lf 15503515811)) (node (lf 1035941177349128326) (lf 137998642249748) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676909) (lf 1071961172301299720) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695879) (lf 1026932871938015243) (lf 1695879) (lf 1695879)) (node (lf 62126769446929) (lf 8486511180285328752694) (lf 62126769446929) (lf 62126769446929)) (node (lf 16175079629) (lf 1103500666699710496) (lf 16175079629) (lf 16175079629)) (node (lf 141303956054201) (lf 7010483405318030360596) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14563860629) (lf 1117024657037197319) (lf 14563860629) (lf 14563860629)) (node (lf 9076653869361651925158) (lf 8412670172889455689804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909905995) (lf 1103500667773452336) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195163) (lf 1071957877122252832) (lf 3195163) (lf 3195163))) (node (node (lf 10625756950164884652048) (lf 7084360466799689891884) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 35738289045536) (lf 134701985955848) (lf 35738289045536) (lf 35738289045536)) (node (lf 811043) (lf 138004682096744) (lf 811043) (lf 811043)) (node (lf 864776899690758172) (lf 972881985465417790) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 1188959098322862084) (lf 1080963975456096310) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 32438613270563) (lf 8265123228703135580212) (lf 32438613270563) (lf 32438613270563)) (node (lf 8043708269824413548682) (lf 1103489670912180246) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16108085478) (lf 7231790286609372577804) (lf 16108085478) (lf 16108085478))) (node (node (lf 1204243) (lf 1035944471588290644) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 9150449853951027707962) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 1130514568150859812) (lf 14698586323) (lf 14698586323)) (node (lf 1941725) (lf 6494019608349008805910) (lf 1941725) (lf 1941725))) (node (node (lf 50031738724379) (lf 7822230220953321111580) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184565) (lf 8265123246295321624660) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832853197) (lf 134705074077790) (lf 14832853197) (lf 14832853197)) (node (lf 3326247) (lf 8781505953182282924068) (lf 3326247) (lf 3326247))) (node (node (lf 15101075617) (lf 7084387488397454164012) (lf 15101075617) (lf 15101075617)) (node (lf 5033730115) (lf 134706147213320) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 765694402843820040) (lf 130307497435301) (lf 130307497435301)) (node (lf 1116978477548142603) (lf 130854232637544) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 548899) (lf 1116987274916986924) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 8855419034664868462636) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953868503918561476612) (lf 1130512367516958732) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407143297191) (lf 765702099425329160) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000833945388945089052676) (lf 918839886428602432) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741830492172) (lf 8486340043499488362550) (lf 24741830492172) (lf 24741830492172)) (node (lf 130305886822541) (lf 138001863180314) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007267) (lf 7969732107153134878732) (lf 2007267) (lf 2007267))) (node (node (lf 10182981046450943836164) (lf 1117012562409111563) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3557179428) (lf 8855473085556978401338) (lf 3557179428) (lf 3557179428)) (node (lf 6376071251) (lf 1103503965637296166) (lf 6376071251) (lf 6376071251)) (node (lf 3260675) (lf 909815090625380378) (lf 3260675) (lf 3260675))) (node (node (lf 120957017759884) (lf 7822284264148849655836) (lf 120957017759884) (lf 120957017759884)) (node (lf 1564735) (lf 8855473103149164445786) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 1103503967650562116) (lf 778271) (lf 778271)) (node (lf 3195211) (lf 8191327237512327004198) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597603) (lf 1080962875676033076) (lf 1597603) (lf 1597603)) (node (lf 99517413499013) (lf 8486322028001467220020) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 1103478675661520916) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449894987) (lf 1071950177184858120) (lf 7449894987) (lf 7449894987))) (node (node (lf 647175) (lf 1080969472745799744) (lf 647175) (lf 647175)) (node (lf 3154468903) (lf 8043735279319965663286) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 1103478676466827296) (lf 14966972615) (lf 14966972615)) (node (lf 2007253) (lf 7453340366678639755276) (lf 2007253) (lf 2007253))) (node (node (lf 117110136348821) (lf 1080989262411497483) (lf 117110136348821) (lf 117110136348821)) (node (lf 34088551858214) (lf 9150566950839874437184) (lf 34088551858214) (lf 34088551858214)) (node (lf 1549304248956297300) (lf 138000118644778) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3162383) (lf 999903577189629978) (lf 3162383) (lf 3162383))) (node (node (lf 14966595743) (lf 8855419025868775440412) (lf 14966595743) (lf 14966595743)) (node (lf 106115691372703) (lf 134700240912392) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321377) (lf 134703731245130) (lf 15101321377) (lf 15101321377)) (node (lf 100064886702087) (lf 7969849217236121141290) (lf 100064886702087) (lf 100064886702087)))) (node (node (node (lf 13221666949) (lf 1008906381149601846) (lf 13221666949) (lf 13221666949)) (node (lf 11879637157) (lf 7822338320538517733428) (lf 11879637157) (lf 11879637157)) (node (lf 1777861) (lf 1130491477466808342) (lf 1777861) (lf 1777861)) (node (lf 7584211047) (lf 999910174259494920) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140957193) (lf 1080976070084001868) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333678096) (lf 8855464076158700388406) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1843345) (lf 1130534359092019232) (lf 1843345) (lf 1843345)) (node (lf 1121531563521802424) (lf 6494019607249497178132) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12416458901) (lf 6641602571436743295004) (lf 12416458901) (lf 12416458901)) (node (lf 9076653868811560468630) (lf 8265123241897275113548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51683154083914) (lf 138000521297968) (lf 51683154083914) (lf 51683154083914)) (node (lf 3178785) (lf 7010528450110397169700) (lf 3178785) (lf 3178785))) (node (node (lf 106113677910173) (lf 8412526040109193527340) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691323553) (lf 134702925594632) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007363) (lf 720652908340805640) (lf 15504007363) (lf 15504007363)) (node (lf 981870486713761803) (lf 1071964475802632260) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 1138699) (lf 864793392365174842) (lf 1138699) (lf 1138699)) (node (lf 3959808043) (lf 9150566944242804670516) (lf 3959808043) (lf 3959808043)) (node (lf 981897982089117834) (lf 1130514567211335702) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040902862) (lf 8191020978444014092300) (lf 16040902862) (lf 16040902862))) (node (node (lf 3422773267) (lf 1080980466318344203) (lf 3422773267) (lf 3422773267)) (node (lf 3959873587) (lf 8412670162993851039802) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 134701181108260) (lf 14698569875) (lf 14698569875)) (node (lf 901182) (lf 891813891356016662) (lf 901182) (lf 901182))) (node (node (lf 85232590831888008332066826) (lf 8855247889082935050268) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581241) (lf 8486511196778003169364) (lf 1581241) (lf 1581241)) (node (lf 15101304989) (lf 134706147819630) (lf 15101304989) (lf 15101304989)) (node (lf 3309867) (lf 7453250308979743342630) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 8043645201829859950636) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 1130485979237498892) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 882787994900283400) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 837764098019508268) (lf 909831585313407038) (lf 837764098019508268) (lf 837764098019508268))))) (node (node (node (node (lf 1204357) (lf 864790088797028363) (lf 1204357) (lf 1204357)) (node (lf 10773348923200854310916) (lf 9150593961442522431532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13758931139) (lf 1103503963892465676) (lf 13758931139) (lf 13758931139)) (node (lf 1071983720075411622) (lf 765703198936973320) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112710479126669) (lf 981890277923356679) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119232770189) (lf 7822284278442500816950) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 138002265882650) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 7453250294686092181516) (lf 2023651) (lf 2023651))) (node (node (lf 14295408787) (lf 1026943867054456843) (lf 14295408787) (lf 14295408787)) (node (lf 99517816152213) (lf 8412634137495366893632) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376022039) (lf 1130534359494672422) (lf 6376022039) (lf 6376022039)) (node (lf 3350935) (lf 792726996127137818) (lf 3350935) (lf 3350935))) (node (node (lf 2214846491) (lf 8486367050803601473564) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211759) (lf 8855464099248444571744) (lf 35738356211759) (lf 35738356211759)) (node (lf 1008928926708908190) (lf 1130534361507938372) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342667) (lf 828759099868315690) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409359877) (lf 1116991671687872523) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 7527109350565335220276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 1130507970007253012) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7382777930) (lf 111063023042568) (lf 7382777930) (lf 7382777930))) (node (node (lf 81605370723245044590002182) (lf 1116998268757737483) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 8855392018564662329398) (lf 7449468967) (lf 7449468967)) (node (lf 15101190349) (lf 1103486373048336416) (lf 15101190349) (lf 15101190349)) (node (lf 16577781943) (lf 8781505939988143390732) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691241495) (lf 1117018059967332363) (lf 3691241495) (lf 3691241495)) (node (lf 105015777091735) (lf 9150593972437638709312) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885013) (lf 138001058758704) (lf 16711885013) (lf 16711885013)) (node (lf 3293455) (lf 999917870841004058) (lf 3293455) (lf 3293455))) (node (node (lf 999903581619609750) (lf 8855446047466539712540) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 105565935583390) (lf 134700912082952) (lf 105565935583390) (lf 105565935583390)) (node (lf 17248821409) (lf 134704670769240) (lf 17248821409) (lf 17248821409)) (node (lf 774704907143184412) (lf 1071957878195994672) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 73735) (lf 1026920779659116598) (lf 73735) (lf 73735)) (node (lf 101166882275492) (lf 8855355988668131672116) (lf 101166882275492) (lf 101166882275492)) (node (lf 50032947060803) (lf 1103475377260806166) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584211047) (lf 666609712409772044) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473609) (lf 981901273039798283) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607917) (lf 9150666024534118629430) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 1130500274499485732) (lf 1728595) (lf 1728595)) (node (lf 2105595) (lf 1071957876316946452) (lf 2105595) (lf 2105595))) (node (node (lf 101165808402580) (lf 7822194192156302082076) (lf 101165808402580) (lf 101165808402580)) (node (lf 12953526455) (lf 8855446073854818779212) (lf 12953526455) (lf 12953526455)) (node (lf 423388398255423514) (lf 138001461477438) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3178789) (lf 8191147092427720228900) (lf 3178789) (lf 3178789))) (node (node (lf 123708011454623) (lf 6863008545114027376684) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197630113) (lf 138001997414408) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731139264581) (lf 792710503452475400) (lf 57731139264581) (lf 57731139264581)) (node (lf 1026906483658555403) (lf 1071965575314260038) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 614411) (lf 981886979388424203) (lf 614411) (lf 614411)) (node (lf 837764100167843978) (lf 9150593965840568942644) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5167988748) (lf 134700241584150) (lf 5167988748) (lf 5167988748)) (node (lf 62129789796400) (lf 765688905285713932) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 14161191059) (lf 1117009265149542484) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 8265123232001670463546) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 1130496976098770982) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018081) (lf 1071957876451164182) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143888236565) (lf 7527091322972686172188) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 8855464092651374805076) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1103490773108179006) (lf 1826911) (lf 1826911)) (node (lf 3260721) (lf 891813892429758502) (lf 3260721) (lf 3260721))) (node (node (lf 6644097059) (lf 7822338316140471222316) (lf 6644097059) (lf 6644097059)) (node (lf 14161600707) (lf 1130491476795719692) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616135) (lf 1071939182068416520) (lf 61029942616135) (lf 61029942616135)) (node (lf 954857688331354156) (lf 909835983359918150) (lf 954857688331354156) (lf 954857688331354156)))))) (node (node (node (node (node (lf 286725) (lf 1026915282369413164) (lf 8781650087062056714310) (lf 286725)) (node (lf 11476983971) (lf 9150503889449974857772) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1103478675124649996) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 104457765601288) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 24740957921293) (lf 1035930178205564986) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 9150620987438333214772) (lf 1417261) (lf 1417261)) (node (lf 13758980237) (lf 137999715434522) (lf 13758980237) (lf 13758980237)) (node (lf 1153054011731837104) (lf 1071933684510310412) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 29139004465171) (lf 1035947770123173978) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388643) (lf 8412724206189379584058) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 1130507971215212582) (lf 117112149942421) (lf 117112149942421)) (node (lf 1157561459784024256) (lf 8781541974282720559126) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 17594132414476) (lf 8486322014807327686684) (lf 17594132414476) (lf 17594132414476)) (node (lf 34088820228122) (lf 8412724223781565628506) (lf 34088820228122) (lf 34088820228122)) (node (lf 6510338079) (lf 1103503967247908926) (lf 6510338079) (lf 6510338079)) (node (lf 3350935) (lf 8191210143922015158310) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 981883684142137396) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 9150620983040286703660) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182403) (lf 1130485979774369812) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 1071947978161569800) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7526974222789667537028) (lf 1008911878976176192) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062946280693907596) (lf 9150449851752004452406) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695947) (lf 16845176858) (lf 1695947) (lf 1695947)) (node (lf 2056371) (lf 7969786150348663422988) (lf 2056371) (lf 2056371))) (node (node (lf 12147990677) (lf 1080987063388209163) (lf 12147990677) (lf 12147990677)) (node (lf 1098977826827436180) (lf 8486457142587358347328) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48384015122454) (lf 1130511270018580522) (lf 48384015122454) (lf 48384015122454)) (node (lf 3293449) (lf 1071953475719790618) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 9150503880653881835548) (lf 4228112411) (lf 4228112411)) (node (lf 34638576148527) (lf 8855473108646722584676) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 1130525565549002822) (lf 1843297) (lf 1843297)) (node (lf 3309929) (lf 855785095679164458) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2483200005) (lf 864791193341919286) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912193109417990) (lf 9150422829054728552500) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13893165251) (lf 1130514567077117972) (lf 13893165251) (lf 13893165251)) (node (lf 16175177933) (lf 909831583300042760) (lf 16175177933) (lf 16175177933))) (node (node (lf 1302667) (lf 981896878281670732) (lf 1302667) (lf 1302667)) (node (lf 35737416605713) (lf 8855419040162426601526) (lf 35737416605713) (lf 35737416605713)) (node (lf 1843405) (lf 1130512368859136032) (lf 1843405) (lf 1843405)) (node (lf 991320) (lf 909808493555564564) (lf 991320) (lf 991320))) (node (node (lf 819742003734659206) (lf 1117019160485757030) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322647) (lf 9150620994035402981440) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711950553) (lf 1130512369932877872) (lf 16711950553) (lf 16711950553)) (node (lf 3277079) (lf 891813892027105312) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293661) (lf 9150620974244193681436) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738289045536) (lf 137999849668616) (lf 35738289045536) (lf 35738289045536)) (node (lf 6778806339) (lf 1103512765488545886) (lf 6778806339) (lf 6778806339)) (node (lf 819740903416971292) (lf 8781650074967428808752) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1368199) (lf 1035927976698888203) (lf 1368199) (lf 1368199)) (node (lf 12349472932) (lf 8486457135990288580660) (lf 12349472932) (lf 12349472932)) (node (lf 120410416455883) (lf 138001058545686) (lf 120410416455883) (lf 120410416455883)) (node (lf 909359) (lf 6493920523659648335884) (lf 909359) (lf 909359))) (node (node (lf 11879587985) (lf 1026937272333533268) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607889) (lf 8412580091001303466042) (lf 132504104607889) (lf 132504104607889)) (node (lf 745555) (lf 1103490771363348516) (lf 745555) (lf 745555)) (node (lf 2105565) (lf 999881586956779542) (lf 2105565) (lf 2105565))) (node (node (lf 118759605141652) (lf 9150359765465805717532) (lf 118759605141652) (lf 118759605141652)) (node (lf 16711622839) (lf 8855473095452583051340) (lf 16711622839) (lf 16711622839)) (node (lf 1126021967331868874) (lf 138002266783818) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227943) (lf 7453340379872779288612) (lf 3227943) (lf 3227943))) (node (node (lf 123705863938193) (lf 8486322023603420708908) (lf 123705863938193) (lf 123705863938193)) (node (lf 1153027619828400288) (lf 138003608223752) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 57181383442468) (lf 999880487445102600) (lf 57181383442468) (lf 57181383442468)) (node (lf 1080949679992307723) (lf 1071975470918910040) (lf 1080949679992307723) (lf 1080949679992307723))))) (node (node (node (node (lf 548875) (lf 1116987273641295879) (lf 1071978764487688286) (lf 548875)) (node (lf 8338730055520019054755) (lf 8855392013067104190508) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412128261) (lf 1130507969470382092) (lf 46734412128261) (lf 46734412128261)) (node (lf 127008828350631) (lf 765699900402040840) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 42333143932933) (lf 1116994971229945914) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055082509) (lf 8043618185729653817398) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480325) (lf 16845832218) (lf 15906480325) (lf 15906480325)) (node (lf 6577340466) (lf 7453205258689818394636) (lf 6577340466) (lf 6577340466))) (node (node (lf 46731190509573) (lf 1080983766665396314) (lf 46731190509573) (lf 46731190509573)) (node (lf 1482805) (lf 8486529196882861523002) (lf 1482805) (lf 1482805)) (node (lf 9002984002601856041108) (lf 1130512369261789222) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3219847) (lf 765699900402040858) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682645) (lf 8264979100320919928860) (lf 121506840682645) (lf 121506840682645)) (node (lf 137451705688242) (lf 8486529214475047567450) (lf 137451705688242) (lf 137451705688242)) (node (lf 778331) (lf 1130534361105285182) (lf 778331) (lf 778331)) (node (lf 3227975) (lf 8191246172719034187814) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 1026919680415924276) (lf 1597579) (lf 1597579)) (node (lf 12148056197) (lf 8043600170231632674868) (lf 12148056197) (lf 12148056197)) (node (lf 15369674949) (lf 1103473178103300116) (lf 15369674949) (lf 15369674949)) (node (lf 1621361843598311524) (lf 891806189405683720) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 253969) (lf 1035933476472012864) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 8486421108292781178934) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 1103473178908606496) (lf 13893198023) (lf 13893198023)) (node (lf 9224480056518695862450) (lf 101164465848332) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14295670933) (lf 1117015862219309152) (lf 14295670933) (lf 14295670933)) (node (lf 34638307680279) (lf 8412697187890150195264) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901717) (lf 1103503965905731626) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 130854232637466) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 8855392004271011168284) (lf 6375858207) (lf 6375858207)) (node (lf 96111964126363120197550110) (lf 134699569741832) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510329888) (lf 1103500669518282826) (lf 6510329888) (lf 6510329888)) (node (lf 3187075) (lf 7231979454286396899370) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 954863182198259723) (lf 11074117765) (lf 11074117765)) (node (lf 15503646887) (lf 8412580087702768582708) (lf 15503646887) (lf 15503646887)) (node (lf 1630405) (lf 1130534358286712852) (lf 1630405) (lf 1630405)) (node (lf 15906480301) (lf 909835981346619400) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695903) (lf 1035940071326973963) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681342992) (lf 8855446061760190873654) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101173905) (lf 1103503965234642976) (lf 15101173905) (lf 15101173905)) (node (lf 1153058410315284696) (lf 7453205263087864905748) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12416458903) (lf 1117024658043895920) (lf 12416458903) (lf 12416458903)) (node (lf 9076653869361651925142) (lf 8486457149184428113996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905947) (lf 1103503966308384816) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244315) (lf 8191246169420499304480) (lf 3244315) (lf 3244315))) (node (node (lf 87046201075363972919820304) (lf 7527082324569524437036) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362469408) (lf 138000520839176) (lf 4362469408) (lf 4362469408)) (node (lf 15504023779) (lf 666609712007053320) (lf 15504023779) (lf 15504023779)) (node (lf 918820095219302428) (lf 999903583229689918) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 1188959098322862084) (lf 1116992772206690358) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3020251171) (lf 8412697181293080428596) (lf 3020251171) (lf 3020251171)) (node (lf 927853687049044106) (lf 1130511268676403222) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131957436235982) (lf 7305577262904345001996) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1543675923) (lf 1035944469373550603) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 8043699252721969889338) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 1103500666968145956) (lf 14295916739) (lf 14295916739)) (node (lf 1153058959936815324) (lf 7453250300183650320406) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 50031738740763) (lf 8043591149838238384156) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515701) (lf 8855419056655101018196) (lf 1515701) (lf 1515701)) (node (lf 14832853149) (lf 138003608961118) (lf 14832853149) (lf 14832853149)) (node (lf 3162411) (lf 8781650068370359042084) (lf 3162411) (lf 3162411))) (node (node (lf 8265006124671624773776) (lf 8043618180232095678508) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5570601027) (lf 138004682096648) (lf 5570601027) (lf 5570601027)) (node (lf 1099008066820260036) (lf 792716001010696200) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 1116978478823964700) (lf 7453376422963449479230) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 77978150488493595035746308) (lf 819754097288069172) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 9150566939844758159404) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940561512599404548) (lf 1103492968776024076) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 135805189808295) (lf 792723697592205320) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017446539126980612) (lf 954868683179196480) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26391299260428) (lf 8855274924974350483510) (lf 26391299260428) (lf 26391299260428)) (node (lf 8707854107422429315212) (lf 134703462531098) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 6494019602851450667020) (lf 2007251) (lf 2007251))) (node (node (lf 10182981059645083369476) (lf 1117012563684425818) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3557179412) (lf 9150620990736868098106) (lf 3557179412) (lf 3557179412)) (node (lf 6376071239) (lf 1130525563401519142) (lf 6376071239) (lf 6376071239)) (node (lf 3285391) (lf 909817289648668698) (lf 3285391) (lf 3285391))) (node (node (lf 120956816359564) (lf 8043645193033766928412) (lf 120956816359564) (lf 120956816359564)) (node (lf 35738356244535) (lf 9150621008329054142554) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195727) (lf 1130525565414785092) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244363) (lf 8781623047872106397734) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7158066364012550996100) (lf 1080962875944468532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 8855256909476329340980) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 134702523645972) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449894955) (lf 855780690384781320) (lf 7449894955) (lf 7449894955))) (node (node (lf 385055) (lf 1080969471201902603) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 8265096208204882935862) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 1130500274231050272) (lf 16040714439) (lf 16040714439)) (node (lf 2007221) (lf 7969849200743446724620) (lf 2007221) (lf 2007221))) (node (node (lf 117110136283269) (lf 1080989264223535204) (lf 117110136283269) (lf 117110136283269)) (node (lf 34088551858198) (lf 8412724209487914467392) (lf 34088551858198) (lf 34088551858198)) (node (lf 15101272277) (lf 1103512761998884906) (lf 15101272277) (lf 15101272277)) (node (lf 3211535) (lf 1071961172301299738) (lf 3211535) (lf 3211535))) (node (node (lf 12819095703) (lf 9150566931048665137180) (lf 12819095703) (lf 12819095703)) (node (lf 105015911309471) (lf 137998775795720) (lf 105015911309471) (lf 105015911309471)) (node (lf 141302345490593) (lf 1103512764146368586) (lf 141302345490593) (lf 141302345490593)) (node (lf 136348770959367) (lf 855777394668585002) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 13221798021) (lf 1008906378532012043) (lf 13221798021) (lf 13221798021)) (node (lf 12416508069) (lf 8265060178308352278580) (lf 12416508069) (lf 12416508069)) (node (lf 14497136836) (lf 1130493676490096662) (lf 14497136836) (lf 14497136836)) (node (lf 925807) (lf 999917870841004040) (lf 925807) (lf 925807))) (node (node (lf 2214731789) (lf 1117004866834595916) (lf 2214731789) (lf 2214731789)) (node (lf 12953460909) (lf 9150611981338590085174) (lf 12953460909) (lf 12953460909)) (node (lf 1974417) (lf 1130494776941264932) (lf 1974417) (lf 1974417)) (node (lf 1153058410180837560) (lf 7453277320681902964756) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14563942549) (lf 6715389547731715719196) (lf 14563942549) (lf 14563942549)) (node (lf 106115288719541) (lf 9150566957436944203852) (lf 106115288719541) (lf 106115288719541)) (node (lf 51683154083866) (lf 1103512762401538096) (lf 51683154083866) (lf 51683154083866)) (node (lf 3211553) (lf 7969759141945038684196) (lf 3211553) (lf 3211553))) (node (node (lf 123705863954589) (lf 8486313016404165951532) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744817) (lf 138001460477960) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007331) (lf 738667307118723080) (lf 15504007331) (lf 15504007331)) (node (lf 981870490002604060) (lf 972886383511928902) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 106507) (lf 918836587893719098) (lf 106507) (lf 106507)) (node (lf 3959775267) (lf 8412724202890844700724) (lf 3959775267) (lf 3959775267)) (node (lf 1679437) (lf 1103500666028621846) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 666609717644263436) (lf 1974385) (lf 1974385))) (node (node (lf 5570256915) (lf 1080980468130512980) (lf 5570256915) (lf 5570256915)) (node (lf 3691405347) (lf 8486457139288823463994) (lf 3691405347) (lf 3691405347)) (node (lf 981901281160872082) (lf 1103512761596231716) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 770110) (lf 909828289865531414) (lf 770110) (lf 770110))) (node (node (lf 85232590957989897477251082) (lf 9150395794262824747036) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711688377) (lf 8855446078252865290324) (lf 16711688377) (lf 16711688377)) (node (lf 14832804045) (lf 138004682702958) (lf 14832804045) (lf 14832804045)) (node (lf 3178801) (lf 8781415882289246978086) (lf 3178801) (lf 3178801))) (node (node (lf 6644080675) (lf 8265006130714777223212) (lf 6644080675) (lf 6644080675)) (node (lf 14161584323) (lf 134699569856524) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820014244) (lf 909809593067159560) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 864785695783780396) (lf 8191327250706466537534) (lf 864785695783780396) (lf 864785695783780396))))) (node (node (node (node (lf 1335429) (lf 864790093830291508) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 8486529189186280128556) (lf 11611185315) (lf 11611185315)) (node (lf 14295802051) (lf 1130525561656688652) (lf 14295802051) (lf 14295802051)) (node (lf 1108012517094375590) (lf 855775192826560520) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 95118293049477) (lf 981890277923356683) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 8043645207327418089526) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 134704670638106) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 7969759128750899150860) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626131) (lf 1026943869671735392) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973625493) (lf 8486421113790339317824) (lf 101716973625493) (lf 101716973625493)) (node (lf 5570617367) (lf 1130500274902138922) (lf 5570617367) (lf 5570617367)) (node (lf 3178761) (lf 101166478606362) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 9150449837458353291292) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211743) (lf 9150612004428334268512) (lf 35738356211743) (lf 35738356211743)) (node (lf 123160269373598) (lf 1103492972668338246) (lf 123160269373598) (lf 123160269373598)) (node (lf 3277145) (lf 7010555475006696325162) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483101701) (lf 1116991672963498036) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 7822257255745224917044) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1103489670777962516) (lf 1630279) (lf 1630279)) (node (lf 7382777898) (lf 118759604551688) (lf 7382777898) (lf 7382777898))) (node (node (lf 1187979) (lf 1116998270033264704) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 9150539923744552026166) (lf 7449600047) (lf 7449600047)) (node (lf 16174932173) (lf 1130507970812559392) (lf 16174932173) (lf 16174932173)) (node (lf 136356019617974) (lf 8191327223218675843084) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10256632915856606773254) (lf 1117018061242564708) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107859607) (lf 8486529200181396406336) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777877) (lf 1103486374122078256) (lf 1777877) (lf 1777877)) (node (lf 3326223) (lf 1071978764487606298) (lf 3326223) (lf 3326223))) (node (node (lf 1318945) (lf 9150593952646429409308) (lf 1318945) (lf 1318945)) (node (lf 105565935550622) (lf 137999446966280) (lf 105565935550622) (lf 105565935550622)) (node (lf 9445746397716005191840) (lf 1103512765085892696) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 810733698323546123) (lf 8191210149419573297200) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 188423) (lf 1026920777309929483) (lf 188423) (lf 188423)) (node (lf 101166882275492) (lf 9150503893848021368884) (lf 101166882275492) (lf 101166882275492)) (node (lf 6107537483) (lf 1130496975025029142) (lf 6107537483) (lf 6107537483)) (node (lf 7584211023) (lf 5903624713299868942348) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288604689) (lf 981901276328181844) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 7527136375461634375738) (lf 132503030833297) (lf 132503030833297)) (node (lf 696403) (lf 138001058660388) (lf 696403) (lf 696403)) (node (lf 2056429) (lf 8191210134026410508308) (lf 2056429) (lf 2056429))) (node (node (lf 118757994446996) (lf 8264916049926136627228) (lf 118757994446996) (lf 118757994446996)) (node (lf 12953526455) (lf 9150593979034708475980) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675210) (lf 134703329247300) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195173) (lf 101166076461092) (lf 3195173) (lf 3195173))) (node (node (lf 10805813393) (lf 7822239236948668891180) (lf 10805813393) (lf 10805813393)) (node (lf 869299194036617376) (lf 134703730999304) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57731139264549) (lf 101164465094664) (lf 57731139264549) (lf 57731139264549)) (node (lf 1026906486276390940) (lf 111063023288394) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1155211) (lf 981886982677020730) (lf 1155211) (lf 1155211)) (node (lf 94569476931722) (lf 8486529193584326639668) (lf 94569476931722) (lf 94569476931722)) (node (lf 42336164282380) (lf 137998776467478) (lf 42336164282380) (lf 42336164282380)) (node (lf 7584202800) (lf 101164465209356) (lf 7584202800) (lf 7584202800))) (node (node (lf 12013723795) (lf 1008926169741606923) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 8412697184591615311930) (lf 12550840499) (lf 12550840499)) (node (lf 48384216547396) (lf 1103478676869480486) (lf 48384216547396) (lf 48384216547396)) (node (lf 17249018049) (lf 7305766419586253045782) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143888236557) (lf 7822239228152575868956) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576115739) (lf 9150611997831264501844) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510338139) (lf 1130512370872401982) (lf 6510338139) (lf 6510338139)) (node (lf 3309873) (lf 909828290939273254) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 8265060173910305767468) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 1103472078054785036) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616103) (lf 87963077918728) (lf 61029942616103) (lf 61029942616103)) (node (lf 981879286095626284) (lf 8781560015069509140550) (lf 981879286095626284) (lf 981879286095626284)))))))
set_option maxRecDepth 524288 in
private def p40275 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40cc6a884a5017a03545e74d738db232340d4819d1aa234d68198cb6816b1b642d2400b8db6002c0cd83bd07820d741a186dd07ce1b6487f400ba11634d400590d72172019c36d80b50366431c1de83c10686093c69e8c0d07860a2c87584991ae643ce07480d09ae7198440540b58dba1b6c05a83e707760ef41a181bb1a7a0ae403d8c0d051603646b78c67094a017c05e87350e161ddc16886791ae502d615c807b21ae42e436d825706760eec1e083c3037606dc05a90f321d62ff45fa8c01213e2ec2879ccb719ba2f3c84f8c62a1d701ec14580d921e502d636c80b5093e129425190eb221f413c6d34d358016435c85c908b0db6348419d8d350781443664c904f1939442e0358005027d0b4e16980bca213024c167872d0ef31ec43bc50f181061a9625380d08017002c12b807f21d2422c36e86db0d4a066c0dd81b703660f9c1dd832b18ce34f466f90f0a207440c05e51078f5a1d12882c7ad0e7143c65e9805f0566037464790f101e6440e39d90f7a09204fa352d091001601fc874806721161b7436d83bd078203441e183e706861a9414390f685a71cf416991018e361dfa87bc6d921ee43fe81990fda1f6328c0d68c50a1f706940d48c7aa1ef43dc69e50f98012111287bccdf093243cc25480dd0dbe1b7436c824f17762f743438beb094e40ec33c85fd172943ce15986d9214a017c0318c5f18e6413c8774cdf80f201ec64546a583fe013c03f86df0d4e1a943518693015243d41918103047a411421285ee801701fc874806721161b6c00583bd07820f0c19d83432122034466f8d2118ce34f464782b9034a01e424c805f214a03745e94cdf9a7a43cc66f50f580fe063484d50f385123482876c7af0e8530b603f817b02fa02940268c2ca13f017c01f80db212701ac05e909f0e3d002e845807f21d2002c69a81b3036e06ec0cd80cf00ce1b6c36c86a30d36424c19d83bb04a60f0c30c904f21d943c66338d6f00be129405e509380fe1b6431c90b31acd34d60d981b70376066c68f8c8b18be34c465982b300f2017c25280df017a1cd438587771a420acc36d833b07760f0c16a86791a691d463d58750801700d400f86df00fe43a4152908b0db61b6412583bb21260f041e180a9014a033c0cd81bb036e06cc23b817b08ea002c876d0ed21df18e463a50ed80be18e4875400b8016317a848c6dd0db6030c0709090a1d70ae403d8d4b19da332c6d9828901be1294852400b9966347c6458d311a56037c159807901e612942a8800aa1d31b6c1038284a1cf07d403d8491090e36746dc804b07da005a872c6db07a20cec1dd50dd86560f0c86e50e3855e018436d80bd214a1ce41e1871307761d9c1958240a1c30f0c19583baa17f42fc3b150ab8db2429484c90aaa1bf069409f50dd859e412c12050db8f5e1d8a86cc7b10e99435e36f86db054e435615590d38102080414250d189621692867c7af0f151c5e3d88736801705d43a687510e1e1c5c39b8799017a002c23250cd83661b6c865c3d5077943263aa81cca13b42740bf807f18494256353869b00ca019c1a89094a18f1b6c0d983d3077943163a387ab0ed1430e09f806b21831d0c85fc7af0e3d42f63d88740a17736e482785211b5942e636d90b781020a0285ac4ab01a142ce2438470a1631c6c3b550af8b8a18f2856c76b017a1c6c39e50aba0663722854c6db067a0f4c1dd50a783f20902852c2cf214702f4850c777213f1ebc39a509d82f605f40bf8c4f184a426e02680a4a1331b64250849d212f36b48278db8a12b1b6c06583c0a1271b6c06183c0a1230f9c1de508f84624132846c4b50b49422e1ca86f4a1131b6c33a80cf0779421e36f86dd05c642163439083895a19d282dc6b5085215dc2854f078af6416a782cf071dd617fc7824313820a0844189508182da061283bc6b720ed41fe16083c8a0fb14c4363507b81d207ba83cc4df0a0141de17e8322a0eb1ac437d86d08d9f1ac437d86cea0e71ac41b386d4840b081401b5071872a41be2be86f6a0db049c35882ff06e60c8a835c1df0252064a834c13b02bd419e0e383caa0cb1bfc35883770da5418e07483e6a0c31ac4367505f8db60e3c1c8830b04fd0b9e17380d0a0bb15ec04e81e70329416e0f2809d0329416635985ef0dda142a82bc3a10669415626f84fe8407080c1008392a0a70e4c828c081040209fa236c3fb08d9413e04184af07f611d2826c6b706d20c825b3d04d16ce18943158b6896cf2dac3138b66a09b2d945b1862916c11b5e37e86d68003001c00082af04860b44825c7630f5e1dda1c9c6db072541263d58746a08f0bfc19050458192033401b420584060814357504389720342820c6ff0dad40fe35c86d4a07b16042d7503b8a9640cc81a50398182032c0f750378d621b5a2dec0e705d111b604184af08d916e62de85b90ddd40d65f0855117cd40c635b82310bed167e04183f52061166e2cf80cf0b3540ce0da85b509561682818c483094e11b2817c64f0d4a1a5c816c57b0ddd40ae22f855484fb081c13e502988be1902813c6ad0d3e0d8c1278350a04b117c2ad50238c2a405a810c0fd0325407e26084d501a14076298852f16ed406e27784f1006d196632c865b0179406617a839707053fe67fc8ff30c0e3e1a80bc20704a540562bf901389ce1552808c2c90521) (ReplayFast.packedGroup 6 0x430a8f1c0c70db6429c12091e1a1fe32ca861c05d22161e843b582410022001c861510b80ba1c9c3a4910aa3bf129484c5105a20a091a8eec6d90db60e6c54751db9996413c66351d99966471465651d7a34632028eac78517e9474e36c849d094231d48278c72a3a335041998c628e2f005c05e87170e191dd63d0877499bb1b6c66e90d31a3d473e8e78ca8a38b08048e251cf870234e28e6c4751a951d4e0d380790ea51e4e3c387928f0b01fc36d829b05011d4e1d781730f0a1e843a951cb8e6e02f28e4cd1f070235028e3c08121d1471636d808105320a0a8e1d153039547061c08172a37f017406a809300da46f68a8872ea37703cc09f51b9870209e28dbc4e7236b15fc2ab51b3971e117c5b051b180f609e28d7c39b079146b6295815ea357017406d819f039604fc88387588e671e84399429f80fe038c14f870ea353433464651a78eea005c8d2c7a10e31468e3428670a3431b6c1e883baa33f194c30d519d8e7a02f28cdc2ef062d465e8cb8d8ea33311d46c051978cf236328cac2571ab9464e1428d24a3230d8c1a6518f80c21b6c853824121fe322a8c6c3d1191d462e1d083c8a3131eb4391806aa30f0b5433b866aa30b161437b51839aba095c12c8ce3051235028c0d1411b0145fe6c0849f1b1d45f61ba83e0a2f732548bcc04100dd45de31386c4a29345241f3517585ea0ea41c250f581c243d23a0c7410f621c828b9c2ef070945c66458639193945be270868ea06b40d45dd5087a26e421c844516d8d461a6c8b5c61f0ce945a625680d0a2cf0ab41578cfca1130b04132508785821c2c36e86db21120f9c0d983c1049e421c33650898db60eec1279088a2cb017c0398bcaa297128424e914aa2c71b6c0db833d0781426e06180c72135452636d9148a2c30bbc18a513da27a31440ce8c548edf1ebc3b7515fa282457601d806aa2b71b64695904f1a51438e04086db05020a1414381f121c5456636c8471228211dc01d8094a2af018485382470c0e34a28aac7ad0ecd454e3ac91518f5a1c8a89cc0612271453e03c8c88a29b1b6424f84a3229734448278d0ea27703cc644470b8e16002c89b913aa2930ef41ae83c0a28f033c1e051459a52450e2908d30a2831b64041904f08e2121c60a513f81be03745df51378db60dd489b513d833e0694642513ba26a446289cc03d00d544de1b183baa26b1b6c353869b0366431c1a883c0a2671ec439650a3a1460b42898c32b214d44ae36c8c89193a181c8278c988e171c2c6b9c66121151c6e072870f809e0292385c1b7211635cc159800b0db21c2c827911d0e1e1c6c67e8d31191634ac2528713836e447469881a900fa018438980bd01ba2f2a389c0610db61ce43898767048e0cac1e0470f836e1c2c8458d7300161c3c31c912aa25f1ec43b8512b80f606dc88e86d9209e32746888db3035207e425290e301ba2f82882d1050ecd44860f483e68e1f18e43874a2580c24242387c28b05120a1c03d86d9209e0acc60c8d1119da0184848804f0eca1d9c38787130e9a1ce41388a24a23b12d405a4a2580fe1b648278c9d0566039425480a5016a05ec6d984a5035202f40b980df01e2332c87a8c468f1706740bf80bd012a1cd43d7872a8e371b6c04082812242435a385c00b223a422c6b982b32256435c85c871b180a33f469480d909462f2c01d912d00de090c38f80150e161e2c222471ba256435c005869b0d46188c8458d7305661b64897871b0106129c23884c922620a2c32b8a24a26344746018c1517624244251912ca25f037406c8bb0a257002c6b9908b22561c6c859c4a721651c6e159911b0e36037431c8be0a237127c2518da08e37447438d86391b411c6e89790910ed644b438d8be10f22446a897c6391a211c763c980bd0e3a1cfa896c7630ed61c2c38d871f0f2243e2895c00b224201fc88e908b1ae60acc67e8d291796128c06e80e5036e322c66f80650db60f04068832b0956091c698876703521c4c894c7390179448603f81b70db60a041e0829d2241449e05e87350e721c2c389871f0f1e43e687c806ea24b02f4222873922471eb43c75121867a097a88fc76b0f421e4288ec06100c6343a87fc1f1050942a666890a91add42460fc82429ae7002c84890ff1ae5446e1f88444a22f12ac05a50ff979e036c65b90a904c942ce03f86d9216535ce84880af1ae6422c0058d01057a0184631911b222e347c0fc8bcf01b632dc87f8c8d21ef090407990f70ed1446e84881b3196e036c5e751198dba1b6c353869b06a20f9c1dd51158a42351a848cd7300fe422c889800b1a020af403086db2122066c6468079017a1ce438987671aaa17fc12181f103f20a1468f5091801634048458d73222e347c0fc807f222a444c15e80610db60ef41e0835d06564254848824101a21d9c64687130e7202f40d48d51096218e46a5511780fe1b6c140829d077a0f041ae825ea22b01e464650ff8db60cac88a83ba9ae7422c889800b1a020af403086db21ae302485c8d1f1ae6445c87f83c0a22f07e415e80610e721c4c3b382430bfe355288ac3d31a7935ce0058d73211543fe03b819b036602f406b8cb69ae7340486b90b91a3e07e415e8061065609043b387130e72302403b91131ae602f406b90ff196d444e36c849f094644466a5904f1a8d43fe60480770db2)) (q (ReplayFast.packedGroup 6 0x90c84891e0a3bb0a1465947498ca61c2a1e3c3a702761d248a783c7192644d4642514f836a06ec65f43c782760e9c3a48d6b078630c406780c70db6468487b83c7055e0ad415e914f23a10f1e8c9805d23ba090c3b587a123c6360424e83c6a3c71b648f551dd819e17e433a8d8f1b1b17fc6c643c780f2066c02e873d017a03741e350f7a326066c02e90f7019e031c36d82af056a0af46a0914f9a4a363c8a78280a34330c41d3813b019e1b6c89a83bb06561d1c15782b5057a32dc6598cd52172453e16d86708e8f01740cd87469ad7362489a8cd08e9330c41d3813b0d4e1a6c1ca83551ad6442c88c8748a277066c06786d92276091c3b587a10e7a02f423086651b663724827916ca277033c89d474986660aec0cd80cf00ba1d243d0876b048e44ee2fc86610cea37223a4c05d0e9246ea399c0790576031c02e86db070205b4698828505021e140f88287183e090406a803b01261ccc3b5511986660aec0cd805d036a1d1e3a391ba8ed30a1c13c47478e8e1eac3b491e2a217328c0da8c849ad70ccc2c791dc98630e9c09d86d90d4e1a6c6448cb1226a06d41aa8d071a2e30c461e85511a22413c2908d0e987b0e848ee4c31874e32c40da8d17229604ec89a8d070d4e1a6c1aa8c8900f2066c06780c700ba1b6436d8c311a3a19c433b8c3d19fa0a141408035050e11d4688855119ba0b7468080dd05620b4a66ec6d90db62a7c1d48ae2987b0e9c65881b51a2e04ec89a8d0719121b6436d8381187a163c5714c3d82760e9c65891351a0e0adc0678c311a3a19c433b81b51a2e452c0ea8c3d1a020f6c6814c3d991201e40cd80c3018e017406e82d3050e0a2c1448c030e1e335a618c3a7196206d468b813b226a1d0e3788d06874f0e9c3a18c31187a0cac8d08d02987b30c488583a70e8606ec68b914b2276453c64480db0336033c02e91bb23561d1c0bf87ab18061cec3c280bd19fa0ae48d18d1c98630e9c0df813b226e44623a1c6dd0db6337419583bb037e1d0c89b83e68e87337419581bb234235bc29085191ac6114c6b5473180ba484a1d3d10b01b6066c02e83a70e6248746188c931a8203cc8dd91ab0e8605ec0bf87af181e1c7c036829f007e338a618c19b074e1cc406d91e48e630e9c0df813b037a442c06d819b00ba322468380f323761cc48d58745180605ec0be87ad18621e0484d922319fa0adc51dc381075d0e9e0df813b037a442c06d805d187a32246838079065e1cc460183a702f605f4618909b050e488c67e82b7070228ec14f8cd7231300fc0fa827923121dca51dcc891a0e33f41c08c311a061b7436f86db07ca0a9418f83171475488e143805d0f0a0a746808cd7056200fc167806b241f45443bd43a78e62300c644910b01b6066c06386db039645743ad83a707021eac67e877d05021e1414382cf1a011cc664480792216036c0cd80c70db605fc0e5915d0eb60e043d58cfd0e620a04143803b0125457607980790eae05ca61ec1bf01b6066c02e86dd0666357461e817b241e072c1f287590f5a1c8c036803f04b6338a61ec3331879442e36d83c322160cac1dd915d0666483c61ed193192603cc03c81bf027606f406d80cf018e017436c922300da1c7c3d78709002e0fa423a859b1b02169c61e52238186031c01c803b0082303c9108d7a987b324c03c80db03360174036871f0e461ebc3d687090eb2005c0e683ed187a35ea8c9c0c70db607c40fc9192987b030c063817d02fe30f4607804d24431244053520f81b6066c0bd920f039a1d643d68723243d483e0df86db06560eec09d81bd0db2483a90fc0db2437017403947578db21d343d8875724330734907c5a70b3545761e186db22160cac1dd83a11a0d442e06d813b033601749078cdd191201e48dd87430e8e1ebc3d5871f0e76442c05e915d242b335c909c03f00d5457606d80c3018e017403580390076300c14f80a51a020a748b3514d80764862885c0cf0db21a9c351869b229a452c68e8d170cea06ec1aa8d0723ba1184688904f0c3d337606d819b243a3374646910b190e47149098c8aa217036c0cd80cf00ba07cc861910b057a1e84654876b243533760cd921d19ba036c02e91bb0e861ebc38f921522ba302290ec0db055e430a90ac05d033646ec3a387ab0ed21d0c3d7871f01b6033c90a90c300d60af4003803f242e486e12285f90ce948660bf8092a42f34e48e28cf8a42b066c06d9213856a430a908c6751ab1483e90786e1037e065466ec05d033648448dd87430f5e1c7c3a387ab0ed2036c0cd80cf00ba430c03582af056a0af4003803f19ba09143c285f90cea34e2908c0db0336430c15782b5191a1e14645520f8dc206fc0ca817b01b6066c02e8c8900f203cc8dd87470e8a1eac3d6873b0e9e05cc0ba920f21663442907c0790336154468b81bb1a0e0e6423080bca41b1854905cda1241313242385207a16634aa902d1a31a3d480e02e9092a4030adc1568d40a3ff033c24d849f1b4e37248fec6150ce947ee6e491f98c7236ca8fbc05d22f1452e36c914aa3eb0afc69c51f3a38e1b7436f86770d0e18546948d47198e35fc15b80dd23e30f1416a51ef87d211128f6c6d91b0247ae82785211afd47a684f8cd89aef33e412b8d76a1f3033c02e86750c2a17e487c8c72a3cf031c36d90a7048243fc62f51e58576) (q (ReplayFast.packedGroup 6 0x7e4142915b093a424a88cc6770e1e090c24e87630f5e1a143bb91f11a95428685082d4a21f33cc06783db0cea17e41d381b1036e0ebc0cd805d192632fc8c98d8900f2036c38790eb8db212742508d812157413c6bf4cf3819e0f6c33883a7036e031c36d90ab05760abc15a8d2519e63502855c0cf07b619c41d381b7018e1b6c68382b7056233f46808cf385b60a021edc3a7036e0f6c3a1c743057a0afc68347439a3a0aec6c743db87b60e9c0d881b7075e066c063805d0db61d0c68e8ca919aa363c6e4909900f202f439a87af0e3e33cc69c82850402484c67c4cf3995201e40cd805d213202f439b87b10ee21d3406780c3018e1b641c081f904f20a1c84e817302ee00142a88db908e211dc3c58c31a16630923a1c3db075e1b643a18d171862127c2518c7fa21e36ca618cc7f1a62328c03c819b019e031c02e86d9017a1ce43d6878f0c7236cc82784751b4e0fa46184c7f994601e40cd80cf018e017436c86db050a00d4100847519e636cc01f849f21251d0e1ed83a7036e31fc855874321d606dc3789192a1d712940cd805d00f206dc38786070de217e406780cb018e1b6c6bf8d25050a00d422650ad8aa2352a855c3a7036e1bc46494c7f874e06dc0d890ab094a066c03d8c7f1912324c6428c8d03f20f1487550ab894a0f6c0cd80cf018e017436c90ab215a337c6459171017a18e482784750e7244ac64c83e90f5a1e3c22250ad833601743c28bf900ee00ec84950ab894a0f6c1d381b10336017403c80bd0e6a1ebc38f8c7f21561cc48ec50ab894a0f6c0cd805d00f202f463f87350f5e1cac1d381b70de201e406386db1a4a0a043c28287229a303a685c6f11a4931fe25283db0336017403c80bd0e721eb43b3878f0e6a1ebc39583a7036206dc06780c70db21e04827847108ea11dc1f483f5216631fc68590ab182a05fc8ac4d0b80f2342c601804102fe0252855c05d1b1b181c8484c7f80ba32c46638c318c0e11123c0c6f10e8f18e46c0432d865a1a3a1edc3a70362036c06e80d519aa32dc5fe8785216632cc1e3c63919950e9e1d783a70336031c02e86db18a2316c63d807907b6474c1e38c5f050a00d43a38c81057a1e0438780dd01aa47546314781819e032c2fc8607089a31ca3a3c3a718a20ebc63d80c7019e1b6c1e38c5f18b60a048e983db00f2066c02e86750ce217e432c870f055e0b6c631470fa15a090a1e3c3a7075e31ec8e98c5b07b6314403c819b019e017415a83c7190219d433885f904861dac3d0873d017a196606e868518c50f1e1d38c5b056a0ebc63d91d321de0f6c62880790336033c063805d0db2413c23a8c7307d20fd43038c6f008211143c6878f0f621eb43868739002e02f407880db184e31540aa8c66875f0e9c0dc8c5b037631ac0da8c550d4e1a6c1aa80cf075e0f1461e8c6323ae0f6c62880790576036c0cd80cf00ba0f1c3b587a10e7a1c9c05e84610946457c63a43c78576090c2ff8c7e875f0e9c0dc8c5b07b6314403c81bb18d60aec0da8c5501b6066c067805d0db20ebc12185f90cb219d46318c810c0e31cc8278c75093e02f439a87af0e560f1c331c63918bd19661ed8c5100f2315406d819b00ba4784640866321d50f6e06386db03e207e41428c5e875f01741d381b9037631ac6288c5b036a315406d83af00f20aec0cd80cf0ed61d8c3d087af0e7a1ddc1ed91d105aa19dc32c867119010f6e0dc83a7036a315406d8c5100f2316c0dd8c6b0576066c02e876b0f421cf405e80cf0cca475a1e3c1b918a201e40da8c5501b6031c36d82810f0a0a1c8a68bf4875f01e415d819b019e031c36c86db23ce1dac3b187670f421ebc3d6873d0eee1e0405e83af0702317c1428281006a0a1c23a82cf18ea318c24f91d6874f1a9c34d813b074e30c41e3870f072a0ccc1aa8d8d0e8e42ac1998395027606f41ed833303bb1b642c2858f19ba07745604d5d86664792399c6d9093e128c8ed43db872a1b6c0de8d6f1aa20f6c66e873315151d1e1d38c31078e1c3c199813b0d4e1a6c1ca83551b1a0aec02e80dd22161d1c8558d5d1b9142ae19991191b19357603c82bb0db21b6c6ae8d31070244ec5474d5d8336033c06386d90db60a141408035050e11d4852849f1b651d1e02e82bb066603748858d8d00f2066c06387471aba1bc436d90ab239e463e1438280a217033c33a86710bf219dc87bd1a1048d363615d80cf018e442c8c787630f5e1ddc3788ca90ce219dc6b58c8d01ba0b526b5c0cf2345357636c86db0e93163c547470f8e92324c1d38cbf1862464c09d914f1ad60f1c02e90f71aba1c3c6c68d8f23c6474406e91e0a3c7033c3388675018e1b64351869b0db6187c8278d810aa22b8c16d828113ea09c46924d8d992601e48c9813b0336017415e84a521d647446c682430ed61e8439e80bd23c603546c08c0f0f0a47ae31c8d24a1d70af402e80dd017a1cd439c87af0f5a1ddc3b382d50caa090a387cc9300f2464c0cd80c3018e017436d81d507b6474406e82af23c2363c25290a5050e0a0469290eb0512303c3878ce2a3c30abc06786750ce217e433b82432343412c16a474982760e9c1e38c31019e44d464291a10e920abc15a82bd196e32cc66a90b905ba19c23a4c0cf018e017436d8cbb07a232dc06e874919aa19d433885f90cee0b543bd87ad0ece) (ReplayFast.packedGroup 6 0x30348c18381074e471c66f90bb033601746b58d27017a1cdc3d8874d0e6a1ebc38f8073018609540378005007600fc0b98cad185a30026cbc05d1b2d46566b58c0d036206d48fd86f1232714846405183874e471c8c0d17119510f1e1e38cd4a2cb306431c8c24a2bf030c0639220a2b31bc46dc513ba22a446289bc37f0d1d44561d391c71916066c02e9114a24f0e9c8e38cb31916066c02e8c0502fe1bc469891158372317c8dd915d072e072a693c2b723e9303685d8d6b074e471c66f819b019e031c02e86d908e2120c8598477181a34e469382bf1b2f330c05e4c0da17635ac1d391c719be066c02e82b7017a303466186f11b39330e39a87af0e3e47da606c3a7238e337c85d819b00ba0adc05e87350f5e1c7c60681b522f2365a606c3a7238e337c85d819b00ba0adc05e87350f5e1c7c60691791985303615b90bb074e471c66f805d181a06e46518d97222a307a606c2b7072a42ec1d391c719be01740de8c0d18de2fd4628911580821e2a606c3a7238e337c85d819b00ba0adc05e87350f5e1c7c039917b070245740bf8259181942ee6b5843f074e471c0cd84a309420ebc6548d39211637248598d8f036a06e4612838119aa32040bf915c9ad735ac039508788ea34aa6aad14f1b1206cc6684c63a1ca35ba391d0e518cd01ce1d380cf00e61c8c6a081b70376002c6318d5123fa4452391c3a700e6033c06386d90e46444c6ac867123fa351c24d92091a951c8e1d391c700e6347c06786d90e46351c8278d4b23fa1e3e31c8d5880270e04009846302f11c8e1d391c719be01cc68f82b70336017405e87390f5a1e3c06780c70db23554391844507d20fc48e64723819e17e42fe921080e70e9c8e38cdf0336033c39186750ce217e430a8677210e0ac403981b1036a42ec84c83a7238e337c158819b00ba02f439b87b10e9a033c64c8da71a5231cc1c080f302f2428c2a8828b2282368285dc0cf018e1b6485d8da7093a482a85dc0cf018e1b64250849b241236ca039d0870562033c3918671074e19d430a85f900e6471c66f819b018e1b64663909909364824665509980ba449a843c723074e033c33a861500e6453c8438cbf198e33440db852118a9421e039914f0e460e9c06786750c2a06c40d98c6b1afe14846c44733893e1cca391c3a7238e002c850807319be066c02e86d90e46421c6548cd5239e06c40da8c811b9203cc84c80bd0e6e1ec43a681790aa242ea843c05d074e01cc00591c721421c8c66f819b226e18e439980bd0e721eb43c78733019e031c02e86d90de2198484381b51996413c23a91ef198d421e06780c700ba1b646d9904f08ea47bc6d347338db21ccc2529086865f0cbc34751379966446e0da91198de234c2843c4a3036a31fa575d04f1b651c8e8e3914f197e363c6928d89036231ac31c91ec8cbf0e9c8e38d2519be033c063805d0db200fc0fa801707d218e48cc4073874e033c039867100161c8c32f83c5232d197e03983a7019e19c400586dd037e0f943918aeb238e428466f819b00ba1b6436f86db210e197c6548d39239e27b457182a7214a11848598db88cbf0e9c8e38cdf0336017432f5087874e471c66f819b00ba363c32fc65f21492bae0678671074e471c32b8d39051235da391c6dd037e0e9c06780730ce2002c1f291c70db21b6c391908716662bac1388d3919163494378817102da0ea469881b92356317a843d1c7078a460c6924723874e471c06780730ce2002c85086dd037e0f940cd805d0dc21b7c84383c50e46324c042817f032a0a9c4b2508799be1b6c1698aeb0cca473c6c74723819e0f146c78723093e128c8c04723874e471c66f819b00ba428a039c6dd0dbe01cc34343afa23636b424d8db880e70ebc1d391c719be066c02e8073210e0ab414587230376307c90d90b30e3e36cc3d791ff221f1cd405e4723a43601cc843828b055a0e9c06786750cee06fc8e38cdf0336017438f87230f5e1eb439a877b017a47cc8f8849b181e43e68598d80a10f0e9c1d78677238e34c40dd81b92142349462f91f1241e4592679c00700dd01ce1d38677238e421c850805d05a21dfc03987a10e4d27b61e2838113d90ebe1d380cf018e1b641d784a5093a128484c920d0ce90ebe33b86dd0dbe1a1c1d391c719be066c02e83af214202f467987350f5e1ddc8f89194a14348041588d2499e702f485187350f5e1ddc8f88d250512338a1d7d137075d0f6e85080bc875f0e9c0db81bf238e1b7436d83e707760cac1d782ad1a410ebe1d391c719be066c02e80bd0e6a1ce43d787ad0e3e1e3c3a290f92376323a1d3c19b019e01741d783a7036e06c41ed86710cee33cc8878c891962341c68b914b00f2036c05e87350f5e1ddc88c91f11a01446606791a307b5443e1ed83a703620ebc063805d0db6443c88c8cd101b635ac6a883c523c207c40fc82851a61446667980cf07b619d42fc83a70362066c063805d0db21b6c88c8c8501b6443489d8285006a07c423a870f00fa327289dccdf191607e4387510d8db21274250910ca23333cc06783db0cea17e433883a70362066c02e86d900f2446489d914d0e1e127425091daa29b03743428cb6a277031c36d81f103f2477288cc079221e33cc06783db0cea17e4338819b018e017436c86a30d361b6c06d861f087e413c88c81f1000e)))) (q (q (ReplayFast.packedGroup 6 0x481a32cc169036a06c403980dd019e19c432c86850a4235423b4c6851812354485990ac8eaf1a1468f416980e6036c06a8bfd2166332c1d391c7196605a41e3c63919a905a603980db019e45343384073874e033c36c816900e6326482791fd230501ce0b48073074e471c66f819b019e01741e38757036206cc0da8c4719c602f439b87b10e9a2fd48fe86d917ea413c39f8d5519021da46c74bf598e634a46bf876981e60e040bc4757878e05a41d391c719be066c067805d0db233b40dd81b9188e35ac3b48757209e2fd4613874d0f621cdc05e8c0d22fe0e048ae866519a9309e0ba817701e60e046354bf5819e0e9c0b481bb188e471c66f819b00ba2fd461380bc8ed335ac67681b903760f1c0b483a7238e337c0cd80cf00ba1b6436d817b19e61da4663904f181a45fc079838102f219943a78cd518021eb40bf845b0e22309457790e71aed331e66383af02fe45023b4c17b19e635ac06783a702d233b40dd8c4703720f1c03991c719be066c061805d0db202f439b87b10e9a1dc466c8769209e355687780f302f20e043a347699afe0e043b44cf39ad6033c1d3816919da06ec62381b9238e2fd46794ced874e471c67680cf02d2311c84582b900e643946904ced9ad60e9c039816919c60f1c8e38cdf0336017405e8ced21ca422c84b8d550db2413c31c8d66a12f05a46b14d55874e471c6904ced8e6e1ec43b8874d19be066c36c8ced02ee1cfc1c08d279afe349c6c74ced8336030c36c873f19b233b46bf8d27a09e1d1a676c6d907021da48278ce899b333546c7909d07020a1c0bc801104f11cfe66c8d248e671cfc05e43c782d201cc1d391c70db20f1c0d981b50e46197c6b58733209e310c674c639195b1bc46d94c6f98f6154463a4c439b921544600473384b2358a1e3c169074e066c06786d918de06ec0dc83c7188e310c6568757209e47f48bf8381181a45743994c0d9902127c63a4757837206ec0b483a7238e337c0cd8cc70eae3032656d1c71a5247f45fa4c47988e0adc15c8d7f23fa363a623d1c71a4a34a48fe8d2698870f1c63781b9037605a41d391c719be066c067805d0db202f439b87b10e9a303482791fd184e310c0b980f321de3202621cc6f078e309c39a87af0eaa06ec0cd86d90702486465f4c278e721eb43a287350f5e1d540dd83a7238e349488a8cb2981b31cc6948d7f01e647021e3c3c71ad63034399c73319a930361d391c702d22fd405d816d02f601cc66f80cf00ba05f40bf8c0d093e45046238c19053e426c6768287231130362308c0097eb456c24f8d38878f31bc0dc81bb074e471c65683c70c6f349c88d43c798de06ec0dc8cad02da05ec0b48073074e471c66f819b00ba1b6405e87370e721ec43d687710e8a33cc3b4904f078e05b40bd81b9037605a403983a7238e337c0cd805d02fa05fc5fa91bb09ce303431b8639065e3602606cd8f180218ec1974bf5984e2fd414f8c0c8ed305ec663817d02fe310c60a829f21361da46744cf3874e471c66f819b00ba02f439c87ad0e8a1cd43d7875500e634946598c5f1a72449c14f91e8995b05ec0b48073074e471c66f819b019e47f46638c731a5235fc0bf82b7182a0a7c84f8ce898df0e9c8e381690cbe31bc0de908b0db2163c6568da699c7033c36c91a323be369c8ff8aea98df0e9c8e381690cbe06dc36c8d6b18de369c661cdc9195b413c8fc4c6f8e4615443788c018db2425a391c6d91afe362482785511b01197e8ad85511a6105a61d391c719be066c02e8d6b217605a46548c8b195a0ae405e4169980235ac1d391c702d206ec6aa41698db21c8c0b486db0cbe44646b5843f0d461a6c0de908b0cc21864580465f8e4605a488c8c010336197c63781bb229e45746354c6f8e46446485d83a7238e337c0cd805d18de438405e4c6f8cbe1c8c637465f8e4605ac32f4723a23230040df8cf282d305a488c8c01217635ac1d391c719be066c02e8cc30e4602f489d8ce28e4744646008073074e471c66f819b0e6e1ec43a6817501e61c8c6354cc382d2446460090bb1ad60e9c8e38cdf0336017466180bd21c244ee0dd911b9a4a0ae46c750e1874e471c671c1bd19c6422a661cc0103361b6439a87af0eaa31bc90c914e98df1ce43d687450e6a1ebc3aa911900e60e9c0cd805d0db606f48728cbb18de072c87091ba98df446406780c70db231ec2a88c7508ea330c1fa8c6ea23330046b583a7238e06dc6aacd251b1e1d1c1d391c719be42ec0cd805d180235ac6c78d25057202f406780c70db211d466183f51af505a660081690cbe06fc0d88cf383663554633c52118d5197e32f81bb18cd338e15c914318bd319e32f81b700e60e9c8728c670a4235ba32fc17b180242ec6b58073074e471c66f819b00ba34946c78cbf057205fc05e8c0f0e6e0a7c3d88ce30e1a197a66cd1191a7132b66b580cf018e1b648c1847519860fd464a4c5788ee11c2606cc5f17ea315c84d876983ea1da2600c3a7238e337c85d819b00ba35ac69380bd0e721eb43a287350f5e1d546008d39223632cc893913b0e6a1ebc38f8073074e471c02e817b053e484c66c4c019ad630348c183a7238e337c85d819b00ba349c05e87370f621dc41c08cad04f20a1c6004cad9ad60e9c8e38cdf2176066c02e8d27185b02f439a87af0e3e33ca600d1951ad6) (q (ReplayFast.packedGroup 6 0x370604080d088e3020c238406d80da05e26d0c05d1b1f02f439a87af0e3e01bc003870e9b0b1b6c040828105bf0b7c0684d779a2e1bc468e4d6b9b4e1bc46d64d5599fa1e146014c09981234726a3cc0f0f0a349269ac0730db60ef436c86dd2066452265fc6d9206632fa687c6db033a44f465f8343078133ce36c903299db1b6423ac08308e9338e84a80d099b3019c0684cc78db234d25fec6d9206632cc3c28bfc995b34e43c28c248b7701742dd4c7b81061b6425880730b4231be263847098d701cc05a416b98ae05aa633c0730db242346874c6381021cd43d7871f00ba1b6c142820124291d5e02e875698af01cc88b4c4789561692621c7350f5e1c7c3989216983f0ccc861473d887e126c0b48d2a865b0ac415d8d0082df1b6403984b90b4905ae36c816f0b1e05ac8278da7065a1cf43528d89001643ec0ce90a88017372400582b9094601e402e81f90eaf181c38746a58e7a01e40d386a48e7b035462346a59b920ae436c904f1b4e128c041805d017a1cd43d7872b1886354485984a7181a307a196c16f0b1e372436c816b209e369c251808300f234c48748d17057a181c352873d1b12069c19646a58d4a05aa196c6d9209e42646d3416b82de163c6e48db302d6037406a8d51183e1e14196416b8b1e36cc0b587571b11002e68b8c6300151d5e0b7858f0e1601cc36d875707791cf603c807300ba1b6c04090e92172345c14283c1077a0a1c15e81f106560f0c120876b0ec61e843d7873d0eee02f4167819d1aa24334668416b82de163c6e4816b238e0cb20b5c16f0b1e37240b5832d8c7234c20b5c58f1a2e05bc6e4849f00f2069c02e82bf017a154c0b58d51065a19e46e246038c6a1a3a196c081057e02f439c87ad0ece1b6c8518287050607c438782410c060cb20b5c0810e6e1ec438687350f5e1cac2c7807900ba1b6c3c28281050a307c14381f1007627b4049845d02d6005a606c28b1819310e03983a6981b315c4f643a781061b6425380eb074e11d2604c6011b992fd68458d8e95fb01748bc8d9c8d4b020c03986db01a603545fa8285004e1a924f6c03b012d05be039816f0f03020c25986d908ea00a4139c2730ce105be256816f1b6601e403986db0ce21a146a881711a621e040d390fb1b12458c1e0834304c91e0615680dd0cea17e402e877f1b4e47f468b81f908c21c3a3bfc0dd093642623b4c2d52096429a3abc3d11add1cb606e80d518111c8e06e84a10c0242620b7c551035201e4039805d0db605bc25686710cea19dc34285f902e21c8c6c08d2b1a960ef406e82ad07860b543bd877f0f5a1e843b3873d212202f468884a123fa3682391c6d90e4505be2a8816f00e61b6425686710cea1a142fc81710e5a197c391c08308ea00a4139465f80e612b4338868502e2197c39180d100ce01a48b647239a961b7c36d87228e5b15440d4807922b62fd43ab84a101aa0ac484c41718db60204142802702e11c8e03f8c19054e0a2c3fa465f9a9634ac1ca86dd0dbe1b6c07480e519960f9460c82a7051627b2139c6d90106197c23841718dbe1b6c0408281050a0344100876880db0014036416f82da05c4139816f18f601cc36d87231b120f041de832b078646ac66890c71add1c8e36d83810e4634c4011c02700460a120b7c4ad00e61b64338816f010611c423a84d1074f00a4068416f895a19d42fc86710d0a0e9c2a8827302e205b40b7807900e61b6c6378d811a960f041de80dd06560f0c8d58ccb226a471c8fe8d2b1b420ab42509098874f154436c86db07020e9c013802300520334142908684e7019413987231b12458c6b7472380e61b7c36d83811a6202041408285040212b43c0427380ca01cc02e86d90db615441d382730e460f041de832b06860f0c2568c430ce219d482786770d0a17e46888d4b01ba0abc87b427380ca0e9c2a8817102da05bc03c807300ba1b6421f84a115fa12b46218c0d1b02035401d808308e211d423b83e9012a1cbc39687ad0f621c4439b801704e602f2621c4ad0d461a6c36d83c10cea0d0c30f4afd80ca01cc36c84ad02d234ac04184710ce2197e26880d0874f154403986df0db60e041d3865f01020a0414282010cb2368425487818ce20344342876981ca0aaa32cc6db01020a1401a86d9096611d22ddc5f90e1d0e9e1c0855100e610fc1d380e9095a05a4695808301a10e9e250843f0aa201e402e86d9095a05a46958cb317ea020c23880db007611dc3c582b1240905a625686a30d360204874916a80e7033c03980dd01aa05a46468bf92166468c8c1416980e6035406e83a7019e05a40da86592282309c62191fb188601cc06a80cf0cb245040b481b30f021da436d86d918ce033c1d3807301ba196461381690362320428c85851b8216ec57e4c67988605a40d981b1070231ac63385191b09319e0b481b30cb2310c1c084531afd310e06783a700e6037432c8c2702d206d40d98c31a38e1cfa613c67123fa1a146a3476980e603540678659228205a40da81b301ba1c8c3b48c43195a19640b481b5019e0e9c03980dd01aa1da462191c70c72197a3b4c7690ce119660b481b5036606c403980d5074e471c32c873f18ce331c31c8c31184d331e8c98dc898cf319c6c44c3198621bc4623d0b3183d309e6568db8981b3624607855121f12fd66988c050aa2) (ReplayFast.packedGroup 6 0x35dc387832b03e230f41418287059d05a6302807900ba18dc3a180bd0e721eb43b387370f621dc43a687350f5e1c7c036843f02d22bf41c08d071b1a2fd257ec69b0d46188c0b580790db21b6c43f817902ee2c0400880f102f6198413c8c4f15fa0a1c1458055184a301607280a482d318dc3a1860500da01e402e86db02d2341c6928bf50102181c38781f10cae1c6e1418287214505a631b860500f201743a180bd02d2318c67e416982d618dc34d86a3087e188c302807900ba1d0c05e87390f5a1d9c39a87af0eee01b436d81690e360204602867721460b541438c3d05060cac0f88240980b1a6c351843f0c4605ac60286570025301603c806d18d637243918dcc8e3710fc36c86db1a72455c30383a9160105a631b86050e8601b436d80c909561c6c142816905011c6e69c8d0b0d4918de302800b00f2017460c8637240202f439a87af0e3e1c6c601cd7f089e45e46bd471b80f2017405e87370f621dc43a684ad00da05ac36c86db070221fc0bc8177002205ec13c828705160a2438d85bb80ba02f439c87ad0ece1cd43d78777214e16ec1d091868c6f12b400580730c6e05c469246378c0a12b4036800b0562301431b4605834e067465f86048e37300c38d8cd6983310fc256916c82d307c41438c1880db002c036870b00da002c03c807300ba1b6c2568171078219d468f832b0bf205a46138d011a6a0ad46a881a91aed05a603984ad0cea1b6c1e086a30d3610fc30f833b1a7901b6005806d18ae19aa036c00b1a82069c0b491c700d905a600584ad1a82069c0b5807900e6017419680bd0e6e1ec43a68169198605c468f91c91b8905a60058d41034e10fc0b4806d80da347a679c38106662a3a661c6d922211e5603c805d017a1cdc3d887950e9a05ac01c8009000a001c01d846502ea3064612847702f60a1c0564c738de2345a60cc07900ba02f439c87ad0ece05ac8528241065630f2602c07302e11d1638f921a8cd735046ac86f11aa101b603c805d0016480405e87370f621d3439a87af0e3e09a40b591c900d918de03c805d017a1ce43d687670e6e1ec43a687350f5e1ddc38f816b19fa34946d0806f0bf20014003866b02f2090433b839705a903d68a28c5e80271b643308b94801701cc1608013238e002c24c80f5184e477c0398cc301ef447463740f5893210fc1d391a3075d002e00980730016069c68790cd19e61812005c013238e019c0b580730dc21b6436d800b01ea43341de83c107860cac1a180f7211618dc07583a701a201fc0ca86390fae332c0bf8c188c6f01cc6598c5f01d603cc06891ab00fe05fc60240f780f2017407b8637057202f439c87ad0e8a12a46394c43895612b431b8c431ac71bc46614c43895235fa31bc4ad095236b207bc4a91a51002e00991c700e61b6407a86372346422c07b85210b4a002a31bc0f50026471c256908b01ee1484255800a81ef03d400980730db60f041a191c718be0e9c87740f58026471c03980f5234603dc6b1807900ba004c8e380f5234618dc05e806702d601cc36c86db18860e0443f904a81eb03d46b384ab1b11359e2568013238e12ac35240f58026471c03984ad0c6e03d407bcd2517ea0e9c3a340f580f2017405e87370f621d340b586d918860e046cb81790de2367407b80f50b3e456431d868e99871b646d38cc31a61358e00991c700e61b64668c5a50d4b372469886a523f131ce8dd8c728017002c6984c438de2310a302c1a703523622009c07300263344302908b23be127c1d383af223a36ca668c0130db601cc1de83d1212a33446b180eb074e0344688908b010218e467e4d638026334484586db00e60ef41e890950db242346b1904f01d6359c06880810c723482846ccd100261b6c03983bd07a242540b586d90d461a6c21f916d2116188c303890b209703ac0684d0385c619c2668c013219a340c2558cd09a07004c36d8073077a0f4468184a91ac532ee03986db077a0f448668cba9a07004c84586db00e60ef41e88d0300e6004c36d83c1065601e402e82bd0c0e35de88280bc99a306a40ce8cd095d70ad4853401382d601cc36c801301d62bac24c91a322fe35dc8554aeb802601cc36c8aeb188e3622575c01301d605ac03986d903522bac8d18bf51aee35fc034904f1b02034404091ea9aef2fd468386d90d461a6c21f86070c46241c48580d095d7004c683807900ba129c25484ad1b0235fc3a18bf507e2181c892401380e61b6400984990b4a2baa637c6d9093201cc2d083af010631ba575c6d90c0a477c6e484a3093e2bac6b546058932468a009cc572096468c6bb81a700f2017482591a30e8602f436c8605087e413c0098ce900d201cc843c6f11a6236160758dc08027069c03c805d017a1cdc3d887950ee21d340b586d90db6310c60080eb070207e4009846510fe05dc13c8477012205ec14380ab184918160b580730db21a8c34d86db0c4635ac3028607120e2c041c086f10cae34c46c28b948c0b1cdc3d8874d034e05ac03c86d90db6310c1c08179160203dc07a86050d1d412e2568743209612a46b5504b8d461a6c21f86231aee069c03c805d017a1ce43d68767019205ac36c86db2096181c580838107521bc469890ff0491412e0d3807900ba02f439b87b10e9a05ac6e48c43094e45641c08dc582f218ec07b80f50d1d))) (q (ReplayFast.packedGroup 6 0x5ae0b586db001601cc1de800519120abc8c68c8c82d703dc0058005191a3274644816b093a34d4651416b800a327403e800b00e6017436d80bd21c61ce464587ad0ece44c41e040f78016001403986db231a0ef2005c005192609e400280730db205c40b591c707b609cc00586d9209e001464c800500ba323466f8ca901ba128c05e87350f5e1c7c07b8ced07ea45ea139c067096609ca0b5c6d902e20014039816b00174344005416b8db205c48278005193209e40b8832d00de1164002805d19523234644912b094603746d0912d001a090a07bc4b102d501be36c904f000a0174259865919da0fd464a8c8d19323224645804101ba01bc38f87af0ec603dc848417182e2198c1d7817104f21d0c002807319520e9c6468c9d1932322403e849f0cd64474005466b81ba0204002805d0db602f439a87390f5e1eb438f87670cd631441998d77048219540f8871a8cd70374002866b01f244e4614466b80d20204002805d0e6201ac64380390082080401b83f319290ebe0b883af0cc7471c1d3465f878a072a302c663190116ee6a5878f1a3d0ebe13c81710e8610fc1d780050db232a464e8c890c0a181c03e8005191a037484c4171800a12b432f817123fa32620b8c279095a0cb400280730db2327464485a5000a01cc0b88c8b03f201f464680dd0016328c88685ba8cbf12b413c80050db2323464e82b100fa19d42fc877f0c0b0684005903319090f6e90090a11a3d09e60028c9304f201cc36c85a5002605aa1d3c005230109e613c8013238e00140398ca9074e45c213cc005095609e42548c9884f301cc1d380050016004c3a184990192001436d8ca9191232748b8807d0f0a0a145fc81f101aa1d5a0b5c00519521bc465140f78c02329a036d0cf0e3d004e25691a2801706bc651400580e6001406980db01ba002c009872d196e01fc38584ad218e338a009c00b000a036c65d400b800a037406d800b00da004c039800b074e03dc3a38bf481ef01cc0b5800501ee0e9c00980d30db21b6c1c0887f19b212ac674807302d6001400580d301ee1b6c36c887f19b212a434986a30d361b7436f825504b217c46e686190da22bfc5808627160903de009800501aa002c07b8c0f17ea42cc3a340f78db201cc00280d30db605ac009838110fe21ec005826901a21b6c36c86a30d3612a46218623160219846044013800a037400580db002601b6663866a8027001406a800b01b62ff46a38c31000a03546aa80db17fa002c656807302d6004c0368d6b00d2421a036c6d90d461a6c21f86070c46241c843401382d6002c351869b0952188c32b84c30025002e03984ad2346001406e806d1a820e0436d816b0db2034c396807f10f60342002c00b01ee1c2c07b80050932002c03986db077a0f0433a867107860cac33b82790f02093c05d8d3507b618148a58d168c0b01743b443db9a9612746a8427980e602d43c08d2b093a34d469840f7800a002c0b586d90dba1b6c07b83db23be09e430283810cca372481983e519aa18de1e28ae28c0b00141ed91df0db245fc6c4904f18dd0f6e07b8005093201cc1ed806723fa1e043028d7f09363602302c4990ce201cc3c0816b0db21b6c1c0865f10fe116c06884d115dd0f6e002849900e61b641ed90eb0b4a36221edc16b00161b741ed917d02dd0f6e353869b232105be61e8cdc81ef0014005816b00e605bc8ef827907b6128c24f80f70db231fa1edc6d90d4e1a6c36e8bf51a72372404090e920660f9466a83c52322337213cd1131ab105be002800b00e602d413c915b093a05bc698427989421cf463d8d30816b12640b8406d82e2347a002c00b000a1c2c00280730db60f042568675049e001400580730db601b405a82ad04f212b43388677077a0f0c03c805d1a6a345c0d483da84f301b405a82ad00e6001436d816987820cac1de83c300ba429c3b187af0eee0b5433b80f5895a19c205ac073000a1b6c1e0800b095a05c40b491fd068602d407a416980da01cc0058005095a05c433a85f90f0234ac36d83c1065601e402e86a30d3633f469a861f22ce35dc38990fc800b18dc0b4860500f20174036800b000a471c85080bd0e6a1ebc39586d904f22fd431c8d81010642cc2538c0d181d09e631b81690c0a01e402e806d001600148e390a1017a1cdc3d887710e9a05ac03986d90db60e0443f817902ee0044078817b04f20a1c14582890d4a1cfc3788cd08e7f313c6128cf900a63012352c6db0db205ac1c0887f018a12ac25386a522ca1bc40528c4f00a633e231bc637000a05a403991c70db2169439f4637800a471c69281691a7212ac37886a482d3181403c805d00da002c00291c7214202f439b87b10ee21d340b48637095a19d48fe85f9213235fa31bc06702d601e403986d90db60e0443f8179002209e414584ad0f0219d4068865f0bf203948fe877f182905a68e384ad0cea47f42fc90991a510016302807900ba1b6431b8743017a1cd439b87af0f621c7c3a681690f2a349c302807902d60e040bc800515fb0174035479582d2181403c805d0c6e1d0c05e87350f5e1c7c60181690c6e1e5468e8c6718e51e560b4860500f2017431b874300da05ac60c808115fa1984036807900ba02f439a87af0e3e30043ca806e983305a431b8d3918ae358a57ec081017a1cd43d787770db6) (q (ReplayFast.packedGroup 6 0xe0a1c2c2f507091e3e3a590c88f1712a41e34789896e03423c3d0ed0e711e16072849101510fe61fc83f70d5d1e0e57e90c10e711e0617683148ef31bec81b474d84361d343b9435381b2010c147877886970d2c35083528eff091c88f84448ef301dc884470f80c21c3a3b8c0611aed1dae03e877e8e470abc391476980c644b23b3c07b23711d8e15891f08ec301dc8df40af833e02ba13cc06904f11d7e0cf921c8eb701dc4f6407180ba01c20b9c07902e509060308240812f01dc04b417580f205d20bcc07902f11116031844482ef01e40bb424580c20912124c0610491091e0308246827f017c09f446580fa119204ac0770129026603b80988e231eb438847578f5a1e923a6c7ad0ec11d2e3d7910e8e131ebc38447498f0e1ea23a3c7a10f4d1d0e3d5879e8e7f1eac3ad470d8f621c3239ec7b10f111c663d8875e802f1c6400b47158e2a005a388c711002d1c3638680168e131c2400b406b81b60174035473b80c22baa39cc0f300be437a39bc57920d51cd6028915e8daf1ac436b472d8d6240fa395c6b1208102b603f80ac815301fc05445f18d6617c2192c6b706490c9e35b83268e37019c811446f810611ba239c08308e5094e0338252850b0204142427f810209fa13ec08104f90a0e0408282871f1b6c1c7450d8d6a14322b0c6d90ac1158e36c85628acb1b642b2455f8db2157a0a3c065028d029e03f80a6814b01fc05240ab80fe02aa2f7c6b30bdd17de35985f68be71acc2f945f58d6617d2289c6b50a25143e35a850e8a171ad428545118d6a1442191c6b706450ca635b832886431adc19046d18d621b4236ac6b10da91b4e35886d287231b6c1c8438d8db60e322b3c6d90acd1c4e35c86ce8e171adc82346e180ce405a002c00517cd1a960028bdc8cc700145db4637800a2faa035d1c300d5181638386ee8b77193c15245538aa605fc0be8e708aa73a3c0c08ece88c30ac406f83c5059d11363bc877087b7069c030833323750f1e034844c875f06d42d1432d8dce0f82169cf7f06663bda140c7870f39090e3d7874a812701dc06c828f0086024a0eec017234a1daa057c0ef027d01ce019843c80df00145e9400b800a002c5dd401385de1a3a005c00517ae002c1c0801300de01cc8e3800503ba02bc12b8bd2815f00145e786d90dbe1b6c5e182a5015d0776002903a801701cc8e3800a82df06c40684169806a10f2037c3a7000a2f8436e801307ca01cc8e380050db21b6c5e58bcf177e0f6c1c0806f078a12e4571867108be132456f4013800a2f840098073238e01ba07bc4b723f901ce1d783a70db201cc81980f6817b154c34740af851227ba039c0af00e60cb40d380790d4e1a6c36e86db07ca090c06380bd1a22352c6dc8ccb00c20f1406f91591b6606e41aa8c7506662a2c1c086650cae34ac8c782d2817b090c06386dd00e60f9405786a70d361b7c36d80f703720d5405e828102de32c466a8c55066605a41cd86870cae2a5a0b7c2870d4e1a6c1aa816f0aa60cb40d380790dc20f1406f8461078e18d40ee8c5b065e05a21e3cd1d03bb0184852416982de154c36d81dc817b1a9c34d83550dba0f9419685bb017a0f1c65940bd82de154c0d380790db60f1406f84610c0a017c05e873b0f561e0c31b86390c6a33f419981688c6f069c68e8d39066628ea121c6d9188e03da0eec63502d344dc54540f7815e03da05ac061048502be03986df0db602bc0408281050a009c10082ab016a03848b480b50d4e1a6c0d88355036a06c40028bc7206a2f9c0ee8bb6816b01cc05780810db60a140f880b50dc200145e38bbf227e01841e291e0816b020436d8281050e02d419681a700f21b840028bc7177e44fc03083c5214902be03986a70d3605a40578d111a5618dc0d881b506aa31d43318db28c6f34ac0fc80611a96332c1e280df23c102be0b486a70d3618dc0d881b506aa02bc0da81b119fa34c462f855103bb0ccc61e81dc8c6f05a403986a70d361b741f2863703720d543528381000a1b6c5e38bcf177e2edc1e2833315151a960dc832d1a3e33f46598c5f00c20f1406f8333221505a6352800b0db240cc0398005015e40d40a781688dc300145e746a5895a1b642d286368cd71cec05e46378dba01cc1f283db800a1b6436d8bcb179e2efc81a83810c6d05a6353869b0dba0d341f0816e80e70ebc1d38073000a2f82039c0130e8601cc37086a70d360f6c1aa8169036a19ac8e28785032a01e400286d9178e2edc5f78bbf17862ec40308333093e010c0bf80d70f16117c4c0466b802601ba1edc01307b601ca331c3330db21b6c1c0874887b706e407b406f800a01bc5e543af800a2eea039c073074f00145eb427981d609ce25480d082e3139c81540738db601cc0408285004e05a40b5c0eb216905a600980f7800a2fbc3788be6816f25e41d0898c80df001403740af8d4e1a6c1aa80050db21b6c5e38bb717ae40d467940738016004c0028be100df18e45f7400b97960016005827300de03dc0b580af016e002c002807300ba1b6c6448c8d02d2020485c8285050e0ef41e081f121b905a6002816b015e02dc00580730db60e9c0b48c8a82d701cc005817102d601be07b800b000a322464682af00de1c2a0b5c00b02d609ce03981718db60f0419d8005191d05ae0b580dd01b6002c00291a91909) (ReplayFast.packedGroup 6 0xa2c7ac4ecb8b8a179a760c0811d8243340bf81811d954336760807f010239940be8e88a19315d40f48194a0d720ac412906b104d431e22f863ca18b020c7bac56b21693bbe138845f1f663bbc1998f74a187041418b50bb8b8a09c485cc45f0c8542d627685649e1f19241534ec180fe020473e8f0f03063b02859c39710913cb601d8c0d89363032789c2d7054d3b1611482a89d1b01fc7468ec49d9b13842c0902a9d1b3cb476681811d193b167628f129d8701fc7888e7f03063b0a856c02b00361adc35a8138a157195c79b475b80762bf48de875aa15314cc28050a791be14cc48050a183c20f8a84fc07f0aea42760f18194a13715f484bc39b0ded42561cb83caa12300ac0638146a11b032406380830dce1c0c382888b0b4619c4440856310fe160432b8feaa10f0b0433f506b8a6613842804ec59d8a060c7404f2d82fa05fc7354edb9db63cb40c08eaca0cb014405450478cc21bd2821c27107054106105820d0d5d40fe357820d072540ee2d180c309b540d607584daa06701840f98708a0470aec0d79128a02f07cc10d4f7f82560ca277bc04d01c60a6c0544ee781ce3b960d980d09db3039c76bc1b501a117ae31585ea9dab17142f44ecf9b820e4a747c2c90791373676b8ed90c723b526e4c2892361371630a82529b73069407981729b6715bc0cb411589fa045457e474181de03cc72e41158e8204526d6c70d0e41369e02b80369b3b07d414691b09b2f17546c6c6bd0d5d113615682cf089a46c26c4c4a30bfa11126c0c091090135fe31f8d7b872a09a41c642a18542038c0544d7784e2195c7dc4d6b8762359e182838c8b23164433286f29ac715ec05181989ab315142df4d4b920e0f9a6a3c5470dad30f61ca8c3c9a53137c2968500991f170c2f34c758a8e15d42df494985ae0f9a4a1c3770e55248e1b98909824e0c8a477c2290641233e097836b064522c637f86ee906315c428547e18cae1bd22adccdf12861f842ad84d312451f862958d4b1a56248a2adc07900ee233c3f08189020a01f42ad855911de342c484455b919e1f842ad894900f201dc0c48105022222c441886a112630dcc19148cf9a52248c2ba8d471262242403c807d00ee30a44778c8f20b6142c63a88ce9a5301f403c89311a5135562858d518d5217ba6a3c9311a8e24226a5c55b0a8e25226a3c55b129235042a389229a8301e403e85589a7b13b482d4d398b2e11ba69ac4ed0a1524c62b786d90ab625243588cdf12861bec49886ee9a63039426d48b18ab625246279065116134ae2c285aa9a5315644844d278db21bba692c6fb0ddd347e10b82949a3b1a2c2f44d1781ca02a2688d0610d3a17c22adc55b18e623bc36385710a62248a2adc55b18e623bc363852b191e1432687c5810b59342e2b584ed0a19341e17f83928abb163c2ae4d0189da14421c3c39b070d33f603b807b18fd33e62b68cf38146065a676c70305c61a1a674c5330d8d338e118826699b310bc2894cd18e021bba658c57d0de5318e17683a1066d221617e832490cf10d42fa455b90ce2424082807900fa01dc614855b031223bc3468cb10fc1219e4338cdf18c5219e66c907d124604142b4807900ee06243f08cd1110a219c37b857d0ac1337e03e807b19a9337631586c499b3041426e84ed11de335e297850099ab195c3204867872a15a436c838f0d320c1437788670e0a0e844584cd180f201ec1c49175070e0bbc4338395073620c4458835719971c140f483e2998f15bc2b04cc3885e416265fc2eb062d32ee2e980368ab316042ac4c8f80f201f426e84ed191d32de38182e307cd32ce38186ee996304d418b8830995b174c2e88036994f06fc2d84ca389da157a64ac37507bd324e03e807b0c81323e2ad890883cf079c0eb80d0991b14ac3634c87826a0c9a642c52b190304a42864c7f85920a4a63dc111031131d6203847e98e714bc3634c6f84620c82635c3950795319e177838898c724c44a14c5f8a7a1b3a62dc07d00ee11f262bc07d00f630c262ac3690651314616b83e0989f01e403b8c43838e061a61ec1bf07c524c603e807b0c8a24c4618c5c50c8530a6270855a984f01843c89123216244a400680b4984b15ec78380d100fe065260cc56d0ac9305602880a6981f30540d28c0e982b305477281ad1e6930560d581a7035e3b9a56fc0e915bd303e0d481a71e0530361f88bf4981306d407490b4980b0104601c0dd15f9300606c8479008a025a5fec57503312fe60208bf5888a01b457e4bef8d0a2fae256866e97cf193c24b4be1818a19c25eec72b0dae07ba5ebc3c5034201aa5e9c1ab066604fa5e7c71f15f907760ee80b48c2312ac2d1460b8c1618443574bcb8af21bba1ffc3ff07fa1aba5ddc48f17752f1e3008071178742fc05a43db86660f6c8628240977f0ccc077873b218a04fa169c2d31f952eee1ee86ee976f15fc0e64bb185fa0c82580c065036e034257fcafd237a025251dca3b07792bbe2d3859c82df01940b74aeb8b8617a23cfc0d50f3d2b8e2a5817895bf16d40f74a8b8aee1bba51dc3bf13df0c141c949ed8c920aa24bcc3b301a1241e0dd816a90f706ec82147b181f2051a3d7c1b700ca45a23d6c03b02fe01aa3d5c4b90ce51ea625a83c68f4f454c0e647a589d21a3a3d0c5770a191e7e01d8afc8f3b412438a479585de))))) (q (q (q (ReplayFast.packedGroup 6 0x2a2920c47108de13b41fa8510a47f11c423784010ac148f600f827ea477181c3b45239804248de253846ea46b1bb4919c56124631ab41c9522f80f201ec633522d818a48ae13f803508dd48a62e48642a44f181c311855aa44b04a42885223806a094a910c1ed0b7d4876206847e919b316c4665219820a0c6a466c07d00f62334322864b11a7335446948cd98ae23343238cdf1269485e182834ca42b0dec81b52138d7248461bd86d0a41b1ae41c4520b8d7a0d44904c6ab0c3d481e06e8768a183430457e5205807a2f5a900c2ff071d47fe3d88166a3fb039405551fb851211825fac4b30cdd1da65fa8768849307e412451f980a604e2587c62b0c522c3a8fbc40d1da947d62068d808a4f14bc26f8526a3e715c428651f18b1e05c28f7cb83081a2da23b0c03b0ec147b64ad8961081a25728f5ca19081a28228f4c4ed0ac1479e2eb8036a3cb0e4c1e05041a0820a128f1c3730da1465e2ba8701232d47860ff8252a3bf01e407981a50e2d4776297853111c5476e176868ea28b181c8a251d98af606623b2c765016907f60fe868ea3af03041ba82e8a3ab0d8c43751d384b617c28e8c1ab1ab91e9e0cf80db0f4d473e2d9815ea39b01ec0fc870ca3931aa42884e518b46161472851c58aee10d46a885108cc701942908662a3830ccc3af47a78f4e2bf204bc28f012d46fe322908ca37709c480c51b98cba46ae1d086f4a353071c2d851a583f21c3a8d1c2170635289615a8a24a34300ec3c1519980ce09828cbc6490ddd4656033915ea32716cc2d1518f8b9e17c28c6c1c90e1d462635b902ca30f1fac0e388ba8c431c0c895461d8c421a7430e514f83e6453a6ffc4e109fd375609c815c9ba7374c6ea81811bfd374e0c1817d1ba536b66d68afca3070d948b24bf5802a001c5fa51818c8a17ba20bc4170e7a1c828bfc395230945ee16e83e6a2f31aec1b082f8a2e319343774bf987d62fe28b6d20f05a145ae03480651cae37ec28d8e50a00f19c43104f9986f615247cc8f9aa00b19743794f9b80ca01a47f18fd90a363bea7ccc0cd0196168a7c7d0051f323e3c2fe8f9aa00b45ac80285ff200d45ae3008607201d459e0348fd8a2cb032c033806506961aec1a882f9060a0ef28b1c3a10ded457e1608260a2bb0bb426f868ea2b715bc37751598c9a17da8abc5cf0c3d453e157870e8ed31da405a514d8d521ab4107514b850a4526182838ea28b0af405a5143818a19d28a0c0f1030205d289fc55102f144f620186ae84930ad4124513b840e09fa89cc101028d44de259840308dd44d61af83e2a26305b42ab512d8122062a895c6db0ddd449e38286eea24b1e2c22b511f8d760d94369511d8a7a416a88dc68b063144662e285e4a22f0d6c83b51138366370287dd06b0d1218f2874c68909f617a2873c6ed032a064c02680a8a11b173c2f7506b8b0215527f0c64f01460a9a7e8c421086600da797c36f02c501ce00e80729dfb0e841e54ee38a76342a761c4dd0d1d3a6608283189cf72f0c0464d7780fe0204326823705512f0e03f808105ae08a4151454f8dfe1504369432f80fe07840c842fb885e115a046c08d05f60dd442190911116032404180810ce2195c77e8fad1fc23cbc37a86f30c760cbc2be854f09ba159c43f481997862bf217dc375011a0b8c84680c721d104262a38942811b0dd408482fb0e0a023440c85470da6032406386b9101619d41e0866107523f4240cc375018e020413883c107523e9a046c2fb2192042404683750192031c04088150fde20642668953078219c46bb481991b60244138807f01023a623e3c21705210bee04682fb102a444408447b58b921a3a3d6c28f1d311e76041865b8ade158a231c19d0f590bee08483750192031c17d859d078211741d48fce88bb163c2c2890087130dd417c42fb8dfe0dd413686d085f31bfc368426d8192031c041869f021f168c2b3410986ea020c0848859021e214c862885104da34a42be81050ac6159c2b786ad0f8e0c8c088881884db01fc29684df0b5a06fc280810503221f1c0be8ec2821f01fc08787c721f6043c3e3885900fe21441368197020a34a2136c8590afe2144270857b20562122087c16d236e2162084c08d10e20dd408490c90f8e05b488b87f282131bfc1ba808310a615a42b2869f0a8e1b4a046c3752122020c873907d20d6444c3e388592232214404688530ad2158c2b2857d09ba1a7c354852f0a461bcc361843f0bfa194c30c8868811b21443da807f00ea02040b684e11852155c04688490122117473e8e7b0312061c136810f02121e74057408d893a05b43da807f00ea0204266886d04e2118c73e8ee30712021c04681ad0d160bec17c863f0e1a196c8e55119a18a214c0b69117810209c478f416183da058288ac1ed07cd444e873911185ea443e1d49042a21b07b41f1510b98e61f4a87ec40d0bc941ae864885921fa41aa884c40d09fd441632286eea1ff117c80a4d77875235da835c2f500fe07840ca81910ade0414093831720d543f603f90fb8af207840ca50f982da46da87bc09105820a4a877c6530de943ae1d486f4a1d30f041f050e786ea4244363852b0a6220140f68164a1cb14dc28550e3845a0a8a870c07f01020b7478750df85da0c5a864c07f219143760828196a1a3085c8b050cd851a0a247514f599d22) (q (ReplayFast.packedGroup 6 0x8ac07280a6a5eb296452d92ed8cc242ba949c7130a56471a2ecc4030bb149361ca83c89da3084418a4ec99d923b440bf8e789283250413484590c861704926525d89ea15828bdc459186125064a0826908b245ea925c40d08f545ee16e870324ba19028a5d17b0a052506134829925d611644a08c3124522dec32186410b82194c9448b7f0d8e14c42698b729283250413d826905324b9436d8459252634942b4914b0a561c4c618924aa5070444976524ba45214b45cd514b84d230c49418269249626e42c286f722c60e548a58984a4970444925529384d211646189292a5df1034976c4df0a054a4e4a0829925ca116426992930a5e4aae2968b9ea52709a494986c7244e2e7a949d29313712506134829925ca1b6c22c8941255634942b48c31149e29dc29692eca557116414c826925d64aac380856922561a4434a92eea5e3137c88452ef9862190432986610c3229fa955c29925ca1164134894125e24bbc95552f38db60c146cb52f19862293a977c52f25db30c44b991a914ed4bae1fd84af08dd4ba6356838ea5cf46145cf52e58ade158491984f5080209ec2379045013e04940cb52e3845a0a92970c2ed25bf139c34742998532121c96d52dd860a0edc1c652db85b60a9a742ce811d0e1bc474252d998f61f6296bc07900ee31ea96ac6ff23d14b4e35c8622a5a3031423a52c1a53e4b0427792caa59f0d8c12f52c989de4b22966c58f0ded4a8e29f92a2a58f160437b52a384f6020c94f92a3259a406c2bb850b258e1432839c6bb20e54b3601092cb894e11d2964c4bf08e94b1e1fa811d006d4b1632b92c38b1e1bca960c5770906142a95ec3f525794afe2a0850ca53f13b494f52bd8a82142a94fc53f20b5493e067924e8fcb04148cd42998fca0a6494f438387360e0a95dc39506694ae61768318a56f132c06852a380524a8a95ac3950ded4ace0df83caa5631ac437e86eea55f0b041e752ad85b60aaa955cc3115054aa60e980d0a54f093c30e52a583be0652951c0cd08e94a8608c8196a53f129c927529d8222466a94cc4b3249d49c62019270a27f083489f524f850a00d423a42998992493c134845905323354134845924524a5c5c0429989920a649278c7325314a6e31486c4a53309a422c8cd508b248a45d6929788564232938c3f50bdd493e14c84c904d21164938924ea52b12cc3385293986233a44e24299894e0a62946c42b24a149262e792888d9b071c0c546cb85ae492214cc7e509924a3423a83f508061004338827b209e4a2494982990d9a1b2c35886db0d5e0c141298264a5271b3436586b10db61abc182929184a6098a366c6cd08ad4a3e1db834ea51b1ac436d84850ddd4a2e132829904c54a2635c8618a50f195c3308ba0a50b195c3308b80a4fb195c3308a84a4e7163c8b1526b8b02458a8ffc581236b071c2d650d58222062a817c58f1f9d249626f89249a4b1ac4692499189c246d23f2c9910fc9349e26f8cd69323119c2b680a31322065486a802301ce074c6e04cf9a3fe05920eac1d5032922c635888b09323028c2b6846708d2020c13d8cf9032a158407e81490d3e1ab4817838f03660f644c8806702aa2e9e1a883be932300dc773805305551f962b685610d2e1aa43f28991174e09a422c927d249d2e9e13484591a4e1c0437d926b18622dfc83e8b7293231f94922856d0ac21aa434f869708ce116493989910ce249f45d352818cae1bca5d3c2691862186c66a9229174d49fe2c285ac93232644935d26b050932ce1cd8b1293231b642b68cb304d211642668c31250626449138b0707364a024c8c991073649fa941c99b244e2cda939c26908b2132493e9272a4d7080493552818f2a2c1a93fc795132149f689f82849a4f15b4693527b8a5a13fa93cc39b230944fe10085f08fcb15b42b084f50d521a7c89f84c70fc949c66398c3124c333545d549258222335a3f2c27b08ce09a42648671099211a404184590fca493c938803719aa23ca3f2c4c908d2020c22c926124e204e401b806700d2188c66a87e51249498661892611a52044466a89c2a4ef044486f52758222140289fc56d0ac209ec27a86a908d209a4264808308b244fc01b927124e730c43208657150149c621c926f847217d2936c68b062d49ae24185f4a4d327240888b84a4cf197437a5265a1be2152931c211063549866188cd51739497e0888316a4bb194c343525b8b82190a92cc5852009495e088831aa4ab071c929c39b0795492e9258500a4a308b42fb524f986233545be46cb8d96115a926c22d0be1492e3448642a49308b4155524786ea09920c2c1c7030949161038284a44f044469451e985ae45f28e6c1c716913b860888504928330c453247e58fca250408886610b0a3b828e3c50122f71a3418b513f99aa20d27acd0cd1eb1408e0309022a1f7036c0e6503b895640ea5dfc1ab177d0f6e15d83da812f010c04b50e580c2473280bc65721f532a60d4913e98eb078c63a4c9d807e405a2aec4e70ab91d9e15b87668ec7037c3b14c998ae24392645c56b23d13226381917a8a9f0de42a74adf8c4a323a352c1bb077d1a6e0da8ade815f017c057465980f21b6403e8c9d209e326403d8c8b238e322432c8ca90d461a6c9134663819601a435286d9019a198c2d28004a4870bfc1c65117824e445a916d22d247a) (ReplayFast.packedGroup 6 0x48fa8d4c30526d615dc36d850b0a5646a29adc04d01c602928d4c6b508b2129c23a8d9726b64c3c8d49015136d273e9a4936108b2273c5c99015173d48962bc9224a6e344ec1c646238d521a7c311536f8ba617ba91ad23526db09fc1c9459f8aee129c2cf8475080248929b5c6b50c8e15dc31053698d420e3a9a4d361269225829b3c68d20d54d969b283908c470944311536584d2190a9a4d34905314d8e1ca8390a6934d2436352db8c8e122496d536199160a6298cc319263217a29afc10503114d7608290dea6b74bd45a353598ba6088c2f853578ba6089c2f85355880e3b52621c09118854d461b191eca69314ac960531f87ea48da98cc407020a144298bca5901222752987d2f517454bb629f850ca577437c36381050a561432949d0ff16a5273e32289cea5131a3c1768aaaa4e317148ed89e2a46b1a8430c4d1d9a3a0c52816c6db2059484e33086f2a3db093c98751a785d60e325b0c4a7099a11c250fc18108fd273e93892ca935b1a4434a8618934b0bac1c94299853213244b049a38d421aac30c4961894e11c23a6c4e109c7163c81542998e9a0a643248647246a138c4b086451356116485789a30cc226b24d1c645135619244ae821708b242bc329878126a225fa4b5c5211ce925864b0874d0532138c32286e508b225ac4d1930b0c8e2d4c10b86470dca4c143c08aa89347191c97586450c9211645088c31215e4d241348653251218749a886ab047e277c1c689a185da4aea4b5cb7f25ea484c5bd49618e9a138c14c86470c8a19244b5896125d61164362862723d925ae32486450c8e1bb44b092eb08b242bc9a4865326ad2586975845914164bd48f6474d85321924323923509c6274452a896d0122191c4b58a5489c71164271874d263625824b1c549206d258614c86450c92191c91a89610dca116497a89c118e6484c4e249618e9a4c64271474d89c61d3414c86490c8e48d44b086450c8e268c22c8963263e269c389852b0a8e34ac4d04963a5da26924b0c74d09c60a6432386452662044422c92f5262e2d82404c68d0631138e27193550531138e14c86490c8e48d43a684e30c8a25840888c732526288a271c8cd0c9211644e78a1f09c64bd44b144e3881a19241be8459022211fc047840d215e30c43338661101247dc28182151b3a138c27291a686c30c146b583b10d760d8489d834c943f191c32492ed1405273e322864925ea287a3a6c2990c92191c91a864508b21d349aa89cea6af187489d9232a6ab1bb422c8c3104d248ca4e7ca5912e6024423e8a5892ab15244a1474d8532192432392350532192422c837d0c8a191c4aa89d50e9a273a9a9c5850de548d6376820b24694d4632392eb254d4d3e2998a78a6970f3c9a58296997717dc2f8843919754d361ca907ea697060c18d534994164bb450653478a622dca9a2c2e307c14d0e3ab9128a683071c1e7533f8ada119c92585610d521ab4829838f0bea122413f8195013a009c889533d8d56414a8e9d1d30da14cee35e8350a673173c97ec6bd25f94cde568932114394cd62c29333a56a0e3a952c3a12309027604e92a4a663085c92b532f8df64c1214cc4c905314cb61ca838ca65734a45cf53299af61bd2993c2e501a14c961af9216a60b1aec915c3650da143a6127919095d7085c575495b8ca618f214cd22b2496256c14c896d21d24c144d550e988b24bd44d692eb215e194c30e823f19da093c4ca90e912fd4c66048896b88b211f214cd30512b60a644b551eb809e02b24b5c45925d625ac97a91eb23db4c2c5a68b4f042e42bc18a865305da18741278aa8a3d74bd45058a0d215e194c30e91eb19da27ca8f5c23f049e277c874c2ed20ad25ae4e8930b14a9256e98282992456492c8f58c7312d611644ad91ed1ad643a498d89c525ea48344e050e993464c644be85c5042e43a48ed51eda5d611648f6931b1336271497a86b1094e270423786b90802100c9798619130a4c8e32991aaa3db4bac22c89a71346129c85792f508de194c4d284032511256e22c895b23da11ea990c2170f014c7e4d1821723461b1c27e8ed492d72554982845912d54c76350838892d725ac4b9931b881a30c423f828d23ed492e2b79232a27b100489e51eba60a47aa91fd2f5144d47ae91f829923d6492c088845926164c6622c92f523462d865b2929316c1492e08884592632492c51192f52526287a98cd2eb08b2280450390af25ea194c5019289080648da8f5d1eb08b24c2c98bc4d3022233a418d821716b147ae26991eaa5f31b1418d83170bc64be28f5d1eb19d227fa8f5c11119d20c5c8f592f8a47f48fc982d271246d4bd62e486610c7948fe91592eb06fa11641c88393072a1a8435592f5247e1d363a68c30a5eb411c53f923d0de948fe97a90af247b194c30c474d881a42bc15c847f23ee024404781f50e9a36725d3c5332351082e982923d245a44ec041923f032a033c23590450ac2065c82f820b0d3e05240aa81e1174d4c56329861ca62712cc0685311860a0ec41c7530f8d7a485a986d12b0d2e1582985c09108f948ae14c84a724554c2610b930781220a52982c03104fd4c0e048847ea603013c05352ff85da3b4297bc1c71df94b9616d82a49283437c568429985324b944a092f6a5fb093c30f52fb85b64b8a97cc68d0a054bde16d82a5054e))) (q (ReplayFast.packedGroup 6 0xbfc9d5440f85fe4f5c2074471896211c29d5c37118dd4e1e11885f2a61f44fc9da90e701864ea28c6d05306412c7e5909163222e2aca11dc13104760c9a162c30f267e2554162489d8b021bca3a6d3eb059701440cb42c5a67e0b2c2b78dff0afa4f747cc933d0b164ea435686a10aca020c16286e527aa1b440ad90608b174cfc2b78dff267a0c1435d936d227e007c37293d527d6055436842cb8e9a4cfc9e993e1163e17e42e786b927ce4a5c36085db270e463432b8c93275627d454f889d25021bd42c585890cf619fc1d682cb261d4eae8d5937f13c146365638a15121a2ccc176918d0f014e1e835858108be4e1c9408b50963f4f843a6933f267a4eac58f93fb27ff19842e486f526c618fa9fecfd10bdd4fee5ca8ac516624fe632b91aa963f41ac2c0845f24262c7c8b18aaea7eb152438953f384ae187a9f8c585242546368d5916320ae3bf410986670cca162c8c6538789c216049f886e50dda41842958501270e16b29f3d33f27574f4c9da53a9877e0e3a9d3c5851f314da6164867ca45710cc2f9474da67e1d34915865706f21bd417c839526d148ae99f874d0dfe4e54915920d27e62e849f38dfea457191498e913e8e9b4cf499f93e10e9a37fc2be9213250215f47cc892916762e8416291630d721b949158ace8e9b4f849e993f50e9a195c9da93a727524eaa9dac3050d764db401a93b48e9b4f845c5874d16b94fde16382c30cd54fd65a58b7727522db29f9cb8b16ba4eb45d053e1a7c219149f8d13f0be20bac768533d8c9610ac99e53aba7562cb29ead3dd21ce03142d1533fa7aa080c99f903b1bfd4fbe1df905ea7db0b2432b867ea67f15bc99f5343896211ba99fd3e10c8a460489f843308421ab4185830d208a11bc2b24dff8ade4cfc2b145cd84d218fa101c2030b9a29d49e98c7314c117369e982030b9a29ac9ea8a5f1d9a29f2488c4071bfd17369ea820327a6173431a853312221aac2c08dff080e460494093c692234f4c9ea820327de18d69db8a548b9b4f4c6398a6289ff20a452b882b275229ec207c645058b44fc99e830b061a3f42101d3d5040618d45ab8b8d27a62dc42968a17058a2b2426f82ed122a24442ed84ff0a021ed43478407081e10240858b970b9a46fc3868b990f46195c317867a858b245448885db0db60c146bf8b971b1a137427f8407237e2e6432b85b10b5619fc33d81a30b12037c162930fa68618ba949c24d0c3d18d6949863509c214b42718b5e8c6b4a4c2708501020a37fc203930f13224fb41828ecd0c694c3e5af845f27524c3c8df8ba4a5274f4c9498b788407080c83e93d318e62db2101d3d518e6080a0b9c645231d011e3c0804705da476c2e6817291c719142fb420384064edc47153bf83c24cce1ba8166a04b0c145a7c581266523061ca838e8407238c9e988c31182160437992130cae2d3c1018b5091c74f4c4718b4a82e740ac34790250352172c078817291c74f4c22f88e511c64ea497a8b7716ea080e32291bf231e10cc2108203277d18d6559906b0b020bb405e86350de505ce0b987510e294fbe2708dff0a02101c08293eda7c2414c9b685f5003e1bb49f5c193032e038405453e98cae19ea6c6c6b30b9e36329f3c57d24254f9611985f6887315ec3258021014210e496553e385da0cd29f0c6ab0ba64db29efcb8d09c22de29eec0c7272d4d869e69360a7ab10ac9ea53b5806213dc9da53dba77a0e329ecc02701a14f5e016936ca7ab4e5426487070c964f5494b93110d7e4ed42f786ab26d94f5635486ad20a617d29e9c42f275d4f460428480a27f4db489f8392a79f172432a863ea79b12c42d153cb8ce218629e4ca6d23e2295a9e3ca5d276e29ca9e2c1b303254f0e1c7839101024ef29e0c08107214efe9b693bd86160c3401b53bb80fe065a39bc1290af2065c9b68737003e02a2965d2cb092d4ee61fa846ea76f117c83553b58d661b6c18585d30d5d4ece12b86d09aff17243308d7f0de94ec632b9352a75f15e4094853f0a254e4e35e824f0b9e186a346c4dd0d1a4e4a9d6c45f25e943a635e90e8a75746ac560532587624c929d4c65720524d8c3f053a7963646ac555533d8bde4cf42fb53a5a34e0c529d1c45f08f54e8622f8cd5273f09a49c7838ca73b1374285539b820a498a9ccc42f237d4e5e0dd905ea52f192c94b53958d66192c816506b8b0241ac34486430dee4d8e1349362a727430c288539196c24e3e1ca87e096c31aec182838d22762d829c6c64b086a42329c5c2c926954e261ca91eca1bb0c6414a808521b94e1e08281bf03254e162a4872ca6830b249a05383842217ca9c0c52d1a554dfe164867ea6fb08449bdc5cf0be54cfe2b7924b0416192c99f5379851e0c6a9bbc4350c964dba9bac2170bd14d261fa8472a5b7088c80d52bd809a0292951c64b0bdd48fe2a08942a02b1924895459f8b3e0a649b089610aee129c23a840125792d861b392168b3f4d845b093610b3e25824e7c2172631167e9a4859f14fa4d8453a84592029167e4e7829926c2167a918cac923534c8450b49ef8d7a175c35749cf853215dc9a49361139e46a4951923125b6144408289ef247e2504964c58126c61bda8d4d2c92352120c2bb850b0a22041491f89410a564dce2c085aaa47f437c56451a988b242bc329904f2352101c76a8217254e) (q (ReplayFast.packedGroup 6 0x15bc987838f07264ea434b93dd0366158c10581950532122c3024b3b842e295e18d8315020a1a2c9f08510913b295c1c7454f880e144a27fc4ed261d104e110822f006d027635e824f0baa112430f4095808e080c04a8b9f16fe027435682eb0d321aac185841309fe2e4c270906b0c06227227fc56f198e15942be921325021bcc5d48bab0ca6467c97592348827080c0238095173e02741828ad71686083685a91630b022e4a04ec095008e080c99a8b9e812b011c27f8b3b143a29f404a8217060a1e045684095812a011c59d84ff14fa171404e93df23b635fc5688ba31ad61af489d9324813b011c50e821726220e3c86e8ad0812b011c59d8a1d09fe29f410b892f125608340bd8b3d013a153c76591f70f022b446bf8ed50826025413492dd14c102760238b3b143a13fc53e8217041a02748fb8b5ea3b30dd465b4b3ba3b2011c10684ff266a0bac1828b3b202313849d54095842e347c80882910c62036404a91330f45476699a90b58d5a4c3a04ec4ff27ae0e3c9b683950ade027485a83b728164f6285ad3d70ade011c9d490b5272e158c986859f0e0d43761ca856f05da437437b82690afa48ca8cfc70306c1083602384ff14d6284410b8781157e0c141c9936d1afe09a489d820d1706423c35e919ea2f731cc5b9515f866a0f2411f915e9e0f40ac5b24b618c4e323a5aac62b15552cee9188a7495573b2c33e8289211d24c6329863e9233085c3a9ced50d9f13f418d454f971a287498d8b5e86db4bc45ab43618c8e40b2023c753278e080c02383610a9e2dca1b0c04728121d4c9e38203008e0d845658b8709c20db453b82ed0f6a48345cd436d86da011e3a993c704062cec023933f15562e1a023c753278e080c59d8b59123a24640bd837d15961b3c5b98b55170e24c453b82ed062e139c0234b558ea64f1c1018acb0d9e2dcc2bc94028d9f1d4c9e3820316762d6448e891902f60df495b8b8709c21b3c53b82ed008e0c5a59dd3c704061d4c36d857b27422e749c88753278e080c5658b370db615ec9d093f917392aae5b08a57872a4b3250dc30526e2485a3a9cf07278e286c1b0875316aa2aac2e284e70b1e40ac9448a56955717145368a131582085c1768b3b0af22aac3474b5586da286a3a9d3c71e0e286c1b0906d0af61b6c9d08b5506fa05ec1e185c509ce163c966868f22f61bcc2ab82f305da199c3a94b558b8a29b45098ac1042e2cee176868f26322aae26f8b6c94373c1c9e3906d14362aac1828b61072a35fc9668a6d14262d549b08b89042e47dc389853d16d92aae9e3906d1e0e1714a028aab142649cc4f14aaba78e3c1c8368a1b0b8a501459d821725a61e048f88aaa967750345364a1ba78e41b4783857b14362d841ca857b0db64e84966936094371b6c9d08b3b23b2286c9fc89e2a3b3476496292d2a81b49cc5184b3b965a4b1459d5405965a29349708aa0a6c31f845c552d394da4c8456051d9959e4c8453d40a181424762943d321156d45ee9408a7a9e0f15bc9e386b1040645ec37f836d22564d8498786510d521ab478393d7071e0e4c9b683b304d244ec01380d108ce196c25c84b525a64a1a8bdc56f278e1b6c987933f0d5a4e849eb839326da09a404e917b27de4f64233865b097212d43119287a50e423a8bdd30f0d5a0e4c13493d70ade4e5c8bd540389da4afa98cc2ed23b6137498c5361a61e1ab41c783b30d621bfc2b7912b0db64d84a02865b2806168a2a7c5790a9d502e233906f0cb55026987869f0711153e2a7869f257d501e29692f0a80b15ec9d0540383c2031487354018b02171427386f70d1e0e54175838ea637117c98d53fb86e21b529f3c37b0da94f8620385e8a7ab195c84753c7a30a0e541c78391061609fa95fc129257d4ed68618192a75717143474fc78cae0b247e353a18c8e349299fc56f261e1a7c356936d0726007c89d93eb04164f742d193a9018a0d9c05483510292065281fc6db207e4db28bdd17b0ac54ade95b856f261e1ab499ed3d726da0e4c00f802707a70f4c105c56f0416158a987c56f198e15949ee93cca56f1524839856f256e1ab49eb93a903a64e5c0ca84870ac542d62b793d72752074c9cb90b4a56f3064663846727ba168a85ac56309160652498c2ff026a24c2847c5c50c7d37fe0a5814f03252c7e21493ae94c312ec95b478980d21e22489c579216924461ff83c68d9f0bfc82983710e15162e203918086db0bfc1b6918c87a7345c604819484074cf436782030ade37fc9ee83d30b164ea435688b1a79a15921e9cdff267e15bc36d88b10dfe4f742d180c9018a12c482f90e70aca0f4c34f86d08d9f0bfc36748d781d60ba2367d053024e0c9a31ac0cf09b50b1680e86c684070b14360820309ff0bfc207c36f12110b1616284ff081e29b49d58b8c881f13fc31a8203142e244c367840f17311b3e17f865726fe423c59a4635a7a60b149d5938114c113fe99e863509fe080c5af892b081e0bfc9d08ba489ff0b149d584fe8c6b18d4367820305fe423a367c9550c6b4cf49e9863504061b3c5a988f908be405c2078b848d9f18d4101858109c22444367840f2056235a488c6350406160480b845f163d1b3e270902b16d518d616293d3275618d498786a10d564ed49e386cf230214ac48853b58b024a02987c52d0b0216b40df930ea757) (ReplayFast.packedGroup 6 0x1a1aa21c0a705555106217908ca87f477447c852d1255136605184d8a57f15e495f543d8c9a4942433c64b10cd025e06c809698eb1bf463a543b8ade49729abc64d26ad34d62b58d34a207017c8815379a6f20f3a755c28b1d5550e616d822904cd50de116918ea86b17bc9ac8fd0a86703a48b454318a7647ca1e6c2c90799488629d9220a85f0a14154542d819e19c2a15c07f0106125aa14c0830ac9509e7f185211fad50960a18350a8471a7c3508102a843174421385eea83f0e6c37a541d8c8a10ec9f2541b877a0d32a0cc34b04aa17c4a0bc6ab0d3a0d3aa0ac5d30446092c1075413a1b21c82a08c0c70b45184e30986aea81f0d8c133540d83760ef2a05c6bd0c3d50269db8046a67b4ef499e5405877a06cc0ca54038af204a49dd533d8af2406c99e8036a80306cc9d453ef85fa365a9f0c271070d4ede36d8cd09f4704a47714f9d85120f227adc42709de14427acc08107253d5e1cd92c69ea719142f847ad9f3a1eb47a94f559eb23e7c74d828f1ea93a9e04193b69d3f06ec1c74e959d2a3e8c753828d1eb53a5674a8289051e3a7a74ace9505163d5a9efc5a30ac54f661008282a7af0bfc19153c984e20a429e3c27118cd4ede1fa8036a64b4c944ed53ab8b1e16145c653a1a2c22c129cec59f080913fe06184fea72f049c0b1539184e20a529b8ca9f0b022a829b0c56f09ea331c9a2d3430ac94cfe27384df16e14cf69548121020605440c952d38d7a4b74357511fa23e4b4a99bc58516194cd61a881010d5d4c961388a46a63717c43558320a63317c435585d10ba60c9c08fc11f006d4c3e1808303006d4b7618392dc8f0b01443c2530d8372059296ec309006d4b4e57683a9154d2db62c28b6ca563198458b4a8f8dea2a3c37952a98af2406c01b81210a1933462ba8cd0951f46ac1cd8a910b022a3a938c1d3037948d60938328a4671ab41a651358a662a325b6c58f16d92b8657083a91539447e1d0839b153134e62b7856481f703ec07e86ae83bf077c9544c8583660ef239bc19502ae065a26cc57b17cd13161cd9266897b026c0ca4493845a0aa21b6c019005201a421e845686c30d8436d80470aea0db435a87050dde124c32881e909b2439a249c6db008e15d435a87050dde07a4249819486c31b1c1b0448f8c4e18ac542436186da011c2ba923524e20db435a8047091e1c041b084bd246a078c02387010aea16fc9ee84c50b4912f602384ed26da00d469c448f8db6011c2ba836d0d6a48cc91a848f097a194437787370d5a0bac89a850d21864b4a39bc36d246a1cdc25ecc85008e15d4094851309220662247d23506da011c2ba86db2562194425e86ad091e142a25ec0470dfa48d488f804706da1bf42ba86db2562194435a84bca5a729d42c792b794ea05c452f4d398aea322c69c8564a50f289c10b8a86897b011c2ba86db2752075c25e52718d5a320291ac0470a760db2767c4c509b23b3a919c36d05fe48ca8b7c0470e0a07a41e9506b86d232da1b6c6c706d9404620983208a9b036c57e44bda0d606521b6c04709a60db425e830505fe1a6417580470aea1b6c4e786510dde44d42a6916f202248c28b7ca5f13b64c6c53a5135808e1c1418286ad0aea331c2b2859901064fba2a6cb8516e217143478657215e1534940506b8aea124c3774c8583c6011a25ec0470d4212f25a7ca29042e2a221e9c3b122690db64e78b4f07a6321444e836c990b011c2ba933c87a70f4c44e8b7087a723e49eb80470aea4db41c9801f07a52d3e02385750db64ac432884d3008d2aae35c84bc939f131c02344ff818a1692267c3a11d1d12f637e854320c1082e134908e8407189432a8aaa812b133c25e80d0808f273c295820b040602540238b9f09fe1ab417582ff14ee0c5c082852f16e615e42864a13847e04ec19c44ff8416080c04a8a1309fe22745c34a13939e082c1018095008e2e7c2978b72939f082c1018095008e1b1c5cf454f8b9218fa106c40708ad025683e82030416011c04a820d0a9e1ab49878b930b024edc5b2936b12334a045d5420d8416011c1018b430a9e0c141068ad68a9f082c0238203012a13fc5a78b928417082c35689190af2321436380470a9e082c17f8a7d0d5a24642bc8a1d05d6273a48cd16f246a153c105830520d624645048a1309c249c248cc919250d45be2e2854f04160bfc1758a6320d645bc5365289880e11ea85ac1e123b1153e83e854ea0d742d410549cf8b8a273a2a7c0470a9e1714105830520d627ac85a92e1142d41ae2a780950af2171410582eb0d5a273a2a7c20b05fe1ab40239401261e29d2105d335041613fc2a78a1309ce163c8158b1f13fd153e944906b041615e42a786c6a3cf17548f35289808e4cd410584ff171a41ac99b906b008e4cd41058579143a085c2c7928906c64ad450d52898d3e295a105d23504160254835933503c2476480e852f0c56171450482170bcd082e99a809504164a2491a52938bae4a4a944c52f113a2db291ac6c70129082e835830f20a60e4c105913b053141ae99a923520d613fc58f93c8a46b41ac919c13520a60c9a835d335081e298c835852f0d8e41aa8cfc407273943762118510a0d74cd40238a7d012a04d41b783228a9f14ac10b831b1daa04142a74b558cae2d52302c35d09171c0c9a2429986c6098a105c0470db6)))) (q (q (ReplayFast.packedGroup 6 0x2fec7c585fd1f252fee30085ff1ffd2fde5fd8c8303062fda5fdc18102fa2fea745ce8b02fa39fa788c1811e211df649f8815042e20fa0e7c1cf0e7e1df298fc483263d515614582ad059d514e90782cea8a318043b452db83724b6c580544f87e2126c222544b8e0a15c429d81670b7e057c286835f037244e29f7d1010ec54b6e06490c50b494a6e03d80791cf911360fa8289089945de7be83331f9143ce32685ee85370a7c14d820e984f2e6c5bd853317511c3e25783fb078d003e6138445001e00543874ced8c8a33b2872c05f00c20ce23b2d0e50ec9280e37282a49403192415249ff825e0ca24fec35d069a0d4413282e116011fee06e916d15f91fe68798a070d8e43cc503852f13fa14c44ff85710a561fe43fd84d3140a18ac3148a011406173c2178cd90be6416409692daa1e70dec4b186fd13fe1bec50286e7270227f429e872d0daa280c34f86250a1610bc5004b61a61e00dc08d832292e3406c4b849bb86de0c824b8c12f0a7e143a39ac6a90ac2159420193428e571b642b78d2485f31adc9f7427f93321cd413f872b12e226fc4dd82f9137926ee1bb89a985c6099a17cc9bb0cba0ddc8bc82f913061a8437a83950752263c1c686e104c525c639589bb0e6a25c494d89bc92e319148bb89b88e571cd413f89990e561924171864512be26e44b882668e57266439a827f137a48344df872b1372173c2f9842f18e626a2395c9bf0c561b144df427f9332084413f89b90e5626ec90689bf16c233744de4b618dca1f6c414864905c6257c4b88b6107c125c61ae836913064c844b84b61a1e632da395cadf137a513c5b089bf0e564cbca258970a89f0ddc8bb89be84ff1934111823112e2513c17682ef1306263c13f8d6aa89f08c47688970a89b093c35e940b0c36511e25b86708e5741ac17c872b0d42055c19150f38366130c879520ba036142a8eec2690f2942160ec83b507bd1cd639a89989ebf08c48c147358e6a257c8ee9085137a3d7c4df86c5253618ac4dd918f13713d7e906837705f226ec350869d209a17c44b889b9042e18947af5085a3ba42144dc82e30e061cd44af86870ca612b4905508585c61c0c0b99084a3bb0844a2389bb289a26f438182e323ba26fc8bb89b90d0e08c432989710dea0e5418a82ed07c20d744c151dd85c64772a26d4471376084494d89bf289a2b7c4dc544d842208c44b8917928971e044c15447a41a26fc36286c7288e26f431589b9211a10bca24c52f1351511e39a895f0e060b8c34386690ca6482c4dc822304fe1bd41ca8391131e0ea44c1941386ba4e9e1278264a4171f6c41484d722fa25e48478271131d45f6171870322f91cd63ed882905ae482c4dc8735043e08ac8ee89bf0d8a45dc31589bb137a1c0c34386690992135c05382a7050a25e48be51dd8fb620a490683770dfe26ec1f083e7072a06cc93389bd28661a1a39ac2d7054a1cd48ee89be8e6b0b5c155920b13721f6c41486c50d8e45dc315852b137626f4676866909ae034439a826124cb185422b520b85ae08b415291dd137e1b142f885cf137618a44de8ced240f130c33a51dda41a0ddc8bc91d58dc2097a8d0c35720ed460e1ab8bb0a2d71714a2385e6a2cf0b74897c70307c934c62438d308c43192431050cb80ca4f0a860c6070bfe3f6a82fc2af240d40e61c7869907220204816864f20bd02661f8849b00c601f40d2873323960a04897913308ca46c40b680989fc70fb402587149f3706cc8654f95807a03c40be80db02ea504c57e4aff88f22bfa7c0c5a9034643ea08ac03d02293ba60338262994f08f4130491ba0fa22ea057c0db015e00f486045259dd2323477480cd0196168c414806700ca329c0ac891b1f321494437917f069514960ac852b1f2a461429283331f01329e4148ca7274e16141ba88bb22c64752292c4df0a49329e774852b10520194653815c9f2b14fc47c4ee990523ba4032858502be3d460df85ae9dd3033406585a31052019c0328ee90b0a45ac7cc943f1f2a3c247f181551ea2036c0cf8d5d23093d3e06a91a09dd3246c81c8921019a032c2d18f9b1f3204140948f4f1f32033406585a3105205541af91871dd23d4281ccf99105241f441d4f4fa1be21ba774c829019a032c03480650b0a168c774851b1e9d40ce1088260990315e46404fd78af204a4976492b8a7e342a490d07d1051246e2c28828914710bc8c0485586ea0592414c91b124220a481988549053246c4908829019a032c03480670c3a194c2d1892b0666228a495c069065620a47eb892b019a032c2d186c70a32146c8b38ff306ea0efa451c8291f020dd48d588a29f0301a40338f7d0a423e0248dcfd712561b147eb892b0c4e246c2fc86c7005214ac8ee842f224920a6414852b230540ce034806700ca0d8c9054bcf807e40cc5e748299fae24ac81c837506c60dbc42a882905da460c8ee90c31fae24ac06580c100d2019c032815f03de15e42868cd90d3e1aa448d91770c3e24828c1cfd70d8e24aa81ccfd71256019481c91dd1df140e60328163020a05940978129105240e4932806700ca0d2c1ea82649faf460c7cc80690a4214641bd85491fad460e7cc80cb00ca460c42a94490a92255445183bf0a2e0e84780544986f601a40328ef4866b0bd41cb8334a88f423c108826905495116324870305ba) (q (ReplayFast.packedGroup 6 0x22ca65fc0811102341c1c68cbf1055380e04380c91bf219d43898dfd0df6380632286868e27032433a802d04a61c4c7104dfd819219d44a288690cae0e847264df98192492433886450df637e26fdc0811c5e391470447138c021c4a6fcc5cf0d72187c9d9918e9bef01fc0408f549beb01fc04093c121c602326f7c391112537b603f808121c537ae1ba8e0a9bd33de43008fc29bcf031c04683b89bcb1a849044de39cc2178c736426d81061a7c6dc826c9ba3168c6dcc5690ac9317e3308fb8981f031c232c79b0779092623c88da810f119404380c9018e020c0408c0f18be252c4439179077a22cc1cd8e47265e19cc1244c5f981e11940438e4f0bfa317c3128db912a637441ae908b09153746449941f117d36e68bc932f018e0ef406486731172222c1cd8e4c98bf0324063893f110645e41de88ad073639349978672981f11943cdc3051eb111960438e4f018e1194389860112961e6c9e08389077d1e6e06383c103f11e661d486f68f2f032433a4713819219d43894791870221d43b3c3a110851c4e01682530106388c040828088cb1a84063808123ca0e340fcd091005a094c06480810cea07e412482810c0221a41d488868503387431c8e26849338b431c8e4c83f300b412980831c8e37dc7118bfb066621a20bbc0c9200d021e0bb8087072a393c29086f682ef0324063808302ee39442d185690aca1a7c354861909a63c420bbc087010602040bb8e031c6237b47198551049105de0bb8087018e00ac0fc814701060cf471e41f9810e092422f81f88493031c01581470192020c35e833d06861874a0586710d52159c83a891683f3393c1f8849b010e17e4063802b03f211143c890b1028e0cac1a182491c02154471241f987e2126c14041778bf2393c0418de91bf637dc2a884a107e207e415c82ad1bfa37bc0bb828188ca1e5c891844482ef37ec0418df71bd2154434281771c52245a0fcc0831bee0fc46f484a10aa201fc6e8807503f2119423b847902ee52ac6fa41f983521284031879905021d44399914101ae145c6f28deb02ae37e20bbc6b9010637dc03f8dd1019202fc017801b08ee11e46fa843d1556317c26d40879c9e018c041807f00ea02040fc8e19212252bca568c0f1b7237a46e88ded1bf637dc2a884a107e2021c31c84651bfa11e438984551be9021e15b855107021e6c3cc82810eea1d443998ca902ee021c00887669b73386472c9091295e06ac2fc8063010601fc03a80810a4239546f18e0d1c66126c1c082b729621e3489190d9225236e406b81811c2605546f354b18106513c72a54afa95a37cc2908e4aa95b1ae4a0886fd0b664182a08c0c92821396635c80c9018e020c36886e70dfa1bec33885a30ac652a4041845d1caa18e472c54a9810238aaa53c0bf00fe020413382a905d1386635c83650efd07e6a538363294e17e4727887106ea22fc1d0836f107e0bb4768836f010238b403f8e190efa4f041518893212209640fc54a7a94e1af43bf54a790e238e470588be9c730e8471c4e0b80fe02049e0808d05ae314437282a68eff093c30f86ab069907e6041807f0efe37847238e071be6387c70c83f101e60ad40fc80430ec91dfe04183811c02382c6f4849b07e20ccc3bf4d078102341aa51c80d04e2222a714c0832946158a70acddb1c2a0a3c71454a3819202fc2b4856d09b5393ea5394a31c9d394606480c70b4939161c08e449c9f020471780831c9e18e472980c91ca2134c33854a3810238bc0418e4f01921ae41bd94a2a94f529ca56837b295152b649f862512a6134c72854ab805e006c46d843d08be431448b4e518192031c728892ea953020471780831c9e0324a5494a38da21bec33894a2a953032401686bb0cea094c710ce530bfe3882a53c94b06f638ea389c0c90ce21c4c33a54a5810238bc0418e4f294718e47294cbb8c9632ea967c24f05b64b3a8e4c229246934963248d2490cf15dc21a91c910cd008e15480231b8152862798c18a4df193421d926e81c70aa407180a6a93f174c1138866a93b08a415242f385e6041c18b549b891e29fc3148a80848b07cc12254998d160c52a4bc1e90b7d52560f99493855e02d2036c06d00e11226244843ca923115c60ac0e5092230526ccc44f1b31523e01783c6a91b07b48ec548b937e04445bc54898d661ac435a8b7f170a18945c154878062094a8afc2ed07421e04108915ea90b08448b054838d661ad4a4186290c562deaa41c6b30d6a2df4a40c627170151fe4de8533135d51f63758697019250a42ce547b8a3614646d2547986d2122aa3bc2a5269a490aa3ac653211d51ce04d82aaa2d70b048b54bcb8d6a2f2aa38c27b072551be11b918ea8db08b432682aaa8d708b4a34c64d0be1519e2bb84350a15519601d9202a8c70bc418b4a4393ae09c45215461878a0ac41a9545f8dda0652a29d4530e61517635a86d90ad61bbaa2dc53b0a25516637682a6a41715e49055457809e345aa1bc0550a1548ee32b863e9f931934a1b4f11897219c2745cfc91e223a2a919c64b0bed40262bc851097630d645d84fff810250ca7e4c1831d153dee7e486011ef53ff634f92328eff180415d877e95d32ba41d48aa49f27128c91d441780820fb423c84171f23035457e425f86ba093c12f4f8b8aee144a641cbfb1f223ff4303900897f7) (ReplayFast.packedGroup 6 0x3a6c01d80d5010602047d98c0d1f610e2603f8081045223bc12c82a284ef021c135834310e2341c44985f9061e031c041807f0102194c1c48287178608a46bb88bf07720aa449f83970c9e329c3898277211d329e49f808300fe3ad474894ab0bc63aca389c0d500763e44390871904363d946068f66871321c4449911110290d0e683889306b20bf412788ef04ca098c40a82c104224f22135c08701920e24389826b117e0d0c6eb824f194e340c30e4dd7810e0e241a1881501021c4c13588bf1ad6224c1ae801b005a252c6eb82e304ce08f467686531bbb17243c84dd7810e0e244a58343102a0204389826b117e35ac44989531263172432a879184e218fa1a1c713010e0e2413588bf06ba01fc16b90e128da09944a9893f049e18944a5426b8e26021c1c4883f00fe020413583430f360b6c6f9889286871c4c00d802d06861af41279157047a0a621a1c087071220540438389129617241e187130f36224c13889311bc109ae1e18713010e0e2402e80c9017e020c03f808112a61e4440a82e90592329c4a5866f0caa3f147e18fa51e4e3aa46f4849b07e209c4135826f01aa00ec8ef88931de20d0c6b34ca7803600b435e824f22ae329a3c8c0870712254c38983c31bae24fc312894b049e1af46f28791072a46423c8c08707121c4c3cd87911125375e6ee8dec8f2320fc03f808107924584160821105451c4e389808707121e4445f8dd712a621c4063889307720e5c6fb907f072e20fc6fc8df51e4937e603f8081059237cc40a4df7810e0e243c888bf10e2224c1cb80c70772375c4a9883f019202fc04087ef1bee37e416488151fc2427c26d4df980fe02047cf87811d4643343b04df7917e0e5c83f4dd7810e0e243c888bf1bae1c4c449887105b646ec40a4df5907e05b448b90c524ee23f26f9d4850545375e04383890f2222fc438883f018e375440a871311260ee41cb92ff1bed375603f80811e1d1c4e0408791018e1c4a3c8c0870712006c0168deb06ea0e543c883d504ce3754870823d21de33b26eac375010e37ac1c4879107aa099c016826504a607b4064801b01023754046823d0726173c6eb4dd5819202fc03f8081054e193c26d4791996e254c6f58395018e02048f286a10d56499c37a923d12951cde1ba807f219207840ca86e707ce0b5c023808c87130dec1c4879103f2031c3db83bf0e6e21d442383a91e511cde1c481f92122375435c87369bab07e40638389077e1edc3c8802d04a6098c1088dd51bde1d9e1cd87669bdf3cc43008f1a9bab375441943898f2207e406480c701061aec9828365265e303c1c4877f0dce1bf433885a30ac637bc6fa8df3110e0e6c8554df5921e222c494858107363cd26f9c08300fe01d4040865d1e463cdc79c8e871e760adc1d2849b01aa51926f7c8b91166229c450865d0b023cfa3c8c1f906f61e445fd87b710ea031c1de80c92122211c39b83a904da169481788a08f23031c0fc837b0f6e0ef4064879110360e6c5fd90910e6e09b42d2902f104d1e463c88bfb8a9241ca3c8c0c703f20dec3db83bd0192020c040802d21221cdc35c826d04a619d42d28263042237541408bfb0f221e047fc855110a537563c088688e6f031c05f807f0056006c36a86d10a8e1504373873703de37523dbc0c701020e24389c3bf07210e260408c0f1acd07e6063808122f20e246f586a123c905de35c907502ed023e3258712810f023c04381f9260a4cbc37286e70dfa1c4c06480bf09b51c4e215942a892709c443f4281892617fc2fe8f7283f3021c1408ded03f2023c040894b102a1edc6f7889304e20d8c3894def8f36023a3dbc087050237b440a808f0f36224c13887b704ae52a26f0c893117e031c04083bd0cc20e6c7dc449389263eea140c1f9011e0324040828122f24c4417182d71296224c3378953102a09c432a8e34892718047bb428183f2023c04380810926252c6ee864505b6205414085f10d560e4c44982710192020471785fd0cea38d2140c087011e124c0fc894b0192020c04082550cea2fec33082810c02394a6eec0bf00fe02046f082e8892702fc03f8081260a4cbc372849305d11c4e7b886011f5107e60479339010d023e043808f03f2173ca358def1be602fc174871302e609546ee4df38b9e032406380812782479435082e3279537be2e78def28d602326f7c5cf018e0ee4a358713817e0ba40b9825b1bf221c471c88be83f31c4c6f78de7019219d40fc94a49bdf021c05f8713011e37cc1748645010237d46f7838d0df61a8435591d29beb37d46f9c713010202346f983928e27021c326808f018e01fc04086cb28d60b6c355839307721c4c6fe88b29bc31934249408f818e020404783951bc237d48f286a10712411c4a54df5818e0efa6f9c7130d420e244a54de1811e021c35980c9018e02042e78ded1bce0efc8f28df90d4220549e58645237e1c0c8959409080e1fbc2468d8111b5377606380811bca47926ebc6a127951ede03f80810133385404c8dd70512377204cc28b051a385a047c087010601fc03a80811bea380c3db8871117e4f0484888931bf60e5c7038e2d1bc2391c71b8df304ea09c413b80d909360fc40d280f3013219ac38b845f0ea2023c0ba4def917e21c4040802d1296094c6f78dfb072e180470f4e03810e37d47018df90e26))) (q (ReplayFast.packedGroup 6 0x63c09487d30aca1374043907d19ae239206bc08f010e035c0f1818f02520dc43e9d0a70d8d035e0478105018e02fc015801b027242b486284c9104e035c870864903de1c042b8912b0aa7466c43f40d78fae231c0df912d0ffd023e047855301ad1f3e83e89288aa7021c86285530c761b1a3d9c07f1b6518ee297853111c9154e04185690b6a158a22ec9290c56247a06bc08f037e035c4808553120211742d645538a62021a06bc08f104e134c0df8087019202fc4f6890f0c52242c94b85cf118e51ac3ff80d711be043c3eb81e31202429c2d8410f8122435206bc86909b5023e04380c900fe064404788270fae3b042a980d713da243c314890b0c76173c08788530eab19c49c9410fa1be0bb436381110d1e14ac46f84dd1985035e0478827010e476445086c722be14ac429836302cd023e03f819101ae023c3aa87c11d82154c31c810f103e43843f882711036422c9e0475580fe0644043810b010e01fc063802b19061b1c745852b0e9f0d8c0a3815e811f01fc0c890c5010e442c03f90c501ae021c7608553011e1d3c088810d11d6189c8ec8dd3113601c438f8e8b0ede436c1b18a2510a21e0499093e3073a0cd410a91b08e9f18e48ec881f021f1bd41ca839b2782206a047c087011e43146938824811f035c86280871a4e23ac86f862710a223c41b1824f04ca023c13140d7a18a01fc0c880870192035c499874f0c5620bc08787de8e9f01fc0c880c9106e043c3f440d7a18a01fc0c880c901ae20dc3f488f7021f3b042a981110c721d5206bd0c500fe064404380c90c52035c33787e311e220cc76085530c72044476440d7a18a021c03f819101ae042c2a98ec10c721d3c087826b019201fc44d81110eab19c4764426b86ea032405f929702ce151426d410f8192031c04180811036207c7ac8d6b0d5a09ac087474f810e01fc0c885cf02163b042a9863928d6021c862937f039731cc3fe410ba18a442a06bc5cf218a01fc0c8808300ea02046f987c10f661f4c177946b252e1ef43e782712086319c0d383170226042c0ba874f0ea2090c8a8875500e2383c7188ddb08b6035c33581cb057e4dfa6f9c5cf1d8237cc1778ec128d609c4862925f0ff937cea3582710fe137be217937a98bf2034a518c5f11a92f9e3258be69267021c47b862b11d511960438465126e18a4499446588ca021a6f6d0c50fa631cc0434de99bce1f346f08ec09bcf46841244de19a0e21d46eb827120d61fda6ebc07f010219247624d7384e2317a681c07f01023b12653c27110ed317e041807f0102024422f8e9c8aa7020c03f855318be3c540c18e829907317c76080c900fe18e4764831b042205cc33a4c5f810601fc2a98ec6983310bc6a88c98981f1bb406480bf09b62f9e2bb843528552f0e04388370c5618a44179297106527b6043890f0c562412434c5710a6e3362365c64d0d951df603f808113d9023e00d802d011d1d9e18b82ef0636085c4414713810e22b431588b88b3b021c441862b1115148e46f91f7118d1196313862b12890d0e7af82488503021c3f186270fbd05de043880d0c56201a043c177050224bc1a190c5122e021c87f88da811f0b6c11e408782ee0d0c86280c9018e16741a181770502021c49790c5122e16042bb80c9010601fc00d802d089e1324229851317ce254c047812f047a1df433886571edd0d0e1408177125e1614140808702ee23f426f834286e30324063808327bd0d0e49788fd087e14b42914281810e03240178281078d0b4e11482e885031ae42a493e682ef021c064802f02ee2aac1e3417789a605da13bc1111ce107e616d868682ef07e4140881504ee02040bb807f1e26254c32b86ed0c9a193c49f88db215e513422f8735122d0a06040817704ee35ac44990c90fde254c064807f010209c432b86711e463a840bf81ed1e8509de0bb80c708ca05dc45f80811ace224c4a9826d87361f820bbc87102ee09ac48b92cd072a4f041d4889284d7031c040856928521ab48f28dea82ef254c32b817683f3021c064948e82ef21c48d588be810f09ac043817703f209b20bbc27704d6021c1ac8177129622fc7af893f0c4a254c6b9848a84ef09ac68380c707860ef4135808706b20bf44778177078609b440a894b1a0e224c0648081073619d41388c5e84db0bf41ac86bb20e6303c1a7814d20ed021e0bb826b1a0e031c016825304920ee4043889310ea221c1b887671ef5021e135824902ee021c45f826d116509266838e7a810f05dc016825304d6341c06383c30772021c136887105ea0e5c6f7836f10e2031c1358d0707860ee40bb802d04a64244041826304ca0b4c108823104520b0449f88150b8602f448b868f09ba0a5c2f48c19049109b60638d07077200b412980c9017e020c040837104c609941c482291bde0ba437d86d104da169433a8c8305023fe42a884930ffd021e063826b1a0e0f0c1dc8177005a094c043894b10d20dc41cb8263068608a4138880a82ef09ac68380870192031c04185f904ee07e41b886b902ee1b4412786e50dce1bf437d85a3294e19c42b1822904aa1c4c43a888111161fd42c28fc68e27031c1df8389068609c496687fe87131d9c1d48846868701fc040871284ef17e41358d07010e01fc0408893068621c413b861d13460e2404688151bce22fc1cb82710e27) (q (ReplayFast.packedGroup 6 0xdd476d816703da14c44944277811a14fc0c78937018e00ac040827723e6137435681cb037e0f2c1ca838d11160bbc8b083998bbe1a3a13bc3c3018e02fc015826b83de072e3a78166831f023449b808700fe063c0c881e30f9d063e0468087020a04a497c89328217099413182d7047902360458087017e020c03f80810216063c1358477011a23dc40684e108be072c62f94a30fd23a741cc883704ee0a3c7d082e9065e432408290a912510e660939117065e23aa13bc18f011a042c135808b08be072c8b0888a8397203447b808300fe00ac00d8d07073220dc09c87e9012209da046c5530116021c0c7826b08be18a40858523039602341af87370582124c13893c90c8608442e092890be5124e249880a8e6f021c314873704e24e9c40541cb810e042c0c7826b0a4602fc174873704e2072a39bc08b08be020c04090290cf23e82291cc7310f1124e064875501190e6684f804684d7020413588d508560e64951888b0d560e4a1ccc26b11aa192c045810b11ee138494b842b128a40c42e480130a4509ae0c780870c52124c13587370f663d6435583988f674a5c44347378f92084413893c90cf218fc2e0839988564a8a135c399010e063c249862911a20dd413582110aa6023443b824f21124f222a9d38f278109ae04383750c522344085802b0036099c131824f04921cdc6f5813907aa09aa1ccc087031e124c31480bf05d21ecc16483990aa51f2621592328927021c314849310151ece44a92971165154e043810b0aa631cc4614553810e148c1e781bf0c52042c03f85530f5b15ec0ca45538192020c015801b010204e494b866f11e21f8c0888dcc8a472f0c4104493a52e1fe222ec16d278d063e043864d045a463c2fb84070856063c46a862911a1063e9d1808a8217063c0858be70116117444a87f708be10bc9d7930b0f9911765f380c9017e0dd429f84db03da1c142b888551ab24b6c1f1410b8216063e5f380c9017e193460c84da8217063c09481050786042c5f3808b017e020c03f808105d2117441b88d5101a1fa422f80911d4a3a74144831a88bb021c045862908ba1fc4405831b085e4df222ecbe70592117404083170636466c74782eb04220e541c68def110d1176041807f10421f0422f80911d49063e29f8869181e3362085c0bf1aee04bc6f38900811f15e49dd408b818e02fc0478d0702164314097887f1bce22840c7845d13da243c6bb88e50ffe0ba41dc90910115063e0478d070216431409780870992231c0c787ff06de148c4828627121614fc79784932122445c12787d721ee0992291c10b011e08c440d418f9bae023a085c08f031e375c0854343824e4eea085c08f1a0e021c1a187ad02161ff43fb87bd0fea1f6a085c343010e023c2a9818f0f5a148c16087b3100a0dbc04387d3021602443e447d39a0e230c43b8ca727924064108884911be22123e4c36f09a60a5c10882931a0e031c05f81ef1762031c03f83b90f920f241e78e8b072e071c65f47c984e2210a3d9c087011e154c68387ad0a460b0446387d70122124c14947ad824e427c3d987d28a470d0c0478d07010e020c29188050fea1eb43eb88510f911fd604187ff10a21fd2402cc7311351eb629183430aa6023c68380c701061eb42b483bd0ac615f44298091100a1bcc42cc63908f9201603f80811d363a5c1e2880490a7425c43b480580fe020434d8e888f5b154c4638091011e341c43f807f0102124c80c829510a608443d64523810e148c08587d68a47148c108808f1a0e0d0c03f8081100a232c453888104e2406442c87ad86b61eb2465c08f031e0d0c04385230422201406380bf03de01fc0408c83038e226c6f485331d2a05641334805810e1ff43ed87f68a470d0c04385230ffa1fdc3de87db974e2012291c08f0aa6063c1a180c7017e07bc68380870fb6232c2918c838c7616c2465cded0fad1f6e46588810fb6247e04893908a47071c44a8de1260d0d0e2a9808f031e0dac1248703230608441a183e1072a020c37b86f50afa194c34386ed0c8a158c291890486870b8c0c7c08f017e063c4f68d7706de08c4637826705fa0924174418f817e063c6bb834312030ba41cc408b84e2020c03f807501020b2404590b31f3d0e661b78ce2811709c47d08f1d1dda3a5c7cf845b034a03cc0458399072e440a475c8b9111621b48dd880c91cb0d6c17e8c6e86870d0c0c7c0871266063c6f388df820a349a0c7cd070b3a021c38988df19d2063a46fc08310a315a484d85628aa7021c3638087098e18ea22ec08713da243c31492971215063e22e808681af113c30c408f80fe00ac00d808f01ae063c09c85530ade06520e5c1cb010d209e269863a8aa7023c082882724c6209c04781050636006c015808f031e04e406b807f28be154c04389ed121e463c314890a8aa7063c41380d700fe006c015808f0272517c082877d0ffe085c48286b32812154a0c7c08f020a021c8628827031e2414313890b062e0bb418d8853042220ce1b18825849e098a0c7d0c5011e0414413818f24c6206e322842f0bed063e8628087010227b44878629121614fc21785cf20b24dec356821107260c64177887e81af023c08280870056006c0ab814901ae063c09c90c5104e27b44878629121610bc2e7905921be409c429418f811e0414043808303c6) (ReplayFast.packedGroup 6 0x6dc0dd896b1cb5226e38f88951b9d21fe159887e912b2084443c0dd24351fc63f88e61110e208243bc1b110ed221e6e7803f06560374734833f1cb61e0c72e4877910e396a15fc1bb036a21da15cc2bf03660ae472f42bf857e222e03c8e5c90ef221472f42bf9b9e39ac15f88851cbe06d472e8e75094a222c01f8e6104aa21dc06e8e66911706d473a84a5057e017c0cd909301ba20864418e66857306ec73a84a51cba066c6e780db05722082442c8831109221e39c8e5c910b399c6e78e6b078a0ac406d87f11cc2514c143828922763992441c2591cd121fe33c82d490ef01e40cd88772405208629088211cdd0ae606780c301960ae415f82b31cca39ac7339113036e09640ae482180f2480c28c80411ce61144736481980d2021c0684207840e39940ff8e61005a009c410861510da20647374821806a21fc73785210a3639d473981bb1041220630a887f896e0f1a058c067010e02c42fc86e104a6399401882ad1cce21e472d852101d621ec73a4879836e051a058c0b1181a21de01f884690eb12dc337486d9b9e07d410886151cde39dc2fc80d3018a00fc57e8c0d0e4239c407587191cce0a2410e8de307ea120c2374861a17e2bf2429ce710e1e39ba428c3d10d491fd606987f4909337442d248479cd2095c730483783420ac43a542b780f60adc89441cb906e072c421c14f1cd120de0a98e68905f42fc1234827855e0ad47338d851cc9208625691928397050c0a281ca903f0fe46d3481b8c0239da40cc87b12d52036008824085a30a24168480b867e39a2403c33b1cd1201603d91a48fff4c7c736447f810e39da006c5ff08fe000e001800d10311ff686d87448fef16d42d147f5a436373a3f9cc1f1cb51fc612b8e688fd3128c73c887b226e13445f047e38fc6053c72f47e3833a39720e7c461078a06840e747df8c920b6ca4e47db99662d0a3ebc7d715460ea457347d787420e6c54947d395d20e841cd8a948f9f478413347cda23e1f063e0839b04d60e8489a47c195c214cc3decaa107522b923d9cbcd078a2f523b3cb2b133e0444529475b93e627dc29989fa8eab0fac6c4474fa3de2ea22cec18d0b391cde6e58da90c0e3462389c0570879168606a875a8b3b013409c448980a21acc35a84888aa7015409c448987ea1222249c6eb0d6a1a5c2af8b6d1ad905a635986b5003e05a223fc2bd1b4105d60d287510e7e2edc0ba446598e251ec6d143b9877217fc3008daa8773346c2fe8d0c828305040814389890e4baa1c2ce9f0b3d0b4e0ed85be84d70e6c1d08a90831f16841b880d082ef1bec90a40bd88260c92046c5c9218d022e22785ee810f0234045802f019205dc05e808682ef10bc29f91bf078e115a045c08d010e006c01681770c4e063c045826b0fee202c1ba82e304ca099c1278249047909ae00d802d031e09ac187823d02ee085c04580870c4e0b4c459838506c64c84423438584c6093c3c0884685a7006c016818f04d60c3c11e8281011909ae045818f011a006c016826b047a207c140c375135109ae045808702ee189c0638d0706de09ac459838510ea211c17a8389208509ae1b7808702ee189c0468de7049241ac17184c9020a049c0df8265049e0a0489688d08117022c043808d017b209c363408b803600b40c780bd047a022c04684c905a609ac3f887bd0ff2117c1dc808300fe0c6c74981811e2d0ee6045817708be178c23d426b811602340bb818f017a0b4c04184c9003600b411e80c7017e01fc015826b10421f04048845f08fe178c749426b8a7e0f0c10b831b020a134c13542d3811a13240c7801b0af204a49f540bd86de341c04383c302ee189c06380bd110e0b4c1c2c2fd08c90b4e42190910d8e14ac0b281bf1df902f61b78d070786063c0bb808d0116031c04182d30772171424987f305ea0e5c1c280bd1f95124e85d8271203213244244465849e1af4a0d42d3a22e0bf4043808b06de063c0bb862705a6202c140816d27c10b4e12786bd069a4d34132408f826a023a0c7c18f011905de0468177031f0b6c6ea4177900e006c0168177047a20bc0c788ad010e0b4c8af886085a70d8c13382c101020f3c1e486c7037e0e542958d6702ce04143b3418f82ee023400d802d21c20dd4171823d04cd05de6838883011a022c0bb8de720d6041409381bf21021f7a0bbc08b1a0e22b4441810b87364b32046c087011a11940c7862b0216341c1b7859d02ee1c4c169823f049e0cd443042d3817e098c169826482ef023408580871bce04bc639893282170234043818f0c56119441781770e260dd4085823f049e21844d08dea8217006c016810a82ef0234043818f0c5620bc23280bf003600b41e1849302ee08f417482c904c208fc127886105da1b1c1e783170a5606fc08290690671124e0468087031e18ac232807f0102124c10882a305820f241ca93c10b3a0e5c41988608927023404091610b3a09de4d28314831f063c41b8d07111601fc13b87e9024e445c197819110da22e40df909484ef063c41b8d07111602341b7808708ca17e4045807f010205b473f8f1f1c0a00ec038871f21b6289478c8c730d8e093c47b852b212204bc797418f811a24dc232818f0fd2124c47b8277020a437c4368363049e148e93182628927021c08892f884ef023429f818f0fd2021c03f82770e26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39bc0078e5b004a00ac00681028167000c737800f1cb60094015800d0166040e15c8e6702d625aa059c079001e396c0d282b500be02cc081866b209203b40188253065604fa081c0031cde003c012802b0062003424c84a11cea094c0688309020613d427f40b3801e000c059800f1cb6000c73784ad0401069e0078e5b00f2069407682b5220502cea1189a30c321aa40814003801e396c02f82b5034e06a423a80031cc6185473c8e771cba01e40d28241233a44040598e6b1106399c1d0887e8167003c72d805f08ea2fc45f981a90006398c72e81a5056a01e412091cb21b2069c19580ed00660074012802b001a0f041be93bd0c1e13d40bc80b3209e169420d4241804a00ac00680d304e5000e0078e5b0482000a1e8ce650ffa2892001c00f1cb6069c1998e6b0656003473480031cce0f441df40039b9e11d40d485f9056a0ae40018da088eb003c229847501d2057a23ac499004a00ac00680d0835300cc3c541a7835241243928dcf034e399c15c921a8353003c72d81a90483069472e41a9801e396c076813e834f00ac006827881ff220c73140b3896a12bc73a85511ce101861998240801f0094015800d034e034415f81a91ce2188c72e819d001e39bc0d48e7100c217e438740618c1a398c0308e5d00f20ad40158025001a069c06880d30cd61d440d48e71016639ac07680330ee20cac2c683c0801f03fc73c802b004a00340d380d101a618347318e5d056a181c251800e835311d473780ff1cf2127c22c802b004a00340d380d101a602cc735860d1cc6397408082b501da00cc1e385f90352212473a447581fe39e43068e630c0e11d207fc02b004a00340d380d1020203fc0198bf317e219d433885f90c1639bc23a8e7109a211ba23ac02b004a00340d380d101a618347318e5d056a126c007c485001d06a6030807903521dc4335832b0ea20f041be8ca8834f11d40d38e65093203140598e6b0c1a398c72e82b5005612a43d784ab1cde39e473a86070352201223ac4a9095639bc73a8dcf01b6397c0a885171ce5069e0d387e31cd1069e2538e5d00f20ad424c860d1cc601843358751034e39e4894912301da00c4738828506fa32a473a84b51cde181c1f88444834f03b401884b9096639d43098e708167397407f80ed00620e54059876d0ea2069c25c84b30f1a39d20d3c76d0ea202cc3a08e5d072a1834731810101fe00c45f98bf10fe217e43058e6f0c2e069c15a80ed00660e0440281790936152c23a8e708fe319d405947a98a9616923c6ce7119520e0430b476d81661c9472e81a700f20ad43068e6300c21d04335802b004a003424c87f501a11d06012802b001a034c8b440b3804a00ac0068e790166034c06884ab0ed9185e30b8e64816739e43a080b30edb1bc473a40b38eda00cc3d48e6f0c1a398c30380611cba01e415a81a72252454489180b31b9d1db6251849f10a51d062fc8e791cba069c1ca860d1cc603fc15a80310c2e399431c8e71100a188e01980250056003424c8a6108dd185e1c782848c1b202c08080ff00622fcc5f882530c1a39bc307c60f0c2e1aba306cbf117e6040407f803104a60f6c73c85f91cba183425180ed0062129c2558e711cea0fc422286390f1a399486c861399520df4142460d9b9e00ac012800d01a2034c5f88bf3020203fc018825307b639e425185f91cba01e415a90990056009400680d1090b067415fc0e91cbd080600685211cea146c10042b5856a0afc73c82b31041106e73a8ca91ce10afe25682b5004a00ac018800d01a20afc1428e65055a399c20d886d108d106e172866e857f00ac01282b5006600745f98bf1277a0afc33a83db8c1a184a15fc2b5001a040427a8e5b0cea185473785210b4a39d215ace63004a091e15e8e79001a12b441341ad835a068c72d82439086397a103c3070c4627ba004c76d21b61e4c38f8445001201c2100d1931ce502ce57e8009088900366e78e77040e398c00680db1cbe06c40d98e5b1cba39ac199887707b64124003872500e1003605982071cc6066c0068e6f0c02003c15d88a11cd500360068e7100fa081c73182bf1cea02cc2298e73243645448118e6b036e146472d400d840e398c15f80b30336113c736921b00821c7c390872704861cf43a3800d1cf2091c15a82af1cca399c1008bee848f081c73180610336222c849400d857a0032100c5f9089e39b42298e7325d6413c23b8485048e08046f1862f0a5e106a123c54b03360a141be8e5d0ac205e435680f3071e06dc72d40b381660afc73a84a11cde091c3a242bf840e398c0cd81b90376396c6ae8e6a848f436c12180bb040e398c15f85f9144a02d41238e6503e200443a08e5b066639ac0dd8e750a32114c73947418336033c0dc8e5d1cea127473883fb050a163623a837d15c50afe05982071cc6066c2c68e6b057e39d40dc8d5d1cb516360dd8e75057f12743878e70840f208410382b981ba373a103ce6904ae373c73088950e4e44041038e6b0572396c0d88e5f23f61184732828722750ae673482071cd60ac46e788950e4e440415f8e7522a201743f882571cc2226c12190ed0572221473c8e5f0b1a0b3c29082891cde1c6c73242078fe206dc4508e5b1cde0ae473c82071b8916360cd81b1036621dc72d8e5d0e8239ac1ce839700f205e42c691289143) (q (ReplayFast.packedGroup 6 0x27be09c816293db087c115803693530e6c1d4897a934b2be43148af693431aac18493fc92d719845934945974a47344e4493782fa494a499c22d11c524a61cd91728d4f1a8434c86a6921f1a84353c6a70d5a4102485c11d025a00da3f8c0e90fe124160ce8f948c170104305406185760182234c4692941240606c945491ef07b4a2543618bb60d82423c53f108d1f8e38287e28fff1c143ff48758c9e4a3224fc703093d03ae30a8874801f03ac00748f18aee4372475c36f23912356a41948891a30b7450048cb818e51f2463c4a71a61230e1af9084917315ac6514499831a1262459c077253522b6a23861e914f0c2499a48a181ba303244dc64d25f51f3e3e78264840b014c102489583b20f7a1a4c34907fd20368839155101a2f4a445c1330242479a442cbdd19f1220e297905490ff19245e54877808e21b6327902c8ee31dc4a2248658b0a1e62430c6b32209214e1b391ec90a313b47eb48498a9205da423c12d0862143a421c5cf1e221862413c251041d20863828d4b1995206e20f850a903314ec640480b8c9e2f2a403c105032520161ae8cca8fff15d4a4b47fd8d7241823fbc54706f61b5a3fac6b322e11fce06e90928fe312b477247e98a8e05da23ac22308e91f8e2b892208f1b193416b92e2848f1c0c123478b9f5a3ac41458fbc8f13195c3308bac86b70d6c5b0812b20ed1e1e04882968ee312b42458cb701d23b923b6c5770a151dae17783188ed30eec7e6474b84aa1a1a3a2c5c321f91d060f586168e471bdc363871d8b520f2a38dd4990bcd188e330854e890b018c24242e785ce44ba30bc2e107cd067e0cf81cc8c271aac18483071fa24602070c6fb03f102ae07080aa8c1b1c14895444d86be42821c0c0df078a0e04226460b9f02454c2a6458d81e204522a8c195009a064a27fc05d055e424a268c0bf018e07ba05ec36f0ae204bc28686ad09de13c405e449f8c92517224cc0e1090f013405344858eaa128c38e447f86de48d223accad0be5106e324822b2559103ea1a9359195a3f449f243d1828a0c14947437d8b9e48aa192c2fd06b604ac192434d80a6058a1a0c22917610b46041806726250afe04184b11dad0ae637283e0856b16145c442738b0a2e2a123c2dd07c109162148f8a848710bc28786a92301090632685f484130dbca1c41ad8d3e06b4363852b190106b60d686a10d8e14ac297840f14c60bb48af8317164604149df4201880e116426c41cb8af2143422a9008835b1a7c7eb86bd18e62ada0d4ccc71a723a7c9e641038376168a07fc235026e0c9a05dc0e5014902e69d586f281631aac34e834c8053060ca30400f8d0a0ba2006c4872472345a001c00f0172398c0018e6b05622082001c0b91cc6220c001832b0172398c6e7800f017600340698e6705660ab40148e791cca39bc73b86e1016217e47388bf90ffd000e0018e5b1b9e0034069921b0e3e1e1c72e40b9801e003406082468053003c1588e6b055a39941598e79055e398c403871a801f00a405c8e6f0006396c00680e9001e040c73a40b98006396c00684a101d2003c73a40298006396c006888b0052067c15f4029801a034c6e7805d0e961d12006c0291cde12a400688191ced000e001800d035100a6001800d01fe02e401481a98396051a07fcdcf01fe0ae40d48e63055e206c3b4402981fe06a473182af1b9e0ae40068e5b005217e40d68e79095a1da42508e750fee003a0d6cdcf01fe06a473182af05723e4a014c0ff0352398c1578dcf057201740148e790c0e128c2ad8d8e8053396c07f81a91cc60abc6e782b9001a39dc300855b20be1dac3918e711cea003c1e88fff17ea00a426493428353019c00690f11ce206b40d48e6e835b019c00684a9035906a6033800d035239d425581ad88fe03420d4c0671cee03fc6e7800d010e03442568e790bfa0acc0d6876a834f0ab416840ff81fe399a0d2c255055103fe73b80ff034a021c00685ff0c0239e43c48e6e834b069c032806700d2396c7318e6f0352069443283331cd6080473441a5834e373c0338e6300ca069419582091cc2096c73441a99b9e069c03480671cc601940d28de503520cac35e835104b63984104c245007e21820d4ce69034e06a40348e6f00ca396c100c85112d506a66e780671cc601940d28e6b057606a20d3c0ff040239e4043800d01a20af40438dcf001a12640d3876904f239ba0d3cdcf034e0692100c087001a02ca0d5c2090682094a0d4ce5b03561fca0d3c0db0485069604382b91cce003413c8e6f01b6397c72d851b1ce6056c7344103801a39dc0438069093a39c453092ea816703ac8b4400f893200342d1813b239d000e72e80031cde003c72d896b034e39ac0158025035202cc0079423000639bc081849b1ce21fa430f4103834e39ac01582011cce009400682b9020603440078e5b034a01e402f82b501da472c86c824106560f041be81790a9613fa120c0790166398c0078e5b034a080473382b9035217e415a8770834f080473380b31cc6003c72d8333034d0806012802b001a412c081c103095a39e20d4c1031cf212b400681031cf200ac012914301a1069e15c80b31cc6069c0078e5b004a00ac006849901a203a46e791c11cbd040e08180031cde128c0598e63001e396c0d2807900be0ad48ce90b1228a30b46e741038006) (ReplayFast.packedGroup 6 0x407a01bc019006d11d600c901a873b0bfc1b788ee86db044483c436b842e1c6a17dc64f01460aa208fd16b0cf9038632480e081974ba469c40698d5a34e2033c0192021019600c847480b700649258cc704f632fa013c4230ed9009600c8131023d006602d801906ee225c00cc0250a86016c16b881106ea019c1318019046220ec10882c1052209a4013810506321dac176888f1ad621ba013c05b06ea019c1318019046227bc2924019804a150c02d82e3129e0b5c1ba806704c608440348019004e24ec11e80650a560e7447c84df0a02041456f83231bca251a032c01900b60dd403382630a860b5c013823d0d6e019417d40258a86016c0328c8d004a032c35b82fb86d6211c0b2805b0cc601a422b836d091a2eea065c0250a86016c0338019004e0b5c1ba823d04c5009664680cb00b60194012801906ea215446781e105f604e2065c05b00ce0dac0654237846e193498d458786d6160e382910c8a87016c033924686e71c14890432786e60c9a284c661211d141e2b58d0086e71ab428840c18452321a02dc05b06c60302066cd5d1e05030606082110b0e160c02d836f019a1ee42c1858701820dcc02d837b06de0844034853f08ae101c28387811075141e3c088350bd620b21b9c05b06de084406682fb80d20bea066c781104503062c3805b00ce0194012801901821ee42a180cd06de09848eb864d24a210bc1b98139235a1b1a17dc53f05f503362a187b90b0e160c02d837b0a0e23cc47388f90c560332283c05b06de0dec032853f02be041428386c50b59141e082806908ae142428387eb106a4aec4a747eba1be20ec315882c86e70194012801911f215241b9813902bd150e0df854300ce4abc13040cd8d8a23e2060c7b9018246542c3805b019a0dec47c40cd80ca14fc094815f037e0f3c2a140c18b0e033406080650fe61fac47986c50c5618a44738fc911d91fce02d91d723311fae29f8129163e057c0f184da8f87028c32782aa8f73134c02d836f0a49161e02d836f0b06161c292805b06f601942a281e302be041463985ada1be20ea2c3cc730b0616b43f5805b06de49dc41d45838b0e151402d80690b061f0c2d6886f09a621ac22b86c50c5621741b7842f102e249442645ad86f6016a2c1c05b0b06161c2a2806503c6057c09488df1099161e414805b06f641f4437458386f621ba1cec53f025e233a089c12727ad032e118826280b7016c49080650a8a05940f180690d36044c0659426822701a40328ef51df2145c77d40cb80d2146c28c869b1fb1016e02d889700ca23e429f8165037e225c2a180cb116a21ba02dc8970a860194089839d00b61514959816480b7150c44b811300b620ec1ce80650b06049c959815c8b07225c414854302260e748c383ca873b019c032839506960e84437411399d220a42a288df119d016e03288bb020a058c29586c70a8622ec032810502ba06fc03388a90a86225c45d8aab00ca0414414815d02c614ac0df85ad1236161c2c1811310de1ee402d83cb079e0e743f94aab820a27be2a288ce923701a40328df10a4238ea45dc543112e22ec18784f900ca00940b2816313de06fc2ce817b03c650fc71f8ead26f21d8245dc5451a5220a245ac06700ca22a6635834a8197150c065832b07420efc45448af826a40243568322915301944548ef30a363f3244bd165112d22a6034806700ca22a244bc897019603040328549272e2212454d1771dfd225e6a385248a87378c45a88bb115e150c0608067112e099410882e9045a2b7c45448bb9bc622d42a180c100ce225c13282e91f9208a4454891b19ba22ea48dcaab0a49225e77485439236225c6f385430d8e22ea6f4c5211e1919ce6ae8f008a8719dc066806900ce2aac2a188af0ce619748018f970c02403244bc89706f622ea44bcde70a5601a429788970d8a18ac22b842f1151379e45a8de389a6246e41485851f32246a25ec1e509790b2e02a82ca9bc314fc423474186ea1d02423c12f06d641dc4678249108d233e0328162908f233c356836b1bc2211a4b8c1bf23b1211e4238b61083e25c26f0c301119d376e32591c49aab10bc29e90610dca1b9c6aa4dd78af2144a661c69d0d3e14f46614dd59ff63fd431c8fb69ba714fc1214dd18a6214bc5044dcfa48a0a92536c5850b1e29b26e6c64b231d36ae03b807d1d05369e03d807700fa3a726d0c5370ae2144a6c7d01b0a21361620684809abb357429085191fe135767f9851b1fed35665cf8bab202e2e4a6a5c449134534c6485850e85f3020c17c835a99c749141534cd98db21abc65fc4f5197d335e0f18575032532fe279803685f3100417c4cb3836607ba653c36b07bd328e80e8ba50a5a2e12641c4b308dd000615780dd00021fea62fc0dd22da3012616c32d07ce07ac7724a8b8d6a2a2a60fc59f117130667f690c11f05303e9338a2697f3289c514862514452fd60d8814697e701ec1569128935319344d493571fa12fc635684ef09e2104c6434bef8a2e146477f4bdd8d421aac30d4bc389da2ede29d87e523e52e9e125826295ef14fc1224ae98b82101c1204ae784224b3a572c57d22c505b60b6917495c708b416d88e3182a0aaa550c67907912a5603f82a295273a343f749a9935217ba548c033004204e24f7c019004a27ba4d4ccad047217da05bc9a9016d))) (q (ReplayFast.packedGroup 6 0x21c1b184c916b231ac50c824b197605c45c34cbb8a7e342c66e8d349433099413182c105b608443c38a1898d715f42c78c8b170d30260e38bc38b0a16ba5c4cb0920fa45ea5add07d173520d620f8834961302c414f8b090c4e1b1c29585310a5e2dd42648b5b17861bdc1ca8c0902e22e22604cd0b1a6a04b420f87f29613230c313829f0d8e2e54298852f16ea2c2484b8bc38afa163c6458b88972b14c459c4b1b8ad21bba302c3b10c09230e0588087162a2c6c058886f85c6230c1af808710de0f7a58dcb1b0162021c58a4b918dee46145c7c58f170d2dee64584b11ee92c6e1ae80b105c61c0c15c86868f4f31e45f28cf10f4e333a58ac3b513812c4629f80870c36187435485d70baa113c4904b0f8a7e10c422b49fd883e1012445c6a91116072a293c43f0a4d270626184d701a11abe2af86eb0d5d266622484f70c1d04de1db80d0824704dc091477f8aee108e21b850d0a16108c47c44378aee13bc23a88f9086e144a247c5d7091d14462bc86a911161432247c6a90baa23e42864349a86e1432184c6ed0dce1a1a102c2050a210a7e058830909a60a7a184c35d13810a7e1a480b10efe0d8c184824f013a4e9c13182c105b60844247829f0d8e14c44cc8b2313ee1e1c58d8647253e10a42bb92ca869302c43bf839506c60d22184c0b106c60c244e0c2e3274d1dfe1b1824f0d7a021c8c8877f06962f7425b814511ce4e9a184c30901610d2683f93a6861313e404e824f0d7a021c1b18309274e098c16d82e508260d2424791f90d8e14ac6598166891f1af404380471f360ef40a2835102ba0494411434986c6093c35e80870efe0d2c2258c6a84f306ec06840b1816229fc13c862b0692189c5a286c10162021c2a289c1170202f424789fd162a2c3c5ca8de30d3e47c46044b0f86c615142b880871dc613b469a841f11f2092c131821114ad27f6313862b1786042c5ca49c184f20d2426f852f01621b0488484c716cd0d261a48d0101610d2666380b184f2189c31580b120fa2e820d5c087049606ac01b841f0692115a058c6bd010e093c04e836306124e9c131890711ae021c35e8363049e4e9ca2686ab016227f41da844b01664a9a291d07d14f50a661ff845684f3148c14c808704f22a0405e8b0e84f30a643608cd91382148c13c89c314fe2d045c8858f212e2c442738545124a2df46f1869f20b640ac5b349c18a462704587cc7316f92706291829919b21b041b1854504f2270c0438d3d1dc634d45b3841f11f2092c13282630582084410f87871441048e09180368a4718a466c827913820a642918a7f86ba021c0f68cba8a4718a459f8299010e15141b18d5d171e163c84b8b0f1b1e29fc4928b7b1bc61a7c8f985231931378e1b1808707a212326e0c265269a485a6c7c0bd18e62dea6aec3630532151431480870d8e14bc5bd80bd1dc634d453f8523820a107c47c824b0a45336666c8d01053134c6273858f2261340635e824f06ba0c240f68087013a51342a286a90d461a54131820502cd337620f88f899b30a64663c09d049e1af4043836306124e9c131890709aa0ba2184c309284909e613c8299198e0a640f183630a8a059c08281291a4e2df2663c62903c60d8c2a28167020a04a46938b7a997f0d7c2a287fe99771c141f183b5091909e614c836303c6093c043854502ce05949d381250232051446f8279281532b6128940a985b04a429f93be85330a6483e8b9d0c522e6c6168c9587620d748f64c2d8c522e6c1b18b37049e1af404e830523da0d441ca80870286098c4838e8f14310a6614c907d173a18a45cd4b07a0fa2e7214cc24f0d7a027483e8b07053229dc17e835906a20c9604383251859321e17e91a1184a03e41a84c2d985a050c01b4c6b828a0342616c24b0442098a192c22f0649309620991829813416c5b34299a2c2084414c4bf18dda142a5ddc3750ffd21ee41d887a90430dd44104b6187524b1a555c395037e459a530c1ed192927b61e581bf13d927be29d87010ae216fa4f6d06f0b7d1eb605187ac90431c1488a411f8cae047a3ffc1e9219220843ff47a7807e1e9a3b8c3750ee10c9e1ca917c846b21fc02340bd8a7602f2112c511064e13c42778235044a00da16cc2d901a126a6126914c9343059c0b181d3028d25e617080d0929f0dd466540198032363a4a3c01919b124ee00c8cbe85f3006417c4921803234c248dc0191859081600c8204921700645f84907803227b247cc019121523ce00c89a891db00644d0488b8032222a3f8c0190fe10d6e00c835a90430064410477180321dc2473c019264d02f600c80bc8c27006430942bf80320afa46fc01923cd0b9e00c82e6919f0064878481f8032207a059c019016522ee00c8ee4916b006496948a9803232b20c7c019031d225e00c920a911f00647ff487b80324f6a437c019286521ae00c8b60881f006420741df8032077a42ec0192631213600c933c908f0064753483b803225e241ac019255120b600c930e812b006404a482980323b3a411c01925b9205e00c8a6088270064209481180324ef23f9c01927851fae00c8cba8f7300647e8476d8032444a3b5c0191db119f600c8dc08cc7006477342df80320b7a0f3c01903cd17ae00c8c248b5b00646044543803221ea292c019120d05ae00c816a81a30064068448d8032) (q (ReplayFast.packedGroup 6 0xc242868513091e1a7c06b427f825e24aa109c6b727b2243a0bcc09920d651e40d98087138102660458099252e46fc2038179042609fc26991bf080e4e6436388831be909fe043809902f246fc2108433098605cc26b905110f64e640459297237e101c1098ced0ca6220c6e04213945625a46c089ca82f302640b982112732022c0bc878118e625fa0bcc09902e608448df8407252e4e643c082110116495c4ef8d811551026604c817904fe084c26986c7052e273438e89d2852f41f4526911122c629042be859f117229b213fc27f02f2132414b84d320fa274a14bc21309a60a5c888876514810a5e14b80911bf24c1c42c9352852f44448be84111479084e269808b20fa28c20bcc1790132084c14b84eb13361b1c269871d137113ae99089590d8e1c74295895f0e0215c44f6429782f209fe26983c320fa09fa109c17901321324045897d130a255c10b86c70a563b5418d8407020a34d46d0898121fe260a0bcc1790132132414b82ed0bf219dc161862d0f461b1c18b852b020a041c08683151a16134c27581f304264f8c1d089f889d70bb4872915f11562c745978b370e1a117c2c084eb0aa90b0e99087f926420bb436383170a56041418a8d0b0bc6177c34784dd23e6457c4fb89f508be287c2ac429785c605e40c3c2ed1bf60c520bcc669099217e433b808b052e18b455689e510be216c55187a30e920bcc04890d912360f3c92983cb030e0b0c16383a502f21644399491b838e134c565429781160a5c83e84d313c50a5e04584c9013219a410b86c706360c5429581050d160bac68585e9080e3684289829705820c24329852b0dea1bcc1ca9371151e115c1c6861520a2098214bc2970f0e060c1e78a9a8cd30264269808b0cd2213e83e8aca8cd3022c3348df922c21d944ee4669842e0b8c38180871daa101c18d86c7020a14ac28983090cd20dd448d484b8a7e34d23b2c41122f902662648c73013229944b689d114aa022c5169111147e1d9436384d31be91d966c085e3260e09a41c88411810e0ecc4e0409998e6022c04c897f13564c844ae4277953a419c55b409998e613242fc8677011602643168b4d14162ae43a4809105da1ca418b810d23fa01c48af8ddf06ea2c9204ccc73099217e4045827701321e048af89f281330bcc4ef8aa9153a213c42582170122347c14b82c3058e3b54134826f0582104420591fd1b5a1d946ec8ddf04ae026213bcc7309920b8c6fd87810116277c554930704d209c413b8a8c9bf708446fb4df984220a026fbc37504cd27ce4f98217164937d6524871d14c51ed617687b509ba4aea571c64915c537ce66382a48e3b458c1d0871c9be3193c5454bfd8a7604a45fe8dd69bdb08c423f49ed874227b26f5caa3130a419c5654de793ca26146c08aac9bc750b41e04bfd83c61e145fe48098222202493a4dc1a1d628fa487c90f06411dc604387709b1f055c0ac83e294e310949514a5b97e218a452d845f14e12836133833b04c1106621785710a6e050e043878b0832142a058c2110f15022e0a1808b0162357415048eda7361e2a2dec53719321e2c20cc4ef09e22e22150c42f0a7e44942e884ef20b10a7e6398a6882870a7c058808706c60a84326935728d6103c476869d02864e3c1a742a198e60a7c3148d8f06c6195c045866d0162283420c8433085641f45ba8a7f0a8a2c9c1648fbd0b7a17b415082631ec23ac489d828d1f5916f61b18087081e050c2de8164883318a41b180b10bb63f549a98e4300822dd403885450e42449439e83e908312dbe2ba9126853f022c6c7866d1b8231cc5c0928506c615142638b511fce17249d68b6f0dea484c14f92f50ad20e542be860908b208fc7fe855e9b83022c1624d8f811602c46aec6bd049e4e4ca23915686e70d7416b83729aa30c146bf4c858c9a449a522c6ab0b8218fc1388d7f14892fc652e845f14e52e261198223006d2c568c79359046600da437c4750875210e9bd8455231e1bb4372937b0b7e113c421478b8be617dc3548bf08c2740d483184da8117134c045443b91f250c2102c01d08763214a1086b3010e17bc35486a30d3a0812172c1212011022e04580b1010e19142078033273210bc64691248117022c0588645010e103c1b18143023232340b1408b81620d8c04582db045a099a056cebf1cae3c247a78f3c811702c404386130c8a103c045886f162a0d8c828801d099202b40a180330986270491b8675191a44940b18165080e041407e81bf05ca06cc34d838d0ace2e2466e8dd10a5e0f2c3c58d010de2425a5c4c5b10a0a2dd45b69212962b02c443783630c8a021c20781430be2505c6468b8890df021c6768b1510dd022e05886450d7a173c127808b22ad32ce217853f196505be26b845502ce05bc0b14d3d86be0ed40a2834a9a0314c45794cdd8a6214bc59140fb81f6058a66cd3430b3d331e98082a69967508404385ef0d52174c4904c85810e17dc2f8843b115131ae21a8d5128cd0b9632282e528312e26133816505cb0b9465947f1a88a1fc41234b098ba623e250cc0c5019e07ba4b9c7f102bd230e59f8b1d275a2cba14fc5fd0a2e1bca0d5d31712e502c605884d311862c2483e8b371712286435a829f06c614fc09493af1fae01bc0b3816308621a7c27881ab1ffa37046424a19961241f44dc8b890162) (ReplayFast.packedGroup 6 0xb6c01c80010c92022c0438141056a06b410f84751fad050601c92070281072e15787fa82830264264803909ae0b6c00086490116021c18481ad052a08ac06b40ff8a7e11d4287841f1022050401b4039899200e206bc475018100e604c803905b60004324808701ae0ad4104821f08ea072c0908907083e323444b40d78072026426b82c281834bb429f881b11f100e604c84d705b60004324803904520bfc07f82ab0182029a01cc0990db6130c26b84d30002021c01c82b5111608d4172868301ae09ec10f824d0616083a06bc087109a11d4224841f080a268c1c24039810e000404c864909ae0b6c14a80390456130c6f980d70eda2c044e081bb0b3e0f6e23a853f02be047447c88df089227f206bc22b08ea084c48388df0892107c2028cbb12c100e616d8649055609840538487161e185406b40018992026401c88eb0132022c1ed84d700010f6e16d86491f9208b40d6400181321dc426980010d8e0f6c2c8862714ee14cc53243db8132134c36380010116192416d81ad0422022c05b86270f02144a0d6c2610dc20a92000c6c70a5602642618039056a0b6c324808704de00042b781ad0412087c49d8564835b15bc20582e48003026436384d30bf20b6c32482870cee022c2cd81ad077608243e0841b1f7e3f3c725825700023e1a0d6c09909a61b1c261803905ca06b41ed865308361bca1edc21f03a60ad416d80870612064c0ca8119053a00dc6a58392835b0264269803903a61b6c2cd8cdd016e14ac15a82db02f6192413082ab054a099c11f8085035a185422b843d07ee106c23f8395036e0e2c1ed87230f4d11fe20d81d30b3605ec1c7927105d6052c23f8e1b1da63dac7ae92051e81106e2978b6c835b0264269803903a61b6c2cd82b505b61924043868706121b8c6ff819324e204641c588df1332186429881ac85cb021c06842b5813e106a01cc4d70986026457180388413373c130403989a600e40b7c6c7016e189c0bc40398132192416d84c91be609a426980390ca61b1c84780b6807300e404c82e5010e0b6c26480d109a60824184816f08de241c2058213072a1b1c2978b6d0ded05be04385d508922a4430c861d13461a7c12b8e9f02de4e7201cc0990ee20b94043864905b613246f980d104c20aac053801d004200e423786690c2a0ad2334c0990c920b6c155808504c2134c36d868706121b8c205859b0d8e14ac66e80b729222664175838b01320b6c130823f09a60a1c33b847f0a5e2db470d8f6b1eba0e8c3fd447f8116178c240852f20ae2aa2205c5650ac61ab474f42e581321324161c2db0c920a541428df2856b3234a484295803e087ca2142778c92331c4684213806600743f942058b3e158a0bcc5310a5e2dd205bc52f268d026605b8179013219140438579114610bc10286a905ca22a204cc4d302f202dc6f680988317163c15a409982f21acc05b86452812022c04c82130d8e1f04161417989a602dc20580990d8e05e4023818b10a209dc5c88fd7010e189c5ca890b052909de298827682f3102c2648179016d09de0458276881702dc205847f045e135c04384c9015213c40e989c089e3049c0c8440b816e134c0238099216a062c363808b05871bd43308513052a13c2137d2eb263e115a0c5c08b0fae189c3e940b789a602dc0c586451965062e26b80b7042610441098099016e13240c5826f0c4e19a452788c30ad61ed2137c099016e1324363821303160a541378b3e852b1c748af8a7884df02642648a51058626720c5c0990116062c313898513ca2b2c5568deb10be216c5198aa325ea484c92a81c718860e94179849d19520f3c3a893f68317156c5698a35154a2abc4f38acd10c6261c39182f30122085c3c381c7074a0e8c14a818b1daa0b1c2d7826f021a102c2c4871684ef2b343138aca816f02dc04382770c8a103c9ac830d26d919a633091aa84ef1b1c10980b70116026413b86270cc2172490986f50c7e0e5413492430cd226e45b98acb24ee29da334c5330b522ae477e8b2484ef1b0461385130cd209dc2c846698d824c848af875a8b234d3c5334513959a14cc55d40b78d8e1b04109808b01321f3437a86610d821f3437a84f1016e419c6398b7489e32ce4299896a842702640458375039b0b8c3e74099839a021c04c93af1fae10c434f8475089e4a4a0bcc0470116021c0bc821289d704d445783230862107c41642e7825214fc7eb84f11341084e2bc93af02520784098d06503310096098822f044200920e6c4d301321b1c10986770a26011c0bd85f901161b043e686f70dea0f2c1e484a50b52068c15980df039a1d643ab862d18ae1e3c29788e082630c84194813110590096012882d0645084e85a809883cb0b8c381848b07ce06cc1e04179818603140f283c105cd026626984eb02f2084c04c808b0d8e09dc05bc0b707961bdc2d4898312be44444c744eb82f2084c04c808b12b225ec88882771319084e2698099042609de1b782968427084c0bc84eb0131084e2c881790132022c13b86c70776462c33b916307421c7437a8efd094a0acc06f81c1099247f410988031002428a109c36f04263aac7d3427781161b1c3e08c7304ed16460bc80990a2613ae1b784ea88230dbc208451399ba1b1a275c4d7082304bc29f816702c606c40f7429785fe463206bc53f010e)))) (q (q (ReplayFast.packedGroup 6 0x8fe1b78229073a098c11f8af482770dbc297813a858b06b42a2808b00b20b14172c36f03da161c67c81b710a90b161b78001010e1b1c1c2852f02822ca41728a0f23760b1457c42e586de08a41ce826315f208fe11f8334858b4f5c385811b0422104c161ced50892083209dcd2720aa0414203816308ae04ec29341ad80b206b414ac5cf010e0dbc104938718de1084416424580020b12115c22f0256315207fc5370ae2123c35a8ad50b8a3b54108821713d208ac18b82c305d61b6c07f843b0c1e083e13d820e81ff03fc23a422b820a0c447619430841308cc1be41f78a6214bc55b41ab820a141a0c3c54502cd041e298852f14c502c60458ad50c4e2b6202cc1870162192c02c8c8d18d501660c380b108564a8c2e885c10f92084400084c7252e132c25d80590116021c11981070c5206ac4eb927d24764dfc1348a4310f629420d5c781130e2aec2898808820f084408389d9150a49f45224107820e26bc67489bc820f1e045678abd0a662022058c001030e041c0d580b1083218a421792810316510437681dd991a050a058c001030e041c0d580590162276452e897517e24c2a0d5c42f09da322c64c903a81630004217808b016210bc29b88ed10d102c62c886c705da14ac0588314821b116466a41078356041c104808b021a195c3f0867f23560e541608c7314c22922086cc731459041e0d586290456041c36387810422195c33f91ab058214bc6fb8994820f1b1c86f810d020e1e0494086570fc2324c1d682ed21ca145428c91db067207dc2e581dc845708240d580590116195c3f0867f072a0b04363852f13be4dfc5308a9c841308240d5822b18e64ec4531422b85da1b1c3c090df0a560844082915f19ba0dd41318a1302c508260d5808b04124ec451842098356022c10489252762260a104d3b1156d06ae045800100b2061c0d584c104120a7c3638781042208ac29789ae845714ac35986c124ee283c5a891111b022be420386db26f617cc22b86bf0d562442104ca37157a24944c441aba3fa03d40d5820914d233a453d42098d8e51fc3c082110d8e49dc5078b5116ee3604048871d080e2ca49bd8375250a3ac20d5cacf19d22af20c3c08b030e18ac10481ab098e08ac24386c70a560912115d3b1159506ae1048059030e18ac1158a5903564a0423e857d08be322c537422b84120a542b885370982061c02c862b0002022c33492bb21be13b40828da1080e113c47b82e5045519a66f384070cae34d49618ac2852b08240c3862b000240ec64586c70a624b145c3420980b2061c31581ad0412275432b87e126fe19fc1ca8a4f05822982104c1ad030e18ac04582950d8e437c08285450002082430ac1ed26650a5655c898508360db20c3c295030e000426385770852022c2c88523160e0bb43c0868d0731164656785911a550a560c3800100b20a544ec8a5d150225d46c080910bc611f49838bf10c7232c46454295800201640c3808b052a1b1c86f87810a5604146858615080e178c6d0847e8c2b18549908a052746285230acb630c2a270a14ac9e915aa2624558821701224c1c23e863908be1bcc563857d1915061e0008059030e131c0d641878cd2061c4ec8a5d15020a54534418785da1e040c382170bc625949418a0e8cd3022c56a808b13d205044c491f5156118566c08a20848b4d741224295a3ea25d20c3cb7d24be270a02cc18700b2069616b8820830f01640c3943d182a1b2a0c3c1a50c561b1c02c808b0a620b5c53b8187109d069636381ad00020a540d2903b191614c45ae91f1171516462988ace890f4ec453b4295852a189c23fc5311739106e2978ab8870b14bc5be41ad800205be01c86c680b301640d684c702de10a429f905b09de44920b7c87502dd06b60d6838507b710bca1e438580b206b41c2853704de0f6c203841b045700043608b67045611ea20dc4ed1b710f6e29b912509de3262115c0010456022c52d91b30c562d148af8ad8870b1b1c000822b052a18ac5ad42958a622e82115c08b0c4e18a414a8a80835b0164045822b045a50f42038c15035a0fdc160800107b60e121fbc2a30dc209821edc08b110626941cd8ae0835b08aca1e805926ae021c3dc864d045a022c10981ad072a0b041c2c00107920e143148c7316510e166398b26846b059c07c816480b308d400081a500b10b9634f86a92795069625d853f15ee416c27781a48183021c34f929308e9016602c84c1000208d40608449089e32640d28da085870c5c8cd82ed152d069634f808711f209343388b1081ff09ec4d440c180b21b1c29582350002021c22b8431083e030430e942d0166098410f890708ea0474a1840c1846a1b1c2958457010e10c402c8571049a035a02cc00101ea1b1c29582350116021c07f80c108961124227903509b6030c07480e519f2016458882610d3e087c49040c1810e524430e8b0f049a491423a80c10dda0694a2c40ff846a000481d8c8b12c203d4363852b0116021c07f844b0892113c26d80c301d2039467c805917ba4ea202cc24d04ae248447c805908e903fe22b861d161e107c1268087006e022c08e80ff077e432c83d83da852b2d048af8ad4846b3f24115c0010d8e082629780990283022c55e862b1571026604c862b1652457c534409994ca457c5924039a03a18ac05b40018132) (q (ReplayFast.packedGroup 6 0x1b2c360816d1d9509ce00086c304e6328a107c449017a115c9aa86c083ef06f4115824901fe00d409d8369209a04640fb825304ba0f5c1ea860e83ef41341b483290456092407f8035041e0b5c0fb82b9285e1264653420f827608ac12480ff037a413408c89431bc208fc30b820f00021c74365420f841e328c13987890cf509ce05b8b551ba1083e2cd866d0d861d1208cc6ab0d42112408c41bd8456092407f803502760da40de893b08d2083c29891470ac21b9c309420f82761524124820f045208ac07f81bd0a561b1c365803512760da41398789210e0cb619688950e8109ce124822b01fe00d449d813b06d211242ea827306461a846a583e11bca4f2c5f0942d05a212e4373856284e7055c6c783df0dce09542b283f50be5083e124822b01fe00d40de893b02760da4194904d04e611a40ab8d8f07be1b9c2b2846b206906f62a4852b037a08a410786bf0d8e0e543ad420f8456083a35fc13b049208fc0de82290b36152429586bf0cda1b1c36593ab0f121c7480746bf827609240de822b01fe0da422485d50d7e0c8c35081198232352a35fc549017a08ac12480ff0baa112409d8de10a560da408281570eb20f7c203825503ba10042f941bd8b3604ec115824901fe00d41b4904d037a09ce8a386711a964a420dec36906524134124822b01fe06f422386bf095a268a0c5c18b04e518ee31d88fd0a5a24ba3add3ab0ded06f60ab814d194e06f44bc43e18d561a8422486191bca378c12a83e08eb314144d88b711a622bea3abd18514391d169d5878920150a6611086b7184a207c14c474191621582399cb6b17562eb43a28b848e4710345c243dd8dce0f740ca471d82da1b02385c9c90f0e28a20b6c6250c56271c56d8b9702da2c5a0c5c585031618945c742b98dca0ae2365ca291632444456e46c1938a2e4c589816d15ad1afe19082630602094a1e0d1830e160f0230bc127277d0e2e30b8c8885730ae41f3849907160a8a346c577092d19a62b891268c531a7c20246278c4e17fc3008fdc8c4f3df42fe8f848c2f43843f842d581ba0b549078afc8c1f06b41f145f38baa187494a84048be31af48c845cb81b607422dec4ab0b7d16ee2c78b928b2343d430b80a484e7163c139453183760f02293c0e909b5148e35c91e28a2b10bc2de404f90ce2f9c21a85770c963d6c965804f0032527c05d44cf89da133c1fa85648a27365c46f88b48a1f24a449b919a8a13101c24044ff82ce143c0b181b122710aa6040807f055113c616092e285bf1df416f947301a10e7e2988b4a827b0e7c09e8336846f08c41b7823f04ce08dc05f82e8886f2f9ca4f843728cd13ae2e285e5233e1a3a271c4350a0d133e27693451915048609981211151123e7e4822d0c9a4754152448784e2142211dc2311aee19342f886ab047511fe3229030847708ec42e443b886a48ca022c0d50089016e3ce805a885710643f5408f811e13aa20dc03326c110662e88a70882701e46d5438b87161a9a208c4ef11e10fe602e8dac875b037427f417581e605d2022c04515fd0ce601f8bd6866b037c41b41cf81be073a162c07d1fc50a7e3809014848b14c4a24420f824e00e20fbc36f073a08a416b85bb03cb491412e41dd880a1a7c30f41919eea2dec237417987f2015602a843c8283079c0c9413b86de0792091c12308260ca208cc4ad279503fe1b7882d01fd02f600086c4816308b404cc2d704cd0166126820e807305bc2bd81908003022c05886290002016401c8c73157500e604c803900b205040f19297010e3f2466b8119081e135487340998116016400081f70d8d01660bc8039800202c4315808b0072106c363403980720004058808b0c56021c05e8059163e3e8c7eb8aad158613742714039811602c4315884f00031b1c000809900b24ebc21880871fae11d4354869f03ba2c7c4288039016218a431585311736093430d865314ee2d645c3878120520844134914c813300040978de10a7e00e4043836f1e5e091427581b120f500e600080870a6e15c405e80590252078c19a400180021b1c0ee80390d8e14ac09d805903ba00046398bbb013105be0f0819282770774000813b02dd0a560ef84f0848b0dbc0b3413b83ba04ec05841dd848a05e60bc94410dda10bc0ee4245848a05e47e4829500b2011c3638dd118e64444680419183c2064405487410dce4faa0bcc29500b205e4217857903b905e60588629048a05e43634245852a01642ba80b1010e15140f18cd70232103c37285bf0afa4a02058c001011602c42c88339058a0a7c0588001048a3f5c26e852305da1b1c23f868f0bbe0c5219cc2c5053e02c4000808706de13ac0b742c5853e4f4c122c0b104890a7e0588059048a14fc0978de106de1044074816681ff21ac018806681630004045829f075a022c00082c500b20a7c19c80b1146e021c0948da12862101c218841f01fe030219cc2c500b2000414f808b06720eb66398abc867304a4434429f8a8a0b1402c81e30aea0a7c0948334853f00041628059053e0bb48618cd6866b057c6ff8166858b0b14188c12719ad0b1614a8087017a050400086c718e652041c24295810e08fe11889bb0d560c0418187b9270d050602c8295028106b60b2823510f1050602c81ad058a04ee2a2862b01160004172813b02822c9411f84cf1415) (ReplayFast.packedGroup 6 0x1d3c56f8b6b23ee2e12145cb830a5a2e8a141c191227a3dd2135c7ef1126205446d8d73122d023e5a48b43011e2d1a124d40d0ac108fe089823781161b12114c5d90ac9083e32e9368837b09ac3de412396ca2ea49d68b9282270dbc005408f840627ea021c0bd223d00be2a0877880574c3467c4025962609c4511401b8f3a24ec2b0400b80160c44017400b805e044c01780050016006c01283430dce02f44b18087010602041dd911f1ba9006e015801b04520b6c0f287de803700ac021801b0a921de2021c42108fd006e01780050776002c01a82830246006c05e820f0086101c1fa83f30dea4ac411b85c30bca17f47f786391f61010e0178005001600ac05e808f024600d4141801b09ae0fa401084c90776083c05486f5256206f411b85c3047e10342f28faf0bd23acc1088042847f2c8455991bb140d048e017802b000a02f4047911f0ef241d429586a102460c8a11bca2722222b6a0dec661170500ae01781bd047e00ac0de8549047d06f6017800b003504ae2ea86290c31049e34f869d0809046e36c915a805706f436a401b9a962422005c005077600bc08d81270016006c2bd8343004a092411b401b805e046c093800507760a2c012802d0102006c01590911b8a0d0c37686e70ade340c05e812b0a46245c46d881511263bbc438428b805e046c09384b705160a3483a86b90ce90a3600280bd07fa447c69c875a8517046c11bc4490cd9049e04183fb0049046e00283bb005e046c11b800b024e092632386832311083e5898ad72222288a093c1270cda1ae40ab4127800a0eec11b800b005e046c2bd87072312049c24a820e824f00bc48481270d5a1aac9dd8405004908de0178083004a00d4142811b252a1f7c2bd8127001a065a107c127032d06f635089228257411433a411b823600bc0de890882470414091411b800a00bc48486ab11d608dc18080bd223e0a0c6f686ad077648d4108811b02564d540028405001e345c0128757010e083a0eec5d503b908de0178083004a008425988eb1a2e0a52091d0790245086e74f85a2805f00bc07fc39d052d00be01788ef01fe06f635081578a924fea08cc657170903fe0178229037a00bc1148287000a0eec18780bd223e046447783030602046c07f40e381c60a9208cc7890cda3db4726803f00e21c8438c821b193a07d47c486e11f7103fe35380ff21de352a07fc0ff208a020c11b402f8232134c0174043817a01dc88f83bb061e0c847b182eb0bbe010c14681f502ae203c10d875d0d1e1394384423f800a08fa08cc119098e00ba11bc0870ce2375208cc005046e04620fbcb1317562d0c2628ba8823300bc6a38005023204ae3eb80bd03ed046601780050256046436b823f817a1e2488f86f4823304ac08d802f000a0eec35b872d017a194488f83a709aa16e408c81650422424416180fe82571514017412395c20e6c1d08a8c82330ba4133402f800a0464017411b845e3dfa08cd3850a9205dc08d8cf901d22212017c00502320884117802f017a447c095875a805f001408c8231024602f488f81f7045e08443ad86f50cae3b5476586610d96021c8f780ff089200bc110822f12761bd432986f70c3a15f412a83090ac107de5898ad705ea08fa095c1f708d200ac4354119800a048c1dd832906420bac18082490532046414180bd223e055c26483210602098c1338253065204ac082826f0d0a369c6a582b90515046619482490532001409183bb017a447c3658119125a1fb462788bc85334d6c133411986420bac0ab830105060ca4095810505160a6408c82b98c7621aa14cc7890cda3db47dc8ebd051a303a145cf691d6e39247da85050a02010c06a81f507de13941fc4273902a09c4449424986420bac1948105000a048c29580bd223e41e40ab423f9626410c511415782ae2842091c005077604bc4ff832304421ab43508303017a09cc88f823f0246104412491eb2756166c79a8edf1d72060496689b684e7150428686e70da50926208856b0aca11ac920423f89a22a4a115c56924b9083e7db8fc105163aea0dec2db04cd05b62c28ba28237046c3e74157a0862bea09dc6d91635046e06182e8800b001408d8a7f1bc200141b48545098e255405e858703da05940db83c10462046c1a38615063a041411a8637053223f449f92ef11b5046e002854505c90016002839d06d20a5a056c2ff20a50016115836902760d047af8bb1222e41dc17e91790422088408d80050db202f40b681f7015a021c49d81bd05c632dc245826502ae0d1414c41bd8f122d9c37a8395065a0b0433f870a815b04ec1158bb104420da483b811b000a07dc0b69179017a378436c82fd1ebe02b43c481bc83ef11a42b68371006d06f633d873282db0bf41b4824f013a07dc192933a815b0b8c65b81bd091500161b4813b20ee046c8bc82fd222e2ec41a0832b1bc2166c05e93ab000a083c26482e3196e122c8fe826502ae05241a2816d0159083e09d9179017a08ac107808701fe02743c480b8841f04ec8bc80bd2756166c1b481f70cda1e247f541f7a2f20bf41b490771bc21af4127809d190e0d4431d814d1fc906f61328157068a3f940b6c63b053104ee115824901fe06f40b68469006a24ec09d903b04de159a0b6c13b037a250c6f08249047e185c11580ff03ee0844114820f04e6))) (q (ReplayFast.packedGroup 6 0x358a226c0cd22c209e45a3839b0f2a08442b382c104d20a24513852305460bec04282a516d219345d4844d1b0a2e0a2b3c279235e2d1a226c279168e148c222c579060f494c0df8306854315bc13c8b47071e45243568adb15ca158213cc2790542420ca2242a18f121bcc150870502d90a8613c844523d10a2e4a583d484f30a2c22689c7144e09e456d856716d202440028a8705da0a841ba8ba9250e0c6408284810a7e101c27f42a185420a2a2b3c28b04f22b6c2b38ba9000a2a1c17692870632041457b456784f22b6c145844d009e041400290df150d0a2e0668b83089a159c1cf828b20f1159e13c82f4889b1134292c54517751136513827915b6011c8888b1684f311343738279162e149488b8a8705de07849da444d8a4a11342b38cbf0a49159e1ca9185174514960028a8704f22c5c291c2ef138e0c5c1cf81050a7e342c6988b96888b1e24845440ba1a6460a13cc35d04f10cee936863e84f30ec43028bad0b064ec45d140cd800a2a1a064c0cd0ce501b62558278802b0cec370400986d22a0a003c4a30c0e00248a28015000e01b422240a19b8a00d4440407f8a4607841ba817b05ae0b8417183c30956032466583e309b61b9c1ee80a10bd601fc0dc816508a6066c2cd8d3908161a7c49d929317d642dc29285311c5638f431c8e428a4b07840648f490ace3d32064c1bb0a4a4324064456783c238442558ccb07c6136c1ee85eb0f0a06e47a2816500820fb422980711e8e3d2c38f90cf1b1114c606d91c3243d148e0f08083096225e41ba81bb07c6332c17188c707b9141605e8adc89df152c2cd40c9819217ac26d44e5882e3aba271c39d13b504ce099847489a308b4023438b86ee0e2a1a2c5170a423c2a122c37b068908e611c8227006d002e122800a8227044c5a944699f1a146477540ad894211a202bc0570159133e05e93aa86830d0481e449986ea252224ac6a328d5123e10b8005147111fe2a092bf0d3e1b52234c0dd055e5142066cbef019908962bc8224888f50041c7442b8062007411e41f783ee3562213c411080a326213fc27b04fd048621781210bdd108e285842711f110669ab8037047210aa208c64d0ba6089c2fa44058d5249bc23a43fd84d24f3a1fcc5710a7621bc23a84270a150fce2ba8129086a516a1f7c42f19310f9e54891248287289c5d68b6905921a046c0840702850f86296937287ab19144518dd328422c221e0d377083223e46ed43a78d761b44372908d231e1b742e786b1049e455c45383f317110e7e5c18111138d0e76508811112cd080688c82010c790dc62c2927f187a1bda1b7c6e507cd0da65448625150d0d6e12793a71a7a0b8c4bc844b01ea4a9a050c1e101410d6653e852d14d50d460a281db02c90d2e20382111da90d1e37383e2842704dc10940bb81761a321a2c5410e590d0e297839e868305f48db433f80a608f2196c08100fe0a9a13bc57101ad07ae64481eb04ed0ca60408a94864b20d444b41e583ca0a92191ce9f0b490c868de879e863b446c2f3431197c61d8460d40a1824a028214ac2d706ea0a52183c80723350c0e0888318860315dc29f842285ff13743d042fd8a76064217cc375071502661ba809884bf0b8c12f42f583da0dd438285450c1d00ae1ba81ed0a7600ac3f1401b8ade006a02cc5d700b100b600f802c85770ccc15d427f8bae09fa017c37b005d009e277802685cb330c6aa41418aea050213bc2dd04ed0166185805880cb1b64357402d805a019215dc2bb10190b7e19f8266858715ac267401389be004a14ac1e107cd0486354812120110a363308ddc8507007407141919eea34d41fa819084ff0c1c413423f8fc63dd4623423185ae123a117c16717ea058a09dc701027508a60618634844305c45b241f796ca117c5c941dd9642117c59a4157961a14b457d414d8c920b7a093ca110a5a2872089c52d16bd019e0338abe81ff4aac5bf404f89c6013a07ccb9f138a071c5a140678a5a2b42005c9bf0a5a26c2002c6b70016001436d8d0705fe044c1ac86bd049e4cec83b8bb101f2088440f806705f20ffc0ee4005801600141b7811305fa093c99d85f1028a0ef2056c051285d002e00581570225023e29e90728017002c0898341015a2ec2005c08f0992002a047c23f000a044c1a082f5042208c43c4808f283e03fa091c8fd0c7641e207fcb1716262b7c58c400b86de03fc1b7812302ae002a091c123000a0dbc005834105fa08fc146810504521bb4373856b0ad223945d88211044207dc14c82c3052a323c203808705ca11641ad822f024e115c903814d0e960d42117c4d70dce1bb4223867501a21d2c1848453028a0d2c7cd816484530a34082823f02461b64002836f00160bf435b827f05060bd41088221046208bc0fb84d3045109fe11f836f00160d0414681050246001434f869d0aca116418083f505ea4e1c108827f05ca134c0fb42e585ca4bd416143018aca4d0c2b0422986e224ec114894684ff09fc09142e597520094914412386de002c09181578d76055a091c28d020a001411f82e505ea0844118812303ed0bd61b78bb100150b96097828d86de41dc005412389a64eac09192130e9d048e76a812283ef0a340fb42c397062da415cd40717450a669958b7e851b0a3414a42978e462daa14ac5e90d12170c2818b82851b) (q (ReplayFast.packedGroup 6 0x477415243a78742462c1e582cd074d175e2648cd8873f06841cf4427885e109a2eac6b50cd10f062eb8cac80b32f9c1e04031843e0162016c0310059164605e8a88809b01342c845a582e6210a2c3c64526b208b44998c15285d15368a5840727060c6a1d3c2ed2356458c3c09057094a068c8a7436586ba3142172c0bd14fa25541728a7b0cae161c52642e58b4a4cbc5268a310406038699180e0840702f453e82030baa29ec2a685d91461080e1728a770baa29ec4e9820314f10b9605e8a7d10560b942f28a3106ca0e9a2f2c5d514f602f453e82e50bb348349fc8a4c85cb29e42ea8a7b0caa17244e980bd14fa0b9408f86f50c7e137c1ca826904e21a3c8d3848e8bab02f44248a7c8243191409045a5817a29f22c3d1ab1462153605e8bfb14f914d610b938a89e30b5ca0744d1928a0f3c5a4448f891e134427886c7161a15241bd81bd0ed113c626889550d8e2c32268c52b017a2c344a184d11616195c24781bd0de9134605e88491619123e11b8bfb161911ee1cd8b48889b084410b87c9172510ee9bc86cc87530ea44f5425f8422097a18fc31f23f110b61d983e4883b27c41cd89fa8833189c60c43f98dde1a641c643a9891e2b5a034c0690725080632b820087171c1c5e543778d663212145c3951009029696580a525a202ea13cc395229107362bd8cf2806b00d4010823c8013526c004411f87f2047c1458b22823f0ddc1fc81cd14120e2c55b932f16ee09e49828fc90dca047c5b9427987f20e2c55b932f16ee0d941bb8b750cba09e21c5c3a916ea0e2c1fc837b039a282420c86d087530fe435c837b242241d45bb81cd14123f245b983770dca047a1c5c3f90df646e45bb437787f20e2c5918377072a0e841cd8ab715e64cbc182885316ee0e341fe8b7487170fe4145c1cd14120e2c14543778dea0fe40e68a090ca603845508b76839b0fe420e8b2322f22adc0e68b770cae107459186f505160e541d493cf15e609a498e838c839b1074591842d07f20ddc90681cc883b0fe421d8b770df60014531841d156e0e843c0918b0dea085c16086531c022dca21dc2c9083a462c55b441d87f24cbc20e827116ee10ec5bc800506ca298c8b093cf042220945ba443b85920004340441d883a10b699783f8883b2bcc1fc8b7705920a1c35d836707920e5450d441987161aec55b8b23074246e45bb90ef01c10e2e96a838b072a499c5bb43f9817a2de21f0cb6b20562e6219ac763066a1dda1cfc0df0cbd0e5e000863286b301042a64107820e0d621a5c4b901a10d062b2859a857302f429a42a1989a312c37742018b8a0802145d20d16e909e63368fec844b0e5c291420b915a186a0a1c7c321a63f8209ac4dd0aca4cfa086d2691511033606680a30af6193411682a925421062066c4250ba243ca02dc279168e113458b805b138e04340668ba3000a2a1c1cf8134819b0334269810d00b60e7c4e38b83089a2c5c92f878905d64ca419d4135a0ce437c112410d8286113458b86db026a04346f88279086a082c49987068417043409a894b293e101429d9466828709e45a3814309a62eb410593f915b5082e5d4814309a61e2410584d30f12113458b830521160e32112c3950b4905b637885ae821b04340a1cba304f22d1c02d89c7038e05b42d7410d96d2134c5d6844d162e09e45a393f915b60c1432b91f10fc21bcc5cb83950afa0e3445c8269021904d6513805b138e04d45c18005150e0e7c9988ba904f22d1c8a59257080e08444718bad0f124dfa09aca2704f22d1c09a82c9175a050c1458ba882870014543805b138e4a1c18a831b0d1604142f484070a0e2e5c6d08341174504d60028a87144e09e45a3805b138e04d45d49287269504d609a8b690aee0014543894b0c9610d49b78143042208cc90c8018828704d421d8b68826b00145138279168e016c4e3844d162e252c23b80910f0e462c9438adb17520c141e78293038e09a45d194150ae214ec1fc941d0285016e2268b1700b609e45a38135175a289c16482251752001454392870f8e0f2413483952749016e13c844d162e2d1c0028a8700b60a842c38395085a10743f942a196d2016c203800505722a1a02dc005150e016c5b482a10573120423d808508be17645cb8b831b6604148a5405b800a2a1c02d83e11705016e13c805b026a113458b86db0e0e202a150c22517524ebc8f7422580b608945b482b9089a2c5c02382a104f609a44a5834b172e15bc39a841b0f7209021a5c45f27462ba432142b9889a2c5c02d84d0854309e415c8b47249a0a8215cc44d162e016c023864d09e10a862268391162d08962268b17026a016c13c8707272904d62268b1700b6011c5d1894b09922da409a8b83044a2ea4479841b0ba9089602d84c916d204d415c8b82826b13245b4805b089a2c5c023864904f22d1c4a58121175217646188269054251dc09a834b04490a862268b170bca2e5c1509071183d179602d8ba3089a4b2458b45d988b2117c4898b9687c309e402d8ba3089a2c5c5a38587072a0a841f08b968bab3b345cb45b984f6273a02dc44d162e016c1ca8279168e0e842d2d14915b5016e13c8b470aea113458b92cd172e134c5d68e8f144e0f2c0df855120de016a2c3c3cb079206fc1608d6327361f0a2b3d16104220f243ca82c104d22802291c7e52566) (ReplayFast.packedGroup 6 0xa3c16743438a5a0e7a11fc035047d044e1a18112892b2c4c10b8a46890b145c6f440578ba24d5c3268239006e015c2fb43b780ee161a0fcc077029b4d5c142889a80ef07e403b864d1d3e24cc16d822d055612ac0a68c1483f31aaca354077a8d62b8c03b85d1056a1fca03bc4c30d563d642e7869d0d52167c36d935709a61acc48881f90dce1bec2af89c10cea0edc05e825300ed07e62e786750c9a07e2238c5f105c9104e8d59163094a0e8417683c907961e0482b80df0346104a235c0bd00b5114622c8640873f0e7c59480bd1656195c3fb9353023d0e7e228839f24262c9a228c4d30b0a047a21ad48502e50e7e9fa80bd16550e1e0d082b1073e1cfc1c3440586c60d3a13fc405044e09fa1d3c573092a0dda09bc0050c8a29ac119821111fa103c26184d7006645843c08afb157e04dc3f9400d801a0e9a19ac00d066910ce006878e875b00341d6442d801a1212211c00d0e2d10860069202883700345e74413801a453a1dec00d0e290ece006870c870f00343354017801a005a1bec00d0e21094600690a28203003485240fb8972040a037c5cf0d661af4080808704a201bc2f786df049e229c8ab8449171101be2e792fd0d7a094403784210202021c21988231b1a173c359845101f62e22128c101010e173c35986bd1ea64dec8c7837d08421b7c45a933908a203ec3dc8251041504062e792fd252e4bac7ef92970b9e176c2278e4126f643cc7e9945709c903ee08080fa82eb05f40ba4379880a108c2864367a30a2d7a0e6c00522c229d20d5c677031317e4000863082ef0ecc2168193032a40e477b8390824b195c4e4407d820a073203dcfc900b501e652f89770122276a03bd3ab1f1e016a03ac22d09e1003605e8005001a06240d58075005e091445b855b0cba01dc961889e80ef0034002818900ea150403e807900ee4d7c685400d80fa04940068367189e200a006c07700f631fc1b38005001a05dc31582e482ef01d41bd836700fa0e1c4938379005e05dc83a9321023e14ac34e8ee10b1624721c3cc4f00f90de6493932f10ad0d9e3fb807480fb003403e87c503561f2c09287bb00ea4cbc1b3407d801a00143df81ab0f9604943dd83790f020b243f3807d00f6084410b87dd24b63d4a1bcc00d024a18843dd436799fa1f9a0c4c00d035601e403b87cb03122072092c36706f2049424f437980ea1bf4092807900fa01ec66a92290ab6134c3fe890d0a7230a447a4367824a003403c807d06ce15643ea4367989e04940d5807900fa156444f418998f62262092ccdf024a062403a8367001a196403c807d00ee01ec1bc8d250c9215a42b587d9023e31ec618922905ca2474a37855a86f3196403e807b124e15a461887f512690d9e37d86fd124d062600680750cb2313c3f38d2527020de2092c0750cb206ac66f88b70df63494324945d0ad222649c088a480eb15740d588bd001a1fb403c80770312313c082892d1dc623ec63d8434801b003431b800d086a003403a8813001a01f403d8c31127a033462d88d880eb003403c807b0c6a1952006c1ab0fee01d40238125001a01e403e83671e550496006807900fa0eec092838710820e847994387870e049603c887322ea2112006c075216e01d400688b280eb179c20980750bce22ca03ac12500ea4a6423583bd0836179c03c80771d0911ae0928075249d106e03a859a824b179c092857b0f5a065c03c807702aa39fa092c1250bce104a092d06d00ea11c42cf865e80eb179c03a807900ee01ec2b786691b66104c0ca8e7d04f619c420d81df024a11ac82246718ade065423381de8cd3179c36c856f1a4a15bc03c807708264a54a028e871d02195c45b839b1111179e32c80a300f201f433986fb0c9221fc39586690bce19c44648559118919c634086708bcf1bec32480a300f201f403d823b0bce3c8414e8d1108aa4562340c07900fa1a0447f8c29023d1a0603e80771a82487446e467180f219c448e46698ce6192439586810cd11a0e0dd818e8cd3229403c807b0cd10e1e03c807b070d1a0603c807b1a82227c1c3887c8ce7028c32fcc5b0cbd19c64748991120519a61c3848e8cbf01f403d88d2835706ac08481ab0c6f134c66f89508c4301dc03d82928abb245403c807d0ab906ae31081ab12aa350448a46218356127e03c807d0aba23fa0d5c07900ee06ac35886ff128600141b882e50a82047c466811b25b10de62b7856b0fa10dc64a1852b0dfe0de41b841ab800a20f431b800503561fb42b7807900fa011c25e8cdf12a21884102869919363a7c258818e835706ac21ac005107906ae03c8077093e204c63d88fb031210d40d5449fa5ae23ec03e807b093e33544a8465598ce224231bd22f112110d6203807d00ee01ec68f893d260610d446c4635850e011a315cc4f0f7d18a64a082e48c4f269c59081c716bd185e56b8b9f17262d845894615806e2044a3846138e0621fa307cc3718721bba1a5c1b50695181e2768c46886f20ec1c743f3a8be0aaa11fc713224902963f18c47047e4b040c8404f886e0fcc2bb8027009e10d4325812d1a6a0292284c0050b2106662bc85af0b5606fc29581991bae0214284416d82da0f2a2f9c62b00b517c68b0848e8bd70d7c1ad45e78db634942cf856f08e117960028a6683eb0ab40fa8dc88bb30f248b082c10422))))) (q (q (q (ReplayFast.packedGroup 6 0x3b201ac003000e014c0268c61055e2ed401e8c69006a114c6388601178e07bc0fd833680a7000c003808703061acc35886b7016a35e408b800911aa13f46c1845302b6014c363805a822f041434a86910c3e186c2298d8302be1464074834b1b0d02d60018105000e021c34a8691016a03b630f861b08a625ca05ac003000e060c35986b10d6e002446a803508a6056c23580538c0217ec5ed8d91198a13ec8ed80ae806b0414043845702be12a407488ba8007001c00186b10d661adc93180088007001c0438183009a1a5434881f708a6112412b861b0006052c0aa8035179a35346308cb519fe036c8e88d3f00a614646a740358306001c0fb84530892095c001815502961a54348861b010e00d45f18bb5016a014c28c8be4816b2ef45e28bb5009a1a4434c86e30d621ad41aa8bd507ca1ecc199839f0a5e2a9a029c1bb091a03ea01ac183000e07dc229844904ae000c0aa814b0d2a1a4430d86530bf2021c10880dd110e1c7c392872721b61cfc8808035050e02d4076829d022a32c437586e30d621ad435b8052822b33341888c1b02fe327a076c0dd009a1ba41538d2d19f6317407291d11a46150c28c8d2e816b0a1c043804d0dd61b8c35886b50dd21adc13482ad144a0a9c1678d13195e03941e28d050a86014e2df831b020d00d606e81550296014c35986b10d6a1adc2158363047a0c7c0f8817b2926344c62c8caf033e169c08380bd21be019a001c6950d22186c2fc804d176630d461f8c2f180a1c7c39090db226628946199051009a30d4143829d00061684600847719063112003c1830dd61b8c374800708a62fa46de8035054201346a9814b18fa095c68c815519a61d7c19580dd23a2362c1ba85190d4a370a01ac00717d201346a980dd1b3201042298dbd0306084435986b709fa2bf438f872121b642f4076803504ae449468c85f9055e07bc05a80110f02045a076c00717d23664020804d1aa603742298dbd15fa1c943a187210e7a44cc27e84a903060a1c07691250e1e0fa46da8415180211dc61080e509b6169c15c40ed809a114c6de8d99020a2fa46a980dd09521124076811502ca31f40af85191b8616d41d74165829e059466940ed809a1ba419680ed120d001e0c18be908ae001c0a98c7c800f36a40fb800704ae3462003c5211b86001c3d58dca83ef1a5434893f283171acc35a83f5090610f20c1c18b17a2357c6b8844f1ac2060c2fc85fd17d635d20c1cd5f089e35840268d3b0d661ad40c1871307ea3594a27879303e71ca44434183809a34ec06e8d5f0906060c7968d6483df0abc4178c0283b71ac43c4418b8316013437586b30dc61ac435a86e90d6e34ec5e88d75056601041328d7103fe19e460287fb0e3e0a1c867833f0eaa183c6b084531ad213f40ecc0bd1709062e0268265031612b40ec81ef03b619ba0f7c407118e151422b41d983fe062c94a81d904a6076e2fc804d1a762f446b08d65008222820ecc4070dd61ba424b86b30d62093c6b88c0b1aca11e45b3418b809a03ac13241839abe124460540ff808200fc672404d81fe01340438d7081ff013404086e90d323d6404386b104b634cc15480bd04e502de05b80fe82d71bac37186e917d2334c6108d710ec205640c182a082cb05f465241458cae2c62062cbe90b423082059d3ab1b85013602684c1019e031437586b30d621ad434b84c30956051440b80b3119e26b42af80bd03ee016c99f93ab0a3a18941f041458dd61ac434b844b095e12dc2af80bd27561e246e3404d817a05142a284d309aa013437586990dc61ac417482d903b60b4c2be81b91d3e05941b1911f0ded0516026814502d602f447386b1031616145d2418b8d621acc16c86b70b0a0b9459e8b9f143a0034747821715a20e548a4847082d702f402681450d621a642d1816b077e361c9d4911e82d70d8c6b64145809a1bac34886990d621a5c0b5836307a205146b8834f011606ec12493ab1ad905ae061804d0dd61a5c0b5825904b6062c3318b01037615840f781bb072a1acc3588ccf18f22f946e18d1519e2328406d921f007e07cc07987210e4e1e0c20d87190e8e0cc427480bd0439062e05e818b03b108761cc821d16863a3c31941d98d661a6435881d9037206d474f911f17aa32f46348c911a0a338406d80f3007e106c97387830b8e0cc43d241d98d321ac46c381b3871e447a0c5c6eb0d2e15f42b081ee82d7013437586b10d2e05ac0d9876b0ac2133c0d6416b809a05ac0c541ad8d321ac46ad8d6d1d3e010a0c5cd5b0d321ac41c7804282d7030c58081bb035a114c6328d6d0a423582026c6e306ea05ac4bc81d907c60ed417a804c82d7033c2468375019e35c417082e30dd61acc34b8463119e05ac2af818b1ad9118e067844b016626b2026c37505c20b5c1e186eb0dc61a5c4bc819b03b20f8c0818b0102ba15840f78ccf17ca3284298846302f6013460e41ef8d62133a073c0e703dd1476358866d0f12372a278cb4f06350af61cd85d8827b0e8482b813d0792458c8d582bd01be164c21943798ae20de2161c5c323b6318c28e9162801b46e4006422789da0b0a071c27b044e038a272c2ef062e458408282111262016c8c7937b0dda192c3a643fd9f921e341fe805a85170bbc14590428973160424fc1c70b5d004e2e4801285870b0c91240d981b2) (q (ReplayFast.packedGroup 6 0x14404b81690076029c06d8cb50b5a03646a7403b800600ec003844f008a52440bd80e5012e05a4028800b006a021c01e803f180602cc392873f012602d46d284651f023314026814f04cd02d6255814109b5024e0bd80e5031a331419c8f811afa01b46d2403d81ba05ec072805d089e021c673849b016600f4615818d1956221c1c3872519c21cfc0368f8119e100ee04b816900a2002c001844f006a02fc053809319ce2ffc01d80b281271ba402682ab0d661ad403981690d621adc01f8c030e4244cc0598c13051e024c0bd8553017a138c62040b3809a02d445040a7800600d40268d4519b600fc606851b0bf2318416f8252812f01440058003000e113c043804d0d661ac435a8477098e12ec2488817017e066c04b8d4519b600fc6068ca30c4a02da04bc0bf012e339c5ff849b0076108445082b30bf2145c67b87ab19e1025e01f8c030e4244cc04b8c13114217e42fe866f184501460058003009a014423b8483092233ac6a480c7182d01460058003000e113c0228087009a1acc35a80a701ca5244244805102f6367c6758d49087a00fc60183e90e3e1c94867873f1b1236dc25684db01a2169c0f3819b21f63322053c6b30d6a01cc00580030d6e029c2a980bd263e1ba402682ab0d621ad435b8ceb1a92305c622828f09c5029e05f804d02f6029c6758d49182e1cc48de8092814f1bac165818a8017000c375800b17be1224241818b059602ca005c0a7000e01345e68045089e002c04386eb0dc6031407294910f0a136c068817b050e169c0f38bbd0b7e073c0dd8bd4818b029c0b4844f17b6000c5e0804d179a00d45d780b302f6024c3979123289e02d62fc940f04a502ce5e0804d179a2ebc14786e905561acc35a80730d621adc2a980bd09c62eca053c44f17b60fc4022800b00062f040268bcd000e11dc2488baf012e1cbc8918d89289e2fb42fc866e80d72f042f18bd8808b03d422980350006013434a86910dd21864022805305490116001800708a600d434886950c320112029d40f0dc1011602686b30d62000489d8bf903b6355c67b82891a6d00d600180b4800f00d4001804d1aa633d400380450b66232c2d6806d01ca05ac1478c20808b114c6d48dc30a4231f40a98d70806b1a5434886990d621a5c01a84a70956130403280bd016500d66de8be9000600d4022804d1aa633d422b8da901ba00fc57e871f219e513c98f8db4808b00d45f48007000601342278d5319ea00a406e8afd0e3e1c8486d9133292a34640298d3301d601146e586391b69014e67a804d1aa6014c07480e519a63084049817f1949014e040806d160203fa022c04d1aa609bc1c48477012e308201acbe9000e000c02686eb0dc61ba42fc8035089e36646a9802901ba2bf439087250e7a1cfc38783c71b6a00841f48045054213f420a847708f2308407280a71a2e4f1433e82a4808b00cc6da86eb0d6a1adc34b8a9102f60114610859d19a632942b2860b033a370c87d81bb15dd00d600185f9000e115c67a804d1aa61ba450682610dc2094c1528d3302d21e1414484770189002e5ed8be30956145c5f2400797d2002c0038003009a099c0ad804d1aa6362c01f852b0dd61b8c35886b50dd21adc1f28cd303420f140ac806b054205ec36487668017000c67a4007800633d45f480351b5200fc00585f9009a03546a98d8b01ba0ac40038afd00a603a438f8dc3219e0afca278db481ab00d422b4053835e03b201ac00b0006013435886b517d2354c67a8d8b1b7a037401f844f1b322bf439287270e7e440401a863b1bee0984029926519a616b406a403599ea00fc0268d5301ba2bf439391010e4a1d0c39f86eb0dc61ba42d384c7006a0a8427e82b8806b00d42da814901ff370c28c8c7c806b00fc0268d531b161b8c1f2803519a503b6250842081b3013406e85171a89002e005866d000603560268be91aa633d46c58dc31b96037401f82b1035e129421040c78642025a05fc04d01ba035460340b5809a0982005c003009a1bac34c86b10d2e12ac00580bf018e50a41948f59031e131c84f80bd04d5002e2d6804d1aa62fa40018cf501ba002c0148cd315fa1c9c8808261009a354c6c5869923f611846998287071e09f2029c0dd0d661ac435a86b703420f142308bd703a20e7c0bd853301f2085c529403581ba1acc35886b5056206841e28bd703a20e7c06c817b0b4e14cc01a80f90c4e178487e40359af230445eb846102f60a1c8fe402981fe2f640258bc08017113c0018cf51b1636a42d6800797d200fc0268d5305621bac35986e30d6a1ba466981a1000e126c6da848907ea120c610805500520a82003cbe9009a354c06e84208007000c227818304ae1ac434886950c3e02f402d866d07721cda001c0070002060c1b1837500060e5434c86b10365000e0c182570006001c0438183006a054c029800b11aa0d8c05a9125006621e205acd7909fa360a005c14f02a6013437586950d22186c1b18dff001634fc6bc8d83197a324406e817d0b19002e35986b10d6a1adc0db88790f5e10ac24680e5050e04545fb800a80a7053c0a980870dd61ac435a8bbd17aa2f8c0db8dff177212340be800a806b000c0038035020a021c0268cff1a122f1462c8d05110e1c7c867805311aa13f468984531a1a14843aa8d150f56346a029c6950d22) (ReplayFast.packedGroup 6 0x1a6400a838f0006134c00384ab0016013434886e30c220ebc0dc83e506aa00440008bd4802b001c00184d3009a1b8c37480fb0d0d002e00184d7009a1b8c374802900160b44343400b80162ee40268bcd000e1a4434c86e31d3e06ec0dc81b517aa2ef41f28011069e092c12b8285002a2f02014c00309a6001c3758697068100561c08bc88017002c000c00309a6001c25580010afa013434c86e30c22166c10d83af020606e42a583e5002235f46348cbd1922146c4828d83187605640d640118d62010a005c00309a6135c00384ab0dd61a4434c8683031e06e42024001809a00045e68007096a000c33b86eb0dc61ba434384d309ae00543418bb517aa00a45e2826505761dec3b18bbd036a223c0aa800b1791000600384b5000619dc02686eb09ae134c2278683000235e46a18d9901ba021c90d8727220216b43b18cc080030054026800118c21bac00384b50006135c26986831a7e0104038871f21da436c0148cff17a60044030400180821bac00384b50006135c269868301ba2bf4393801508a60004014c003009a1ba437180f70d0d000688080410006134c00386770d221a6435883550052346468282b10ec60b5462f8caf07860a1c00040298082000c33b81cb01ba00a463e91d11b1500a60018747035600a2000c69b008e000488f4029850e000c264804d0d661ad435b823f04c1005600381b90006134c308400b977e2eca003c035005201740018677009a1b8c37484d7000e114c22a86870016353c6ca8da51b8601041f58c050e421c9c88087470356005463c815902b6312466780ef015e0ecc195851f03e20bdc12981fd1a2900560268d4f0076361c3b18151199d002e229867702a605640ad800b01ba00f444387250e4e1d1c0d5801518e231046628175192d005644387272202454406e805d094202b42908c5918a6068c3b18bf318d2005462e403d808a36a2005c04d1a8a148463040078006002c26986b10dc600f426480350052013437586930dd2115c1ba8363017a01449a493ab1a9e36946e18d871b620374158911f0936514400383f91a2a06ac370405180061a5c34884c90d2a1a641378064807b002c106800b0006135c01a804d0dc61ba401e86871b52370c01d80458a4231f201ec00b0006130c26b804d0dc61ba404386870f5e22ec01e8c771b7614846d1403d8016115c00184c90dd61acc35a807309a61ac435b811302be154c9e88194801700d40148003089e002c01e8c6d1b2a14646c9403d807a03fc6de403d809a021c4e0819b008a00f46a7404589921bac34b856108da010402686e90dc61a1c602871f21da011463b8dbb1b5e327c24e8739075a0cac0508d12808b1ad426984c90dd61acc35886b7016e041c089840d0bba0d8c05e8abf026a476a01ecc610a323532005c003009a1ba43718687089e135c01a80290cee00ec0058d4f1b2a361c602872722021d8c0a78cce80770cf484887ae8017000c33b8029006a135c269804d0dd21b8c343800b0076053c65e403b800619dc014803509ae134c02686e90dc61a1c005803b006a00f40a78cd2807b00a4001804d006a00f40a78cb4807b01040d780dd056230142108727093a1d1c0d5814f0e1e332201dc44f029e3302005c44f009a036c0058d991a86021c3d7921b1af24fbc393400b809a002c6a68dbd010e30143d7872727de360a005c04d0dd61b8c35a86e90d6e16a41ac860b023e0b9439281110e7e002c0a58c35078a0a8461d80870f5d00d601480030cee013437186e9006a34ec6b6803b1972135c01e8045089e357c3438d7106b2021c39387af22021d8c6ad40459ad235b428b8d60807b135c0268d3b00ba19dc37186e908a61a1c6b88d61010e12843d783351ab500ee001803502a235a46b686eb0dc61ba426984c90292183c28b8d61089e357c27e92eb092500d66b68c650a3214846b484531ac100a65f28029176a00d428c8be2806b2f940148bb508a614845ed402997a22f9437586e30d6a054c0a7814b17c62ef42df8bb30b52047c28b84fd17b6113c5ec400b8346172a003c74903e5000e02686b30d621ad40018007008a002c0148bcd17c601ac130803524ca2fb433c8385175500d6001804d000e002c0148bcd00d61acc3588001175619e45f58bec80530114003800b08ae000c014804d006a353466d8d430bc601c4393874704c200ec0268cdb0bc612a435986b10d6a1ba438783c7016e352401084c709aa105c603803d054a02a201dc5f9007500d6001804d04c2000c005802901ba001c57e87270e8e011401a85f924ca062433c8cf71b36178c01dc0010c5d00d601a8003001600a400386b30d621adc00488d5000200ec33c82b317561fec10b80508077001c00186b10d66235435b8009006a002c01d80518d9e339201fc6250be500ee00386b10d66235435b8009006a01140058457007600fc0758d9a807f13f48cd403d809a014a01dc003009a002c01480dd15fa1c7c3b781f500a62fac69b40358006002c01480dd000e2bf439387472202011422b8cef1b26178c01a803b007a19e40758dbe807b1acc3588bab034e022c3708d2c807717e4932862d0cf236fa005c04500164c7c6d7804500162f8c0268d4d000633bc01f8c030e3e433c2278da3000e0fc44508d890bf22fac6df400b800e113c043804d0016))) (q (ReplayFast.packedGroup 6 0x443640ad80021832054c001040d029e0009408814300049db409780023342049c001207d022e00092f280f70004893407180020ffa035c0010ddd014e1dd80c9037a1f4c2bf8f8e804f009c29e911d0d3e1b541bd8027898e2c7c013929f0006014c21485770a7e2bdc097850b020a1374035864b0c9e02f403d807101160c6c1d485df23b5022e18e83a905da13aa03dca83138a2c4c22e8a2280d7131c2148b1f15ee04b403580bb08b215dc29f850b09ba4a7c00184cf0aa901c6172897721f2291a035c577085250ac18084110a7e142c26e84c7004e4a7c02984cf099202f400186170b8a1a3c2ab80b90dee0dfc0a24027898e02f494f93ab0a7e2bdc0968027256a1fca032cb3b05c9014e2bb842900a650ac1b1853f275e212c57b812d023a1dfc285802709964b2c411824b0d524af414d890704b9014e94f808f098e08dc325864700a208dc0478af7020a0014327864700a60186962800280a713c42c84051a7562462026c56d0005011643c8346807746bc1448382805b0dd42c140158fc606e429d837502c1001e7ed83451fd1000e0038955000600b45969353000e212400186571665000e002800300760054517403b800a000c01d93f914e500ee00380e1000e000c00287e9254a080a001c03b000e2fec003800310922b1a001c0031582001c0228ac5048a4e0455a4045800649645604003800e0dec001854718ea1fa4396857d158e4014562403d8b7a0c8a01dd2a5005a001c424800d171500b63fb800680530e6c2b3401597f6001e05e8015172600ec01485e3042200b401e8b990c920b6c1558085000e12045ab4029802a2e4c0038b57000600a400a9119172500f69f4803b002a2e4c002803d166a29d40068ac900830844419803e807b00ec1088099005900ee00a8b930b8a001453a800716ae000c18d91f70bd204145b884070a7e375a016c00514ea001c5ab80151726000c50b8217062a1a2c2f48029880e10349d78b70802b001400a802900ee2e641fe8b35002a00a403b8b9914ea00b40068ac8805b00540148d5100f500a600a8029029a2e62014c0151f92016c58283fd098a2cd200ac003142e00545cc8029160a00142728a74805300a400a87e1173100a600183950052011c4a78002805300545cc8657142e4dfc59a40158002000c3229409142e000c582802900b605cc10891111592458488b8a74800f000c01d8b05000e2e4c0669297142e0a3402d400780762c14001803d1592001c59a8015142e0894016400780762c1401e8ac9000e2e6400180412222285a020c2dd028500f600080071732191c001857b007a1c0c3778041142e028c16e90d680830004001857b007a001c5cc87030c8e1bbc01d8b0504e2434453a840b06ae348201ec03b160a2cd41cd8003002a285c291802c802b00ec00a8b048077000c0038b99122e273c008c4bf03be1eb2003c917000600445c980cd0c9610e401d8425000e204489f4007942e2c14003918f0422073201dc657000600445c980cd142e00ec2e086ab0ba64db43c88b04807700449518b928023001453a8011142e11349d08011139e000a008c011000a29d401f80030146193c01d82a705f60b0416b825b04222cd48b0878107922c149c48ac8807709a49ea401180060804008402d800a29d2003c93100b5000e05e8007005a00ec01e8ac917320034001403d800e02f400189b7007600b42878b05060a2e643f08d51072a43a402d40078fee001a01dc005000e02f43fb8a74805b134c00340038006001c05e87f71669001e0038849005900d61618412805b000c01680bd166900b601680bd171900b605e89b72756127a003c007005a00d45818003166649544da4035a76200b600282e50006001c2478b2d0a1e26ca003c02d000e2e2c0018b2d000a0034172402d805a001c01a8003000a00ec97b8a4a8077000c17692f71666497c1cf824524b22cc2003c02d000e000c54f8ac1158e4d0483389e1072a0e4413493cf158a3f249ea8ac2806b000c0168007017a2b2459a92f7171900b60038981000a25bc0018997001a26d2003c305071e4e3c003400b860a23048334007846e2fec5cc40038016001c11b8002801745e4001400780160694003400b800e000c0028a75136e002c5828b8d27622e64324870306be091c1ca929d16e2166c9d587951ade09a454581ea8017001c00183b1000a29d44db860517320c141c682690db6195c847833b1726044405c864d0baa2dc2003c003000e2e64302800b00b600a650b828d1609005600290d114e9002e0038b99142e000c9888b05000a29d400590d11725002e21a8b04800f285c33b800514ea000c0038b931aba016c4988d511609001e10b8adf22c2016c64a8b048007001400180bd14ea2b240058b932352000c05e80070cae069405c4011800a29d41b58a168017000c05e801116ae002c50b800514ea2b2417689b7089a01641818b70802302f4001800b142e26dc0028a7506ea2b241768d81080e00445b8853f0f160c4c27f401182220c64108937b005a4a42005c3750461001e0018007017a2e62003c0bd0016001c0018b9305f2000c918400b800e000c05e8b9900062b244db800b16e204441768df90631002e48b83d4800f001400180bd14e9000e4a1854706e248fc00282e513662b0493b811e8003) (q (ReplayFast.packedGroup 6 0x72c1e5815e803700142648077004a1714040826909a60be400d83950c7e190c329830909ae01b41028003033a117c0e583ca80370ad403b80250b8a09ec13484d3072a07cc0dd801b000642e40e641f3810227020f5c26928ea0c220c8c23b00ed038e2be8c1f099d02fe05f80250992171429f819101c506d60e58bc302b5038e26781b50006139c0b891db01c605a201ec027007902b68c2848e807b02b405f8025007a07ac0b081f1806a05a20f5c2270006133c0b8403d807a057c0b990ff044e000a056c03d015a06640f582e503df49e40a641eb807a02b40cc81eb02b649e408e41eb817e009401e8649015a06642bc82bd091e073c9a981710312000c2768ae714ad06660af814f02e605d42c2919b020a0662056c305015a000c26780e389ce40ac812815a817f02fc1db404f8c9a14ec02783790692038a0f4c57d0b1e016a0efd297004907767e4846a83b70c1444e40bd817a522a012c0bd0049051605e8144826f02f409b41d1817a1252093c0bd024d01e605e8078839f02f499b41cd817a0d9a092c0bd0249072e05e8626837b02f431441b9817a11ea0dbc0bd075106d605e92b6836702f426841af817a10720d6c0bd09c5043605e810c835702f499241a9817a0da20d3c0bd169d068605e839c833f02f4934419d817a07720abc0bd02ad066e05e8296823302f408c418f817a25120c6c0bd0f11062e05e8766831302f49584187817a20fa0c1c0bd107105fe05e880e82fb02f44a94179817a25320bbc0bd117d05d605e8aec82e702f459e416f817a2d220b5c0bd16a505a605e8ab282cb02f45034161817a297a0afc0bd1641057605e8b6a82b702f45af4159817a269a0aac0bd137d054e05e89c882a302f44b3414f817a294a0a6c0bd148d052e05e8a38829302f45354143817a2afa0a0c0bd142104ee05e8a28826b02f450e4131817a27ea097c0bd102904b605e8ba4824702f4568411d817a2bc208dc0bd13e1045e05e8b18822b02f454c4113817a2bea081c0bd112503fe05e888c81f302f44f540f7817a267a07ac0bd132503be05e89da81db02f44bb40eb817a262a033c0bd136100b637a8395005900e605e800505c6037c16b80e10072009410b806702320dd407587ff24ae0492075c54500cd038605e8657145100e605e82e3023200e43c485cf000a153406f4067817a0b8c08c800501be1e2403385cf0a9a00e605e82e30f12001406f82d705c20414088812503c20384119803881c3463c9bd86ed0c9604c2033c0bd000a0b5c17180df02321e24033810502220494197837506b60072033c0bd004a0b5c8e38123024e085c1ba835b06320bb403340df8cae1642062d43b00050296276800280f70d44052404586ba01ea00ec1e106ea057401c816f003a011205fd403024102de2838002807b00f430940ad89da06a204ac2db281d01fe2af800280f70ec42c1405b9916000a028c2b304a100f636e8294804b014402d80ad007a2c4c07b8ad70f3202b402d8b43004a16ea02dc9c501c2016c5bf8111007a03b202dc9c5007a2c4c02d8d310005016e4e2805b1446014429d8d351eea101c24180ee80b7014405681a51685014601e8b13173e4ec45d5858501c202b45a1805115ae484c8b0825f00b5014601e8865162500f603d80ad168600f44e28095008d00f605f800309ce16ec028803d05d6155430186f280a3001454180bf0b76000c5bf84e7205649d45b284c7016d00f605f800309ce16ec0568b43007a0144815936b16c900f6382857103da1f8c29d803c80f7001403f86db015a2d0c00185bb09ce01ec5cf80c500a24dac05b91851556343a062c0030b76088203dc0ad168601ec78340ad81ea02b42dd86f6817f001403fc07f138a2a0c06280bf16fe044414c40bf8a7e15ac2768a830db2342c1a48105023a24fc05f40c5815a2d0c38281ed07a602b417a8b42815b01fc4e280c5015a06fc0028a8301be03ac5bf928324ae437c8e3840704222b5c295836310660f9c0c340ef9b022d92075c0051506031406f893f09da15a429d834921be2b5c1b1831b04222e9c13b40bfa1be0c5c56b82eb017e35fc02d40ad81c202b406280df21be2b5c072c2790795037e03f80e4818b0f0c03f8b9f01f22f0a056cb1300fe2714002850f150501fe0128b4300fe02b458980c5072a03ba062c6f70afa196c22c924b04d200142b7820524c102b60128b4307361bdc2ca8593004a2d0c1cd85a702f624e41e583c90dea037c159843280ff00945a18b9f01ea4612012c005015a0314023802501d62b5c1af81e116262a0c1778b9f1446410c1ca83df00fe42dc2c28faa81d70314056804716262a0c177910f144503160568a23078603dc56b800515060bb48878095162502b605680fb01d62e7a056c7030189025638281e90aea05dc49f809501f615d4056948d0ca103ee38281e9093103de5a18373168600145118a8322de0a2c58940f587860e543ed80ef8742452456b40eda3362c4a075d3b1175503964e2810502223b8c5bf40c58c920312070c0051505037606e8bfb046e2eaa06ec3db17f608dc5c240d98f360c1436d827f1b1901ee327857300f5035660a86ed055501f603e919a8003000409d40c7800205e2062c001023502fe00085128177000414f40b980022dba05ac001232d02ce0008876815f) (ReplayFast.packedGroup 6 0x94206806c80630604077401582120054016c821007200b200ac7e3020a50c400a8606805f195c0ae400f801e0914017400f886210bc0188025089e00bc0308027010e101c002809504ee0f04126861d05ea003c819803c812b2ff40304031805e01842278005000215c404382770782030401892ed011f0674861406180c2023c0968095004e43fc0ae4095804e0184044408f80c24b140138089a076016a03cc0d300fd0186217802700c200bc218844f0182001401284d3080e01e4069931f011d01e62e285e9274601b2030c43108aa00bc04382db00c20984126832501aa035a030c431085e009422a8087043e0c9460a80d705b607aca2c403d9a3a058401bc0ef1b0203b2017c02f08d606a4043840700f210c4217841f004a00fc09684c309ae0014172809505b60be40b9803d182a055407380890a1e048c01b8061091d00f6002803c812b00141728aeb026902166c0813480f301e40178407085e021423580250b8600fc0028095034e17a204ac005004a170c04a814f26ea04c204ac0250b8637e42f44085800a00bc217802500f211ac2e1803f0352101c0428c15012a05fc32485e904220aaa04ac2c105b60b5c0d94089843e0984151824b0dc1021601e8c2d02dd01e6017846b0352113c2038247000a1154218842f004a00fc2e18079011212042f480850422025401e817f831a4d4a04ac3c302fe0b6c04a83f682ff063c5e140898786009c5b38585007a072c2d74079804a170c013808700f20c941e180250b8617a411581b680f30f0c01285e900da120403c821702a205fc0fd9067011216bc1e783a5074616241284247848e001412442478742091a124c02f08aa10bc64080e7804a458c2be80350099023e1a0807e805f06a4017808f004e1154114894306f611fc67c80e70f9d091e96380a483570294069850c8353134c21781ab0fee009401f824702de001401280350351091e19582f4835710bc0d58a7f085e115421881ab0ae2113c04380d720e611ac115c24b06c6098c20c8265043e003a0d5c4d30fee009401f8504830b05841b581648303037c0d5404d800203bc02685911d1e0004077804d0b220b240c08079052609a41ca839b074205346b3814a809b134c0264181800203bc0c0859101be4dfa0c0c4cd009b03b417281c7045605340c08249030a04141298509009a160468789910aae14ac17f8148809b0b94026859f00fe091c2d8425385ca03b4000934101dd092607682e5000203bc6218160830308ac0a680ed05ca071c00080ef0492094c02d804d0292088400184dd0d5a091c2cf85010b2206041e68d7b18fd094e17284b901d9092607682e5038e092402d810785ca041c93f424982c243fc1724247814a041a118c54b09ed089e2a584728007158400142218ac6000a109c5650005081e23380028393165c00141c38b32000a0c1c4f3000504de27a8002820315bc00140d38ad6000a04bc569000501a6424813680c31e6c109400180c2164404b80610b22053432480d300060004030859105f201a43338665029e0e6c143818305ca494c1e481c903860942069c061044e1642034c0610b220be40a78097283e0532030c67701be0184034814b21d6081c0a640698cee037c3f0867f058201a4012867701be423c0308221040e053413a8161215e116c134828703060eac1cd82470202053c3728a0301a608c46634247872a0e6c1b2814e844319dc06f84c7044108c607d8221a6a60b92103c67701be081c2b584ed26a60b9429b8c990692107c84587f2840f01a401285c50292137c0c3c68f01170bac1024069811616447e480688117025c1034069840e022c2358161030e47c4001822d0c9a4bd49e7845904d2103c0348282840f088436c814d0462134c2b48377040e1642118c231047f052411dd38105c908c611882e504760be49d8859084770b940a69279029d08de3268121071508c6110808b05f908ae172925501d90886001814d0442089e17c84d3029e3d5c17242218b224ec4172814d034a081e0a784c503b9022e10380df0442022c9618002844b35fc235408b874e053c2c8864d030e4fe40a586f50de60e6c2be814d04563544235808b16290886103820d8b224ec41724207819a03b417c84d3012e053c1729255029906ae0a69111029606ac1068206843b423c148854f004a08446e6846a841b06ac6ae81cc840f037c2a7846a82db073c065c1890de5025e03b80250b8a032c1348097000642e42648160812f0be404b8077004a032c134908f01da053c324800105ca071c0b640cb80360e4204bc01b040e032c00182f9029e1b6c324809705ca0834935814a841b006c8a44207803601dc01285c508b2175c20183fb25ea0e3c23586a112b618620dec1bd017a0b92102d39f2475080e0b0815b02b2057c0e5843a827b0e8409e83ca840300140b0408b89e6022a0fec2bd01e907ee0a881c7026107de0fd81fd03ee3c120fec5fd068907ee2428f050a32400a0fbc4690a3217fc80041f3a0920ef20e6d08f0049067617782ed02290206970816880db058410b81648037006c2698395000a038c37b401b8036192497282f9072a134c2648005042201dc036801b033a492c1c981bb060a0efa036c02500da47dc040419d89a60e5426786f680370b6c00d4081823e0e7c833806680db)))) (q (q (ReplayFast.packedGroup 6 0x1b9443040bb80ea002a05ad16100d60c6a057d08f0cf619fc13a85e306a61202055c0a501a614fc285841f0005004e0ec8ca325e24154012840726f6004c235409b817a0c62045c1c701e901d664a917905f235ac0c6826900ea0732040c505021a4ae2001c2132686000a03bc0990035013e9a98154803700140278025001601dc04080010116006c04d91490155026e008809b2702019a04dc0010b0a026c24f8342813746d41b6839e8117002c03b8081000a02fa040c097017501de005801b009e009490091490722000413484c90101002e005865700ee013c01285c5215e1bcc22c857d040a022c35692df00f101de03b8005015d01de005804f004a171418282048017013c012801102a605bc03b80050002026c0cf81d90016452c09684c70335026e013815d016a14dc2b891f1013502d60b78011031e039203bc04f004a05bc28280350a11013e06a804f00ee35440ee4077861e01dc057c0dd01f9013e1878077061e013c18280d90449013e06e800100221b6c07e80af01a602943fa8707016a1f841ca93c1009d03f60ec80e7873e4fe40a140dd8022000406e811121be0c5c045850481bb033c0a940d781d6050c06b84c902d1035e07c8971021d034619d8269271e359a067c0eb001a03da045c68b01150336134833a814f001405340c7820a335a05cd0d1004902d60b785db0ae213e40be80b501ba14141d0804f259a029205ac15302de143c08b40b38afa1bcc26980de810b02140ad40b181ea044c913848e80d703d40888112808f15d42bc806b0dda011c058848f02ae16aa058c57500d602c437b839b02e614b42d540b18af201ac37680470226425c1cf40a9810e19ec0be406b8b1e0402023c06b0db6004402380b9011a02a4057c0af258a49cc28240afa58a05ba054c1db00d5007e008801f008d029e59d85908147052c1d0814e813f027c2df401f8126007a004c59108d60024107401f8aea0044051806b0ca2007c356800304264d0c0108d172139007e2ba936d003e345c0ca81d71051028e8f88201012a0044012836123e2085c051875302d5028e0088bfc814300140a7409f8b7a1ea204ac0950022020c26992c50275025604a809da7fe11aa04dc0a500b6084c41881c9277102560088093010600140778575025e02542e782090a2a4fac0a081050a9902560358093010600442698650812700444e7408d8022029a035c01100d61aa4355869d012501ae041810100d6084c356838f0726004489d83950d3e028410580a280d7020c04686db017204040358011012a000c9ee85b7032a035c916905d0cf90256041808d00221ab40c1839326da16e4237408d8db602e405081010022033c0e4800301621ab425784b3071e4ea49b683950152028a041c011008d02062e28c3108be0202038c02f02be46ac0b4401180221b6c05a8083004a0234038839104d2171404a809c80e3004403888190022025400881e3002215d40c981050135027631f90b9005d026e04684e7010600942e2809b05d61a3a04dc083004a171400886db016a0e4c13480050002026c31f914b0231026e9ea819a80e30e5404686db002202d407d87b70aea020c34f86ad072609ec04e80c3019e50b40eb93c5015e154481081330136185406380a300e204aa04ec6ad072a1b6c00880b501f64ea404f809d0147063437a409f811a1ab400880fb0f6e0e4c13d85750146027c30a81e32041028e2ba8197026603f4118409b8802089a046c0110aea427400880fb0f6e15d404f809b011a07240e180d0811b031400181830c29004604680e70c9e028c05980110e0e0f7419680cc81cf020c01285c5011a0404073801b071e1ab4109845926c9039e0468109072a039c83780b081cf023422c92eb252a4bd423580e70d3e1aa430c4109811a04041c786ad0426039c22c92f508d502360468083004a042417c801b24024524000812908be07c40af41298b8a4d92084c08d258a04b40ae845f010600942e2936725bd039e080821300064bac94a84b11346086a06ac005000103362bd80a303aa1eb425e85ad01a2081c058408d816600443d681e10e0d020e36d80cd032203543db8083011a08dc7e4846b031a17249d685cd01cd02367e48083032203543db80cd08d6063404685c90c7e09a421380e782d61bd42708395234e1a3a06dc2691f9211ac0c6854e81af0e440dd8a3a8107064406a87b70db6040404187f50e0e070c0e485b7032a026c06840d58db603ec06a810101061fd4a0880d70962084c3568183026e0e3c11c861507b20f5c04f83f281af020c07d8101097a5044068843710760ebc0ea86ad0d560c3418583910aa20a74109884704810356a1e819101f6033420393a302ba4ec40ad4083820202c4062800301061aa420080d68183423c012863f0b9211ac32084590b82040406082130d5a060c09b8f5901aa035e326861504720b2c2fa40d58d5a3d6434f804720a607240f385a481831144058c101044102be1c9876d0f59004605787030f6e0042055c173006a048a04ac1e30f5901860948cd680bb0d743368fed0786176c23585c90162390c02e81e101563ac431f879f0e4e44043a389010cfe0e5a02ec35d1c86017423585c906563d3406d921b0e3e454431f90db0e76182437984a10dea068c15b403d842200148a5840726f6) (q (ReplayFast.packedGroup 6 0x4b0c055401d804e002a00bc00b06ea14ec03d802a802b0b940a588650299004e05280788007034c05280028023161409a400b8016004c0028011008a0bd2008c011047d004e0088005002619dc01880d50023004400b8015005202c200bc00b002e01d400a8011003a047c0aa9277024500b67688076802f00b400a8017026900b600a8011002600b49d88154805b00b401c8211042e009401d9283080e4dec04e403b802a00ec0094039802a004c01c803ba762047a01cc01124ae005406e402d8052005424781130022039200ac00b034a002c0168045061e002c00a802d0636084401480130cee046c0e887c91aba063402e402d85ea002a014c2ef003a0c5c008800b002a02f200ed3b10025005e008830f028206b46944011802e004400e800b01f6123c16b837503c245fc1ef401da90a005c005801105ae0dd40f0836f03c9005e005802d002e0844009800b06ea099c16080390cfd005e00b830f0106004c0058375003a01bc238925908d5005e00b8013004a2b7c235801f001600742f580870e3500760ce8e990039005e0058525004a085c0a093810269004e00983750015004e0098017007600a410880b48027004c005801705f200ec01482110c0a523424580d7072a0bb48c2809a8077002c85a80128053002c0098005196e06fca468106802f004c140800a8027076400993810259004e263815d03b2004c01291f7002e00140d3401782ba0764009802523ee084404c800a8027002c002801301b61e32009c59103b2002c09d801708d6357400985050422444417683190102045c00a8082802f04ec2e4862304d209c408b8d6b22ba1412009c1d900164dec20384df20aa140c00a8ca2801700a400b85090076004c0148017033e466c0058116807700a4009801703b2054c284819f061e4a0c86f91c70076495c20385050a560094108836326f6063433683e71db900ee0148017002604ec0a9933103b1005e009803d0082005c0af8005029e062c01d919b02e900ee009814f0316195c0688d29098e06f200bc0290026010401d801700ce001406f4067811a004c1cd86f90afa012e002804c802f011c32b811106361bd41cd83a301fe497c94182f328c60cec345804b0c7a0fb416280170ea21dd46ce8c7b19521bca02bc2cd038a0f3a023c26d01e900ee0148013001600ec0a8812526fd00ee0028041005200f401d802f00e2058408880d08077010401d802509be17140c3403b800a004c02087c90422131c92b803a808300f40b5802902320104005839f02820b2407386f5043a0e541348d66807b00a401e839f02320104005937f028101060898005073e004c033850f029100f60098657007a010407f80f5000a053492f806b24ae4a0c17982f10676012c204837d0cfe1dcc0fa40418fc2010432b91ab000a004c023804d016600ea023c395002600a4005937f034203e40668d668083195c23b91f126a61bcc0b9857d0a8a025c1378220807b004c13680f7253a0282009c005012601f404a803d008e004c0b083070239004e0578057004a004c32b806923ee010433d40af812601f404a804702920c1c08940578026024c03e8095007a015c136811c80af4fa41368087012a046c1168056812701f404a803d002605dc098815f02ea00140a791610422195c04980578c9a195ca3485f700ae101c37993a30189024e0a7916102f602bc012407d802601f4060807d007a057c009804702ea195c13890290c821bcc22c857d044101f69f68012807b001401e809300fa0002049c03d0026024c06380d90b8a077a06cc03d0026195c3c840c7926211aa049c093005206bc05dc0e10de900f604981132702131c247401380521424014816f03b201a401e8117037202ec0ae919b22c2084406380128177045c1778523070645847ce813a807b02ec04183050126031c6bf831b007a11aa034c17b005201a406c80830b4e03f40bc816f0a0a0bb409e40fd81b2025432b937f0183195c049815f23e21bd49b180c081b3010c01480d90fc205ba06cc0d900d2011c18340d980d200a408b8175001a0452046c005029901a60508029000a16449fc814a8053001406c84d300520b9401d8047011a07ba01dc2e501da071c083402981b2134c07e802900d20bbc8b0810100760502080d16105de415401d812681fb134c0808047011a03f4089410181b2134c0348101023e30240334101a50603769c081548053134c00d802901ba03f69c0848e81bb037406c4029803603640148112818b15f406240d9873e01a426f84d324f605ca034c00500d20364098839f099204340af40d980d200140a7840701b2011c046817501fa458206cc00500d20e7c0c58d290173134c0b94069880e001406c8047011a040408981490052050408980b90c8a01a42fb410182020014269823a82030364023808d000a040432484c90212043620681f90049042615e811c820303649c08047011a040426985f082034e04203821111c60094206821702ca133409a40fd8422085c471802481b3036407e84d3080e4e0400282e502aa04d49989257004a084447140fd80ce3024269811e81b3001400d800101b2044c287806681b3006c002800101b20374072c06b1a51037600280290001036600d80050002192415e80bf89a6123a045c08b091d023636d808d003e) (ReplayFast.packedGroup 6 0x2c0128031000a099c2158bf5000a00c41a6823d03fe0992018c01d005a0094008869d28d6002c3e74029802a032401481f71f1d000e0018052805f000c22340019a8e0002016c779000100ae0018a188053000c3e94025a0e6000200fc6d7000100763968000803715240004019a06e000200bc003073d005600183ba8027000c17440118daa0002005c00311ad00261bd800080072554000c00100160f6c0028001002a0024001803102bd000e00a8009001605dc00084770026048400880028027002400a816f00164a048f8857d00b5002600080130016002405283ee8027002400e80130007002c00088a30ba2000a009c20d002611ac0058009000210bc6f7939b016d004e004800b0bf206342e4863d08b232c4009401189a600540da858f2586005c00d4009803200242c7818d0de50026004800109a6020c00e801100320054005801b02b6080c0ac91ff020a14ac121401ba75a11aa00cc01d0b1e4b0c00bc001001605c49cc802e802347c40b240098002002c085858f0de605149cc8188800300642c784e7000a005400b8009003e00440008025259a042c2aa855707420e940d7814d03a20c6c29480f10051002600280170032163c00e800902e20592004c019004a163c00884e70aae000429480f32026006c1d283a1001200a402684d309dd00a602f82172346347418a804907da0bc40f9813e80374b3400c401780324b3400a801b003247c400b4019801600740554017802200741cd811c801300740088025001200a2008c0150022006c0ba8005029e005c01580f6802f002c030801500160074008801b000a0662008c025002a04c4008801f02ea0014868814e802300140128015003a057c00b8131029e009410b800b0ae2005407b801d02be4c1c1348b3b00161ab405292cd265a004200bc01501ee04c4050801502e64d4c048847d0c724c22008c01501ee34c40ba40018016009c00a8019002e004400f8001061e002c0cc84450015005e008801f001600b400b816d006e15f42c78013014a4c7c64c40378022007c0168017019500b6008801f002a010c05680198022018400540178022007c21f8017091e00649a940178206002c97e85370a21000600b8005000203ba00bc00500220a1c0058bfd002d00661279314802f004400f814d002a053c1cd800b004a15e400c4011800a004400a801b0002005c07b817500570bbc00a800b062e34c408280d3014a1434015852b1a5605ca00bc0110002005c3248015003607f400880010a1e004400b801500360a1c0169353017d00b633b802d074a0e8c37884a3006e07142d780be806f19dc0318251079e134c045402d80c60f241e586f5038207142518050802f0054008801b004a00b40028001006e143c08b8035022a005c0a286f4802f00941ca83a3074a005c127843f1bca43a201bc0150036011c0a9402d802a006c00580f702de05d469893b1014a05cc06a802b976e002a008c01d004a0054005802d002200dc00480f702de057c002814f06d6085c01d87870cf24b0a004c005002a0e54012800902a603b41cd836b019e03d49a8803e801300940048535005500261cd8015072a028c0a69351001100de00a8011005a0e540128131035e04ec0a883a3074a0e8407c800501de4d4400bc06308d600fc2218441002d004601b801509a6004409a81fb0b5d00de00e8025001600dc0ac800501da085c8f8803a806f00740128037007200140204039803a00b400a815f074a0e8c01c84d3039500e601280150016057c1e782c7000a06140b0806d085a4b0c01d40379b02101c21f800b0a7e115a016c02d006e005401c9185017100e6012800b259a1bdc06980a50afa2cec0254037802a002c09881510796419c0df86f7026a15f44f7402d803a00b2014c00b006e4b340144037802a002c74792cd01a6029459d80a0805b009405d87e10057002c0ae91f10053034c05280a680334b348c280a500c9005e38d82150432015c1798422802b002c00a80170ae2029429d850b263e084a00bc00b002a15c438283750a7607b40158351013d00560058027002a005c01c858f02e2011200ac00b002e00e400280150a7e023c0d54017800a005c00080390052006428282ed000a00b400040198016195c0f486f2802f007400b8083005200642038037026a4ec409d4037800a009476a8025042e00dc0364019805200e40058375045214fc22b8cf90952149a00bc0170016173c9c6803d003217bc20380830cae4ec4042804e8033005c0058059044608cc01e85cf00521b9437685ed0cae02a423a801920b2422c6c74059802e37bc005403d802e002c9c68029010604b409d815302ba16146f7821100b100e600e8029001602241ae80170b1e13bc2f580871fd100a60058027002e0b8ca09800b007200f400290b505c600a4071802500ba0b940ad8155042e016604880590de5017638186f7072a3d441f2405990b24c1a014d0b5000a00f40128039008a005410b8029022a247c0754029807244440e78028808b056c0b48865023901060b0806d1a3900f60059399002d00ee06980a514ad00e617c801100530c9c37b401788d6005c01482f9007200ec014800b19da1e5c1ea403b800a005c014846b004a002c33086f3090e038c0e74039a7e204d2018c059001500a600e818d0016))) (q (ReplayFast.packedGroup 3 0x4bb428582292076113c3d8800f000d000e008869f00321b9c012801f003a00b4074800b0006005425d83af00fe1c3c2418456802b08a481d88cf00fd002e17380270056149a001c025005a007400f800b000a000c387844f0952449429380330042136409c822e8007007c2778025005a0074018801508ae000c114807317d6051c117802924460152001c025005a007400f800b002a115c27780e9000a12ec248866d000606c40e981630052521c2a94003805a007400c86e50cda008c001825519c5000e00f84ef004a0074132800321220b6200ac02500221a840058015003a0e34370928a802b00bc00a400b805a) (q (ReplayFast.packedGroup 2 0x13e400c86e7004a0004001802d000a33e40b382350452002c24881950aa5002e01680010452030c00384f9004a000c00e800502ce44943e78a910f5a004a003c025000200c400e802d000a001c08f800b002e2aec2f2800d1701002e00b9259157a29a401a8b7c800f004434f80190dce0094000802d004e) (ReplayFast.packedGroup 0 0x4801b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40275 : (runProg 6 (evenMask 217) (s40275,get4 s40275 0) p40275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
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
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h53 h54 h58 h61 h63 h64 h76 h77 h84 h87 h94 h100 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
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
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s40275 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4225,(R Z7828 u116 116),(R u1 Z3 1)⟩,⟨(R u65 Z843 65),Z5262,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z6048,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,(R (R Z6766 u68 68) u77 77),Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4396,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1073 u87 87) u117 117),Z5405,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6232,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z6923 u77 77),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z428 65),Z4624,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z5561,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6408,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3304 126),Z7261,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z657,Z4958,Z657,Z657⟩,⟨Z1461,Z5780,Z1461,Z1461⟩,⟨(R u63 Z2404 63),Z6580,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3609,(R Z7594 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4272,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z892 84),Z5300,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1741 100),(R Z6094 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2664 u116 116),(R Z6811 u68 68),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z291,Z4440,Z291,Z291⟩,⟨Z1118,Z5436,Z1118,Z1118⟩,⟨(R u7 Z1995 7),(R Z6282 u77 77),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z6981,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z473,Z4654,Z473,Z473⟩,⟨(R Z1336 u94 94),Z5606,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u43 Z2207 43),(R Z6456 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3352,(R Z7337 u77 77),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),Z5005,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 Z1560 63),Z5844,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2451 u127 127),Z6632,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3756,Z7637,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4315,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),Z5333,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u43 Z1779 43),Z6142,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R (R (R (R u53 Z2743 53) u54 54) u61 61) u181 181),(R (R (R Z6846 u28 28) u68 68) u116 116),(R (R (R (R u53 Z2743 53) u54 54) u61 61) u181 181),(R (R (R (R u53 Z2743 53) u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z319 71),Z4514,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,Z5481,Z1182,Z1182⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6318,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z3071,(R Z7056 u77 77),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z520 76),Z4698,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1381,Z5640,Z1381,Z1381⟩,⟨(R u76 Z2284 76),Z6500,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3413,Z7408,Z3413,Z3413⟩⟩,⟨⟨Z761,Z5042,Z761,Z761⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5974 u68 68),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2507,Z6700,Z2507,Z2507⟩,⟨Z4060,(R Z7703 u116 116),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4348,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5374,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨(R u53 Z1885 53),Z6190,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u63 (R u53 Z2836 53) 63),Z6887,(R u63 (R u53 Z2836 53) 63),(R u63 (R u53 Z2836 53) 63)⟩⟩,⟨⟨(R u71 Z362 71),Z4561,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1225 84),Z5511,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2089 57),Z6366,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),Z7171,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z595 76),Z4931,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1427,Z5738,Z1427,Z1427⟩,⟨(R Z2344 u77 77),(R Z6542 u28 28),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3491,(R Z7530 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u76 Z796 76),Z5214,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1654 u94 94),(R Z6008 u68 68),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2570,(R Z6722 u68 68),Z2570,Z2570⟩,⟨Z4103,(R Z7758 u28 28),Z4103,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4233,(R Z7842 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),Z5270,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1717,Z6060,Z1717,Z1717⟩,⟨(R (R Z2639 u59 59) u179 179),(R (R Z6772 u68 68) u77 77),(R (R Z2639 u59 59) u179 179),(R (R Z2639 u59 59) u179 179)⟩⟩,⟨⟨Z262,Z4411,Z262,Z262⟩,⟨Z1077,Z5415,Z1077,Z1077⟩,⟨Z1957,(R Z6244 u77 77),Z1957,Z1957⟩,⟨(R u57 Z2945 57),Z6934,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z447,Z4631,Z447,Z447⟩,⟨(R u121 Z1277 121),Z5567,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2180,Z6418,Z2180,Z2180⟩,⟨Z3317,Z7287,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4963,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5818,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2409 63),Z6592,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3633,Z7604,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4286,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z901 84),Z5310,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1749 100),(R Z6108 u77 77),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2671,(R Z6818 u68 68),Z2671,Z2671⟩⟩,⟨⟨Z296,Z4446,Z296,Z296⟩,⟨(R Z1127 u94 94),Z5454,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6292 u77 77),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2961 121),Z6991,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4664,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1340 u94 94),Z5614,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R u43 Z2215 43) u59 59) u171 171),Z6468,(R (R (R u43 Z2215 43) u59 59) u171 171),(R (R (R u43 Z2215 43) u59 59) u171 171)⟩,⟨Z3359,(R (R Z7353 u28 28) u77 77),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),Z5014,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1566 63),Z5855,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2461,(R Z6646 u116 116),Z2461,Z2461⟩,⟨Z3800,(R Z7645 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4328,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,Z5342,Z943,Z943⟩,⟨(R u100 Z1794 100),Z6158,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 Z2813 126),(R Z6852 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4527,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1197,Z5486,Z1197,Z1197⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6326,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7067 u77 77),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z573 76),Z4703,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1387,Z5650,Z1387,Z1387⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6510,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3428,(R Z7447 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z778,Z5054,Z778,Z778⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5982 u68 68),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6708,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z4068,(R Z7734 u28 28),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4352,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,Z5379,Z1023,Z1023⟩,⟨Z1902,Z6198,Z1902,Z1902⟩,⟨Z2857,(R Z6891 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4567,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1232 u87 87),Z5516,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z6376,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u126 Z3204 126),Z7199,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z605,Z4937,Z605,Z605⟩,⟨(R u84 Z1431 84),Z5745,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2377 126),(R Z6554 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3503,Z7535,Z3503,Z3503⟩⟩,⟨⟨Z800,Z5219,Z800,Z800⟩,⟨Z1659,(R (R Z6022 u68 68) u116 116),Z1659,Z1659⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z6748 u68 68) u77 77),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4112,(R (R Z7766 u28 28) u116 116),Z4112,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4246,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,Z5275,Z864,Z864⟩,⟨Z1731,Z6070,Z1731,Z1731⟩,⟨Z2656,(R (R Z6783 u28 28) u68 68),Z2656,Z2656⟩⟩,⟨⟨Z267,Z4415,Z267,Z267⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5424,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1963 104),(R Z6258 u77 77),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2949 121),Z6950,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z459,Z4641,Z459,Z459⟩,⟨Z1296,Z5574,Z1296,Z1296⟩,⟨Z2187,Z6428,Z2187,Z2187⟩,⟨Z3321,(R (R Z7297 u28 28) u77 77),Z3321,Z3321⟩⟩,⟨⟨(R (R Z699 u77 77) u94 94),Z4973,(R (R Z699 u77 77) u94 94),(R (R Z699 u77 77) u94 94)⟩,⟨(R (R Z1497 u77 77) u94 94),Z5825,(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨(R u63 Z2415 63),Z6602,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3649,(R Z7621 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4295,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z905 84),Z5320,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1753 100),Z6120,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6823 u68 68),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z305 7),Z4451,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),Z5461,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),Z6300,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7000 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z483,Z4675,Z483,Z483⟩,⟨Z1355,Z5627,Z1355,Z1355⟩,⟨(R u43 Z2248 43),Z6484,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3376,(R Z7363 u77 77),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z736 71),Z5019,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1580,(R Z5956 u68 68),Z1580,Z1580⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6662,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3868,Z7653,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4332,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,Z5347,Z958,Z958⟩,⟨(R u100 Z1846 100),(R Z6172 u77 77),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2821 u117 117),(R Z6866 u68 68),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4536,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1205 u20 20),Z5492,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u104 Z2072 104),Z6340,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z3119 u116 116),Z7081,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u76 Z579 76),Z4723,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1391,Z5714,Z1391,Z1391⟩,⟨Z2310,Z6524,Z2310,Z2310⟩,⟨Z3446,Z7483,Z3446,Z3446⟩⟩,⟨⟨(R Z783 u12 12),Z5198,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1637,(R (R Z5990 u28 28) u68 68),Z1637,Z1637⟩,⟨(R u121 Z2541 121),(R Z6714 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4083,(R Z7740 u28 28),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4364,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u53 Z1032 53),Z5392,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1921 u117 117),Z6206,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6895,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4572,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),Z5540,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2119 121),Z6390,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 Z3231 63),Z7247,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z618,Z4945,Z618,Z618⟩,⟨(R u84 Z1435 84),Z5766,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2386 126),(R (R Z6562 u28 28) u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3519,(R Z7568 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z811,Z5233,Z811,Z811⟩,⟨(R u1 Z1672 1),Z6030,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2608 u116 116),(R (R Z6754 u28 28) u68 68),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4192,Z7778,Z4192,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4256,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z884,Z5292,Z884,Z884⟩,⟨(R Z1736 u36 36),Z6080,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2660 u116 116),(R Z6797 u68 68),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z271,Z4431,Z271,Z271⟩,⟨Z1103,Z5429,Z1103,Z1103⟩,⟨Z1977,(R Z6268 u77 77),Z1977,Z1977⟩,⟨(R u121 Z2953 121),(R Z6972 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4649,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5584,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u43 Z2196 43),(R Z6442 u116 116),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3325,(R (R Z7322 u28 28) u77 77),Z3325,Z3325⟩⟩,⟨⟨(R Z704 u94 94),Z4984,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1555,Z5835,Z1555,Z1555⟩,⟨Z2431,(R Z6622 u116 116),Z2431,Z2431⟩,⟨Z3666,(R Z7630 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z35,Z4305,Z35,Z35⟩,⟨Z909,Z5325,Z909,Z909⟩,⟨Z1757,(R Z6132 u28 28),Z1757,Z1757⟩,⟨(R u53 Z2735 53),(R (R Z6839 u28 28) u68 68),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u7 Z315 7),Z4460,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),Z5467,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R Z6310 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),Z7006,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z491,Z4685,Z491,Z491⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z5633,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨Z2280,Z6492,Z2280,Z2280⟩,⟨Z3385,(R Z7382 u77 77),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z749 71),Z5036,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1600 u87 87),(R (R Z5966 u68 68) u77 77),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u104 Z2495 104),Z6672,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3967,Z7659,Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4344,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u84 Z1001 84),Z5367,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1871,Z6182,Z1871,Z1871⟩,⟨(R u53 Z2828 53),(R Z6882 u68 68),(R u53 Z2828 53),(R u53 Z2828 53)⟩⟩,⟨⟨(R u7 Z337 7),Z4547,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1220 84),Z5500,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u104 Z2076 104),Z6356,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7127,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z588 76),Z4924,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u84 Z1422 84),Z5732,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6532,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3471,Z7513,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z790 76),Z5205,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1642,(R Z5998 u68 68),Z1642,Z1642⟩,⟨(R Z2556 u117 117),(R Z6718 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4095,(R Z7751 u28 28),Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4384,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,Z5398,Z1044,Z1044⟩,⟨Z1931,Z6222,Z1931,Z1931⟩,⟨Z2885,Z6900,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z415 65),Z4582,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1253 57),Z5548,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2136,Z6400,Z2136,Z2136⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7253 u28 28),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z625,Z4952,Z625,Z625⟩,⟨(R u76 Z1439 76),Z5772,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2393 126),Z6570,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3546,Z7587,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z823 1),Z5241,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z6040 u77 77),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R Z6760 u68 68),Z2613,Z2613⟩,⟨Z4210,Z7795,Z4210,Z4210⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4227,Z7829,(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z5263,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z6052,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2626,(R (R Z6767 u68 68) u77 77),Z2626,Z2626⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4400,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1074 u117 117),Z5406,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u104 Z1951 104),(R Z6234 u77 77),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u104 Z2912 104),(R Z6926 u77 77),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R Z436 u77 77),Z4627,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u121 Z1271 121),Z5563,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6412 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3305 126),Z7262,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z663,Z4959,Z663,Z663⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5781,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u43 Z2406 43),Z6586,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3610,(R (R Z7595 u28 28) u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4274,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z894 84),Z5301,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1743,Z6098,Z1743,Z1743⟩,⟨Z2665,(R Z6812 u68 68),Z2665,Z2665⟩⟩,⟨⟨Z293,Z4442,Z293,Z293⟩,⟨(R Z1123 u94 94),Z5437,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1996 7),(R Z6284 u77 77),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2958 121),Z6983,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z476,Z4655,Z476,Z476⟩,⟨(R Z1337 u94 94),Z5610,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),Z6458,(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,⟨Z3353,(R Z7342 u77 77),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),Z5006,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1562 63),Z5845,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6638,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3794,Z7639,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4316,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),Z5335,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u43 Z1782 43),Z6144,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R (R (R (R u53 Z2744 53) u54 54) u61 61) u181 181),(R (R Z6847 u28 28) u68 68),(R (R (R (R u53 Z2744 53) u54 54) u61 61) u181 181),(R (R (R (R u53 Z2744 53) u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z320 71),Z4516,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1184,Z5482,Z1184,Z1184⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6320,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R (R Z7058 u28 28) u77 77),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z522 76),Z4699,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1384,Z5641,Z1384,Z1384⟩,⟨(R u100 Z2285 100),Z6502,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3422,Z7433,Z3422,Z3422⟩⟩,⟨⟨Z768,Z5044,Z768,Z768⟩,⟨Z1606,(R Z5976 u68 68),Z1606,Z1606⟩,⟨(R u57 Z2509 57),(R Z6702 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4062,Z7717,Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4349,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5375,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u53 Z1888 53),Z6192,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2837 53),Z6888,(R u53 Z2837 53),(R u53 Z2837 53)⟩⟩,⟨⟨(R u71 Z363 71),Z4562,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1226 84),Z5513,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2091 57),Z6368,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3200 126),(R Z7176 u77 77),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4932,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5740,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R Z2345 u77 77),(R Z6544 u28 28),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3498,Z7531,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z797 76),Z5215,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1655 u94 94),(R Z6014 u68 68),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2576,(R Z6728 u68 68),Z2576,Z2576⟩,⟨Z4104,(R Z7763 u28 28),Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4236,Z7850,(R u1 Z11 1)⟩,⟨(R u65 Z854 65),Z5271,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1718,(R Z6062 u28 28),Z1718,Z1718⟩,⟨Z2651,(R (R Z6773 u68 68) u77 77),Z2651,Z2651⟩⟩,⟨⟨Z263,Z4412,Z263,Z263⟩,⟨Z1079,Z5418,Z1079,Z1079⟩,⟨Z1960,(R Z6248 u77 77),Z1960,Z1960⟩,⟨(R u57 Z2946 57),(R Z6936 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z450,Z4632,Z450,Z450⟩,⟨(R u121 Z1279 121),Z5569,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2183,Z6420,Z2183,Z2183⟩,⟨Z3318,(R Z7288 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4964,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1484,Z5820,Z1484,Z1484⟩,⟨(R u63 Z2411 63),(R Z6594 u116 116),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3642,Z7612,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4288,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z902 84),Z5316,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1750 100),Z6114,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2677,(R (R Z6819 u28 28) u68 68),Z2677,Z2677⟩⟩,⟨⟨Z297,Z4447,Z297,Z297⟩,⟨(R Z1128 u94 94),Z5457,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6294,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2962 121),(R Z6992 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z480 76),Z4666,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1341,Z5615,Z1341,Z1341⟩,⟨Z2242,Z6472,Z2242,Z2242⟩,⟨Z3372,(R (R Z7356 u28 28) u77 77),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),Z5015,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1569 63),Z5860,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6650,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3823,(R Z7649 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4329,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z945 84),Z5344,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u100 Z1797 100),(R Z6162 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u126 Z2815 126),(R Z6853 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4528,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1198,Z5488,Z1198,Z1198⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6328,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z3103,Z7070,Z3103,Z3103⟩⟩,⟨⟨(R u76 Z575 76),Z4704,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1388,Z5710,Z1388,Z1388⟩,⟨Z2295,Z6512,Z2295,Z2295⟩,⟨Z3441,(R (R Z7451 u28 28) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R Z779 u12 12),Z5193,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5984 u68 68),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6710 u116 116),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z4071,(R Z7735 u28 28),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4358,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u53 Z1027 53),Z5380,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1908,Z6200,Z1908,Z1908⟩,⟨(R (R Z2872 u117 117) u127 127),Z6892,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4568,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1235,Z5518,Z1235,Z1235⟩,⟨(R u57 Z2100 57),Z6378,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3205 126),Z7220,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z606,Z4941,Z606,Z606⟩,⟨(R u76 Z1432 76),Z5750,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u126 Z2380 126),(R Z6556 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3505,Z7536,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z801 76),Z5220,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u1 Z1663 1),(R (R Z6024 u68 68) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6749 u68 68),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4114,(R Z7767 u28 28),Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4247,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z869,Z5285,Z869,Z869⟩,⟨Z1732,Z6074,Z1732,Z1732⟩,⟨Z2657,(R Z6790 u68 68),Z2657,Z2657⟩⟩,⟨⟨Z268,Z4416,Z268,Z268⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5425,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1966 104),(R Z6260 u77 77),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2950 121),Z6953,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z460,Z4642,Z460,Z460⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z5575,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨Z2188,Z6434,Z2188,Z2188⟩,⟨Z3322,(R Z7298 u77 77),Z3322,Z3322⟩⟩,⟨⟨(R (R Z701 u77 77) u94 94),Z4977,(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨(R (R Z1498 u77 77) u94 94),Z5826,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R u63 (R u43 Z2418 43) 63),Z6614,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨Z3651,Z7622,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4296,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z906 84),Z5321,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1754 100),Z6122,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z6826 u68 68),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z306 7),Z4452,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z5462,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z6304,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7001,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z484,Z4676,Z484,Z484⟩,⟨Z1358,Z5629,Z1358,Z1358⟩,⟨Z2254,(R Z6486 u116 116),Z2254,Z2254⟩,⟨Z3378,(R Z7364 u77 77),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z739 71),Z5029,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1582,(R Z5958 u68 68),Z1582,Z1582⟩,⟨(R u104 Z2485 104),Z6664,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3898,Z7654,Z3898,Z3898⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4340,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z969 u87 87),Z5350,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6174,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2825,(R Z6868 u68 68),Z2825,Z2825⟩⟩,⟨⟨Z334,Z4543,Z334,Z334⟩,⟨Z1206,Z5494,Z1206,Z1206⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6342 u116 116),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z3120,Z7092,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z582 76),Z4724,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1392,Z5715,Z1392,Z1392⟩,⟨Z2313,(R Z6526 u116 116),Z2313,Z2313⟩,⟨Z3447,(R Z7502 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z785 76),Z5201,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1638,(R (R Z5992 u28 28) u68 68),Z1638,Z1638⟩,⟨(R u121 Z2542 121),(R (R Z6715 u68 68) u77 77),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4084,(R (R Z7746 u28 28) u116 116),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4371,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1034,Z5394,Z1034,Z1034⟩,⟨(R Z1922 u117 117),Z6208,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6897,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4578,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),Z5544,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2126 121),Z6392,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z7248 u28 28),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z620,Z4946,Z620,Z620⟩,⟨(R u76 Z1436 76),Z5768,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 Z2388 126),(R (R Z6564 u28 28) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3521,Z7571,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z814 1),Z5237,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z6032,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2610 u116 116),(R Z6755 u68 68),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4196,Z7779,Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4260,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z885 u20 20),Z5295,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1738 u36 36),Z6086,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2661 u116 116),(R Z6803 u68 68),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z287,Z4432,Z287,Z287⟩,⟨Z1105,Z5432,Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R Z6270 u77 77),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2954 121),Z6973,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z469 76),Z4650,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5601,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2198 43),Z6446,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3326,(R Z7323 u77 77),Z3326,Z3326⟩⟩,⟨⟨Z705,Z4985,Z705,Z705⟩,⟨(R u63 Z1557 63),Z5838,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6626,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3668,Z7631,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4306,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z910,Z5327,Z910,Z910⟩,⟨Z1758,Z6134,Z1758,Z1758⟩,⟨(R u53 Z2738 53),(R (R Z6841 u28 28) u68 68),(R u53 Z2738 53),(R u53 Z2738 53)⟩⟩,⟨⟨(R u7 Z316 7),Z4462,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),Z5468,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z6312 u28 28),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u121 Z3048 121),(R Z7007 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z493,Z4686,Z493,Z493⟩,⟨Z1372,Z5635,Z1372,Z1372⟩,⟨(R u76 Z2281 76),(R Z6494 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3386,(R Z7387 u77 77),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z751 71),Z5037,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5968 u68 68) u77 77),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u104 Z2498 104),Z6690,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z4055,Z7672,Z4055,Z4055⟩⟩⟩,⟨⟨⟨Z88,Z4345,Z88,Z88⟩,⟨(R u84 Z1007 84),Z5368,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u53 Z1874 53),Z6184,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2829 53),Z6884,(R u53 Z2829 53),(R u53 Z2829 53)⟩⟩,⟨⟨(R u7 Z339 7),Z4548,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1221 84),Z5501,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 Z2080 104),Z6358,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7133 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z591 76),Z4926,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u76 Z1423 76),Z5733,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6534 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3472,Z7518,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z791 76),Z5206,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1649,(R Z6002 u68 68),Z1649,Z1649⟩,⟨Z2560,(R Z6719 u68 68),Z2560,Z2560⟩,⟨Z4096,(R (R Z7752 u28 28) u116 116),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4390,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,Z5400,Z1054,Z1054⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6224,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z6901 u77 77),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z421 65),Z4583,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1254 57),Z5549,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2145,Z6402,Z2145,Z2145⟩,⟨(R u126 Z3301 126),(R Z7254 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z652,Z4953,Z652,Z652⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5774,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u126 Z2394 126),Z6572,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3547,(R Z7588 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z825 1),Z5245,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1698 65),Z6042,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2617,(R Z6761 u68 68),Z2617,Z2617⟩,⟨Z4212,(R Z7796 u116 116),Z4212,Z4212⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4228,(R Z7830 u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z5265,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,Z6056,Z1706,Z1706⟩,⟨Z2629,(R (R (R Z6769 u28 28) u68 68) u77 77),Z2629,Z2629⟩⟩,⟨⟨Z247,Z4403,Z247,Z247⟩,⟨(R (R Z1075 u87 87) u117 117),Z5409,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u104 Z1952 104),(R Z6236 u77 77),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u104 Z2914 104),(R Z6929 u77 77),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z440,Z4628,Z440,Z440⟩,⟨(R u121 Z1274 121),Z5564,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6414,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3306 126),(R Z7276 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4960,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5786,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u63 (R u43 Z2407 43) 63),Z6588,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3611,(R Z7596 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4276,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,Z5304,Z895,Z895⟩,⟨Z1744,Z6100,Z1744,Z1744⟩,⟨Z2667,(R Z6815 u68 68),Z2667,Z2667⟩⟩,⟨⟨Z294,Z4443,Z294,Z294⟩,⟨(R Z1124 u94 94),Z5438,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1997 7),(R (R Z6286 u77 77) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2959 121),Z6986,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4662,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1338,Z5611,Z1338,Z1338⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),Z6460,(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,⟨Z3355,(R Z7344 u77 77),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),Z5007,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1563 63),Z5850,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6642,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3795,Z7642,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4319,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z941 u20 20),Z5337,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1788 u36 36),Z6146,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2809 126),(R Z6849 u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4523,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1186,Z5483,Z1186,Z1186⟩,⟨(R u104 Z2064 104),Z6322,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z7059 u77 77),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z525 76),Z4700,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1385,Z5644,Z1385,Z1385⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6506,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3425,(R Z7445 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z772,Z5045,Z772,Z772⟩,⟨Z1614,(R Z5978 u68 68),Z1614,Z1614⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6704 u116 116),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z4063,Z7722,Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4350,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),Z5376,(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z1893,(R Z6194 u28 28),Z1893,Z1893⟩,⟨(R u63 (R u53 Z2839 53) 63),Z6889,(R u63 (R u53 Z2839 53) 63),(R u63 (R u53 Z2839 53) 63)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4564,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u84 Z1227 84),Z5514,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2093 57),Z6370,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3201 126),(R Z7179 u77 77),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4934,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u84 Z1429 84),Z5741,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2346 u77 77),(R Z6546 u28 28),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3500,Z7532,Z3500,Z3500⟩⟩,⟨⟨Z798,Z5216,Z798,Z798⟩,⟨(R Z1656 u94 94),(R Z6018 u68 68),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6731 u68 68),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4110,(R (R Z7764 u28 28) u116 116),Z4110,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4244,(R Z7851 u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z5272,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,(R Z6064 u28 28),Z1729,Z1729⟩,⟨Z2652,(R (R Z6776 u68 68) u77 77),Z2652,Z2652⟩⟩,⟨⟨Z264,Z4413,Z264,Z264⟩,⟨Z1082,Z5421,Z1082,Z1082⟩,⟨(R u104 Z1961 104),(R Z6252 u77 77),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2947 57),Z6937,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z457,Z4639,Z457,Z457⟩,⟨(R u121 Z1280 121),Z5570,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2185,Z6422,Z2185,Z2185⟩,⟨Z3319,Z7289,Z3319,Z3319⟩⟩,⟨⟨Z689,Z4966,Z689,Z689⟩,⟨(R Z1495 u94 94),Z5821,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u43 Z2412 43),(R Z6596 u116 116),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3644,Z7614,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4290,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z903 84),Z5317,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1751 100),Z6116,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6820 u68 68),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z298,Z4448,Z298,Z298⟩,⟨(R u7 Z1132 7),Z5458,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6296,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2963 121),(R Z6997 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4667,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1352,Z5625,Z1352,Z1352⟩,⟨(R u43 Z2243 43),Z6478,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3373,(R (R Z7358 u28 28) u77 77),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),Z5016,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1571 63),Z5866,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6652,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3854,(R Z7651 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4330,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z947 84),Z5345,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1817 u107 107),(R Z6164 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2816 126),(R Z6855 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4531,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1202,Z5489,Z1202,Z1202⟩,⟨(R u104 Z2070 104),Z6334,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3116,Z7073,Z3116,Z3116⟩⟩,⟨⟨(R u76 Z576 76),Z4721,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1389,Z5711,Z1389,Z1389⟩,⟨Z2306,Z6518,Z2306,Z2306⟩,⟨Z3443,(R Z7452 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z780 u12 12),Z5195,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5986 u68 68),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6712 u116 116),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z4072,(R Z7737 u28 28),Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4360,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1028,Z5390,Z1028,Z1028⟩,⟨Z1919,Z6202,Z1919,Z1919⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6893,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z387,Z4570,Z387,Z387⟩,⟨(R u57 Z1239 57),Z5519,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),Z6380,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3207 126),Z7227,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z609,Z4942,Z609,Z609⟩,⟨Z1433,Z5761,Z1433,Z1433⟩,⟨(R u126 Z2382 126),(R Z6558 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3506,Z7538,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z803 76),Z5222,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u1 Z1666 1),(R Z6026 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,(R Z6752 u68 68),Z2605,Z2605⟩,⟨Z4115,(R (R Z7768 u28 28) u116 116),Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4248,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z5289,Z873,Z873⟩,⟨(R Z1734 u36 36),Z6076,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2658,(R Z6794 u68 68),Z2658,Z2658⟩⟩,⟨⟨Z269,Z4428,Z269,Z269⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5426,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1969,(R Z6264 u77 77),Z1969,Z1969⟩,⟨(R u121 Z2951 121),Z6955,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4643,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5578,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2190 43),Z6438,(R u43 Z2190 43),(R u43 Z2190 43)⟩,⟨Z3323,(R Z7301 u77 77),Z3323,Z3323⟩⟩,⟨⟨(R (R Z702 u77 77) u94 94),Z4981,(R (R Z702 u77 77) u94 94),(R (R Z702 u77 77) u94 94)⟩,⟨Z1553,Z5829,Z1553,Z1553⟩,⟨(R u63 (R u43 Z2420 43) 63),Z6618,(R u63 (R u43 Z2420 43) 63),(R u63 (R u43 Z2420 43) 63)⟩,⟨Z3663,Z7627,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4302,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,Z5322,Z907,Z907⟩,⟨Z1755,Z6126,Z1755,Z1755⟩,⟨(R u53 Z2731 53),(R Z6828 u68 68),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u7 Z313 7),Z4458,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u7 Z1141 7),Z5465,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),Z6306,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7003,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z485,Z4683,Z485,Z485⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z5630,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z6488 u116 116),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3382,(R Z7367 u77 77),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z740 71),Z5033,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1585,(R Z5962 u68 68),Z1585,Z1585⟩,⟨(R u104 Z2489 104),(R Z6666 u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3914,Z7656,Z3914,Z3914⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4342,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z997 84),Z5363,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6176,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u53 Z2826 53),(R Z6871 u68 68),(R u53 Z2826 53),(R u53 Z2826 53)⟩⟩,⟨⟨(R u7 Z335 7),Z4544,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u20 20),Z5496,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6348,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R Z3121 u116 116),Z7107,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u76 Z584 76),Z4921,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1393,Z5725,Z1393,Z1393⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6528 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3469,Z7503,Z3469,Z3469⟩⟩,⟨⟨Z787,Z5202,Z787,Z787⟩,⟨Z1640,(R Z5994 u68 68),Z1640,Z1640⟩,⟨(R u121 Z2547 121),(R Z6716 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4091,(R Z7747 u28 28),Z4091,Z4091⟩⟩⟩,⟨⟨⟨Z194,Z4372,Z194,Z194⟩,⟨(R u53 Z1038 53),Z5395,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1923 u117 117),Z6212,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6898,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z404 1),Z4579,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1248 57),Z5545,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),(R Z6394 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z7250 u28 28),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z621,Z4949,Z621,Z621⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5769,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u126 Z2390 126),(R Z6566 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3524,Z7572,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),Z5239,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z6036,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R Z6756 u68 68),Z2611,Z2611⟩,⟨Z4200,(R Z7785 u116 116),Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4263,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),Z5296,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1739 100),Z6090,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2662 u116 116),(R Z6806 u68 68),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z288,Z4437,Z288,Z288⟩,⟨Z1108,Z5433,Z1108,Z1108⟩,⟨(R u7 Z1992 7),(R Z6272 u77 77),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),Z6976,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4651,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1322,Z5602,Z1322,Z1322⟩,⟨(R u43 Z2202 43),Z6448,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3328,(R Z7332 u77 77),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z707 7),Z4986,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1558,Z5840,Z1558,Z1558⟩,⟨(R Z2449 u107 107),Z6628,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3670,(R Z7633 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4307,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z915,Z5329,Z915,Z915⟩,⟨Z1763,Z6136,Z1763,Z1763⟩,⟨(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181),(R (R Z6842 u28 28) u68 68),(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181),(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z317 7),Z4463,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),Z5470,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2058 104),Z6314,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z3059 121),Z7008,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u43 Z512 43),Z4687,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1373,Z5636,Z1373,Z1373⟩,⟨(R u100 Z2282 100),(R Z6496 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3388,(R Z7392 u77 77),Z3388,Z3388⟩⟩,⟨⟨(R Z754 u77 77),Z5039,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5970 u68 68),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u104 Z2500 104),(R Z6694 u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z4056,(R Z7696 u28 28),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4346,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5370,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1876,Z6186,Z1876,Z1876⟩,⟨(R u63 Z2830 63),(R Z6885 u77 77),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4559,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1223,Z5506,Z1223,Z1223⟩,⟨Z2083,Z6360,Z2083,Z2083⟩,⟨(R u126 Z3195 126),(R Z7136 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4927,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u84 Z1425 84),Z5735,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z6536 u28 28),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3488,Z7519,Z3488,Z3488⟩⟩,⟨⟨Z794,Z5208,Z794,Z794⟩,⟨Z1652,(R Z6004 u68 68),Z1652,Z1652⟩,⟨Z2563,(R Z6720 u68 68),Z2563,Z2563⟩,⟨Z4099,(R Z7753 u28 28),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4391,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u87 87),Z5401,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6226 u116 116),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6920 u77 77),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z422 65),Z4584,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),Z5559,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,Z6404,Z2151,Z2151⟩,⟨(R u126 Z3302 126),(R Z7256 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z653,Z4955,Z653,Z653⟩,⟨Z1447,Z5776,Z1447,Z1447⟩,⟨Z2401,Z6574,Z2401,Z2401⟩,⟨Z3548,(R Z7590 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u1 Z827 1),Z5258,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1700 65),Z6044,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2619,(R Z6763 u68 68),Z2619,Z2619⟩,⟨Z4216,(R Z7821 u116 116),Z4216,Z4216⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4232,Z7831,(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z5266,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z6058,Z1712,Z1712⟩,⟨Z2632,(R (R Z6770 u68 68) u77 77),Z2632,Z2632⟩⟩,⟨⟨Z261,Z4404,Z261,Z261⟩,⟨Z1076,Z5410,Z1076,Z1076⟩,⟨(R u104 Z1954 104),(R Z6240 u77 77),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2926 u116 116),(R Z6931 u77 77),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z446,Z4630,Z446,Z446⟩,⟨(R u121 Z1276 121),Z5566,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z6416,Z2171,Z2171⟩,⟨(R Z3315 u127 127),Z7277,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4961,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5817,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u43 Z2408 43),Z6590,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3613,Z7602,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4284,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z5305,Z897,Z897⟩,⟨Z1746,Z6104,Z1746,Z1746⟩,⟨Z2668,(R Z6817 u68 68),Z2668,Z2668⟩⟩,⟨⟨Z295,Z4444,Z295,Z295⟩,⟨(R Z1126 u94 94),Z5441,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z6288 u77 77) u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2960 121),Z6988,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z478 76),Z4663,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1339 u94 94),Z5612,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R u43 Z2213 43) u59 59) u171 171),Z6464,(R (R (R u43 Z2213 43) u59 59) u171 171),(R (R (R u43 Z2213 43) u59 59) u171 171)⟩,⟨Z3357,(R Z7352 u77 77),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),Z5010,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1564,Z5854,Z1564,Z1564⟩,⟨Z2454,Z6644,Z2454,Z2454⟩,⟨Z3799,(R Z7643 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4320,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z942 u20 20),Z5338,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u100 Z1792 100),Z6148,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u126 Z2812 126),(R Z6850 u68 68),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4524,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1196,Z5485,Z1196,Z1196⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6324,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z7062 u77 77),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R Z545 u107 107),Z4702,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1386,Z5645,Z1386,Z1386⟩,⟨(R u76 Z2287 76),Z6508,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3427,(R Z7446 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z774,Z5049,Z774,Z774⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z5980 u68 68),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R u57 Z2515 57),Z6706,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z4064,Z7731,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4351,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),Z5377,(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨Z1899,(R Z6196 u28 28),Z1899,Z1899⟩,⟨(R u63 (R u53 Z2840 53) 63),Z6890,(R u63 (R u53 Z2840 53) 63),(R u63 (R u53 Z2840 53) 63)⟩⟩,⟨⟨(R u71 Z368 71),Z4566,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1228,Z5515,Z1228,Z1228⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6374,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u126 Z3202 126),(R Z7185 u77 77),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4935,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u76 Z1430 76),Z5744,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2347 u77 77),(R Z6548 u28 28),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3501,Z7533,Z3501,Z3501⟩⟩,⟨⟨Z799,Z5217,Z799,Z799⟩,⟨(R Z1658 u94 94),(R Z6020 u68 68),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6745 u68 68),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4111,(R Z7765 u28 28),Z4111,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4245,(R Z7852 u116 116),(R u1 Z14 1)⟩,⟨Z859,Z5274,Z859,Z859⟩,⟨Z1730,Z6068,Z1730,Z1730⟩,⟨Z2655,(R Z6781 u68 68),Z2655,Z2655⟩⟩,⟨⟨Z265,Z4414,Z265,Z265⟩,⟨Z1088,Z5423,Z1088,Z1088⟩,⟨(R u104 Z1962 104),(R (R Z6256 u28 28) u77 77),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z6940,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨Z458,Z4640,Z458,Z458⟩,⟨Z1288,Z5572,Z1288,Z1288⟩,⟨Z2186,Z6424,Z2186,Z2186⟩,⟨Z3320,(R Z7295 u77 77),Z3320,Z3320⟩⟩,⟨⟨Z691,Z4972,Z691,Z691⟩,⟨(R (R Z1496 u77 77) u94 94),Z5823,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R u63 (R u43 Z2413 43) 63),Z6600,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3645,Z7615,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4292,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z904 84),Z5319,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1752 100),Z6118,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z6822 u68 68),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z304 7),Z4450,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),Z5459,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z6298,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2964 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z482 76),Z4668,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1353,Z5626,Z1353,Z1353⟩,⟨(R u43 Z2245 43),Z6482,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3375,(R (R Z7361 u28 28) u77 77),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),Z5018,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1574,(R Z5954 u68 68),Z1574,Z1574⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6658,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3866,Z7652,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4331,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z952 84),Z5346,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6168,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u126 Z2818 126),(R Z6863 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4535,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1203 u20 20),Z5491,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 Z2071 104),Z6338,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R Z3118 u116 116),Z7076,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u76 Z578 76),Z4722,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1390,Z5712,Z1390,Z1390⟩,⟨Z2308,Z6522,Z2308,Z2308⟩,⟨Z3445,Z7471,Z3445,Z3445⟩⟩,⟨⟨Z782,Z5197,Z782,Z782⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5988 u68 68),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2535 121),(R Z6713 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4080,(R Z7738 u28 28),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4362,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u53 Z1030 53),Z5391,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1920 u117 117),Z6204,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6894,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4571,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z5534,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),Z6386,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7232,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z615,Z4944,Z615,Z615⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5765,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u126 Z2384 126),(R Z6560 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3517,Z7565,Z3517,Z3517⟩⟩,⟨⟨Z808,Z5227,Z808,Z808⟩,⟨(R u1 Z1668 1),(R Z6028 u68 68),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2607 u116 116),(R Z6753 u68 68),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4116,Z7776,Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4254,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,Z5290,Z882,Z882⟩,⟨(R Z1735 u36 36),Z6078,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2659,(R Z6795 u68 68),Z2659,Z2659⟩⟩,⟨⟨Z270,Z4430,Z270,Z270⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5428,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1975,(R Z6266 u77 77),Z1975,Z1975⟩,⟨(R u121 Z2952 121),Z6971,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z464 u12 12),Z4644,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5579,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2194 43),Z6440,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3324,(R Z7314 u77 77),Z3324,Z3324⟩⟩,⟨⟨(R (R Z703 u77 77) u94 94),Z4983,(R (R Z703 u77 77) u94 94),(R (R Z703 u77 77) u94 94)⟩,⟨Z1554,Z5830,Z1554,Z1554⟩,⟨Z2429,Z6620,Z2429,Z2429⟩,⟨Z3665,Z7629,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4304,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z908,Z5324,Z908,Z908⟩,⟨Z1756,(R Z6130 u28 28),Z1756,Z1756⟩,⟨(R u53 Z2732 53),(R Z6830 u68 68),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u7 Z314 7),Z4459,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),Z5466,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),Z6308,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7005,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z486,Z4684,Z486,Z486⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z5632,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R u100 Z2279 100),Z6490,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3384,(R Z7369 u77 77),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z748 71),Z5034,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1591,(R Z5964 u68 68),Z1591,Z1591⟩,⟨Z2490,Z6670,Z2490,Z2490⟩,⟨Z3966,(R Z7658 u116 116),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4343,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z998 84),Z5366,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),Z6180,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,⟨(R u63 (R u53 Z2827 53) 63),(R Z6878 u68 68),(R u63 (R u53 Z2827 53) 63),(R u63 (R u53 Z2827 53) 63)⟩⟩,⟨⟨(R u7 Z336 7),Z4546,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1219 84),Z5497,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6352,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R Z3123 u116 116),Z7122,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u76 Z585 76),Z4922,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1421,Z5730,Z1421,Z1421⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6530,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3470,Z7508,Z3470,Z3470⟩⟩,⟨⟨Z788,Z5203,Z788,Z788⟩,⟨Z1641,(R Z5996 u68 68),Z1641,Z1641⟩,⟨(R u121 Z2548 121),(R Z6717 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4092,(R Z7750 u28 28),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4380,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u53 Z1041 53),Z5397,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1924,Z6218,Z1924,Z1924⟩,⟨Z2878,(R Z6899 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z405 1),Z4580,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1250 57),Z5546,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2131 u107 107),Z6398,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R Z7251 u28 28),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z623,Z4950,Z623,Z623⟩,⟨(R u84 Z1438 84),Z5771,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2391 126),(R Z6568 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3545,Z7577,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z821 1),Z5240,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1694 65),(R Z6038 u77 77),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2612 u116 116),(R Z6758 u68 68),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4204,Z7791,Z4204,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4264,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z891 84),Z5298,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1740 100),Z6092,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2663 u116 116),(R Z6809 u68 68),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z290,Z4439,Z290,Z290⟩,⟨Z1114,Z5435,Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R Z6278 u77 77),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z6978,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z472,Z4652,Z472,Z472⟩,⟨Z1328,Z5603,Z1328,Z1328⟩,⟨(R u43 Z2204 43),Z6452,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3351,(R (R Z7333 u28 28) u77 77),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),Z4989,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1559,Z5841,Z1559,Z1559⟩,⟨(R (R Z2450 u107 107) u127 127),Z6630,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3729,Z7634,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4308,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,Z5330,Z917,Z917⟩,⟨Z1765,Z6138,Z1765,Z1765⟩,⟨(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181),(R (R Z6844 u28 28) u68 68),(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181),(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z318 71),Z4464,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),Z5471,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2059 104),Z6316,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7031,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R Z514 u12 12),Z4688,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1375,Z5638,Z1375,Z1375⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6498,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨Z3390,(R Z7396 u77 77),Z3390,Z3390⟩⟩,⟨⟨Z758,Z5040,Z758,Z758⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5972 u68 68),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2503,Z6698,Z2503,Z2503⟩,⟨Z4059,Z7702,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4347,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5371,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u53 Z1879 53),Z6188,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u63 Z2833 63),Z6886,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z342 7),Z4560,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1224,Z5510,Z1224,Z1224⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6364 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u126 Z3197 126),Z7142,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4930,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u76 Z1426 76),Z5736,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2342,(R Z6538 u28 28),Z2342,Z2342⟩,⟨Z3489,(R (R Z7529 u28 28) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z795 76),Z5212,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1653 u94 94),(R Z6006 u68 68),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2564,(R (R Z6721 u28 28) u68 68),Z2564,Z2564⟩,⟨Z4100,(R (R Z7757 u28 28) u116 116),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4392,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5403,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6228 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R Z6922 u28 28) u77 77),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z427 65),Z4623,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),Z5560,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6406,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3303 126),Z7258,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z654,Z4956,Z654,Z654⟩,⟨Z1459,Z5777,Z1459,Z1459⟩,⟨(R u43 Z2402 43),Z6576,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3550,(R Z7591 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),Z5261,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),Z6046,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2620,(R (R Z6764 u68 68) u77 77),Z2620,Z2620⟩,⟨Z4224,Z7822,Z4224,Z4224⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40275 ok40275)
