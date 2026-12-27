import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s38152 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375473) (lf 909823891684802580) (lf 90117)) (node (lf 1026915284114751620) (lf 7114227736) (lf 7453376426261984362564) (lf 1026915284114751620)) (node (lf 114912724082885) (lf 1035933474257289280) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927727) (lf 138004682637422) (lf 7449927727) (lf 7449927727))) (node (node (lf 95118293082253) (lf 85765396856843) (lf 101166882144278) (lf 95118293082253)) (node (lf 11879678096) (lf 981870486714220572) (lf 11879678096) (lf 11879678096)) (node (lf 1728595) (lf 9150621000632472748108) (lf 1728595) (lf 1728595)) (node (lf 136905775456473) (lf 999880487445102600) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10000416900) (lf 105560230330379) (lf 7674737335355692335136) (lf 10000416900)) (node (lf 1581121) (lf 1116987273641639980) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 137999715434504) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 936853181466918920) (lf 3326223) (lf 3326223))) (node (node (lf 14966595743) (lf 94561490010136) (lf 882806693443436586) (lf 14966595743)) (node (lf 98531217785703672605851654) (lf 1026940568519524404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65427854647335) (lf 134704671146006) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342661) (lf 7453250294686092181516) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335431) (lf 3539321) (lf 7453367392674450538516) (lf 1335431)) (node (lf 162734700544008) (lf 1117015860944044056) (lf 8560226107782356140102) (lf 162734700544008)) (node (lf 8707854109071898132620) (lf 8043699260418551283784) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 24696914000) (lf 134704671522884) (lf 24696914000) (lf 24696914000))) (node (node (lf 1695889) (lf 1116978477548142603) (lf 7305766419586253045782) (lf 1695889)) (node (lf 12819308723) (lf 8486511165991677591580) (lf 12819308723) (lf 12819308723)) (node (lf 47834326425623) (lf 1117015860944044116) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056413) (lf 96767760924680) (lf 2056413) (lf 2056413))) (node (node (lf 1261025489527685140) (lf 9060401236) (lf 891809494249029668) (lf 1261025489527685140)) (node (lf 141300197695665) (lf 102260219002932) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345441489) (lf 134705744510984) (lf 141302345441489) (lf 141302345441489)) (node (lf 3473693) (lf 1044946171204288520) (lf 3473693) (lf 3473693))) (node (node (lf 53328528744465) (lf 5637570584) (lf 891820490170613828) (lf 53328528744465)) (node (lf 57729259986953) (lf 864793388808405050) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805189808295) (lf 1044923082332766240) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490125) (lf 7305793435686459179020) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 8560226080294565445652) (lf 4630814725)) (node (lf 1351104630041640972) (lf 900805692213329948) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966989007) (lf 1117002666804428872) (lf 14966989007) (lf 14966989007)) (node (lf 2056439) (lf 1071971068376105040) (lf 2056439) (lf 2056439))) (node (node (lf 14027071633) (lf 5637570571) (lf 999917874599149590) (lf 14027071633)) (node (lf 1107986675349635222) (lf 1116987273641361452) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 190221619183690) (lf 125351439925334) (lf 190221619183690) (lf 190221619183690)) (node (lf 210014640521278) (lf 101166210138120) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1286173) (lf 7114244107) (lf 8781695104366632828964) (lf 1286173)) (node (lf 13624729795) (lf 1116998268757737524) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 1130491477332590612) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 792714907673067532) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453079196) (lf 102261695397912) (lf 1044939579503476798) (lf 1008911880453079196)) (node (lf 128107132035269) (lf 1116994970223018042) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258185) (lf 134702523793446) (lf 7047258185) (lf 7047258185)) (node (lf 3391835) (lf 972859992816402452) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1677795333) (lf 5637341191) (lf 8191075027137100775446) (lf 1677795333)) (node (lf 130303739076749) (lf 864776896133988380) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223433) (lf 981896874993303628) (lf 6510223433) (lf 6510223433)) (node (lf 2007269) (lf 909804095508938760) (lf 2007269) (lf 2007269))) (node (node (lf 1466515) (lf 102260353220619) (lf 7305676353091263610912) (lf 1466515)) (node (lf 12685107373) (lf 7527172396562072010796) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034775) (lf 1026943867457142880) (lf 53332690034775) (lf 53332690034775)) (node (lf 3383707) (lf 114361021104136) (lf 3383707) (lf 3383707))) (node (node (lf 88521223348365) (lf 1117019160485757030) (lf 1044936279760633894) (lf 88521223348365)) (node (lf 125907840311491) (lf 112157300195380) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132933) (lf 1130534358286712852) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440955) (lf 7674521151578461880332) (lf 3440955) (lf 3440955))) (node (node (lf 12013887651) (lf 1026930672914726936) (lf 999913478834339920) (lf 12013887651)) (node (lf 120410416455883) (lf 900825485704495168) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076604459) (lf 16845832368) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391845) (lf 7674584206371291693076) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 1071953478270435348) (lf 155659)) (node (lf 1368103) (lf 125351037157400) (lf 972891881875308612) (lf 1368103)) (node (lf 130305886871749) (lf 8412697187890150195264) (lf 130305886871749) (lf 130305886871749)) (node (lf 61030076833839) (lf 138002669437008) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 112711552835717) (lf 85770967351324) (lf 936845489583292438) (lf 112711552835717)) (node (lf 3959857203) (lf 85769021194268) (lf 3959857203) (lf 3959857203)) (node (lf 5839151171) (lf 125351037157460) (lf 5839151171) (lf 5839151171)) (node (lf 141303956054201) (lf 738672804676943880) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 47830433718291) (lf 109960223178824) (lf 972891879459389472) (lf 47830433718291)) (node (lf 21475368992) (lf 9150566939844758159404) (lf 21475368992) (lf 21475368992)) (node (lf 1585320401457250336) (lf 16443179016) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162391) (lf 909834881834975240) (lf 3162391) (lf 3162391))) (node (node (lf 12819095703) (lf 94563637493784) (lf 7674737340853250474026) (lf 12819095703)) (node (lf 127007486189767) (lf 1026943867054456884) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608643239) (lf 1103472079396962336) (lf 128108608643239) (lf 128108608643239)) (node (lf 3260743) (lf 101166882062348) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597603) (lf 3391869) (lf 8560172037099036901396) (lf 1597603)) (node (lf 58827831877675) (lf 1117019159478976536) (lf 8560289158177139441734) (lf 58827831877675)) (node (lf 5436465227) (lf 109956934828104) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 134704671539270) (lf 974947) (lf 974947))) (node (node (lf 113260302041222) (lf 900814492534374444) (lf 7674728322658879438870) (lf 113260302041222)) (node (lf 12819308695) (lf 9150611967044938924060) (lf 12819308695) (lf 12819308695)) (node (lf 12618104422856248672278) (lf 126450951569492) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105565) (lf 936836688792256520) (lf 2105565) (lf 2105565))) (node (node (lf 10671595667) (lf 125351037141003) (lf 882806693040783396) (lf 10671595667)) (node (lf 9445602264933595545776) (lf 1026922976333217844) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9445746397716005191888) (lf 1130484879725854732) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3211553) (lf 1071971067906097160) (lf 3211553) (lf 3211553))) (node (node (lf 87046200935750735069642768) (lf 125351036878872) (lf 936857585956028486) (lf 87046200935750735069642768)) (node (lf 57729796874249) (lf 900822185693216826) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076843046387410583718) (lf 134701986906148) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342673) (lf 7674755338759085572108) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074183301) (lf 123154362793995) (lf 1071975468502990868) (lf 11074183301)) (node (lf 164929764360204) (lf 981870486713958428) (lf 164929764360204) (lf 164929764360204)) (node (lf 16040714443) (lf 8486511190180933402696) (lf 16040714443) (lf 16040714443)) (node (lf 2056419) (lf 1071978764957499486) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 123154362794036) (lf 792723705108398112) (lf 1543675923)) (node (lf 16644571321) (lf 8486340038001930223660) (lf 16644571321) (lf 16644571321)) (node (lf 14967070931) (lf 136347495776342) (lf 14967070931) (lf 14967070931)) (node (lf 17248821441) (lf 1044926379994693640) (lf 17248821441) (lf 17248821441))) (node (node (lf 156132798865420) (lf 1026940568519524363) (lf 936845490657034278) (lf 156132798865420)) (node (lf 15235375299) (lf 981894675969933364) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 1130496974890811412) (lf 15504007331) (lf 15504007331)) (node (lf 3375405) (lf 7305577262904345001996) (lf 3375405) (lf 3375405))) (node (node (lf 2617548835) (lf 105558753935384) (lf 118760410644548) (lf 2617548835)) (node (lf 972891882211819716) (lf 1116994970223034426) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8121032777) (lf 1130514568285077542) (lf 8121032777) (lf 8121032777)) (node (lf 3539291) (lf 6125039689778361270292) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79791760533807327459983364) (lf 119852807421963) (lf 7231862349700968775702) (lf 79791760533807327459983364)) (node (lf 8707709976289488486540) (lf 7527172387765978988572) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573325) (lf 1117004865827684428) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147479) (lf 675621309442588680) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004465171) (lf 1116994970222804999) (lf 118759068270624) (lf 29139004465171)) (node (lf 12684992669) (lf 9150503889449974857772) (lf 12684992669) (lf 12684992669)) (node (lf 6376087631) (lf 9150621013826612281444) (lf 6376087631) (lf 6376087631)) (node (lf 3260681) (lf 130853695766536) (lf 3260681) (lf 3260681))) (node (node (lf 103914386137229) (lf 85765396856856) (lf 8191237165519779430438) (lf 103914386137229)) (node (lf 125907840311429) (lf 123151745450036) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041039229124) (lf 1130493676490096662) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309887) (lf 7453205258689818394636) (lf 3309887) (lf 3309887))) (node (node (lf 3557072931) (lf 112155823800344) (lf 127557845844072) (lf 3557072931)) (node (lf 113263389532354) (lf 918839884214009920) (lf 113263389532354) (lf 113263389532354)) (node (lf 1630361895557480490) (lf 134703463399494) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539301) (lf 792724803814735892) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548883) (lf 3506547) (lf 936849887495585812) (lf 548883)) (node (lf 10847144907794593103878) (lf 1008926169741606936) (lf 1044953873959944260) (lf 10847144907794593103878)) (node (lf 114912724033677) (lf 8412724209487914467392) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958094) (lf 130854232694894) (lf 1958094) (lf 1958094))) (node (node (lf 918828891648401540) (lf 981870486713761803) (lf 1071953478404653078) (lf 918828891648401540)) (node (lf 1466531) (lf 1035913683047989276) (lf 1466531) (lf 1466531)) (node (lf 14698569923) (lf 1008926169741606996) (lf 14698569923) (lf 14698569923)) (node (lf 9445854497302812229816) (lf 882787994900283400) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10256777031044749778950) (lf 109960223342664) (lf 792724804888477732) (lf 10256777031044749778950)) (node (lf 106115691389089) (lf 9150593961442522431532) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025179345) (lf 134703462531080) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293463) (lf 1044942872669356040) (lf 3293463) (lf 3293463))) (node (node (lf 53328528793629) (lf 1026915279751708696) (lf 111063023878218) (lf 53328528793629)) (node (lf 1035941177416278150) (lf 1035953265466703924) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135805324288167) (lf 134702523744288) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457353) (lf 118759068106764) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 8191246162823429537812) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 774704903452196892) (lf 8560289160376162697290) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 1035937872303784008) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 936859781019861066) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 1008900883591462956) (lf 7674737329858134196246) (lf 5435957261)) (node (lf 12819259559) (lf 837764092583641132) (lf 12819259559) (lf 12819259559)) (node (lf 16644833497) (lf 1026940568519524438) (lf 16644833497) (lf 16644833497)) (node (lf 2007229) (lf 96768029392904) (lf 2007229) (lf 2007229))) (node (node (lf 14698127507) (lf 136348502523988) (lf 1044936279626416164) (lf 14698127507)) (node (lf 9445602263833815416992) (lf 918839882200645684) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9445746397715736690848) (lf 138000521592844) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3211559) (lf 1044957166320730120) (lf 3211559) (lf 3211559))) (node (node (lf 123705863954589) (lf 900822184887795736) (lf 1071965574777389126) (lf 123705863954589)) (node (lf 12101532530700077006856) (lf 918836584202731578) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7047274597) (lf 1130511269615927332) (lf 7047274597) (lf 7047274597)) (node (lf 3473749) (lf 8781559983183671934988) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1105927) (lf 94560952975371) (lf 6051252714582900473878) (lf 1105927)) (node (lf 95119232770189) (lf 85769020932124) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 1035937872572366920) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859763) (lf 666609712007053320) (lf 1859763) (lf 1859763))) (node (node (lf 5570224147) (lf 7113965579) (lf 972867690203217952) (lf 5570224147)) (node (lf 172627285393450) (lf 864785692092792876) (lf 172627285393450) (lf 172627285393450)) (node (lf 15101305051) (lf 9150593986731289870426) (lf 15101305051) (lf 15101305051)) (node (lf 3227907) (lf 882798990016725000) (lf 3227907) (lf 3227907))) (node (node (lf 10805813389) (lf 123154362876000) (lf 1071953479478394918) (lf 10805813389)) (node (lf 55530505183301) (lf 109958276907060) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134604255219359170628) (lf 1130507970007253012) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3375413) (lf 8191020978444014092300) (lf 3375413) (lf 3375413))) (node (node (lf 6644097059) (lf 1026926274868150296) (lf 936857586492899398) (lf 6644097059)) (node (lf 1044953874766045380) (lf 1026922976736215098) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 136904835916005) (lf 1130507971483648042) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375457) (lf 7305631310497920057364) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1155085) (lf 9060565016) (lf 828753600967917590) (lf 1155085)) (node (lf 4228243499) (lf 918820091528314908) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556881) (lf 981896876067078220) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130791) (lf 96766955520008) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801155093) (lf 105558753935371) (lf 936849888300892192) (lf 46732801155093)) (node (lf 4362592287) (lf 1026915279752036396) (lf 4362592287) (lf 4362592287)) (node (lf 123710025195727) (lf 134700106678280) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244301) (lf 111063023042568) (lf 3244301) (lf 3244301))) (node (node (lf 4228128799) (lf 85767544340504) (lf 8560226090190170095654) (lf 4228128799)) (node (lf 1026930679425286276) (lf 136347495596084) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041038983332) (lf 134702523662358) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440961) (lf 8560027917512914272268) (lf 3440961) (lf 3440961))) (node (node (lf 6778363941) (lf 1026932871938015256) (lf 1071984267011932264) (lf 6778363941)) (node (lf 1679437) (lf 1008911876090396736) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 138002669371472) (lf 15906480301) (lf 15906480301)) (node (lf 3457383) (lf 972868788909555732) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1071957876316946452) (lf 1204357)) (node (lf 7046750245) (lf 1117012562409111576) (lf 8191264204709729747014) (lf 7046750245)) (node (lf 130305886822541) (lf 1026926275271098432) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317522337872) (lf 1130517868430622782) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 385055) (lf 1026906483658555403) (lf 936849887629803542) (lf 385055)) (node (lf 1387172460461703204) (lf 8486484144393913319452) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1531287650685304852) (lf 1117012562409111636) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2056379) (lf 999881586956746760) (lf 2056379) (lf 2056379))) (node (node (lf 18143619768341) (lf 1008918473160097803) (lf 8781397866791225835556) (lf 18143619768341)) (node (lf 106115557171377) (lf 9150620983040286703660) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025113761) (lf 16443441160) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490073) (lf 999907975236206600) (lf 3490073) (lf 3490073))) (node (node (lf 35736342732817) (lf 102258474123288) (lf 127555698294888) (lf 35736342732817)) (node (lf 57729259987013) (lf 1117019159478976564) (lf 57729259987013) (lf 57729259987013)) (node (lf 127008828350631) (lf 1130517866417356832) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244363) (lf 891813890684928012) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 8560199058696801173524) (lf 2483134469)) (node (lf 102266125508770) (lf 774704904928591900) (lf 8781650092559614853200) (lf 102266125508770)) (node (lf 7449731143) (lf 1008916274136924232) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 1130531063375659082) (lf 2056437) (lf 2056437))) (node (node (lf 10805715085) (lf 102258474123275) (lf 7674755344256643710998) (lf 10805715085)) (node (lf 16577454231) (lf 94563771777068) (lf 16577454231) (lf 16577454231)) (node (lf 1794139) (lf 1035951066443415638) (lf 1794139) (lf 1794139)) (node (lf 9445858999802391134396) (lf 118758261948424) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 119857371906194) (lf 123154362794070) (lf 972886382169604132) (lf 119857371906194)) (node (lf 13356277955) (lf 1008911876090232884) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 1130525561656688652) (lf 7181475939) (lf 7181475939)) (node (lf 3408169) (lf 5903624713299868942348) (lf 3408169) (lf 3408169))) (node (node (lf 123708011454621) (lf 981886979388424216) (lf 127557845778536) (lf 123708011454621)) (node (lf 119311039013063) (lf 102260353433658) (lf 119311039013063) (lf 119311039013063)) (node (lf 860263) (lf 1130496976098770982) (lf 860263) (lf 860263)) (node (lf 3408215) (lf 828744804740546580) (lf 3408215) (lf 3408215)))) (node (node (node (lf 581639) (lf 105562176487448) (lf 7231844335302459260950) (lf 581639)) (node (lf 130304007577765) (lf 8043618171436002656284) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395977) (lf 1026932871938080844) (lf 53331750395977) (lf 53331750395977)) (node (lf 958565) (lf 96766418583560) (lf 958565) (lf 958565))) (node (node (lf 14161191059) (lf 918836583665713163) (lf 7305658338692754096160) (lf 14161191059)) (node (lf 12819325099) (lf 8412580083304722071596) (lf 12819325099) (lf 12819325099)) (node (lf 15101304989) (lf 1035947768177016922) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 1044928579017981960) (lf 3350935) (lf 3350935))) (node (node (lf 12684861589) (lf 125351439925259) (lf 909828290939273254) (lf 12684861589)) (node (lf 97926681079912863791333380) (lf 981896874993221684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604255219358924836) (lf 1130514567077117972) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3506485) (lf 792716007184711692) (lf 3506485) (lf 3506485))) (node (node (lf 15235063971) (lf 918844280247222296) (lf 1071965575314260038) (lf 15235063971)) (node (lf 58829979607107) (lf 7527172407557188288576) (lf 58829979607107) (lf 58829979607107)) (node (lf 136355080093924) (lf 1130525563669954602) (lf 136355080093924) (lf 136355080093924)) (node (lf 3514795) (lf 8560009907512451268628) (lf 3514795) (lf 3514795)))) (node (node (node (lf 80999653353768227677749252) (lf 136347495104523) (lf 8191102048734865047574) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 8486421093999130017820) (lf 7449600047) (lf 7449600047)) (node (lf 941365585509941392) (lf 9150593979034708475980) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1693419988264583272) (lf 891794094777597960) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 83418980840614172431630340) (lf 981890277923356683) (lf 7674701306558673305632) (lf 83418980840614172431630340)) (node (lf 12953575611) (lf 981879282807259180) (lf 12953575611) (lf 12953575611)) (node (lf 123160269373598) (lf 137998775795720) (lf 123160269373598) (lf 123160269373598)) (node (lf 3211535) (lf 127555697704968) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 1026906483658555416) (lf 101166882308138) (lf 6375858207)) (node (lf 47834058006599) (lf 126450683002932) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273252903) (lf 1103490770423824406) (lf 57731273252903) (lf 57731273252903)) (node (lf 3547567) (lf 8560036924712169029644) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565667) (lf 119852807913496) (lf 8560172060188781084734) (lf 125905692565667)) (node (lf 44535388872717) (lf 1116998268757901376) (lf 44535388872717) (lf 44535388872717)) (node (lf 909419) (lf 127555160940648) (lf 909419) (lf 909419)) (node (lf 3457387) (lf 792727002838024212) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 936845489449074708) (lf 155653)) (node (lf 125355399856260) (lf 136347495596056) (lf 7674737355146901635140) (lf 125355399856260)) (node (lf 121510062301387) (lf 105560230510656) (lf 121510062301387) (lf 121510062301387)) (node (lf 909391) (lf 134703329247300) (lf 909391) (lf 909391))) (node (node (lf 112710479126669) (lf 837755296490422283) (lf 855780696290476054) (lf 112710479126669)) (node (lf 105564995944592) (lf 1008892084881096732) (lf 105564995944592) (lf 105564995944592)) (node (lf 5839167571) (lf 1117004865827848268) (lf 5839167571) (lf 5839167571)) (node (lf 136905775325369) (lf 1044916484389896200) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85771907383428) (lf 1116998269764829248) (lf 972886381901168672) (lf 85771907383428)) (node (lf 21475369022) (lf 8265123224305089069100) (lf 21475369022) (lf 21475369022)) (node (lf 53332689952801) (lf 138000118136840) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178773) (lf 118760006991880) (lf 3178773) (lf 3178773))) (node (node (lf 1302679) (lf 837764092583575576) (lf 891813892698193962) (lf 1302679)) (node (lf 98531217821735768226848774) (lf 1035947767908483124) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798918) (lf 1130525562327777302) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162439) (lf 972870987395973132) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 3187075) (lf 7674728321559367811092) (lf 1597575)) (node (lf 162734700527624) (lf 1035953265466703896) (lf 999917877820375110) (lf 162734700527624)) (node (lf 8707854107422429315212) (lf 8486421118188385828936) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974965) (lf 1130514570432561222) (lf 974965) (lf 974965))) (node (node (lf 1302663) (lf 94561490010123) (lf 972881983183503382) (lf 1302663)) (node (lf 12416606375) (lf 1008892085552283676) (lf 12416606375) (lf 12416606375)) (node (lf 52232641372183) (lf 1035953265466703956) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056381) (lf 101165807435784) (lf 2056381) (lf 2056381))) (node (node (lf 1261021641035644936) (lf 5772050443) (lf 118759068303396) (lf 1261021641035644936)) (node (lf 141300197695649) (lf 102260353220660) (lf 141300197695649) (lf 141300197695649)) (node (lf 123709622460577) (lf 138004279394312) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490077) (lf 118761215098888) (lf 3490077) (lf 3490077))) (node (node (lf 53330676293657) (lf 5771788312) (lf 936856486444400708) (lf 53330676293657)) (node (lf 57729796874309) (lf 8043645209526441345082) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266394310) (lf 1103509462792863776) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178833) (lf 7453367388276404027404) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000375941) (lf 9059893259) (lf 8781587009179482718228) (lf 10000375941)) (node (lf 164929764409380) (lf 918820090991247388) (lf 164929764409380) (lf 164929764409380)) (node (lf 16040730831) (lf 8265123239698251857992) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 1130534362313244752) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 9060401204) (lf 1071975468637208598) (lf 14027202705)) (node (lf 1107989974287171734) (lf 7379535393577343860780) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1558297154224275530) (lf 1117018059967332438) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 210014103650366) (lf 891803990382395400) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 18143888187405) (lf 136348502523990) (lf 828755801064947750) (lf 18143888187405)) (node (lf 14161600707) (lf 918844280247222324) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 1103472078591655956) (lf 15369789635) (lf 15369789635)) (node (lf 3244331) (lf 828743704692031500) (lf 3244331) (lf 3244331))) (node (node (lf 1008911880453079184) (lf 1116994970222805016) (lf 891820490707484740) (lf 1008911880453079184)) (node (lf 128107668906181) (lf 981886979388653626) (lf 128107668906181) (lf 128107668906181)) (node (lf 860261) (lf 138001058676774) (lf 860261) (lf 860261)) (node (lf 3440987) (lf 8191029990041315360788) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1677860873) (lf 9060384792) (lf 8560009908611962896406) (lf 1677860873)) (node (lf 6936768500368374268044) (lf 8043645193033766928412) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436416017) (lf 1008918473160179788) (lf 5436416017) (lf 5436416017)) (node (lf 2023543) (lf 936825693675814920) (lf 2023543) (lf 2023543))) (node (node (lf 1728659) (lf 981886979388424203) (lf 882802294725836832) (lf 1728659)) (node (lf 12685107357) (lf 900814489246040108) (lf 12685107357) (lf 12685107357)) (node (lf 6510338139) (lf 9150612004428334268512) (lf 6510338139) (lf 6510338139)) (node (lf 3178761) (lf 14496956424) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638229) (lf 136348502524010) (lf 1071957877524906022) (lf 103914654638229)) (node (lf 125907840344261) (lf 1117004865827602484) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307766132901) (lf 1103469879702585366) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473723) (lf 8559964867118130970636) (lf 3473723) (lf 3473723))) (node (node (lf 15235113123) (lf 1035937872303685656) (lf 1044949475108126800) (lf 15235113123)) (node (lf 120410282221763) (lf 918839882737614912) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545429098570) (lf 134702926528574) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424613) (lf 972867689397911572) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286731) (lf 3506545) (lf 855785094202769428) (lf 286731)) (node (lf 3154436131) (lf 126450683002904) (lf 8191291225207982391364) (lf 3154436131)) (node (lf 112713566560397) (lf 8486484164185122619456) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 16443441336) (lf 7449927727) (lf 7449927727))) (node (node (lf 112711552966797) (lf 85767544340491) (lf 118759068188694) (lf 112711552966797)) (node (lf 3557187619) (lf 1116978477548601372) (lf 3557187619) (lf 3557187619)) (node (lf 5839151123) (lf 126450683002964) (lf 5839151123) (lf 5839151123)) (node (lf 136904835801273) (lf 747680004065902600) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 47830836387863) (lf 1008916276754251848) (lf 8560226086891635212320) (lf 47830836387863)) (node (lf 106115691421881) (lf 8412724198492798189612) (lf 106115691421881) (lf 106115691421881)) (node (lf 193520556703776) (lf 16845832200) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211543) (lf 936856480001851400) (lf 3211543) (lf 3211543))) (node (node (lf 14966579351) (lf 94563771711512) (lf 104465954111550) (lf 14966579351)) (node (lf 927851487757353094) (lf 1035951066443415604) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407277777095) (lf 1130493677161185312) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293511) (lf 882802293383659532) (lf 3293511) (lf 3293511)))) (node (node (node (lf 873787397950718084) (lf 3416479) (lf 8781532965983954173972) (lf 873787397950718084)) (node (lf 58827831894059) (lf 136347495776280) (lf 8781650087062056714310) (lf 58827831894059)) (node (lf 5436465223) (lf 981894675970031688) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 999907976779907142) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 94563637493771) (lf 972885281718435862) (lf 1187857)) (node (lf 16577454265) (lf 1035913683316555804) (lf 16577454265) (lf 16577454265)) (node (lf 136904298930377) (lf 1117019159478976596) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105533) (lf 118757993480200) (lf 2105533) (lf 2105533))) (node (node (lf 12550660253) (lf 126452897726548) (lf 891813892295540772) (lf 12550660253)) (node (lf 9445602264933595545760) (lf 102261695397940) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8302034753247350751392) (lf 1130491476795719692) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244321) (lf 122060286967816) (lf 3244321) (lf 3244321))) (node (node (lf 87046201075363972919820304) (lf 126450682724376) (lf 118760544796742) (lf 87046201075363972919820304)) (node (lf 12101532530700077023300) (lf 900822185827434554) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9076870068535266164902) (lf 138000521789476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375445) (lf 972888579582279692) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 85770966892568) (lf 8560289130689348747284) (lf 13221666949)) (node (lf 97318390292645) (lf 1008892084880834588) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 1008916274808094792) (lf 14966972615) (lf 14966972615)) (node (lf 2056403) (lf 1130534363252768862) (lf 2056403) (lf 2056403))) (node (node (lf 3422724115) (lf 125351036878859) (lf 828752502127362080) (lf 3422724115)) (node (lf 1531963) (lf 837764095804915756) (lf 1531963) (lf 1531963)) (node (lf 14967070923) (lf 8412724223781565628506) (lf 14967070923) (lf 14967070923)) (node (lf 141303889002688) (lf 1071947978161569800) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 156132597465100) (lf 119853881704459) (lf 118759068319782) (lf 156132597465100)) (node (lf 1613893) (lf 1008916274136809524) (lf 1613893) (lf 1613893)) (node (lf 1035953273856082082) (lf 134702523645972) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391789) (lf 7453151215494289850380) (lf 3391789) (lf 3391789))) (node (node (lf 2885984291) (lf 105558888153112) (lf 999906881764573252) (lf 2885984291)) (node (lf 1044949476249747652) (lf 8412697184591615311930) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 991337) (lf 1130534359494672422) (lf 991337) (lf 991337)) (node (lf 3277151) (lf 792721505279803412) (lf 3277151) (lf 3277151)))) (node (node (node (lf 106507) (lf 123154362794008) (lf 7674584207470803320854) (lf 106507)) (node (lf 8707709974640019669132) (lf 900805693018800156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573321) (lf 8265123241897275113548) (lf 123709085573321) (lf 123709085573321)) (node (lf 974951) (lf 720657306387382280) (lf 974951) (lf 974951))) (node (node (lf 15944596496389) (lf 1116994970222805003) (lf 1044931881311469600) (lf 15944596496389)) (node (lf 1564735) (lf 94563772039212) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 1117018059967381604) (lf 6376054863) (lf 6376054863)) (node (lf 3326217) (lf 104465953177608) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615890572) (lf 837755296490422296) (lf 7674737338654227218470) (lf 8117414157133615890572)) (node (lf 1026932878649893058) (lf 125351037141044) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9003074085041039229092) (lf 1130496975025029142) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3350935) (lf 6125057699778824273932) (lf 3350935) (lf 3350935))) (node (node (lf 6778298403) (lf 112155958018072) (lf 130856380727406) (lf 6778298403)) (node (lf 119860593524939) (lf 9150503900445091135552) (lf 119860593524939) (lf 119860593524939)) (node (lf 13355938164155175485482) (lf 134703731834954) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3359079) (lf 828753600833699860) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548899) (lf 3539315) (lf 118759605043220) (lf 548899)) (node (lf 15503515811) (lf 1026940568519524376) (lf 8560289157077627813956) (lf 15503515811)) (node (lf 121510062301325) (lf 8486511185782886891584) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040902862) (lf 138004682702958) (lf 16040902862) (lf 16040902862))) (node (node (lf 918828892453732493) (lf 1008892087498440732) (lf 855785094336987158) (lf 918828892453732493)) (node (lf 1466515) (lf 85769021210652) (lf 1466515) (lf 1466515)) (node (lf 14698569875) (lf 1026940568519524436) (lf 14698569875) (lf 14698569875)) (node (lf 9187586568371679461560) (lf 891795194289242120) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10256777031044682629126) (lf 112159246434380) (lf 828753601907441700) (lf 10256777031044682629126)) (node (lf 106115691323553) (lf 1026915280154820652) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345490649) (lf 138001997414408) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326231) (lf 1071964470836232200) (lf 3326231) (lf 3326231))) (node (node (lf 53330676293663) (lf 1035922479140667416) (lf 114361558761552) (lf 53330676293663)) (node (lf 1035941177349128326) (lf 125351439925300) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608413863) (lf 1130507970812559392) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490121) (lf 999895883695505420) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 8560181044298291658772) (lf 2483101701)) (node (lf 102815948431523) (lf 8043555121041219354652) (lf 999917878491463760) (lf 102815948431523)) (node (lf 6375989323) (lf 109958277005384) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 1130517869235929162) (lf 679987) (lf 679987))) (node (node (lf 2214731785) (lf 94565113888779) (lf 972886381230080022) (lf 2214731785)) (node (lf 12819259543) (lf 864785690750517292) (lf 12819259543) (lf 12819259543)) (node (lf 16644776136) (lf 119853881704534) (lf 16644776136) (lf 16644776136)) (node (lf 1941725) (lf 101166075904008) (lf 1941725) (lf 1941725))) (node (node (lf 14698373277) (lf 136347495596043) (lf 1071957877390688292) (lf 14698373277)) (node (lf 4765294659) (lf 105558753935412) (lf 4765294659) (lf 4765294659)) (node (lf 9445746396616225063072) (lf 1130507969470382092) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3227943) (lf 1071978764487606280) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454623) (lf 918836583665713176) (lf 118761215885392) (lf 123708011454623)) (node (lf 114912455614661) (lf 8486421110491804434490) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274597) (lf 1103490771363348516) (lf 7047274597) (lf 7047274597)) (node (lf 3490133) (lf 6051207677487115059220) (lf 3490133) (lf 3490133)))) (node (node (node (lf 73735) (lf 9060122648) (lf 6125039690877872898070) (lf 73735)) (node (lf 130303739125925) (lf 1116978477548339228) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 1117002666804592712) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 675616911396012040) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 136348502523956) (lf 8560027928508030550048) (lf 10134659219)) (node (lf 12819341499) (lf 864785692227010604) (lf 12819341499) (lf 12819341499)) (node (lf 14832853197) (lf 8486529214475047567450) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 891806189405683720) (lf 3260675) (lf 3260675))) (node (node (lf 12684894365) (lf 123152416636939) (lf 855785095410728998) (lf 12684894365)) (node (lf 55531042054213) (lf 1117002666804314164) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604255219359170596) (lf 1103489670777962516) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3391797) (lf 8559955859918876213260) (lf 3391797) (lf 3391797))) (node (node (lf 11208532131) (lf 1035933474257109016) (lf 118760544862278) (lf 11208532131)) (node (lf 1663051) (lf 9150611983537613340730) (lf 1663051) (lf 1663051)) (node (lf 128108608659657) (lf 1130512369530224682) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408225) (lf 7674566191972782178324) (lf 3408225) (lf 3408225)))) (node (node (node (lf 42333143965709) (lf 7113736203) (lf 7231871356900223533078) (lf 42333143965709)) (node (lf 7449468971) (lf 918820091662532636) (lf 7449468971) (lf 7449468971)) (node (lf 123709085524113) (lf 9150566957436944203852) (lf 123709085524113) (lf 123709085524113)) (node (lf 2040055) (lf 101165002031112) (lf 2040055) (lf 2040055))) (node (node (lf 46732801187861) (lf 105558888153095) (lf 1044936279357980704) (lf 46732801187861)) (node (lf 4228341807) (lf 1035922479140995116) (lf 4228341807) (lf 4228341807)) (node (lf 123710025195679) (lf 137998641561608) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293453) (lf 114361557975048) (lf 3293453) (lf 3293453))) (node (node (lf 6375612447) (lf 85767678558232) (lf 999917875672891430) (lf 6375612447)) (node (lf 1026932878448541828) (lf 119852807929908) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 138001058545686) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 792724803277864972) (lf 3473729) (lf 3473729))) (node (node (lf 6778429477) (lf 1035940071326973976) (lf 7305793463174249873470) (lf 6778429477)) (node (lf 44535388921925) (lf 1026926274868314176) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307430383788) (lf 16443441328) (lf 130307430383788) (lf 130307430383788)) (node (lf 3359083) (lf 8191102047635353419796) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 972881983049285652) (lf 1335429)) (node (lf 7046750217) (lf 1026943867054456856) (lf 8781560015069509140550) (lf 7046750217)) (node (lf 8707854109071898132676) (lf 1035933474525855808) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 24696963176) (lf 1130525565012131902) (lf 24696963176) (lf 24696963176))) (node (node (lf 81605370723245044590002182) (lf 85769020735499) (lf 118759605059606) (lf 81605370723245044590002182)) (node (lf 1387172460461703188) (lf 981870487788011548) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12544308434414017740820) (lf 1026943867054456916) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3113076) (lf 1044917583901540360) (lf 3113076) (lf 3113076))) (node (node (lf 13745439023113) (lf 112157300195339) (lf 101166882258980) (lf 13745439023113)) (node (lf 106115557171361) (lf 1116987273641803820) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709890961617) (lf 16846094344) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522841) (lf 1044943972181000200) (lf 3522841) (lf 3522841))) (node (node (lf 53328528777233) (lf 105557411659800) (lf 130854233178222) (lf 53328528777233)) (node (lf 40136939708425) (lf 136347495776308) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941383) (lf 134704671227936) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342667) (lf 909828289194442764) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 8781559987581718446100) (lf 4630618117)) (node (lf 12483649698) (lf 9150359765465805717532) (lf 8781695128555888640080) (lf 12483649698)) (node (lf 7449862223) (lf 1026930672914841672) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 1130534361910591562) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 105557411659787) (lf 972888580253368342) (lf 11879456909)) (node (lf 855785096216887446) (lf 981879282806980652) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1558297154224275530) (lf 123152416637014) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 7449862207) (lf 1044925280483049480) (lf 7449862207) (lf 7449862207))) (node (node (lf 119859250970780) (lf 123151745466379) (lf 8560181053094384680996) (lf 119859250970780)) (node (lf 13624713411) (lf 1026926274868150324) (lf 13624713411) (lf 13624713411)) (node (lf 6778806339) (lf 1103464382010146836) (lf 6778806339) (lf 6778806339)) (node (lf 3424553) (lf 6051198665889813790732) (lf 3424553) (lf 3424553))) (node (node (lf 123708011454609) (lf 1008908577555300376) (lf 130856380661870) (lf 123708011454609)) (node (lf 128107132035271) (lf 1008908577555513402) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121032807) (lf 134701986922534) (lf 8121032807) (lf 8121032807)) (node (lf 3424599) (lf 7231799298206673846292) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1237127) (lf 109960223064088) (lf 7305631311597431685142) (lf 1237127)) (node (lf 103915728511117) (lf 8486340029205837201436) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436448841) (lf 1035940071327039564) (lf 5436448841) (lf 5436448841)) (node (lf 958549) (lf 101164465094664) (lf 958549) (lf 958549))) (node (node (lf 1237139) (lf 102263641767994) (lf 7674593220167616217120) (lf 1237139)) (node (lf 12550824107) (lf 8486367059599694495788) (lf 12550824107) (lf 12550824107)) (node (lf 14832738461) (lf 9150621008329054142554) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 12349472776) (lf 3449251) (lf 3449251))) (node (node (lf 14832345237) (lf 1117018060974129252) (lf 936849888703545382) (lf 14832345237)) (node (lf 97926681115941660810297348) (lf 1008918473160097844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474425541) (lf 1130517865612050452) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522869) (lf 7231799293808627335180) (lf 3522869) (lf 3522869))) (node (node (lf 11476983971) (lf 109956800512024) (lf 936859785516154954) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 900825484228100160) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108541542600) (lf 1130531061228175402) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539297) (lf 792723704303091732) (lf 3539297) (lf 3539297)))) (node (node (node (lf 81000833945388945089052676) (lf 774704906874748956) (lf 792727002972241942) (lf 81000833945388945089052676)) (node (lf 106114751766673) (lf 918820093004709916) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322190992) (lf 8486529206778466173004) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1693419988264583272) (lf 909808493555515400) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85771907383428) (lf 1008911876090232843) (lf 7305793446681575456800) (lf 85771907383428)) (node (lf 12953575583) (lf 1026915279752052780) (lf 12953575583) (lf 12953575583)) (node (lf 1008928926708908190) (lf 134700912082952) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244303) (lf 130854232637448) (lf 3244303) (lf 3244303))) (node (node (lf 1319071) (lf 1035913683047514136) (lf 891809494651682858) (lf 1319071)) (node (lf 56630687899719) (lf 7114244148) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808365639) (lf 1130512368188047382) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178821) (lf 828755799320117260) (lf 3178821) (lf 3178821))) (node (node (lf 125905692565637) (lf 123151745450008) (lf 8560181067388035842110) (lf 125905692565637)) (node (lf 1495239061920104516) (lf 981890277923536960) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7449960527) (lf 134705745100904) (lf 7449960527) (lf 7449960527)) (node (lf 3506539) (lf 972870987932844052) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 548869) (lf 3441009) (lf 118759068172308) (lf 548869)) (node (lf 1026915284114751620) (lf 119852807929880) (lf 972886384317087812) (lf 1026915284114751620)) (node (lf 114912724082829) (lf 1116998268757917760) (lf 114912724082829) (lf 114912724082829)) (node (lf 909359) (lf 134703463465030) (lf 909359) (lf 909359))) (node (node (lf 95118293049477) (lf 864776894657298443) (lf 882802294054748182) (lf 95118293049477)) (node (lf 12886352016) (lf 1026906483659014172) (lf 12886352016) (lf 12886352016)) (node (lf 6107603027) (lf 119852807929940) (lf 6107603027) (lf 6107603027)) (node (lf 141303956185305) (lf 1071938082556772360) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10470203524) (lf 109960223162440) (lf 8191246169420499304480) (lf 10470203524)) (node (lf 175926223028256) (lf 8412697176895033917484) (lf 175926223028256) (lf 175926223028256)) (node (lf 193520556818512) (lf 16443113480) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227925) (lf 1044939574134423560) (lf 3227925) (lf 3227925))) (node (node (lf 1564831) (lf 864785690750451736) (lf 936849888971980842) (lf 1564831)) (node (lf 98531217821735768159698950) (lf 119853881704500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777123) (lf 1103509462121775126) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211591) (lf 8191120057635816423436) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 3219847) (lf 972885281584218132) (lf 1335443)) (node (lf 1400875) (lf 125351439925272) (lf 1044953874094161990) (lf 1400875)) (node (lf 8707854109071898083468) (lf 918844282260521032) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958563) (lf 936857581996605510) (lf 958563) (lf 958563))) (node (node (lf 1695879) (lf 837764092583575563) (lf 7305793441184017317910) (lf 1695879)) (node (lf 12416606359) (lf 9150593952646429409308) (lf 12416606359) (lf 12416606359)) (node (lf 65426780905495) (lf 125351439925332) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105589) (lf 882793492458504200) (lf 2105589) (lf 2105589))) (node (node (lf 1261025489527685128) (lf 119852807913483) (lf 1044931881579905060) (lf 1261025489527685128)) (node (lf 141300197630113) (lf 981886979388424244) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345441441) (lf 138004682096648) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522845) (lf 999913472794427400) (lf 3522845) (lf 3522845))) (node (node (lf 53330676293649) (lf 119852807651352) (lf 118760410579012) (lf 53330676293649)) (node (lf 44535120437257) (lf 9150449853951027707962) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266394278) (lf 1130534359092019232) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211601) (lf 7453376395475658784780) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074117765) (lf 112159246352395) (lf 999917874464931860) (lf 11074117765)) (node (lf 164929764409356) (lf 85767544537116) (lf 164929764409356) (lf 164929764409356)) (node (lf 13893198023) (lf 8486484168583169130568) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 134705745428584) (lf 2023635) (lf 2023635))) (node (node (lf 936845490254913676) (lf 5771788299) (lf 8560289131788860375062) (lf 936845490254913676)) (node (lf 1107989973884518550) (lf 837764094328520748) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14967087323) (lf 126450951569494) (lf 14967087323) (lf 14967087323)) (node (lf 17249018081) (lf 936839987327189000) (lf 17249018081) (lf 17249018081))) (node (node (lf 1279039888305586188) (lf 1008926172358901850) (lf 101166882275366) (lf 1279039888305586188)) (node (lf 15235342531) (lf 109956800512052) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 1130493676355878932) (lf 15369789603) (lf 15369789603)) (node (lf 3260715) (lf 7010429357724455305228) (lf 3260715) (lf 3260715))) (node (node (lf 1008911880453062800) (lf 900825483422728216) (lf 909834889216999492) (lf 1008911880453062800)) (node (lf 128107668971721) (lf 1008908577555529786) (lf 128107668971721) (lf 128107668971721)) (node (lf 8121032805) (lf 1130507971215212582) (lf 8121032805) (lf 8121032805)) (node (lf 3473755) (lf 8559964871516177481748) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4899086345) (lf 5637341195) (lf 792723704437309462) (lf 4899086345)) (node (lf 8707709976289488486564) (lf 8412580074508629049372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553310987325458780586000) (lf 1035940071327055948) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 991351) (lf 118756651139080) (lf 991351) (lf 991351))) (node (node (lf 1220629) (lf 1008908580172857402) (lf 891809493980594208) (lf 1220629)) (node (lf 12953559213) (lf 8486403088396713525292) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 9150621011627589025888) (lf 6510338135) (lf 6510338135)) (node (lf 3211529) (lf 122057602613256) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682645) (lf 136347495776267) (lf 7305793449980110340134) (lf 121506840682645)) (node (lf 112713432342661) (lf 5772050484) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108474179749) (lf 1130491477466808342) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506491) (lf 828750301761896460) (lf 3506491) (lf 3506491))) (node (node (lf 8338730055520019054755) (lf 109958276907032) (lf 1071971072872398928) (lf 8338730055520019054755)) (node (lf 120410416439491) (lf 918839882871832640) (lf 120410416439491) (lf 120410416439491)) (node (lf 1630363545429098538) (lf 138001461411902) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457381) (lf 8191093040436098662420) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548875) (lf 3539313) (lf 882806691967041556) (lf 548875)) (node (lf 6912532515) (lf 7114244120) (lf 8560226106682844512324) (lf 6912532515)) (node (lf 121510062301381) (lf 981890278997311552) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958118) (lf 134705745166440) (lf 1958118) (lf 1958118))) (node (node (lf 774704907479523460) (lf 85770967367708) (lf 999895884366594070) (lf 774704907479523460)) (node (lf 3557187603) (lf 981870486714236956) (lf 3557187603) (lf 3557187603)) (node (lf 6107586627) (lf 7114244180) (lf 6107586627) (lf 6107586627)) (node (lf 9445854497302812360920) (lf 96767089754120) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10256524826167014998022) (lf 1026930675263766600) (lf 999917875270238240) (lf 10256524826167014998022)) (node (lf 106115691421873) (lf 8486511174787770613804) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025212121) (lf 138001460477960) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227927) (lf 118760409694216) (lf 3227927) (lf 3227927))) (node (node (lf 14966841503) (lf 981879282806915096) (lf 107764488994884) (lf 14966841503)) (node (lf 8486430125394151096454) (lf 123152416636980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777063) (lf 1130496975696117792) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342663) (lf 891809492638416908) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 3441021) (lf 7674737328758622568468) (lf 1089541)) (node (lf 58827831861283) (lf 774704901304713244) (lf 8781695123058330501190) (lf 58827831861283)) (node (lf 6376005711) (lf 1008916274136907848) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 1130525565549002822) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 94567060389932) (lf 8560172038198548529174) (lf 1140957193)) (node (lf 12416508055) (lf 9150620974244193681436) (lf 12416508055) (lf 12416508055)) (node (lf 136354476007624) (lf 136347495776340) (lf 136354476007624) (lf 136354476007624)) (node (lf 2007277) (lf 999887084514967560) (lf 2007277) (lf 2007277))) (node (node (lf 14698143901) (lf 126450682986507) (lf 936849888569327652) (lf 14698143901)) (node (lf 9445602264933595480224) (lf 1116994970222805044) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9445746397716005191840) (lf 1130496974353940492) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3277089) (lf 127557845188616) (lf 3277089) (lf 3277089))) (node (node (lf 87046201075363972919787536) (lf 7113965592) (lf 999907980739330118) (lf 87046201075363972919787536)) (node (lf 12101532526851584983048) (lf 8486403096093294919738) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 9076870067985174806694) (lf 134702523777060) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391829) (lf 8191264172823892541452) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221798021) (lf 85763786211339) (lf 8781650059574266019860) (lf 13221798021)) (node (lf 97318390292621) (lf 1026906483658752028) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 9150593976835685220424) (lf 16040714439) (lf 16040714439)) (node (lf 2056371) (lf 1103512766159634536) (lf 2056371) (lf 2056371))) (node (node (lf 5570207763) (lf 126452897726516) (lf 7305649331493499338784) (lf 5570207763)) (node (lf 172627486793778) (lf 9150422824656682041388) (lf 172627486793778) (lf 172627486793778)) (node (lf 14698569931) (lf 8486511200076538052698) (lf 14698569931) (lf 14698569931)) (node (lf 3162371) (lf 96768432095240) (lf 3162371) (lf 3162371))) (node (node (lf 1279039888305586188) (lf 1117012562409111563) (lf 999895885440335910) (lf 1279039888305586188)) (node (lf 42336097181763) (lf 1026930672914726964) (lf 42336097181763) (lf 42336097181763)) (node (lf 1876069) (lf 138001058529300) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 7674512144379207122956) (lf 3457325) (lf 3457325))) (node (node (lf 2886000675) (lf 981890277923356696) (lf 1044942878038360132) (lf 2886000675)) (node (lf 1044953874296258756) (lf 8486484160886587736122) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 860233) (lf 134701986955306) (lf 860233) (lf 860233)) (node (lf 3318163) (lf 828750302298767380) (lf 3318163) (lf 3318163)))) (node (node (node (lf 352267) (lf 125353386082328) (lf 972867689532129302) (lf 352267)) (node (lf 8707709976289488437388) (lf 900805693153017884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556937) (lf 8412697194487219961932) (lf 123709085556937) (lf 123709085556937)) (node (lf 974935) (lf 738671705165299720) (lf 974935) (lf 974935))) (node (node (lf 29139004497941) (lf 900825487650652224) (lf 882806692772347936) (lf 29139004497941)) (node (lf 4362592315) (lf 981879282807242796) (lf 4362592315) (lf 4362592315)) (node (lf 6376054815) (lf 1117019159479009382) (lf 6376054815) (lf 6376054815)) (node (lf 3178765) (lf 107764488110088) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 864776894657298456) (lf 972886382303821862) (lf 1302559)) (node (lf 918844288368394372) (lf 126450682986548) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003056068993060733092) (lf 134701986791446) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375425) (lf 7305649320498383061004) (lf 3375425) (lf 3375425))) (node (node (lf 55528357404707) (lf 981896874993221656) (lf 1044957171689521246) (lf 55528357404707)) (node (lf 119860459299010) (lf 105558888316992) (lf 119860459299010) (lf 119860459299010)) (node (lf 15906676941) (lf 138002266718282) (lf 15906676941) (lf 15906676941)) (node (lf 3408231) (lf 7305658332095684329492) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 999900282278887444) (lf 77978150488493595035746308)) (node (lf 126455045701766) (lf 1035947767908483096) (lf 8781695121958818873412) (lf 126455045701766)) (node (lf 130306155323533) (lf 1008911876761583680) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040902862) (lf 1130512370872401982) (lf 16040902862) (lf 16040902862))) (node (node (lf 253969) (lf 1008892084880637963) (lf 882806692101259286) (lf 253969)) (node (lf 12550824099) (lf 1116978477548617756) (lf 12550824099) (lf 12550824099)) (node (lf 119860928987282) (lf 1035947767908483156) (lf 119860928987282) (lf 119860928987282)) (node (lf 9445854496202495295672) (lf 936831191234035720) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10671546515) (lf 112155958018059) (lf 7674593222366639472676) (lf 10671546515)) (node (lf 141300197744817) (lf 9150611975841031946284) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025179297) (lf 138002265882632) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408153) (lf 936857579513495560) (lf 3408153) (lf 3408153))) (node (node (lf 35736342732825) (lf 94565113888792) (lf 14497022128) (lf 35736342732825)) (node (lf 1646665) (lf 1117018059967332404) (lf 1646665) (lf 1646665)) (node (lf 131407143526599) (lf 1130514567882424352) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162443) (lf 1044931879969292300) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 7674755343157132083220) (lf 4630585349)) (node (lf 11544125602) (lf 8264916049926136627228) (lf 1044953874765250640) (lf 11544125602)) (node (lf 7449731147) (lf 1117002666804412488) (lf 7449731147) (lf 7449731147)) (node (lf 13651122103079349665842) (lf 999910175803162698) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5435957257) (lf 1116987273641295883) (lf 8191246163922941165590) (lf 5435957257)) (node (lf 12013854871) (lf 900814488306352172) (lf 12013854871) (lf 12013854871)) (node (lf 136354476007624) (lf 1117012562409111638) (lf 136354476007624) (lf 136354476007624)) (node (lf 1941693) (lf 882795691481792520) (lf 1941693) (lf 1941693))) (node (node (lf 14698373267) (lf 119855827861590) (lf 7674728330355460833316) (lf 14698373267)) (node (lf 5033730115) (lf 105558888153140) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 1130514566540247052) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 1071984262045827080) (lf 3260711) (lf 3260711))) (node (node (lf 106113677893777) (lf 102260219002904) (lf 1044949474571255888) (lf 106113677893777)) (node (lf 119310502125765) (lf 918836585679126586) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121032807) (lf 1130512369127571492) (lf 8121032807) (lf 8121032807)) (node (lf 3539285) (lf 6124994653782087483412) (lf 3539285) (lf 3539285)))) (node (node (node (lf 188423) (lf 102263641554968) (lf 792721505414021142) (lf 188423)) (node (lf 103915728511141) (lf 7379535384781250838556) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465229) (lf 112155958083660) (lf 5436465229) (lf 5436465229)) (node (lf 9224480056518695862450) (lf 738667307118723080) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1220755) (lf 136347495333899) (lf 792724804620042272) (lf 1220755)) (node (lf 12685107371) (lf 8043645201829859950636) (lf 12685107371) (lf 12685107371)) (node (lf 14832853149) (lf 1026940568922259546) (lf 14832853149) (lf 14832853149)) (node (lf 3293443) (lf 936842186350477320) (lf 3293443) (lf 3293443))) (node (node (lf 14832378013) (lf 1117015861950873696) (lf 882806693175001126) (lf 14832378013)) (node (lf 55531042086981) (lf 112155823800372) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678058756990325784612) (lf 1103490770289606676) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3424565) (lf 8781316788803793485836) (lf 3424565) (lf 3424565))) (node (node (lf 11476967587) (lf 105560230330392) (lf 999907981276201030) (lf 11476967587)) (node (lf 58829174317131) (lf 9150620990736868098106) (lf 58829174317131) (lf 58829174317131)) (node (lf 136904835915977) (lf 1130514568553513002) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440993) (lf 972865490374623252) (lf 3440993) (lf 3440993)))) (node (node (node (lf 42333143932933) (lf 136347495104519) (lf 7674593214670058078230) (lf 42333143932933)) (node (lf 4228243495) (lf 8043699236229295472668) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322191048) (lf 8486511192379956658252) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023655) (lf 855765297221763080) (lf 2023655) (lf 2023655))) (node (node (lf 83417800140907063963435012) (lf 105562176667712) (lf 1071957877122252832) (lf 83417800140907063963435012)) (node (lf 4228341791) (lf 94565114216492) (lf 4228341791) (lf 4228341791)) (node (lf 123160269373646) (lf 82471224000520) (lf 123160269373646) (lf 123160269373646)) (node (lf 3326221) (lf 14497021960) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 981870486713761816) (lf 1071975469710950438) (lf 4228112407)) (node (lf 1026932878649892996) (lf 123151745466420) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 61029942616135) (lf 1130507970141470742) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506497) (lf 828753600296828940) (lf 3506497) (lf 3506497))) (node (node (lf 55528894341157) (lf 1117004865827602456) (lf 7674728344649111994430) (lf 55528894341157)) (node (lf 44535388921869) (lf 1035933474257272896) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 122057602801758) (lf 1957999) (lf 1957999)) (node (lf 3391851) (lf 8560036929110215540756) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 8560145015501272629268) (lf 1597573)) (node (lf 7046733833) (lf 1035951066443415576) (lf 972891882009526342) (lf 7046733833)) (node (lf 8117504253868195217548) (lf 918844280784126024) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 24696963152) (lf 1130534361105285182) (lf 24696963152) (lf 24696963152))) (node (node (lf 1187975) (lf 1116978477548142599) (lf 1044936278686892054) (lf 1187975)) (node (lf 11363716796102272647188) (lf 9150566931048665137180) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1531287650685190164) (lf 1035951066443415636) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2105595) (lf 738678302235164680) (lf 2105595) (lf 2105595))) (node (node (lf 18143619768329) (lf 1117004865827602439) (lf 855780697230000164) (lf 18143619768329)) (node (lf 106115557105825) (lf 900822184887795764) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709890961569) (lf 138003608223752) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375389) (lf 936859778536783880) (lf 3375389) (lf 3375389))) (node (node (lf 53330676293661) (lf 109955995041816) (lf 999903582692819006) (lf 53330676293661)) (node (lf 57729796874311) (lf 7379562422871689527354) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726941351) (lf 999887086058979360) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375437) (lf 936849886958714892) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 972891878654083092) (lf 2483200005)) (node (lf 1417261) (lf 837755296490618908) (lf 8781695136252470034526) (lf 1417261)) (node (lf 14027448523) (lf 1035937872303800392) (lf 14027448523) (lf 14027448523)) (node (lf 2007251) (lf 999913474338046032) (lf 2007251) (lf 2007251))) (node (node (lf 14026940557) (lf 109960223064116) (lf 972891878788300822) (lf 14026940557)) (node (lf 1107989974287270054) (lf 1008900880973856812) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 190221820584018) (lf 1117015860944044118) (lf 190221820584018) (lf 190221820584018)) (node (lf 210014640652382) (lf 1071946878649925640) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 119859250954386) (lf 125353386082390) (lf 972891879727824932) (lf 119859250954386)) (node (lf 14161584323) (lf 1035933474257109044) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 1130485979774369812) (lf 7181492323) (lf 7181492323)) (node (lf 3457321) (lf 6124985642184786214924) (lf 3457321) (lf 3457321))) (node (node (lf 864779649745649808) (lf 1026922976333217816) (lf 1044957171152650334) (lf 864779649745649808)) (node (lf 128107668906183) (lf 1026922976333430842) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274569) (lf 138000521805862) (lf 7047274569) (lf 7047274569)) (node (lf 3490135) (lf 7305586274501646270484) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1368199) (lf 112159246352408) (lf 7674566193072293806102) (lf 1368199)) (node (lf 130304007577741) (lf 9150422815860589019164) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223437) (lf 112157300260940) (lf 6510223437) (lf 6510223437)) (node (lf 958517) (lf 882782497342062600) (lf 958517) (lf 958517))) (node (node (lf 12013723795) (lf 102260219002891) (lf 972868789714862112) (lf 12013723795)) (node (lf 9224227824150620029098) (lf 864785693569187884) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008927827197264028) (lf 1117012562409242714) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3482023) (lf 104465416306696) (lf 3482023) (lf 3482023))) (node (node (lf 12684861581) (lf 1117018059967332363) (lf 118759605190694) (lf 12684861581)) (node (lf 112713432342723) (lf 1026932871938015284) (lf 112713432342723) (lf 112713432342723)) (node (lf 130307497681061) (lf 134704671129620) (lf 130307497681061) (lf 130307497681061)) (node (lf 3359035) (lf 7305586270103599759372) (lf 3359035) (lf 3359035))) (node (node (lf 12013854883) (lf 109956934729752) (lf 1044946176573243466) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 900825484362317888) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080093896) (lf 1130534359763107882) (lf 136355080093896) (lf 136355080093896)) (node (lf 3228003) (lf 828752501322055700) (lf 3228003) (lf 3228003)))) (node (node (node (lf 81000834017446539126980612) (lf 774704900767711243) (lf 7305676347593705472022) (lf 81000834017446539126980612)) (node (lf 105564995944592) (lf 9150503880653881835548) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322158224) (lf 1026932872340865100) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 206716307161204) (lf 936830091722391560) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 85771907383428) (lf 1026926274868150283) (lf 8560172043696106668064) (lf 85771907383428)) (node (lf 12819325087) (lf 1035922479141011500) (lf 12819325087) (lf 12819325087)) (node (lf 123160269275294) (lf 137999446966280) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260687) (lf 882809985133166600) (lf 3260687) (lf 3260687))) (node (node (lf 10805829783) (lf 85769020735512) (lf 118759068352554) (lf 10805829783)) (node (lf 56630687883331) (lf 136347495612468) (lf 56630687883331) (lf 56630687883331)) (node (lf 56631493189671) (lf 1130514567211335702) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195205) (lf 7010528436916257636364) (lf 3195205) (lf 3195205))) (node (node (lf 94569074278532) (lf 125351037141016) (lf 972891881472655422) (lf 94569074278532)) (node (lf 1495239061920104460) (lf 1008911876090413120) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 909415) (lf 130853695823982) (lf 909415) (lf 909415)) (node (lf 3539307) (lf 101166882127892) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 155655) (lf 3457393) (lf 1044931880506163220) (lf 155655)) (node (lf 125355869642884) (lf 123151745466392) (lf 8560181070686570725444) (lf 125355869642884)) (node (lf 121509793849541) (lf 8265123235300205346880) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449960551) (lf 138002266783818) (lf 7449960551) (lf 7449960551))) (node (node (lf 112710479093893) (lf 918820090991050763) (lf 891809493309505558) (lf 112710479093893)) (node (lf 1466419) (lf 1035913683047972892) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 123151745466452) (lf 6107619411) (lf 6107619411)) (node (lf 141303956185273) (lf 720658405899026440) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237015) (lf 109956800512011) (lf 8560181050895361425440) (lf 1237015)) (node (lf 175926223028256) (lf 981879283881033772) (lf 175926223028256) (lf 175926223028256)) (node (lf 193520556818464) (lf 16845766664) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326229) (lf 891820483057057800) (lf 3326229) (lf 3326229))) (node (node (lf 1826975) (lf 900814488306286616) (lf 1044936280029069354) (lf 1826975)) (node (lf 127007083520195) (lf 1117012562409111604) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108608643271) (lf 1130534358420930582) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227975) (lf 8781415867995595816972) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 3375485) (lf 8191237155624174780436) (lf 1597587)) (node (lf 58827026571307) (lf 1117018059967332376) (lf 1071975471858434118) (lf 58827026571307)) (node (lf 1695823) (lf 9150503904843137646664) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 1130517868967493702) (lf 958547) (lf 958547))) (node (node (lf 1695903) (lf 864785690750451723) (lf 7453367393773962166294) (lf 1695903)) (node (lf 12819308711) (lf 1026906484061798428) (lf 12819308711) (lf 12819308711)) (node (lf 12618104422856248672326) (lf 1117018059967332436) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105581) (lf 891800691847462920) (lf 2105581) (lf 2105581))) (node (node (lf 1261025489527668744) (lf 123154362794068) (lf 1071953479344177188) (lf 1261025489527668744)) (node (lf 7121298999747529801888) (lf 1008908577555300404) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141302345375905) (lf 1103463281961631756) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178785) (lf 1044949469739221000) (lf 3178785) (lf 3178785))) (node (node (lf 87045020344130017658339344) (lf 123151745187864) (lf 999906881227702340) (lf 87045020344130017658339344)) (node (lf 57729259970569) (lf 7527172404258653405242) (lf 57729259970569) (lf 57729259970569)) (node (lf 8781695141208057757862) (lf 1130496975964553252) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244369) (lf 7674737324360576057356) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221601413) (lf 9060401163) (lf 1044953870738718740) (lf 13221601413)) (node (lf 1351104630041640972) (lf 85767678754844) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966972619) (lf 981894677043822664) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 138004682965102) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 119852807651339) (lf 8781650060673777647638) (lf 1204243)) (node (lf 16711688377) (lf 8412553061706957799468) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066955) (lf 1117019159478976598) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249018049) (lf 118758396182536) (lf 17249018049) (lf 17249018049))) (node (node (lf 156132798865428) (lf 1008926169741606923) (lf 891809494383247398) (lf 156132798865428)) (node (lf 14161633475) (lf 109956934729780) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 1103473178103300116) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 7231790286609372577804) (lf 3309867) (lf 3309867))) (node (node (lf 1335331) (lf 918839882200645656) (lf 936856486981271620) (lf 1335331)) (node (lf 8560262142083443769540) (lf 1035930175722405946) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047258185) (lf 1103490771497566246) (lf 7047258185) (lf 7047258185)) (node (lf 3490139) (lf 6051252713483388846100) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4899151881) (lf 9060401176) (lf 828752501456273430) (lf 4899151881)) (node (lf 8707655931444491223180) (lf 9150449837458353291292) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858317001) (lf 112157300277324) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147495) (lf 1044912086343319560) (lf 8121147495) (lf 8121147495))) (node (node (lf 46730922074131) (lf 102261695397899) (lf 936845490254381088) (lf 46730922074131)) (node (lf 12953559197) (lf 900814490588217388) (lf 12953559197) (lf 12953559197)) (node (lf 6376087639) (lf 1117015860944126048) (lf 6376087639) (lf 6376087639)) (node (lf 3227913) (lf 127555160834056) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638221) (lf 774704900767711256) (lf 7674728331454972461094) (lf 103914654638221)) (node (lf 125907571875973) (lf 119852807913524) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307497435301) (lf 1103472078725873686) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522875) (lf 7305631306099873546252) (lf 3522875) (lf 3522875))) (node (node (lf 1351717) (lf 1117002666804314136) (lf 122060287705182) (lf 1351717)) (node (lf 981897982156300482) (lf 8412634137495366893632) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1630363545428901930) (lf 134703329181764) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506533) (lf 8560027921910960783380) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286739) (lf 3359091) (lf 891813891221798932) (lf 286739)) (node (lf 6912598055) (lf 136347495612440) (lf 999917877686157380) (lf 6912598055)) (node (lf 130306155323589) (lf 9150566950839874437184) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040902862) (lf 138004280049768) (lf 16040902862) (lf 16040902862))) (node (node (lf 918820095555379332) (lf 85767678558219) (lf 1044931880640380950) (lf 918820095555379332)) (node (lf 1532083) (lf 1026906483659030556) (lf 1532083) (lf 1532083)) (node (lf 6107586579) (lf 136347495612500) (lf 6107586579) (lf 6107586579)) (node (lf 9445854497302812360888) (lf 101165136265224) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 84023517438318590189256710) (lf 1026930672914726923) (lf 8560289137286418513952) (lf 84023517438318590189256710)) (node (lf 106115691389105) (lf 1008900881645305900) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025212113) (lf 138001863180296) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277079) (lf 999906875724562440) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 1008900880973791256) (lf 108864000622662) (lf 1318945)) (node (lf 1035937878814244998) (lf 1117015860944044084) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805324288199) (lf 138000521756704) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424585) (lf 909823891147931660) (lf 3424585) (lf 3424585)))) (node (node (node (lf 872488965) (lf 3473789) (lf 972886381095862292) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 7084324429206577840156) (lf 8191291228506517274698) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 1026930672914825288) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 1130534361642156102) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 94563771711499) (lf 8781532967083465801750) (lf 2214731789)) (node (lf 16577405095) (lf 1116978477548781596) (lf 16577405095) (lf 16577405095)) (node (lf 15034163400) (lf 1008926169741606998) (lf 15034163400) (lf 15034163400)) (node (lf 2007261) (lf 1044923081459761160) (lf 2007261) (lf 2007261))) (node (node (lf 12550643859) (lf 7114227723) (lf 999900283352629284) (lf 12550643859)) (node (lf 9445602264933327044768) (lf 900825483422728244) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9445746397716005126304) (lf 134701986709516) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326241) (lf 130856380121096) (lf 3326241) (lf 3326241))) (node (node (lf 106113677910173) (lf 136347495333912) (lf 1044943977013116998) (lf 106113677910173)) (node (lf 12101532530700077023240) (lf 900822187169611834) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1908841) (lf 138001058660388) (lf 1908841) (lf 1908841)) (node (lf 3424597) (lf 8560199054298754662412) (lf 3424597) (lf 3424597)))) (node (node (node (lf 882795696851353733) (lf 94567060045848) (lf 8781695095570539806740) (lf 882795696851353733)) (node (lf 130304007577771) (lf 1035913683047710748) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040845519) (lf 9150611991234194735176) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 1130534363923857512) (lf 1859795) (lf 1859795))) (node (node (lf 3422740499) (lf 7113965575) (lf 7674584212968361459744) (lf 3422740499)) (node (lf 172627486793770) (lf 7379562415175108132908) (lf 172627486793770) (lf 172627486793770)) (node (lf 9224371956933029675210) (lf 1008926170412744794) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 101166478606344) (lf 3195139) (lf 3195139))) (node (node (lf 10805813397) (lf 1035951068658057312) (lf 1044931881714122790) (lf 10805813397)) (node (lf 46734412161093) (lf 1035937872303685684) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139018789) (lf 1103486372243030036) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522861) (lf 972858892767887372) (lf 3522861) (lf 3522861))) (node (node (lf 3422871587) (lf 1008911876090232856) (lf 1071964475802632260) (lf 3422871587)) (node (lf 1044953874766045382) (lf 9150566947541339553850) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 8121032777) (lf 138000521838634) (lf 8121032777) (lf 8121032777)) (node (lf 3342687) (lf 7231844334202947633172) (lf 3342687) (lf 3342687)))) (node (node (node (lf 614411) (lf 126452897726488) (lf 8560027923010472411158) (lf 614411)) (node (lf 3154468903) (lf 8486403079600620503068) (lf 3154468903) (lf 3154468903)) (node (lf 114912724066449) (lf 8486484170782192386124) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986798679) (lf 747678904554258440) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190542357) (lf 918839882200645643) (lf 891813892027105312) (lf 46731190542357)) (node (lf 4362592303) (lf 1008900880974118956) (lf 4362592303) (lf 4362592303)) (node (lf 105784551419033653416149022) (lf 81371712356360) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195149) (lf 108863999754248) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 900805692213133336) (lf 972891879862042662) (lf 2214846487)) (node (lf 8412634141899923931268) (lf 7114227764) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 138000521674774) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 7453223273088327909388) (lf 3408193) (lf 3408193))) (node (node (lf 3557138469) (lf 1008918473160097816) (lf 1071978769453793374) (lf 3557138469)) (node (lf 119860593516738) (lf 981890277923520576) (lf 119860593516738) (lf 119860593516738)) (node (lf 15906676909) (lf 134704134488144) (lf 15906676909) (lf 15906676909)) (node (lf 3424615) (lf 7674593213570546450452) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1044936278552674324) (lf 1106053)) (node (lf 2617548809) (lf 119853881704472) (lf 7674755370644922777670) (lf 2617548809)) (node (lf 121509793800333) (lf 8486529200181396406336) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449944145) (lf 1130514569895690302) (lf 7449944145) (lf 7449944145))) (node (node (lf 385041) (lf 1026906486007955484) (lf 891813891356016662) (lf 385041)) (node (lf 12550824083) (lf 8412697168098940895260) (lf 12550824083) (lf 12550824083)) (node (lf 1531287650685304900) (lf 119853881704532) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056411) (lf 118757322309640) (lf 2056411) (lf 2056411))) (node (node (lf 86871553228934) (lf 981896874993221643) (lf 972868789983297572) (lf 86871553228934)) (node (lf 141300197744801) (lf 1035922479409578028) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345490641) (lf 138002668584968) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424537) (lf 118760543928328) (lf 3424537) (lf 3424537))) (node (node (lf 53328528777241) (lf 1116987273641295896) (lf 122058140155998) (lf 53328528777241)) (node (lf 44535120453701) (lf 126450951569460) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526567) (lf 936836691275677728) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195211) (lf 882806691430170636) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 972888580119150612) (lf 1409392645)) (node (lf 12483657899) (lf 8412490002516081475612) (lf 8560289163674697580624) (lf 12483657899)) (node (lf 6375989319) (lf 981894675970048072) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 1130525565817438282) (lf 2023669) (lf 2023669))) (node (node (lf 5436088337) (lf 102263641554996) (lf 8560181045397803286550) (lf 5436088337)) (node (lf 12819161239) (lf 94563637559340) (lf 12819161239) (lf 12819161239)) (node (lf 136354476007624) (lf 1026943867054456918) (lf 136354476007624) (lf 136354476007624)) (node (lf 1810621) (lf 936838887815544840) (lf 1810621) (lf 1810621))) (node (node (lf 102265185861778) (lf 119852807929867) (lf 8560172045895129923620) (lf 102265185861778)) (node (lf 5033746499) (lf 981890277923356724) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 1130517865075179532) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 5534689831825006821388) (lf 3309863) (lf 3309863))) (node (node (lf 123705863938193) (lf 102260353220632) (lf 122060287639646) (lf 123705863938193)) (node (lf 128106595147973) (lf 9150503897146556252218) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274569) (lf 1130534359360454692) (lf 7047274569) (lf 7047274569)) (node (lf 3359063) (lf 792716007721582612) (lf 3359063) (lf 3359063)))) (node (node (node (lf 319495) (lf 102258473893899) (lf 828750302432985110) (lf 319495)) (node (lf 97318390243469) (lf 837755298235498524) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465225) (lf 1008918473160163404) (lf 5436465225) (lf 5436465225)) (node (lf 991349) (lf 747674506507681800) (lf 991349) (lf 991349))) (node (node (lf 12013707411) (lf 864793387331960843) (lf 828753601639006240) (lf 12013707411)) (node (lf 105015911276715) (lf 8265006130714777223212) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305037) (lf 9150612001129799385178) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 118758664650760) (lf 3318163) (lf 3318163))) (node (node (lf 10537312397) (lf 1117015860944044043) (lf 891813892429758502) (lf 10537312397)) (node (lf 97926090784102505085681668) (lf 112155958018100) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134604253569890156580) (lf 1130512368053829652) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473717) (lf 6272568601973985820684) (lf 3473717) (lf 3473717))) (node (node (lf 12013838499) (lf 1116998268757737496) (lf 1044943977549987910) (lf 12013838499)) (node (lf 58829979623499) (lf 1116994970223198266) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835899593) (lf 1130517867088445482) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490145) (lf 8191075026037589147668) (lf 3490145) (lf 3490145)))) (node (node (node (lf 42334217805837) (lf 136348502523928) (lf 972868789043773462) (lf 42334217805837)) (node (lf 7449468967) (lf 8412634117704157593628) (lf 7449468967) (lf 7449468967)) (node (lf 8265082710607389065360) (lf 1008918473831350348) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2039929) (lf 882786895388639240) (lf 2039929) (lf 2039929))) (node (node (lf 83418980732527781374738436) (lf 105558888153099) (lf 7305766425083811184672) (lf 83418980732527781374738436)) (node (lf 11732417495893935505438) (lf 1116987273641623596) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1008928926708908190) (lf 134700240912392) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162383) (lf 122058139484168) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 1008892084880637976) (lf 8781695105466144456742) (lf 6375596055)) (node (lf 1630279) (lf 125351037157428) (lf 1630279) (lf 1630279)) (node (lf 61029942616103) (lf 1103489670912180246) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522881) (lf 7305658327697637818380) (lf 3522881) (lf 3522881))) (node (node (lf 55528357404677) (lf 5772050456) (lf 8191237178713918963774) (lf 55528357404677)) (node (lf 42336231399437) (lf 105560230494272) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960551) (lf 138003608895582) (lf 7449960551) (lf 7449960551)) (node (lf 3441003) (lf 8781397857995132813332) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 7305793440084505690132) (lf 1204359)) (node (lf 162734700544036) (lf 123152416636952) (lf 8191291226307494019142) (lf 162734700544036)) (node (lf 8707800064226900869260) (lf 918844280918343752) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 202317522337872) (lf 1103496271069052996) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1302673) (lf 1116978478555529244) (lf 1071957876451164182) (lf 1302673)) (node (lf 1387172460461588500) (lf 8412724189696705167388) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232641470535) (lf 123152416637012) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056429) (lf 747685501624123400) (lf 2056429) (lf 2056429))) (node (node (lf 18143619751945) (lf 1117004865827602443) (lf 882802294994272292) (lf 18143619751945)) (node (lf 106115288670369) (lf 918836583665713204) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709890896033) (lf 127551201411080) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440925) (lf 118760812396552) (lf 3440925) (lf 3440925))) (node (node (lf 35736342700049) (lf 112155286732824) (lf 1044939578966605886) (lf 35736342700049)) (node (lf 44535120453641) (lf 864793388674187322) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143297191) (lf 1130525562998865952) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457357) (lf 7453340366678639755276) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 8191291198819703324692) (lf 4630683653)) (node (lf 24741897609229) (lf 864776894657495068) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 109958277021768) (lf 14027448519) (lf 14027448519)) (node (lf 2007219) (lf 1130525566220091472) (lf 2007219) (lf 2007219))) (node (node (lf 11879587985) (lf 9060384820) (lf 8560226081394077073430) (lf 11879587985)) (node (lf 1107989974287270038) (lf 94565113954348) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 190221820584010) (lf 1035953265466703958) (lf 190221820584010) (lf 190221820584010)) (node (lf 210014640652350) (lf 96768163627016) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 119859250970770) (lf 9060565078) (lf 8560226089090658467876) (lf 119859250970770)) (node (lf 15235326147) (lf 105560230330420) (lf 15235326147) (lf 15235326147)) (node (lf 106993846205060452603936802) (lf 1103469879568367636) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3522857) (lf 6272559594774731063308) (lf 3522857) (lf 3522857))) (node (node (lf 1008894837821505680) (lf 1035930175722176536) (lf 1071984266475061352) (lf 1008894837821505680)) (node (lf 119311039013061) (lf 1035930175722389562) (lf 119311039013061) (lf 119311039013061)) (node (lf 8121032805) (lf 101166210785318) (lf 8121032805) (lf 8121032805)) (node (lf 3359067) (lf 7674521155976508391444) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1630343) (lf 112155286503435) (lf 972865490508840982) (lf 1630343)) (node (lf 103915460010125) (lf 864776895999770652) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448785) (lf 1117004865827668044) (lf 5436448785) (lf 5436448785)) (node (lf 2040053) (lf 891789696731021320) (lf 2040053) (lf 2040053))) (node (node (lf 14161207443) (lf 102263641784378) (lf 8191102054232423186464) (lf 14161207443)) (node (lf 12953559227) (lf 9150449846254446313516) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 8486529217773582450784) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 108863462883336) (lf 3514795) (lf 3514795))) (node (node (lf 14832345229) (lf 126450951569419) (lf 999900283486847014) (lf 14832345229)) (node (lf 125907571876035) (lf 1035940071326974004) (lf 125907571876035) (lf 125907571876035)) (node (lf 125909316706469) (lf 1130525562193559572) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391803) (lf 7453160222693544607756) (lf 3391803) (lf 3391803))) (node (node (lf 15235080355) (lf 981894675969933336) (lf 118761215950928) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 8486403099391829803072) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355080077512) (lf 16443179184) (lf 136355080077512) (lf 136355080077512)) (node (lf 3375461) (lf 7305649324896429572116) (lf 3375461) (lf 3375461)))) (node (node (node (lf 86321394720901) (lf 85770967089180) (lf 972870988067061782) (lf 86321394720901)) (node (lf 12886352044) (lf 85767679016988) (lf 12886352044) (lf 12886352044)) (node (lf 1008921229187940496) (lf 9150611993433217990732) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303956300009) (lf 118757188075528) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10470203538) (lf 1035933476472012864) (lf 8781532972581023940640) (lf 10470203538)) (node (lf 105565935583390) (lf 94565114232876) (lf 105565935583390) (lf 105565935583390)) (node (lf 122610177917086) (lf 134701180551176) (lf 122610177917086) (lf 122610177917086)) (node (lf 3293455) (lf 891817184522125320) (lf 3293455) (lf 3293455))) (node (node (lf 12819112095) (lf 1116978477548142616) (lf 1044931881982558250) (lf 12819112095)) (node (lf 98530627489893313900199942) (lf 1008926169741606964) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808136231) (lf 1130517865746268182) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227973) (lf 7305676342096147333132) (lf 3227973) (lf 3227973))) (node (node (lf 125355869642914) (lf 126450682986520) (lf 8560226103384309628990) (lf 125355869642914)) (node (lf 1495237412451287052) (lf 1026926274868330560) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7449927759) (lf 134706147754094) (lf 7449927759) (lf 7449927759)) (node (lf 3285391) (lf 891809493175287828) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p38152 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c34c93c1023e047469e93891ade4ddc06a82c5027e027c98a827d276e09aa9e0c2070d2e1a646c78d650236350406a93bf827e4ef604f8284a74b02ec9d253bb8d160b229dcc7a90ed61bd29d4c69927510e2e02f843f06720e2a9dbc04902014ed605d825704f94ece05f8284a7631ffc3a2823088ff1994271847ea67f02ec12b933ea75f4e343b853ad8d3227044ea93ab85da4d3a9d4c9c105da27529d3c97d135a2dbc0778a5092fb25f407680f1151125f650080f312f94e76103939ca74b095c140467b8cf64e8e34d8819105620a29d0c7570e7b202439e52ef81364bbc034539f8d421a749b9852ea73b029c0c38d8327371aec3088d86a733199433d53978d2e1a6409f813b0d461a84012801901aa07f412b816aa72b20e49c9c82b0f814e4634b8b8509ce2dea9c7c3bb08f1283634b8a1709ce28329c6c81d10351bfe37f809aa717081c6ba5311a5fe4c429c4d3691a7935ce1038d72a70f1ef43ec883e8f5b20ac3d653858cba4e0e144829aa703193432082c4a5930c0c964875ca6ff19b427286c0a6fb0a2414c537b8d3208da6d5c31f262634c411f8daaa6f305ec98942078306081a9bbc6970d324dda699c6970d3200bc0188d331aa24dde06a815702794dd608e811b1a824c4c6945373888618429b8c837106a4b429b7c45d07ae38ca9b6c44f0c214dae22180a8a6d3035497d536783a607f29a7c65d269d4d966ca816f1af94d3e144934ea6c705b46c6816f040e35aa9b0c23101364c2c3a0535f831a13fa9aec6971baa4aa46e9535b839a15fc1084733902a1cca9accd6b1a92340c9abc11b02194d5639586e7902a1b9a9a9c05502194d4602a809b263e044a9a7c29903be0b329a6c8370eb94d2e060852303854d26326864125fa0b029a3c8250ddd4d1637086c0a687195c37092d0a683491c3ef533f808a0232398c731104a1d0299ec1b906614cc62259330a6771bdc41186ec8e6f10f439b46d98f1a026c36c8700a6731bec04d533781360e0437d9335902a1e1a39bc6970e6d4cce19b84a307094cc634b84fea65f009411d532da626363a995d2a91c594ca6386810ca64f10f40545325a63e026a991d31d01354c8640a870ca63f1c3440a86faa63b1bf494c810ca63701140fe531990461c22977d2ef0dc54c5e1538de09b6b17f458b4db19b6234041cd8db4a62b1a6496bc1db047536de96b8db6a5ef0c040d34e1383e632da6dbce131b6e372c10b8d249c274bdc70982571c014c4e0a89302a5ef061470993110d324bdc17f53118d461a7c34c8269261f09b40ea823aa61b111c27f478390461e0a985c8250df14bfe0bf869906260bfa709d2ff1c254c2639381a8a60f1a6417f80a90602109c0d3809b260b4bbc39353038d321a5c09d53018c9a190402d805d05814bfe34c8e01061e0bfc04f827ca5fb1a640bf831105fd4bee0c292d88e6b1c3c3ff8734a5f31c2441186e2a5ef0c3c7094737880a0faa36bc6d70e6d4bd641c87f590561fd2979c0bb0501081e34c869725e107fe0ff801b040d4bc606d813ea5df208c37b52ed8d2e10dc2198e3b9c5e4aa471d52eb80ba074c10a52e9907a201e30d86dd8dba201a973c6790db7206c36d88050c354b969248678a5c7017c19c838ea5c3007496fc02903f94b7633592db8d7e1b8641a86e1104f209c34d52d98d321a5c09f524b8cca492a96bc2a71c254b0605382fe88ff11842e4847e83bf4b043ae41dd83ba077c32a52d5832e141a969c08308494b4633286c0a5774aec3ae475390561d4a967c65b09061262966c66f06f6129a965c6730cbe1b1c16386908dbf1f5c36f877506094b26370876ca58f141c32d84830faa1ebc24c52c58a0a4b0e3d6882b0fa54b0641b8750a51b0a6c3aac69b251a1d5233ec6570cf94afe38f87af903a1eba38cc6df0e314af63d587bf906e1efa95dc837102d1ede41b87b6a56b4ad432a52b98e3e4ade40e8754a56b0094013854aa4cf192431d9266a5670b9c35c52b18d7a186441a8837100111fe33c8505103620743ea447588ea028423f52af8cb6120c24b52ad8032009c1b652ab83aa08d2293c3410a4d4aa6222834107dd4a9e791839d1e2d4a9607d802504054a8e04f80a109ed4a8617286b8a53f028405381bea53b017c1c5529b8f124a663ff870ea52f0e3494ac5870b1e1952949c0a500554a4632c8559251f1a6c3f1928d903a20b20ecc1d703b21952945c05f088a0e2a944c68b096d4a1e22780a8a50b135c2105283830213da940c6710d2549fe0138102838b135c21241c1838a027c0e0469589561a5293ec5f10d7149ee32f8694a4f3146493bc44108f949d605f8282a4e702fc938c31f0509149e22283e68a3f149c28f86b8a4df145c28786b889f3110423e809f09f513d627c80a709e949b60c08519088213ea935c69b060620a4415876ea4d3136c17486b8a4cf0b9c932c4db0d71498e1eb84bb24c31a6c3df8837104d497e1eb85e6a4bb195c33d855310321f8641587e0a4b7090c92cc69b0e9a202441752578c9618f42f8925589ae1ae2929c6530c8a060c0c282be89d313a426184350d7949461eb84c0a49f11ac23980a8a49b195c33285a90b5a16bc2fa924b8cf61afc924c817248f20dc41a52458cae19a433e524381c604e2920c4e1090e12ea33cc6570cf148fe22d846118f1) (ReplayFast.packedGroup 6 0x1b4035806f1b1a34b46ea935d0e6e128c2978dd70a0624ea31cd3151aea05ec0c2816d00a618e46e88d8d01660474384809b0df61bbc40a800326511c2698a80a704f218446ee46ef9aea05ec98a8d8d023a02cc69c816d013e014c34b86990dee1bec41188150dda1c9c386810d2706031c180813d1b9e050413e8e2d047a01e231ccd7502f60614103816d00a61a5c34c86390dde1d7408e8d931a563504138802f01aa026c09e86f70282208c3768079047a08fc3848d8a8ddf18e46ba818502da014c37780031a66043413893248ddf18e469c8d75030a05b405380a300a61a5c34c86ef027a009401380c707de043438787ff0dfa1e2404d827104e6085470b8e1d0ae6167c9998e148c7302b431c46ef82f61bbc9cc81850dde392c0a08d391aea05ec0b6805301361bdc37d8823102a1c9c38681111abe363a725c2711bc91bbe0a08d39030a05b405380530dde18e4716809b04e209cc3088e1c9c5b35d40bd816d00a61bdc37d8823102a1c9c386810d022203246958d5f89ca06a2695cd2b26ee350231cc06302f6029c05980b51b3234ac39b86391b291bbe0a0931500c605ec0b6805300e202b4377823d044e08fc04d86f710461c9c97b870983a61c240fe46ef815a34e46ba818502da029c051805300f2204c37886ef072a2054412870d0df2044404d84a304e209cc70a8e1d0b3e0e4269cd3151aea05ec0c3818502da027c02986970d32386c6cf8dd90166047403682711c5a026c37b86fb1046205437687270e1a4e0c0868301018e000c0648df7027a357c13e814126ee08f403c8d389c5b061c0538697276238dc9548e2d0872184472553b1814e10c421a8e2d1c964eb62cf8614a753014c01a83a700d14bb621d861125d94e6e13c8ddc8c73178431c4d75840e061c6c181851aea029c9cd539f86020a129cec0a70b1a18529ccc0b31b1d4e0e0b680530d2e1a6408e810d034e031c9c1530581364c140d65391847a09f29c1c14102794bde0b6809f0d461a7c1358d8b25ee09f2985c01501364c2c36747478f9a1d1a9bac05b022e062415e536781a64cee02d818b022d4b4607780ed164135be02d80d31add1dfe40a877e9b5707541344da780b635be0be81168f1b1dac3c64d69861e0a126a2c699049a08da583c0d302012b2e99d809a84a3011412881d503f9287e37c809a941b4ebc184475d82361d724bec30f058921ce153832c906b01249b3481380a602b4409481b82363532409c07900d21f0637386f08e7b121c27084bc8a7f1a6417ac18505fd08be036822e80c7018c17a853e843f087c39e881e85eb081c351864d0c821a7c0bd931326220bd415f475f8cae4e623a0d2d901aa05aa031c74100c636bc10380630e8235a429f86970d3205ec09d814f1a8a046c0bd937b1b4e26b44ca8dab27591d0638481fd040e1934320802503a64bec16247098d461a8434b869900320124022813d09d304fc0bd816a85eb0b1498a927304d1018e031853e83d30bb41814063843a1d0432b9399103620743b881e7040e063c0bd870925b24c4c01287dd26f6018c0f78309167e36ac18f8dce80c7079c0bd931325b200943ee86970d3208743a086572732205c41b8835103220ac3e0875f0cca00cc0298abf160e22cc56581e905120b3416882f505e608c4274806313291d060f382070d3214fc0c7817b25b24c4c01287090e8207bc3ee8acb163616ec1638adc8fbb1a8c34f86990e8b08ec13547418d322e6c5959391058e2cfc18482ed0ede1ddc41587790ebe2104166862d0d811c263268641057e4bfc6f045bb85da16ea274c7430e82205441286d10df2026c274848d091e00522ddc28925920b3229fc7450a7e06140c380a70b76364c6cf86bb0c7318446d245bb830a04749ce938a8a7f1d140c3818502da283431c82c70602081c34b8a17135a28ac439853f2716360c27186bb143e4e7c6c3453f8166199434c89c10512197434b8709018e004400780d1019204f49c181410eb6069c3bc872b1042204c40a93990c6a1f742e285bb0a7d1c260598697142e1a64029810d0e12208c3938db1035a0504271813d01aa25f46af48738d2e285c6c98d9f09c61aec50f939f1b491d165068639058e0c0402982070d2e1934320869902764b640a080c701aa34f44e08873135a28ac1448d6f1b623504968810d0e1e4dd43ff80970e8a363c1879397058a362c0f481ef262a08c46c652d182ee05d496882cd10724e26415875ea6eb00c432e80530e12208c37180690b9f173c980d3a3273120a641588290d3536c602980b302de069c08693210e5535be50686391a7a26b443986991382081c6b280b31ade081c6b286970d3204ec0a083010c9a19041879397058a4e2c6b4817105e607a40f79315034e35ac9d8872c9a7b1a8c34b869902761a8496c80d502d601c41038d3c8c73283410386a30d421a5c32686410d3a1a6419882bf26d2061409d939702d601c431c8d3da6ea34f43aec11f1ac918e605d864d0c82081c15f930105824bec0128215004e006434b8699030a04ec31c82eb0d3a27044d68289059a1d7441b8817271228ac34785d50ba2164c4f28a25050207cc045836f1b614e2632e9399043a36ba506d38927522754181869913821dbc3bb882b0ef21d7c42082cd0c5a28343605389840e1a8c34b864d0c82)) (q (ReplayFast.packedGroup 6 0x4fac22180a50e1e08542b98bb49a67392c6e74bb59a8a37c2387c3d9088637c46f6842707b24f3422793eb088635021ecc0630c72014c34b869907b21c3c9c58e1d027e34cc01380d51aa2046c5da806d04e6178470b92a907de3854213843d088e34dc70c8e1b073e05dc9774bb59ba21c3e31c870f0f0f1a8c35086970d323662387c3d900c618e434b870f0f0e4fac5e193151b8a2ed472193e90bc23564711843f1c652ed61ec9315040e1a5c34c8639027e031c98181410f0e109c3268641057e2ed49cd8d371c7e35fc6eb84a300da4d425dac0a100c649cc14283011abe35842f08bb49ac3361c6c58da49abf35ac6c58d8c9ab34aa49cd8e268f0f018c31c86970d3211049e784471c6604fc2f080250476375a387c427014a0f6431c80530d2e1a6405a870f1afa4fac3c393151b8a081c09f8025018e035410a8d59262a37149f580b508a6109c031805308a2164c6af806d01361bdc41186e31ac2178430b8e389ac302d40298d871ac2393c018811b075201a26afcddd0c2e376a3c3c70f1afa4fac1ec8d5f0f0d35f6031863927a64cc42238dd30bc2388a3c3c0b5084e18e402986970d32081c09f8025018e035411d87871ab30f4c954935d1af6355c0368d4982364c8a3c3c42700c6014c3c3806d01361bec40a870d1a9217846be93571ab135260298d8726ae35823c3c42700a64fbc037809b263e4d62387c0a507b2018c31c86970d32081c09f802501aa08ec6e28bc3042a15cc3c384470e1e35161cf80b5084e014c36c93ef1afa3564036803102364bba3c3c64d0c820f641038bc3014a1a5c34c8639027e009410a82bf0ae608ec6e2839f016a109c02993eb265601b404d86f70df6208c40a86e30f0e0e0400292731a7a01a25e1c20727011c3e0ba8d871afa17846b543d98c721a8c35086970d324dcc69b83d91c324c0c09f801f01aa363c9c586970d3218e409f80d51aa2046c6998053084e1124227844d1c2e386c70a833727e50f6630883d926e634dc31c86970d32109c224844f27d6351438793e51c66081c09f806f1afe031c2518bc305e64d426a2c44f27d6113421393731a6e18e402986970d32374c0368271040e04fc04d8d7b018e035437d8d57102a046c994470f889e4fac224842726e634dc31c86970d321c3c9f78e3700da09c46a2470f9b724c5422793eb084e02949b98d370c72014c34b8699040e04fc01280c701aa08542b993c10db21e2413887ff1bb235ac6a4870f094638b26dcc44f27d6112421393731a6e18e434b86991b7237249f78e3704ea01b46a24db9889e4fac21386390d2e1a6409f802504764c4c13882751b714c4e9b98d419a6e4f9a1ecd3731a6e18e435186a10d2e1a646a08e19260604fc00f80d51b1e4e2c34b86990c7204fc06a8d51023634cc0318053084e1124227844d1c2e386c1ec8e149b334c0c09f801f01aa363e9fb80a89a834dcc69b8d410c2134de31c80b3015a02d46cc93131a6d350622793eb089a11242138d4104e201b49b9863900a61a5c34c809b0df6205438693b11b1e4f94103813f1afe031c06a84a31c5a356a9d8c63900a61a5c34c8207027e35ec06380d526ae355a6c7c63900a61a5c34c93e71c6e081c09f8d7d018e03542518e2d1ab13516103813f1afa031c6c74d41a6e618e435186a10d2e1a646a293b1262a375c6a09303027e03549fa93d927ef02ec05f816aa7eb081c6b586970d3218e409f80d51a92046c018806300a61124227844d27de37646e983d987b24fce1cf84a300d20dfc9f8c7830dc5374631c86970d324fb46e853b18c223514224844f089a4fc46e993ef27d609d49d84d45815a02d46a253b180de109c029809b0df620543c393e727ca4ec410393331afd374e31c86970d324fb46e953f18c721a5c34c93ed1b714fbe31c86970d3237549f6d32f027d4fae0ba8179040e360a9f3d3b10db3014c03786d927814f5640687790eee0c2271dc3f108f1364e6c98e009b7b09bc6de4d41884e1a5c215842f0852350471d84fb275a4f547114e43a7ce390c21f8e2ea7d3375c21f8dd2a7cf110c2268e26a7cb113c2218e3e9967139465953e3884e18429f0c0c301514f7e3c28797904a1e5a6a0c697085a10a46a053dd81364c7c08753db81361bdc37d8823102a1b8c3c38069000a0dfa6cac69707dd2ed66ca8d8b1af92ece5da860717654f6602e80a89a8b34dc6a28dd6a7af0e9423253d58d2e0fbc19d802307d61a7c9cd80a9017607129e9c44b089e38ba9e8c0a105014f3e220844f1c854f3613a8dbca797113c27f53c9a7924e6c97f8d98a7371a5c21e80c327360fba70ecdb71c394f2669887371be14f1e017807c9c0f02cc70353c581420a129e0c42900a60cdc9e053c380a64f061cf8380a76315cc3064d31815a34c29cdc0230151381e6ca92fd1c0d4e662248610a70702e405453778a4611f2995cdd11bb21aec6ee47018e02026a97bc8150da138ee34b8e3aa5db49cc15f4e2d8236043a6fbc053023a043a6e5c09f05013716138939a9b631b9c3d34d938d7637da6c7c4a326a1362e08e8db09aeb1bdc04d4d5f9abe09dc13c8dc49abf372c13a8e1c9a834cac71b4d39877211f2695c33906d91d7602480fa8e13029c30846398c9a19041038185058a35d40bd8187014e4c5469c86ef25da18e2377c6a10d3a) (q (ReplayFast.packedGroup 6 0x20c600e927e8a7f01ac29f482f80be4a5a36cc4310db120ae05a93d68ddf137c377482580b24d6a411c4332665204e0358812903b0124952410d82de0432386c05f0e1920560b78df6901310ac9e147ff80d64f1a3fcc04903f91a5632f869480d3014c03445558cb215522abc6590aad01f6035807c846301b4118438180b20e0203cc06b00f10f7603783dc86ff01641bf438580b20e121c1c0590705084602b821082270154089410f80aa043a088c05502210f6e03783da80f701ac03d47ef88ba0fea14ec65d05390a6e32e829a853f197414f449d8cb6127224dc65b0935126632d84988533197414c43df80de0f7a24bc65b092d156632c85588aa319642a845538cb2154a3f1c81d0fdd1eee40e87ba8f1f20743c7473b903a1cea38bc81d0e2d1f6640e87e28e9720ac3a546d1902a1b42382c8150e091e564118d748d9b208c366477990461e523bbc7790eed1d9e3bc87668eb71de43ad474f8ef21d3a39fc7790e7d1c963bc87248e371de438d47d78fb21f5a3e3c7d90f8d1ef63ec87bc8f671f643d947a18fb21e823c9c7d90f251c8e3ec87228fe720243fc47f190121fc23cfc8090f3d1e4640487908fcb20243f246d5906e1b523f5c8370fe51f3e41b87ea8ed71dac3e747a98ed61ea23c0c76b0f011f2e3ff87ca8e5b1ffc39646cf904a1b3a3bec8250ef91a6e419869a905b20c434d4811905e1a6a407c82d0d3518d640886348dab203c31a40158daa0052369c6d300291b4636880148d9f1b3c00a46cd8d9a00526abc65d26f9354632f92809a93030493c456b8cc215aa10ac05d04291a3632f868c899f1a5c267438d80be0e3208bc05b022d15a633085688ae319842b8456d8cc215b22b7c6610add1a3e32f868e8d27197c34946918cbe1a4216ec69905b90e3e02f838e8723017c1c84d4586824a2a692c0631a4934760318d1c9a37018c68d4d1780c6345a68ac0631a29344e0318d129a1f018c6874cf980c633e2679c06319e5348e0318d229a7b17b435c4d37882211e2699c7570e9b20243a64d318be2106a686c56506dd340e29181c09a030584021810499fb060428a81be8727017c1c94bc38a2a2ed60c084fc8f9b4a7c27e4769818211e2197c7cd0ed10c9e19786ab064d1e6e3b5879a8e1f342c04d8699061e4ef417f409b8136206a086c0c90232043204dc2070c9a1904976809b0e1d26e613586f981760a1231cc02706e5026e5e1805d00c634544dc8d25013618e41ecc1870df5026e03193151a0610d4138820719f2015467e817100de0f6404d86f9104a1b3c031820719f2015403786970d321aec68e8187266204fc9cb8d13018e0354680833719e6072c01e80149373018c67e817100de4c5402e86970d32260c9b98bb5137215cc30a8215014e009409f4d0b80c6342a683c17d01512ed62c6860c9597074c10149b980c6340c1ec8d171a26348c138842900b20cdc1ce9336930711349d642378d461a7c34c930f046d1bf637e809a9037018c683470f80c63432386c0c3087e02a237dc0c30def110405446398d7634722fdc01525ee1bc229fcacb00f90f660318cfd016e345a113cd0300c71a6431c83d905fe0c04113806325fe14fc223878680c7018c98b83d8844f018c1ec931707b2018c31c8699056e0bfc180931525fe1e1c113853f089e36da031c3d90c721a5c34c8063040e04fc01383ef088e0bfc9a483010a7d018e31c86970d3204fc012823b0e1e018c2fd8d30844f089c03193630bc24d922fdc3d90c72081c34b869905fe4d2418093cb0a7f1a5c34c8639027e031c9818141040e089c29f8d8b02ee367a29fcd6502e6360a113c3d9044e14fc2fd931707b2089c29f85fb0c721a6415b82ff06024c5434b92ff260604fc37b87870282031c2248d5f04e636da29fc3d90c7202cc05a93c8844f0f6403186390d2e1a6429f931505fe0c0415b82271a6e381c981813f176a050406392ff26e6357c2f08db6844f0f6429f82b7262a1bec98b86970d3218e409f80c7260605041ec936905fe0c0403186a30d421a7497f87871a7a357c0b582730456089c6db89b913064dcc227808b0a5e26cc9b789ba8df70f6429f86390d320a9c17f805d00a61a8c34b869d260604fc9b480c70dee0cc40da80a9084e1bec04d806d00de4fba37dc3d9054e014c37d88150e1a34cc40d810c9a670f641538d728def1a5c34c8639027e031c981814107b20adc17f8301262a017402992ff0f0e34f46af80a1084e01b4983809b1a66359229fc3d90c9a19042fd8207176a14fc18782c08bf70f6431c86970c9a190434c85fb05fe0c041039303027e4d241608141004a031c187823b1b7a357a2fdc6f707b2018c6a285fb1b6d35169f186f78d2e1a6431c813f018e00949818141040e0f6402982ff269208ec1808d3d1abe01b404d86f70df6208c40a87270e1a069c0868d648e1f0f6431c864d0c821a6417f830f040e0b021ecc3d90e1e37926a0c0531a66026a387c3d90e1e4e6434b86390d3204fc01383ef088e364a699c05326391c3e3878bc3262a0f640318d319bda373c2f08e008e1f1c3c3084bb58c7202cc9968d308e1f0f6431c80530d2e1a642138443089e113469b93eb040e04fc01280c701aa08ec699870f1c4635ec6ab806f1a911c3e1ec86990d2e18e409f8025047634cc06a8207089e) (ReplayFast.packedGroup 6 0x15a2a81c1f10ab13d8622d86189eb7540c7b083f31eb5540e1fa83f7215154061378794a9ff51e428354fd88da14caa7dd2470d7d18d631a94f98f66125aa7bc7b30c6953d61eb9240a9e7136c21054f1903253be3a99384a9db0a6ca75c75b104219f2a74c7e50ead50f6a1e869aa9cf1d546ab54e590321d4c6ab54e38cae4fbaa70c5390aa5537e1eb85e2a9bb170c2a954db87ae12eaa6cc4850931535e24c94d58536534e3ad87b4a9a307bc9a754cf890e4942a66c81129971b7430c54c98fe61d8aa63c8071021531640887e50aa1530e3f985e4a9834fec2f254bf90221b7430e54bd84b20a02a5dc289251952e627184bc8f8300bc03487c10ffd52de36e8810a81b503440754b5a862125aa59c6b7066119ee32b867aa963076c10a54afa75252b697c9352a5bb181c96e41e183c2078c32a54aba7261f4c28354a9a86a0ba404754a789fa027c23d53dfa7be0f7aa52c0c308f54c2619c9308a9470c7c13e54a180de10cc3ca549f84ea05e499c549d81760934048549b830a0b6409b54998cd61afaa4bc4d708121ae2a4ac31f04fd524e05f81810151524680883a52019523e29184aea91b11341c8548b887e11e2a44c24b290f075411c5371a6e2205aa42c4850979155e29c8556a907013471b548187ea0fcc7a3547f8dba207a9bed37d06fd40de81b947f0236430c2f0907ea8ff3fec2f09048a72b4e5425e547d8236422aa3dc02f07ea01eaa3cc7d7105951de070813ea8eb0ce40238419012217bc1b953dd80aa4f72a39c04d0055072e0e5823f045d51c62a3946f8cea1952992c16f264a0442a36c5e528d70bac11282dca8d31f1c41f87c50fe617e42f194678c521af2a32c25d28c702ec0485461a56e1dc2a2fc2f9051e0b72a2ec4db011605aaa2dc5cb0b862e52a2cc5fd28af16e430d545587e61412a29c7ab28a3491c35e53e785d64f9aa27c5370aa51f3e3e787dea88f120ca23544d89ca512e9bf850728931f5c41f5447a6fe12643d7883a820b1b1c35c40ff820a006407f54458bf21afaa21c6730d19257e3f99420925b01bc036895f28421fcc49694418cb62042a1fc0bd08f550f6392814aa87715443ec87f686eb1974408436b86d600741ba543990221b7431054378ffa1d3c1215435817a0242a19c04708160cec1b654318f6620b2a17c79f07fd50b62718506a8571eb43f085510c5e125aa14c4e70985509e24187ad092d0b3e17682ce8bcf209c3f585e6a837506ca10542590221fcc2f454238c9e15ac2b4804d067a0db23b0c761256e4e12a10c5f90bcd507e0dc832aa83b1c8c416541b8fd61e72a0cc7ad09ca505e3e98504a82b151401554138c2e1af2a08c4e3097d503e03793d3090a1f0ca06c7af0931502e332867ca813068c28554078a8a150c01554058932125c072834b02d610940c784530a15500e17086b8a75f4ebc1825401836e06c405453ff88a6063c29753fd81e6052a9fdc7f310214fe64138289269a0b429fbc28905a14fd6037806b27d54f8e037806d27c54fce32c8810a71b4e343fb53efa74619f29f5c45d07f94fa6035819d02914f969f287c2a7cf063c19553e5a71a19f29f1c5390bd14f5e36486b8a7a7121426053cf8f3e1c829e6c06f086a1e529e5c01903f94f2619c83b525394f1e023808ea7870fac1f7833b03894ec60248202a75b4d1c3c2508382f205dc841519da33a05d484646f78302030437b529b80aa128c411929b02254e6e01b8055015e4e6c08693190dd94e6e0a18078a72f1984101538b89b205aa9c0c03507360e049bed3f100d14dbe8d59369873646929b2c4d109ae04e400c808ea6c7060c06d8136a6bb17c4211453181421842295c5310d5214aa71cc0791c7206a29adc17526a54d6606a817b029e04da9abc0b100760fe403e5349826e04ec07184cea667010c08053318a4a1ae2996c6bb0c3948be0618280a42f12e427b50bb888213f22cdc59b085a10dc90b459ba45e10ac90c45958b2a166c32a5037a06e046c85d532b868a0d0c32a53298a4611d298fc30f261d4c7619f836c863b0c9418e86b8a62b10fc1c65313817e0c4c13e530f81860a12984c3b707194c1e2168794a60714640e152f786321ae2976c02f074a0fe403492a58f8201ea683c05b1a0d4a5e0618478a5170c4c9d9528184e64ce293fc313050949e60c69286a4cf0ccc1bf4e4b809a0db2721c117004e4a7271fc1a900f638e69a387289c6f0cfc1b84e33889e184a716c44b0725389e22583909c474d540d44e1d88964a7270dc025020138660d4872b1c2f4c840864e1587f201ea703c0290405380621f929c9bef0edc94e4df18b160e4a6dcc5651b7137b639a82109bcb043c94c86d284c31f1c25d425f84c2097c35c4ddd86724a726edc68b0965375e25181129ba71e549844dd18a2211f26e7c3390725372601081fc9b8b0ce41c64dbd86660e02133c44d0151098e13386b504c536e619c83b706e1369602280b904be367e0b3808c9b334a3c2ab4d9386c617b493385689b1f15941b84d8d8602362a6c3c7bd0c69360e378932126a535fe05e8411012135f619c83709af71a6c6bac77706090cfe19f833d0ca935ce0228261083202426b2c6e10d7935864168d5f8fae14126acc0c108ed2c1e3d0882c906f034c08b48338d161772161c043160d0aee15d86470585)))) (q (q (ReplayFast.packedGroup 6 0x3a2c3458927013a47b41429562a3db02741cf82851db5414eacf8eee924f249c7f88e8b0d021a2c2d7805d00b60b0414390530bae1754429886d2b4621ba829c85b124f3fc44938e8a9f6b017c777839d1df13ab602f8e83073a39e2745cead23da3a2c08d811d014621c404e81c3003e005c08095789d5b3a2c0518871013a47b40e1805d00b63ab4831821b20a53ab602e805b003e005c08f81011f8a086c7da4e8b814621c404e91ed0386029402e805b003e005c7568e9b1d323a2c27b81011cd208644448e8d1d12135413e8255276a05aa756c0a310e202740e180a52b5e13f475655af90e202748f6801f002e046408082851ce156b602f805b1d360e74749559980be3abc1ce8ea6a3db3f0cad388711f86114c02f886b10b60f2c43388630696120c24b87b10fca017c22983cb0696027402e91ed06c621b414285c3229e3b9c10b855890e30b1c43851ed88ba2172438d5a90d8e21c434786712b3221bcacb805d23da457aad5c03500d20d643be86e4aa27120c9664871ab5656a47e180a500ba56b42eb85d510de56bc438860f2a2556be05280a3002e008410b84fd040644baad6d5a710b556ae05280a309fa3bda80fc05f2b560e7c1d2901eab57017c73c83971ced562e02d958aab533fc4a8689278d16029405184fd124e007c00b81012b56063cad455ab80b6415c77b4927803e005c0808927119203c480a55a9ab5222fc32d94feab531974a7f559f873e0e948e151ed8af247b2a86c673058e5432ac3c39f073a3cc288bc20320db17bc35c4ff1a59641b27f1cff1042e3f8a83bc0f1093941b6051809d038656acad48fc308a6017c83683cf2b0e5664886506d813a005c010906d10b6175c14282032b3e445a836c0a3013a070c00b802120ee085c83682030bae561c14290e8ab57566479555a99f864b2c051809d03864374ad3805f00b60e7c859811d2205569e230886aab4b1dbc184538186664e028a3c05f00ba451aad1c1f32b35568610b8ee2ab37513c868d4e905313f0eacd8fc3013a434404e95a3042e086cad295a1050a46caad0c01700424c3cad082032245569604e82852371568e04e805d050a452a86ec09d21a30a14771506d80b641b475c811d21a141de02e805b1d8e41dc08e90dcab43029404e95a0a22f214c02e80170042080c43681f3222d56862eb847cab3f085c89151b7a61e46daacdc2c71f86479caccc0a5014613f27e1c0a5014613f47e1558ba0ae562c739805b2b2b0464747558b80b63a8c82bd057023a047c7dc50579f9a1cd608d90568227084439a8112aabf3a5408c8e7ca0f3007c00b8100a0c3046c84c4fc381460274aaf8fc31faf0b1c0e14fc3ab163f0caaf868b1fae55747924fd780ba016c8308fd720f1557e7e1955ea1bf028c04e81c305ce06fa830c11d21bd3f5e02d821b21893f0e05180a509fa5664aca80a3014a13f4ac5809d00b6007c00b8fd71d320b1c0e19061023e04047e14fd78146029427e958b1fae0b1cacd559d924203c4461559b8146029427e809d003e005c0e18ead023204047404fd78146027400f80170236047416381c302023f5aaccc68b078a4782ac5c0a50146562cacc85732b360f1430984fd0bfa48e2acdd58b0146029427e868b2abd5666ac5868b014a028c04e886f0baa11f427e91e0a8a351443e8559780be4752ac5d58b2b2b028c02e805b057619cc160950d051e0bfaac9cd5f0d8156462fe86bcab171a0cac54d5f9abe20faac7c3032b1b1ddc420558bab160b1c42c558b80ba016cac582eb05da0b141478854ab17017c02e83030eda491c36086c30cd617d42d5886eab13005c01085ed0be20812a2ec2e928b9561e485885b034623b2ac2c11d023e3efaac1d56906e1560635c957f89b60db28b5c05f00ba0e8410d916aaafb171c437956910d954d604e8284a21f086c86a50df80ba437c756821b221d236e4449534916f236c45b80f110a955ee26a86b8aaf301747ec8fc9043639aaabbd0071ce2086c7f4557581e2556cab9d4d3270955c6437885b06f6219aab7c05d228955b610b911aaad717bc2b8556980be0174ab3c5410b51559602f8eef042e44aaab1c05f231d558600b80210405557e8f0955d814a027423e555b81e24b3aaacc6e90f120e7c1bf800500d1555e327865303c955560c18116aaa713540b55551814e02840e1554f8816553619d83e6aa97132409f526585c64992aa4c3490ca9551e1378210aa8b012c1b9554382ea044aaa0c7af0ee154fe06a813eaa7b5004a95553b90221fcc2f155398fe61f12a2fc2df28bd54dea9b953912f203c4542553981da03cc4fe5537935229340778b6aaa6b212c43180f310a52226a99887f01e22222a99c0ef01da22faa98c69905be1ae2a97c6670cf14a8636492a0aa5b14e42a854d78c5618b4a6b552b89b214baa91c4e32a4618bc31595298bc6549e97a86bcaa4b18346db552389c651a4583552190061882a82c5412a0950ee2fc85392876178a583c4e309751fbe58387eeaa3f17dc29e85e2aa3b0ba42f8808b04d1546e1af8367005518e600c8638aa33473c77d839b23b1539e32e94e6aa2f3b048aa839b22ad54568a191590bc2458aa89c5f722c554463ec8804aa171974a85550f8ce25436363868eaa17203c95b8298aa131eac3db84a8aa0f03bc96755058ba6) (q (ReplayFast.packedGroup 6 0x1ae403780ad023a56c4803901d05a60c84141945d269157a60bb8437014a01740288e7d1cde57a474184010822148c2bc8e7b1ca239ac41180af266a4ce413b86111d0957c60678dd102ca35a42be8ead1f7e128c1a585af0d1657c41d88791103e1d7c4a155f182ca35a475683952062135c34595f1072a177c2b2805d1fd257d610b8fdaabe333ccae4d5d325ed3efe26b8cf3072a40c402d8fbf204e148435c904b1f6d3ab62be8dd11ad20e540b28ead07425724aefc39525114bdea9a832186424bdaae4c0a5013a5722756c0a5013a577a2bec0cf1ba210dc6b4839f073a3a0c75695e90aca39b4231857cabd301ac0378e51081639ea2bec05d1cde07242be805b1cd205dc02893390e66084405285730bfa184c7424ead9ba20e7c6b4839d1d0605943458eac9ba335a40b2805f1ba241e4816805f1cf20ea481995d78d16573e1ca84b2ab770c3ca9a4fd18bfa160a6e8c165019e0e540e890790a36017c6899031204e148435c85230046005c7e88dd106d940be051801f027e0b8c09c4dd180be39e402d8fbd023a02cc0bb850109be028c1f8840108223d240178dd12692050471f4dd180be027416f82e105063ffa6b4c39520620594052809d00be35a46e89027205e403cadd847cab871d6c14f55bb9a161484add86b8a05f41e46e8839502ca033c052809d00b63ee4251847d0a46562c4334dd19ba241e48084dd19ba2005c00f839f020239ca6e8c05f205d35a602f8dd11ad240be83c900e9ba341e47394d69872a008c00b836d09b6103400f839f020640420b2d5c3072a008c00f801702ca135c26c836d020637420b2c1652b860e54052809d08ee10346b48dd180be39fc817839b204935a6ae1839502ca029404e95d708ed0596ae180cf00be0084af881652bca35a4252921d074a37449024165abea0594af1805d004257a41cd839f2b9d0596051809d02ca06faafac01f002e136407d55c3ab8657d47719603073e46caafad5c300b6422cae195ff2c0a0e848dc80cf2c0a570caff960103a24014251839509be57d4afc9368ac0b570cb01c05f23555806ae19194abff570c77155fd814a008c6ca95fba5fa026aafcc4532062409cafc881b0d7157e62d7868712861884afbd47f0ebd57d635581630a5957ce36486b9063614b2ae1d0791cfe41e4af8870f072a0274af9839b2b864094aae930f204e4a8414055f380be40baaf8c05f1cfe40bc1cf903cabdf017c77a91d3073e477aaf1d5cb2bc557b690283a7244957ae1cd83a1242157a602d8eab1e463a5c2818939894624e2af2c05f1e2d578e02f92a71e59572e1cf83a124690c66a7580a5013a4724987831908f1411e00f8017208d57160fa829f2a9f53a42ac41cf872a073aa75d0311c4149f612a87f8a04f029404e902686330c6493e8280a6e3007c00b8102a4971b241cf91b70a2e54d48d951b7a36e48ca8fbd3710ebd058e00f801702c603ea8d3c023002e135c1b6513985c204da825c319261d411e1748102a063008c00b866106e1409e20784789da310ac02890271da201b413787950dda177c052809d0046005c2f685ef0ac602441f48eb51cba3c2411f83f500f9409e01082350bde177a7f9c09d05011c3e05280231b2a1c3a731cf1d07ee398a067d079019d3f96a7593849fc7008c00b83710bda0db27f0d1f7263e469a7efc4790bda177a756c3950bbd3746ae58217227135a602f805d22d9129690e83a92449033e067805f1cf2129481683a92066407c02e8fed072a363c10b8fde99df0e542c0c023002e0db2252c05f019e40c40e88511205d07461ca955c819f0e54052809d019e0e7c1d081d1208e41046e8904a83a3033c1ca81d12aba0e6c1cf9023094a56e47f044a580ba085c7f741d1872a033c1cd839f00ba07442528fef2b8a408a252c511204a01746c78fe283a301747f990271b1e085c7f241cf814a027423c40cf9d020e540678871096a39fa067c05d1cde016c7348e73014a0144af18e6b02de39fc2888e7d203e3ab4215839d072e02dc34580cf06f6128425281cf0afa0744035806f1ca239ec265954e8afb0174737809d04ea39d46b48e7083a305bc37f86d70421073e73f8e730d1601747378cef039207440688e6d0fbe205c2b285550cf2256a068c1d1039e1b52067c05d1cde016c7348cef00a2211c4a195e7249609d499c9351266a004406780d1070a16042be95e4a49733bc92555e78afe09dc99c9335070a00449a855e58cf21b5440b55e38a2a39faaf0c6750b59577e23e8e7cabbb1e2499a92992672002408755db87323c2aaecc5410ad5575e00f801709b6040aaeac5df0bba15042b755d3813a177c2f78280aba30b9c16455cfa2de4824ae595cd842e44f2ae5c5652761572623e90408b571d4c14f45a78b56190c2d355c7814602740e155c59b1e085c7f055c38046005c33083711aa547a68e983a123d1570684a811d21d956fe8e895bd8736471a6c7c023002e363aab7d56d2add56ee00f801702b2040aadcc5652ac156de2b282570401360e0178d8300f556d602f805b20b6046c7e855b384b609f2ad8c275264956be2f8808b0849568e19b83daa9e3028c00f813924ca04fa8f6c8191fe31d4c14c4fc383e6355a745d4f10ebd249e051809d0386562a422c06b00de211472d840b1de121c67e18ff110e2) (ReplayFast.packedGroup 6 0x144e0678039023e0394289938b06de212a289c0cf007202cc0188729268e0e54052809d0a26344471d807a9c7f451c10b91209b93005c6e44e19813a3746190827c9a231adc35886b500be344c7cc8e6f1f19144e051809d00be007c0a08143026e0b7c1708512922714040678039023e02cc1b781a88a2709f47c6436f8072058e0a088da819f017c6898039072a027402d8d111dde3a4c06481631e2e0dbc753811902de043c990872b019e144c78a851b122602bc72f8edf1cd21a8c19095b29227146c280805f00b63a4c0b781191a22344c0d48913028639a472f45138a02017c02d8e9302de032408c810f26421cac389876b1a22344c051809d003e005c05b81a9122605040a18e5f011e023409c93650be212e435c85131e3210b427743ab82860eaa680c06d039a1b3a1d5c0af00f50dbe1d595c700be0dba1d5c05f1e2e148c02d8e930a2a3c640bb8dd1075606e416443ab80be028c04e81bd06df0c7c76f416380be058c78b419fa50a0db20b1c05f0756033c01c805b1d263bbc6888d13072a008c00b81630232042c753851d0a4a374468086b91c3217c42f7836f0bbe067a70cc09d00be528c76f4dd180be3c5428a8f19085a149428e805d1d8634446898395014602740288023002e0084345819f1fc60db435c83f1063606f40a0816705c60ba472f823900d600dc058807b1da6218ea8086ec82c7058c4314d0186360b220b1c05f02c63bba431c05f07563c5406785011dde00e475380b71226218a42ec45b10b9218e02f8d111a260e5425988630d161b1426b819f127b3f8c35c491380be016c749816f00a2386402f81431cbe028c04e801f002e050437ad139011915f60a18e3e8757033c02f805b1d2600e41d58ea7023215f4af2805f1e363bbc37a88770d0616dcabe486390c60e5402f8023002e21741b6834f1e0d1bd602f85c91e3515f602f80cf07563a9c78b85af0072017c02d8e930232114c777868b1d5a0eba1d5c05f0a463c5a067c05f00723bbc02f805b1d260e54051809d1e2e12d4438955d1e2a033c7eb8ea6819f0464281886a80730e54052809d007211f41d5857d00be033c7778eed072e3bca067c57d0756033c0cfc05f02ca3c1c78a83a31e3505960e28f11072e3c9a067c1652bbe00e61d5857d02ca033c02f8dd1033e1bd401c8ea702c749cc76f403992263fb41ca805b1ffe3f7c73b8e911d4a05dc25185232276058c0e28f0b1a0224f47888e5d01623b4401c8eb50ac6177a7efcfdf0a4641e47354fdf872e3aa49398ee08deb067c1d5857d02ca017c7778eed1d460e5c2918ef2833f37441d5857d02ca033c1ca805f02e6067c6858d091ce63bbc7768437072e0ccc779851b1fbe1bd472d8e6902d24dc237ac6f5014a0274028801f00d602bc01d870104ea09bc23c8eeb1d9e0fc403d814129353f7e02f8eef00b63a3c2518437014a1e341c285730afe184c77d419f8756017c0cf90791cf139a629086b90d47029404e841508f1067e06784df031e05942be83ab1226067c351839500b641e473b8e690732128c741893d1fbd244e00f80170a36136407d8912833f033c7ff81650afa0eac3518fed0d72148442384a3033d211e02d8e91072e3a520e2c39d2bb5067e2be83ab02ca3fb40678fff1ba21a8c35c852112261b24344894311ea199433e881f0dba067c42381c49227407c73e484791ea219c0ca81571119067e2e48847019e10dc0b980511226116c4338619033e579a7ffc0a3003e4b627f6c01f002e04046784fdf8d4e1acc7ef852e9aab51fc30c493d803e005c32f868b0d8a3a0c7888d23124203f41a9834f09b224f469e8912915b0e5402d8cf919ee3a441cb83991d2a3a6c28d85210d163552351c05b115a1a8c7348e9b26e21a2cae848ad873241e473b46a3804222b43518e8324fa3b9a351c6b70d621a8c35a801700421a2c0fe92a1059122b625186b5072a41cc35a8e831d7615c482388ad118607d449e4e6f86424c3a6e8c3ab00ba41e473743ab80be01746e883ab20f23fb26aacfdf0d710eae6e8806302ca017c83483ab22ca146c2908d55201e381435c9371002e008417481fd2ac9355628d805f20f2470c6aa806306423ffa8e1c05f261e3ffa8b2c1d107570eac1d28dd100be41e4816513b82c64cc2839c68b2ba941a683483ab074a37442be8395014a027402f95bf08f217c4140918ea0d30eac1d38dd120d2027402f8217235e52f489d506982ca0eac1d28dd1072a017c34595d323523f7e052809d1fbd40e6291955c875737442be8165072a017c1d592030752017c8e18ddb240d0eae1ca80a5013a11f402f857d1ba201748b2821b07553efe2a08568875715f46e8805f00b642940b2852321f6047422991c3240e0eac3458ead8f2221dc40f875e9ba3019c067839502ca15f41cd839f074237447568fbb8946219a756c063014a027402e805b003e005c84a8d7721523eec83990ad0d1621dc23e875f09ae148440c875301f6214c9c2885505c61ae410b958920d137461cf839b0afa033c1ca80a5013a016c0338867094611e4854457d872a008c00b836d003e005c080857c9ad3016c0b981771d0d15f60678dd1086e35a41ca903102ca137c051809d00ba0144679857d1d5a135c7df84a32be257a41d090411fea409c20084110a46148481c8f531fb2))) (q (ReplayFast.packedGroup 6 0x3bd2105c16700b6426a0b3c03901ca01f4ac580cf072a016c0b38e8f073e40e483041678072039403e958b019e0e54051809d0236082c0b384a31dee14540e195a90969082e01c80e500fa562c06783951dda0e5c81c8ef282cf0c5c03e803902363424072958b1a16033c1ca80a3013a40e4779842b0416249c0de91a70a4a145477b81770b020fc4422893d0282017476080510042059c17482e31cb608e4058807b10c63b3a105c05d00fa00e408d8ec1072a0394ac590391de6144c75981c9062e008c00b840904160db2204c07d00720394ac581b9111a03b4461420b80fa00e408d83f1108a0324072958b019e028c04e8051037e050426d820b0832102472d8ef1016201ec19b85fa8a2701f401c811b072a363c7da420b80ba01f401c811b1a120394ac58d0b00b6437c10586b8862f017403e803902363424072958b1a160e54051809d00b600dc01f803d1cb63bb475985131b4a35cc35c85250386082e18b82ba80fb033c01c80170042082c37a8ef3072e3ed47768edb00fa00dc01e8e5b2b6e3aca03ec89307e21ffc10583950072016c74780c90dea3bcc06783971dda3b6c3a1870b268e1c447da805d1d823424685809d00a23f8c6c78eb303921b3c19b8ef1080e102c18e8e5b01624e4403e489384160e5437a8ef3019e0e5c2c08eec8fff082c06786f51de60e5c7768395108a0fc42c047438e22082c06786f51de60e74af7803900b63a3c064935b02c63bdc28a846110e247dc4aa471184161bd477980cf085600e402d8e8f00a23a8c42180b708c2385c02d8e8f02de01747608051003e1cac99c81a904ea09bc0a08eeb29363b3a37ac395014a027423e805b04163a3c06788671dea128c2888ef68de7029404e8d368417019410545138046005c20b836c8417033c1d0839f00be017410595bf22b6478c10b95b92259082e067839b1a160e54052809d00ba082c8e48e0322aa085c894918d05024c3c12c847d0a364a82105cd0b072a082c1b795b92add0dbe8139031014a0274987847908fa0a0420692a084170e5406783a1014a027410591dd080211e2105c0cf074200e402e91612332085c898805b213a032402f91e900620e54028806f08620cdc105870b20720434879420b80b6427402e9161013a01443678d010416461c991824b02de05d413e90f3062647020b1c1770946043a067c0cf2ac6033c0b1836f013a49fa1b7c05b00ba0aea169c2eb0575033e0b1805f045e46ac1ca82d3019e058c117903906de56e428946b78146027400b81bd037e0234047851d08324a821b7c22f00be46bc1d4916a85a7058c067805f072a0b4caf6903906150b4e067805f02c60dbcaeb82d286df08bc02f839520724dba1a6c1b911b50c2e18583a5074e4882185d2030752481a16ac2551b910b4e90283a5243908be18f9534833f028c04e95c7037a147429281670d71058e067803900be01740b190ef21b243940cf8ff304ae0b4a0cfc05f00ba43640188f67015a067c11786f100f208f46e482d3842e4332117c05f00b6416c064805d21b20394ada83952642085c9ad821b219a43dc8838d8f263e43ec1d29100833f017c7b3805b20b6032402e90d901ca56d401880a3013a007c0a08137059608bc87b817504ea4d6c3888217065e433417b830104fa08f4125819f21c108be00f80a3026e0b2c04e805f061e526c8709391033f017402f90d9039a09bc056806b072a01440118017045e1d0c3a386d10de6085c3ff821b219a0fc41a691071a1a43ea0b1c163033e017c8d480cf072a0e941d4851300be46846c791ae833f067c067803900be344c072809d00ba0b4c35b830b1c0a455c16a959f09b24e2cab28d7327ae4ed2185c3950072033c1b786b7074a0ea4169830b00be344c02d8023002e35e485290b3216e1a2cabf95c88d6f0dbc0b180cf0072017c02d90b1061703246c6953485a70dbc0678039023e212a0cfc163019e0e5435586b705a614bc18586f5074a067a37ac05f0d463e9a0cfc6b500be008c00b902f0d46132c0cf8fa08617058c35b86ab05a614bc35a80cf0072047c1ca80a30046007c00b80710286212c171813f09964a1444983a506da050c08f80b300be016c8529201019205bc1fa8d8285a7058c16a80cf00be1a8c1698f8d00ba017c7bb86b70d621ad4689809d064209f410b82551ed90b560b180cf0072047c02f95a723a10b4e01c81430d460c2c35a80cf023e00c4051805f003e1bd42308893026e0b8416a887b05a64622449c05f013a0ba4173827d23511bd60b780b3013a38e4449823d05ce09f46e48512861700e402f805b212e42c47ae846106151a8e051809d003e005c0ae86f486171ad402f805b0042050c44982e305d208e4458907d05a708fc48941638146017c02d816302de05c484b90a10d460c2c16982fe8d47058c0b7805b00be05cc85a8d79019e00e408f8d1301ca0e540e8926f0a1e0dbc351816b1095058e1ca80a5013a058c23e49138d6e1ac402f8d131b923864890451380be38fa0b1c0cf0072047c072809d002e244c28981631a2252a4425809d00be005c010945d050207f471f4d1180be344c1ca805d1a22371c6d9916c9a23058c08f805f1a2603941ca80a5013a085c6888db3109611e404e805f28ba1044140936e9b67146c7344d1180be005c01093971b65) (q (ReplayFast.packedGroup 6 0x21669ed8001001a4df2423c0b91b3d21169c6867c908719442d447ff8ca60b023a1d2f900d11c460e695468e1f47748f885e1230d1bce1aa85568da71f0c3e387d9107e154c31486c08d470e7c185457d8bfa17e462845218cea15042d144a5894a4a9a25acf2d094b572c25243798b9a172c627436faa22186a18cc0e32a950b2e125856503aa0802117c655067e076e2a4802a83a3199497286bc833f0cd41f983da82cf076c11a4165888e132c27d40cf819e28b40f98a36819f07bc0f88a4c80fb0934023808c8073016c01c8165019e01f41ca8cf9073e42f41cd90ab06de422a03ec05b1d2d00e601c805b02ca33e403e80cf072a067c1cd839f07420b2c0b381d12aba42fc34595c9211107461ca82cb00b633e435986a909a653c20b3c395014a0274011801708ee0db40b341cf89b605aa0cfc16500b633d401c807d019e074474a839d2b5a1184345930112a900e60b2807d019e00e40cf81cf045d0b2e02d90311aed073e1d085110a460e5402d81cf059605cc862837921190b2e02d82ca839f0e84291805b072a073c165d06306f241520e7c3a107360e5402d81cf059642b41bc90848597016c3798f6306f23d620e7c11f016600c4280857d07e2073a117c19f00b6059467c807d019e33dc11784090d46394c02d816519f2067c67b80cf00fa08bc20485230a223a646b48e870a36140401c8037015e050c165823d05d2222471c42cb82ca016c67b8cf900fa02746e88e8c845f0e5435a90271159067e02d8165033e3a541ca807d19f2033c0b39031234e56b434595c91d19067e1ca80cf02ca059c02d805d073e0e8485f90751b1e085c835416780b6211c1cd839f2151059618c816700fa033c0b2839b073e0e840cf82cb241a1a2c1ca822f00c61c3c8d1920b2ba614342fd431982ce033c0b2803902360e5425a42cb82ce0e5481c803902ca046c0678167072a12d401c81650236033c1d0839b033e059c064807d072a017428085210a22146c36980b30e1e45a418c82ca8e1f00e40b2811b1f76033a369d0fd06f2438a0b2c19f02ce00e403e80cf0da604640b295ce8deb05440474165872a1a2c0b2845320721bd41cc8ea48da7059c06783950e1e12d636984b48e1f067c0b3807d019e1c3c43b868b02ca219c28884a31e1e0e64798470f82ce0e5433b84b28d6f120424b419f82ce01f4aeb819e896f121424b419f833e0e540b3807d019e00e435b84b70236008c00b83710e1e55a434184b28e1f017437a870f0af23b1481c8e9e8e1f24ac07888cc8deb3c9c81c8eae8da73eec43846b78072046425bc16700fa033c1ca8023002e12dc34195832ae112de1ca84b302cd0c8e35e92490cf9067e01c819f023221741ca8039033e0464230886b234e02dc0b780cf073a0e7c818807d07e212dc1918d231cce102c20c8f211dce1adc190803d276a3aea35bc0cf066e0e7c1ce8d1f00ba3b2401c811902de02dc23084b71cce348c42180c900fa01447738321276a216475d81c90da64a649ad926a896f00dc2be432382ce575c03e419f819e0e7c1ca816700fa12dc0cf832325125662191c0a3013a008c00b95c7037e437c191836d063e57f481884db0d72106472c419f896e033c1ce839f072a40c40b3807d234e1bd4afe852519de1c3c73386b7083206e40cf470fa0621a2c38785610bbd1c3e34595fd0d7217ec18d819f1cb11bd61cf83951bb6566225bc0cf02ce00e425b807c86470c8cae345fb86420b2225bc037072a376c1ca9031073e3f8c01180a500e217ec6ca801706da101c25b83f1016201ac1ce842b0146027402e80510042566476485250a2a525cac3831b02ee06f40a082e905c601ec11c86ed2a023b6225bc395096e1a2c344959921be1ae22fdc3951fc6008c00b836d08a6028c04e85fb250a136c25b81bf0d1656622fdc023002e0db47f184208a2f51e42854513899604e2287c47d0813146c29086b886f31c3c052809d0d164c3cae9847d0bbe0a0428d866125410b2e0b780c905964c8439581a9035a050c180930f1f150c66280816f0166018c04e80170de60b2c990872b035206b410b8141060202341428de704be447a165c16326b63f82117d0311c3d059e1ca8379019e059c1cf839b059648248d38039023601f47dd83190a6608bc8d94319a496033a165c3790072059c08d80cf1f76102428785170736018c1ca8319019e0de401c816702363eec2048395073653ac031902724de144c42c811b0596215417188da8597028c00f82cb026e0ba4429884f05da5342289c2e711b510261ca80cf073653ac031807d241e409c8d395f308110c6618c93688813033c1cf91b686f30e54052809d08fa033c0b3839f0736482402e916f2bc60e546c795cc82cf033c0b3840906f2219a204c16700721024755807d019e210c0b7805d1d8e03241ca809d00a204343858513264602dc0578f231cca3b8c3798f0d066600fc6808ed70b030934140451380ba3b1c13a8ee32b763c0a204c07d069b49cc77143178612142c105c7d70ee9059e0678039072a028c04e81191d56059c78683971e46082c0e185191e56128cace420b869a55720b3c03902323aac68c8d1b00fa0e54051809d0046005c0b381bf0386437c1919581072a3f8a0b3c395234e3f8c68c8d1b00fa4bdc771407d807201f40b3820b0236) (ReplayFast.packedGroup 6 0x20643188ff0ab3b1974a0e524b89c6492aacdc6750a921952accc487198d564627384e31979562e0338126ab13059c16e5587846609aa871c62d21c54bd6303951f25ea5262ac1c65f0d320a3c33986549fc33f8411a5581822e0b12abfc65d105155f69208c8eaae3121c647556faa3e4bd4aaa54f9aa5a53e43f35569890632d2969c4db25a54a3e32d8828a1674a3ca964a9b8cb62a8c8598a9aaacb03c424c4fe18a8a3f82ab1c65b1cd23372aaec6650cf545ae32d916b21c155661aa94a2a4cb1a6493255558c0e19ac35e554b890a528aaa4c4e7196d551e078913aaa771aec935552f8c6e18ec2d155239e92128c7a8538d81e64e342ab5501844a517a9edc80f256e4f6aa78c28f28be0be433982c702ce0af2a75c4e50d79538e2419100a9bb139464654d58eee1d3c3ad830929aa0922a0ac5710ad60da4a0a54d582860a7aa68c4530a2d52f6a74829e896b1f5c3de87b30cda120c27284b4a96b0a3c33a82c0a9531dc438b8126a94f12bc34654a38cb652d2a38c65b28e220b24b7c0f112dd527e32d880f0f5e525e9678cc8a9234b3c57f547982ce24f214ed10f053951c63d9955aa8975354aad543da8d61afaa14c19d032a269aa02c6071715500e33293689d0f0d5432d882d101e3a1c3d087d907fe08fc37953fb868e55229fad5c30d354fbe40887f32a3d4f9616f8104a7b707d414f53d780ee20b43d083fea79f011404753b5833a35ea9c6c7e70fd21d6c3d9938d053944eea6b913aa72303cc3aac82d0eaa0a6c3d9938d8c66126a9b8d2cf19814dbe21e83e8a6d319749f752c789ca4b1a9b2d43109394cc634c828f28e14c9627294fea63f0d0422283e89aeb35d442052f98a724a3c2a952f78a7254ea976c0f3281d4b961a380e325260fba953c69928054a6e21e847ca51306740ca8a1aa0c3418433e527f8cda139c9a2527d87de10f42124ec99d922992925c4e5196149261728104a4731fdc3ec952ca41f195c32c8b9491db00e447649118072244249fc4e5127d45b6053916c8417082c184520ba726505a900c027003a0402422c845284147c623085cd0c3147b61b18d9e88df11bc05451c1804647028f4c65f0d8a1ae28e1ca0d0cf9470605283eea36f0d241f751a7890a136c58387c327261ebc3e99404a34720fc35e519d8cba52ea8c4c7b30fcd35e66bc86250c4e17a4a9c84c09af3209ca1287bf1af1461e93093d283c7078c0ea856aa2db08ec01483eea1432d9c8508b6ea2d719949f28b06a2d316d4a97516586c654128a3c18301b604e289dc67d227320643a987ad1d31443e3198498a203534c24c50f7818211f2871d1ed0ebd43868598cdca1bf17442a09084a1b3139c65d50cd8a6e16c4a6250c59d6a12627dfc5d11f7d42de2308516a167498458350b18fea42ae4018618a1531a2c75150a58cd65642850ce0516d1425e29c892aa11b0bf415f50858ce2168a60dc5fd1835420ea488e72a0fb17f46545075a56e0a7a642c4e309ca3212839d241191941a62718461247141862d58818960f121458344b5892e129c1cb8504894b129425a505b890a4f4c95e8496a08f03cc078896ca073518418450318f7e1f42817c01d0405409e31b86b8a03f05ec1964ff3804208ea7f6c27b04d9041632f810483bf4fdc0ef8d569fc70dec2c145eb8a7a181c2f54fe183aa15ba7efc4e505da0674a254fd181e64b3a7ddc5ad0b4a175494e4fb588da12ac2944fa7809a10927d0c36508493e2eaa092ce9eef50842fc87f3107a1afa7b6c36903f615ba7b3c0f309062a4a7b1c6570cb62dc27aec5fd29313c860bd80a89e1f0da42124ed98b7e4c02769c055264925de07880f312ed07462bc81d0917b00e445e4ed18cca538a764c19713a13b0e24e8eb5a9a60a7a482c03912093ab632c8e8692d3068c4b443bb87763a7e2d685d89d33126474ac63305353a1e29c94249cdf196c079943c9cd319949f74e658cd24fba72fcfff25ed394e2d8959a9c7f19ac7e84e3b816a556271cd10f21d5387e02b949e9c331104a534e1782ee4a6a36cc0b50db11a8e22986a28e6b047c39a41c58742071270ad5eb2bd938162fc95229c0702c470a4dd1890e50a26e3d083233936ce05892ec904b09cc412482380b2208a409c02f10250b2e02682ca833f10a40cf4165830e05926d2c1870a2501f605d807c875700dc1d54d9f89b656ba6c7c0db2aa936362d8944e821b015408646958d8a1a526c1c6970d3204f4013813b014e0fbc0c2809a8633061c18c4d798c5e1302628c06d27ed256622593c8916722cc456490f829603cc49748b3921e314432e806f00d622cc4ac88110f3e0ffc1aa892e9167243c32e8d1f116535de9fa93cf27d135ce03789412482252a4acc5ef12b135a60dc952a921f01bc03694210cba4fea483c4ab121e0d544834d378cba347e035806d1a013446408879f07f9314632e806f00da31442f6891b1a1b4feca104d01a4b20912628cc510cba256467cd3fb19df01bc036942098a333e467785f118a2246a67cc06d00d607d4123874f19eb197434d4cef916631469f185390fee28de3ec892a927b0a3c15e492b83e65372456c8d10bf222b4451806f00d601b4122874912271faca1048ad8bde232c46893e30b86224e3fa88899006186a435c5b303e2513a431c7e10e71217601280190405))))) (q (q (q (ReplayFast.packedGroup 6 0x3f845b18b8f1ec612145cd928d24c556fe8708f631cd1498693094b8ab772e345ad95b9905a209c3e387eb14f556de07894d8a1c33f84a0190e118e6334466e865d2afb204436e945588ba17e430e50e1aafa197441688270fd61f1c87094b914f631e2870d54b105a1f5c6738c8321c2138ca2a557d8cba20b43e38ca1195a317c1eb957cab6b181c63755b383ce15b2ad7c5410ad94b761fa861c8c0f4b74303853d28d9436686c84bca82f068c1845365890a0d3c22c95af096e0f5c3d69365282d56be1a78459092e0fec3cf87b0ab5b2d545b390a196de0f5c85055a78902528aab7c48524a1558e00d802906d951be330854128dd52e624294b8a9bb15142a182969e1f136c2f680871e1d535626d85ed003a021c1b490e2829b05940a6549f88820f8420d54978906528aa48c03910b508bea488297003e12541175491804a125474a53db852a0b72117c6611d2a08bc949805d00be18442d64fe18bda4f6c7f0836328be04ac0978167183219d411a85dd03c54f6e3658b06a5a7030496951c1813a47029ebc11705753f8658386cb0bda3f84a2f51c1814a470423e841aa723232414b537188ba11845a1536589c62e12996c3d725e9482e39e84e124154c0629e85f70bc94bd62829031097d4a362708b7ca4fb13942718b7294730f5c51c51a7a5e60cb214bc12f00550a5614a8297005545ae2a281e4a2cb197494650e3a4fa108a839c42320d302f423e4f67904e1efc9284ed986760fa274ac6610d320a542a286549aab1394688c66d197717e435e4cb39d2a12f264bc53d0c0e51b4a4c46938ba21a4a63bc1b5065931762728bfa9857563c35f4c1985f20a3cac04add83de0a6253dc5f907ae2b7236dc6db0ebd21162d485a50fdf113494e414d826605344228a7b0cba0f4c54492a907a61fbc64a8c852add29ee0a688450cba0f4c5448c990bf230642a08c5d1856174c6338a7b0052007419d81fd0ad9319e2f6916498bb11842e48d550ebd306664a85b526012c1e33085ed24c9211632e83d3160e21149548c190fde327260cc3d325ea2c6e17585ce960f17e464883d318ae204441387f30f7e2b762f1862f24a1211665082e30cc21a642f684db0d721b2c332945f044a2112553c5af0c352a2641387bf282128e624384e728d212ea3f7d39921bd173e339828f05c656b214ec5ed1f7d09862fc85e30c521afa0a6c261029a173c14e865d147203cc40787af29210a760a682610b9e19743f78a8903ea203c3d792b729e22a9c079829c954f2abc54dc5bf2ab92a2632e8aa701e6203c3d793708fdf053413085cf0fde2a240fa8a9b0cba203ca0187d9099a527cac1853512552a6e32e83d315362a8e07993f495132a9c60c80f3033a4b1c66047ef8cba2c3c5518ce101e64f6a2e7c65d15ea2a2465281f50b9e53c476c8cac8b9f197434d94d517ed11fe121874d0ee60c0a203d0e30cf5098609983d304c2101c32e88270f7e2c1cab1847f29e2303223fc65d104e1efc5838aab0346285a203c65d02660f4c8398c96829b11fc0a6834b0cba0f4c20385cf18ba0f4c32e93910fdd173e5878aa327ae31da203c47f029a0d2c2f6840706c62b742e7865d101e1ebc1a594a31ece12722e7c65d0d322a246198461105a20a43eb88030b9e32b465d865d033a35ec996850895bb197464f9391154511fe0a6833b14f604cc130833b07de112495486610bda4994205836305c619741e9847f15ba1b1c87091a7260217246234add86760fbc22492a90cc217b4932840106c61b2c86f8add181a2f8460d906895bb102c1a5865d15ba03949b24add85c6073c0c78aab8cba2a4e41495a488ff30ccad7847f192d098632e826094f704cc1f64261993e0f4c0999187199d05368b5865d07a632cc1308c5d280619741e9882d0f42053453d94f1163529ee41687d714f6117454984e50a09053632e8829100620b43d08723101e1ebc98f83d3155603cc967814d15ba34445f4414d833a053457f807718cd2c6e58d8c831a23117403b83fc95572abc53d845d0c3a17d42fe90df1555317657a8c5d1512117403b8d1084c345ac1308cb309a617b4a0194dd0cba1a6440787af2b4e0b7c0828aaf01e6525aad3ccb322d60984269940329ba19744148803105a1c8c4139247101e1ebc2f6949f1f7e569c9678a93180606740a68071084a331422995a98bfa1872ad3c0f31556569c852549f955e03cca4f54dd8bda19746568fbf104e32a492394dd214932ee9f28bf6996745ac32e8c9f154603cc40787af0932120c65d4261a2d609841f584492b52500c65955a98cba327c6678aa3090a03cca0642618bda09841e994030cba56ccad490e0ab6756a465655b185d649aa839c8270f7e41ca8b5c13304c2500c8b583eb089232caad7c65d0dc256ba659d2a907a6197441392472b5e438486f8cb2ab5f32b486f9368a2d7098417186610d3217b426d916b0d7156b616e812b025e059cac0516b87a656b43638cad22d63372ad6c3d30d9656a67df8cb38cba209c92387bf26d22c1c66c8cb321494da664b93691951098632e83d304c2333a117c69900560a54117559dab3a052a3f7c7ef14f551e6a2f82f928f1569e2728a92a5ab139496a4ff183ea16fc3328ff084c3098465d536989c64292130c487105a139c130525d8cd24da27f8c75f24ba) (q (ReplayFast.packedGroup 6 0x1d3ca5c8b872bde089416e82eb26fe32d2b04ccc127a5581e3a5876eac0b17e4b01c5c32471580650b8ca10cb204cc64c95ed191d57fe9dc8464a9a70d2c20e52398cb2531a743d2392bbd2ff66738cd116223a1c63c4b1ba9a6126a50bd4f1142e05345fe8c111712197458d926aa9f753ec40055fd80ce088aa7bd4f709351f2e37e87cb09dd56261479589127957e632c8cc125ed57ce2e1836f29c12ff6a788bfcabe319b424384e7272a1b025feca170266173c1758bfcabcf04642544bfd8cb22ff493fc65924d52ff6603927f17f9155e29c8839107a1f843a587f50dba155c12485e32bce187250bd4f1142d4d069a094e0a8cf519c2f255ef83ea090aaf6c8270f7e1cf2743c3d71d0d57ae31584bcabd3117428b510f81e2203c8b287af221d530e07893f4a8a3170c30d4cc187a6196434d874f049201c412188110fca155c2f0834b298652fa50bca17026657a40a6924b2bd633045bb85f90cba5142af5c66d0e7a1f1c41f882d0d7a19742fc8b92abd305349258cd519622e042fc866d0cba3592a28c6e128a1579e038834b07a6530aa28cb1b0d85344633685f918bb51442834a178cb204cc62e88270f7e20a43b795e7142e12f43158b1b2689285e41488390ede505c5028d11142d579ea0b95e298bb317432c8829104e20e43df95e92bce12f4601862b197557a65fd8d111819579e39e87c7107e2c6c9bf55e58cb220a2af1c4e309ca281262ec4e318b9577e29c85e4abb714e4aebc5f90bc957562d795d3831e4f52868d0d129c14f569ea8620ab9b1c6c3ed486390c6088aadfc6212b774e441815511aa221882a61c4530839386e40885392985272e07889ca88df006c70d446788ce11baadcd3d32b6b54e42f1426780be099a1fdc3d707f556b61a9954aab530f5c1aa905aab4f0d54a4b557d89c2141aaaad32b07254be632c92f8aa13116c1fd542fa85e1f12761c0f11d8553762b4804d03f951b62419508829b04cc0a6541988ba50229c8c6dd0ee53f8622784f6896b03040e180a708f508be08c8506829b05349c88b8d096a0534a3693911fc212d42eb814d16c211740a68b6f0cb652fc2fe822f172d4e460a6939116fe12d40a6946d272205345b38b590cb655f29c8c4b5029a5064a6e94d527223f8245fc61b100622fc40053918bda0d8c2eb85690a8a150c9c854dda83205345b4865b2b75506625a814d283251b61b194d50bda3f842eb856929ba49f4438544b83462a4aa0cc14d24c256b2a02c44707d512d625a8fe0a38310f41f54dfd8bf21b6a60ac7bf2add22fe3fa9247192d12d6a7884b50ba216bc0a688bf171a2da4a0288c98cb6531a45fc27f0c1a22fc5b78b450bf211846fe9438917f196ca2544b5829a12d4a6a91c106c222fc5c68b69157a23245bf865b052a209c414869b0f7e1fac401874f27a60f4c60a48bf896a535417191c106c20534a0c8b6f168a2d9c45f84610bf2138c14a946d0c39506625a91c10696053432d954b170a2d2423095be896b12d40a68b5b096a05345aa84b5029a2d64930c65b24c14d960d194fe896b053425a50a1a8324aba25ac4b5171a2a265b48b7f0cb656e225ac4b521424d945448b50896b2d9c5a4865b105a12d45b94a8987ae196c54444b78f861ebc25b545588c230729b4c4e5214943863eb880a927f1174a1c414d82665734117814c8c0f0d3ca51414d927e053432e860721c14b7ea8d8568a1c3209c3f5882d0f8e20a441c880305c60a3c87094552b69438654484e329720f5caaa8c5a8c0f24fcae6814d0c0e43828e0d4d509b617b48e094dd0ad1181e17185ed051e535432e92df104e1fac30393692ba653729b4c5692b060d2cad346078c0e325296fc4e3105a21c43e394dd097a1204ac14c63a5be0db249fd5cd029a438449f822fa1c219c42a086610d320a3cac1822f025e4da463186a70d1e173c24a82a7265616a29b4c5412b0619c4a1186a7294d31c60b38c47854e0b72117c5410bda53542b48361045d24fe32e893f105220b440188390f8e4da4a5c8c7119b21174ad4493f8bda535462383630ad2537449f8870988f20a4416880310721f1c6239368aba721c42728934ab9b43842e885d70b5e053432e944b9052200c310861b08c215f28f8c34b2945311ea5c8cd9188e17f48f850d986ce15b2667c0f128952c3e4148945900622c62fc861a829b4384a7881330cba053441687c7116225145878caf28e22842631cfbf06be1252587c48524a212f42738c62928b324462b9251090e321a458c65d105a1f1c64f8ccf090a43620a6d0e1029a0a3c2f6813329aa2c3c32e88270fd620b43e3869b0e9e20a440185f9128a4f4c1e98aa7182a22c4a6e85692a770d2caa54c158bf2136c17186072b9a15044a794dc961f136c09994d50cba333c5878951182a1214a6e88290d3620b4401874f0f8e130425e83d32a7657362f6861d0c36114c2d784210ad601c40f38248829b197464f814d0bf252dcae655d18c1a466a4a2c13329aa2514a6e8b072ba204cc2f6812f2b0615a41b08494aba31744342827f2b9f18348dd55cd89b617b4ae6546d900620043fa92470d7a1b0c314946cab9b187430d845308360d8c2e68c2cab97028427e55c988ba3582adfc5f9297d4a361a792aea1c304cc7f0d0e11ec63f845c38e6516e53f8687095bf16e2) (ReplayFast.packedGroup 6 0x16c27e84e5119a42d478c88532b2e0474882831f2359233602888c309ca258433b88cd00a2230c272805d014a028c27e84b122e523360e88675119907462bf81d092c301444b088d3118645462728870a1cb02cc0d3935500d1421e0288951014a028c27e8931003e005c43b8101096203c4822496180a219cc4a880a5014613f4498894300be017484391732446258441c87ad2ab621da4b0c6630d7a15fc33a8960a10f19cc2584edf8736483249ac05109ca138c49a495589ca219a4a8c4e51285253ea3f86789273046c08c8eae9217017402d88498ca2190c16046d585121b52028c0a50c220142107c54100be0174adc405180a200e4485820f12aa21244a785b90072242c424894f0bfa4ba47ae82eb00ba016c16382ba9093017c02e85d50b4d17fe2e586da841f172c107405180a2017402f85a70072242c2ea89550b5e083e36d85f912a1014604e82851092253c2dc964d041e17fc4aa85dd0cce19f440f86dd00a117fe02f805b10e217f48d889392121083e4a7809d050a01748a885f712a1014601c85b92c9a017c02d8051041e593c8d58edf210e46c41e295c7078617fc8d490e5234202d40b7811d006a4bbab27c57f0c35593602f805d237e46bc2bf914eac97167c10a4fb589ae3ed29bec11926f9556604595589ad31b246b44f6d8be23db2b1bc5ef2c6d483e32e920ea5f71a6497d4e2f8d2e38bc6db92a90135577632c94fea6470154991441f80aa577220ec41f0d6610729bec16f1d2d38ee1d2803500d1205608e8e3b073e4a6440a801100064df281cd0392709592613d80a8ac8f151c94e5645a55a5822b12c0f327094ae6025836ca137051c95c9384a027404c77a811b21353fb60408fec9c2b385478696251e59590e0418420ac830bb458e4e8d823e046474652ffa5fe026ab1fc59d0ca958f617381b9271558ee242849aac7319d42d456378a8a07e42b541e383c608eab1ac17b027d58ce0b5963181aa4eda6b0c4e51ac156561148242a0af415c75195951ce558be144962c82ff05fcb0981c2a2fb1aac0b54f91a2fa3e4411f9122ac5b0bb416647418e821ae2a6ec04d0ad1380e01d8e0283af19440eb94dcac57061409f53cb804a4f2ab14c33b00553f061f68543067615ba07bc0f71faa39fc08e8fc0a0bf00243ca4e978192043a07bc0f71d2e047c82f40f78232046c755403d807a03dab06d60d15814dd62f08230a5f700a40128697027e4bec05391839b2a026a8c0d37505813b3e8c08ecf0736460a7b1c65d1ec5589e225838c860b0bb4182562587323c5aab4d1e70d7647aa851d5712ad2326280dd0a32035588e3228844ac4319d48a68654ac3f00c4034561d83de077ab0dc1ef1aad58665fc82ed1781585e160961581be1952b09c09f05fd5836596822917354536148914ca86f0174a1b4d7f808e35fa95dd2bb0ebd4536149802a9dcb453410d8ee486471994191445988b2142a642cc852c19584624384e72599583e04594f2a7f319749fc560b934a139c4d150a3ac16428ab06cc8709ce3242b05c11b1e05578eaf18a1109ce281aab6d1452ada3b6a42cc05910b158260258100ac0313648f455f981ae036432a52c781e24b1aadcc5d10ce216a2ad6c293057956a60bf82feab4f451410d8edaaab3136c9ae554f89aa133a472c8e509ca237aa72d4e50ebd53f634591c6a9e30bb47ae54d388b650e2a1bc05b01460bfc15d45ab8b56200a93fc2c927ad3086230845d184148e609584fea34f553c14c48a9807222a2855c12f029a1b240dc82e328be0be411a91a7003604049c54a9b89be54aa2abca9b0aad3f8e33a85a499c719a433d4cc186aa569a2abc28f0aad31ce2fb8fe297fb1f8485545cf83e257ca2abc5572c02173c0998c732ae219645fe95a92ab12ff65fe8c688b9f1964647813317fa32622abc5cf0aad32363368a170d79155e32c855719922ff40998cdc8aaf053426c8c8d0266155cab885f9272a33045804557829a13641718b09196a19b42fc8b8703ea155c35f82eb05ba0894a1b95de998357e4a51854f247132360a684d9191e2bdc33681331932139c0f88ce295ff563435f46d38ce258222e7d27f198219cc32c8c8d0b9e1964ad68bfd187d173e0a684d9090a1b142558fb50d1a137c2e785af097a0bacaf886d315fe07d45bd4c8d97fa3232660d27f0ce653c4242960b0a7212e40a684d90256534c2fc95b9272a2b8c66092390a9e552aa69c6c509b212ac2368fb529fa1a3427f81510b5e111ca6994f8ac170d4c2e094f8ac131b1425595ed8baa1a32a78d4f10ce217e49ca95ed191553c60a686c50bf24e5491c85af0b821a342558c28a72b19b42738487272a1af293fd4f124fd53f636284ab29f949fe2e782eb026649fcb028c0cab4f0d4c6135559995a55646414c73996a569c639560185c6053426c86990be647a2af7cc99196a51c450c5571890a55c2af6c5b10bee48e2238c47108d202a25fec4e717f954e6a9c9250829b3b440a64e658cae3992673d46b0605076e2a381da99c717e42ab86bc97fb121c41687c70979285e9c384a8829b2ff450b814d19c6329c099926119ad2ff650b95ed16222e3c0fa8ce72c0219640998cd117fa209c26d87bf2c1157b650b8659026657bc58495ed160157be14782e3142e58040998659104e20a441c87bf0d36))) (q (ReplayFast.packedGroup 6 0x5b26036827126714f869f08f40ad8f085c7a182ad1e7951ce19f9472ad7f5afc7a1539fa73e06b2b62c30f1e855b0e9d996c1863e3d0ab5fc2ad1e6d5af61568f42ac9b111cb2656bb854e3d0a954c4cb25515ae6a588f3ead6f1d8473556b585d202040b556b3ad663c341cf9208ad670e5c1cd8f22ad632fcc1768bbc9eb3419411f8f58ad5f2fe453380f316812ade212804f09b603fa516d6af156e28c40788a2c956f03b40778ab6ad5f26244b380f31301570626d841aa90357047765023a902408a81ad6af206a0fdc7a656af87f20fcc7a556ad81e22d72565c66115955aae0649322ad5312c470547c1815a1f02081c04302055996023866106765992b53c65f0592352ab52c44d07255a8ea5892eb04d55a8632f82c91a115976023965cad3f0cec1b8437f80220dfaad3d5a72262458410b8ef8ab4f569c10d82191d65569e889821d1d813dce4bd8a8701e2293a72ccf951cb2086c7b9514fab4e466271cce391d4144460eb81fe9d7b086410d8ebc9d7f453c75f91111d613afe8a7821d04323afab4ec1a30416141ab4dc39f072e3c42b4cc3a3243908161b8802904095a5e00d802906e15a56176926aad271174285569181e645920a3c195105a1c8c0a355b587ae56d425d568f87520e9c811568da59e196ca18568b847e3f6a97bc65925ed5a262f89268ad0f191c32885a2a017046c805430b8b5e0e8418556858b5e5432888c21b043a4442b41c48709795a060ce8a929d9b3b3472c823f1d61210e3238842acff4db42d154158bda5052b3ec5ed0ad159ee1358ff3015150ee212842106960f4ca1d567985c259e411993daacf304d40154aff87c213c4267428d85da2bfc18240e9851a03a414d41d185da0744182566f8cc259bab3bcb7106aa2d8ab3ac0b527014a0e2659282ace74a3cad25671971207c455e4e07809a381c1b84b0b83e607bc585566f84ae07fab36c631053159ae330865f0bbd59a60f88ab6a7e34fc42505667837214b23bdc7830ef559962058372acc710449e356618a6e5312b2fc0b51c7559763308d7cacb726bc0fa8a26acb32a2c0788a52acaf02ec0b55655934625cc07989f6aca719d416242d1851208a41685341a6825112b28c1f329c9593e0f894e0ac9b0d1c26383eeab8f16fcae355eb857a0b040c49617022d53f6a7e9208ab8f07cc20355b98bde15aaacbc45b0c41563e2279492aa2354442ac4c738b6e31ca8a7cee7229e085c8924e9380a63a4a145c28b05353a4e02a80591d2555e6014802100360b8c9ed555583a64ec250bc4830cda4dfc2728a16aa9b134426c8138a9db0114a1a4ab1958e07cc55854e3849e09faa3fd1830676026aa1fc48729b5504e32d865d13414e262f6857084c34e243f985e304c218943705389907a204431186bea6ab10fc1c8534389c6491c3df95eb0d794c9e29480c10a5933a62e58ce8a5df07bc0f88b94929f253c3104ce98b8616e4674527f806601a2911cee3023a422a0d5c72d0355470e10a82af03b946c60ec93b0a35b078411c51a9888e132caa650e582de047487251a1897204e28b9c3b30715454619b8431070144160178068a163027c05384789d1b01dc4cb42cd859a3a3473850878bde15a2830c6c50a6541162a085d10ad53f96222834107253f5eac78f5c9f934f143094fb7887610bc2824205809a081270dc21303f937b6339868e9baf1c6c3da4955888e0f9a4a8d0b10bc524d6026962891cb1014a1f48df8fa620e4a098504919b1b14255868c90e3196470d467782f6030499346658be209fa331c2a3055e5552250c431066e0dfa191c1771bad0b3608f811d1f6d07464b0876e821f538c9c240d181a2043c33b84b0821f41e40878867021e230c882810f1286230c068866310e20144051809d03a21a2c16388f50386068cabc41d18146017402d801f124e0aec4668c1905d623943b082cc821f0144087915111a5043e843915100a1034605280a309fa014483c80d1021d06fe4aa8870821f016c809895523cd034683c80a5014613f4028805f00ba016c4a886570cca502c40b9247021e13949bf8f2b244645cc860904504ea12840e880c902ea046c9a980d11bd9043e4a8866520f2029405184fd013a016c461810f126a248443380f701e206fc7f288de821f00e402f805d00b6488c8b990c11e564114191934303a210e41c180c902ea046c3c49299021d254683c80a5014613f402d89511286219c07b80a3013a3f5a4a8c05100b613944388f2b2182411408d8876919b028c02e801f05123064472488dab1a0c12331c88d10e2198c84388d2911b19cc331895100a1198e46686631f92014427288f48cc73f2433189348cfb12c407b466380a241847e491a1033a0144331867d10324e2427291a91cd622328d4c2ed111b223446fc13311bd468633191c2a0c33f2402884e51185122e064848b09513f2605188cd0cee017400f934305d649fa4b0d3891cd5233605280a309fa23344b086750cee017c02e805b003e005c08084b122e643047959223208a046c0e8886e9cd70a2416648cd919a01444b08663234239ac472828912aa4414a764e6ba34224d446689610cc604cc44680510146027402e801f002e255407d81bf01da065c7359061042e3f228d0c4e500a144160788920a16b120c25348cd80a2230c05280a300be) (q (ReplayFast.packedGroup 6 0xdf41c18f3d01b63cdc02a80c7041a1b3c0308e5089ef036c79b9271018e4c8c02a93390e664cd41c18f3d00225b847a4401387063cf40058f5100223d2406d8f3700aa49c400f857f09ee4ce499a873304223d0400983d907025b1c7a644f780163d44013806f1e96111c27b46f79e9613de26583ee870713dc37b80111e92036c79b80c71ca20e7c9f0857307061e2494c95432dad13de37b800b1ea200447a480db1e6e49c40128f4f09ee042c728811d1e72145470b8f4b2da61b6227bce5101b63cdc37b800b1ea21b5c93880c709ee35040ba96d69c2f111c94144f780223d241cf800b1ea2009c02b806f00023d2c034844709960f9c37584f707e21ea428084648def002c7a886d701b63cdc93880c7003e015c7a686f708823ce40b78e51023a3d3c28884f709963d2c0378d408daf007c02b80ab2dca02a42208f4c8017002c79e86d701b63cdc0bb80111e92128c93880c71c2e4d440368f3f05b24b5a70bc0251c2d1b5e0058f3d004a1b5c70bce172da715cc10a46d79e8a00447a480c701b63cdc0bb84a324e24d44b7386bb1ea9002e0088f492da63d542bf80db1e6e05dc2519271018e385c00593508227044c36b8f44ada7036c79b817700223d242519271018e5b4c9a896e7804e0094036806f1e7e3d2c224823b026a0fbab71d3c11e955b8610880130702019c7284e1780223d2406d8f37018e007c02b80ab2dca02a47a68441087a3d4470b8f4a9bb710fc7a6498381c2038c2d0482f823a3ce2008c027002210fc2268f4d1eaa3d3c417838f077a5b3a417c011087e3d347a7844d1eaa0e247a186171bb63d4a008c027253a260c79e8f41004a015c008882e9307394410d89831ea520be06d8f3724e2031c013801f00ae34a469380a90e1a02ac05f8f4d1ca23ce408e816f26a64c8c94c80010dd201a407080e3072a0ea44178f5280230044b258f54a6970c7c9a58f4eadb3086c72856d3803e015c05596e50152110c7a656cd8d763d422d0c5990b421952b52cf4d01863d029f0c025042949c69f096a524e23d52b63c39f1ca15ae670b8f36ad4b4f8401296a504763cfc13896d6ad4b007c9f08027003200946948d27052a038c10a963f8b2e58fa9f0cf3d04ea09bc7a28f3f05b24f82a57cf4927923d3a9f0cf3d04de4cbc79f537584ee3d5402b844327c14d6e0bc82a91e89417e01496a5071e3d54b678983877a3d3a404c5d919d23d4a008c42f08723d343868f48800b05d402a96e5023a00149ad86e30dce1e0c98c93530012004482f8f5513063d2421588092d9215ccb5c535badca34a46938e3b1e8e0cfc0348395073e0ea47a48f530b260e3a002c17500aa5b940008005000600cc9a98f3b0e264c84975878d0ae620247a4859f1eaa417e2178279267137de7a281751b1e3cda419c057022d1d0eb618f3886470c8c0bc81731e8a3ce436bd6c527650c8e1cf96e508720164139806d0dfa1c0494c878d0e861b5c2bf8f3d2da63cdc251837f06451b5e036827308721d0c02c96e50dfe1b5c380878d073e5b6479b96d3104a3cf23a1c0592dca1c043c6839f00ae34a42b996d91e6e045c14980df2d8e51bc42e8f3a8cc709cc9ba441f8ae6107c79e828505020b94b5185ef0bb20b1c7a1441f8ae615fcb6640658dae1c4202bce5100ae107c7a6905f1e92029c1d286631e9d015e20f8f4d00ae10b4a5740579ca25b9c79c841f1e9a5b9402b80010012060c0c28f371e8a04743a1935a80af019479e96e120be3d2402b8f550b163d0c7a783bd1065015e20f8f4d2dca417c7a480651e7a015c0b680a72dc609dc99c86e71c763d1c19c8df6adcf3d0c9398f40adcb02d472856e184363d4a82fd05f2dc15b761cb9266a0bf417c20f8f4d02f63ce405b842b20972054728441f883e394242cc3c51e9d107e20f8f531a52349c7a78f431e820f1485880a7013e11f482582810be21022331d3c91e8d07860f0823a883f01940bec21b1e7904561dc93548223164c10a4065ad7e3944b6e8e5100ca4bac79d96c71e6e3d0c153841f0cc5019642c8f531ca215cc2c685930b223d547a4843900ca3cdc0be8f3901664e047a380a31a52349c10996c7056a0454a398f3a80cb21647a9858d1eaa164c7a484391ca201947a8818d0302107c79c40659e92128c7aa857302da0444389878d2db20e14032800d00224c8c938c2792dad216604f8f431e820ab41538f3710b249c479c56e38cc60474b70c1831e6d5b7e1dc8d44adbb0474331cf390cc63d0ab6cc4a307054e761e293768cc7027c9388f40883f21647a98e5101663d140538d291a4e3d0c9ce8f55083e3d242c98662883f05b413c8439083e417e25194ae883f107c769806d001a3cfc1c28573296121667288f4520be3d5410e8f3b2dba3d2442c94af830e3d4282fce510166061c7a8843b2db23d140b680a300a634a4693821d1e763d0c0e9885925d60abc1518f490b32195407194731e8e4ea4a57905f0dc55b762cf92ea90b302cc0b6809f0742128c21b885904e23d0479f96db84960a02b6cce5104e609e479f8f451e825b6410e8f3aadb30bf4a4456d7ad763d12b6ac4471ea15b4e97596c71e755b4605f8d06ac2b10a419a83dc822705d402a800b26724d44399800f0421002e004800b0225037606e9614ad9f185c7a956cd9c663d52b65c24b04fd) (ReplayFast.packedGroup 6 0x23a79fd32b071d31762718c5c9e7b138ca5584bc8aab07cc2aa829e90d74324750821721a90dbe2e185fd06de21aa79dc45d0c310d261a483ec9e73196c407940d29fe1eecaf34ecb8cba49aa75ecebd22ee450410b8f349d7b3af4765821d22313cde5c08abb10d62e0a799d45f05f2036ca5882c49e070a3c8464ed386aa1542728c5410ba6436271dc19501da40e270fc1951af51556a7485549c2f116ca654df7ab76186a6f8c1672ca5376e1838dbda722186a6dbc0ef281935066a08a8101da2d9a6a0c0ef01e22922106c20d1f2934a602a80591f79349e35386b5065124d684c901102363bca419c617237920960c3813e9047191432982be9013431c799811b20991d0e36482e7283d1c367958f2f0d763c0a37dd6b3074a3c5a36bc6730cc7363c15f459d8be211e22c0c3d728d212fa2bfd36d1b6d015e02e8056883f03ccab9849c881b09046998298880717bc2b743d986960f4caac438389060d5424b4323813a4b4c060893508410c862f8814c85ab17c4b0742bd8ca2190c15e42cb885a05e43ca42af81fe415a13ac2e7065908368bf823f224905f6354917c802302dc983400f8006001605d85808007000c728820d1e7a09d413782171e823d1479f8f3b1e860c3cb6540038006003c7a480050142004479e82af085e10a47aa8f4b06825b646f88f5280230014b52800f1e92394421683d91ea1003e21584371e9a00447a8400380063cf4b5d800e80070e0c79b80050156394402996d9042e3d047a98f3b018602fc7a68f39023a05bc0be87950dc60b2c001932282fb0e0c79b8005017e3ce40b78e51023a05f2165c005015602847288e3b00d23d1c1cf94ae801f003c1068f3c856b145470b420d841a0abeb528004841b0b547a0405783a651ca007c3831e6e3d140ba800501560284728805300ae085c10d8f3b1ea63d040618f4d02fa1e5499c93230dc61ccc001800f1c7601a41088f47073e15cc9848f4882fb00140618f4d07063cdc0558e5100da002479f935305964a647a386e91c75015e1c18f37000a394408e8f39017e3d02005c51124ed00167288f4102fa3d4c002800b1e9a015c79e85930e19015e7a0800500be015c054820d1e7e07341378e511e86002c7a696e51e8200140298427089611142268f511e963d54157935b02ee3cda157c06d0dfe1d1c331420d9ca2085c769400b9e82001421f8057056900160be8f531a52349c00284031e9a0a14002805727b23cf47a4800b0c223d52005c42b1ca25b9402982171e763d0c18f830f1e723d140b896db1e7e5b243998824800b3d2400282850502109c157817d1ca20c8479e96c11e7202cc0058f4d041a3d542278449081a3d447a5933500de387cb628f44841b394413b82171e763d0c125830f1e7e37dc19186d91b79002e72896c11e7202cc21380a500a6002c02b86fb087a4dd47a88f4b02e601bc99c933510460832206ce510dae1124b718f4c864305f415784271ea60b547a687431ca202cc00580571a824e047a383c1081a553423a42d59ca25b0c4198f38800b0a0472882d5050a093c12c8f3f1e76085c79e8f4324e60c3c79c80051e890b561428d291a4e0c847a142af850a0abc79e857305aa3d242bf860d1ea90b5602b82b508960b542268f5485ab3d44b6286bb1e890ad602f80a8855f15cc0be8f5325d652c41578f4d261e0a04172826b0bde176c40483c525950abe2b9817d1ea652c479f80570c1a3d549ec82af1e923944191841f1ea105f60be85730b390abe728870d1bb505f672882af00ba05f2157ce510016015c6948d27056a086c10e8f3d1e763d0c9ec81d3055e0a9c21382a305aa51cc7a38f4f1e924e046a092731e713d3e7a28f5508965b32417c1dd04290ad602b80a9056a1676728821b043a3cf49758f3a856b015c0098f4d1ca211247a5844d1e924f043c686eb089e3d441d496e52db23cf42ce82b52d7a01a479b8f4324e620ba15ace51001634a46938003006a00cc7a38f3b03a651cc15a96b89da73d04b6d8f3a9cbf19d42d14663850208f43314dbdadaa3d2a42cc42b072e36f2386c70d089a3d54b67905f02211c3642c805727b10f6602b844b1e8221649ec40059e863d04138806d1a8202cc02e8057055a001479b8f4d1cbe3b4c1ec870d2a45397e0618057084e4f626a0c11d2d7d216605f8f3901863d34419cf43000b0ab415382af05463cdc0028f448daf1b5c7a046f78182110c9ce46d79ea6110c6948d270186100e42c847908063d0c061930f064213de2f88280880711e426b847c8707002c41942d581663ce47a096e51e9a015c9a58f42841b045c79b411382e65282009c0c326d5004672881131e82017c7a484311e96017479e8f43013a109c6948d27042e3cec14082d504b2397c937840308f5002e01380111e92002c213843708621bdc7a8400b803e002c7a880131e9a044e1ec8f408027044c7aa800b1ea2007c0098f392b1e3d02009c00b1ea21b5c00980111e92036c8258f368227002c7a886d7002600447a480db1e6e007c7a083d91e9a044c8258f388227002c7a88f410026036c79b83831e7a1b5c93880111e9215fc089401380163d4436b80db1e6e3d3c0058f51003e004c0b781751e723d1428a8f4129260c4caa8401380223d2406d8f3700aa49c406380131eaa5b9c50f932309ee)))) (q (q (ReplayFast.packedGroup 6 0x29f47328a72a9df185c8dd500b8a660604294457f8afe026a137c417278d08c60228202839b073413782309dd7402c7754aa38cba2a8aa75c44907d14eb66ed93ad26ad53a604f80a708f9532e2738b74a9870fcc2f154bdad16000aa57c27f232552aeaa98c42a943030c23e4f7f80da01ac7bf53a1a742088a6bacd751eb9527e0c3844725b2009c6ca546983e6170c7b954438cda1b0286ac5c321a942ce32c90b2a83f174caec540d8a82100a9e0c0b127814f86a77876ea5bf58dc96f4db9809a36e2972cd4113f203cc4d252d1a5a24b944cc53c187ea10a429f539d81da426a993d327037a14b29c8c0b903794dd6ab994d8a6d74dacb2c80ef01da2dc29b5ca0312fe03cc4d75095a13a419c2a79094a6c30674182535b81da07dc3199164a0c73f6449c9062a6a3196c32e8b32a60719448bb50d1851207cc86852f18ca20a4c96f441f86a6107a972d2e514ae03c44b552e581e603b44da52cd8ade0edc2b552698476098a885c6470c7e193432981e0a20b118422d8c6a9e670a4c79950538cda53aa7f6c39d2d3531de1738c768b8b1714b284fbb83024c0a7dac2e71fd92dee3278b7a8aaf15342ab4f438862568a79cc3f32c29294631d8a508a771b2429d4ddb88565b7257fc4d115fd373e056910491cb10f44724db78d8a3ed268ec14f1e85310e0c192f0973702f4b3143bb8776177a31ac65b0c692e5e149961697270b943a24b8d8ce23eea5bdc4912c452dbe269949e96c30a44acd4b51899a4b9259fcc3709ca310a1c5cd4507161082595c6570cba2e1a37ac0b90de91bfe02a81750dfd0c560c280a8861b0c3418a86b88fff19143ff46fbad661bec9024abfa0a64742528c6430ca2192479f49ad89ae17b423688d186c6106a467c5fd26d2392437047cd89ca564a3dcc14d044317c493240e796f619b40738b8d09ca08823b6c54d0bb11cce2fe94cc8da3085497585450ad513b62fe861881030204062448987a2373c1e744638baa543a22bd10b0d1643c21d8c1810f9908865b789ad0906039c79c8b8c842352c416e41e58a8259fa075c21303c9039e7688b9b01d62d443698b9709da039c26f8a0c81d713b43b68b3f076229444d6819500ce0c243b8873b044608840e487730dba1eec38b80e709be233c46893d50c36115c231827716f60494093810b021203ac99c86d10e66122496682108edb3b445cd89ad0762039c16392cb0a2a1db415744ed9da22e6c2768ed1173616bc2e688cd16a10ec67688b9b1a3a2e5c3698b510b9a26b45b78b7b00ce1ee41d886208f732afc3dc928f16dd2afe7688b9b1a3a2e5c3698b5108b62d845bd866d16de120c362865f01ce137c25384a906ee0e5c55f86bd0d8217d417590df17262e1459f82ed165649942f88556970b0b1c3a14abf9da22e6c4d68b7b16de120c68e8b970da62d442e68b85107221043f087ad0eee126c072811928ba2afc1849503167e4d2c5c94d1d970a13647688b9b01ce137c852883b0f763474229906109562dbc5bd951316a1347607384df0cd617f42dc92b0970b3b445cd8673037226b40738515170a2d4403393b31dc52e167688b9b0d8a039c28a868d0b5e137c3698b97141b17f497490a48f1f19b417681e92b1a1b023b6c0e70316036c08b40e781ce1b149a840e78eda039caae8b9a8edb039c3b6430785d2022cb19826c83ef196c6db40e783ee12ac5a88b7b16de26b407383070b9a019c1d8c8030f5a4a345b088050f1e0ec41d7834b06a60dec5c9829d172d0c1e0fb84ab16a21734073862083ef07dc59f830725962e6a183c3072ab91db62e58b9a8a771364b3344ed8ce216e45cb41f783ee0c1e2d785cb28862e6a0fbc1f701ce4f520fbc9ad031e065429684d914a1039e0738b6e83db17c495340e7935a114c32d80e70a52136452880ef28624b3c5bd40e7935a4d6c5b08b7b0cb6120c0738db714a1039e241866d08a6135c297818f119e23440dc8b3f141a2e6c32f84ab16a2115c2318b85157e34742f68b9306a617042ab8b2b05da0c1c6ed876f0eda18143f087ad248e15642a8849b0d8207dc0f6853b01ce13b49854d1d88a6135c29781b9167e197c0c7865b24ca2cac1768d7a970b17c493486971a3a139c5c24a0d941a49129adc45b16a212ac9a8ced1173541b6330906ca34719b424184a70f7a468a37dc6fb24394d2e2e8950ca6134c9c23c85289ca707d472953078bf217f4676509fa1ea427c08e8efaa5a7134c2f683e306c2108a92cc07724b20922941c6590cb630ba938c54904752ff62fc8bfd2a591866a7d8618a4df01b49b04d598a4635628dec04b06e1469e05f81c2a2ff58242b64d8da97a36328bec1f3297a24aa8bbc82f0581450686b9071023a3b0288cc5610bb5443e1eb95390bc5412e2fe904aa1b3196ca0650d583e6429a864c6210dba1d5a853c65d10221a6c3f2875b214d431e0fa87e10ea6429eb368552a11b1974a61507b8cba443a82fc5f92a4d4136176937ea0974ba43614815885620527dec16f03513e5607680f114bd3dce14491a69eb30d8c9c4413d826e04f40c384ce9e133c2c1fa8f089eab3d6c8534f53809648041b84f519eb241ea7a7d32b25393d365a68f4b96860d545a24f499ee63d2407780f313553d264ff80ed16d93d1e36495309e8b035409c4f4381aa05ec09c4f418086) (q (ReplayFast.packedGroup 6 0x63ca684855802e51746cf86772ab1214e2f89248909f07d48534847908e5382425c7d90c5e154a135c5f1011609aa423d5310fd11ffe17283308f37113c27e46df986a3304627460f9da646241c143119b7a0c22169c79b07bd0a5e36f850a84fb08cc26d808b037e0cf41a3935c837f005c14b40dd82f6053c0de40d1804a08ccb1a40a584263f8a04ec0c327b1014606e811680733c2472e4017802e01441638039002e4b2c02840398072005c47681bf10b5017e29e8c7280bb0ccc1ab405b8d920b9c99e402387e60fe47d740219d463bdc2818ef2802f005c068401f8bda234200bc0510d92027413e88bd00460a0400b884f10a6212c0f781b904ea0bac17c934f10a9005e13e88bd0046007c00b88d301e224c200bc01f11b6039402e8021002e07f404e82811d7e16bc02886c9037209d416982eb05f222dc95d8e6a803f008400b81fd013a0a0400f805b0202017402881b9014a21aa02dc021002e07f400f887b01f621fc0f78fda8047014430786c91ffe017c02e805b0ffe008c950863f0c6e18ec3309079058a0bac188830f10d63afc2ec80a5249a21da052c05b0599028e08e811919e1008e028827d003e005c2f7802304ba028c080963c8147227c44b95c710fd008e01185f1014a0fa42f780510d921ffc051805f00ba007c75f85af0bb219d442381b904ea0bac17c86110b5a193c09f954f09be47dc469895b1286258c0f9866d2681211e2f7805d1d7e176433a85f100a2028c04e801f002e023c1318c191fe51ffe02882e51ffe005c0109397222d183e02886c91ffe017400b802110da21bc172860f0d7217bc3ff91688c1f21bc13e84d91096211c307486f813a017400b8021050207f4ab6486d80ba016c31f863705811ffe48580a500be017412c86112b4e57842ec427d84fa21bc3ff886d10ee571c42947ff84fa1ffc02888a910de005c00f814101f6016ca9988f51fb63ecc736831f023a3f1a47ac01700a2007c0a080fb1ffe027402e88bd11ea023c2f892a119e2085c6a348f580a2007c0a088bd0146017402d88f5026e517c14782f9049e594c49048f580a20b947ff805d00b64a84136863f0c6e25f245ec0a3003e5532437c01f00a23ffc051866110dd22a600b8051003e09f47ff80a300424e5c101886f8bde553495047ff80a2017402d87ff03ce0aec17c886f10ee21542e594e510a521be3ff827d0282211e0108017272e01447ff805b003e03ec1019057202617bc28e92a08fff0504307d0c300ba569c2d7805100b6007c00b82bb06260be407d905710ee215442988db1d150b4e04e828100ba016c00b802110a607f4166886a84fb050446d8141013a0a0402e801f002e00840fe80fb1fd257d4738420189564b2a0dfc90500722424028809d00be016c00f8017020222f406888f5202603c40dc8cfd1205014616981bf27760144100420fa8fa4012100d0dd2a6a183a028c02100a2005c10181bf05a6175c164405181a254d4771820100a20b4c7ff801f0042083c08d860f200a1d749d888170591083e02d908a8403014404e805b04fa488c8748201013a09f4010820f0ff23b8c307c05d2246085c8a542019152027413e8039002e0084100890d03e2448a107c0a3013a06f4454827d002e00846e4820f05c6211c11c8f90841f372416988a9013a09f40288fff014a016c011801700420b2410796010bda02441f482350c1e244481b8ecc837f008400b81bf00ba027413e81fd1d7d070e272969c837f017404e828500a20b4c02d81bf0592070c71c90790599070e7ff80a3013a070c40b81bc837f017404e82852ac23afa028cfb9292201440df88cd05a652447dc868b0baa54d43ff886e837f19cc7dc4051837e01427dcc2c905a5249e33988cc9243176475f48c38fc21d4cb36892a90cf0ba404585f104d9205e17485ef2c01025604a80688fff02942fe861323750b4e46187ff102e21dc169886691ff05cc0d442d3a48a20843bb830300ba016c16948c38ffe205c02f805b003e005c47f81012026415c49385151186234c4a180f112073ee480784a32029230eaa3805b002e007c0809057031e017446148ff902e017402d801f002e23fc0809057031e240c49048c39186240e15d924505d64eba47fc7ff126123d602d905729211ffe02e805b0ffe242cac1943691db12ac068481791da23d404e805d002e008440b890311fe175c1429169840655b247fc69501a1205e8ba88ff11ea017402d9169102e491c15d82eb1eb945d68ba88f5013a0174142914ea2eb027400b80210ba60a1410188f521870174ab648f581a20b2447680a500be017402d86d3095623fc30985fd11ea489c8619175094615e450650cd8a6e16c42a84fed8cb2433276fd36301b6060c60c46a38d463c9c76f92208d471a8c7f68f1aaa87118422e8ba6aa73446c3459122a9970d8cb3e539b8a8a074c2b54b0b961659c293ed39b21e13d367a68b6b069e2d725bfd27d29962dfa98bd317230554c63a7959486f3170c1bc552780ee000aa91c37106da17b4aec551387325a62912d211244a0e5c91a477b87f200ec1cb833310b21dec1ac5253a4a642e47a242618bf20982a81c2e105b953ee385877d06b14cde199843980b210e499b50b98d2e19547adc493092200aa7aac387130600aa732cf5b1eaa3d7c1fc90b894e7) (ReplayFast.packedGroup 6 0x2c0403b8c68a0df434c837811d1d7555ce2e094c4a1c3438430f52bfa57e541a91fc5f729811b7e91f86de9b3319646cc555f87ae35e2859c6170bc54156ac2955e9d430d5485942cd859a3f2c750811b20a951f608c8e90946b068c51a523da8fa106a51ac19514690a5e0d182969c2f385c3d85021825a02a2732d0210072046c7324833906648f2ab0cf0523f20e948ff51fb8bf2320a7a8cf5102363b328f9c5f914553f1693589d692733f1449c8e829dff47ec77f8efd074247ca77fc3a707323bfa44bc9db112e2782aaec3c10a65402e80581bd0a654a6e94d8422aaa70e9c1d491f4aa9f3a8caa790ec8f9f14dc2c187cf0aa5544eaa88bc2a0fb17e483e52258d2e55ea902d2252a2648241ce9204a47f48fcaa98ca6a14311848505553869e0d4c63f523f86a20d4c62f4c27a47e309a348c6c50d21453634b914caa9f0e6c87744ed8cd613b2a92d3072a49427677c90f3023a4272aa6c1e104c5424e03389ec9dd73bac84952ab8d421a5c34f809b28fe4aaaaa4c5df2a9152869e894a0aa930de469152118afa418e3068ebca06b01dc1245023842e45ba7e2d063023e04747e25021a06a408c81050ad804e0dc274dd0fd1e2204748564c4da42231341d183a51e59313679183a72469309e613845d189924e649c8e9a8e03363c15d42d385a61c022bcd5491d8115de2a0946f0d3e15a22bac5750aee15e48ec4575a2ae15d48b15549a2ae0e7c8ad5211a42248241d48f0caa8f452cad09122aa7b0dac55f42058aca0812982c0af26094aae21283ea9e53163c7a7424b84964aaa78fd32b25263d3a78ec031005e000a351ced71e5e178478f41c5838a1a8a76acf291e3a178476a5531888214b2425c84b2a620ea41d18eecaa633be41d291cca3b7330c2738cd68c3317e430c5185a30a3bec1d291ce957f2afca9895bd1de546168f291db0bc246129f7d3ef237154d62e8950eaa671c243cd5531ab3e0e5c776551b818211eaa77c4e51419536e94f90f69097478c77983a7238d07de32d81f1101e212c0fb54d1ab9a049aa62c65b10221f941a985510c5e528a854ceaf21523aaaa49c69709aa41b29c8d00b272147b623691eca92318bc24d547d9fca0f22986c4cb030e4c32a39c8f5080551960a68bba95af065c56b5463877a0f0c76d918f2cea4632a30c5651b3d50a6a2e9289a766219a823d5371f993e5677c909d0236405a764d0471f2a2722608cd9f12120b524b7c1f303e22aca454c8a912de29024b4d42912d1299653292891d9230420d9c4d103651b5632e86d490f7136c43d481581662052481d33d120502962a480a49f7703047dd533d8a864cf216bc2d722151b5e16386d68647020c19154378b864ba2506c5c3141900460b9801080bf19bc02f4a6594ca25e40d18a9e92d325a45255427803a022402590e2a3f747ec782839b23f150561a9835113d1501e043804ea803020c0e753efa9de46ca9edc0d52c794eee45e83caa763095ca31524b9ad20efc29d50c3a496430a937c5e124dd13ce24294da86173f941e541b3836613ca0e2c30b038a3c1c1d18f14a75f03fc001538383b61692295ce5d0a554d76174906ca67b0d84b3e41d9a7964b840fe849503b14bc606f82bea5bf0114024816aa5771504ab3833910891b863709052a567136436492b2a50f27642675279851e325a929c5ef254145fe9db917ea49f0a643198496a49b0364b0441e5abb21acc35395af0a66079429749638bde258a922c643058947de05f828083cb25640f251c5863a14ba279c4f30a5d462659382ed167145f62d788f5122215a20ebc65103ae15aa8bac3d727dd45a607990d8a29b134435c51178032024286ec823105d430eaa48ccaa17306bc195508b813e572a6f8c28f05f2517c8a38df0a0f3509c41c5037aa8a0f2a802c3390fdd3ffe0c384fc9fe7426408e8ef29fd30a3c3314fe38b4e1694225964684d3099411882689f8f10fc7a74affa8c207a21f2c4f1099e2bfc6b483e526dd3ee66c782c49f37084cb1c48df89ca4b3c3d688de8caf139432b8f9a9f670bac11295029f3720a446f4f5b85f602a27aac2d51b3e0134b4f4833906648da58dc48516364e1261cc4d70a652cfe59f84e309ce30e213ac6c9037209d2790c5f9100d3c2613481d904613ad68a382c49d171964a624e6d8fbe1facaef4e63832a2a4a72ec0a1014e06f271cc04728c92d360f781f11699372629b917c9b7b36f46e483f507e63e5a6e4d1c507f23e6a01cc0391cc60fcc1fc8e609b7b3e748ed83f7238d224e11485f711264c026a3d539224909ae174826a937326e4132496f915225ba67ec48303ed005e00b92869983005c7904c73802e494a627c017217130be00b8f5493b3005c7ad4963802e4b7a4adc01725e10c5600b831483b7005c0ed4943802e51ca009c017002524c600b96789243005cb104911802e501a486c01727b5242e00b96488cef005c33b4909802e58a2238c01708e1241600b914c88cf005c2334295802e0a52481c017282923d600b951a91db005ca4948db802e4e0a469c0172801234600b92788153005c05448bd802e493a015c017005522de75a955a915303cc077899c913f0654184489786aa276243fc19d2bd121ee0f6855690ef005c6b4801300b521be00b80a7216254f2436cc2f18762784a388b4c90b7))) (q (ReplayFast.packedGroup 6 0xd2c5ee8c1f267a59e4b618c29189e30dc4ee8bab0d322c6e071892093bb2c6c07889dc97bb0fc470d8c4126962f7453693ab175529b633a86610d3229b270dc6750cc2172ca728d23175629b6147931c8bff08f45a3865d201217d40f785ff18824d2c5ee93ab17560a3c70d8c1f24b229b41719091a4d651ac92d4e1b8cea150499e967d06d2211470d9522a01342448048bdd187e2d1c2fc96f70c363104401934b0fc2425c61d5091a0122f742d785cb18820b1ca875009987e2d1cb7b8c412df216bc2e18c3b0a8240245d593ab2dea079cadc8ae2a01330fc2fc96f718825be42e18c3b21be0ddc71786710b5e15042d2865f06020294ac1828f1e9e4f148cd82ad13ba424477480e30236087478f90090092449ab7cc6710cbe17e45a383010c36200c40687e10eee425c0f48c3b1756437c2e88699051e3d3c9e291beadef172c6fe56f583de34ceaca8d332c355bce1cf8f1cab7b194c32295bcade3015c8225641ac822cbab77c1fb03f200aab76c67305913c7678e8068add713943c756e9823a597ab73d1c3054658faa7dc05900de10c499c531587f21db61cb86f10efe4cd4199885906b215cc3b652138b86299256ccb0b034625be4b78b3b03de2b6287dc5d12b713a9e02680470e89385690991f90d764852646cc4d262a3852303d0fb07320e9c75344a7904e4d34b17437d8906181a086c4830cd613948299079191a20e441d883f0f5a1eec3eb92cf094e141c01f810d06fa53ea117c4e50906414c6468839107e1eb43eb822f259d565e2e69596adcb35149aa92e308355b4e364905d8cc241729fac65d27e955862c5948caaa710a41f9882aa23b1de40cf437fa6321e0c251843706fe058a86dc03500d2597c05990daa0ff096413f4ffbaac2554c78083a31df93b768cf8edd043a44727e3cf4f1f8e5b4a76bcffb1dae046c83f50fba1f60e8475256e3a7f64dba295ce2707224d5429551a7a34e05aa107c20f1dc542b600c90acadc317f41885255aaa243da82ec5ed24a93e667e98ea902364172348c6730d213e5e7cc8e5b07363e5ab6ec05300b23bbab6dcddd23a53bb6759854f1dd9579eaf39128a56b0a4c95a565bacb6265aaf5c6452bd552ce35494b2adb317f47a456d78bb233a469156d58ba21a3ab69c44b0a5d5b3e987951cad9b4dcc1e540eb846603aab65d3b304d95b2617485f10116136c3a056c78bde1d12b62d5632d7d5b0eb1b802b03f6240ab60c5d72a195afe2f7854503f215ba962c4e3258a5362a16c69709a6214a961d2c32859469e0bd91a6a56317f433584df25614b0e96194d8a5e34bc432a56bdac52367aa24d2d528924da2b5dc6730d8a1a3a7f2ce271fca0e3c1a184cea70f4e1c85249ad9fca4d5497195c08617319c18540938126265a185c46d135a0d8c1854f618b6e3d82a93cc6716d9024e4fa80ff26d6024ca93897e88b3063c22c56b98a7a5302a94c4df2a5145ee5bf90a4847f08fc8bd56b38b725a962fe94c6ad3f1394b4c569b8cb619745a24a5194a24b8c2b456998a0a5124852568b9676068c4d4567f89b617b43a04d3d89b634f2b3cc36106d22412b3ac65b0cba2daab38c909084159a667485d92249599e55780f3195955f665580f3155940c639e90312af928ee57b80f314753cf62428f3cacc707cc0f88ab492a307ccb3443d997fa0f644a856618bf239b2b2cd2cf25864b529f3c4e50cda4c949f39344957707cc0f88abaa97b4bac8c0529ba53611d2424c58910914376339865f21ba0aea7fcd4bd1ff1595e0f881f313014ba697494988daf0a3c17c86d6aca31a9c35a8330a1730b9c17d90b8abd7193c32995eaac930d4c5aa50d38cb2434ab23c66d09ce359283cd07920a5108e6a2838b084558d62fc80e6a4eb0a0c93a9656a4e349c496b9638aaf308ccabc52f9a5f2039a7d3c2ff1045021e26d80871f4d58a6b10945c9f43136c0438fa08b5b16b41de85a4ac474a74700844b1ad1588606a9608a1c74804b0490e2a7331c24009939905a9585e1e183c51b3d409e3209026a05f00a4817561584be58ca437c18710dd445e88b813ea82b1964407437181120dc29afc0f3191127864f889fd069e278244bd415112d22de07888b681d7152407541b38d9206ca8e0c69d0d421a5c27a853308da470404d846b26bd31ce3298c728caf19b432b51c58d924712191c4db06451f3633687cca5a3050496852e582824b924adc29112b5583eacf825d25654e360b580d52c5540861aa938c87cb13641f29020ac0f589462c558585f25614a2f55f58bfa2d7a7b0c5fd1ec1579e759839b225557361739224a9270ba4a4955cb85924662943c909250d571e1478fb8aa6354c429955bd84260b12981c64f0c924c0a88bd1172b3d56ee04d830f1a151c0617c945f02ce1c02ad6c4b30a7503ae14880ea9f833f0404d55a385f208eaad0d5ad26760aeaacfd3db027d55761e1955ca9af0d9c1af81be87830f041e18528a27303cca6b91390cf1566e2e995aeab27116c9b88b4aa87f52c44dc53ff8a760f146b44c47a962311a8a5c6c9229933ae26f93fe99af086c8a54c7fa61e133416a47319986335c675943f18fd073639881ccab1f28641eb89f4ab1b12c41e75585849e09d2a70d607048139b673694e099cb16e4672557b8b86329a9d8c0452761434e1aa966080ef) (q (ReplayFast.packedGroup 6 0x45746c9809922ae0154050805d1786435a02ecf751d8200bc655915b085633b4055818f17aa165437887990f4e01748aa851308ca0fc41fa8aada3524562289ccab22b6140495184b90a260fd426591588a2702ac04f83ab00f63d0c289405d9b9e1b943be86e30f0600bc1fc8ddb07565a3402e4595a1ae31fc76040999b2a370c6e080a100aa02648b0895922aa32ac8ad83f9228a02fc7608aad0c2e458c30991551956456c1fc805519da02ac6e08dc30b2a59348ac842908ca14048454aada1ae1e9c3d286e7268e3fd45564099877a3ca471340559956456c8af80550a0634f202ad15f00aa455c6c98f75013234f686b8c3f817e451204ccec1013232ac8ad842d19da02ac5ea87a708ca0fc41fa83f922b2455419d94ea97ab063c676809f17a902668b19145017e0164302809897ab1b9c5ea4099a1ae01ac655915b19da027c00886e3187d01566ca915f00aa3b0404c8ced0156451405f90d71a7a3fac08f81431c46373a69eccab22b610b467680ab01423fd437587a91a793fd6676809f1b9e20dc8a0405580aa36567ba8d938176451202accab22b6457c2168ced015602840358d9520e201540bb87951b2536560508d9521ae5b448a24d9580d632ac8ad915f085a36540088f0f80a63b026cacced1956456c05580a11b271e8c69ec46507f24554692d3c922b933b6676915c8a273fac289915899db33b40508d2527924552692ccab22b60e947604ced995615e25cccb99143d336e655915b01420fc41fa8ed922b1331e2b28e069957030c8a24513828203542894c7fa282047c9b38fea987f3b0486b8bd59b9e450408f8bd4983f0b648a14bd5906e3faa5ccc16f16f7363c8384aad87563faa4edc9fb033a25c21ecc539011650ec22983d8911316c44444961a5c24f2c24a43258ba20c92454c6611a79211e0f885c3108d191636385d71b25157e11293f68a4b258441c451f8d1646aa226c5a50b52113430844e983fe09fc89243258bda19cc32f86971f7e319c2a083692cf21954627939b16f50b6e338868c85ab22a44ed8a6b01da2d1213ecebd1f923afa11bc0d1046e4e9c2f795d91e9258dc10a85f720c508de06880ff0bde5764b1b8215242217347f38e83042e3fd20f1c53d247d07866c180d18cc20ba404581e301a2517406a81e104425a24a49967f2c564bec05392ab04765b3a0f0c0d128ba03540f181e104d654740fd823683c309f434e80d128ba0354045866103c25bbc1b092d32ab24fec16d916d28ed0786068945d01aa078c43381e129aa24442018361005608cc9df41e190ce09f434e81e30cc204cc63f81e084fb1a74068945d01aa198432286431eda09f448184030cfe0d8c1b089210bb909f613e80d128ba035404596ef06c24b4caac82d522da04fa16ac0d128ba0354b77933d0cfe022c969827d03c604ac60f86ca84fb190c7b680d128ba03540f1826b2a3a08de0fc930f1821034604584db05d217bc33082d501a200a4013801d25a6304428f869909d1034616a808b05d217bc33080d108d2147c988918281a3022c2f794f305aa3c3c1928445089247b46cf866105d2078c0688aad0aca157c9e2951d046e4cbc69e881704fa14941648921094a15f48cd4aad83c64a22068c08b0bde53cc16a8f0f064a0f84b77929301a209aa192c1b703620ba42f793c3026204ccb77967a85ab078caa882d509b6022c1748661064a1b2c3dc968929263654a6a802709d30404274432583c6554416a8b99267a0c9216ac2d501822ab2192c32503c6554409883ee9733078c2eb90f728c24a22192c1e32dde4a220f1c1e3064a1594aac8d9f087a2e640d7c1b5035e02a25ccc3252c62517258cc69922da4b62192c4db0116219c192945d05d2035404584db0bde58a487196bf02665b1a192c5ef0cc20c7497d87dc83c7022c2f79637267a5b0c0f18019037e2e4a0f1d33d2d86078c06a945c83c7136c33085ef035e078ca8e831d064a0c7c48593990c8219246918d2525fe1a3c22285a3187d078e99e81fb2c6e17bc0f14aad85aa55641b1847c83c706fc0f14a299732331cabe8aad1956196c58c8a2917aa20a4b488ced260e20e4143862d203e3ecc35f4b199632331c5568cab173207bc551490d85d62432663cb992cea336c32e88270f7e566466384bcaceb28a40998bd49cd71974413934d1cd558560c78308945328a45cc47558cb61d52663c4e7198d57de2f884671f423042ab2c46705a953960cb92c2a9231ecca484ccf8cba203a514c289195628a46678cc6a58f07bca73528183de090a80fc65d298218c48b2447f85da11fa659c753272632ca804c0b31ba53fe696f8ff925f6080a7fcd61503fd357e2728d5f20a5255626589549ea31964b3a4e1b967a26ac0d18b8a99033d447fc4c4180da4a0261fc5cb260d30f625c84f49877004c227852e986f42946404a3b94762b0258acb1525de07cc5604c299b96407a262c4c509e92c569778b148d2719c43494c1f846653542388c1097bb0a1ca814bab8ce25b525a3c1a3258d2b8e3a987ad15c52236446904c8bff17fc5a34ae3853618ccab245ff987e17fc61e85f70cba16e4a6349dd851e311cae345ff8bfe30ec86a8b469113431c44445ff8bfe16bc2e88c412bee40242fa8aa70bff2d1c33a85410cc217fc57185ef2b7258dc2b481e703f6) (ReplayFast.packedGroup 6 0x435c0d9915f0a0610b405b83f107de119463f8ec0836706cc954915681330acc86b80b700ba457c04c8503035106ce1c581b3030e132c27f41b3811e10148ad803722aa0e5c21582b321ae02dc1f8915f0a0611943d393350366376a1c5c08f080a456c01b9155072e10ac15990d7016e0fc402e844707c2457c04c81730a0606a423281410f460dfc8a39070811f0acc86b803722aa01741c5915b016e023c21384450892455c8b18ec10bfa4e02047ccdb0566435c1c5915b016e017402a915f02e6140c04c81a90282023a04cc03722aa017404c43ef806e45541ca83971a8a455a1c5c2b321ae0b5c8ae42b589720fba159c67722ba059483882b522be00ec7f580c9006e455402e805522b60acc8ab844519810ace1cb842b01eb058c25187130f1a499a01bd15d00763fac02e80371eea13dc8ab80f522b6001c058814321ae3b042bc8f1d0dc60594838837f056a457a0b2c0db1b4d03d68ae843d077e103a01bc03722ba50cc1e183bf22b6458422484ee806f102c76c402f8a3211ea003d1450f4a059411e8007072a15e419c93d12539001e0b2823d1d821e9407a804d00763fac01780c920e2001c063915b016200dc02e80550e5e373c1f883f50dce456419d890912aa07548af9143085a0e2c86b82b32626458c8a98179188103d6ab680f502cb3b0401d8feb005e03248388183018e1e94038805d10260e542bc8339071e4a746d3867527a24f1460c8edf05d252aa017c02f22b903d611e8055050255b2017c7a522b602c401d8feb006e0174760802f22b20fd4a3d872f0de20e542bc83a90e0a0ce44ac916101ea457c0698db9071e4a7425691132ada17440f993d1278a430ca16836a805f3b043d2915b016200ec038805d09ee455c2bc96f30dc64c6401790d7056a457c0b18b7a805f456c3d2838b005e457c28081648f4b456c8aa805d1b663b02394c0d3095d13de1da8d4486db148c1b690d6881f100416b8d5921ad0e2e01d8feb0286140c01742d79d8210f401d8feb00aa02cc16b86e90e5a0e2c0a081431eea023e047801d07d10e2e21e805508f60db602e85010a2206a40b9915e85af02cc01d8feb006210f402e805500d20e5423c426787563dd20d9c4a316f5034e069833922b60b5c94e80a704ce06cc8b0426781a6456c19c82d71a8a456413387ef22c64b8c94e844b00aa37046e1914506da0e2c1b58ed10ba247ea1c5c4d709ee108a1b6c339008e51d41b684d7238a0a12133c3f107ea0db40238f748367015430b826722c5034e8ad91550366034c216818722bd034e02e915b1d82597c37587a90a0205848ac882b07e24514069852683674554280915b00ba0154760816122b211140544161acbe36c4aa940d383664ef201dc0ff00762f5204cc72b0dce597c760407b87e2102c04c84648077034c26c81410a0201c401d91551d82053c86b816122b600bc1ca807b0af21a9c19c838b257100be056805d1b9e00bc374915f0e5a23fa0b0c159007645540698dc11b8645741df8409081e0dac2b085672b4d01ee26c85332a5625642bc403b807602b4760403b81a645746c7907100760d2c0a0850100ba01547608db322b6148c86b8fbd0e561ca437393471b9e4ea403d951722c20fc407ec43f271d034e02e88ed072a30fc556915501a603f40a0816107e210147ba803b1d821cbe6e780ad2549058661f87a501a503f60698c3f00aa03f42028f4081fb3b044768c3f01a610f41ca8f7500ba015423d83f10f8208f48a28dcb0151034e61f88ed0e5e034c8ae83c502c203f402495a682c32ab48aa8ec1006a4564476839500ba05040b08f751b9e02b41fb92a482c345748ac8c3f11da0ee48ab8431078a45847608aad22aa01740b090d7016616e49c0472f987e23b439783c522b91cbe838915922ba30fc476839500ba0ee4760915719da1cbc7ba914f2b4e055c99f4ced987e23b41dc91570946457c2208cdb80aa32ae0c380a8955b30fc47683bf22b900be05b805d005e373c372934700f651ec1f88aac98ff02dc02e87a70dce373c93f8f7522264cfc8a24bc39d8201743738bc2987f456c76080ff00ba58848aa81411b662f560ab8f749787373c7ba914f274a569a476c4af22b91e9602a843d08f51dae220847a8e5f4fc46e74595a2e6455a289c60122c501766c7914500ba435c94582ba89df185c8b142d7876a4572159c4491a0d04e638a812680bb063c6c7914080ab365402e915f187e435c655915b0a0610b467680ab056611943d2934700aa01ec0178ec080ab04e47f58055013e05047a242b39956456c1fc8cdb22a904e6655915b00ba457c61f90d70a0610b467680ab006e050c214915519b657fc03d40e1a2a60b5c8a14055897204e40a08055013e03841478136827334f46c98f751956456c02e915f085a015467680ab031e140c0b9813922a60acc838842922aa144c277876b0e5e45040d4451380ba457c05084a31a4a455a214c3f92bfe380a09cc05d22be1aec298916280bb01748aa8ced1956144c2ca8ec121b61b8c3bc88ed00aa456c04f80e10272369421448ed828201748aa8cab22b63b042ca8db31b29191e0b8816f22a60acc838405da2ba144c86b895922ae364c02e45958a2601543288647013e37046e180512281144e05088ed228910a625c819f22b10266214915880ab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45748b086f722c6005c8af817702c637943858713038e1e5c3c683dd070a545430493dd015a45147ba824d0469005e0028d4921ad002e0178ec1000e41c48ab800521ae128c8af915d00160e546a485788017001486b8515030200ec7f58031006e45648ab833708620174005915b016a01a437187830ef245447a1801707b9002e8ab800521ae00dc8ac805d24da002c25c84111e863dd43cc86e71b9d00be01d8feb1d8241c4064803722b2455c218800521ae01748aa951701ea457c0c0915d0a2a00bc85d915a805f001486b8181006e4564218805d2cbe02d437193810ef23ce40cf80178bee12e47f091628017001486b851500aa1daa003c03b1fd641c4064803722b2455c218800521ae017402a83f1000e456c00591552a2e03d48af8441005d00463c4878d25321bac04a8e968017001c8ad83f1000a435c8ae83bf2651001e1f8803722b2001486b83f507e63dd48aa80470de90016787800b000a456c28180b7006e4564219817300de017400b80112672374c3938141035a038400280071eea00fc8aa805504de011c04680370016137c6df833922ba4f24053914524d64d2403e825b1219005e01f9155002e023c83880cb01c240148b180972289038600285790dce00148ad80b700763fac02e961f1d81032e00280071eea00fc8aa80470016456c28180b702e6137c01b805d00aa1cac0d48141011a09bc8a2824d04ae036c8a392872aae133a047c0050016456c28180b702e6017402a9145012e458c04793210e564e7a047c03b1fd6032401f9155002e002c02e808e812f00140038f75007e455402380551b82370c13c827322a6450ca4e824d0832105c1868282811f058c8029156802f00fc8aa801722b900fe01b9159001600148ad850300ba0b5a00bc395000a001c7ba800b22b6140c05b817300ba01541e18bc30e561e9c00b81a8800b002c0b9803722b200ec7f5805d000a455401f808f22ba025c1ca83b91d82455c05980690dce53ea04bc08f000a4554005803722b200ec7f580971eea02bc1fb83ab0dda3c3c0894097800a025c8ab95170195025e04b915c8197023c01d8feb000a455401f800b02e600dc8ac805d071653ec37380691d81025e01b80551b82370c7008343003a009c21f80972916104c28786ab02ba04f4953808c812f10542ce9434811f3b0404b803b1fd600148aa803f006e4564005843300ba032c1ca80690dc6023c8ab938106fe457483883c5030645848a280130ae9032e00291551b82370c06583a72a2e458421f83910b16163c8b18f4f04f209cc07040cb800a457404b803b1fd6455401f805d00d21ba439684af06da050416a408f87724572002c00b02e600ec7f5805d011e001483880cb26fa4c843958267012e069a133c00b000a41c4065803b1fd6032401b9159086605cc037805d07164f72065c4a30b2900160658395011e00dc8ac800b086605cc037805d1b823b0402980b30306099c8b0915d22e600148ab84b9066e451c62182b3201253ec28084e1266a0e142b985dd0d0a1ee423a42b380aa02a4221916304f209cc60f9152800b45cc8ab818f000a00dc8ac80cb1d8202cc0298395011e002c219817300de01748048a1f0a021e5c7a183f108e9001606d818300760154054844322c609e4139914522a6450c98782d929360b9c00294aa84cf0e842ca41a7834e0c0498791448197023c06581831d8200dc8ac800b086605cc01d8feb00ba01540298031016601a437186e90f061de4089872d035202a4221843f22c6455c19b84a122a2138430483de8197002c01d8feb00ba41c47608031016601a4371837f0b29023e01d8feb0282050c5cd8f7480f71e043834017828201ec9e3400ba2ba457c04780cb0af2457c00b80550015032e8af801700763fac02e805505663b0401880b300d21b949a380cb0882144423b83f10822099a065c05d00763fac7608031016601a43719319019641c4064816f26a5032e8af82b3000e3dd402380170bfe023c8ab803722b210c419b805d00763fac7608031016601a43718783070219bc02c806f00aa37046df8dc303160f6c323817122a6036c46882b922c60cfc2bd802b038e1b3406580cd1b0e122a1edc03722b210c419b87830702016403780550f2a02a42278512800f00ec7f58143000d0e2e0598ec0856701541598441002e0e2c23e42b3806e4564047915708620cdc00b915507160acc1ed838100b201bc8ad80b7173215cc3008e3322c50f6e00b803722b2023c8ab833708621e1499a87a705661404288915b016e0fcc23242b38f2e00dc8ac80550132456c220847707e230f41ed40998f2e026200bc0170566005c1c5d155006e456402e85010a22456c16bc1611d81005e1ca803722b2023c8ab8337086200ec7f5805d00aa0efc1e1915b1d82458405b803100d21b8c3c183810aea061c00b42b380aa0acc2208caa8567455401b915900ba456c760965f0dc61de404ccc3d033d023e01b915900ba01544ac9155066a023c8ad80b707e602641ca83bd1d8245840d9c5c32b55026602a8729011f112c2888d38806f00ec7f5915d0566435c0478f750286001cb6f808f1eea0acc86b803b1fd6050c003803722aa00fc8ae805d05ae0fc476095170e5d023e15990d70366457c0b9808f080a456c0d980990282023c202915b0566) (ReplayFast.packedGroup 6 0x11b60478b8b01ce5bdc5c785d10bf202c45ad8b4b2b2611d42e691b524764f14308443b81ce02c45448b5a8457170c23642298c4630aa058c0b1011e2e2c2e685c31696319c5c440b181ce17e403a8b391bfa186c6fb8b8f1006200417591890fea491c170828f05ba0894aeb946708762dfa047c5b9167201d402a865b016253c47ae840b05d60a3c073808f2a0502c641e86dd1162039a03ac477171e01d459c96852c6a08aa03ad635157a039c03a8b8b0b72224c188840b029a25a203ac0e7157a58d42e78b8908fe17345a58c6716b6015432d94bf08aa203c3d794410e9a2dd403a822d255e02c40a682450452102a23fc0e7157a58d42e78b8908ee2e3c2e8830104fe37e4a6344778b9611da23ec35f2a0911de23b867a88db11b45ad447ba5ee53341f98e8a88ef19a45ba446d9d42015221dc5390a7a2e241928b8a845b01545258b7519fa269a115c61b10064a3c02a407581ea33f402a407387ae426cb5b938502e21d5c3a887590fe61efc9a6872324a212fc9fb814b0c5e1234247822b045a01d403985e308764c2a222c6ab0d5249d2220c65d105910d60fa8d32886731c4ae3442fa0820e94814442da11e3b9c08d900688534cf4b614411a78a4a5a207c1ef27422b72205cb2700aa26eca388bc4880b120c86243f580ce3a0a1f7d0110d1640f21efcedb0d163b9a1eec5c700ce0f6e0f9822311861ce203bc077152902c6058842887b3265c56080f115ed0e166128ba715c25bd45a143819d9228fa1bfd10721fa0e6c757430d8bf2357a07ac385061a26a41c089af134203d44cf835507b21b4c4d5866b0bfa4334a1b836f0fbe1afc4c087eb04020dfc4cd4385933a268407a899f061a26a41aa845b0b8250aca90430d87ba0c341c283db01ea267c4ce845b28261cca1eec3850bae249c1ec430d870a17344ce85b907b21b4c4d540f5934619b407a89af061a19e4a0993a281eb0f641ee899d01ea26a4ab989a081eb0f641ee899d09ae268c07a89ab0bfa0dec1ef83f51fca0fbc345860d244d0fd64d189a52c164e1cb0843ef933a268c7f289ab06f617f430691d887bf268c1ee899d01ea26ac1bd85b70bfa17b4528860d24590f7626b86d308da36dc25589ab09be28344d485ed06c648f21edc0f513550f664d19413134e0ede41488391aaa039a07ac99d134603d44cf9413134250c494640f58a8217444ce89a32cfa26841a580f52142269a07ac9a3064a269427386d3133a268c33689a101ea267c94687ab01ce491c65d40f58a821744b3e834b064a03d216dc5d105b50eae34d94390eee114c184818f20c10e2e26b81ec870b26bc1c0c5cb19c6268a1bfc2ed01ce26641b6c2e124f10c362e485b50b7e26744d58c67135107662a095d904ce076216bc0f30ea90b0e16184330876486a161d219086a48aa15cc2d51e920decb2a42b381e625ca141d2cf20ee0d3c2ff426fab1e28aa135cc6304cf53742b5425b8432395a12acf711ef2085c733424d851e3ad20f5cce30bfd078e32d8d64838f08a423f41b384aa078483641a98a8615ba0d3c9f51d1a25fa02ed65700b9067e58a913082ef17e426d85f107b10596336848329ed058e2728d1082c351b4aad415d8cda1394241865b264a5a346b0882d1aca4d140b880b70f7a10bc13c96ab0951055e9b593ae82270e8c73b4109899a490a07dc66124a5010e02180d502ae03ea07ad54b134903860798a9e81a7157c13540cb89ae47a202acb690cba025c5f8926b00aa2eec04b82ed17e10236403837480ab023464e809717e2015404ac2eb1fad01560468c9d00aa2bbc170828f0cba025416e408d80aa2bbc147869921aa326c2f7808d28de3efc822833d01c65bba04bd0d519361974046950d26965b042d78c9d185a025c62b809988b61cca04bc05515de023486a8c9b269632742fe942d19224e546434095993e023e11281e280ab0154046ced11941015664f808d17e21b5c02a8bba811b327c02a823d28ca2a0c4fd819506121dbc414865d16d10156b7a8b68807f0bb42fc866d185500de1db92e2806300c401b805503e601f201bc27f011a023c1ca8037007e0154334894f25ce10bc13f82c92cae46642ec83c3077a15cc76d918d231e5b74019833307021e140f981f103d6228c36781091b1e4202047c03f04fe177cae5408d8592465203ec1f1157101764c881ef1351015601f827f00aa1764ae54055806e00fc3af88210eee00c44b7830904fe15cc1649199232a177c1e183bd078a46348c791931db61dec2158f8928c6047c08e8ffd05864202018c1ff006100fe2e580368077170c554403783fe2c54018c27f0592446a017d0a725f1005e8338eb3023a432a008d1bf1dd20874893400785025942002d15d000a0e547608007006e456402e83b9077a0ed48ad916122aa02d41f9833503650016008915b002e001486b805526ee4572008c03722b200448aa8ec100ba597c0b086e30dca14043bc8099033e138c8af4017802245547608007006e456402e843f0896456c8af83a52cbe05842ff86e309c24472008c8ed0022034c0034011a2e6001e00290d702ca001a005c2d90475001e8389157006e456401d8feb00ba3b04018800b000e00442504007801600ec7f58ec10062001c83880c9006e45648ab83370862016400290d700de01741ca85790742)) (q (ReplayFast.packedGroup 6 0x1b5c363865f0e4e237445c806b1cde22ccae688828e4f1b1c32f87290e4e01d2394c06d27f11c9e45688c52b9a0164440471380de01b446a89650e2623ac628895f0ec51c4e383813311411c2e037806b00da506c9f5470791aa24cc0358e6e8e0b1b5c44146f7853e539c4e180f117811bd67fe908102363b6a375c0f5270a0a72373c0c308ea17c494d46e5a0aa3e62367cf0904c91b366d5826c8d7f242cb284685a1da43cc2a790ca8b93172453e467b80ea03d44b48197147d19e610b91348cef1a6c8b2875b05120a7c0f78acc8cd355e40a64667aa6e07c4516465790e60cc2323cd4b1a9a1ae231ed31526ad08c60e9823084b716e42e18a2284ab095412d8e5504363daa12dc21d04b518267b9829c8c0f539c14e410f83de07cc558810f15e1181607f93b7279621740f096888c03158c2ed407d8b6a01f45bb45b583e616d2252c4a525c631322e7c85d276d16ae2d5861a821b13942fe855f2d321174a77810c8b9327d45b1939d176d16fe2fc91ce8b6b07bc57d45098a3a03ea223d0af1e26047487f44398872259c4c2819d131d10e651a8ad7145d0d8e82a83a9074651f473b4337a0b23a9408d8fce85a7276c4e441e386a63b0a0cdc69b1b321d6cb36419181e21d5202cc4e503c657240f183f108ba357c30286030a0219b42728363087213d470c84b90a12066c0c88fff088e112c7188e2500de016419b82d28a13140421c81e307e2386422e81410762365a21cc1e307e211746af86050c0617f4280866d09ca0d8c71e8475072a10e46ce85092a361f4c21f843d272638ac71a873d066e4f7c8a844398a0211d41ca819b032216d421f843d1c5638d419b806f087116d6a528df486c717e46b283631c3254cc72043639c924dcc71e41e383c61964272866d1aca17e486a80e683c7078c1b18ca5090645a4073436389ca19b42fc8f511ac9078e2da85bf0b92078c633860d06c617b427285010b9e414c41c88291c922dbc7ff45cf98ce17e47ef860083c716fc2e485b518ce139433685cf03c657c49ca82ed0bf21806b608c1a83c7336464a85f903c5173e28084f50b6a16fc633860d09ca233a2e4c5b50b7e319c1ca854d0b9e28a42fe810d18ce173c5149369107e1f5c96a8a028b7f16d42e784e50b7e11842af830d0a0a1f4c3a985c90bda039cb128d5703ce411465445c98ea6039cb128cac8b7f16fc17685cf09ca19b42e488390d7a35545f08c53269615f22e4d57f04fa065c0b1c16301cd16fe9bf883f0fae4b543e6846104f916d62df8fdf0b6916fe30085bf0b92181c272863d032e57743048c7a8c7b27cc304c5d52a19181e303904d17ce57943e992d5138d181e41c88412bca1ddc9b08be68b7f16fc5a185e5a1aa21b22dfc4e508c214143e987532bca581c5ae45b58c0205042df85b517b211841868be88b6b16d433885d10a021b1ca5345bf8c0216fc2f2928f0fa64b5442f45bf8c0e4dfc41f87d70b7d181e17696c117c518062e7891f18be179694787d325aa05722e7c65719c517261ca85fd29de4da441f87d7021a16fe96a89e88b6b16d42df8c2326d220e43a98b432c4a30722dfc5b509ca11842af85050fa61d4c5af962518b516d653c855f14d1143e28781511cb9167633895ec8b2b12ac36285d70d1a5bb493d429d9382504c14e8b0e8aab435407a429d936a26dc2aa840b053a0d2ca4b429d8b5e156414e892704f90a764db85c3137a26d42ac85b706fa26fc14e89b28aab15544e0458f8b9a09f22acc9c12dee270a2aac0f50cba17e437089b687b7156426b865f0d8a07b413e85c10b1e5a242e083db0aaa51a47e183a5219115562e085548b1f018c1ed4579858e342a2acd65704fa17042bc855906a626222bcc7d9199d15564da896b06a603cc0f9829f0aaa52443ac427d93ca17e42ca857904fa261c2d7950d138a03d432e81ef2dea49ac92d89b1101e0bac112828f256e0b7414f82e305a909f62bc827d01ea54342d7957f128909f613e858f10d909f613e85af0af217444f185f70b2b186c401957f01e909f64e2859513c616e429e85f70c36200c3f087530fea179411280f5212e37dc43682eb04fa079c6ab829917ba26c213ec5ef0da209f22cac59d0bea16544e280f50cba15e425f81e70bde150413396370b3a17d49d589b12b0617fc4ec964713bd16762bc86710cbe17e42ce85a5210a0ddc717858f10da17bcb1b8fbf04ce0ce44c1802a8b1f17e42c7459d8bf215042cac86d0b1f57cc2bdc1f301e915e64f381eb8b9607aa2bad537072a0d441a9889714e203b45aa456b89b24d722afc4612d3d152607a805d29cd0dfe303837e8a331a9cb65817c8a27068c446450f82f6236a27bc697163113be07794e48917190c24544cd8a923e6a25fc54121f512a634c93e4894318f4639448f80d64c12246c66d11bd122e31d930288ff0a8c6234205809a081223bc5d12b5d11b6171869910f622a4436443b85c60b72116c0f315461d540f3834b271108ae32e880f0eaa4adc1a595b3053d02c632e880f03de41d2047c53d29bd01d607380751712170c2fc880700ea4fcc5c4407580ea023c9a58477171d023e03a8b8b0bee16e40478b8f058e18347088b0e811f2e2c2dc86670cf501d603a8b8901ce02c4115407581ce08b40478b8b00ea1504b7b8b8f0ba211b44b181310875) (q (ReplayFast.packedGroup 6 0xc86037806d27d21c8439287f30641098604482e1048224044778241040e0a0c6c1806f00d601b4a1085f90e161fec47d87a10d8a13441fe83ff20da23dc229845b120e23f433685290a7254a2044c24100de01b4044890128421fcc1ba88ba81130a0c26982071b060b842f891e90112193c248843d00de01b4a1087eb04c23ab441382eb0cb624c47b6892881130b8404486290c460a0c26982071b0617c48f4806f00da50941b440898112137c14184d3040e360c17085f123d2081c037806d087a417ca1040898506134c1038d8305c217c48f484cf07c6022421ec89b12a606749f484018e461dd418443e389a6081c6c182e1050617c48f4806d0c4618a41b485f929810da6103889b12a650749f4408987c6134c037806d28423ddc2fc87f50fd60bac40189310be20224200842506d23d44413440188a61872141c96500de01b4686865d11a9081e1418133040e253420087130f890a0e103828311d5103632d88268803081c03785ea8507081c39488d4840f09041038282868f19cc4ee431581e20152141c3150506053218ac31500da0d1c16783e785da4b221a4c76f06050d1e141840b114a01ac036829d1172068c0f794e106110c5614188a711ae01b418a43218bd2189434d4315ac3a22ea141c3e705060d24035806f06420d1c7cf961306290d1e037834900d60a0c2008fb1068e1caa200c28300d601bc1a4832105ea3e7c1f3848718863d7c1a38fad0e4e128c7d28fab27923e8c30a8401218617bc7df440180d601bc0368f810b163ebc2a78f6f29123e3a1f3c48706420a0c1a4806f00d601b47c080a727d90d26190848706921124206840086930d1c190848705060d24035806d05ea3df421e951d277a0f9a21ec06d00d6310c7ab8f850a4e3dfc251872687cf04fc01380d5276651741f3440186420bd4035828300da3e1c1a38f850d763df21a4c321090e10321a3c48709e90c8609583470cbe1ee4141806b00da0c8416c8f7b0d123e0a190d579025e0a0c243834705d2197c3dc83210692367c6088087009614621a4c12f2bee0d2426d8401087a21543738867009246dc5a8958286930c84037806b00da53cc7c082330256002c9b995651f3e3ec427c872a868f121c262834907da0d1cac144c5850601ac27b848705d201bc0368f8105b23e7c27d955102d63da428184c51f59140e037806b00da1aec7d884431f52140c4a38d7912a513ee141806b00de01b47c082d91f3e04ac24384fa89ef13dc37744fb80d601bc30884fb1f621cae35d8fac8ddf0a0c243812f025601bc0358d1d1ed2045c27a8f5f1f5a578c08e8e6089ef121c90083ec890f04cc24380d11ea233e403688e727f2039a243c6ef09ee121a393c8f705da2382383c7c70cb220b2382c8d718a222ea377c06d11ae4fe445d448780de01b4243428380de01b43778133050623ec243c95308165084a6482ce850704cc045848705051bbe3778953128e17e49ca893a8ddf022c141806f00d64fac385879d0f7e35ca27bc2830266121e037806b00da4fac3ce934d0e16239c1678900850701bc03688ef1236508470287fd122e1d9c09982cf11b1081e141820705d21c1a206d16d27d9081e037806b00da1a641038d2d081a34d2103d2fb0d324de411d820700de01b46b58dd50dde527c6ec42838d8a01bc035806d05064dec6968dd526f21cdca4f952a85070a0c45184c311810a0e38382e3090e0b8c1414487890e228c261c65b1a3d121e037806b00da121c078872f114a09143a487eb2842239a243c06b00da214442b8c510ec61d34122428380da22acb0e88dc8483121c120828305ce01bc03687070d32089c68a840da65e13da141c487048210342618d83050622b407a88811146492407784d1281e231a141cd83081a4b2c25586c90e0a0b9439582830e4d1c16035887d10a21c1445742838cbe22cc8a68283109a4bb4434428380d603c4a07828311221ed439293fc8e57135c429472780d6221c42f89150e0b4afc9fe44c3848223043828864881b1034460886509861c1644580ed0e5e1d5a261c23d0e4d103611e865f081a1c14456888109864aca382c40d047a1c14393884c8e0b103411e80f10e5e1c14393c2e709861c1e4599600898701b49bd8226881b103438f92b70f5e130c0798e98898703d4a8388c4881b01ac9fe814b048f03bc07a424184821c1c450424192ca2354120824712ba4f8c3fe876718a20be44754247848e121c364806f00da524c6bc894c848f22d44b288d500d601b40f7840d0e92091a206c06f00da244a120c8d5090e1364036872711d61a6412080fb12ba170c0f9966112c9090639388eb090e09d40dc86c900de01ac03688b503de090420687490c661efc099894d245e2a6c261472798a21d8c389c7f300da01bca1089648bd74f4c49944878e26121c2f58879090e1c4c2f5894d11aa24cc078940e8bd71cac2f588c10e4e1f243b38c510eaf1b5c46e473d895e4b2a2f5c8b300de01b49e9905b0f8a0d2c3f9873d01ce4f8c46585eb1f7e24b239ec06f27a61f243b387c50f3e1f0c3d7940f0d8e197c03595b701e6314442b884d0f724fac42f472b8e5624da397c76118a11cae43488c7124a55d436b88e28e4f01bc9e992411245121e3898957128e24ec243806f098201d43e4876718a21b5c20547138e26) (ReplayFast.packedGroup 6 0x17342309438890f07bc81a444997561a9c822443d8d162afa21dd4d318d9106628f91ae881b3c5c3458f1a88033344b408c0e87ff2e1c65a8bcf193255d403943fd99a61b4c66543df87be3b8a1f1c2e32c010e0e0788ae286d3335c8dc435b8b9655ea190ced100e50b4686a9536859f03c42464283a336185c8c9426f9666098686a8bf2848309045f7826100aa27e4642969c84835b0412042618ce623342eb8241834e2d9a116c1a300a9069e86a8c92829717e4557409388ba0c32039d1f300e6288407a865d0dc2283a03dd57f10061872039c24102ca09841378073034e4dac07f809302ae028405d83eb200101ce0008261143209044fa816512fe08b4515807b13ae03d443a8a0326d60a0c51385ef00e615640a592b70f5e0a6cb1d828706960be4a2f856f281a52c48a392448507280c0b2824113ea25fc51580f503e64082130c4d10d2e03d4515807b13ae1b2432e880f0fb20984172906d212e289a130c1650482069c4bf80f51cde280a0b2c07b13ae1b240b282612926265c07a8a2b14060524099876705a20a72130c165048227d41168a2b01ea28641378a0304c20a0c514959b281a09f44cb834f08b607bc88f922f22690a0ea8f87fb0f8e55ba130ca1914060904137807b13ae27d4515834b04c2492c26f84b709e509861a5827d2a1230543ce424b8d9221bcacf416584960394513824113ea28ac501835502ca2864b1d92bd2add0596513824113ea280c1aa824b01ca28ac29c80f50cba04cc14e828902ca283a125ca2b144e14e412089f50496280c1aa829d140603d41448a0f090619b431a424b80f6275cb1e8071048227d45158133143209bc5018355285e55ba120c22d00f6275c51580f5048209844cb8283144e155c125428380f6275c116824105ce1b2433088a90bda48943248a190ade54ec501426183720b9c26b86c90be2495c0458fb528ba4f6c1f290e28483135c116807b13ae1b2407a936b04c2156434c82df2da6289c14181ed01fe0902141c2610ab21a6403d89d705be5b4c07a897f2cb62a8c5014261a6d6467407a424183e6350a116c07b13ae098412080e5045a4dac122c08b2c7908b60f380f5048a1fa43ad814304824dac12287df0f7e27d45158133045909161228a271456079c4fa86f31405098612281fe849710d414e4245848a4adc0a5424583ce03d40a180f504c2090433081e700f6275c34c82df2da609142b18299050e0be4a2f870118e2092c13a8251034e3962122c69900f609144eb4261848219840f3807b13ae03d42f78d570ab21a64122d2b326d509060f380f520ea052a116ca19299e283a0a5cccf01e9050e6ab829c80f701ec2aa8a2680f703d432e807b0286203c95b814b0dd603d403d81431456052c8b2862d050e18c432e88110fe620a441c95d71f6651120a5c0d126d5050e03d85ef1456052c07a865d13ea09bc407882710524adc3f588032a3e28a4acb89e7283e54140f381f90dee4fd4a6b936a80f728ac07a899700f65bd414e407b932e03d4180865d00f61a6c7e293f524b61ddc3a7875b05d6089418482490532050c4bf82870875081eb48863322d1052e07a865d040e289c0a5897f1456280c9b58aa30eaa20442a78f20840f081c0a5c14b02661562103c14b0ab2081c17080f5060219744138a2b248e1fac34d8777051e325c514867505920c0c1758fe8840f25fc07a865d132e081c4fa81ef24b1081e103880301ea25fc501822d0b5e47cc30d4207a51e280a0a5c5bb01e9052632d869a828b16e445f40f98f660e0a037cd012882179c36e92dc80db1ad420c962102d50006768800080d7310c96b823b22160094b1582c480130a8c638400180020024120800100de1c7c3d788bb11e23f4447b4001800201b4451806d00de00040358851032a03b4200814480db01bc035806d048a1d343b98309032a34dc07a407b83de03d2037c001040e21f4261888a8013081c120806b110a01ec45d400181f200040a4800900aa251c037806b27a61f2439293fd00e90006004806f00da052c3fd87c704c200046bc800900de01b47568948800300240a482830d8a052c3fd87c704c21e843fe87670e4a1fcc1038d83048201b419088f9059e0004471891705c24172190c14b0ff61f1c3f5806f0982189c413414b801201bc036814b28420986037894b1ba225020a5c7bf19de10344974149840e01bc03681490f8a1fcca10889a82930024103889100de374444740f9840e052444d8207001203e44484149801201bc0a493e90e3a1c943df941119ea231a0a4c009048201bc03588bb11f250443e4872500f503e60378e048113196434d407ba7fa23c2006c4d123d10026004800d00de01b4a1087fd0ece081c04482cf00f6220a044c2410e0901ee037806d28421ff43b3872500d60b3c45c829d032a0da2006c2410012081c035806d1136239c48082cf0eca1c8c48780e680130a0c1038d8305c2022413083210012254c26888b323d100261708283040e360c037806d284217e43fe87fb0fe61fd439287a110060f8c00088950d8a13448369451113100060068009000201bc035806d07fe51041fe83751d5a052c0a4845b032a0d6c03d80f887c70b8414182071b0601ac443891909a247a442f8195115a0da6076814486430da43858321110d0da644d8d771235)))) (q (q (ReplayFast.packedGroup 6 0x7ac36b90d500ea113458e46e190da5a6c07c81eb0cbe435452086c10d8e5732360cb2f2d2a04cc58e45a586d6130423a862929f9149618495e50edd11b644f83830edd113602c85fe87c71a641f1814c870b5a6cb5943118d32169207cc44d01f20e1459785250d4e07ac32f85ed08da039c4368a410bf2170c188857d832a03d2226c385168611342f780e710da4a0c2fc85c306511136292828f070a1ad435381eb01ce17cc2fc8145089a2d3a0e3c1c7163914961c280f9165e2c74073803f0bfd0e1686a886d01f20e145f086b50d4e1a7c359906d159e07ac2fc96f5173a0a3c0a2844d17bd0e1635986b503d61a7c86a886d0d4e41b42f6865d10221a6c41487f30eee20e4b4a83090606063c175857d2d6614946118385089b11345d5457d83d619cc35a86a70d3e1acc8368ae715860a3cac48c97089a2b92292c65d0d6a1acc40792b710221d340f78add2502121c12493f5050e089403880e505ba05ac52a447b85da1494a7843298a7211ea07cc3290bde21b40f585f12a1a16bc36b85ff04fa15f429c86c1212e43443f38ba901f22e9a360cb430c1e2d122bec0e7175e55d4619432983d654342d782c70d4e0ca45d5857d0c1a3844a63432983d654342d782c70d6a1a9c43681ff2cc617fc360832923ee0caa360c2eb0d661a9c336934101ce2b9c86388031072446c31086c126fe4c4c22984df0a5e312a314d37100e907ae0f586288c6b17e4313462996a630d42ff947100e5189e3fb883b287a576a312d45f044a4a02311c1e10d92524c2b582752762130a21ec8290edd073e21e81c4833f07fc0cf41b585ce06d4041953f039d1856173938c8bd7110c3b445e981ea290c0778b54812f025caba840a8b93150cb1b85ef2dde00ac7538570842344049c241919d0a39d435d8e8082bb0574514940316f10576108815d0322079c5bc85671802539c5e382e11d960bac1a3421182ba06440f38b790ace3004a738bc705c23b2c1758673127a0a3c108419199162de40ae85c9197e17bc2f485710696064450545e996f219742f48c650b9232fc2d785d729a617fa2f4cb790b9232fc0ae80d11522081c64545c9a1aa2de20e6c1cd0e2105765bc815d197e2bf4427815d0b8632fa0aecafd02ba2bf42b38c011416172465c8c8b0cb6512a2e4ca0b16f207bc33985c90bfe179e2eb88cc8b93019c2e682230e7e203430d85f9198905760ae8a288acf159c5bc8a0b191603c48b2456796f2156414486d7178d15667688a2882bb05745bc43f5851e0fd4170907d105219745b6814501cd0fd69c9828f0d3217bc33086750a8203aca378ed12afe2dc45aa85d104ce508c6278b650da6090407394f500a909862f481f18b922fd40f88b3307ea319c13043f597c617245fa81f10da6015422e856684df1a1c3448f2c83e32ccc137826117b617340f885c917ea174469183f484df2f6c4e480670b9a07c42e48bf500aa09bc2ac84610ba2034423a8f268acf2fdc1868bec83e317ac2f38bf315a217245fa85c303e22ccc27490c70baa1ce42b38bda8bd7179c5f98ad117f23fc459945e78bce17a67688bf88bcf2b4459985e70b922fd42e8827f089a17245fa919902ce17345ed444d8a82174433a844d0a82560c14786990cc219d463880e30d6a5bc47df45e7a58e2e7a1fac9c9166619cc466881717b603fc76483f48b934d44b5945a585c647a22b3d5fd1391156602a8a5f26a2065c85b4527a2ca18cc86c436986d23b8a290c53d221d03ae0fc80ea83c3135c0f080fa8a3f584c9554407aae62b0a0aec5cb03de101a000c00102b9140e0008dd28943000499b43f780021bfa165c00105950fce00087ca8767000499142fd80021bf217dc001143d0ade0008794802b000400a41bbaa86102a0b3c3f30a82174c281908705fa521c2b486a71756059c2e58c670766084c2508389263e167c98d83f70a3e0adc17d80a9106a14840da81ba8a43415c03941bb831e06eca8d8dbd0b91147e35a86a71a4e0cac6e580bf27b112862e996cd0a410fde83f918d22f246448cd8f8907ee178464143b38ba6150433a83b285fb15042e985030ad21ad484386752b120bf415b83b3aace0ecc2d242fd8a82174c281856907e619d4843947902ce1ad483f9589051e1a7ca3782fd0d4e2eac2e586610582084c28f8049094230bc9dd814c8a3f1bd4039450387e6059c2e9835f06ce159c4828d0b28de140c26680e322f9140e1c481670ba619d433085410b960ed46a88d0b06be0d9c482946f0a4e23d4224c61101490fce0b385cb0ba6150433086750892566ca0f8e5106be1a7c49083f3076a149c47a821308990fceacd941f0d3e0d7c33085411ca224842e984cd0a05059e2e985410cc2383c1f984cd02ce566c728835f163623d20b3c5d307e6059c28f84430a8213da28fc5d307e6133428f83ca87e7059c1d9c3890c21059e76885d30a8219d429080a502ce0ecc843922f2331059e2e991e3070e15042d28c67263e059c1da855882cf174c8ee8c670a82421c2b491cd02ce1a9c1f9870f1756320a2acc5410ba6383c3308d5107a20d9c49088f50a4f037cafc901300e5147e2b385d312b6174c707946f0a07038c47a44fb8382443227cc6591cc513de33a86110b45131691190e880f7117403d44c38bde07847e044c19e960d44b2444b78cba) (q (ReplayFast.packedGroup 6 0x62c0d686610cbe0de49b983b9035a16bc330863b0c6e197c2d18ce8835b07640c583c50359076601986610cbe177c6fd41d78bf232b20e3c033043634120d6c0331bf5062e0198df28313377c019c189031600cc330865f06f234820c5c1c70066062cb3591730359062e01981c71a8a1abc35681d70316108a0ebc189006619841b581ac838f00ccb3580330cbe071c2598e44838f00cc006865f074212cc71441ad8066003432f84b31c420e9c722418bacba106a0c4c0332cd5028ea73840a8067028c2d786af0d621a9432f86ad0066062407f93b3063e191c9b58dfd274d062601993b30cbe0c7c0f540338066028c0d685af0c6e18fc32f818b05920c3c0e38cff0312087c1048fb8831336240c485e4838f028c019865f0cc23b4458a81c703ae028c019865f03b216bc0f98b7116fa2d8c307853901cd0766330865f1986329c5ca955b2aea1eac5e987bf0266476c39841d7ac2e366c68c8d8f023a36020e3c65f0641062e330865f031601cc07a8dad03e6497450441ad8d5e1ac4b3796328317076413e4033806603fc32f8cf101673b449b5403381fe028c2d783950cc2197c0598209031603d4019953703e6087a019c0f50cbe01cc10486af0cc21ac435286ad1a7e191cb5382ad0602087c69d81f30066439489c89fc831703fc35786b10d4a1ab40c58d3f0c8e04741568d3a8317046c08f81c71b2102ce07f80a30b5e0e5435786b10d4a197c356818b00e6075c280955d05aa34fc3238d53016600d403482c90dd20c04187872d035a05c46a742d58d5e18ec31b86a52816207c36e86db0c4217d4b6c84530b5a14ca0ebc65f00e603d407f86610c6e12c47058d5d2a6e0b2418785c52b8e0a720c5c0ff0cbe075c0c584b11b36047c6ae41d78c6e18fc32f905712fa0b220c5c0a30d5e1a9407f82d50a660ef429786610cbe062c99d827d004a00649cb82c90622113c4858ed126d6075a188c6610c7618dc32f8e9e85ab028c35786610c7618dc352865f078a14b407b818b00260eea0ecc18303b109f66c886af0d621a943568d0903b2047c41b864683d706e4b5440a39da218dc31f81eb014e4ef4051831f06265b4415f41899b12060c16a40a383d609f49de865f00e61ac435280a3065606240ec40a38cc2197cabd807328b633a49de863f061e060cb2980a301fe0c44095844d0cbe01cc0789375025a0ffa051c6610cbe55ec039945b01e234fc0518d3a84fb197c0398da304fa060c6c241eb8cbe0c9433080a9050a13a40f586af0d4a197c1c4952f088630ecac644e98cbe01cc35786610c6e18fc35886a50d5a0c7c1898e0d28b655ec07886471ade0afa192c65f0cc2027c05080bf09d209ec1928ed100e62c546c48cff0bcb0b5408f88371a8513a605f809f0cbe0b2470684e909f7172c03944e98cbe0b246c896a1023e076441b96a6889b198432f8bd303e62cb201dc6610cbe00ea1c2c5f917ad07ae67481ea864b198448581fe862319841888cf719f633fcaaa80a28623198416a8d631b12046caaa8d3e85ab198408f811d1a76173c6b341d983b235c210fc073043e502a13ec11d1a4107ae32f860d260e39320eccd09023a36420ebcb151a85071e1568d6281f303bcb2c400d83d6076407c865f03ae071c006831104fa17fc1c282d5270a1d643d983251862541c537432583ae07ac9a5886d21aa0032188c1eb03ae1b5c19282d504fa17fc0068385175a29545d495070f6a0c44ae1432583b207ac0eb80f90cbe071a0ebc27d0bfe113419281d7001a13a418888b689d3076407c81eb14d609ac5d4444d83ae113400683112755113600681d704fa0c446ab87590f6617fcaad8bda864b00340eb8311064a0a7c076827c864b4adc667800c862303e40f581e703e6411443641d783d607641c280f917be075c1768bad04fa09ac537819515560032135c4d90621075e1c28bdf186200340ec80f903d609f40eb8a6f09b20c445d695750bfd075e006865d1c3d00365a2800d165e07ac0ec85ff04fa03e432f8cfd1482071e2bc92b2801b2d140ec827d001a13645208cfd0bfd00362ff8b4504fa003452095072a82227a006c1eb03b217fc3368301070a2d3c33880f90cbe0c4458e96410f1e30ac27385f516921a5c006813105d22ad40e390450ba215047df826703ae015c9c141c7969a071c07341d983b221b413590d500e909ae0ec826b0bca2d149308b4883b309ac1c281d9169e30c4622827d2b6e1ecc22041d983d60764257869283b309f40f585d101f23efc9a5826b0ce6197c25782db0d3a4aec59f84f503b20ab48608f2b0de6047427d426b8d821bbc0f5844d058e03e42748fbf208a17442a0832504d513a60f5886d03fe598c13f953910da598c2e184e88d8307ac22682c72d361b9c36081eb089a1a5c37786e70cbe03e417492250d0e1794379c1eb01f2197c7df854101a2099c695942321be5b9cb1c46e78dde07ac07c82d50dce4354436904503ce4fd2373c6ef03d61134163969b00ea290459786e710fe21b41928b428ddf07ac226827d058e0e146248b4f18622f7c370c1a307065692226c1eb089a03e43708fbf208a2eac02686a9064a558c69592ad21be54cc94346e1870a31245a78c310dc203c400085fe8dc30e142938b4e889b1b84226886d21aa1b9e03a8b2f033a1492226c6e110da) (ReplayFast.packedGroup 6 0x11da085c09700be2cdc006821f139a07cc0f181f0812f087c04b96c1043e017c5fd81f10216301c0b0822f1399058602f85f91819042e10f824d012f087c04b84ab2596017c5fd81d9043e12ac965805f166e1b4c60585370cda02d40f985b30bfa28341b7892b0f9e2b543ef87d9093e0ba436a827c812f076404b81d501e9025e04b90d516fd025e02f821f012e2fec1638463141a159a04bc05f043e025c6038b3703e219b4117955b02c203c4aba87ad0216511c3e982790a0e3edc17b81a1065e0fda04bc21f0dae0b1c231824106fa08bc04b807486fb0df4aba85fd17050df62fe8bcc83b3017c10f8c091962284c6498b812aea1b5c5e5405f80be07641c5838917020f7410f83ff170617442a084770aee421c4b0405f869607641c583891702087c3398b670bf2017c00685e701ea0df403a405f871607642fc83891702017c5c18541043e2d9c2e6861b100620343d6877703d22c9435b958280bf07641c583891702087c33985b90bee186c40288010fc6491c1fe805f16e50ffe2dc85f70c3620343bb81d9016a07a459282e302890ff610f800d0bce45ea1eec1d9051e2c945b383bb8cb65a521c5c1d901cd0e26b0181d92c690df61178b7286a7170c0d69520862316dc00642fb8d16348a104c3dd0019076686a8301043e19cc0ec820905f6179c0068353131a09fc1884353816a087c10482fb0ce6179c40b8d0b001a0d4c34585cd1a450d4e05a821f0ce61b1426c865d0d1a16bc1d542fb9962284ca388c928413076417d837d0412284402a9471195d08261a9800d016a0344610865d04110d4e1c4835313f10e2610f80b501a219740d18241168e57a4630437d960626345768b4715f10bee665865d104e491c66a8d551961076617d81d9016a07bc9d58bcb064b0b8c189c28f05a907660ec8313001a0c942a0821f048208ac0788a1106a7000450243258cba1a6c3bb96b3199a505c50a43138b9a1974ad881d9047a0c0405a827f233e0bb40a6832483b308f410f85af0bae1744006831303b20bb4192c4b708150c4eadf8df708c217f466642fb847a0c0417d827f043e19cc2f3800d0d8a02d41898a0513f207bc1be93ab13da2c1c14e4313843e19cc2f3800d0623173403383de85f7087c11e830104fe0bec00684ab03fe07bc89142fb847a087c0ff81ef0b9a351a16ac1ef0cba424213ecc09181a2e8c2fc828f0c4d087e768821e84a34d1c17d421fabde2e1a104c5cd287107660a680b48313116c00640b5816a25d44fc92e52d1a28120a3c353001902d676880b5043e09440a381d9166d051e13e854d031209440ca8147001a082410f86d30ce6233455d85af06121dbc3f087530aa659b479b427d831209440ca821f001a082428089270b5e175cb7083fc84a3051c10f8a330312003410486d3153229242fe8889152e09362eb8926828f06240068209043e1b4c05a8595028e2a5c5318a990cb219ac2fe824d14b20bb496d424d843e051c05a8209031200343698a990b2a2a5c2d886c5031629d48698a80828f02d41048189001a1b4c2558147166e2e0c0ca866b0bfa35d414682eb164a0b84339869108fe09320a3c0ed0cba051c0ec421f816a303c54e819516562a4a0c4c21f03123b445c3418983124b9410f80b504fa303c64c819504a109f60c480b5281620644108777251e227c1304189843e292454e818922762a0210fc2d5043e2a6405a827d072a0824546852b06f6474c2db80670819087e16a827d043e082436282db07ba2a5a16ac0ff043e03b413e80671cfd09f6033821f031203fc73985cd0d163a0a128c3830e2a562a10fcb73016a2cdc524819500ce2d9c10f8dd72a0d087e972812684130824524897520f62a02104ced1016a082403a8b372d02196c5b34209816a1974200865d03b25a04103805483b302d410381f0831700cc1c540b583162cac73480b4835b07cc461418b831603fc0d6950d058e4b2c25785d709ea07540c4901521aa430a0ead0d51425071e8e58ef7073647520d6c18b0dae2924592807500b22dca0c5c201001a1b5c163818b01ea0a744fc8a0512ea107c1be92c7142627b40f0898c831703fc0338d411ce5062607680f1150102d65c380b5179e0a2454e9691193102d60c482f919ba2e1c54e828f2a0608942fc80b5203d06265848b2b101e4adc5c396b32c3628a46f88bce816b03cc64c406582ee155a01dc05512ee01d2019c1890066198401d80b50316197c6f78dcd1b76071c6fd85df00ca06b46f340658ae600cc0ea8de910b201943c541d5806607620c4c03b031600cc330865f031207fc0ea8251047a4e5c016804d1bde34146dd8d2f1bce071c9ab83f9074a37ec3b6800d1bd207661de8df2831300ec0198d051b52085c6dd40b58066198432f80b4807700cc330865f007602d62ec8ce91bf500ee01d8573031600cc6fd8def1a0a164c2c680b51bd237fc1cf81891a5e377c15382ad1bc635b413c817509421b640ec8de6831300cc6fd8def031236a433086b10cbe1ab4038826d03d73b4458a41ad878637ca0c4c0330cc2197c0d68acb046207fc6f3802d1a5e08f431e403b806634140c58def075200342d786171bfe167c1e7803b03110766b328dea8077197c330945b0066076416484b10b960a9c13a957b26b600ea0ecc65f09f506b60268aca8317))) (q (ReplayFast.packedGroup 6 0x3b3c7cb954f038e54642138273015e05cc0d582fc839302d426c82e72c7a48041bc92cb2c461b240dc886f27b6045c749800d06d600749b785110b2a0df411e825100b6579c7cb86bf10ee553c0e39519000a093c057842702e6085c13b81c91d9e49bc7784251816a1364173963d24020de496596230d9206e443793db022e3a4c006836b003a04040168595047a0504345837f1d7e09544858013061e02bc2138ebd1dfe01e413c817104a10de605a81b90d923b441b5886f27b605941bc85df0dbe045c74d45759da2116c0f9967688b7330c0398b9528e2329a1f9c6c909b2561413e43638266017a1a2c65d104d021e366826d010e2174608432f85c226e2152c5ef05c20a3c0fc823322d6517ca1f41cf82561a640e286692bed07162f884d70489044e2c4859103b1026e20892cb0bbd00760e781130d161b1400e852f09ae1a84a95845b01360e54ab08d4501fe07142e884ed2106442c9d396d9230907161ca956107e5044e362801d0a5e135c35086b32a56116c42581c501fe044c19783450ad215d4152432f838a0e541c787ef065d0a9607f81132a6e071412082a506c640bc07a85c703e644da22dc6810d06212a04dc3950d8a007429784d70d6654ac04d838f0fde3efc197868b07e703fc84193a70aea16fa197c6c5003a14bc3598fbf09ae54ac07f8113274e54dc2ba85c10bf2485204dc343068a560a00ec39507e616c442581c51c3a48041b1801d00520d141a1844b1a8a389c1bb86830a1a137c362950d065e0a7422d8ffb013615dc1518fe30bea0bb40bc91a304c1116e150818d08b613fa1f9c3952676009c1f945b18d160e542d881cf1c4e38742e8883120ae420c81780f52a6e07cc8948eb3074a44b22d8c6810d160e540e78e271c3a112c2e885930b625684900902f05d6063482b80f5053a55b417f934f121601722d8c13324710d8e49c86e506c60ea41d18ea487931bec1e4800c8b5b0ba4b19442f86d6013485684d70be259c2089c42f2d1e044c73e442f885e3a0a1f9ce1d039d0f8e07a84ab07b654da143d3910a6509c61ed8990845717bc2a085d11f7e099c5364179966a05e486a8bfe82f316b41388be504c22cd432e8c0311e651043f986dd02f205742a085d1139608aa138cb3504e20a1c53042718bda300c2d680d107c62b4cb7a8ba082f320a441c85f9260245d4a8f85b90e665264852827107aa3cec22f817907e50a1e13080f3050d034e6ab81e701a516b67688c0486eb1b4c0ae4287a1aa2ffc3aa919d06962e841ba8aa30162459494787f303ce2b4c1438839281a0b840ae8c97180500ce01986048b4b00cc36745a1806617ea2cac0331ff115de0198fc68acf00ccb64455f80664bc22a9c0332bd514de01996e28a5700cca41450780664ad227dc033105d13d601995cc89db00cc79f44e980665532269c033252912de0198f1e894300cc95940518066014224fc03310f5116e0198c4e88b300cc3dc41ed806607b2227c03322ed08860198220889b00cc7a7444380663d1a21fc033130510ee01985a080af00cc02b44238066250a20fc0332c7d10260198920880300cc8e143ff806646c21fec03323590fde019968887bb00cc71b438b80662e5a1c4c03326390df60198740867f00ccafc432f80664cc218ec03316c10bde019926484fb00cc953425f80661022122c0332541077601981dc848300cc995421f8066097a101c033063907c6019833e83c700cc35c41d9806619520ead2d114ae03c451e41b58546210a01ac03500823a720d3c423087e41a20d0c4d300bd042e01992b3037201b205ac03309b21b2417285f103160914b44808b2296509c97d82030e890266acb800c812f2afc006405f816a087c04b805f0af20b9c363810b11521b5c16390b90342069c006809918d6157c6304099836a197410f81a700be54342d78097013200320dac0b5043e025c02f857905ce1b1c08588a9034e54342d782c7001a2d6422d84ed1ec20bac4058b8506561f5c22c8074834f02d410f805f0af254342d782c70d8e42e436b82e7021622a42e88c6f1706197449f8ccd0343016cacf881725e5042e05a821f012e017c2bc950d0b5e1b5c006810b17022f2c32e82890342063c0dc8a131996019caf4840f18da2c1426d8852834302d410f805f0af20b1c36390b90dae0b9c19881a109b6214c0da82808343017c10f810b012e2e0432e950d0b5e10ec006410b806602d410f809700be15e4a8685af058e1b1c85c86d705ce0034085816103420cc4b0785a5298a069a0d0c21f00be19641638097001a02d40dc8475220a3bcc0d081d503b20d44a3441d9812e424c00641d5843e017ca8685af00ea24fc5ac41a1843e017c36b8097001a019c14e416189b615e4429410b83fe2aec085805f043e0b1c05a86c721721b5c0b0805b2b3e02ec88b4161843e017c1638097001a11d4882912c8217025c55d821f00be0b1c6d786d7016a1b1c85c82e7001a136c0da8105000e06e427a8eb3225e019caf1405f82c2042c02f8c0b043e025c00689cd03e22cdc2fe80f100ce16f45fd837b081a52341c792011d09058602f8097001a2734033810b18162cdc10f81f117f603c41bd8e7324020e3c777410b8066087c02f81f10216302404b800d0b9a15042e88b370ce6273403380f11a463a0cafc93b72c12) (q (ReplayFast.packedGroup 6 0x1054a7680bd012235fcad693ff1b1e0c8449c822708b63944150c5b90ab1089e11382a102323a942a78e9c85433a242a78e90844f039408f811b066e153c828407f8312133a00fc0e503720b9cb1e86c9003e02ec19882c7002603940dc82e70d9258f400f80bb18ee0cc411384a1010601fc050818721560aac150831903b20f6424a813087b324442f9401f81ca136431d963d0c8212cc190930d002614440c3857f09e242ac1ec813f0032024400f845b00e601bc21a80f106c115fe7ad863e844f4deca4f857f044e34542f080728c830b9c0dc963d09b21b241638d0b000d15762ae81fe8c7f004c0dc86c905ce0a04196463d884207bc1f2463b83724b2c1908d8f01ed001e19881e30176097400345cd9a260e7468b423f9d9a0e8411f419b8cb2066a2bec45b03e6185c0f544ff8b5e249c6744465873e478a0f2c67503c901beb1a806e872b0b0c2be8a9286b30e541ac4357872a0d5a1d6c39508c901a61ca8068801b0eb400643af875e00321cbc39700190e761ce800c87370e6c006439f873e00321d2c3a500190ea61d4800c87430e84006406780ce00321d1c3a300190e661cc800c874f0e9c006446188c200321bdc37b001913762e6800c897312e426e4495897213fa1f6c4b909290fae25c83ea87c312e41f6413b897204ea09fc4b9027d017e1f0805e825b04b402f44c7898e017a278c4f100bd132e265805e826b04d402f44918922017a249c49300bd135626a805e89a3134402f42a58d2e017a075c0eb0549102620484fa83ef170c0fb463793ba3fa2313c1851851157e32d964685270a4c2af46238a9a225a30bd6350c2e483c408945b100d185e2f78617099e188c313854100e658d430a80eb084218dc02f89d903f6099c72885530b5e003470b928c8c6f28e42a946278ab2188c17080730bfa051614781448c47188c34b84311ec618dc26880fb0c4d18de30b84cf1ec601d422e8d610aa5188e2108f630c2e133c02f9441105a1fcc3e386228c4f5a54221462394f601ca30bd6350b96185c02f8f632c8e154a30bc1e108863d8c41488030aa619b496d82ed086204d455384288c2b150433a82548b97108403a8073251e20e46aa855280df172c03984311ec61084423806f08b6133c2f6925b298e5ae40f385af2bb21562307d5d728d6511211fd121047e3e322e0c5c1001910362068eee86a30d440064605a1de1a2c88143c7878e481400645c780ea102c58594e6894b12940064575aa7a003220dc45b1cda15d474343458b7a5742039c41b00e6039c2e3852680e701cc1a2836287e70674555434581ce0d143df83f309ce5a0a040ced10101075e76881d688b73b4422d43859da20e122ffced125dd067e768819e82973b440a545fb9da219da03bced100ed0f6676883d882af3b440ab45e59da228ea2efced1186d172e768960c8b8f3b44b3345c59da233922dfced1184d16f676893068b6f3b44b5745b39da258622d8ced12ae1168e76895908b373b4444e45919da2323a2c4ced1179115de7688cbc8aa73b445be453b9da22e9228fced118bd13d67688ae8899f3b445b144c99da231a2262ced117d5130e7688c7888e73b4448e44479da22a92221ced1168110c67688b2c88433b445b8441b9da232b21f9ced119910f967688af686ff3b44588437d9da22b7a1bcced1176d0dc67688acc86c33b445e0434f9da223a2187ced114cd0bf67688a5c85b33b4458042cd9da22b02161ced114a50aa67688a9484eb3b4454540d3901e209c95b934d01a501ce7688cad17ae01cc073827381e24672132ced10aae2c1c22d41a98bda0d840d4425985b20bd2098c13100bd095634c828f03b109462b5805484970fe4001421fa6be2a3a0e4c0a10d32147a0e3cc8d001906ae03a904d16ad05962f8842106e2106a099c4db025e04cc871410b89ea017a063c64b0aa502d6267805e803b4b2c00686b30d3e06e40858743030a11c400e40af869e0032035c59b08620b0a009c4d90d92004c2f780fb01a2524c22180b5049602bc26c801301f617bc06880b508861b24a49824b0c460b9c8138d0b061e01ac13240b58d92004ca4984d901f617bc10080b5283e3b44a9284c2816b004c26c80fb037216b4057c257103502065e0919d16e1004e76881ab002602bc0dc820104ea016c1548165098a14440e381b9015e06ac13a84d900b60aa4009820102ca13142888081043e0b3422d936d09be02d417586c902820c042d7955d07e60a9c7ad886b09e2428c30a81c9266615d40638eb11b16419210fc1b90d92136417385948393111c0eb942b29f220e4a218cc8838f004c0d580af04ea02d40e384f108960f2c31c83f32c55071e0dc80af01023d6c13a41ab802602bc13a8d6908e611ac7ad40af8026080405a80af0c821924b6b81ab038e35a49ff83b926e6168a0e3c697280a56ea0d5c1b9238214ea057c01304f613640dc824504ba02bcb1e93db04b2080405a8d8f1da20fcc0b2845b2c1220942e193ff1d3615d483740af825a0f9445e84c91ad1004e00980af058e1364173801303721b240d586572a92087c2ef8ebe8357004c12e9549094102be26c805b1a1609741224013816a1b240dc82e710de58f49ed800d0a020504180836b0202480400d8379259600742889623022e3a4c0e48657170a568c163890b0026) (ReplayFast.packedGroup 6 0x1cc00381c528be08941a8c5f908b614e4aef841b0fee0d7c1ad4135851e185c03980650bf204d41a8845b0bf203aca80887086a319742f795d9281a507c2d794cd0696118422382d700a904d603982e10ab214f4335835106da116c1e085af062258dcab5813511e90f06458807286db156429e866b146e18d21afc7d90f5e4b3c26485c31da503ae075845b282a1f6403985391256185a1a8c80310021fd4923860e81d7185c032865d00e620a4413880310721fac1a8814b06da156455380ea86a30d4455182d703ce0d2ca06956b0b7a16bc04640eb8a821a642f786750c2a03ac14795d9210e038c211435180ca197413a826110521dbc44f8320868b118403a431f82f6468218dce7d20820e8481641818302485a189c2fd01e60d82186c90503b10bee26a8f63104e1efc186831306360c4c7b1830d0d66073c26a836104c20bb417d431b89e601ca189cf630d361ddc35981cf09b60de40f484c485f74d1431582fa861b13642d184d485f7498c03942c983f20a94032827f0592059c1a241cf8256073c32d836300ca0a94171869905f622a485586cb230e0f4c238953b2b810bee0328699029a12840398363039e121432d824505c63d9c2628313099d0b3614782438eee1d3c12142ab80ea4c942a94295852a14b2121cce704850a96032855708b50a56a98849484cb1a9c0328264848b0d8c147812f00ca1a640fc8031052a51bc032824509ea07e401883ed25c206a214ac0650ab217f49ca82d8848b0a3c03281f906fa0b34039822785c63b2c17582dd06c60894aaf41f980ca42aa0cdc3550335073e1b181cf0ab217f4a2b8801248e42942738590839f073c26e8f6303ae531a0e7c69902ee1284130806507ca0b8c018847d2a0a0d9c14a82d5084105de0a680658c2e01940bb82eb2be20d8a032c17705d601940098ecb02f1067e26485f9272905de1479503044a067c22d80730bf221c2032c363033e116c2e1806502ee01ca032c0650986168c2c0807280cb067c22d870700ca07e40394065825e067c22d82e3044e1164365807305f2073c2e08064844f0a3c271851f290a1f143e387f3107e01cc2fc95db28d61b0a0fcc3d7282237442bb419f86c6067c03980d105c617e430b85ef05560f5c32e880f104e4adc3f585e324be18c4112829903ce26e20cfc363002630f400980d1033e07e411380eb29ad089e068801303f217bca8285bd0ab201cc2d885210642130c28f822f099107e632181f9210e19d42ee41f98b7e089c039419f81a207e4b6280d1002607e423a82a50ab217bc34c945f051e51bc0979423033e07ec2b284b7095a0f220cfc2e301a201cc2f7940d14da02140cf826c83f30a942ac801301a201cc2f7941f2a0a11f42e981f903f60d2c1f0824507ae0bec2d1923085f704bc8be42a58ae60b8c17c8636848b130c28f84c90bf241e2113c34b044e130c18684c8844f16c41eb83fb0f3a1efc2d184ba83d7019c791419f849e17e40cf861b100655fc30b419f8b5e5764047415792f628749da89d2811f170c22d407f8ab201fc2dc819e80ff01fc2f785af02ae023c00980ff03d5078632d94b682af0a942688244811f01fc00382fb011e0284113846b002603fc0f093cf02ae4bac213823d0a0216f430690431fee3a1418d902b0aca086c0cf431b87f24d5c9dc882a85f71564039853d00fe078426f84f10b6216f4ada82ab8a3e157c264408f8ab201cc29e822708d6028403f81e10bde1b242de860d0556192432185430a8a091426883e108a20ddc33582fb0ae216bc2c187ed0fe21fd441e808f0bbe139c26442fb83c217bc00993c711ea3ccc5c942ab88d617bcadc856f259a0f041af845107c21342113c5590bba0c440cf41eb80fe0784003860d00e616f41f5903b07ae0234267419f8026001c2de860d01fe413a03fc07f0bb233a40cf81c50b7a1834727419f8ab2116c0038dc908b615641b782cc80ff116c03f8559000e372430b407f8ab217f4003845b0ab233a40f5944f0bb21f8440181ff1b1a187cb34807f040233a46e58007064207ac0cf8fe7063e20dc83742039df6473c1cd91d8824b188c4f040198032405a00fce730736403a00cc019201a4b8c80783a11ce500661d1839920224d548074007800e006410080b28033001c00c822705f628b405992cb0a3a049408284a904060c6c00f4125800e006411382fb145a02cc26e92cb0a46063c07286b505565b4c9d385f90c36200c402874b0e2e0d440f780f50bd2019c092818907be041c939893486a302ccaca83508557001c15542fb800e02cc96581c50a1254dc9d384dd05f62ff40c485e928d20d4636b81d485f7051c260862306a203b45384227800e02cc36b822683ab075414e4227800e089c05984dd0d920b1c17d832b05ca28b49e88337175654dc33381ff1d66019c42780f4866f5b641c886131df6476403382b885f7001c17580b3058e137415595351e925b6497442ab89ba3d4458793a6844f001c05986c9058e1ffc516801f9db6019c07a92c705390066003801f0031024605995372596342c2e082fa803f080400380b2803302cc9658d0b09ba0bea003c0e50d921364b1e81b905ce004c00f852f017a189c00392d9003211c4048400781ca1b240dc84d905ce58f400382c70d9213640dc801f0a5e0394b1e80130942))))) (q (q (q (ReplayFast.packedGroup 6 0x57244f94243a0e611d2116d29d004e0c7a114d13f1d6e0e9c89a41f9874e0e6478a41cb83960ea41d1839d1e0d072e0e58f11072e3c6a0f2d22107363c9a0ebcd231a1e0e8c68b41cf8b9a348a0e5c3a5073e481a074c391012d01fe03f8eef00fe03a48eb419f82d601b471c419b83364674205419b85c60a3c32d8811104e45943f992470c6218b43078ce083330b841718438827303c41c1813882ef16e40b8819902ba05dc0e18b3c8333003c26e85c30ce2059c0cc8b3b2d162ddca26851305d63fa459441998b8605dc0bc86e1191105de0e182cf04c105c603a907b00a905b619f960882935a5414e40eb943a13940ae408189ce0202074c3a923a1034e130822d05a502ce0a781c0811f003c13582f708e902062718a0680ef0624a1c40738cba1184a1c406f87260f22032cc3d23c100c63369453259d00560038344801f003c2a98421002a00c4003968c8063172c007c077001e01941898072801f005400780310cba50c403740318062197400a88110e9a1892018c23d006101de03280b3233901be03283e50bca4b3c16c4065802a01dc037801300ca539c2be80d1011e0202032c07700de01941b0808f81e20c82040c05503ae01ec28f407780de0194039c527010101be00a803102ee0b24122800709ba07bc14f85ab0eb605240eb4031806201cc32e8015000e20a440185f921aa116c03b96b3298e18742ac84dd18ce01ba03bc65d002a001c41488392dea0dfc6aa82d880df102c22e837880633d8c2fd4015811e0054037830f088616dc32d869b0eb602c4b12837d01d614ea00ac06f011e00c400a865b00de0e5200ac65b00e61a6c3b380770bf2196c34d875b01e60a7c40887f30e4a034c17682ef069e5a4416b80e90516407c31880410bc60cd400a874703964ff2069c65b25b618b4b484077ac5e0bf2018c0730bf2023c32d806f105220e440180770c3616bc26e803101a60aa4539905318ce0c2c2e240d3811e196c4148803107200c430e861b09ba16bc3b7807701a611cc264905306060c241778199059500c6075803081a701bc1858f5903ce2a8c136408f80ee01cc037826104ea147c2fc960508b63d8ca6396810b5e1374185805480ef01cc03b85f9011e03ac1f2806f04ea3d8c31e9258811f09841b085b304525a5203bc08f00ee01bc17e858919fa0c8203bc0d30cb649ac06980730bf2196c40787af256e0bc4177806f0cb60e5407583f100de05b424180771cde0aa20b6c06f28821fcc32d88290ede093c32d94bf08be1154184816d01e603c42cd850282db126c14d86312985034e047806f0a760c3c075837d02921d3c2438442811f01bc32d880f256e5a541879625088501be0398f63033601bc12280d3011e133c2538378811f05b422d85f91ec6023c194416d80de09140b6842106c216cc735416d9ec6066c037824501a605b4267837903f258ba0b6c5f9104e4d343f5819f02da0bb496d862d2c5905b6a2086dd0f3e05243ad87770bf209140a08431069e0dc40b681e705320a7c31880f106120c0c2f1861d02e20bbc1ea845d08be140a0cfcf212881066e037824504c214ec2218273064105b62f782e90b5e56e42b885350b920d2c0cf813080df01bc155806f08864b1c29d406f80de19740b682a502ee0b8c0f2807282db01bc32e80d30d361ddc184818f0e9e3b2c176823d05f616cc1bc819b039e0d2c05785fb03de5acc07282490ab201c40b69504839f07bc22087b30cba1a6c3ad924e8337116c2ff819a80df08f40e780d30be601cc35a806f02ee3d8c0f2c28f0bf21a6c4148811298e52fc3bb824310721fcc2d784530612079c64b818f03ca1562037c23d00dd073e0e7843107761082069cf6305420994069861684cb01cc150826505860df401f82d8858701ccb7a806e854309941b082c3070a0a8417c8030859719b435e84eb05961e8c1d642f998ce137446442a184ca0e1432d82a1298d0b0e068845b04ca4354218426584ca073a155c073039e0994262817914720d8a136c0751ec60b0c0ce82aa849f41ec1f98001055108ce07183ec83f30f9c26241c580ce39fa0d7c4dd2871069e0db96b4833f0f5c85983fa82db1ad40b541658bde193c24989632845046e759906702363f720a5c0a105ce06bca00413586d635148b9833902c9044628b85c681f7392c822836a81b7069c23a407f80fe0e841ce8ef280ff119477c401f803e4032007c6d706b61b5c0fc807328be089434c80b3026a07141a886d7047a07e407d80db2342029c34c8135038a0fac03f867501fe02cc17c945f051e060c16287090296003c0b6831f064208cc2a095b9080651cc0888a6d216234a401686e500ce39d47428e7b04f24f0209ac6d703f201fc33a80fb0d32517c0a5824f05f20a3c06d91a103060afc2d08617097204d430a81a907d904d62be813482971b5c0fc82e101f6036c8d08183063e03fc19082f9065a1b2433e40db8dae07e403f867505c203ec07f80b30c2e01cca2f822505f20a3c34c80db01c60b1415f86150226107c22d819f029607141a8414b804e052a0cfc32124e6023c49c414b80e630f42d1814b04da17c40cf83e107ae170c918414b864201c4404814b01da567203fc6d70b7a18340fc80b301fe01fc258904886b7079c0328617026b02cc9fa40fb81d61a6409a84d101f6) (q (ReplayFast.packedGroup 6 0x8040174053800600840ae8031001a2bac0f785fd0b7216aa018c003002600344fb80ed14fd000e009800d000603c41594003801e0084018815d002603fc00680030b72435480b85d71411000e00780210062057400980ff0006175c2dc90168007003c00680310402004c07f865d2596014c11e950d0b5e0f141de83c3202239cc807900d00c2376c9d683330f0a000c3be80db1fba07cc709893f06b1036e00980ff267e3ff2029c01301fe00340ff85b51fb900c6007800d259612bc0038526805f003c00980ff00421b1c2fe8f5d20320bac195929f0c250086007953508c6004c017802100a6036c0b0803101c21184896800f2a6a003432e86c703fe0b949f340e1800e0034070805481d3004c168800c81b7003c0298463005e0084a9a801301b603a442e8e070eba40341d28e7281d3004c07f8fdc81b7003ca879535002644b440e83ee80a7003c0179535001a07cc02980db0a4e003206dc00d0cba52ec5de4053801e00340f9802f2a6a004c003803100a603cc02a80591779014e0078013001a07cca9a80070062118c32e8a9f08c23582018c21f00190086010800f2596148c00994da8033004c00380ff003100860078013001a4b2c18080210a02001c288851b01fe3f3480a8e7302e6014c018900f003e10dc5cd800326c60abc14e848f05e65ada018cd451c02009c1a1813c8043003c23a802129d2004c339950d0af200c42ad967903b2038c09b4031802642b409b4021801e11d401094a105ca17c407485790209008600780312a6a114c36387ff064e07fc17580db00422c2c3e6807c81b75944a5980da8063003c339800f01d200c4a74847500261b1c34785db0bda4a6c061810b0ade4d8c245410b801e004c36387ff279604da074d4e908ea004c09d81a0806353a423a80130826239405e927726910086895912907363aca009c00f0dae004a00ec24f0bfa00c200ac66b0cda0572009c00f05ce003432e86c70216057c074801327ce2ee2009c00f0026063c0dc810b02be03a4a8682e7001a197436395e9003a00549f394e70296008200ec00f02c23164b60801c82c34354006415f82160a74009818f001a1974af4815f001e0b9c006865d0d8e4f9c4f5415f801e5434009818f05ce003432e86c7002a145c9f394e708c2052e2eb85b4803b019c00e410b802606e4205800f2a1a16bc00981b9001a042c0a585fd143a54d486a8a1a82970234006410b801a09cc02a40e9a0f60032010c00d0cba09cc0108054803b007400981b9031e0034779813900aa1174a2a402188c2145a00ec00f259600741e2950c803b003c00981b90e79004e00780212596007400984ae805f1b5c007401d801e008400e802f06d60b9c3638331245e4f4497992cb012e12bc94e9201271502461198362805f024400782e70d8e0cc46e59535001e008400e92ad0dae543488c813f005d02460079535001e0b9c363833127a2008491780e880db04948e34021801e1b5c00786c705ce0cac1988d8f030a118c100801d05d60034965950d0916342c01082810c1a01b4359825d02d60394b5b829d0816427c0cf845d176501b6007867305ce4924017815f027e5a8c1c54021801e1b1c173832b0662342c23196c1030a007413d800f0ce617cc017813f01c6141a00ec00f0d8e0b9c195833105d6003426d8015003a0804231864508b206146c7846727a20a042ca87870296020c08280e508de035403696b7042a04fc20e829d081600142658017042e008200ec00f003a1cf2017c00f0d8e042a006c091001e00340c68b5502c200bc07a820100ea08bc23195f4833f16bc1e28274831b003c0738161005e0804049807482c3003c5b2800d16ae00bc0b083552d822dda0b0c00f005e080403a800d16ae1174965950d001e0f0c1e294fc824713047a640f980ce0912017c00f058e003c01780ff259612bc00380f500b7019c739402f801e03d496584af001a1b1c173801303721364048805b0e86342c8f4922f2a56063401780972c8a067a017c44b1c3a390c9009056801b003c965800d005e12bc163801d801e0b9c685801d019500be007820100ea00bc00686451ea20eda017c00f001a1b1c10084590c8a00540738b771646211c55c401582c2003a006c00f001a0054b60800f01ea080403a8b7716d603e45264015801e00bc006934b1ea22ddc5b584dd2d1a0054a1c402f801a00bc5b28b6b16da17b41bd812300ea001c26b80f501fe5b940338e7882471394132402f805e137407a8067024633f45274123801e4b2c25784d7000e03fc07a800d06f6048ca838a4d0bda5b9473c4123801e0dec33780070d8e1ec43d587b50f221edc38d83af216a33ac093402f8cb65acc0ae400d801e003407a80ff040201d40178091024603bc6a681f719fa2ae442984ef0341048e0078463040201d452394ef149d0246163800e805f003c0068a45058e003c5b280f5040201d4231944916d9003607a85c1001e153496584af09ae02440068147005d024600780ff0122214a017c951005d003600792cb095e001c073952d0fbe1f9c92387190f261ecc24e8b6500ce19b42fc8123001a128c35e429b9ce60e7c807428b8096548a13ac00f08ae3fcc3458f27023a42fa136c06709ba3c9a132c4612d31093e18a8074848b13747414091812233ca075c0eb143a) (ReplayFast.packedGroup 6 0xc00780cd0a8219c48208d5b18ce09fc2f7847d04ce39f410d8fef081208cc0b240cd800639f4820827f0bde1b4410d8fee80c3000c9d9403d819a00f402a813b0006003c02296ed09b21b141308061020a1a34aea9060820b003c4fe80450d1612ac13640618006003c26c8045049a1374030812b031e09fc08290608277003c066803d00aa010c32e8007150a09340d7412b801e1b1468b856a819b0d4c0214069800e2a12029c00712e100f6001850104c2010c029886100d2064c0ce81a501a600f43e689f6807b0bb4177829d06c6138c97a85050fa61f443a9939319664d0c25e93cd0c660334381803d053101a6001831704c1014e00182610346082ca04404380060114034813b0086014c07a82610346019428091fd22120bb4aa88b2102560d8c27192172465014e001800f01ea09840d180650a021a24a0487db0eee0c14590845916aa0d8c07384e32659010e07a813b008601a40af87cd00a6063c28587d30fb64e4c3bb800302f20c1409e415f800601a4280815f095e05cc0bc84e50a0a1f4c3ea87ad0f7605aa0b9c15f05da05ca09ec00301ea1404591814b148e070409e417381ea50243ed87770faa1eec3e993930f5a05ac591814b113e291a0b5c00f008a1a2c33684e5255e42d41a5837707950586001951282bf000c07a850102b2057c17681a3281244243e981c12aa24e4c5da814b24661394591415f801e000c280817909ca357cb4f92330bea2cf484585d5050a4fba0acc1eb01e9052ea5c8362827b065c0778fd282770bac03487cd000603d414b8178808703940348043258a482c5b24043808603d2090c00302f1014e00187cd21f2068c0bc404381fe1354022846f00d214040ac804301aa02cc09696332c12014c791913d2212047485e82ad2045014e0298003001e011434581a3024201b475b8f0b015a153c59d84770429048608e811704ea0874835410fa9a2142a059c003016502b60569171043a3b12056c219042e3c9a034c07500d202b2082c68b236901a600780690ce61b14255859d0bce13fc08284d92ba64182082c00f00ca12ac362859d0ce6179c27f81e10c4101b6007806d008901a6001800f01ea19cc130935100d203fc51f80ef001e0414083c4dd07de4102082c00f00061b14255859d0bce2cf427f873280d3003c3398068815b003c02280ad01e901a600784d901ea011403480ad80ce1374036cf270d163c8a034c00f00061b14255859d0bce14a459e84ff256101960038a44808b003c083806d008a44b403285d50bae03d40f9810e80cb478c022912d043a3bca022c00300da01140b381051b1e217411e9099276e40448c98257276649f47ce40459b1e003c036806523c6175c84c800f0ce640bc42e81e700da382408380f5297a194c147890507fe0a7401680451de640449a78f9d015a03240ba94ad00d10196007806d1c12041c2d786950ce637b40828d8f04b60194353848b299605944ad81d8822b19cc007410f8006041c51191930bfa3f248f2406da3be12bc083806c80cb041c0408064821758247a9800f0d02156c19f410780063bcc08390f1023e3fcc8088837277a464a083c0032766464a074c691001d01b6007810501d240440368690820b000ca5740e9801e03fc26c92010d8a38242b583f72a8a471c09284ab0da614a471683c880db003c00184ab0d8a38248c9827f278a4ef4074806d017e0fdc0de40e98006003c07284af0d8a09fc9e2823d00da135ca2e85f107c60cdc0d9904480db003c3628d1701d215ac1b5806c81d3003c07a833717560b42070c00f047a12bca2e83e30ba20cda06dc1a31d5101de0ff84dd2249018626e93d480b7000c007827f231a1a2c8d2405980062cc40d58b1e80a7365c28b402f9a8a4a741a1822d01690036001826116d654dc81c8bbc800f001c017800d00a900be0078007005e43544fe824d0cba1374a6385f9140100c626e8076805f000c0038261032a0086001865d15260982003c003001e098407a889f000e1dcc3ba8b550dba1f5c04c80210da651645b6402180060984a0c8054800f000c130800709f22daa003c00709ba16e4a934007801e000c130889f0ede06540038021049a175c0e08da110510086001800f0bda098444f87710e76019c11181e7208a06a45b6838f06f6103200cc06729520c22009c00f00ce03e4739868b1cfd001e0038c89001e000c1308b65001a015436289f701da38ec44f80b117721dbc575818b07e90036001865d2d020982003cb6513ee07cc07693f48007003c163800f2596000c00384af2d8203a2001c00f0006004c07f8021001a0064241802f00b6080424c95750f561ed4923871b0062048436b840b032e4da452d4031801e004c07f8031201e00bc02d82010006041c251901507620aba018c00f2596004c07f802f00b60ef4a86402f801e000c00c848309321ed43ad86d70dd500660078003002603fc01092cb005e27fc018820100320dec739900f006f00dc08a900d074a4042018c00f005e004c4b8800300aa1b5c02c829c805f003ca86800f002603fc02d8201000600342d785d7005e0b9416f81ff021e3f72017c00f00aa000c00980ff00421b1c272901507623f34195819705d6412c5434003801e004c07f8021001a000c018815d13ee014c17286d717724e143a8924700b6))) (q (ReplayFast.packedGroup 6 0x46ec2fc8994827b006c0148905022a009414c809f2b0104ae00d8029120a04540128299013e074cac0411387360d3a041c0d1010605ac06240db842600a405080250036076c298827481b316bc1b8839f06e902e601480a1253a030405c84a5099a02e606080b9039203641e4969700360094488834b0052045448281d90902528c02a84610079036605080c107925a5c2b0801b004a2444ab180b90392027c014821f036e4a1426b82cf056a00a400d84c7022a0c32024c007150d00e61518112806700e401984af009102b60f2822880c70a8c21d4049819a011401c8d17062a0364024822d05b63d4c1e48587067e164c2e785af03d6018c09280ad1dc20a8409e40d98072033406c812b01b60f22095c0cd008a00e418a804901b208b468b816c81b300cc01c84ae8067011401c8315019a345c10f82c3029e03fc900812b071e079411496451ea6493482e803301a22c1c0b4816b07fa46d40b58311047e05745648b17007e03620f2c1f903c908a6785920d0742480a095c04500720b0c0a780cd043e04ac10ed2012c8a00cc145412b819a11bc07f821d065204ac3fc421d808a00e4161814f019a03fc2e7822904da3c2c10e920c84db09b40928d9f00b90b0e01c80cd0586011468b831506ee0f2410f80ff24021364b13852886ef087c116816d9ea6156c0b642c3843e0b6c7a983c905861acc29492011c390b0e10f82db0b9e086411685af1a2e0f242c980ad1dc205ac07f82e90501070632e80308333194c226415b8bda176a09ec5cf02024ccc0318ab70249036e900838e815b408c06d406f80960802031cf0b0cf2459a025c147015e0702024c045044602fc35380cd0072345c07f92011e4648d41d083a7243a4824025924d237a4ae4482946f135900e601c80cd00c6345c02480450b9e03fc9008eb7015a088c770816b07ee5514022830102e6053c03740db808a44fc0a7913c81ab0d7c02e4039819a018c0248ee1008a04f413f95551d6e345c151821301fe036c06a8305007103560b9964b083e49341e5403982b6011415181731e4e555475b8d1701aa3c2c1e883cb0a9e02fc01c40dba3ee2c2c02e80db059100e668b82e907ee078c98f82c300723b5463e4003800606620bbc00302ed034e00180d284e3000c1c0400f84e2003a1bac605001d03ee07d800e86e342a400741578006055a0e4c00303910936126800e845708ac007436d87c6003a197c003065d0a1e001828686c337b4007435f80062b621adc5e7001d09ae135800e84df09bc007435987be003a1a3c347001d0d5600192c084b3000c12c43518006340a1a7c419001d0d1600191a685b70b6c0074335800619ea198c0030a310cb6001850e86570f6c007432988ee003a193c00308210c860018438863f000c222431b8756003a065c0cb001d0c5e25f800e862b000cb76417f800605fa189c00309690c3e00192548617000c70d430580061be2180c00327890bfe00193bc85fb000c7d342fb800650a217cd6bb001d0bd65d5800e85e7000cb4542f1a1ba003a177c00320150b9e0018ec885cb000c53242df8006397206ec00301b90b6600195a885a754e400742d1902e003a167c003264d0b2e00196b08593000c4b742c780063f22161c00329c50ace822800e8557000c7dd42a9a0c2003a152c8cd001d0a8600186648533000cb09429780060bd2142c0032aa10a06b00800e84ff1b4c007427bab06003a13acb8d001d099e7df800e84cb47a400742618006306a12ec003261d095e6a8800e848b12ac007422d8d1a003a111c687001d087e362800e843719fc00742198ce2003a105c00318250806001826083ef000c59841c180062f9a0dec00305fd06e600182848367000c0e041af8006271a0d5c00313a106a6001896c834b000c4e741a1800627520cfc0031679065e0018b3a8327000c4e9418d8006305a0bcc5d1001d05ce2ea800e82d7000c13f415f8bae003a0a7c68b001d04ee0018ab2820f000c4c240d980062b6a05fc689001d012600785d7017e041c02481d3106a17bc68b8f2722fa036406b946f25d5041e001800f1dc209fcb1b84bf042902fe00785d7017e02b475b40bf81fe053c7704063819a041c03180bf027603fc0a7c04500064ef441b93b72dda035c09782ff058904ee0569115043644fa05fc0632292041c10d91b480c70334022813b00c60ab4844811d21ce053c07f4063801e000c0838063019a011433982a3027a02fc92681f128de10ec1e790370d1203fc1fb827e817f003c02280cd00c6041c09d813d0ce60ab41e883cb0b320cfc00180cd276e0a1405f8275043a41ac08e90ce8277033409d813d88de085209dc107019a0114031800f01ea19cc15180d507960e1c2cc843b01fe0cfc1f6919d06c60a7206ac00f042619cc02581f101aa00aa083c00f019a011434585d5020e04ec8d9800300c64f142008215249a00a4037413b801e0114345916e820f033410b800f0bae011434585cf2279033600783ef019904160019212819b003c0828927007a010c0839041027a40fc2729003019a04ec7e985c30006066c532413d8006422c1429002820f000c820810520060334083813b1fa605e40d185c3141104ee00193b32005041e2e18cb70b720dd40074105820e003a066c003020a03342a0827f278a0c6c6ee9086820b) (q (ReplayFast.packedGroup 6 0x21600b804102e6045401a808f1b1e0afcb4381671fd201341c38905014a0ed40278177213901fe1b086ab0d524b7c685811500fe0404141909c80ff0214274404f86c21aac3538061065a02cc02781e7222209a4112807f01ea077c14e407f85063e52026c173011e04541dc96870cc501069b98017008a010435582e906c20bd40b984610255010600b8035009a05ec0c38183025a04a417f82bb0b1a167c03f83cb2c12415c020404d802e342c01a8115009a16142c6808380a20aea026c0351a16005c04182130099020e08a82bb057a0142026c3610d52005c6858035010604542cf859700fe0f2c1498167022e582409f8823009a24243cd80b4809b00d441186a91a160454026804706620d141fe81011902046c775809195620bb41644083822a3fa201acd0b002e036c0b98035030a363c0de828f296a020c20f859f07960cf40484083802e036c0b980350106018414191988107005c06d817306c21aac35481851b1e06f4a5a82130d4e059c12c814d04d20cbc1829632806b0a5c06d801702e60d8435586a702ce342c08a825d006a193c0a682590b4901060409196806b005c04783b902e64dcc72f402581fe06cc0b4401d86aa0bc200bc01d0a9a363c012801710ba4edc82b8554802f363c2458025012a045406d808f003a020c1e283bd1a16011400b90ed1d46432c87780350af60ccc39a82af20ae050419f93331eca0fe470186f1266a1dfc6ed968d06ad005e00e8d8f004a005c74790670af6415c2378215042e001200bc08f01b6007404a8d8f004a020c1e28045016e0ef4749816f002e03d40f9912b22523acc21588152dd24e0425186e3225e0adc719860b2265005e0b7808f022a020c1e28045016e0ef47498d0b0b5e122c32c811d20ae520400b8eef08de0cfc02080b908564ccc11e82151cb600141fc853f04ee531a041d0950d0a035c08e808281af153407a81f304b644c2041ceed1df1009608a8d8f01060a140d9848b00c20854012802905224c5c15f81d902fe0fb41b140959b1e0d2c00e8095067a208c17580d7030a024417e40d78cb206cc1578fed02ad025604780db07860d843538d0b077e00742a6811501ae03ac04a833b02b63e84086415b86c2342c08a8373008e05f427d808281d70d2c00e81b3055e03ac06d81151a160d941ae810d920a113a04ac0d7021a023c06d83c306c200742a68095050a415c0ad9565063e04020adc34b003a03ae32c80ea812b023c06d83c306c21aa43538d0b077e045400e854d09fa02a405a96430c7204fc04a828f04f607740f8854a81af342c08a960901ae113a086c0db011e0f0c08640eb9fda03aa086cd0b022a0bfc27d914e817315341af9656812b04548c0828f013e0a649eb401d803a025400a80b9021a056c2729364821b080411785f904c102e60ad84e5000241f46b2401d812a007404784af00aa057c1b086a712b602e42b892eb022a363c16040b980ea19741a59431255d025604a8171140d02560ae8121022a02e407a847b053a02547f440b9802a05740908115034602e483d85fd1aea0a341758fe9177102e600a815d024217f462e828d1646183487a83630365007600e8a09191241ec5bb401d8336023c0db84df02c238cc00e93690bfa20e487a87ad05e602e408689fc8173556c05c419b838e139403a80551436093c103819b153d007602a801d1435071e0db85fd0c1a47ba0dbc15d1722337c0c68a23168e328a0b4c2e5208d056e306865b20fa384209ec60701e904de8188362825705ac0ff8b0b2235021e17485f10116021a089c5f1060d04261cd918e82073d540ff410183fe017488d40f78366405c0828fcc81d3051c94840db895e023a00fd02f198e007c739900d1c020e9402240d985ce09c41238200818b3b6c8c7839b2319030e2f884248173068c100408f81d24654047825702e60c0412e804501725b6c061408f811e479c84581b92329023e062860d232a0c0404780d904ba011206cc15d08a603640af848881b3137c27280750416337c0d695690691023e180825d011e0112062c60d0bfa47aa061d1c9074a3bd205cc39f1de9023e77a83a5073e47246e291d281070b0415d828f05b100ee8d2811306b1006e08080db0bb6040407b80a10052036c1c680b9013e009400d891100760f24041808f0ade1acc0ad847501860a541b140c38076036c08080a100520e341e484530b5e02f4a1c408f81b603dc080803b014200a41c683c9010616bc2b1808f017a0f242299438817b196c32e806481075afc050809f0d4e1aa410f821b04863a540a681088077020c06d81010aca00eca5880bc8107030c08085652a8d00ee08085610aca558c06180f70d32028401480db071a02e401280c50106040c20b82a90256088c0f185af01b200cc884803b00e60cd206cc0d9066a000c0f7846100763f6a095c0450536118401d40c3820203dc050802901b60e3406180bb07925a5c2b2856102d60b84ac34101820258dc0b580db0052071cab180250202240c0e983688203036c0149697038d03de06d80f70052071c14c809f004a045cb4b802900360454482822d058a1a9c9cd40f7804a036c2ed802901420e3405c809f01ee0f24ab18083026d03de06d813d296204ac05ec0bd0186098c06d80a10c2602e404f80250036040408b80f71f22) (ReplayFast.packedGroup 6 0x6d41c44087843208b410f830f001a01840d9808506d60f1c142869d0332001410c822d043e0c3c0068061036602141b583c70d3a018c1b4408581a2021a041cf3d06c5003610c822d043e05ac006830f1dc646cc1d491b8801b001410c822d043e06cc34e86a7031e020c0da84cd079e0f340068453062607c47a88365037e0442041c219045a087c14280850892020a042c219045a087c14283d101823302041c005043208b40b5869d0d4e00340ff808300c63afa041c219045a1a9c00681ff02d6020c02e9122810749346c7816b041d00361b381fd0565002e0b9800b001a007c014ca2d03890036006832d02f2002c0ff816b02e60454329802920360b14ade803904723e4403380911d6100e600282e3001100a6002800b02f207fc0b582a72a8d00360028d1b001605e40ff816b0072551a005c00502e6088c0bc808300160b7c3b48d1b022a0dac00e808500c2063c16c800d203600a48d98e7f074a4092041cd1b031e0fdc0d9818b05b2406c00681c50053075407782ed04e1003603282090019002e002823d02e605e42b9811506d600a404e80830d320a3c01c831d09a60b1400e85370016019c0444083810605cc0bc836b013a00a4174823d022a025404b808f0ca2161c162801d06aa1da204ec1730b1617ac00e4097800a05e4109803900c21a7c134408fabc24c7c047409583620ba408a8061037a4b5c162864d0502094caa3408f82e6019c2b980899dae1a8c0e68ec68053001404184d9065a02541b1817302f20dac0d8822304660224014902f04ba17ac15582630016023a04ac005010613640b98223063214a498485eb06aa023e033870c811314a400e844b0929020e0b9817900c20c3c0438173061e0a140bc811506d6346c00e8083010b0a3c2264083861e01840c7817f2366406c31481bb00ce0bb409c820080ff0174169407d88ba07da02dc1b301fe007c1908a2d1f9501461428180809f019486a8068804b001c07f8025009e0654184876f0eee1eb4967808908da2dda027c2ff060205ac07a804f05ae435412e80a913e2033405d824a804b001c012805101ea013c9478aa305ae200c2bd812504fe5164511404f843e135c0f6829d15fe1baa012c0ff000e07fc7ed805d032a0c243b787ad259e01f200fc00501fe0c5411e801f004a00dc027816b00fe016c028c051000d01fe1ad80671ce1016e0ff80cf1fb501460ca9672809f007c07f823d02d606cc7e580b1066900de07a801f0161009600f8201004a03d40f7840502410096100801f01fe00940f7829f0eb21eccaad8120804b001411e8315004a00dc02780671cfe053c741404f84fe09340cf836f032d00de2d782a509b900960d9833502d63f2a00fc0d9017a00949d3801f01ea07bcb7a829d051e00dca85881110520b5431987e50ede1ad418480d3008a54dc082964e808b47c41334037a74e02f413f84dd161d007e01293a7047a02f400f803704fe54dc333806709ba218cb274037800a0c540b5835b006b019c26e8358804b3d2405e96b2803f512c127401d800a0f240a781cb0159005e0af94ca800b0014072801705f2023c122801d0bb6007c6c78849006a0c040278469008a009476d4035803a001400b8035013e0bfc01b8051052e08f400f801d000a039400b808f048a0aec02d8e070462025ca47851b08f2415c2d6836c80b7005c047801d047a007c00280e5009e0bec37a836c80a30bfc072810103fe415c08d81b10ccd00de08a8f02806b007c0478017048a0be400e85db000a039410f8035296a00dc027818b0dea0402027c08f048a0dac04b918d291e415c0924037811e091410f816b013a062c2ba4035803e023c00b824505f200742ed8d0b000a039408a82fd03b200d42c682b1006e05ac04e8061012e415c070836a806f466c8c59081003a00140728017015202ac01b84d911a6069c82b8100806f0014064817504f2075430182ed076608040778270806b06f415d401f811e005c12282f9003a176c68581150b26161c2c580c704aa007c13a902f2ada0bfc0de8082803f04540638255014e0d54041401d9a16005c0478245043e045417a801f006a0e4427680a7051e014400e4035802e087c17a8d0b000a023c12280350ad65b64ae88301066d00d600b82f9006a159410f82f5011e09140b5860d233600dc0338eda806f05ac07a911b03de17e46da4035802e087c17a8d0b05f2023c122803505a205ac76d810900b500d60478017000a03941228097291e363c82b96d90572080c163918e803f087c17a8d8f0915001600b8035000a173c00b808f006a0014900824505f2176c00f8593253a0c04ab6401f811e005c01a8005048a3d4c04b825d01890016047824505f2176c00f8fdd05f2023c1228e731ffa085c18082ff000a164c04e829b008900d601a801705f2023c122821f05ea342c2b580ff1ce600dc14d804504ba3ff201ac035002d01360928147015e5ab2020c49f2b8a07d40788608806b0be4047824502d637847fe810b24023b6c8c683a507360114700918e804b0e7c8c74017806a005c0d980db02ce05cc07f802501ee05dc77c811f21e5009607a803521aa009201ac0db008200d400b8115011e059c0b98361014a1aa47f4804d1b1e208c15f9687070e0ed4482804f00fe05ac0dc96b501ca021407a919d0539)))) (q (q (ReplayFast.packedGroup 6 0x7cc62c822719490016147811502d6001c1718009000a0bac181876f0ea60a7c0f38ebe800f007c003402f8cba512a016c4dd00ce3b9c07c82ff02d6159c07f402b8056021490f83a91e3100ae91b8f31073e48a2014c21f0315009e7a98e8280470dec09040058866001200dc26f000900661a3800480130024002401188fe0012007c2230009002e0a78004800300140078001029e05cc0bc800b06d601848d2400f800a00040a78173001e0e941a6400f800205e40b9800b002216bc03680670249002e0028001029e346c002800f001600040b9814f01fe007c00c802901e9003e0028023001600040b98179029e03fc00f8019145a07140074019800a00040a781730016008c26b822300220bbc00d828700c200640bc80c31c0e49a2011c00b0365001e0038a3080330014000817302f2088c0a781b301fe007c0c581ff145a0714011400b800a00040b98179003242b411183f7040a053c10c816d0046369c005402382d601fa00cc0050002053c0b98011079235140a8841c80230014000817902e600442d7814f018203f404d836b0075005e032835300d100460008173061e11a44698005000205cc18784d71a92088c0a7817b059d003686a89788003003400b8f5110b60002006c005001a000429180bf06a2004422c8017095e0ee493880612a3a171a008c00d0002148c1894001803206cc00884d50002005c0c78f510046009a008c0190366054c00840278b8e53fc54984e102410046002800d00320a1405f801103c6192497e95fb23060d0427b4011800a086434f8011004e0a8c12081f107960072013c547001a006410c85a9070e12ba008c011000a000400b81ff292a3afa011c001003205340d94011800200640d9814d042600640d98001002e063c008802b1ea2171ca7f84e302610046002800100221a7c00680190366005c0c78f51004e00b40318023095d00b62e3851703fe1204a51834b280e2a4c164807d211a04f2013ca930401008e1e583650be5004600c80b280030064059801903660554002800d003206cc000828f065a0ba405f82210d320504142821903c60d143088cc1025e0d8c055805107d6004412083ed00c655dc011808109c6093a011cee510650046002828f047a13dc2d381db054e0ab401682dd04a63a4c03580111dba09e46e382b70dda1aec03c8f92800300140068019050a06cc05f817f0002367ca3f83f68003006400b818f00020804011852518b1008e01380548003006400b8f51031e00040118027005e102a013cf512bd1008eaf480748003209c92380590a4e03c44f7800113d5006600b800d04320a9428a851d008a351400c81351a6205ec196804726b2008c013800504320a946a280b50c9e124442287ef054e0a9401e82a509ba385201ec125009a019c0c84023800a351410c8201007a009c05a864f092221143f782a7013a0b2c17685c11762008c70a402783ae04fc013885d087e4a741808ebe808f00140068219054a14740228d45002e006409a8d3103ae063c1478241089a028416f830101ba04bc1b183ed00c6571c1758f512aee011c242804d2945011e6bd8200803300140068219054a011400b80bf031e07fc02f821d06d65a5c85693c91afa05ac6d382df008e08d404a8019007300e475f4095841a32042c7401983fe029400c82c9015a3f6a00cc019012e03d200cc019001d017e0068219054a01146a2851d0a2a005c0eb817b065a107402f934902a617cc140405f854a0a3c22682df0be609aa022c005001a02fc00b8219054a00740518095099a08d40028219001a0a9400b80bf003a028c04a816b043a073c0da852b013e0f74023818f008a017c2fa8219054a3afc01c80a50152029c056c13b01e2041a054c407158d029e0e8828d0cda2ae202fc00504320a9400b800d003a073c0da852b07ba011c05f836b014602540b58045069614542d3803911a6114402f954b014b08045758af5007e2b12051c00504320a9400680bf003a087400b81cf036a14ac04f83dd008e0dac266851d003e28b40f6823b00c2098a04fc0cd013e0e741d48e78813f3a0c1cf9032813b027404f83a3074a3c1204fcf01074e47fa04ed1f51dfa0ea48fc4095ad2e0dac1fb808b085e1f72042c39d07423c92022c23f041900be13984a70349005e0068045050a150404a8017076a13da00bc0450a82025400b8313050a00bc0c7856d210e079c97093cb029a04f404283e922fe369c0a88e65013a080484681f6813b59cc5d896eb18a9025600684af008b00140178541001a02fc10c818f09b20a942918095008a0b8c00486152c720d0c4224045800a02fc10c84d9054a0254022865d1526027200cc0f1003102761008121013a019c07881270e2a1eb4aad409d853a041cb7a81a0812b15049ae85ef210e03440e7833901f5011607380450129025e0b584dd085902561008b21007e2d92048c4dd1a45011632d882d0d361ecc3bb808f09064abc02280af0bda07dc01f8b1e811f0c240904089828603d2017c541001a08640d982df054a145428e802f09ed021e003806504024eac52b4085814601d2006c00d043208b410f80610366021c044808502f6119a044c219045a087c1428061062618449f74087800a0864116821f050a06cc030800d0d3a1a9c1878085010e0acc13381fb1bba) (q (ReplayFast.packedGroup 6 0x445c88001001e019c01a8eab02d6026c0ca83f7149900661ac82c71e5d0046001801902be004200ccf512d6500460088003001615cc2ed95cf0022000c00585b9003201d42b9816b058e391c16888c900c9006600880190622001407a846121c2502200dc5db0005006600180091ea216bcb524015800616bc32c9635298d00462fb80e6801b05cc001400982be000a002c005000616bc0af8179033e17f4073853d0c3620143f180231c7d00160cb8201000600140a38173033e0784a2c4005832e000c00281731fda067a002c1970006003c00585af0bb600040028803013218840fb845308c230e403a4005800616bc3f087ad0aa218bc24b820080070014004800d0006005400c80f5049a05ac26e881b00362624241801103ce26548b4803f12ce00e414e401181ea4eac892829d27964b849db9007002209ac2ae8363046609ea00dc11501ea007c0f793ab224a0a74970828f04d60d8c119855d03b1006607a898b003e07bc9d583250539005600280090006005400c89f70a4e03d200cc9f701ea03cc4b9824d01220b4200ac009000600340028015049a137469182d1274e00fc015829c802b0024001800d000a093426e8d2305a203fc80382ff00560a740de82ed2039000e001800502d6016c0069413029a0522001c005001a0024a09823d0bde20a43b781152d2a0c24181829d00060bac34c828f0032571c30a831704ce038c02b400d802a0014004801b05c21a642f780f5034200340d281210bf2080424190791abe45a4049834b08a606a46cf81ae801b09940658121001a134200dc20101ea0a7408a801b054a048426e84831a460b4417382108037006c0d780d105ce467200dc1a500f617e40d04015800a041ca0980f51022209c34d874d0f7e1d6c0f796b301622b7400f82490112064c072863300e20b8c00083632716020425e400d947206ba004c00501ea006c01080150be20024045801d000a03d400680e5233a04cc14e4021803a0024002941301ea152414e82e300421a6c54980d50599008686a8990803b0054004800501ea007410f82010356127c14e82890042041c729819304fe051c2e080408043087c26d823d05d217c419590270549007610f8015000a03d401085bb003900860028115054a05ac02e8076803b062c14e4015800a03d400a801b835615ec2e190a6802b001408a8009282603d440888272d2a435436e87bf053a27c44fe809902960a9450d400d8be2022c17484db28ba0bec1a2828510ba1b341918cc08013001402980f5001203cca0990d5035600941728a928013001400680f4800b045400a82a5000e045400a821f045a0a94002800901e203b4072801d0316006c027802f010d007608a82a5043e140432e90d509ba00c462c8a711a46094200dc0d128ba0bec2918102802b001400480f10402093c0d180208013001400a80750012019419a80ef02c6291a004c009002a01d400d801d040201140d18136803b002400a8075003a006e0908b6505da068c0418b22802b045415284dd1a460454152821f000a005410080ef00ce09c400383f705a20dac02340159a46087c08a822d054a0024175800505da006c0008523008606240138015163e0fdc0034027843e00440ea818b0bd1006e00280e51b1e24e200ac2e300310026002800900ea00541008121142e0464a26401583465134935865b16c900260048115054a001a008c01f1459002600280e500122d940778115148e13640d382a500ce13740dc8ee68013039c3369445107a1b7408a82a509ba22c2002c01b009600241708699000a04541478011004e0a9400a95c709da137407396350c1a0bac9168619073e3cd2013c0050036009c0cf8b6d061659ca013c00501ce58d4025800905c2051200dc0050096002400d802d04fe01d40d18001004e170c0198c6716d612345bb4033800200140258009003609fc03a802d0346009c2e18059009a014422e80ff006609747e5405996aa2dacb4983f50fa501460d1804d2d261f4c3d694d906c501365ae92c302ca1852013c04b001200147ec90eb01fe097401996bd08ba0d8c9618b548037019c26e804d004e006c0918f108037137403385f101f2006c17b80fe809b00042f7822b0a8215a430a842901be493449c4009800a045400482a500ea00b40d180450cb6013421e808e808b2c842898b64805b001408a8201054a01d4090801dac6a08ba004c0050096007410084dd00ce00b4004821f00ce01140138046805b01d42308033021e4b1423a825d061e0cd426a8112803b007403384dd006a0184757401d800a068c03a821f031e012c0098035005a4804180804506d60c9c94e801c8097001c0028115054a012c100968d024101367c58308809701d40d1967303862d92015c5ef043e045411682a50d32062c14782e104fa08ac12f850d09a213b4273802a808f08046918f1107ee012a022c4dd01f2348c01ec2d101fd001600285270401001629380048077065409c402f83ce08da002c02f00aa04541528005000f05ac01a4005800a00bc02a8115054a001c2f78209177a322401f8ca4800f00bc02a8115054a019c26e800709b20ba46918264800f03fc7414005805e015408a82a5051e0014003826b001303fc07c4007843e062c15285ef041201a426e806701f2001c2e78eba800f) (ReplayFast.packedGroup 4 0x9aa009c001000605e400a8049000a1974068803118b5001e003800501e2003c00080030016346c01e8012801f00040018179000a197400a800f0416015450e80f1003202c40188aa1161a034463a400f800616bc03980048003000400880170006001407885af0cba2c3c51240018022000c2d78001000a007432e80310162007c32e8b0f18fa003c2dd8bd0803f19745878b1280374f840f44017800a197400185af00222c3c652400f801e0882000c011000200140349537002e29dc0578754802f00040348005003a197400c803113e1000600b80012a6e25e407f80128003001400e801700d2006c00c80f30002007c0ce80251435007e002806901e6000c00580ff1fa9005e00d800f003e000c0058005000230e4229801703e6000c2d781472a21007e00185af000a07cc074805508c20d4a00ec011035600540c68003001605cc033801d00de0dac786401d802a06340b9800b001e019c100800501e2346c00980ff0b9e0fdc1648eb88033019c01d4015800616bc2fe808d0009003e007800280234354002c01500220014004800d17210016001800502f2002c2d780f500ce58d400c4005802a00445c8800116d6000c007800b000a00742998c3909a2048caa5401d800a000c005807508c20562002c0f50006002c68d8005002a))) (q (ReplayFast.packedGroup 2 0x68c2898137177d002600a8003000f00445114003801200060078001000605e40028015000e064c005801313e600a4068829d1e92006a009c1c10009002e00a80050326000c00585af0cba264c01b84d90635001e000800500ce003c00181790b5e00540038049002605ac579840f03de0a247588bbf0c02) (q (ReplayFast.packedGroup 1 0x140058006800b000400182450402012465184d9000a0d4c0d684530ede5854154400ba0f60012004c0150012057400594710009002e100804900aa) (ReplayFast.packedGroup 0 0x2003400180150012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38152 : (runProg 6 (evenMask 217) (s38152,get4 s38152 0) p38152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h44 h46 h54 h56 h63 h64 h68 h76 h77 h84 h87 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38152 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R Z7122 u24 24),(R u1 Z4 1)⟩,⟨(R Z913 u84 84),(R (R (R Z4864 u76 76) u106 106) u117 117),Z7797,(R Z913 u84 84)⟩,⟨Z1951,(R Z5620 u107 107),Z1951,Z1951⟩,⟨(R u56 Z2832 56),(R Z6532 u24 24),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z287,(R Z4059 u90 90),(R (R Z7238 u24 24) u28 28),Z287⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5013 u106 106),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2083,Z5745,Z2083,Z2083⟩,⟨Z3105,(R Z6745 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4455 u117 117),Z7469,(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1606,(R Z5283 u107 107),Z1606,Z1606⟩,⟨Z2454,(R Z5976 u68 68),Z2454,Z2454⟩,⟨Z3390,(R Z6851 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4768 u76 76) u90 90),(R Z7644 u28 28),(R u71 Z740 71)⟩,⟨Z1788,(R Z5391 u90 90),Z1788,Z1788⟩,⟨Z2633,(R Z6218 u44 44),Z2633,Z2633⟩,⟨Z3641,Z6976,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3864,Z7146,(R u65 Z26 65)⟩,⟨(R (R (R u20 Z995 20) u24 24) u28 28),(R Z4887 u76 76),Z7825,(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨Z1974,Z5655,Z1974,Z1974⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R Z6614 u44 44),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4115,Z7258,(R u71 Z322 71)⟩,⟨(R u91 Z1368 91),Z5037,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2204,(R Z5772 u106 106),Z2204,Z2204⟩,⟨(R u126 Z3198 126),(R (R Z6782 u24 24) u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4554 u106 106) u107 107),(R Z7515 u24 24),(R (R Z569 u28 28) u44 44)⟩,⟨Z1650,(R (R Z5330 u90 90) u106 106),Z1650,Z1650⟩,⟨Z2497,(R Z6022 u68 68),Z2497,Z2497⟩,⟨Z3455,(R Z6872 u68 68),Z3455,Z3455⟩⟩,⟨⟨Z776,(R (R (R Z4789 u76 76) u90 90) u106 106),(R Z7705 u24 24),Z776⟩,⟨Z1828,(R Z5512 u107 107),Z1828,Z1828⟩,⟨Z2659,Z6341,Z2659,Z2659⟩,⟨Z3677,Z7009,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,Z7165,(R u1 Z45 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4940 u90 90),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u71 Z2012 71),(R Z5678 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2954 121),Z6685,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4275 u90 90) u106 106),(R Z7287 u44 44),(R u71 Z369 71)⟩,⟨(R u91 Z1391 91),(R Z5206 u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R Z5803 u107 107) u117 117),(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R (R Z2320 u13 13) u46 46) u61 61)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6808 u28 28) u68 68),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z652,(R (R Z4607 u107 107) u117 117),Z7566,Z652⟩,⟨(R u65 Z1698 65),(R Z5350 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z6112,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,(R Z6890 u24 24),Z3519,Z3519⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4822 u76 76) u117 117),(R Z7739 u28 28),(R Z807 u76 76)⟩,⟨Z1856,(R Z5549 u106 106),Z1856,Z1856⟩,⟨(R u56 Z2678 56),(R Z6410 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3735,(R Z7049 u44 44),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4009 u76 76) u106 106),Z7199,(R u20 Z155 20)⟩,⟨Z1121,(R Z4982 u107 107),Z1121,Z1121⟩,⟨(R u56 Z2047 56),(R Z5717 u107 107),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6725 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4387 u107 107),Z7427,(R u77 (R u65 Z430 65) 77)⟩,⟨(R u126 Z1535 126),Z5247,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2402,(R Z5839 u117 117),Z2402,Z2402⟩,⟨Z3341,(R (R Z6834 u24 24) u68 68),Z3341,Z3341⟩⟩,⟨⟨Z689,Z4702,(R Z7595 u28 28),Z689⟩,⟨Z1744,(R (R Z5369 u90 90) u117 117),Z1744,Z1744⟩,⟨Z2598,Z6168,Z2598,Z2598⟩,⟨Z3593,Z6912,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z854 65),(R Z4843 u76 76),(R Z7760 u28 28),(R u65 Z854 65)⟩,⟨Z1899,(R Z5594 u117 117),Z1899,Z1899⟩,⟨Z2735,(R (R Z6496 u24 24) u28 28),Z2735,Z2735⟩,⟨Z3776,Z7090,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R Z7127 u24 24),(R u1 Z12 1)⟩,⟨Z917,(R (R Z4870 u76 76) u107 107),(R Z7808 u44 44),Z917⟩,⟨Z1956,Z5626,Z1956,Z1956⟩,⟨Z2838,(R Z6552 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z292,(R Z4082 u106 106),(R Z7243 u24 24),Z292⟩,⟨(R u57 Z1242 57),(R (R Z5017 u106 106) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2097 57),(R (R Z5755 u106 106) u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3116,(R Z6750 u68 68),Z3116,Z3116⟩⟩,⟨⟨Z497,(R Z4478 u107 107),(R Z7479 u44 44),Z497⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5290,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5990 u28 28) u68 68),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3422,(R Z6857 u68 68),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4774 u76 76) u106 106),Z7668,(R u71 Z748 71)⟩,⟨Z1797,(R Z5397 u90 90),Z1797,Z1797⟩,⟨Z2643,Z6294,Z2643,Z2643⟩,⟨Z3647,(R (R Z6982 u24 24) u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,Z7150,(R u65 Z33 65)⟩,⟨Z1032,(R Z4896 u76 76),Z7830,Z1032⟩,⟨(R u7 Z1981 7),(R (R Z5663 u106 106) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),(R Z6638 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z4206,Z7267,(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R u91 Z1373 91),Z5045,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2212 u44 44),(R (R Z5779 u106 106) u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3202 126),(R Z6788 u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u77 Z626 77),(R Z4567 u106 106),(R Z7523 u28 28),(R u77 Z626 77)⟩,⟨Z1654,(R Z5334 u90 90),Z1654,Z1654⟩,⟨Z2501,Z6032,Z2501,Z2501⟩,⟨Z3470,(R Z6877 u68 68),Z3470,Z3470⟩⟩,⟨⟨Z780,(R (R Z4793 u76 76) u90 90),(R Z7713 u24 24),Z780⟩,⟨Z1837,(R Z5522 u106 106),Z1837,Z1837⟩,⟨Z2663,(R Z6358 u24 24),Z2663,Z2663⟩,⟨Z3696,Z7022,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3947,(R Z7169 u44 44),(R u65 Z69 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z4944 u90 90),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z5688,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2958 121),Z6705,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4286 u90 90),(R Z7400 u24 24),(R u1 Z389 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5230,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u77 Z2334 77),(R (R Z5812 u107 107) u117 117),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R u126 Z3306 126),(R Z6816 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R Z676 u13 13) u30 30) u46 46),Z4627,(R Z7583 u24 24),(R (R (R Z676 u13 13) u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z5355 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z6124,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3527,Z6894,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4828 u76 76) u106 106),(R (R Z7744 u28 28) u44 44),(R u1 Z814 1)⟩,⟨(R Z1866 u68 68),(R Z5557 u107 107),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u56 Z2683 56),Z6428,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3741,Z7069,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z163,(R Z4019 u76 76),Z7207,Z163⟩,⟨Z1126,Z4991,Z1126,Z1126⟩,⟨Z2058,(R Z5723 u107 107),Z2058,Z2058⟩,⟨(R u57 Z3021 57),(R Z6731 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z446,Z4413,(R (R Z7440 u24 24) u44 44),Z446⟩,⟨(R u126 Z1546 126),Z5266,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u63 Z2415 63),Z5855,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3355,(R (R Z6838 u24 24) u68 68),Z3355,Z3355⟩⟩,⟨⟨Z695,(R (R Z4735 u76 76) u90 90),Z7609,Z695⟩,⟨Z1757,(R (R Z5375 u90 90) u106 106),Z1757,Z1757⟩,⟨Z2607,Z6180,Z2607,Z2607⟩,⟨Z3611,Z6940,Z3611,Z3611⟩⟩,⟨⟨(R u20 Z866 20),(R (R Z4849 u76 76) u106 106),(R (R Z7764 u28 28) u44 44),(R u20 Z866 20)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5604 u117 117),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6506 u24 24),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3783,(R Z7096 u24 24),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R Z7132 u28 28),(R u1 Z16 1)⟩,⟨(R Z943 u27 27),(R Z4876 u76 76),(R Z7813 u44 44),(R Z943 u27 27)⟩,⟨Z1963,Z5632,Z1963,Z1963⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6565 u28 28),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z296 u69 69),Z4091,(R Z7247 u24 24),(R Z296 u69 69)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5024 u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2126 121),(R Z5761 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3120,(R Z6756 u68 68),Z3120,Z3120⟩⟩,⟨⟨(R Z518 u27 27),(R Z4498 u117 117),(R Z7490 u24 24),(R Z518 u27 27)⟩,⟨Z1638,Z5296,Z1638,Z1638⟩,⟨Z2485,(R Z6002 u68 68),Z2485,Z2485⟩,⟨Z3428,(R Z6861 u68 68),Z3428,Z3428⟩⟩,⟨⟨Z762,(R Z4778 u76 76),(R (R Z7691 u24 24) u28 28),Z762⟩,⟨(R Z1816 u107 107),(R Z5403 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2648,(R Z6310 u28 28),Z2648,Z2648⟩,⟨Z3656,(R (R Z6988 u24 24) u44 44),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,Z7155,(R u1 Z37 1)⟩,⟨Z1046,(R Z4927 u106 106),Z7840,Z1046⟩,⟨(R u7 Z1990 7),(R Z5667 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z6653,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4226,Z7273,(R u7 Z338 7)⟩,⟨(R u91 Z1378 91),(R Z5194 u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5790 u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3206 126),(R (R Z6795 u24 24) u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u77 Z632 77),(R Z4582 u106 106),(R Z7529 u28 28),(R u77 Z632 77)⟩,⟨Z1658,(R Z5341 u90 90),Z1658,Z1658⟩,⟨Z2505,(R Z6060 u24 24),Z2505,Z2505⟩,⟨Z3500,(R Z6881 u68 68),Z3500,Z3500⟩⟩,⟨⟨Z788,(R Z4814 u76 76),(R Z7717 u24 24),Z788⟩,⟨(R Z1844 u44 44),(R Z5532 u106 106),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u56 Z2667 56),Z6372,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3712,Z7026,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z88,(R Z3983 u76 76),Z7188,Z88⟩,⟨Z1108,(R (R Z4948 u90 90) u117 117),Z1108,Z1108⟩,⟨Z2024,(R Z5698 u117 117),Z2024,Z2024⟩,⟨(R u121 Z2962 121),(R Z6713 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4299 u90 90) u117 117),(R Z7407 u44 44),(R u1 Z402 1)⟩,⟨(R (R (R Z1472 u13 13) u30 30) u61 61),(R Z5237 u106 106),(R (R (R Z1472 u13 13) u30 30) u61 61),(R (R (R Z1472 u13 13) u30 30) u61 61)⟩,⟨(R u126 Z2377 126),Z5821,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3321,(R Z6821 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u77 Z680 77),(R Z4658 u117 117),(R Z7587 u24 24),(R u77 Z680 77)⟩,⟨Z1724,(R (R Z5359 u90 90) u117 117),Z1724,Z1724⟩,⟨(R Z2581 u54 54),Z6136,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3563,Z6898,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z827 1),(R Z4832 u76 76),(R Z7749 u28 28),(R u1 Z827 1)⟩,⟨(R Z1870 u68 68),(R Z5573 u117 117),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2694,Z6460,Z2694,Z2694⟩,⟨Z3758,Z7075,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4034 u76 76) u117 117),(R Z7217 u28 28),Z247⟩,⟨(R u7 Z1143 7),(R Z5002 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2071,(R Z5728 u117 117),Z2071,Z2071⟩,⟨(R u121 Z3046 121),(R (R Z6737 u24 24) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z456,(R Z4431 u106 106),(R Z7448 u28 28),Z456⟩,⟨(R u63 Z1563 63),(R Z5271 u106 106),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2429,(R Z5958 u68 68),Z2429,Z2429⟩,⟨Z3375,(R (R Z6842 u28 28) u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4741 u76 76) u106 106),Z7625,(R u7 Z713 7)⟩,⟨(R Z1762 u106 106),(R (R Z5380 u90 90) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2612,(R Z6194 u28 28),Z2612,Z2612⟩,⟨Z3616,Z6957,Z3616,Z3616⟩⟩,⟨⟨(R u20 Z877 20),(R Z4853 u76 76),(R Z7768 u28 28),(R u20 Z877 20)⟩,⟨Z1924,(R Z5610 u106 106),Z1924,Z1924⟩,⟨(R u126 Z2818 126),(R Z6516 u24 24),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3789,(R Z7103 u44 44),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R Z7136 u28 28),(R u65 Z21 65)⟩,⟨(R u20 Z974 20),(R Z4881 u76 76),Z7820,(R u20 Z974 20)⟩,⟨Z1969,(R Z5639 u117 117),Z1969,Z1969⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6584,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4099,(R Z7252 u28 28),(R u7 Z314 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5031,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5766 u106 106),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6761 u68 68),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z547,Z4527,Z7500,Z547⟩,⟨Z1643,Z5305,Z1643,Z1643⟩,⟨Z2489,(R (R Z6014 u44 44) u68 68),Z2489,Z2489⟩,⟨Z3437,(R Z6866 u68 68),Z3437,Z3437⟩⟩,⟨⟨Z772,(R (R Z4785 u76 76) u90 90),(R (R Z7695 u24 24) u28 28),Z772⟩,⟨Z1821,(R Z5410 u90 90),Z1821,Z1821⟩,⟨Z2655,Z6332,Z2655,Z2655⟩,⟨Z3665,(R Z6994 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,Z7161,(R u1 Z41 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z4933 u117 117),Z7847,(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1996 7),(R Z5673 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),Z6668,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4259 u90 90),Z7278,(R u71 Z362 71)⟩,⟨(R u91 Z1386 91),(R (R Z5199 u90 90) u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2295,(R Z5797 u107 107),Z2295,Z2295⟩,⟨(R u126 Z3210 126),(R (R Z6802 u44 44) u68 68),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R Z4594 u107 107),(R Z7548 u44 44),(R u77 (R Z647 u69 69) 77)⟩,⟨(R u65 Z1689 65),(R Z5345 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),Z6092,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3509,Z6886,Z3509,Z3509⟩⟩,⟨⟨Z800,(R Z4818 u76 76),(R (R Z7728 u24 24) u44 44),Z800⟩,⟨Z1849,(R (R Z5542 u106 106) u107 107),Z1849,Z1849⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6404,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3718,(R Z7043 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3998 u76 76),Z7194,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1115,Z4971,Z1115,Z1115⟩,⟨Z2041,(R Z5711 u106 106),Z2041,Z2041⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6720 u24 24) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4379,Z7416,(R u65 Z422 65)⟩,⟨(R u77 Z1487 77),Z5241,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u126 Z2390 126),(R Z5828 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3328,(R Z6827 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u77 Z684 77),(R Z4679 u117 117),(R Z7591 u28 28),(R u77 Z684 77)⟩,⟨Z1735,(R Z5365 u90 90),Z1735,Z1735⟩,⟨(R Z2586 u54 54),Z6148,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3569,(R Z6906 u24 24),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z847 65),(R Z4838 u76 76),(R Z7753 u28 28),(R u65 Z847 65)⟩,⟨Z1888,Z5587,Z1888,Z1888⟩,⟨(R (R Z2714 u84 84) u120 120),Z6484,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3763,Z7080,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z268,(R Z4043 u76 76),Z7224,Z268⟩,⟨(R u7 Z1149 7),Z5007,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u120 120),Z5736,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6741 u68 68),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z464,Z4439,Z7456,Z464⟩,⟨(R u91 Z1580 91),(R Z5277 u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5964 u68 68),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3384,(R (R Z6846 u28 28) u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),(R Z4745 u76 76),(R (R Z7633 u24 24) u28 28),(R u7 Z725 7)⟩,⟨Z1770,(R (R Z5385 u90 90) u107 107),Z1770,Z1770⟩,⟨Z2623,Z6206,Z2623,Z2623⟩,⟨Z3620,Z6969,Z3620,Z3620⟩⟩,⟨⟨Z897,(R (R Z4860 u76 76) u106 106),Z7774,Z897⟩,⟨Z1937,(R Z5615 u106 106),Z1937,Z1937⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6525 u24 24),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3806,(R Z7107 u24 24),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R Z7123 u24 24),(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4866 u76 76) u106 106),Z7798,(R (R Z914 u84 84) u90 90)⟩,⟨Z1952,(R (R Z5621 u107 107) u117 117),Z1952,Z1952⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z6538 u28 28),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z288,Z4067,(R Z7239 u24 24),Z288⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5014 u106 106),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u57 Z2086 57),(R Z5748 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3107,(R Z6746 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4462,(R Z7470 u44 44),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5285,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2463,(R Z5984 u68 68),Z2463,Z2463⟩,⟨Z3412,(R (R Z6852 u44 44) u68 68),Z3412,Z3412⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R Z4770 u76 76),(R Z7645 u28 28),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1790,(R Z5392 u90 90),Z1790,Z1790⟩,⟨Z2634,Z6224,Z2634,Z2634⟩,⟨Z3642,(R Z6978 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,Z7147,(R u65 Z27 65)⟩,⟨(R (R (R u20 Z996 20) u24 24) u28 28),(R Z4889 u76 76),(R Z7827 u44 44),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨Z1975,Z5658,Z1975,Z1975⟩,⟨(R u57 Z2933 57),Z6632,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4191 u90 90),(R Z7261 u44 44),(R u71 Z327 71)⟩,⟨(R u91 Z1369 91),(R Z5038 u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2207,(R Z5774 u106 106),Z2207,Z2207⟩,⟨(R u126 Z3199 126),(R (R Z6783 u28 28) u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4555 u106 106) u107 107),(R (R Z7518 u24 24) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1651,(R (R Z5331 u90 90) u107 107),Z1651,Z1651⟩,⟨Z2498,(R Z6024 u68 68),Z2498,Z2498⟩,⟨Z3456,(R (R Z6874 u44 44) u68 68),Z3456,Z3456⟩⟩,⟨⟨Z777,(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z7707 u24 24),Z777⟩,⟨Z1830,Z5513,Z1830,Z1830⟩,⟨Z2660,Z6342,Z2660,Z2660⟩,⟨Z3689,Z7010,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3895 u76 76),Z7166,(R u65 Z66 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z4941 u90 90),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z5680,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),Z6688,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4278 u90 90) u107 107),(R Z7289 u44 44),(R u71 Z370 71)⟩,⟨(R u91 Z1392 91),Z5223,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2321 u13 13) u61 61),(R Z5805 u107 107),(R (R Z2321 u13 13) u61 61),(R (R Z2321 u13 13) u61 61)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6811 u68 68),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z663,(R Z4614 u107 107),(R Z7568 u28 28),Z663⟩,⟨(R u65 Z1700 65),(R Z5352 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),Z6114,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3521,(R Z6891 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z809 u76 76),(R Z4824 u76 76),(R Z7741 u28 28),(R Z809 u76 76)⟩,⟨Z1858,(R Z5551 u107 107),Z1858,Z1858⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z6412 u28 28),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3737,Z7050,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4010 u76 76) u106 106),Z7200,(R u20 Z158 20)⟩,⟨Z1123,Z4983,Z1123,Z1123⟩,⟨(R u56 Z2049 56),(R Z5718 u107 107),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3018,(R Z6726 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4391,(R Z7436 u24 24),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u126 Z1536 126),(R Z5249 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u63 Z2404 63),Z5841,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3351,(R (R (R Z6835 u24 24) u44 44) u68 68),Z3351,Z3351⟩⟩,⟨⟨Z690,(R Z4714 u117 117),(R Z7596 u28 28),Z690⟩,⟨Z1750,(R Z5371 u90 90),Z1750,Z1750⟩,⟨Z2599,Z6174,Z2599,Z2599⟩,⟨Z3594,Z6915,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z856 65),(R Z4844 u76 76),(R Z7761 u28 28),(R u65 Z856 65)⟩,⟨Z1902,(R Z5598 u106 106),Z1902,Z1902⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6498 u24 24),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3778,(R Z7091 u44 44),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3831,(R Z7128 u28 28),(R u1 Z13 1)⟩,⟨(R u20 Z918 20),(R (R Z4871 u76 76) u107 107),Z7809,(R u20 Z918 20)⟩,⟨Z1957,Z5627,Z1957,Z1957⟩,⟨(R u63 Z2843 63),(R (R Z6554 u28 28) u44 44),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z293,(R Z4083 u106 106),(R (R Z7244 u24 24) u44 44),Z293⟩,⟨(R u57 Z1244 57),(R Z5019 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2099 57),(R (R Z5756 u106 106) u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3117,(R Z6751 u68 68),Z3117,Z3117⟩⟩,⟨⟨Z500,Z4486,Z7481,Z500⟩,⟨Z1633,Z5292,Z1633,Z1633⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z5992 u28 28) u68 68),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3424,(R Z6858 u68 68),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4775 u76 76) u107 107),(R (R Z7688 u24 24) u28 28),(R u71 Z749 71)⟩,⟨(R Z1813 u107 107),(R Z5398 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2645,Z6296,Z2645,Z2645⟩,⟨Z3649,(R Z6984 u24 24),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3875,Z7151,(R (R u65 Z34 65) u69 69)⟩,⟨Z1038,(R (R Z4899 u76 76) u117 117),Z7831,Z1038⟩,⟨(R u7 Z1984 7),(R Z5664 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),Z6641,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,(R Z4215 u106 106),(R Z7268 u44 44),Z334⟩,⟨(R u91 Z1374 91),(R Z5047 u117 117),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2285,(R Z5781 u106 106),Z2285,Z2285⟩,⟨(R u126 Z3203 126),(R (R Z6789 u44 44) u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u77 Z628 77),(R Z4570 u106 106),(R Z7524 u28 28),(R u77 Z628 77)⟩,⟨Z1655,(R (R Z5336 u90 90) u117 117),Z1655,Z1655⟩,⟨Z2502,Z6044,Z2502,Z2502⟩,⟨Z3471,(R (R Z6878 u44 44) u68 68),Z3471,Z3471⟩⟩,⟨⟨Z782,(R (R Z4794 u76 76) u90 90),(R (R Z7714 u24 24) u44 44),Z782⟩,⟨(R Z1839 u44 44),(R Z5523 u107 107),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2664,(R Z6360 u24 24),Z2664,Z2664⟩,⟨Z3707,(R Z7023 u44 44),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3974 u76 76),Z7170,(R u65 Z70 65)⟩,⟨Z1103,(R Z4945 u90 90),Z1103,Z1103⟩,⟨(R u71 Z2021 71),(R Z5689 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2959 121),Z6708,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4291 u90 90),(R Z7401 u28 28),(R u1 Z395 1)⟩,⟨Z1447,(R Z5231 u117 117),Z1447,Z1447⟩,⟨(R u77 Z2336 77),Z5817,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6817 u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R (R Z677 u13 13) u30 30) u46 46),(R Z4635 u117 117),(R (R Z7584 u24 24) u44 44),(R (R (R Z677 u13 13) u30 30) u46 46)⟩,⟨Z1712,(R Z5356 u90 90),Z1712,Z1712⟩,⟨(R Z2556 u117 117),(R Z6130 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3528,Z6895,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4829 u76 76) u107 107),(R Z7745 u28 28),(R u1 Z817 1)⟩,⟨(R Z1867 u68 68),Z5560,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6448,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3754,(R Z7071 u24 24),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4022 u76 76),Z7210,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,(R Z4992 u106 106),Z1127,Z1127⟩,⟨Z2061,Z5725,Z2061,Z2061⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6733 u68 68),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z451,Z4415,(R Z7442 u24 24),Z451⟩,⟨Z1553,(R (R Z5268 u106 106) u107 107),Z1553,Z1553⟩,⟨(R u63 Z2418 63),(R Z5858 u117 117),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3359,(R (R Z6839 u28 28) u68 68),Z3359,Z3359⟩⟩,⟨⟨Z704,(R Z4737 u76 76),Z7613,Z704⟩,⟨(R Z1759 u106 106),(R (R Z5376 u90 90) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2608,Z6188,Z2608,Z2608⟩,⟨Z3613,Z6946,Z3613,Z3613⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z4850 u76 76) u107 107),(R (R Z7765 u28 28) u44 44),(R u20 Z868 20)⟩,⟨(R (R Z1921 u69 69) u117 117),Z5606,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R Z2745 u61 61),(R Z6510 u24 24),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3784,(R Z7097 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3841,(R (R Z7133 u28 28) u44 44),(R u1 Z17 1)⟩,⟨(R u91 Z958 91),(R Z4877 u76 76),Z7815,(R u91 Z958 91)⟩,⟨Z1965,Z5633,Z1965,Z1965⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6568 u28 28),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z297 u69 69),Z4094,(R Z7248 u28 28),(R Z297 u69 69)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5025 u107 107) u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2128 121),(R Z5762 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3121,(R Z6757 u68 68),Z3121,Z3121⟩⟩,⟨⟨(R Z519 u27 27),(R Z4518 u107 107),(R Z7491 u28 28),(R Z519 u27 27)⟩,⟨Z1640,(R Z5299 u117 117),Z1640,Z1640⟩,⟨Z2486,(R Z6004 u68 68),Z2486,Z2486⟩,⟨Z3430,(R Z6862 u68 68),Z3430,Z3430⟩⟩,⟨⟨Z768,(R Z4779 u76 76),(R (R Z7692 u24 24) u28 28),Z768⟩,⟨(R Z1817 u107 107),(R (R Z5404 u90 90) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2649,Z6316,Z2649,Z2649⟩,⟨Z3658,(R Z6989 u24 24),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,Z7156,(R u1 Z38 1)⟩,⟨Z1054,Z4929,(R Z7843 u44 44),Z1054⟩,⟨(R u7 Z1992 7),(R (R Z5668 u106 106) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z6656,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4239 u117 117),(R Z7274 u44 44),(R u7 Z339 7)⟩,⟨(R u91 Z1379 91),(R Z5195 u90 90),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R Z5792 u107 107) u117 117),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3207 126),(R (R Z6796 u28 28) u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u77 Z635 77),(R Z4583 u106 106),(R Z7530 u28 28),(R u77 Z635 77)⟩,⟨(R u1 Z1663 1),(R (R Z5342 u90 90) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2506,Z6068,Z2506,Z2506⟩,⟨Z3501,(R Z6882 u68 68),Z3501,Z3501⟩⟩,⟨⟨Z794,(R Z4815 u76 76),(R (R Z7723 u24 24) u44 44),Z794⟩,⟨Z1845,Z5537,Z1845,Z1845⟩,⟨(R u20 Z2670 20),Z6374,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3713,Z7039,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3986 u76 76) u90 90),Z7189,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1109,(R Z4950 u90 90),Z1109,Z1109⟩,⟨Z2030,(R Z5703 u117 117),Z2030,Z2030⟩,⟨(R u121 Z2963 121),(R Z6714 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4306 u90 90),Z7409,(R u65 Z415 65)⟩,⟨(R u77 Z1476 77),(R Z5238 u107 107),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u126 Z2382 126),Z5823,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3323,(R Z6822 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u77 Z681 77),(R Z4659 u117 117),(R Z7588 u28 28),(R u77 Z681 77)⟩,⟨Z1726,(R Z5361 u90 90),Z1726,Z1726⟩,⟨(R Z2582 u54 54),Z6138,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3564,Z6899,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z840 65),(R Z4833 u76 76),(R (R Z7750 u28 28) u44 44),(R u65 Z840 65)⟩,⟨Z1871,Z5575,Z1871,Z1871⟩,⟨Z2695,Z6468,Z2695,Z2695⟩,⟨Z3759,Z7077,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z262,(R (R Z4035 u76 76) u117 117),Z7219,Z262⟩,⟨(R u7 Z1145 7),(R Z5003 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2074,Z5730,Z2074,Z2074⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z6738 u28 28) u68 68),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z459,(R Z4433 u107 107),(R Z7451 u28 28),Z459⟩,⟨(R u63 Z1568 63),(R Z5272 u106 106),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2431,(R Z5960 u68 68),Z2431,Z2431⟩,⟨Z3378,(R (R Z6843 u28 28) u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4742 u76 76) u107 107),(R Z7627 u44 44),(R u7 Z714 7)⟩,⟨(R Z1763 u106 106),(R (R Z5382 u90 90) u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2613,(R Z6196 u28 28),Z2613,Z2613⟩,⟨Z3617,(R Z6960 u24 24),Z3617,Z3617⟩⟩,⟨⟨(R u20 Z879 20),(R Z4854 u76 76),Z7769,(R u20 Z879 20)⟩,⟨Z1925,(R Z5611 u106 106),Z1925,Z1925⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6518 u24 24) u44 44),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3801,Z7104,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R Z7141 u44 44),(R u65 Z22 65)⟩,⟨(R u20 Z980 20),(R Z4883 u76 76),Z7822,(R u20 Z980 20)⟩,⟨Z1971,(R Z5643 u117 117),Z1971,Z1971⟩,⟨(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),Z6592,(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4107 u117 117),(R (R Z7253 u28 28) u44 44),(R u7 Z317 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5032 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2161 u46 46),(R Z5768 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6762 u68 68),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z548,(R Z4539 u117 117),(R (R Z7512 u24 24) u28 28),Z548⟩,⟨Z1644,(R Z5308 u117 117),Z1644,Z1644⟩,⟨Z2491,(R (R Z6016 u44 44) u68 68),Z2491,Z2491⟩,⟨Z3439,(R Z6867 u68 68),Z3439,Z3439⟩⟩,⟨⟨Z773,(R (R Z4786 u76 76) u90 90),(R (R Z7696 u24 24) u28 28),Z773⟩,⟨Z1822,(R (R Z5413 u90 90) u117 117),Z1822,Z1822⟩,⟨Z2656,(R Z6334 u44 44),Z2656,Z2656⟩,⟨Z3670,(R Z6995 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,Z7162,(R u1 Z42 1)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z4935,Z7848,(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1997 7),(R Z5674 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),Z6672,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4263 u90 90),(R Z7279 u44 44),(R u71 Z363 71)⟩,⟨(R u91 Z1388 91),(R Z5200 u90 90),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5798 u107 107) u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u63 Z3231 63),(R Z6804 u68 68),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R Z4595 u107 107),Z7550,(R u77 (R Z649 u69 69) 77)⟩,⟨(R u65 Z1692 65),(R Z5346 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2515 57),Z6102,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3510,Z6887,Z3510,Z3510⟩⟩,⟨⟨Z804,(R Z4819 u76 76),(R (R Z7729 u24 24) u44 44),Z804⟩,⟨Z1850,(R Z5544 u106 106),Z1850,Z1850⟩,⟨(R u20 Z2675 20),(R Z6406 u24 24),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3719,Z7045,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4002 u76 76),Z7195,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1116,Z4974,Z1116,Z1116⟩,⟨(R u56 Z2042 56),(R Z5712 u106 106),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6721 u28 28) u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4382 u106 106),Z7418,(R u77 (R u65 Z424 65) 77)⟩,⟨(R u77 Z1490 77),Z5242,(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u126 Z2394 126),Z5830,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3333,(R (R (R Z6829 u24 24) u28 28) u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u77 Z685 77),Z4686,(R Z7592 u28 28),(R u77 Z685 77)⟩,⟨Z1736,(R Z5366 u90 90),Z1736,Z1736⟩,⟨Z2589,Z6152,Z2589,Z2589⟩,⟨Z3570,Z6909,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4839 u76 76) u106 106),(R Z7754 u28 28),(R u65 Z849 65)⟩,⟨Z1893,(R Z5588 u106 106),Z1893,Z1893⟩,⟨(R (R Z2715 u84 84) u120 120),Z6488,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3764,(R Z7084 u24 24),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z269,Z4054,(R Z7227 u24 24),Z269⟩,⟨Z1222,(R Z5008 u117 117),Z1222,Z1222⟩,⟨(R Z2080 u120 120),Z5738,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6742 u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4443,Z7461,(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1585 91),(R Z5279 u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2451 u127 127),(R Z5970 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3385,(R (R Z6847 u28 28) u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u77 (R u71 Z733 71) 77),(R Z4746 u76 76),(R Z7636 u24 24),(R u77 (R u71 Z733 71) 77)⟩,⟨Z1773,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1773,Z1773⟩,⟨Z2625,Z6208,Z2625,Z2625⟩,⟨Z3632,(R Z6972 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z909,(R (R Z4861 u76 76) u106 106),Z7780,Z909⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5617 u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u56 Z2828 56),(R Z6526 u24 24),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3808,(R Z7114 u44 44),Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3828,(R (R Z7124 u24 24) u44 44),(R u1 Z7 1)⟩,⟨(R Z915 u90 90),(R (R Z4868 u76 76) u107 107),(R Z7799 u44 44),(R Z915 u90 90)⟩,⟨Z1954,(R Z5623 u107 107),Z1954,Z1954⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z6542 u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z290,Z4071,(R Z7240 u24 24),Z290⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5015 u106 106),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2089 57),(R (R Z5753 u106 106) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3114,(R Z6747 u68 68),Z3114,Z3114⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4474 u106 106),Z7471,(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5286,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z5986 u24 24) u68 68),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3415,(R Z6854 u68 68),Z3415,Z3415⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R Z4771 u76 76),(R Z7647 u28 28),(R u77 (R u71 Z745 71) 77)⟩,⟨Z1791,(R (R Z5393 u90 90) u117 117),Z1791,Z1791⟩,⟨Z2640,Z6226,Z2640,Z2640⟩,⟨Z3644,Z6979,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R Z7148 u44 44),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z4890 u76 76) u117 117),(R Z7828 u44 44),Z1023⟩,⟨Z1976,(R Z5659 u117 117),Z1976,Z1976⟩,⟨(R u57 Z2935 57),Z6633,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4199,Z7265,(R u71 Z329 71)⟩,⟨(R u91 Z1370 91),Z5040,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2209,(R (R Z5775 u106 106) u117 117),Z2209,Z2209⟩,⟨(R u126 Z3200 126),(R Z6785 u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4559 u106 106),(R Z7520 u24 24),(R (R Z571 u28 28) u44 44)⟩,⟨Z1652,(R Z5332 u90 90),Z1652,Z1652⟩,⟨Z2499,(R Z6028 u68 68),Z2499,Z2499⟩,⟨Z3458,(R Z6875 u68 68),Z3458,Z3458⟩⟩,⟨⟨Z778,(R (R Z4791 u76 76) u90 90),(R (R Z7708 u24 24) u44 44),Z778⟩,⟨Z1831,Z5519,Z1831,Z1831⟩,⟨Z2661,Z6348,Z2661,Z2661⟩,⟨Z3690,Z7016,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3931,(R Z7167 u44 44),(R u65 Z67 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R Z4942 u90 90) u106 106),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2016 71),Z5682,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),(R Z6694 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4279 u90 90) u107 107),Z7290,(R Z386 u68 68)⟩,⟨(R u91 Z1393 91),(R Z5225 u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u77 Z2325 77),(R (R Z5807 u107 107) u117 117),(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨(R u126 Z3302 126),(R Z6813 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z673 u13 13) u30 30),Z4622,(R (R Z7578 u24 24) u28 28),(R (R Z673 u13 13) u30 30)⟩,⟨(R u65 Z1701 65),(R (R Z5353 u90 90) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z6116,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3522,Z6892,Z3522,Z3522⟩⟩,⟨⟨(R Z810 u76 76),(R Z4826 u76 76),(R Z7742 u28 28),(R Z810 u76 76)⟩,⟨Z1861,(R Z5552 u107 107),Z1861,Z1861⟩,⟨(R u20 Z2681 20),Z6416,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3738,Z7051,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4011 u76 76) u106 106),(R Z7204 u24 24),(R u20 Z160 20)⟩,⟨Z1124,Z4985,Z1124,Z1124⟩,⟨Z2052,(R Z5720 u107 107),Z2052,Z2052⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6727 u44 44) u68 68),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z440,Z4394,(R Z7437 u24 24),Z440⟩,⟨(R u126 Z1541 126),Z5253,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u63 Z2407 63),Z5845,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3352,(R (R Z6836 u24 24) u68 68),Z3352,Z3352⟩⟩,⟨⟨Z691,(R Z4715 u117 117),Z7605,Z691⟩,⟨Z1751,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1751,Z1751⟩,⟨Z2602,Z6176,Z2602,Z2602⟩,⟨Z3595,(R Z6936 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z859,(R (R Z4845 u76 76) u117 117),(R Z7762 u28 28),Z859⟩,⟨Z1908,(R Z5599 u107 107),Z1908,Z1908⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6500 u24 24),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3780,Z7092,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3832,(R Z7129 u28 28),(R u1 Z14 1)⟩,⟨(R u20 Z921 20),(R (R (R Z4872 u76 76) u107 107) u117 117),Z7810,(R u20 Z921 20)⟩,⟨Z1961,(R Z5628 u117 117),Z1961,Z1961⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6562 u28 28),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4086 u107 107),(R Z7245 u24 24),(R Z294 u69 69)⟩,⟨(R u57 Z1245 57),(R Z5021 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2100 57),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3118,(R (R Z6753 u24 24) u68 68),Z3118,Z3118⟩⟩,⟨⟨(R Z514 u27 27),Z4490,(R Z7483 u44 44),(R Z514 u27 27)⟩,⟨Z1634,Z5293,Z1634,Z1634⟩,⟨Z2481,(R Z5996 u68 68),Z2481,Z2481⟩,⟨Z3425,(R (R Z6859 u44 44) u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z751 71),(R Z4776 u76 76),(R (R Z7689 u24 24) u28 28),(R u71 Z751 71)⟩,⟨Z1814,(R (R Z5399 u90 90) u117 117),Z1814,Z1814⟩,⟨Z2646,Z6304,Z2646,Z2646⟩,⟨Z3651,(R Z6985 u24 24),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,Z3876,Z7153,Z35⟩,⟨Z1041,(R Z4921 u90 90),Z7832,Z1041⟩,⟨(R u7 Z1986 7),(R Z5665 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z6644,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4218 u107 107),Z7270,(R u7 Z335 7)⟩,⟨(R u91 Z1375 91),Z5049,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z5784 u106 106) u117 117),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3204 126),(R Z6790 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u77 Z629 77),(R Z4571 u106 106),(R Z7526 u28 28),(R u77 Z629 77)⟩,⟨Z1656,(R Z5338 u90 90),Z1656,Z1656⟩,⟨Z2503,Z6056,Z2503,Z2503⟩,⟨Z3472,(R (R Z6879 u44 44) u68 68),Z3472,Z3472⟩⟩,⟨⟨Z783,(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z7715 u24 24),Z783⟩,⟨(R Z1842 u44 44),Z5527,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2665,(R Z6362 u28 28),Z2665,Z2665⟩,⟨Z3708,Z7024,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3975 u76 76),Z7171,(R u65 Z71 65)⟩,⟨Z1105,(R Z4946 u90 90),Z1105,Z1105⟩,⟨(R u71 Z2022 71),Z5691,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2960 121),Z6710,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4294 u90 90),Z7404,(R u1 Z396 1)⟩,⟨(R (R (R Z1470 u13 13) u30 30) u61 61),Z5233,(R (R (R Z1470 u13 13) u30 30) u61 61),(R (R (R Z1470 u13 13) u30 30) u61 61)⟩,⟨(R u77 Z2339 77),Z5818,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3317,(R (R Z6818 u24 24) u68 68),Z3317,Z3317⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4643,(R Z7585 u24 24),(R (R Z678 u30 30) u46 46)⟩,⟨Z1713,(R Z5357 u90 90),Z1713,Z1713⟩,⟨Z2560,(R Z6132 u28 28),Z2560,Z2560⟩,⟨Z3531,Z6896,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z823 1),(R Z4830 u76 76),(R Z7746 u28 28),(R u1 Z823 1)⟩,⟨(R Z1868 u68 68),Z5561,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6450 u24 24),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3756,(R Z7072 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4026 u76 76),(R Z7211 u44 44),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1128,(R Z4993 u107 107),Z1128,Z1128⟩,⟨Z2067,Z5726,Z2067,Z2067⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6734 u68 68),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z452,Z4422,(R Z7445 u28 28),Z452⟩,⟨(R u63 Z1557 63),(R Z5269 u106 106),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u63 Z2420 63),(R Z5864 u117 117),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3372,(R (R Z6840 u28 28) u68 68),Z3372,Z3372⟩⟩,⟨⟨Z705,(R Z4738 u76 76),(R Z7614 u44 44),Z705⟩,⟨(R Z1760 u106 106),(R (R Z5377 u90 90) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2610,(R Z6190 u24 24),Z2610,Z2610⟩,⟨Z3614,Z6952,Z3614,Z3614⟩⟩,⟨⟨Z871,(R Z4851 u76 76),(R Z7766 u28 28),Z871⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z5608 u106 106) u107 107),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u126 Z2815 126),(R Z6512 u24 24),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3786,Z7100,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R Z7134 u28 28),(R u1 Z18 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z4878 u76 76),Z7817,(R (R Z966 u84 84) u87 87)⟩,⟨Z1966,(R Z5634 u117 117),Z1966,Z1966⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6576,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4095,(R Z7249 u28 28),(R u7 Z304 7)⟩,⟨(R u121 Z1279 121),(R Z5027 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5763 u106 106),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3123,(R Z6759 u68 68),Z3123,Z3123⟩⟩,⟨⟨(R u91 Z531 91),(R Z4519 u107 107),Z7496,(R u91 Z531 91)⟩,⟨Z1641,Z5301,Z1641,Z1641⟩,⟨Z2487,(R Z6008 u68 68),Z2487,Z2487⟩,⟨Z3433,(R Z6864 u68 68),Z3433,Z3433⟩⟩,⟨⟨Z770,(R (R Z4780 u76 76) u117 117),(R (R (R Z7693 u24 24) u28 28) u44 44),Z770⟩,⟨Z1818,(R Z5406 u90 90),Z1818,Z1818⟩,⟨Z2651,Z6328,Z2651,Z2651⟩,⟨Z3661,(R Z6990 u24 24),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,Z7158,(R u1 Z39 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z4930,(R Z7844 u44 44),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1993 7),(R Z5670 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6661,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),Z4247,Z7275,(R u7 Z341 7)⟩,⟨(R u91 Z1381 91),(R Z5196 u90 90),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5794 u107 107),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 Z3208 126),(R Z6798 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u77 Z644 77),(R Z4590 u107 107),Z7541,(R u77 Z644 77)⟩,⟨(R u1 Z1666 1),(R (R Z5343 u90 90) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6080,Z2507,Z2507⟩,⟨Z3503,(R Z6883 u68 68),Z3503,Z3503⟩⟩,⟨⟨Z798,(R (R Z4816 u76 76) u106 106),(R Z7725 u24 24),Z798⟩,⟨Z1846,(R Z5538 u117 117),Z1846,Z1846⟩,⟨(R u56 Z2671 56),Z6376,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3715,Z7040,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3994 u76 76),(R Z7191 u24 24),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1113,Z4967,Z1113,Z1113⟩,⟨(R u56 Z2033 56),(R (R Z5708 u106 106) u107 107),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u121 Z2964 121),(R Z6717 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z4307 u90 90),(R Z7412 u24 24),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u77 Z1481 77),Z5239,(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u126 Z2384 126),(R Z5824 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3325,(R Z6824 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u77 Z682 77),Z4666,(R Z7589 u28 28),(R u77 Z682 77)⟩,⟨Z1729,(R (R Z5363 u90 90) u106 106),Z1729,Z1729⟩,⟨Z2584,Z6142,Z2584,Z2584⟩,⟨Z3566,Z6900,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4834 u76 76) u117 117),(R Z7751 u28 28),(R u65 Z843 65)⟩,⟨Z1874,Z5579,Z1874,Z1874⟩,⟨Z2700,Z6472,Z2700,Z2700⟩,⟨Z3760,(R Z7078 u44 44),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z265,(R Z4041 u76 76),Z7222,Z265⟩,⟨(R u7 Z1146 7),Z5004,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u120 120),Z5733,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6739 u68 68),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z461,(R Z4434 u107 107),(R Z7452 u28 28),Z461⟩,⟨(R u63 Z1569 63),(R (R Z5273 u106 106) u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5961 u68 68),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3380,(R (R (R Z6844 u28 28) u44 44) u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),(R Z4743 u76 76),(R Z7629 u44 44),(R u7 Z722 7)⟩,⟨(R Z1764 u106 106),(R (R Z5383 u90 90) u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2619,Z6200,Z2619,Z2619⟩,⟨Z3618,(R Z6961 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z882,(R Z4857 u76 76),Z7771,Z882⟩,⟨Z1928,(R Z5612 u106 106),Z1928,Z1928⟩,⟨Z2825,(R Z6521 u24 24),Z2825,Z2825⟩,⟨Z3803,Z7105,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,Z7143,(R u65 Z23 65)⟩,⟨(R u20 Z986 20),(R Z4884 u76 76),(R Z7823 u44 44),(R u20 Z986 20)⟩,⟨Z1972,(R Z5653 u106 106),Z1972,Z1972⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),Z6600,(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4113,(R Z7255 u28 28),(R u71 Z319 71)⟩,⟨(R Z1312 u28 28),Z5034,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5769 u106 106),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3195 126),(R Z6779 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z551,Z4545,(R Z7513 u24 24),Z551⟩,⟨Z1646,(R Z5328 u90 90),Z1646,Z1646⟩,⟨Z2493,(R Z6020 u68 68),Z2493,Z2493⟩,⟨Z3451,(R Z6869 u68 68),Z3451,Z3451⟩⟩,⟨⟨Z774,(R (R Z4787 u76 76) u90 90),(R Z7702 u24 24),Z774⟩,⟨Z1824,Z5509,Z1824,Z1824⟩,⟨Z2657,Z6337,Z2657,Z2657⟩,⟨Z3671,(R Z6996 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,(R Z7163 u44 44),(R u1 Z43 1)⟩,⟨Z1076,(R Z4938 u90 90),Z7852,Z1076⟩,⟨(R u71 Z2007 71),(R Z5675 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2952 121),Z6677,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4266 u90 90),(R Z7283 u44 44),(R u71 Z364 71)⟩,⟨(R u91 Z1389 91),(R Z5201 u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R (R Z2318 u13 13) u46 46) u61 61),(R Z5800 u107 107),(R (R (R Z2318 u13 13) u46 46) u61 61),(R (R (R Z2318 u13 13) u46 46) u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6805 u68 68),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R Z4598 u107 107),(R Z7557 u44 44),(R u77 (R Z650 u69 69) 77)⟩,⟨(R u65 Z1694 65),(R Z5347 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6104,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3512,Z6888,Z3512,Z3512⟩⟩,⟨⟨(R Z805 u76 76),(R Z4820 u76 76),(R Z7730 u24 24),(R Z805 u76 76)⟩,⟨Z1852,(R Z5545 u106 106),Z1852,Z1852⟩,⟨(R u20 Z2676 20),(R Z6408 u24 24),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3722,Z7046,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4006 u76 76),Z7197,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,Z4977,Z1118,Z1118⟩,⟨(R u56 Z2044 56),(R (R Z5713 u106 106) u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6723 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4383 u106 106),(R Z7419 u44 44),(R u65 Z427 65)⟩,⟨Z1495,(R Z5243 u117 117),Z1495,Z1495⟩,⟨(R Z2396 u106 106),(R Z5833 u117 117),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3335,(R (R Z6830 u24 24) u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u77 Z686 77),Z4687,(R (R Z7593 u28 28) u44 44),(R u77 Z686 77)⟩,⟨Z1739,(R Z5367 u90 90),Z1739,Z1739⟩,⟨Z2593,(R Z6154 u44 44),Z2593,Z2593⟩,⟨Z3589,Z6910,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4840 u76 76) u107 107),(R Z7757 u28 28),(R u65 Z851 65)⟩,⟨Z1894,(R Z5589 u107 107),Z1894,Z1894⟩,⟨(R (R Z2717 u84 84) u120 120),Z6492,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3769,(R Z7085 u28 28),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z270,Z4055,Z7231,Z270⟩,⟨(R (R Z1229 u84 84) u87 87),Z5010,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2081 u120 120),(R Z5739 u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6743 u68 68),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4447,Z7466,(R (R Z488 u76 76) u106 106)⟩,⟨(R u91 Z1591 91),(R Z5280 u107 107),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5972 u68 68),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3386,(R Z6848 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4747 u76 76) u117 117),(R (R Z7639 u24 24) u44 44),(R u71 Z736 71)⟩,⟨Z1779,(R (R Z5388 u90 90) u107 107),Z1779,Z1779⟩,⟨Z2629,Z6212,Z2629,Z2629⟩,⟨Z3633,Z6973,Z3633,Z3633⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4862 u76 76) u106 106),(R Z7787 u44 44),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5618 u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6529 u24 24),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3809,(R (R Z7118 u24 24) u28 28),Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3829,(R Z7126 u24 24),(R u1 Z9 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4869 u76 76) u107 107),Z7801,(R (R Z916 u84 84) u90 90)⟩,⟨Z1955,Z5625,Z1955,Z1955⟩,⟨(R u63 Z2836 63),(R Z6548 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z291,Z4079,(R Z7241 u24 24),Z291⟩,⟨Z1235,(R Z5016 u106 106),Z1235,Z1235⟩,⟨(R u57 Z2095 57),(R (R Z5754 u106 106) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3115,(R Z6749 u68 68),Z3115,Z3115⟩⟩,⟨⟨Z493,(R Z4475 u106 106),Z7472,Z493⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z5288 u117 117),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5988 u24 24) u68 68),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3420,(R Z6856 u68 68),Z3420,Z3420⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R Z4772 u76 76),(R Z7650 u28 28),(R u77 (R u71 Z746 71) 77)⟩,⟨Z1794,(R Z5395 u90 90),Z1794,Z1794⟩,⟨Z2642,Z6232,Z2642,Z2642⟩,⟨Z3645,Z6981,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,Z7149,(R u65 Z32 65)⟩,⟨Z1027,(R Z4892 u76 76),(R Z7829 u44 44),Z1027⟩,⟨Z1977,Z5661,Z1977,Z1977⟩,⟨(R u57 Z2936 57),Z6636,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4203,Z7266,(R u71 Z331 71)⟩,⟨(R u91 Z1372 91),(R Z5043 u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2210 u44 44),(R Z5777 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3201 126),(R Z6786 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4562 u106 106),(R Z7521 u24 24),(R (R Z572 u28 28) u44 44)⟩,⟨Z1653,(R Z5333 u90 90),Z1653,Z1653⟩,⟨Z2500,Z6030,Z2500,Z2500⟩,⟨Z3469,(R Z6876 u68 68),Z3469,Z3469⟩⟩,⟨⟨Z779,(R (R Z4792 u76 76) u90 90),(R Z7709 u24 24),Z779⟩,⟨Z1834,Z5521,Z1834,Z1834⟩,⟨Z2662,Z6356,Z2662,Z2662⟩,⟨Z3691,Z7017,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3939 u107 107),(R Z7168 u44 44),(R u65 Z68 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4943 u90 90) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z5683 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),(R Z6700 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R Z4283 u90 90),Z7291,Z387⟩,⟨(R u91 Z1427 91),Z5229,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2332,(R Z5809 u107 107),Z2332,Z2332⟩,⟨(R u126 Z3303 126),(R (R Z6814 u44 44) u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R Z675 u13 13) u30 30) u46 46),Z4623,(R Z7581 u24 24),(R (R (R Z675 u13 13) u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R (R Z5354 u90 90) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z6118,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,Z6893,Z3524,Z3524⟩⟩,⟨⟨Z811,(R Z4827 u76 76),(R Z7743 u28 28),Z811⟩,⟨Z1865,(R Z5554 u107 107),Z1865,Z1865⟩,⟨(R u20 Z2682 20),Z6422,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3739,Z7068,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4014 u76 76) u107 107),(R Z7205 u28 28),(R u20 Z161 20)⟩,⟨Z1125,Z4989,Z1125,Z1125⟩,⟨Z2057,(R (R Z5721 u107 107) u117 117),Z2057,Z2057⟩,⟨(R u57 Z3020 57),(R Z6729 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z444,(R Z4407 u117 117),(R Z7439 u24 24),Z444⟩,⟨(R u126 Z1542 126),(R Z5254 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u63 Z2413 63),(R Z5848 u117 117),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3353,(R (R Z6837 u24 24) u68 68),Z3353,Z3353⟩⟩,⟨⟨Z692,(R Z4734 u76 76),Z7607,Z692⟩,⟨Z1754,(R (R Z5374 u90 90) u106 106),Z1754,Z1754⟩,⟨Z2605,Z6178,Z2605,Z2605⟩,⟨Z3596,Z6939,Z3596,Z3596⟩⟩,⟨⟨Z864,(R Z4847 u76 76),(R (R Z7763 u28 28) u44 44),Z864⟩,⟨(R Z1919 u69 69),Z5602,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6502 u24 24),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3782,Z7093,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R Z7130 u28 28),(R u1 Z15 1)⟩,⟨(R u20 Z924 20),(R (R Z4874 u76 76) u107 107),(R Z7812 u44 44),(R u20 Z924 20)⟩,⟨Z1962,Z5630,Z1962,Z1962⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6564 u28 28),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4087 u107 107),(R Z7246 u24 24),(R Z295 u69 69)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5023 u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2102 57),(R (R Z5759 u106 106) u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3119,(R (R Z6754 u28 28) u68 68),Z3119,Z3119⟩⟩,⟨⟨Z515,Z4491,Z7486,Z515⟩,⟨Z1637,(R Z5294 u117 117),Z1637,Z1637⟩,⟨Z2482,(R Z6000 u68 68),Z2482,Z2482⟩,⟨Z3427,(R Z6860 u68 68),Z3427,Z3427⟩⟩,⟨⟨Z758,(R Z4777 u76 76),(R (R Z7690 u24 24) u28 28),Z758⟩,⟨(R Z1815 u107 107),(R Z5401 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2647,(R Z6308 u24 24),Z2647,Z2647⟩,⟨Z3654,(R Z6986 u24 24),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R Z7154 u44 44),(R u1 Z36 1)⟩,⟨Z1044,Z4924,Z7834,Z1044⟩,⟨(R u7 Z1987 7),(R Z5666 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z6652,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4219 u107 107),Z7271,(R u7 Z336 7)⟩,⟨(R u91 Z1376 91),(R Z5052 u117 117),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5789 u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3205 126),(R Z6791 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u77 Z631 77),(R (R Z4575 u106 106) u117 117),(R Z7528 u28 28),(R u77 Z631 77)⟩,⟨Z1657,(R Z5340 u90 90),Z1657,Z1657⟩,⟨Z2504,(R Z6058 u24 24),Z2504,Z2504⟩,⟨Z3475,(R (R Z6880 u44 44) u68 68),Z3475,Z3475⟩⟩,⟨⟨Z787,(R (R Z4797 u76 76) u90 90),(R Z7716 u24 24),Z787⟩,⟨(R Z1843 u44 44),(R Z5528 u117 117),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2666,(R Z6364 u28 28),Z2666,Z2666⟩,⟨Z3710,Z7025,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z3982 u76 76),Z7172,(R Z87 u68 68)⟩,⟨Z1106,(R Z4947 u90 90),Z1106,Z1106⟩,⟨(R u71 Z2023 71),Z5696,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z6712,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4297 u90 90) u117 117),Z7406,(R u1 Z401 1)⟩,⟨(R (R (R Z1471 u13 13) u30 30) u61 61),Z5235,(R (R (R Z1471 u13 13) u30 30) u61 61),(R (R (R Z1471 u13 13) u30 30) u61 61)⟩,⟨Z2342,(R Z5819 u117 117),Z2342,Z2342⟩,⟨Z3319,(R (R Z6819 u28 28) u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u77 Z679 77),Z4654,(R Z7586 u24 24),(R u77 Z679 77)⟩,⟨Z1723,(R Z5358 u90 90),Z1723,Z1723⟩,⟨Z2576,Z6134,Z2576,Z2576⟩,⟨Z3534,(R Z6897 u44 44),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z825 1),(R Z4831 u76 76),(R Z7747 u28 28),(R u1 Z825 1)⟩,⟨(R Z1869 u68 68),Z5564,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u20 Z2686 20),(R Z6452 u24 24),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3757,Z7074,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4030 u76 76),Z7213,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z4997,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2069,Z5727,Z2069,Z2069⟩,⟨(R u57 Z3032 57),(R Z6735 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z453,Z4427,(R Z7446 u28 28),Z453⟩,⟨(R u63 Z1562 63),(R Z5270 u106 106),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2423,(R Z5957 u68 68),Z2423,Z2423⟩,⟨Z3373,(R (R Z6841 u28 28) u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),(R Z4739 u76 76),(R Z7623 u44 44),(R u7 Z710 7)⟩,⟨Z1761,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1761,Z1761⟩,⟨Z2611,(R Z6192 u24 24),Z2611,Z2611⟩,⟨Z3615,Z6953,Z3615,Z3615⟩⟩,⟨⟨(R u20 Z875 20),(R Z4852 u76 76),(R Z7767 u28 28),(R u20 Z875 20)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5609 u106 106),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u126 Z2816 126),(R Z6514 u24 24),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3787,Z7102,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R Z7135 u28 28),(R u65 Z19 65)⟩,⟨(R u20 Z973 20),(R (R Z4879 u76 76) u117 117),Z7818,(R u20 Z973 20)⟩,⟨Z1968,Z5638,Z1968,Z1968⟩,⟨(R u56 Z2884 56),Z6580,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z305 7),Z4098,(R Z7250 u28 28),(R u7 Z305 7)⟩,⟨(R u121 Z1280 121),Z5030,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5764 u106 106) u117 117),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6760 u44 44) u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4523,(R Z7497 u44 44),(R (R Z541 u76 76) u107 107)⟩,⟨Z1642,(R Z5303 u117 117),Z1642,Z1642⟩,⟨Z2488,(R Z6012 u68 68),Z2488,Z2488⟩,⟨Z3434,(R (R Z6865 u44 44) u68 68),Z3434,Z3434⟩⟩,⟨⟨Z771,(R Z4782 u76 76),(R (R Z7694 u24 24) u28 28),Z771⟩,⟨Z1819,(R (R Z5408 u90 90) u117 117),Z1819,Z1819⟩,⟨Z2652,Z6329,Z2652,Z2652⟩,⟨Z3663,(R Z6993 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R Z7159 u44 44),(R u1 Z40 1)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z4931,Z7846,(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1995 7),(R Z5672 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),Z6664,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4258 u90 90),Z7276,(R u7 Z343 7)⟩,⟨(R u91 Z1384 91),(R (R Z5198 u90 90) u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5796 u107 107),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u126 Z3209 126),(R Z6801 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R Z4591 u107 107),Z7544,(R u77 (R Z646 u69 69) 77)⟩,⟨(R u1 Z1672 1),(R Z5344 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z6084,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,Z6884,Z3505,Z3505⟩⟩,⟨⟨Z799,(R (R Z4817 u76 76) u107 107),(R (R Z7727 u24 24) u44 44),Z799⟩,⟨Z1847,Z5540,Z1847,Z1847⟩,⟨(R u56 Z2672 56),Z6400,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3716,(R Z7042 u24 24),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3995 u76 76),(R Z7192 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R Z4969 u106 106),Z1114,Z1114⟩,⟨(R u56 Z2036 56),(R Z5710 u106 106),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6718 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4371,(R Z7413 u28 28),(R u65 Z421 65)⟩,⟨Z1484,Z5240,Z1484,Z1484⟩,⟨(R u126 Z2388 126),Z5826,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3326,(R (R Z6825 u44 44) u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u77 Z683 77),Z4667,(R Z7590 u28 28),(R u77 Z683 77)⟩,⟨Z1734,(R (R Z5364 u90 90) u107 107),Z1734,Z1734⟩,⟨(R Z2585 u54 54),Z6144,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3568,Z6905,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z845 65),(R Z4836 u76 76),(R Z7752 u28 28),(R u65 Z845 65)⟩,⟨Z1879,(R Z5582 u117 117),Z1879,Z1879⟩,⟨Z2706,Z6476,Z2706,Z2706⟩,⟨Z3762,Z7079,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z267,(R Z4042 u76 76),(R Z7223 u44 44),Z267⟩,⟨(R u7 Z1148 7),Z5006,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2078,(R Z5734 u117 117),Z2078,Z2078⟩,⟨Z3071,(R Z6740 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z462,(R Z4435 u107 107),Z7454,Z462⟩,⟨(R Z1574 u27 27),(R Z5275 u106 106),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2449 u107 107),(R Z5962 u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3382,(R (R Z6845 u28 28) u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),(R Z4744 u76 76),Z7632,(R u7 Z723 7)⟩,⟨Z1765,(R (R Z5384 u90 90) u107 107),Z1765,Z1765⟩,⟨Z2620,Z6202,Z2620,Z2620⟩,⟨Z3619,Z6964,Z3619,Z3619⟩⟩,⟨⟨Z883,(R (R (R Z4859 u76 76) u106 106) u107 107),Z7773,Z883⟩,⟨Z1931,(R (R Z5613 u106 106) u117 117),Z1931,Z1931⟩,⟨(R u56 Z2826 56),(R Z6524 u24 24),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3805,Z7106,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,Z7145,(R u65 Z25 65)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),(R (R Z4885 u76 76) u117 117),Z7824,(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨Z1973,(R Z5654 u107 107),Z1973,Z1973⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),Z6610,(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4114,(R Z7256 u28 28),(R u71 Z320 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5036,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2200,(R (R Z5770 u106 106) u117 117),Z2200,Z2200⟩,⟨(R u126 Z3197 126),(R Z6780 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z557,Z4547,(R Z7514 u24 24),Z557⟩,⟨Z1649,(R Z5329 u90 90),Z1649,Z1649⟩,⟨Z2495,(R Z6021 u68 68),Z2495,Z2495⟩,⟨Z3454,(R (R Z6870 u44 44) u68 68),Z3454,Z3454⟩⟩,⟨⟨Z775,(R (R Z4788 u76 76) u90 90),(R Z7703 u24 24),Z775⟩,⟨Z1825,(R Z5511 u106 106),Z1825,Z1825⟩,⟨Z2658,Z6340,Z2658,Z2658⟩,⟨Z3675,Z7003,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,Z7164,(R u1 Z44 1)⟩,⟨Z1082,(R Z4939 u90 90),Z1082,Z1082⟩,⟨(R u71 Z2010 71),(R (R Z5676 u107 107) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2953 121),Z6680,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4274 u90 90) u106 106),Z7285,(R u71 Z368 71)⟩,⟨(R u91 Z1390 91),(R (R Z5204 u90 90) u117 117),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R (R Z2319 u13 13) u46 46) u61 61),(R Z5802 u107 107),(R (R (R Z2319 u13 13) u46 46) u61 61),(R (R (R Z2319 u13 13) u46 46) u61 61)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6807 u24 24) u68 68),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R (R Z4606 u107 107) u117 117),Z7559,(R u77 (R Z651 u69 69) 77)⟩,⟨(R u65 Z1695 65),(R (R Z5348 u90 90) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2530,Z6110,Z2530,Z2530⟩,⟨Z3515,Z6889,Z3515,Z3515⟩⟩,⟨⟨(R Z806 u76 76),(R Z4821 u76 76),(R Z7732 u24 24),(R Z806 u76 76)⟩,⟨Z1855,(R Z5546 u106 106),Z1855,Z1855⟩,⟨(R u56 Z2677 56),(R Z6409 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3733,Z7048,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4007 u76 76),(R Z7198 u44 44),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1119,(R Z4981 u106 106),Z1119,Z1119⟩,⟨(R u56 Z2046 56),(R Z5715 u106 106),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6724 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4386 u107 107),Z7420,(R u65 Z428 65)⟩,⟨(R u126 Z1530 126),Z5245,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2401,Z5838,Z2401,Z2401⟩,⟨Z3337,(R (R Z6832 u24 24) u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u77 Z687 77),(R Z4695 u117 117),(R Z7594 u28 28),(R u77 Z687 77)⟩,⟨Z1741,(R Z5368 u90 90),Z1741,Z1741⟩,⟨Z2596,Z6160,Z2596,Z2596⟩,⟨Z3591,Z6911,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z853 65),(R Z4841 u76 76),(R (R Z7759 u28 28) u44 44),(R u65 Z853 65)⟩,⟨Z1897,Z5593,Z1897,Z1897⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6494 u24 24) u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3775,Z7088,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z284,(R Z4058 u90 90),(R Z7234 u44 44),Z284⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5012 u106 106) u107 107),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2082 u120 120),Z5741,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3102,(R (R Z6744 u44 44) u68 68),Z3102,Z3102⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4450,Z7467,(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5281 u107 107) u117 117),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5974 u68 68),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3388,(R Z6849 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z739 71),(R Z4749 u76 76),(R Z7641 u24 24),(R u71 Z739 71)⟩,⟨Z1787,(R Z5390 u90 90),Z1787,Z1787⟩,⟨Z2632,Z6216,Z2632,Z2632⟩,⟨Z3635,Z6975,Z3635,Z3635⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4863 u76 76) u106 106),Z7789,(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5619 u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u56 Z2831 56),(R Z6530 u24 24),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3823,(R Z7121 u24 24),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38152 ok38152)
