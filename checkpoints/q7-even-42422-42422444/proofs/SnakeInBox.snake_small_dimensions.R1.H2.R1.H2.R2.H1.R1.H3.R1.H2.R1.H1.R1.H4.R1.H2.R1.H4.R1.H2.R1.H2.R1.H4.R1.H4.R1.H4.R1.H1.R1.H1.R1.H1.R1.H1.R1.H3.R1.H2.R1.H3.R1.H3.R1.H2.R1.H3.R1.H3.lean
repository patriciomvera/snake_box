import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s33620 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1867787) (lf 90117) (lf 90117)) (node (lf 125355399856260) (lf 1144040757645852744) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852103) (lf 8781388844198808289288) (lf 48933703852103) (lf 48933703852103)) (node (lf 1121531563521802424) (lf 891820483057057824) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1138699) (lf 1409064) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 1103496267042521096) (lf 7449468971) (lf 7449468971)) (node (lf 1531270608053633044) (lf 6493920523659648335884) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3522845) (lf 8191291208715307974694) (lf 3522845) (lf 3522845))) (node (node (lf 1543675923) (lf 139649520484424) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 134704670638112) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690001951) (lf 7305586274501646270484) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260753) (lf 8781623061066245931070) (lf 3260753) (lf 3260753))) (node (node (lf 1286173) (lf 1035930175722291258) (lf 1286173) (lf 1286173)) (node (lf 9371810785588483047582) (lf 5682227753418909384712) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 2040037) (lf 7674584207470803320854) (lf 2040037) (lf 2040037)) (lf 10469212171))) (node (node (node (lf 1204359) (lf 954857689472204828) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 1144039663905783892) (lf 100617059360931) (lf 100617059360931)) (node (lf 614413) (lf 7674611221371986198536) (lf 614413) (lf 614413)) (node (lf 140203706269886) (lf 828759099465662500) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 774698310208405636) (lf 12885426216) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11215908654132681310224) (lf 1103503963892465676) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232641470487) (lf 7969669056758351577100) (lf 52232641470487) (lf 52232641470487)) (node (lf 3162411) (lf 7231979457584931782704) (lf 3162411) (lf 3162411))) (node (node (lf 5704491029) (lf 139653278957694) (lf 5704491029) (lf 5704491029)) (node (lf 105015911276715) (lf 1103492970520854566) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332689952801) (lf 7674584206371291693076) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342687) (lf 8781623070961850581072) (lf 3342687) (lf 3342687))) (node (node (lf 990895282651873428) (lf 15302344762) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115490054320) (lf 666607513789169672) (lf 106115490054320) (lf 106115490054320)) (node (lf 15973613744) (lf 972878684648833046) (lf 15973613744) (lf 15973613744)) (lf 1138728))) (node (node (node (lf 2483134469) (lf 102265050841116) (lf 2483134469) (lf 2483134469)) (node (lf 1342097980609806346) (lf 16643981398) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 7449862223) (lf 1071957875511640072) (lf 7449862223) (lf 7449862223)) (node (lf 3293449) (lf 7674737337554715590692) (lf 3293449) (lf 3293449))) (node (node (lf 1302673) (lf 136347495612456) (lf 1302673) (lf 1302673)) (node (lf 12282388643) (lf 1103472078725873686) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 828753600296828940) (lf 66526426865737) (lf 66526426865737)) (node (lf 3408183) (lf 8191327243009885143088) (lf 3408183) (lf 3408183))) (node (node (lf 12282159251) (lf 9150449851752004452406) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 1103512762401538096) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 999900282278887444) (lf 15369789603) (lf 15369789603)) (lf 3375481)) (node (node (lf 14966579355) (lf 12885606464) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 6493929528659879837704) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859763) (lf 891797393312579610) (lf 1859763) (lf 1859763)) (lf 954865381221548043))) (node (node (node (lf 73735) (lf 1026943870812553244) (lf 73735) (lf 73735)) (node (lf 103915728511141) (lf 9372063008604333998182) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101206735) (lf 7969885227341442498568) (lf 15101206735) (lf 15101206735)) (node (lf 3277077) (lf 936849888703545382) (lf 3277077) (lf 3277077))) (node (node (lf 3288473613) (lf 102266124812346) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 134702523695130) (lf 101717107957927) (lf 101717107957927)) (node (lf 14966939803) (lf 7231979437793722482700) (lf 14966939803) (lf 14966939803)) (node (lf 3162439) (lf 936859785516154954) (lf 3162439) (lf 3162439))) (node (node (lf 118759605059732) (lf 15302311990) (lf 118759605059732) (lf 118759605059732)) (node (lf 106115691372719) (lf 1103503967650562116) (lf 106115691372719) (lf 106115691372719)) (node (lf 16040911075) (lf 693636808134836246) (lf 16040911075) (lf 16040911075)) (lf 85770966892555)) (node (node (lf 11476967587) (lf 125358553333832) (lf 11476967587) (lf 11476967587)) (node (lf 47834058006599) (lf 792708304429383688) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986667575) (lf 972868784883023904) (lf 7986667575) (lf 7986667575)) (lf 136348770959432)))) (node (node (node (node (lf 155659) (lf 15435874315) (lf 155659) (lf 155659)) (node (lf 56627600613411) (lf 1008922871206690900) (lf 56627600613411) (lf 56627600613411)) (node (lf 44535120437257) (lf 7231871349203642138632) (lf 44535120437257) (lf 44535120437257)) (node (lf 16376365244) (lf 1071964470836232224) (lf 16376365244) (lf 16376365244))) (node (node (lf 614411) (lf 1035927976698888232) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 1103463281961631756) (lf 11879702699) (lf 11879702699)) (node (lf 117112149942421) (lf 7305577262904345001996) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277089) (lf 7305703380186586021930) (lf 3277089) (lf 3277089))) (node (node (lf 1812127763) (lf 1117009267364134996) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184567) (lf 134702523777060) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913288357382309134366) (lf 7010456383720266088468) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3391829) (lf 8191246189211708604484) (lf 3391829) (lf 3391829))) (node (node (lf 18143888187405) (lf 954865381355978810) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028272) (lf 6272523563778688778248) (lf 175926223028272) (lf 175926223028272)) (node (lf 69826438291503) (lf 7305658333195195957270) (lf 69826438291503) (lf 69826438291503)) (lf 11543863336))) (node (node (node (lf 1335435) (lf 1116987276057837596) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 139652204838996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 565261) (lf 7305703361494888349704) (lf 565261) (lf 565261)) (node (lf 3227907) (lf 855785095276511268) (lf 3227907) (lf 3227907))) (node (node (lf 253969) (lf 5771952168) (lf 253969) (lf 253969)) (node (lf 11879702701) (lf 1103473178103300116) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151174) (lf 7305604284502109274124) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3309867) (lf 8191210149419573297200) (lf 3309867) (lf 3309867))) (node (node (lf 10537312389) (lf 17047060606) (lf 10537312389) (lf 10537312389)) (node (lf 855787295844221098) (lf 1103512761730449446) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1585320401054597152) (lf 7305658332095684329492) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3514795)) (node (node (lf 2214846491) (lf 9371981919621785370682) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 828743704423596040) (lf 5033746499) (lf 5033746499)) (node (lf 811091) (lf 7453367393773962166294) (lf 811091) (lf 811091)) (lf 102266124582923))) (node (node (node (lf 9463472261) (lf 105563585773596) (lf 9463472261) (lf 9463472261)) (node (lf 102816082665643) (lf 1144039664711090272) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040730831) (lf 7674701293364533772296) (lf 16040730831) (lf 16040730831)) (node (lf 3244301) (lf 8781623046772594769956) (lf 3244301) (lf 3244301))) (node (node (lf 1433739) (lf 1117015860944044072) (lf 1433739) (lf 1433739)) (node (lf 837769598262853778) (lf 134702523662358) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101272277) (lf 7674593209172499939340) (lf 15101272277) (lf 15101272277)) (node (lf 3391803) (lf 936853188446388286) (lf 3391803) (lf 3391803))) (node (node (lf 10134659209) (lf 1026937275487518774) (lf 10134659209) (lf 10134659209)) (node (lf 69823350956087) (lf 134703731900490) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789637) (lf 7453367392674450538516) (lf 15369789637) (lf 15369789637)) (lf 3473785)) (node (node (lf 35736342749213) (lf 9150593972437638709312) (lf 35736342749213) (lf 35736342749213)) (node (lf 125908377182403) (lf 7674521149379438624776) (lf 125908377182403) (lf 125908377182403)) (node (lf 2007269) (lf 7969741122048971030554) (lf 2007269) (lf 2007269)) (lf 12483387450))) (node (node (node (lf 1122439) (lf 1035953269090598940) (lf 1122439) (lf 1122439)) (node (lf 846773498580123812) (lf 1103464381204840456) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5839167571) (lf 8781559980984648679432) (lf 5839167571) (lf 5839167571)) (node (lf 3227927) (lf 7231979452087373643814) (lf 3227927) (lf 3227927))) (node (node (lf 5435957257) (lf 105564659580992) (lf 5435957257) (lf 5435957257)) (node (lf 135802505339063) (lf 1103496268250480666) (lf 135802505339063) (lf 135802505339063)) (node (lf 122060556288154) (lf 7305793435686459179020) (lf 122060556288154) (lf 122060556288154)) (node (lf 3293511) (lf 999917876880851032) (lf 3293511) (lf 3293511))) (node (node (lf 1269787) (lf 9371981917422762115126) (lf 1269787) (lf 1269787)) (node (lf 140200686117023) (lf 1103503967784779846) (lf 140200686117023) (lf 140200686117023)) (node (lf 16040911047) (lf 7674539171474529533974) (lf 16040911047) (lf 16040911047)) (lf 116557292929035)) (node (node (lf 12013854883) (lf 123151745466440) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 891787497707929608) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114783975) (lf 891809487940616224) (lf 17114783975) (lf 17114783975)) (lf 1035944471588290644)))) (node (node (node (node (lf 548883) (lf 85766739132444) (lf 548883) (lf 548883)) (node (lf 30239724199971) (lf 1117009263874195540) (lf 30239724199971) (lf 30239724199971)) (node (lf 12101460469257547055112) (lf 7969741112153366380552) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1720444884563509310) (lf 972891874627551264) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1663115) (lf 102259413696552) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 1103472078054785036) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406084) (lf 8191020978444014092300) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3309861) (lf 7969876238833885413418) (lf 3309861) (lf 3309861))) (node (node (lf 14161191059) (lf 1409110) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 1103496268921569316) (lf 1531963) (lf 1531963)) (node (lf 140202833862863) (lf 7969687075554907602964) (lf 140202833862863) (lf 140202833862863)) (node (lf 3359063) (lf 8781587035567761784900) (lf 3359063) (lf 3359063))) (node (node (lf 86322065875085) (lf 125356808519738) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421881) (lf 7231754255613330292744) (lf 106115691421881) (lf 106115691421881)) (node (lf 17114718439) (lf 7305703369191469744150) (lf 17114718439) (lf 17114718439)) (lf 105562176487464))) (node (node (node (lf 1597603) (lf 8264961085922410414108) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 1117015860944044118) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465223) (lf 8781442887394336833544) (lf 5436465223) (lf 5436465223)) (node (lf 3350935) (lf 972878685588357156) (lf 3350935) (lf 3350935))) (node (node (lf 385035) (lf 136347495497768) (lf 385035) (lf 385035)) (node (lf 11879686289) (lf 1103489670777962516) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348821) (lf 101164465258508) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244337) (lf 7969876242132420296752) (lf 3244337) (lf 3244337))) (node (node (lf 954848892909928580) (lf 1026922981836144694) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855786745484361882) (lf 1103496269324222506) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709890961617) (lf 7305703368091958116372) (lf 123709890961617) (lf 123709890961617)) (lf 3285391)) (node (node (lf 2080595991) (lf 954868679756546112) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 7674512142180183867400) (lf 13624713411) (lf 13624713411)) (node (lf 2023669) (lf 7674737329858134196246) (lf 2023669) (lf 2023669)) (lf 1409163))) (node (node (node (lf 10000375941) (lf 10469572636) (lf 10000375941) (lf 10000375941)) (node (lf 837765199746654346) (lf 139653010145376) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14966972615) (lf 7305793433487435923464) (lf 14966972615) (lf 14966972615)) (node (lf 3211535) (lf 7010555472807673069606) (lf 3211535) (lf 3211535))) (node (node (lf 1695879) (lf 139653278580776) (lf 1695879) (lf 1695879)) (node (lf 20669825044) (lf 1103496267982045206) (lf 20669825044) (lf 20669825044)) (node (lf 14967087315) (lf 7231916387398939181068) (lf 14967087315) (lf 14967087315)) (node (lf 3309887) (lf 936856486981271620) (lf 3309887) (lf 3309887))) (node (node (lf 14563860617) (lf 125356540084278) (lf 14563860617) (lf 14563860617)) (node (lf 69823216705591) (lf 1103490773108179006) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099004218327990436) (lf 7674737328758622568468) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3219847)) (node (node (lf 10625756950164884652048) (lf 1144039662563606592) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125357547602052) (lf 693629111553441800) (lf 125357547602052) (lf 125357547602052)) (node (lf 8121147495) (lf 7674737332057157451802) (lf 8121147495) (lf 8121147495)) (lf 12886040640))) (node (node (node (lf 1122313) (lf 9371981903129110954012) (lf 1122313) (lf 1122313)) (node (lf 846773498580074636) (lf 1103473177297993736) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916691) (lf 8191327221019652587528) (lf 14295916691) (lf 14295916691)) (node (lf 3162395) (lf 7305793449980110340134) (lf 3162395) (lf 3162395))) (node (node (lf 9731940489) (lf 125357211877440) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841239) (lf 134701583253536) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810645) (lf 7969885229540465754124) (lf 1810645) (lf 1810645)) (node (lf 3457353) (lf 7674728344649111994430) (lf 3457353) (lf 3457353))) (node (node (lf 10404098780955983101962) (lf 8265006138411358617658) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200551866543) (lf 1103512764146368586) (lf 140200551866543) (lf 140200551866543)) (node (lf 15503777959) (lf 747680004065984534) (lf 15503777959) (lf 15503777959)) (lf 85770966990876)) (node (node (lf 8338730055520019054755) (lf 136347495612488) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263053914246) (lf 1071931485487104008) (lf 113263053914246) (lf 113263053914246)) (node (lf 2039929) (lf 107764488110112) (lf 2039929) (lf 2039929)) (lf 136348502523990)))) (node (node (node (node (lf 1138821) (lf 10469310492) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 9150593983432754987092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113263322349706) (lf 7010528434717234380808) (lf 113263322349706) (lf 113263322349706)) (node (lf 140203773386943) (lf 7305658340891777351716) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 95117487743109) (lf 1144016568389681192) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040452263) (lf 1103490769752735756) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834291348) (lf 7231799293808627335180) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260711) (lf 882806693846089776) (lf 3260711) (lf 3260711))) (node (node (lf 12013756563) (lf 15033794656) (lf 12013756563) (lf 12013756563)) (node (lf 1414162721943142426) (lf 1103478676869480486) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1144037465621381278) (lf 891794094777696276) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3227993) (lf 8191291226307494019142) (lf 3227993) (lf 3227993))) (node (node (lf 103914386137229) (lf 8486511182484352008250) (lf 103914386137229) (lf 103914386137229)) (node (lf 869299194305118384) (lf 7969624018563054534664) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1958097) (lf 855785094336987158) (lf 1958097) (lf 1958097)) (lf 123154362794024))) (node (node (node (lf 1409359877) (lf 9150404801462079504412) (lf 1409359877) (lf 1409359877)) (node (lf 1333091880732508196) (lf 136354743648342) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6375989323) (lf 909828288926007304) (lf 6375989323) (lf 6375989323)) (node (lf 3178761) (lf 7969849213937586257956) (lf 3178761) (lf 3178761))) (node (node (lf 647215) (lf 1117009263874179112) (lf 647215) (lf 647215)) (node (lf 450611) (lf 1103500665894404116) (lf 450611) (lf 450611)) (node (lf 66526963769431) (lf 936825693675978764) (lf 66526963769431) (lf 66526963769431)) (node (lf 3424565) (lf 8191246178216592326704) (lf 3424565) (lf 3424565))) (node (node (lf 10256777031044682629126) (lf 8265006136212335362102) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559213) (lf 1103489672657010736) (lf 12953559213) (lf 12953559213)) (node (lf 123709958062288) (lf 882806691967041556) (lf 123709958062288) (lf 123709958062288)) (lf 3359091)) (node (node (lf 6375596055) (lf 1116998268757803072) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 5682272789415183171592) (lf 14161600707) (lf 14161600707)) (node (lf 2023651) (lf 7969930271034297679894) (lf 2023651) (lf 2023651)) (lf 125356540485686))) (node (node (node (lf 13221666949) (lf 1035913683047989276) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 16644866168) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465225) (lf 8191237149027105013768) (lf 5436465225) (lf 5436465225)) (node (lf 3326223) (lf 855785095410728998) (lf 3326223) (lf 3326223))) (node (node (lf 7600842271574581133446) (lf 125356540788790) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 65424633159703) (lf 134700509429786) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832787611) (lf 882806691430170636) (lf 14832787611) (lf 14832787611)) (node (lf 3440961) (lf 936857586492899398) (lf 3440961) (lf 3440961))) (node (node (lf 14564139157) (lf 123157516910646) (lf 14564139157) (lf 14564139157)) (node (lf 106115691405495) (lf 1103490773510832196) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029808136231) (lf 7674755343157132083220) (lf 61029808136231) (lf 61029808136231)) (lf 3408255)) (node (node (lf 2885984291) (lf 139650862661696) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 7674539163777948139528) (lf 1630279) (lf 1630279)) (node (lf 8523800663) (lf 855775192826560544) (lf 8523800663) (lf 8523800663)) (lf 15301926984))) (node (node (node (lf 79791760605864921497911300) (lf 11543314472) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228259887) (lf 1103486371437723656) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 666609712812425228) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293467) (lf 7674737338654227218470) (lf 3293467) (lf 3293467))) (node (node (lf 14026940553) (lf 11543429192) (lf 14026940553) (lf 14026940553)) (node (lf 135801968320663) (lf 134703328296992) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832803997) (lf 8191327223218675843084) (lf 14832803997) (lf 14832803997)) (node (lf 3342667) (lf 7969885257028256448574) (lf 3342667) (lf 3342667))) (node (node (lf 12550643867) (lf 9150449853951027707962) (lf 12550643867) (lf 12550643867)) (node (lf 7084410014100092207262) (lf 1103503968992739416) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9076870067985174806694) (lf 891795194289324054) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 85770967367708)) (node (node (lf 125905692565637) (lf 1117015860944044104) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177349128326) (lf 7305649318299359805448) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 25233924184) (lf 882809985133166624) (lf 25233924184) (lf 25233924184)) (lf 15033171979))))) (node (node (node (node (node (lf 155653) (lf 1867915) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 16643981384) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 6494001586253917896712) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007261) (lf 936856480001851424) (lf 2007261) (lf 2007261))) (node (node (lf 106507) (lf 837769590141796392) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 1103500665089097736) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522401300) (lf 828743704692031500) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178785) (lf 8191327237512327004198) (lf 3178785) (lf 3178785))) (node (node (lf 1812111379) (lf 116559775973460) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 134705073340448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701855) (lf 7674521155976508391444) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293521) (lf 7453376426261984362564) (lf 3293521) (lf 3293521))) (node (node (lf 18143888236565) (lf 12482838586) (lf 18143888236565) (lf 18143888236565)) (node (lf 9371806279240076607646) (lf 630578716770140168) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16644882660) (lf 7969732112650693017622) (lf 16644882660) (lf 16644882660)) (lf 10470121500))) (node (node (node (lf 1335431) (lf 94568469676060) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 126458065109076) (lf 127005338427555) (lf 127005338427555)) (node (lf 663621) (lf 828759097586614280) (lf 663621) (lf 663621)) (node (lf 3162371) (lf 7305703376888051138596) (lf 3162371) (lf 3162371))) (node (node (lf 774704907479523466) (lf 1116998268757737512) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1369121227842846736) (lf 1103512759985618956) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 47834326425623) (lf 828747003226963980) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195179) (lf 7305766433879904206896) (lf 3195179) (lf 3195179))) (node (node (lf 10182981046450943836164) (lf 15436447846) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015911276699) (lf 1103496269055787046) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287299617) (lf 7969732111551181389844) (lf 53332287299617) (lf 53332287299617)) (lf 3408225)) (node (node (lf 990895282651873420) (lf 1144039662160953402) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1597507) (lf 6051198663690790535176) (lf 1597507) (lf 1597507)) (node (lf 974947) (lf 999900282413105174) (lf 974947) (lf 974947)) (lf 136348502523944))) (node (node (node (lf 4630618117) (lf 864776895194464284) (lf 4630618117) (lf 4630618117)) (node (lf 1342104577880973322) (lf 1035953273654001760) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14027448523) (lf 7231979435594699227144) (lf 14027448523) (lf 14027448523)) (node (lf 3326217) (lf 7969885242734605287460) (lf 3326217) (lf 3326217))) (node (node (lf 1433745) (lf 125359358738472) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 1103473178237517846) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 7010510422517748121612) (lf 66526963769417) (lf 66526963769417)) (node (lf 3424567) (lf 8781623053369664536624) (lf 3424567) (lf 3424567))) (node (node (lf 12282224791) (lf 100061330079798) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244535) (lf 134702926594110) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 1071957876316946452) (lf 15504007363) (lf 15504007363)) (lf 3408249)) (node (node (lf 12819095703) (lf 1116998268757917760) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 828744803935240200) (lf 1613893) (lf 1613893)) (node (lf 1728691) (lf 936833390257373210) (lf 1728691) (lf 1728691)) (lf 1008908577555300363))) (node (node (node (lf 188423) (lf 8486511165991677591580) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 139654620758136) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206673) (lf 8191246156226359771144) (lf 15101206673) (lf 15101206673)) (node (lf 3293461) (lf 972878685722574886) (lf 3293461) (lf 3293461))) (node (node (lf 5435957261) (lf 1008908582655885370) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957911) (lf 1103486372645683226) (lf 101717107957911) (lf 101717107957911)) (node (lf 14161633435) (lf 7305766414088694906892) (lf 14161633435) (lf 14161633435)) (node (lf 3211591) (lf 972891881070067792) (lf 3211591) (lf 3211591))) (node (node (lf 972878684649324680) (lf 1144039661892517942) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115691372703) (lf 1103512763743715396) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007367) (lf 828747003898052630) (lf 15504007367) (lf 15504007367)) (lf 9060024331)) (node (node (lf 12013838499) (lf 14227767368) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 101164196823048) (lf 56630151028807) (lf 56630151028807)) (node (lf 17114800375) (lf 891806189405683744) (lf 17114800375) (lf 17114800375)) (lf 116557292945492)))) (node (node (node (node (lf 286731) (lf 1117019160485757030) (lf 286731) (lf 286731)) (node (lf 30239724216359) (lf 125358553350228) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166948361) (lf 7305658325498614562824) (lf 48933166948361) (lf 48933166948361)) (node (lf 2089087) (lf 936857579513495584) (lf 2089087) (lf 2089087))) (node (node (lf 1155211) (lf 1116992771199516712) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 1103464381473275916) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237829) (lf 7453151215494289850380) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293473) (lf 936849888971980842) (lf 3293473) (lf 3293473))) (node (node (lf 10134659219) (lf 1144030865128407124) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 1103489671851704356) (lf 16711622839) (lf 16711622839)) (node (lf 15101321423) (lf 7231817312605183361044) (lf 15101321423) (lf 15101321423)) (node (lf 3424597) (lf 8781541999571487998020) (lf 3424597) (lf 3424597))) (node (node (lf 1279039888305635348) (lf 116560715481146) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926223028256) (lf 6493884492663606050824) (lf 175926223028256) (lf 175926223028256)) (node (lf 1648378493358686254) (lf 7674593214670058078230) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 100064618266664))) (node (node (node (lf 1597579) (lf 819740898920677404) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 9372062998708729348180) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1495239061718728716) (lf 7453277314084833198088) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 3260675) (lf 882806693040783396) (lf 3260675) (lf 3260675))) (node (node (lf 385041) (lf 15301410856) (lf 385041) (lf 385041)) (node (lf 12953460911) (lf 1103475377126588436) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151126) (lf 7453178237092054122508) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326251) (lf 7305793455477668479024) (lf 3326251) (lf 3326251))) (node (node (lf 14295474325) (lf 1144050656337707128) (lf 14295474325) (lf 14295474325)) (node (lf 855787295844221082) (lf 1103478677137915946) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025212121) (lf 7674593213570546450452) (lf 123710025212121) (lf 123710025212121)) (lf 3457383)) (node (node (lf 2214846487) (lf 136351925076026) (lf 2214846487) (lf 2214846487)) (node (lf 5570617411) (lf 7010429355525432049672) (lf 5570617411) (lf 5570617411)) (node (lf 811059) (lf 7674728322658879438870) (lf 811059) (lf 811059)) (lf 11543830614))) (node (node (node (lf 10000343173) (lf 9150449837458353291292) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431523) (lf 126458870415456) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 7969849198544423469064) (lf 13893198023) (lf 13893198023)) (node (lf 3260685) (lf 828755801064947750) (lf 3260685) (lf 3260685))) (node (node (lf 1695883) (lf 126459138850856) (lf 1695883) (lf 1695883)) (node (lf 20669939748) (lf 1103486372377247766) (lf 20669939748) (lf 20669939748)) (node (lf 16711885013) (lf 7969741114352389636108) (lf 16711885013) (lf 16711885013)) (node (lf 3440955) (lf 972881985465417790) (lf 3440955) (lf 3440955))) (node (node (lf 12416376981) (lf 8486457137089800208438) (lf 12416376981) (lf 12416376981)) (node (lf 69823350956079) (lf 134704134553680) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369789605) (lf 7674728321559367811092) (lf 15369789605) (lf 15369789605)) (lf 3506553)) (node (node (lf 53330676293663) (lf 9371954901322555981888) (lf 53330676293663) (lf 53330676293663)) (node (lf 125908377182341) (lf 7969669054559328321544) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007253) (lf 855785094605422618) (lf 2007253) (lf 2007253)) (lf 105557948629003))) (node (node (node (lf 1237127) (lf 15302098972) (lf 1237127) (lf 1237127)) (node (lf 792728653582860428) (lf 1103466580228128776) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839151123) (lf 7969930263337716285448) (lf 5839151123) (lf 5839151123)) (node (lf 3277079) (lf 7674701309857208188966) (lf 3277079) (lf 3277079))) (node (node (lf 3288604689) (lf 954868685662224448) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 1103500666297057306) (lf 101717107859607) (lf 101717107859607)) (node (lf 120960373571738) (lf 7674728317161321299980) (lf 120960373571738) (lf 120960373571738)) (node (lf 3342663) (lf 1071975470918910040) (lf 3342663) (lf 3342663))) (node (node (lf 32437673631771) (lf 136351656640566) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911309487) (lf 1103512763877933126) (lf 105015911309487) (lf 105015911309487)) (node (lf 16040911015) (lf 7969687076654419230742) (lf 16040911015) (lf 16040911015)) (lf 9060401163)) (node (node (lf 15235080355) (lf 15301525576) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 909801896485847048) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114783927) (lf 936845484885409824) (lf 17114783927) (lf 17114783927)) (lf 123154362794070)))) (node (node (node (node (lf 548899) (lf 954848888546983964) (lf 548899) (lf 548899)) (node (lf 56628540137507) (lf 1144030862041071700) (lf 56628540137507) (lf 56628540137507)) (node (lf 12101460473106039095304) (lf 8781397851398063046664) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 140204310388959) (lf 999917870841004064) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1155085) (lf 102260353220648) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 1103473177566429196) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834406036) (lf 8781316788803793485836) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162407) (lf 7674737340853250474026) (lf 3162407) (lf 3162407))) (node (node (lf 10403111059) (lf 136350985551958) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 1103500666968145956) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862815) (lf 101165002129428) (lf 140202833862815) (lf 140202833862815)) (node (lf 3424599) (lf 8191327254005001420868) (lf 3424599) (lf 3424599))) (node (node (lf 103914386186389) (lf 12482953274) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691421873) (lf 7305541231908302716936) (lf 106115691421873) (lf 106115691421873)) (node (lf 17114718415) (lf 7674638250666331865110) (lf 17114718415) (lf 17114718415)) (lf 9060286504))) (node (node (node (lf 7158066364012550996100) (lf 1026920781068025884) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 1144037459110920278) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 855785093397463048) (lf 6376005711) (lf 6376005711)) (node (lf 3449251) (lf 1071957877390688292) (lf 3449251) (lf 3449251))) (node (node (lf 385031) (lf 125358553333800) (lf 385031) (lf 385031)) (node (lf 12953460881) (lf 1103490770289606676) (lf 12953460881) (lf 12953460881)) (node (lf 48934106603593) (lf 855760899175350284) (lf 48934106603593) (lf 48934106603593)) (node (lf 3309873) (lf 8191237171017337569328) (lf 3309873) (lf 3309873))) (node (node (lf 47830836371475) (lf 8486340043499488362550) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953559227) (lf 1103500667370799146) (lf 12953559227) (lf 12953559227)) (node (lf 1013431976714764496) (lf 7674638249566820237332) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309935)) (node (node (lf 4228112411) (lf 105558888218688) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 7969660047360073564168) (lf 14161584323) (lf 14161584323)) (node (lf 2007267) (lf 7969885235038023893014) (lf 2007267) (lf 2007267)) (lf 100064618414134))) (node (node (node (lf 11074117765) (lf 1116978477548503068) (lf 11074117765) (lf 11074117765)) (node (lf 837765199679471754) (lf 9372063005305799114848) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040714439) (lf 7453367386077380771848) (lf 16040714439) (lf 16040714439)) (node (lf 3244303) (lf 7305703377987562766374) (lf 3244303) (lf 3244303))) (node (node (lf 1433759) (lf 1144040757645852712) (lf 1433759) (lf 1433759)) (node (lf 1499191) (lf 1103500666028621846) (lf 1499191) (lf 1499191)) (node (lf 14967087307) (lf 7305703363693911605260) (lf 14967087307) (lf 14967087307)) (node (lf 3350935) (lf 972885284000301124) (lf 3350935) (lf 3350935))) (node (node (lf 14564139159) (lf 12214517814) (lf 14564139159) (lf 14564139159)) (node (lf 96111964126363120197550110) (lf 1103496270666399806) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892455) (lf 7969885233938512265236) (lf 1892455) (lf 1892455)) (lf 3416479)) (node (node (lf 10625756967207516225552) (lf 126456722931776) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1026937276495052932) (lf 7231817306008113594376) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121147479) (lf 891802890870751264) (lf 8121147479) (lf 8121147479)) (lf 116553870278663))) (node (node (node (lf 40134926016521) (lf 136349911810076) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 1103475376321282056) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 8781623031379431981064) (lf 1728707) (lf 1728707)) (node (lf 3195163) (lf 7674728331454972461094) (lf 3195163) (lf 3195163))) (node (node (lf 11879456909) (lf 1035933478955040832) (lf 11879456909) (lf 11879456909)) (node (lf 100617327796375) (lf 134701985955872) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810589) (lf 7969930265536739541004) (lf 1810589) (lf 1810589)) (node (lf 3490121) (lf 7969876249829001691198) (lf 3490121) (lf 3490121))) (node (node (lf 10404224882845061103626) (lf 1026926280639512634) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140200551866527) (lf 1103500669920936016) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407143526599) (lf 792716001010778134) (lf 131407143526599) (lf 131407143526599)) (lf 94568470077468)) (node (node (lf 1351717) (lf 139646433149000) (lf 1351717) (lf 1351717)) (node (lf 1035941177349128326) (lf 6493992579054663139336) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 206716307161176) (lf 108863999754272) (lf 206716307161176) (lf 206716307161176)) (lf 139647037456470)))) (node (node (node (node (lf 1204357) (lf 1116978477548240924) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 1035953272848695380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436432453) (lf 7231889363602151653384) (lf 5436432453) (lf 5436432453)) (node (lf 140204243271902) (lf 7674593222366639472676) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 95118293082253) (lf 105557948629032) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040583343) (lf 1103492968776024076) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 7305586270103599759372) (lf 52232775721031) (lf 52232775721031)) (node (lf 3309863) (lf 891813893100847152) (lf 3309863) (lf 3309863))) (node (node (lf 14161240211) (lf 126459139424358) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559979) (lf 134702523793446) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843297) (lf 936830091722489876) (lf 1843297) (lf 1843297)) (node (lf 3277145) (lf 8191327255104513048646) (lf 3277145) (lf 3277145))) (node (node (lf 121506572181645) (lf 123157785346106) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115624304824) (lf 8781280757807751200776) (lf 106115624304824) (lf 106115624304824)) (node (lf 1958065) (lf 882806692101259286) (lf 1958065) (lf 1958065)) (lf 15301148679))) (node (node (node (lf 2483101701) (lf 837755297430192156) (lf 2483101701) (lf 2483101701)) (node (lf 1333091880732491784) (lf 139653278580822) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449731147) (lf 936849886690279432) (lf 7449731147) (lf 7449731147)) (node (lf 3211529) (lf 7305793448880598712356) (lf 3211529) (lf 3211529))) (node (node (lf 81605370723245044590002182) (lf 123151745466408) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 483379) (lf 1103512760522489876) (lf 483379) (lf 483379)) (node (lf 66526426882121) (lf 972854491231813644) (lf 66526426882121) (lf 66526426882121)) (node (lf 3506485) (lf 8781541988576371720240) (lf 3506485) (lf 3506485))) (node (node (lf 10256777044239291965446) (lf 1026926280371077174) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953559197) (lf 1103490772168654896) (lf 12953559197) (lf 12953559197)) (node (lf 123709823844560) (lf 891813891221798932) (lf 123709823844560) (lf 123709823844560)) (lf 3391859)) (node (node (lf 6375858207) (lf 954868679890862144) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 675614713043927048) (lf 15235342531) (lf 15235342531)) (node (lf 2023635) (lf 101165404782618) (lf 2023635) (lf 2023635)) (lf 125356539822091))) (node (node (node (lf 13221798021) (lf 10469687324) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 17047519358) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412361) (lf 8781532959386884407304) (lf 53331750412361) (lf 53331750412361)) (node (lf 3178773) (lf 882806693175001126) (lf 3178773) (lf 3178773))) (node (node (lf 1187857) (lf 12215222326) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 1103472078994309146) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832722075) (lf 891813890684928012) (lf 14832722075) (lf 14832722075)) (node (lf 3506497) (lf 972886383511928902) (lf 3506497) (lf 3506497))) (node (node (lf 14564139145) (lf 9150593966940080570422) (lf 14564139145) (lf 14564139145)) (node (lf 106115691405487) (lf 1103492972534120516) (lf 106115691405487) (lf 106115691405487)) (node (lf 13208400242012121219142) (lf 7969930269934786052116) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3441023)) (node (node (lf 2886000675) (lf 9372062987713613070400) (lf 2886000675) (lf 2886000675)) (node (lf 43435608825923) (lf 738665108095631368) (lf 43435608825923) (lf 43435608825923)) (node (lf 8523800631) (lf 882796790993436704) (lf 8523800631) (lf 8523800631)) (lf 126452897726536))) (node (node (node (lf 9740205152083120300038) (lf 116559775957032) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7449485359) (lf 1103489669972656136) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522516036) (lf 6051198665889813790732) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3326235) (lf 7969885243834116915238) (lf 3326235) (lf 3326235))) (node (node (lf 14027202705) (lf 123156845822024) (lf 14027202705) (lf 14027202705)) (node (lf 7010591510958326464662) (lf 134703462531104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 8781623033578455236620) (lf 1826911) (lf 1826911)) (node (lf 3391821) (lf 7969903271426765963326) (lf 3391821) (lf 3391821))) (node (node (lf 12550660251) (lf 954865381221662778) (lf 12550660251) (lf 12550660251)) (node (lf 9371810785588751548590) (lf 1103512765488545886) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1892581) (lf 936831191234117654) (lf 1892581) (lf 1892581)) (lf 1008892087498440732)) (node (node (lf 94569074278532) (lf 1867848) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453701) (lf 7453223270889304653832) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712130777) (lf 891817184522125344) (lf 16712130777) (lf 16712130777)) (lf 15033524320))))) (node (node (node (node (node (lf 286725) (lf 136354743771256) (lf 286725) (lf 286725)) (node (lf 125355869642884) (lf 17046683720) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166964745) (lf 828753600028393480) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007229) (lf 972885277557686304) (lf 2007229) (lf 2007229))) (node (node (lf 221195) (lf 864791188308672552) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 1103503963624030216) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530437) (lf 7010429357724455305228) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211553) (lf 8781623047872106397734) (lf 3211553) (lf 3211553))) (node (node (lf 3422724115) (lf 125358554054740) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 134706147213344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364418639) (lf 7969669061156398088212) (lf 69825364418639) (lf 69825364418639)) (node (lf 3342673) (lf 7674737355146901635140) (lf 3342673) (lf 3342673))) (node (node (lf 18143888236557) (lf 1116994970222919738) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 6051162634893771505672) (lf 1581121) (lf 1581121)) (node (lf 1957999) (lf 8191093041535610290198) (lf 1957999) (lf 1957999)) (lf 1116978478555529244))) (node (node (node (lf 1597575) (lf 125355869569052) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 9371981933915436531796) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436383245) (lf 7010555456314998652936) (lf 5436383245) (lf 5436383245)) (node (lf 3187075) (lf 7674638258362913259556) (lf 3187075) (lf 3187075))) (node (node (lf 774704907278172292) (lf 1144019866924613672) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1369129474381430800) (lf 134700106776596) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 52232641372183) (lf 7010456379322219577356) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244331) (lf 7674701315354766327856) (lf 3244331) (lf 3244331))) (node (node (lf 10537312403) (lf 1144040760733057126) (lf 10537312403) (lf 10537312403)) (node (lf 105015911211163) (lf 1103500667102363686) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457315920) (lf 828753600833699860) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440993)) (node (node (lf 990895282651824268) (lf 126456320278586) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4765294659) (lf 6124985639985762959368) (lf 4765294659) (lf 4765294659)) (node (lf 974931) (lf 8191210135125922136086) (lf 974931) (lf 974931)) (lf 136348770959400))) (node (node (node (lf 2483200005) (lf 1026926278626246684) (lf 2483200005) (lf 2483200005)) (node (lf 10994520702000933650442) (lf 15302656096) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027448519) (lf 7305766411889671651336) (lf 14027448519) (lf 14027448519)) (node (lf 3178765) (lf 7969930278730879074340) (lf 3178765) (lf 3178765))) (node (node (lf 1695889) (lf 1035951066443415592) (lf 1695889) (lf 1695889)) (node (lf 12550824099) (lf 1103475377260806166) (lf 12550824099) (lf 12550824099)) (node (lf 12691792317210438565960) (lf 7231871351402665394188) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3522871) (lf 882809992917844030) (lf 3522871) (lf 3522871))) (node (node (lf 100615985488019) (lf 12214403126) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823350956091) (lf 134703329247300) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007331) (lf 7305766418486741418004) (lf 15504007331) (lf 15504007331)) (lf 3424633)) (node (node (lf 14966579351) (lf 1144019866924793920) (lf 14966579351) (lf 14966579351)) (node (lf 4899512387) (lf 7231799291609604079624) (lf 4899512387) (lf 4899512387)) (node (lf 1108019663920054450) (lf 972862187813208090) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 125356808290315))) (node (node (node (lf 319495) (lf 123155772080156) (lf 319495) (lf 319495)) (node (lf 103915728511117) (lf 1103458883646619656) (lf 103915728511117) (lf 103915728511117)) (node (lf 123159329751184) (lf 7674755336560062316552) (lf 123159329751184) (lf 123159329751184)) (node (lf 3162391) (lf 999900283486847014) (lf 3162391) (lf 3162391))) (node (node (lf 2214731785) (lf 125356809224250) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091751) (lf 1103489671180615706) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060556353738) (lf 7674701295563557027852) (lf 122060556353738) (lf 122060556353738)) (node (lf 3227975) (lf 999913478834339920) (lf 3227975) (lf 3227975))) (node (node (lf 118759605059720) (lf 126456051843126) (lf 118759605059720) (lf 118759605059720)) (node (lf 140200686117047) (lf 1103496271203270726) (lf 140200686117047) (lf 140200686117047)) (node (lf 15504007335) (lf 7010456384819777716246) (lf 15504007335) (lf 15504007335)) (lf 100064618266635)) (node (node (lf 15235063971) (lf 1117009263874179144) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 855758700152094728) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712130791) (lf 101166881308704) (lf 16712130791) (lf 16712130791)) (lf 125358553751636)))) (node (node (node (node (lf 548875) (lf 16643981323) (lf 548875) (lf 548875)) (node (lf 56628003282983) (lf 1035944469373567060) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933703852041) (lf 7453232278088559411208) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438225983) (lf 972886377069330464) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269899) (lf 1144014369366392872) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 1103466580496564236) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 7674512144379207122956) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326241) (lf 972878685991010346) (lf 3326241) (lf 3326241))) (node (node (lf 10403094675) (lf 123156845822038) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 1103490771363348516) (lf 16711688377) (lf 16711688377)) (node (lf 17114603743) (lf 7305604288900155785236) (lf 17114603743) (lf 17114603743)) (node (lf 3490133) (lf 7969903274725300846660) (lf 3490133) (lf 3490133))) (node (node (lf 1279039888305635340) (lf 9371900854828492554298) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1441187619047604256) (lf 828739306377019400) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1648386740299874350) (lf 7969741119849947774998) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 100059182333963))) (node (node (node (lf 1335443) (lf 7822239228152575868956) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652230) (lf 125359358738518) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695823) (lf 7674638242969750470664) (lf 1695823) (lf 1695823)) (node (lf 3285391) (lf 891813892295540772) (lf 3285391) (lf 3285391))) (node (node (lf 647185) (lf 126450682888232) (lf 647185) (lf 647185)) (node (lf 106114751766673) (lf 134702523645972) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511405016791359471638) (lf 7674539165976971395084) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178801) (lf 7453367408067613327408) (lf 3178801) (lf 3178801))) (node (node (lf 14295408773) (lf 837769591081353270) (lf 14295408773) (lf 14295408773)) (node (lf 855787295844155546) (lf 134702523826218) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025212113) (lf 7969741118750436147220) (lf 123710025212113) (lf 123710025212113)) (lf 3162479)) (node (node (lf 4228128799) (lf 139650460008506) (lf 4228128799) (lf 4228128799)) (node (lf 6644359235) (lf 7231790284410349322248) (lf 6644359235) (lf 6644359235)) (node (lf 679987) (lf 7969876227838769135638) (lf 679987) (lf 679987)) (lf 123156846141536))) (node (node (node (lf 11074084997) (lf 1008892084880998428) (lf 11074084997) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 9150621011627589025888) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972619) (lf 8191210127429340741640) (lf 14966972619) (lf 14966972619)) (node (lf 3293453) (lf 7010528451209908797478) (lf 3293453) (lf 3293453))) (node (node (lf 1302663) (lf 1867816) (lf 1302663) (lf 1302663)) (node (lf 20669939732) (lf 1103489670912180246) (lf 20669939732) (lf 20669939732)) (node (lf 16711950553) (lf 7453250294686092181516) (lf 16711950553) (lf 16711950553)) (node (lf 3162431) (lf 891820490707484740) (lf 3162431) (lf 3162431))) (node (node (lf 14563860629) (lf 116560447045686) (lf 14563860629) (lf 14563860629)) (node (lf 69823350956063) (lf 134704671424600) (lf 69823350956063) (lf 69823350956063)) (node (lf 125909316706469) (lf 7969876226739257507860) (lf 125909316706469) (lf 125909316706469)) (lf 3539321)) (node (node (lf 53330676293661) (lf 1035953271506518080) (lf 53330676293661) (lf 53330676293661)) (node (lf 125358554259650) (lf 8191029983444245594120) (lf 125358554259650) (lf 125358554259650)) (node (lf 2023543) (lf 972878684917268506) (lf 2023543) (lf 2023543)) (lf 105562176667712))) (node (node (node (lf 1368199) (lf 1144039660147687452) (lf 1368199) (lf 1368199)) (node (lf 846773498580123788) (lf 134699301470216) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1745107) (lf 8191291192222633558024) (lf 1745107) (lf 1745107)) (node (lf 3293463) (lf 7969849215037097885734) (lf 3293463) (lf 3293463))) (node (node (lf 5436088337) (lf 105564659695680) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669479) (lf 134701180551200) (lf 135802102669479) (lf 135802102669479)) (node (lf 122059885199514) (lf 7969876222341210996748) (lf 122059885199514) (lf 122059885199514)) (node (lf 3408201) (lf 1071978769453793374) (lf 3408201) (lf 3408201))) (node (node (lf 32437539397651) (lf 139650191573046) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911309471) (lf 1103496271471706186) (lf 105015911309471) (lf 105015911309471)) (node (lf 16577781959) (lf 8191048005539336503318) (lf 16577781959) (lf 16577781959)) (lf 123154362793995)) (node (node (lf 12013887651) (lf 126450683002952) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 936823494652723208) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16577781943) (lf 972874282441244704) (lf 16577781943) (lf 16577781943)) (lf 126452897726550)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85767678656540) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 1026943874570649684) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 6494019600652427411464) (lf 1663051) (lf 1663051)) (node (lf 140204310388927) (lf 1071975465952673824) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 9887580933094851559428) (lf 1008908577555300392) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16040452267) (lf 134702523580428) (lf 16040452267) (lf 16040452267)) (node (lf 9002984002601856041108) (lf 675616912067182604) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211559) (lf 8781541985277836836906) (lf 3211559) (lf 3211559))) (node (node (lf 12013723795) (lf 139649520484438) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629418) (lf 1103503965503078436) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 17114587343) (lf 855765297221861396) (lf 17114587343) (lf 17114587343)) (node (lf 3490135) (lf 8781623064364780814404) (lf 3490135) (lf 3490135))) (node (node (lf 103914386186381) (lf 1116994970223034426) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691389105) (lf 7453115184498247565320) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114718383) (lf 7969786155846221561878) (lf 17114718383) (lf 17114718383)) (lf 116557292929064))) (node (node (node (lf 1089541) (lf 8486322014807327686684) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 126459138850902) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 882806691161735176) (lf 7449747535) (lf 7449747535)) (node (lf 3547567) (lf 7231979450987862016036) (lf 3547567) (lf 3547567))) (node (node (lf 385055) (lf 1035944469373550632) (lf 385055) (lf 385055)) (node (lf 864788446912544912) (lf 1103492969312894996) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882133) (lf 882782497342226444) (lf 66526426882133) (lf 66526426882133)) (node (lf 3375413) (lf 7674737344151785357360) (lf 3375413) (lf 3375413))) (node (node (lf 47832447049751) (lf 102266795671606) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107373) (lf 1103512761998884906) (lf 12685107373) (lf 12685107373)) (node (lf 123709958095064) (lf 7969786154746709934100) (lf 123709958095064) (lf 123709958095064)) (lf 3342703)) (node (node (lf 6375596059) (lf 1008911876090298432) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 8191020976244990836744) (lf 15235326147) (lf 15235326147)) (node (lf 2007251) (lf 8191246163922941165590) (lf 2007251) (lf 2007251)) (lf 100064618528822))) (node (node (node (lf 13221601413) (lf 116558702215196) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 15436906598) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 7674728314962298044424) (lf 16040845519) (lf 16040845519)) (node (lf 3260687) (lf 7674638259462424887334) (lf 3260687) (lf 3260687))) (node (node (lf 1695903) (lf 16643981352) (lf 1695903) (lf 1695903)) (node (lf 30239992635415) (lf 1103503964563554326) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967087259) (lf 7674638245168773726220) (lf 14967087259) (lf 14967087259)) (node (lf 3375425) (lf 999906881764573252) (lf 3375425) (lf 3375425))) (node (node (lf 12416360585) (lf 1116992771199778870) (lf 12416360585) (lf 12416360585)) (node (lf 96114251527134608588390430) (lf 1103500668712976446) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029808365639) (lf 8191246162823429537812) (lf 61029808365639) (lf 61029808365639)) (lf 3359103)) (node (node (lf 1335331) (lf 9371981922920320254016) (lf 1335331) (lf 1335331)) (node (lf 1026937276495052932) (lf 7305604282303086018568) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121147447) (lf 936838887815544864) (lf 8121147447) (lf 8121147447)) (lf 9060401224))) (node (node (node (lf 9740061023700435124228) (lf 139648446742556) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288719403) (lf 1103478674856214536) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 5534689831825006821388) (lf 1728659) (lf 1728659)) (node (lf 3244315) (lf 7969876236634862157862) (lf 3244315) (lf 3244315))) (node (node (lf 14026940557) (lf 12886310976) (lf 14026940557) (lf 14026940557)) (node (lf 105015642742935) (lf 16443179040) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305045) (lf 8191291194421656813580) (lf 15101305045) (lf 15101305045)) (node (lf 3195211) (lf 8781532989073698357310) (lf 3195211) (lf 3195211))) (node (node (lf 10671595675) (lf 8486367067296275890234) (lf 10671595675) (lf 10671595675)) (node (lf 140200551833775) (lf 1103503968455868496) (lf 140200551833775) (lf 140200551833775)) (node (lf 135805726941383) (lf 855766396733489174) (lf 135805726941383) (lf 135805726941383)) (lf 837755296490422283)) (node (node (lf 1315073083908046852) (lf 125359358738504) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 126457193447558) (lf 828752500516749320) (lf 126457193447558) (lf 126457193447558)) (node (lf 25233924214) (lf 114361557975072) (lf 25233924214) (lf 25233924214)) (lf 125359359058016)))) (node (node (node (node (lf 1335429) (lf 1144000075715117084) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 15302557780) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436432397) (lf 7305676339897124077576) (lf 5436432397) (lf 5436432397)) (node (lf 140204243271870) (lf 7969741127546529169444) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6346382602072256233604) (lf 105558888153128) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 1103496267310956556) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 7453160222693544607756) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326247) (lf 936849889374634032) (lf 3326247) (lf 3326247))) (node (node (lf 7748434236364146507923) (lf 1867948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559963) (lf 1103489671985922086) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690018385) (lf 972858889278324756) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277151) (lf 8781623067663315697738) (lf 3277151) (lf 3277151))) (node (node (lf 846763051944411276) (lf 9150593969139103825978) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115624304816) (lf 5534689829625983565832) (lf 106115624304816) (lf 106115624304816)) (node (lf 16040730801) (lf 891813891356016662) (lf 16040730801) (lf 16040730801)) (lf 15301926952))) (node (node (node (lf 4630585349) (lf 837755298369716252) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 15435874390) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 972878683709308936) (lf 6375989319) (lf 6375989319)) (node (lf 3227913) (lf 7674728330355460833316) (lf 3227913) (lf 3227913))) (node (node (lf 1187979) (lf 15301525544) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 1103466581167652886) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332425) (lf 7305649320498383061004) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522869) (lf 7969930285327948841008) (lf 3522869) (lf 3522869))) (node (node (lf 84023517546408279781031942) (lf 8486367065097252634678) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12684992669) (lf 1103500667773452336) (lf 12684992669) (lf 12684992669)) (node (lf 1859683) (lf 936849887495585812) (lf 1859683) (lf 1859683)) (lf 3506547)) (node (node (lf 10671579287) (lf 116561118134336) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 6051207670890045292552) (lf 14161633475) (lf 14161633475)) (node (lf 2023603) (lf 855768595756744730) (lf 2023603) (lf 2023603)) (lf 1035927978913873974))) (node (node (node (lf 7231862348606289805445) (lf 1116978477548617756) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 136354877866086) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223433) (lf 7453376393276635529224) (lf 6510223433) (lf 6510223433)) (node (lf 3195157) (lf 891813892429758502) (lf 3195157) (lf 3195157))) (node (node (lf 1140957193) (lf 102266124697658) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 1103473178505953306) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967005387) (lf 909828289194442764) (lf 14967005387) (lf 14967005387)) (node (lf 3522881) (lf 999907981276201030) (lf 3522881) (lf 3522881))) (node (node (lf 101165137297544) (lf 9371954895824997842998) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115691405471) (lf 1103496271069052996) (lf 106115691405471) (lf 106115691405471)) (node (lf 13208400238163494748198) (lf 8191327227616722354196) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3506559)) (node (node (lf 6644097059) (lf 116554004594760) (lf 6644097059) (lf 6644097059)) (node (lf 47833655337027) (lf 747672307484590088) (lf 47833655337027) (lf 47833655337027)) (node (lf 7986798679) (lf 891803990382395424) (lf 7986798679) (lf 7986798679)) (lf 1105992))) (node (node (node (lf 9731907717) (lf 11543429160) (lf 9731907717) (lf 9731907717)) (node (lf 3154468903) (lf 1103490769484300296) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522515988) (lf 6124985642184786214924) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3391773) (lf 8191246172719034187814) (lf 3391773) (lf 3391773))) (node (node (lf 936845489248239752) (lf 1409096) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9076653869361651925158) (lf 134703730999328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690001999) (lf 6051207677487115059220) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178833) (lf 7969930293024530235454) (lf 3178833) (lf 3178833))) (node (node (lf 12550627475) (lf 102260353335354) (lf 12550627475) (lf 12550627475)) (node (lf 9371810785588751548574) (lf 5460866824533992112136) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16711999717) (lf 972859988789952534) (lf 16711999717) (lf 16711999717)) (lf 125354794778635)) (node (node (lf 125355869642914) (lf 136354743648328) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166964805) (lf 7674584199774221926408) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712130745) (lf 936853181466918944) (lf 16712130745) (lf 16712130745)) (lf 1117015861950873696))))) (node (node (node (node (node (lf 548869) (lf 139653278580747) (lf 548869) (lf 548869)) (node (lf 30239321546787) (lf 1144050653250650184) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933703852101) (lf 7010510420318724866056) (lf 48933703852101) (lf 48933703852101)) (node (lf 1810621) (lf 999906875724562464) (lf 1810621) (lf 1810621))) (node (node (lf 352267) (lf 125356539822120) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 1103512759717183496) (lf 7449600047) (lf 7449600047)) (node (lf 121510330785989) (lf 7231790286609372577804) (lf 121510330785989) (lf 121510330785989)) (node (lf 3244321) (lf 828759099868315690) (lf 3244321) (lf 3244321))) (node (node (lf 5570207763) (lf 14228488276) (lf 5570207763) (lf 5570207763)) (node (lf 12953526455) (lf 1103478676735262756) (lf 12953526455) (lf 12953526455)) (node (lf 12913153249393488019486) (lf 828747003763834900) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3375445) (lf 7969885260326791331908) (lf 3375445) (lf 3375445))) (node (node (lf 15944730714125) (lf 1144016568389795898) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 6124949611188743929864) (lf 35738356162593) (lf 35738356162593)) (node (lf 69826438291535) (lf 828753600967917590) (lf 69826438291535) (lf 69826438291535)) (lf 11543830568))) (node (node (node (lf 1204363) (lf 11544002588) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 136353669906516) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 663565) (lf 7231916385199915925512) (lf 663565) (lf 663565)) (node (lf 3195139) (lf 7969786163542802956324) (lf 3195139) (lf 3195139))) (node (node (lf 139275) (lf 116553870278696) (lf 139275) (lf 139275)) (node (lf 11215908654132681310224) (lf 1103472078591655956) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 65426780905495) (lf 7231817308207136849932) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260715) (lf 7969849220534656024624) (lf 3260715) (lf 3260715))) (node (node (lf 14295408787) (lf 16644407416) (lf 14295408787) (lf 14295408787)) (node (lf 102816351084699) (lf 1103503965637296166) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401457315872) (lf 7231871355800711905300) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3490145)) (node (node (lf 1302559) (lf 9150620990736868098106) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 6493920521460625080328) (lf 5033730115) (lf 5033730115)) (node (lf 974899) (lf 7305793441184017317910) (lf 974899) (lf 974899)) (lf 139647037456424))) (node (node (node (lf 4630683653) (lf 8486367050803601473564) (lf 4630683653) (lf 4630683653)) (node (lf 96218878664867) (lf 1117018066946818144) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966989007) (lf 7453340364479616499720) (lf 14966989007) (lf 14966989007)) (node (lf 3195149) (lf 8191327236412815376420) (lf 3195149) (lf 3195149))) (node (node (lf 1302667) (lf 15033172008) (lf 1302667) (lf 1302667)) (node (lf 12550824083) (lf 1103478675795738646) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987498056) (lf 7305658327697637818380) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3359035) (lf 891817192172601406) (lf 3359035) (lf 3359035))) (node (node (lf 819742003734659206) (lf 1116992771199664182) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356211743) (lf 134703463465030) (lf 35738356211743) (lf 35738356211743)) (node (lf 1035953273856082082) (lf 7305793440084505690132) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3449251)) (node (node (lf 14966841503) (lf 123158187999296) (lf 14966841503) (lf 14966841503)) (node (lf 5704851525) (lf 7305586267904576503816) (lf 5704851525) (lf 5704851525)) (node (lf 2040053) (lf 828753601236353050) (lf 2040053) (lf 2040053)) (lf 12482723851))) (node (node (node (lf 581639) (lf 9150593952646429409308) (lf 581639) (lf 581639)) (node (lf 103915460010125) (lf 1103463281693196296) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 7969903241739952013320) (lf 1728595) (lf 1728595)) (node (lf 3211543) (lf 1071957877524906022) (lf 3211543) (lf 3211543))) (node (node (lf 3288473609) (lf 12483657786) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091735) (lf 1103492969715548186) (lf 105015777091735) (lf 105015777091735)) (node (lf 122060556353690) (lf 7969849200743446724620) (lf 122060556353690) (lf 122060556353690)) (node (lf 3260743) (lf 1071971072872398928) (lf 3260743) (lf 3260743))) (node (node (lf 118759605043336) (lf 9150620988537844842550) (lf 118759605043336) (lf 118759605043336)) (node (lf 140200686117039) (lf 1103500669249847366) (lf 140200686117039) (lf 140200686117039)) (node (lf 16577847527) (lf 7305604289999667413014) (lf 16577847527) (lf 16577847527)) (lf 105562176487435)) (node (node (lf 11476983971) (lf 1144030862041055304) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 882780298318970888) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712130743) (lf 882802288551657504) (lf 16712130743) (lf 16712130743)) (lf 125358553333771)))) (node (node (node (node (lf 286739) (lf 17046683659) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 14227783764) (lf 56628540153895) (lf 56628540153895)) (node (lf 12101460473106039095364) (lf 7674593206973476683784) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1720444884563640382) (lf 972888576092618784) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1400971) (lf 864793387331960872) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 134699569905676) (lf 16040468655) (lf 16040468655)) (node (lf 121510330671253) (lf 7969660049559096819724) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195173) (lf 7969849217236121141290) (lf 3195173) (lf 3195173))) (node (node (lf 12013707411) (lf 15302230102) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 1103492970386636836) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321375) (lf 7674539170375017906196) (lf 15101321375) (lf 15101321375)) (node (lf 3539285) (lf 7969930296323065118788) (lf 3539285) (lf 3539285))) (node (node (lf 1279038238836817932) (lf 1008908577555529786) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926222913568) (lf 7010393326728413020168) (lf 175926222913568) (lf 175926222913568)) (node (lf 13503584176538181550126) (lf 8191102048734865047574) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 102263909990440))) (node (node (node (lf 1597587) (lf 819740899860201500) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 15033172054) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465227) (lf 7969786148149640167432) (lf 5436465227) (lf 5436465227)) (node (lf 3318163) (lf 936849888569327652) (lf 3318163) (lf 3318163))) (node (node (lf 253963) (lf 589864) (lf 253963) (lf 253963)) (node (lf 12953460909) (lf 1103486372243030036) (lf 12953460909) (lf 12953460909)) (node (lf 1777753) (lf 7969687071156861091852) (lf 1777753) (lf 1777753)) (node (lf 3211569) (lf 7674728336952530599984) (lf 3211569) (lf 3211569))) (node (node (lf 117108525670533) (lf 8264979114614571089974) (lf 117108525670533) (lf 117108525670533)) (node (lf 846779546229620890) (lf 1103490771766001706) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025179345) (lf 7231916391796985692180) (lf 123710025179345) (lf 123710025179345)) (lf 3244399)) (node (node (lf 6375612447) (lf 9372062984415078187066) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 7305577260705321746440) (lf 13356277955) (lf 13356277955)) (node (lf 1666396739890462770) (lf 8191237156723686408214) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 15302230027))) (node (node (node (lf 13221568645) (lf 1035913683047874588) (lf 13221568645) (lf 13221568645)) (node (lf 783720904639398026) (lf 136354475212896) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 8781505937789120135176) (lf 16040714443) (lf 16040714443)) (node (lf 3162383) (lf 828759099599880230) (lf 3162383) (lf 3162383))) (node (node (lf 1433735) (lf 136354743648296) (lf 1433735) (lf 1433735)) (node (lf 169328146415636) (lf 1103490770423824406) (lf 169328146415636) (lf 169328146415636)) (node (lf 136354476007636) (lf 828759097855049740) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244351) (lf 909834889216999492) (lf 3244351) (lf 3244351))) (node (node (lf 12416376969) (lf 9150539923744552026166) (lf 12416376969) (lf 12416376969)) (node (lf 34638576148527) (lf 134706147819630) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369543845) (lf 8191237155624174780436) (lf 15369543845) (lf 15369543845)) (lf 3187075)) (node (node (lf 10625612834976808796176) (lf 15302393920) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 116561454579844) (lf 8781325793804024987656) (lf 116561454579844) (lf 116561454579844)) (node (lf 8523817079) (lf 7969876230037792391194) (lf 8523817079) (lf 8523817079)) (lf 12885426187))) (node (node (node (lf 1630343) (lf 126454307012636) (lf 1630343) (lf 1630343)) (node (lf 846771849111306380) (lf 1103472077786349576) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916739) (lf 8781587002582412951560) (lf 14295916739) (lf 14295916739)) (node (lf 3326231) (lf 8191210143922015158310) (lf 3326231) (lf 3326231))) (node (node (lf 5436219409) (lf 1008911881190768704) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669463) (lf 134701314785312) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843421) (lf 7674737324360576057356) (lf 1843421) (lf 1843421)) (node (lf 3424585) (lf 7305793463174249873470) (lf 3424585) (lf 3424585))) (node (node (lf 85231410240267290920763402) (lf 9372062982216054931510) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551866551) (lf 1103503968053215306) (lf 140200551866551) (lf 140200551866551)) (node (lf 16577781927) (lf 738672804677025814) (lf 16577781927) (lf 16577781927)) (lf 126452897726475)) (node (node (lf 15235113123) (lf 704584) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 972852292208558088) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1144050661371723958) (lf 104465953177632) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 1138774)))) (node (node (node (node (lf 1106053) (lf 125354794876956) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 123159530176596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1486230763019452426) (lf 828755799051681800) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 140204310257855) (lf 828753601907441700) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 86321394720901) (lf 1116994970222805032) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819226791) (lf 1103489670241091596) (lf 12819226791) (lf 12819226791)) (node (lf 9003002017000365523092) (lf 828744804203675660) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227943) (lf 855785096081817648) (lf 3227943) (lf 3227943))) (node (node (lf 14161207443) (lf 125359359361120) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629402) (lf 1103475378334548006) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 17114587295) (lf 882786895388737556) (lf 17114587295) (lf 17114587295)) (node (lf 3178841) (lf 7969930297422576746566) (lf 3178841) (lf 3178841))) (node (node (lf 121506572230797) (lf 1026943872825819194) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557171377) (lf 7674476113383164837896) (lf 106115557171377) (lf 106115557171377)) (node (lf 1144045712428351662) (lf 8191147084731138834454) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 9060401192))) (node (node (node (lf 872488965) (lf 100066027552796) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 1867862) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302214727) (lf 891813890416492552) (lf 5302214727) (lf 5302214727)) (node (lf 3383707) (lf 7305766427282834440228) (lf 3383707) (lf 3383707))) (node (node (lf 647199) (lf 14227767336) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 1103496267847827476) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 891789696731185164) (lf 53332287348809) (lf 53332287348809)) (node (lf 3391797) (lf 7969885249331675054128) (lf 3391797) (lf 3391797))) (node (node (lf 10256632915856606773254) (lf 9150422830154240180278) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12685107357) (lf 134702523875376) (lf 12685107357) (lf 12685107357)) (node (lf 123709958095056) (lf 855785094202769428) (lf 123709958095056) (lf 123709958095056)) (lf 3482023)) (node (node (lf 4228112407) (lf 12885491776) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 8781316786604770230280) (lf 13624729795) (lf 13624729795)) (node (lf 2007219) (lf 7674755344256643710998) (lf 2007219) (lf 2007219)) (lf 1008906381149601846))) (node (node (node (lf 11074183301) (lf 125354795253788) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511147) (lf 1144040764491153510) (lf 103915728511147) (lf 103915728511147)) (node (lf 1712209) (lf 7969876220142187741192) (lf 1712209) (lf 1712209)) (node (lf 3293455) (lf 7969786164642314584102) (lf 3293455) (lf 3293455))) (node (node (lf 1695919) (lf 1144050653250650152) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 1103512760656707606) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832787659) (lf 855785093665898508) (lf 14832787659) (lf 14832787659)) (node (lf 3408193) (lf 1071964475802632260) (lf 3408193) (lf 3408193))) (node (node (lf 14563844233) (lf 1026943872557383734) (lf 14563844233) (lf 14563844233)) (node (lf 96114251522628260181950494) (lf 1103512763341062206) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 61029808365607) (lf 8781541973183208931348) (lf 61029808365607) (lf 61029808365607)) (lf 3383707)) (node (node (lf 2617548835) (lf 136352327729216) (lf 2617548835) (lf 2617548835)) (node (lf 125358554259588) (lf 7453178234893030866952) (lf 125358554259588) (lf 125358554259588)) (node (lf 8523800679) (lf 101166210138144) (lf 8523800679) (lf 8523800679)) (lf 123154362794056))) (node (node (node (lf 9740205138888510980100) (lf 9372062967922403770396) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 134702523547656) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 5682263784414951669772) (lf 1744981) (lf 1744981)) (node (lf 3277083) (lf 8191237165519779430438) (lf 3277083) (lf 3277083))) (node (node (lf 11879456905) (lf 116559775957064) (lf 11879456905) (lf 11879456905)) (node (lf 135802505322647) (lf 134702925594656) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101304989) (lf 8781587004781436207116) (lf 15101304989) (lf 15101304989)) (node (lf 3293515) (lf 7674737351848366751806) (lf 3293515) (lf 3293515))) (node (node (lf 10537361555) (lf 105565599039546) (lf 10537361555) (lf 10537361555)) (node (lf 140200551833759) (lf 1103512764549021776) (lf 140200551833759) (lf 140200551833759)) (node (lf 131407143297191) (lf 882787994900365334) (lf 131407143297191) (lf 131407143297191)) (lf 954848891969896476)) (node (node (lf 125905692565667) (lf 15033172040) (lf 125905692565667) (lf 125905692565667)) (node (lf 126457663250566) (lf 7231862342004387381256) (lf 126457663250566) (lf 126457663250566)) (node (lf 206716307161176) (lf 118759604551712) (lf 206716307161176) (lf 206716307161176)) (lf 1035951068658057312)))) (node (node (node (node (lf 1597573) (lf 94568469561372) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1117018066141511764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5033730061) (lf 7453250292487068925960) (lf 5033730061) (lf 5033730061)) (node (lf 140204243140798) (lf 828755800930730020) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 702640716170477700) (lf 125357210992680) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416622121) (lf 1103500665357533196) (lf 35737416622121) (lf 35737416622121)) (node (lf 48934106488855) (lf 7674521151578461880332) (lf 48934106488855) (lf 48934106488855)) (node (lf 3457321) (lf 972878686393663536) (lf 3457321) (lf 3457321))) (node (node (lf 1220629) (lf 136354744074360) (lf 1220629) (lf 1220629)) (node (lf 103916399583387) (lf 1103490771497566246) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690018337) (lf 7305649324896429572116) (lf 53332690018337) (lf 53332690018337)) (node (lf 3318163) (lf 8191327260602071187536) (lf 3318163) (lf 3318163))) (node (node (lf 990878240020267148) (lf 9371954898024021098554) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115624272048) (lf 5682263782215928414216) (lf 106115624272048) (lf 106115624272048)) (node (lf 1712305) (lf 936849887629803542) (lf 1712305) (lf 1712305)) (lf 126452897726504))) (node (node (node (lf 1409392645) (lf 1026922980091314204) (lf 1409392645) (lf 1409392645)) (node (lf 10994520702000933650442) (lf 1144040757645852758) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731143) (lf 999900281473581064) (lf 7449731143) (lf 7449731143)) (node (lf 3260681) (lf 7969876235535350530084) (lf 3260681) (lf 3260681))) (node (node (lf 1187975) (lf 126450683002920) (lf 1187975) (lf 1187975)) (node (lf 12550856883) (lf 134700240994326) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769429) (lf 7674584201973245181964) (lf 66526963769429) (lf 66526963769429)) (node (lf 3359031) (lf 8191291214212866113584) (lf 3359031) (lf 3359031))) (node (node (lf 10671546515) (lf 105565330604086) (lf 10671546515) (lf 10671546515)) (node (lf 864795044787617948) (lf 1103503966308384816) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15369789635) (lf 972878684514615316) (lf 15369789635) (lf 15369789635)) (lf 3252619)) (node (node (lf 12819095707) (lf 1008911876090413120) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 6124994647185017716744) (lf 15235375299) (lf 15235375299)) (node (lf 1859795) (lf 882790193923620890) (lf 1859795) (lf 1859795)) (lf 1116992772475125814))) (node (node (node (lf 1105927) (lf 1144000075715493916) (lf 1105927) (lf 1105927)) (node (lf 103915460059277) (lf 139653412798566) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396644407632502259728) (lf 7674737322161552801800) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3227925) (lf 909828290939273254) (lf 3227925) (lf 3227925))) (node (node (lf 2214731789) (lf 954865387127341114) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091763) (lf 1103475377529241626) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967005339) (lf 936849886958714892) (lf 14967005339) (lf 14967005339)) (node (lf 3547567) (lf 1071965575314260038) (lf 3547567) (lf 3547567))) (node (node (lf 118757323341960) (lf 1035953270835429430) (lf 118757323341960) (lf 118757323341960)) (node (lf 140200686117051) (lf 1103500669115629636) (lf 140200686117051) (lf 140200686117051)) (node (lf 13208400242012120989734) (lf 8781623037976501747732) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3539327)) (node (node (lf 11208532131) (lf 1008922871206674504) (lf 11208532131) (lf 11208532131)) (node (lf 56629748359235) (lf 765686706262507528) (lf 56629748359235) (lf 56629748359235)) (node (lf 7986798647) (lf 936839987327189024) (lf 7986798647) (lf 7986798647)) (lf 1138760))) (node (node (node (lf 79174032212100) (lf 15302230056) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243499) (lf 1103492968507588616) (lf 4228243499) (lf 4228243499)) (node (lf 12544182333624451366932) (lf 6272559594774731063308) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3440925) (lf 7969930279830390702118) (lf 3440925) (lf 3440925))) (node (node (lf 1204243) (lf 136350985551944) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 134704133701664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701911) (lf 7231799298206673846292) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244369) (lf 8191327250706466537534) (lf 3244369) (lf 3244369))) (node (node (lf 6862900449933387776138) (lf 1008908577555415098) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9371810785588751483038) (lf 5534653800828964536328) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 2040039) (lf 999881586956828694) (lf 2040039) (lf 2040039)) (lf 1035913685262712860)) (node (node (lf 1026915284114751620) (lf 1117019159478976584) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 7969732104954111623176) (lf 40136939708425) (lf 40136939708425)) (node (lf 16711884985) (lf 972881979022753824) (lf 16711884985) (lf 16711884985)) (lf 126459139121254))))))
set_option maxRecDepth 524288 in
private def p33620 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41fa849c03107a942460ef8200a11f050408e4f35811e3cd2846c2950b2d195622385a08177195405d508b829e0c1281ec06520794226011801d00fd421e07d844501b1421607d9083888e0362330c7310cc142061c381cea0ff15ac114507d85ae18b283dc6e10c7118be03080890c5e417283cc6730dc5416e036905aa0ef0ea420b4fdb9fb602ea7dcc27d1f7141d607d9070a0e71b8c37ac7510de941c6047828901b1193e03080bb0c9e1d3c31c8079000a413a837c2b101b13f8e05d8fe3027141b617a8382a0d701b414580d8a0b3018482c4843870e210a834c2d70d35419e16b8ff6a0cb15642c746578176195c831c71f0e66163a830cff90d49417621780610752417282fc06120bb100c1f546538176194c7fc8078a0b715c41fb5059800e01da32cc6590175415e0308138a0ab15ec1004f438a423d0a829c64f017541462bd81fca09f094410c473b8ea61cec2d74883868a220a826c51b08bd412e1d7848d079d41260308233007601d2823c2af073941167fc86b0a087146c232504181ca08d413b869aa07f0e1c1534fc58a42117a34dc0611fd61c7c34d8217001e00147e24feb80c219043368fea9fb73f6c10e4fc781763f1c0e9503d821206c4043831305ae05bc81586690ce93f2e00a80bb1f96189a354c71f0d513f360478fcca077078413646eb8da61baa81cc6d10e3e19e281bc05304ba07840fd46518ca202ea7a1c0bb08be3d0c32750358e8a0e3a819cffb039d40c6157826c9fab077c7ea502f80c2037404a8077205b3fe4324502b821204da11fc313047d3ebe0368faea053021c11f46b78ea61ada813c3450711409608f84af02bd1b263a986c8a047018407281ab039e04dc810c6690d0d407e39886a687e301bc22283af07e14076354871f0c99406e079826305693fbe04580f304c63fba3a2c7450db1406614582268d3f1cdc34f50138576404c16650179f4a0b3280ac30d0735404e35e86df0e9a403a7d7c28b1f5d40467b78526a01f173c2fa500d9eda08c416547458e8e1d12805c65701754026183839a8e131d4c384500785760b32802c5d909fe1842801c2bb059540060df83828eab1d5c3aa8fa68cbb19743a8863a9fff112406c463181e218c2363c2bb0d8d1a8e12080bb1f961a8a350c74f0d413ff60ed8559043d1a5e39f86969ff71a1c7fcc73f0c793fd603282351fe93fde03180bb1fc604f2363c2cb0d8e0c5a7d2cfa50be9028604580a09feb00e403a46b78d6e0b2a323c7510c8d3ed67da82a29fdf014c04e4fe18ea21a8a7edcfe10d2d1a4e0328fee8c63022c024809c8c5f1bac05d86310cb11896349869b0c4a18bc31c86e91fb53fce32980ba9fb73f6c03c46e58e7e1b927f8c69b0e3e1ba27f7c1db04313fb61d484a507dd3fae03a8003026d3fa60268f449fcf024422180d89fcb3f8c05d462d8c5a02ea334c73f0cd13f8e3348fe18e7e194a316c62d0ca93f7e05d86571fbb0a94359c62f0d653f6e00383ea8ccb1d3c3324fd980c600ec0728fd780ea3ece05d8fb30c713f5614b806d05ca089a335c7310ced18b6316866b026d027e045809e9f833f043494fd3836204da7e8c74f0d253f3e18383a08ce71d443394fcd83c2094a370c74f0dc13f2e3a886509f931a0c0e84fc79f661a0a34cc66b0e621a627e2c13700ea3f0e3328fc18e9e18e27dfc6851f7b1d4432e4205811e08127ddc62f0d35094634d80bb0c5e195a102c29304a107f60fe801d04093ee60ed82169f6f0a847dac0bb0d5a3ece3a7864e9f6301b414b8faf83be089a2fbc5cf0bee183a7d6c06f075e0fd27d5c01f006207ea799c04f1e750df62e78f3286f70df4069837a9f1703541bf46c58b22187231ac6350d891b1e7c586c683d707a40f585c48bef17dc3aa4fa98ba217ca7d3c5cf0c213e167c286c69f4b1d0c7d1c7530d6d18ce31987450be518de3a286330db20e222fbc6370e8217da7d0c5dd07ca12a27cfc5e71f3b171c18586009f37071c1bf80d70a313e662f385c7061218027cbcf4f00653e5629384690e4a1c2c23e4f938bb6184236ac6d50d7f1d5c35f4f918e121d4c3914f8f839a0e2a35cc6b9071618cc36c4f8d8eaa3e2e3ab86b49f131174292467f8cfe1c2e3a3870a9f0f178c30e4f858eae1d02383c4a90e0e1c463ab87109f070cac19682c5049d3df67be85c49f031d1c35c4f7f85660aac06c4f7d805a00bc2a34f7b83de0a541274f79867618227bbc29304993dd6148824e9ee717cc7b8c5251edf1d143a387249edb176c1a482da9ed712cc7b4c46908f53d9e00d802f079d3d960f181e1065d3d8e195832f1ec3023c0f08293049d3d7e1af832a9ebb0a8c349874f0d593d6e19a832e8d9b1d3c3664f59867218227abc06f07e13d563738f538e6219aa1f9c3f31ea3158c2b685c48197032c06880329e9f078c0f285c49e9b01bc22583f09e97115406c4f498b8e178c3004f4780d203dc03f4f4580d201fa7a1c74f0df93d0629686089e7f111479ec06f075e0fca79dc06901f201fa79cc069088a0fca79bc44507e13cd614a82509e6717d430787411e631d5c3aa4f2f898617e2796c5d50bed11c6237847100653cae2d382ca9e530af41a183149e4f079c148822e937f12dc22e8f22936b26fc25c84bb136926fe4d984c3137d3c964e189c9096e26e2791c3e5081d) (ReplayFast.packedGroup 6 0x40341c451938242120a8c8c4f108da124a8c7c46d092d463615c834905b9462e27d8fa69f031b2c7c09006a31312d48c3d17f08f90c6604280870631460e2799182a30b1c2427f87230a49460e0bc84e6a3030adc166517f8e1a45f63a585f2a2f7173c2f951798a8214fc019517788da1392837c2a920dd45d619a8608a2e716542c9917181b2118c29b516f8b2a03628b6c4ef0a1a14da8b5c745071545a60958492831f04840c7516782b206828b2c2af0b410c6615d8318a2c70a548b0c1e1049d457e30b832aa2bb0214041818d839a06328adc44708c60362800c293064a40028acc0650dd21b947dd91579fe6002c10c5155811210ec394515380aa027a1abc31306ad454602b8200a29f0fac83d8078989f313c61282871861453603184a50e8e3d5409e514b807e018c06f91490e7219943225149831202528a3c279070e0d4a8a2c5c90401450e13c838720161b441a94c4f84f609e46275141807a0ffc1f5913fa0f601da89ed13b1d6e102c755513b87fe10147585139837a044c0bf50f1812a43c40e8513781ee44d60278f44a2670e1c898c1ad206544be0db82d7026d44b60bf811b09c944ae02a80a08aeb111c28c45738ae615d42e251298a8e1712893c2650c11449627c8608a24717ac30d43bb87760ee42e251219f82086288fc2d720561a6410b511d87660f3a88dc5930c353d967b28200a233075c8248fc1042d445e2198728a22b01ac0e180d8a2270e5c3045111881a01dc887c6430e0a117a7e4c6651f9144360e1828d072a0b9c1bc510b851e0ad2884c2811fe5441e15a910581ae1192881c017013d44060e38378a1ff014404f50f781e6014c87b50fd862606cc0b750fb867a09ba1aec35d01b143e614681c7210943de13180a09e97071c7a550f5874a0fa2879c10b028d3ffe0e1806b1ffd43c63238684a1df0bdc17885c4a1db11441fc4f4b85363d2a875c45107ed43a67fd81d0a1cf0ebc872c4511ead3ff67fc865f0cd23ff403b502f81d6062401f902e862b0aec18a50e385a60de2825c0592095438634181cf21bf0b2c7d186d70711437629181d0a1b715a41fc50d982723d4c00a50d7888a119286ac2670c11434e30c8596a1a30ebc7ab50cf85a60c3a866c3af079d432e01883d0a193171c30450c7809203c47a250c5894a04f2861c7291f91430623c8122a16b42d41bc50bf804607ea85ec31106f142ee029809ea1733d3c10150b78c561ad285ac29b0c3542ce22283f8a163012404f50af8c320a6c1c050998a9e0f4a2d7c7150b5d421e1c2830ea0ef014c82fc0f5013d415e08481a90c92191432586690ce21a2409b816f039e0b4c188838506f1414e04a86491ff201d2827c0f5014141061d783d2a05f025480e82409ffb048c2598138876b1b741c543b3876a0ecc2e24ff180ea3fb67e18fd29fb7060404f4fd985b61afc35a42fb85f616f41814fc59fe20faa792c065209d26d60328fda87e701bc1f9462f886e18ba312c0670c491d5e0d58fd8847f021c11f475388663f123a8c08920ed1d3e0338ffc8e8f10e47f6473f810640ba39ec9b51e491ce60d5909880ff01bc03f473780de421a39ac1ab20ad1cce0d590408e6310c482f472d80ae07ea03cc06100f101d6030807480ef018403b407b80c201ea0b7c08502dd085e03282168483021c1204171810a05c20b9c08502e50fae03383ea812b020c04a43e980ce0fa21f7c06707dd0fb603383ec8437019410d421f80ca087a10cc06504310876032821c827b018c09e413980c604e209dc063027504de0318136882f022420b4243810e090a389c7470e251bbe3a386ee8d871d1c36146fb8ea61bea33ec7530cf918a639f86288e331cfc38c465f8e7e197a394c74f20a5188e3a786228dbf1d3c39646dd8dbe1b7235ec6df0d791a0636f86808e4f1ca439347158e521c52386c7290e191bce39486f28e571cdc39546f18e6e1bc2315c7570c551b4e36987348e431b4c39047058da61c1238fc71f0e651a4638f86908e3b1cc438e471b8e621c6a344c7310d11189e3a886268d1f1d4434745af8e7a16ba315c7390b5d005631580148c5318a400a46278c4e0052311c623002940ce0728061206542b618981b304fe0d4a855c29306be094a7dcc0651f713f4e08480631fa540fe0d4903ea0b7111482d501980da40627bdc08f1ef53dd60478f749eef023c7bb4f3780de3cda052c08b0149089e03682268833024420c422f80da08ba115c06d045508a60368228845b01b41164253811e094a126c08f0499093e047824e8927172c249414780d6051a04ec08b0139028e04580a28aa317242a844998b96126224ac5cb092912462e58490892f172c24b46018b8e18020bfc08d02fd0fd603783f487ef01bc1fb4f4d876e3d327a3c04d1e8d42a607c8fe89e4f01b47934fff85363ffa853c53f078140ce8198074a07f0214081818302dd18f631e873f0d6240fa7fac0e71fe9067e19c8268833b067c303819ca14b09e4075903ea14708c415150a1836640ac81081cea05706cc03282d72055427e1c382a4a03f153c1e84245810a09121fcc06f07f119de33486ce848b05cc122901f0ced1b4638f86d0a13b181c1cc46f98da61be2338c74f0ce10946128821ea137020c0708041012942660808136a12f00bc1ea5095811a0704842507f80da)) (q (ReplayFast.packedGroup 6 0x166494e859f0f3a3c6475b529d80de01a4639855918c13c6600b8023040201bc073879d1c864124760d04505453afe066806f00d636e478b82d70ab23bf48578f208f6b01b40348c11002e008c2cf87b4979f005c011859f0b02080471347b78f6e083c3fb4bbd80de01ac0348bc7177a2f3c5e087db8ab21f36118879e8f6b30bc118927b17fd0c2618187cd00da3a0c78f83090f6a1f6c181806f0f9a3c6c1848eb98afe1e4c1f2879e8fb708d42cf8ec08f9b0c0c18487b5253601bc036806b0f9a363c6da840506161e4c3d9c7b30afe1f6a740c30d253539f63db87f7041e1e623e6c06f0612127c78c83030f6a1f343cc84b70f251f36036806f1cfa08d42cf8eb88f6b01bc035806918e22f3424f8c6286134a6c06780cd1d023afc184830d06160e0477687b486134a6c7408ebf0f9a0c243cb87b5041e15fc3f647cd80d63a043f9929b019e03343e6929d06160e043da83491b494a763e6929b1d023afc18587970f6a08d411982d721bf0b5486f4ebf8fe6033c066806d061a0c2c3e683810f6a0d247374e8180da178c30d8ebf0b323a0275fc7970bc64a7430d82350b36178c30d85991d7d4a762f1861b00d21664636529b860601a494a8c3f06064a54035806f1dd23b746d19299880a127c3ea52978fda1ed41078796a52b034406686010bc61462949c21f0d3204f2776c06b00d22f3416b8c4c860717fc18180d1019a01b428c8e6506064a4c06680d10a3217fc0378ee50b323b742ac8eeca52715fc2c087fea5230d247c9928f87124a3636e875ea51713cc0bc81a0a51313e41e7528784aa0ad2942c35f25070ccc1ce528189e6182293fd207200d49e611a82331c411f6e10787da8607178c26585ff060649e23cec79707ca1e4a181d27f0bc615fc2c0879d24fa48ac3ff8025002e0f4c10783030fb148ae0378069186e08cc71643038ab201bc036806b00d248ac1f2861906061ed293fc06f00da01a401280171cba3984602859f0b02393c1e98e5b24fa0ffc70b82370f2549f600b8023040149ee2c08200a4f3186c2cc8ee4a4ef034493ac0bf08c949ce25d8792a403181490052718c7e1b9c201905907d1451e0d69146a4df09dc79246258c4a0862936c5bf0b8607c2935c253049e0afc934c3350655499e27981a4a4cb0e941fe83e8a4c7075c930c2850431497e00f8025005600c42388494a4bb032c1fc525b88a60fe292cc57123d941b614b906ca1a7031406190d2a4af17ac30e525584f603847f95253810e0214610832517b1494603181b92015493e1df85c4a49b02fc05e83b100b200ca925c27d043d492608b8146a48f15640ed9244a487490c34e524584821aac921c6d30b154846908858aa48345ac2fc523f8326468291ec5c52477113c1df8418a35f0ccc8d75239804a005c1e84d2380d601a40af4cfd9a3e348c24f8cfca46f01b4114802901b1482619986088b4f16442f4861a8b4b16942d39208a46b13dc29b52338bd60d9430f50978036425a918c349071548be2649190a45b0154052522b9dae31041ff8edea453301472d83ff1cb9489e2658600a243448403c52258836396a362c5e90d89488e048808d09e613a2910d221193e106c64c5221883a107c6d5521f87523f2a90ec4cd0c01486e27d85850c41341e6898d07030a320a905c4ef241548663a18fa3200d485e81887b0a42b022c00c808f00520804137521385720b328fec33b23f9484638f900aa41f17cc906c7431f46400a905c091011a14342745205812202342789204a41311f416692078d7a1c3a902c46d09d5480e00c802903f540c681892028ac315842e252038672022c00c808f00523d64900d14504dd47ee13791f9803200a410050318c0e022c0479030996747e46e54ca59966329268ac5d5240132ce8fd8d15030e32ca652cca51b79480616e91ff8be618d43a651fd8116023427b81a2995b06240c18cac9a13181c1d04ca59a12062465251fb830606146424cbb830e32ea8fcccd7030a37ba8fbc29103ce08a28facfc3026d16a614591ec8b47168c2d484a8a3e707b40f785c4a3e31c8c29351ef810e09d480551ed83be08a28f5d04f067a027a839c43707520fbc8398416a3d301940eb8622a3cf04247f151e5811210e439451e381c203ac5c151e18a3e148c63651df81e6096405051dd837e0c940bf51db9a7a102469c51d988a60fda8ebc289049d4756144825503c209323aac7550e81474e8e480d9011a0cba8e8c3c70fb1473e20e841b190d44fe89f83e8a03b076c04a901d205105be0d8810902dd47361468378a3970a3415a502d9fea40b404a50c1808e43028e4c08f0526036232ec40b08f2197403b51c78202042463b465d8cba048a8e2c6270c753f8e0318fe2a0c3418481451c383b640a28e0c05b237f153c10051bd80b600ca2a1c5430bda17128ddc27503b209028dcc0d7018a46de8448228a36b06f40898146a337112c8cd4fe583563f9409d51b3837e0c9414983789eef0c947bb51b181e602828d7c359057e0ca28d6c3a121f214ea8d5c469096211f2385c4690e1546a6393875c8e1712c4802847d0e161d6a8d3c4f70a69469627a8608a34713d424851a1821a05fa8cfc67d0e4546762858418a3370edc1fc519988da12428cbc5c707af0cf430443cd879a007c1eb519580b60f5a806c2b90692) (ReplayFast.packedGroup 6 0x8543fe806f00da01ac0ac8793256a39746ce8df30fd6167c2e98e9b0be6353c39947ad867a1eb2960c1dd1aba45fe037806902b230da6aec06f00d235745da8c609abb2eac06880bf00de2ed4783840925812eae95082150ffa2eac0ee4d5580da008c8a892c70f312ed69508215176a1ff26a7c743176f3e8c9094bab97562ed625d87ea9757034405f8465004a005c1e7848d0f3a01bc034802318c2129e8a884a707591e76037806d1cf61e7473c43ad9c86103472041dda54201bc0368069004a005c0ee8d29175e0eb46a887b317560f442a784a71a3d2eae0ee806f075a35445d1c06f00d22ebc2068d5307561eca1d6c06900de07746aa806b09460eb23f8d1eb0c110eb695081dd00d201bc5d7806d1a52167c3f98d3083bb077495083ad24ee1fc23f9c2350f311fc61ff84031a961fc48818d208fe301b469584a784661e621d6c1dd07fe1014201806d075a129c6958d4b1ab6346c07284c9213234843b5c03b0ecb075c11990490c761a3c0fa44a780d601a4251c52f02bd0eb66ae8d4f0757009400b82d989920f3a16ac559050a3fcc37283ef00220eb41d58ff705b20b5423fc5f30c561d02128cbb308022ec20eec069174201a40368ba5176a01ac5ce8a67175201bc02f8025002e06ac0af84af03ba14ac29784cd09922ec43d9843107f603b41e990990a922e8c30481d709462edc2ac828508fe15e42f485ed17a22eac16b876504a1128e034806b02be14bc5d887b30992009400b83d301da0fec21884cd095e2e7425183e50af611fa251c58500d201b45d2806b173a017c3b587f125462eac1be86190fe511fe40587e90fda128c253917f08fd0776257806b00d22e740d5806d174a2ed453392a101a20334037805f042a1db43f585190ffa133c1f284a3094e0f8423684f10fee125c2f49277176203b42f98743256e17142bc82b70c321cec5d581dd05060b5c12852b78a921fd2950c0d1017e01a428d845d256e4a842328bb0a59f1b9c3728f531fe6002409c52a18a364a82962c46518d54a8606880bf256e119495046f38de61d2a950c45d042a01a496292a118d54b16034845d2587056461d52bd87c6086295bd2bd2586056495b52c388ba4b0c2028f7125894b3637a8694a5971ccc16a82cca5930a0c83452c5a58610141ff92bd08ba085403680232596202c96292cd259245462a79150a59b3c3c2cc8f14a59701b4011857b22a24b263d192c7a58e08cc11b8e7f0b3e395a963ce1d1c8a08d42cf8e26a58b101406880bf00da15642328e7ea5870854950845d042a01bc0368f171cf6167c75b823525754b062328f16a57f3e8c16852bd88ba034405f806f257a11946a852bd88ba0ffc20292771a964af495f927d1a414afe0368d2b0466085495d52bd80da34ac10a854f1a4208cc95dc7a31ee33dc42fc52b9804a005c2e585c907a62ac295bc45d01a202fc95b84651a794ade035806902ca0854267848d00de117493b92b59db24ace1ff8ed0a56308d474c5099804a005c84c52af83320272956c48d099d4aae0918477099d440e2a7927c9b8302fc8814ca9995237040c38cb6995306240c18ca8a553199409b52a78b921822952c26505694a8e16b82831fc94a8626184b70fe14a7e10a84ce9f4f0d147d3529b890a133a94cc33706fd4a5e0688025083148660d891e697a3033c0668bd09d730e44187430980da01a4608806b179617ac30985e90c2e4a741848c4a97a30e441c046b78d6e1d0a5c1d2190bf11f5e3db8ba116fa06145cf47b78f6e2e0c0c38bd08f6f06240c18b8086070a1413b8c410b36308a10ac303042a17fc3eb84cb00de01a401280170f6e3ae461b47b780d2009400b840307f61eda94ac5ff00de01a4012801709961fac2bf85810fee0f4c1f2928b8f2630da7c8cf91090545060098005229d3e7e19b928a9e3311a47d04ebf86720abc1d04eb9880610242c083d31d991f660d587288f7b01ac034815c8f6f3afc61a47b380de1ecc20184091a8d1ece0378069175e0fec5d6479388061024766430985ae1ef210ac7b3060601bc03487b7252a0c2c18487970f16160410a8eb918c1085607487970f321d8c037806d00d6017c00b802304021f643c9845b080636cc2bf81350f3e39ec8248639042a1ca23ecc06f1c86100c3c9430980de01b400b80230fae0c242018e7b0b0208cc1008e42861301b40348c110b0215fc18447d78b021f623dbc7b3060601bc0368069002e008c6388e831e36100c3c9823324f6391a3d9c7b71f3e1f5c181806f00d2009400b85810f661004206840707a2314275fc58107a53a061d291409c3701bc03680691816386670c82371ca51f5e181879d00de01b43eb85231bba01b403587d5093e35c23cec06f00da01a4200840d18150c0e94d830b06061edc3ce80d1017e1194037806d00d601a46078d8b253239e23ffc06d00d2303c70d82371ca91ee63dc87d709661faa3dcc4b1097a1f523dbc7990f2612dc3cb479d8f6615fc3db84b7252d0c263dc820f0ffd0c0e94d830b06120c0c740879c979f08c41198c2e8f6b1dc40e68e0c8f3b01b4034801700461604100879d182239fc70e859f0b3200ec72b8e85046e039c13d8ec100e91e7600b80230b0208042bf80690f3a2f3c11987b518d52f3e0348bff1c8a08d45e7479d80de1e2c3cf82151d7e))) (q (q (ReplayFast.packedGroup 6 0x2fc43ce83ad081a36c475a849d17350eb6037879d09f601ac0118f171d6e36cc2048433046a09dc7839151075a14cc70685210eda1d5a5f8c06d00d610142018e7f1b722f2c75e4bd181ce08d413b87291fc618e40018074979712945cdc2350f2d1f6e93b81dd0f2313ec29a472d8e5a167c128c06f04a21e446a9840d1aa11e4620284031ab50946037806904a22eba396c1dd09f601a40118b9b0b3e1f6c299872d0f220c243b5849b08021ed63f5851f17d91e46036806b0f2210142018db9258e12943cb4791872e033c05f806f0f3a0eb411982b50f2e1e443cc833d096e1ed23edc06f0fb62f2c20284031dc52f2e76d840d1db12e6e0378609256e4b142cf8b8708060ffc2028f0e970f2d943f6c40916b11dae035806917de31ac5e5868f8a4212943f5430989f601bc035806917d231848f08bc7093a1faa0eec1dd0612355434787ed08060ffc2028b870ed6167c29d4b879d663c4c2968f0e8ed70c246aa853b0612355434787ed170e10141ff80cf019a01b403585350ed638147698dad1cea44ec07281ab0e6608d413b906905a63bcc5e8839106f2186418e831b1e2a373c748843f0ab202143c3c1db1e491dae0ee8d550d1e1fb42028b8700da01ac011876b1afa36546c69151046a09dc6c1878700d610140368d8d03ae0394066805f066a48fc6b580850352412431c8fd1257a1ca23b5c1dd1aaa1a3c3f6840500da008c5cd8e571bda4544072876b1c4d2e6e0ee8d550d1e1fb420292a100da008c0738b9b1bc245440d58e1d007608dc03a863f0d1207440e98385070e39b45f88335063a4abc6e4818519952fc606780cd00da48fc1bc8dc905a63fc25cdcd550d1e1fb411a8277080a009400b83d10b3215ec2a7879f0ec60f8c2ac8e150eae39225c3c3ff080a182495b8b5e8fdb07741848d550d1e01bc5c38b9b081610343f68f04973701bc78b84090fda3c1a349c27d0d251cb6130872c970f1a3c6aa806f17360c240ee8b871c1a03940368e7b25422fc4783803d180201d411a859f22793006035806f1b6638340d580e500da39ec06780cd0c7e1a240e983850b3e3adc399838705a63be4286838097e33554035806f173636cc3478e0d00da39ec22b83c3081e1bb47d1859f25963ada5cdcd5500d601a45cd8164977b08cc88c4b9b8d1e102c18481dd1aaa2e1c296802317362ef48a89239173216043d192730f2d2ef6296806f00da01ac7008da71ce22d6439982d70c120b4c777850d17a12e6e2cc859f00de01b40358023167644f47298d911bd23aec3049151247203940d582851c461604119911920d20b4c75c8ea297330a7411a8e1a970f01bc78d840b23a23c22347cd550612077403780690d1e2e1c6308c5f080e1fb46284b8780d22e1c63583fb0fda315a5c3c06908020ff43f68c54970b1d5480747ed9d6614ea3edc06f00d230dc61e840118751a3e6aa806b00d2059418481dd1aaa318c950868e8f9b0cd40bf468f8f9a14b403780690d1e1f6c96287f117260ff45c847db80de01b40348025002e008c95b83d10fe22e4c5c3859f0b3245442bd8b8b17361f6c5c2468f8f9a01bc036806b00d2017c012801701061a3c6058bbf17ba0ff42cf8599093e06ac06f8c091806304c1e8827b087e16047f282d3210e3f7a347c7cd00de01a40118b990fda2fa406f91510b3e2fe461481d7008208c413b81f505461a3c35747ed802e00941e8802322a2167c2cc857b177a127c3f6808300d2017c1f1855917e230c460081ab01be09dc1188fb4973301bc034859f0b32319c5cc8c510ab2316a5ccc06f00d20ff45cc8c2898cf01bc034859f0b32319c61383fd1851319e049808300de01ac034805f04ee478c5cc8c51178a2f9c62d849f035610fc7f192cf00220fba5ccc0690126478c037806b07fa010c5e38be9035643c403780690042005c0c0818502622f5426f91a28f9b03442968069004a2a0c3f88b990f9a315c20c841f18cd1f36034806d1822009400b802307a245442cf85990af62ffc617929d0f991fc605f80170fe14abe05f8017255d4b4634b8218a58b01bc0348a8314fa0ff453d52c3846249ba960cfa524254ade01280170b9617241e94c6380de01a46388c6307fa31648e8c5351d67009400b848f079d355618481dd00d23554759852f02b230fa759c1dd0612355475991d102b213241fd8069176a30d28e8c1dd1aaa01a4961517f82f20afc19547e5a3a21f92759cd5522fe07726aac30903ba35541ff8409078601bc95b852f1d654ade03781592569355618481dd00de3554297815909922ed43c98ed0a5630394036806b1b5639cc71e81ab17554ab670084031c053ace0ac8edc9aab13246aa4d5d8b3e3aca6aacbb502b23b525dac025002e0f3a5d5d0e920910c269508bab06124b043fb4309861208540ee92ad254207745d58309176a01b40348d55180a30d41fd8c3b0b3e15ec6118799046249f45fa4d55861205640ee4bb5804a005c5da848d0af60f4a6a7c2331c5d2ed61ff840300de01b43cc8159256a396c2cf92b086132eac95081dd0612100c2028d551a9d0c265d592a101a203340348bb518e2357496087f70a320c24037806d256e16442bc52c187ca1faa6aec0d1017e01a462b83fb2589353e1ff840300da3c3c73a859f0fe644ea5d5d2c103ba35742578bab2542) (ReplayFast.packedGroup 6 0x11925f4c66902021ce4103862897ab433c8a54bc7850a09f474a4b99819e02fc9524b93973201bc70d87f58466388a396c45b03ba1fd43438b930e5a3fe4072803900de01b40358bc71b122c7c0808ffd0fe239ea5e3c0e500d2047c0359049178e057c3f8c5310fe12f1e0378017004645145864b9388b6077407280390d0e3fe4342864722922e4a5cdc017217d2e4e037806d198e3fd42cf8cd28feb146c22d81dd01ca033c06680bf00de00840e881d3030206241c2872d195205fc3fa8335063a338c1c382b519a51fd60ee872d09de06240378a990c111cb60c08dc088b701bc03481dd00d629f45e381010e5a2e6c6308be9035604e4334868708b61fd462f853117aa037c5c94bd58a62146c034806f00d62f1c0d58a7d03a206245c9c7f117251fd628d806900de01ac5e381ab020204e43348687017e005c07687f488b701a4037806b178e07743968be90356040409c86690d0e49dc62f80ed08ba07440c08189172601a4037806b178e06ac08081390cda1acc22d8bf11839116e076806900de01ac5e381ab020204e433486870cce3f840368c0b019a0084043827d03b63f8c814845b062207440bf818317a92fc605f8017013a01b4037806918162f1412c8bf9185208c413b80eb05452f1605f801704ba02725e1c08703b6189a5d0c60b07012e6e034806b20491cb6034806f0e5a2e6c62f8ba118c2101c6288ba70a752ebe8c883ce975b197c33a4ba7804a005c27a83ce974307743968b9b099201a40378ba117d12e9600b802321aa07ea5d0c06900de317c076806b178e06ac080806d1816009400b83cf18a21f942bd805f08b20f1c3b487e90f2a0834107862c97371cb4034806f14fa077408f80d1004a005c691853109920f3c3f88c511726106420f8c5c8feb07440c08189013e2e4a396c0d1017e119439647b38b7e125a396c06900de317c0ee806b178e2fa43968521086603b40d5810100da302c3b6805f0fea15ec3fb8e7d0f320b4c106862c8e5b01bc034806b178e1a3c63081dd023e085422e84cf0ffa11b427885d3092e0f0c2f986f308211a3e24e84b7097608543fe41dd81a202fc0ee84650e5a1a3c03780690f6630dc61a83fb18751ece347872d0f652e3603780690f6b2f9c5f683fb17d11ece5cd87b28f570fec6074303972e0fec5c84251984e0fec61641dd8e5a09440ee830300d205645d0430383ba1cb40348be283bb1ed4396868f04a207740378069035e1eac53b8c37186a10f41fd83a5187614c45d283030fe22e32181c06900be020c06f83030cb12e96034806f186e01ac5e184a5087a1bac1f785590b3231023d5c72d04a201bc03487ab02b22eba3d5c2510d1e1cb43d5853102b21eca5cfc06b00d22f141fd8bc88f571cb41288b9f03ba1ed43d586088f6701a43d98bb0973f01a40ac8a66973b14c430447ab80d601a43d5815917391eae25284fb0c0e14dc21e81af017e005c8f586070a6e1eac2cf806902b22e9a3d5c0eb04ee033403480210f560cf419a8c6302fe2df45cf808323cd1ed6396825100da01a4602815917491cb6128806f00da1cb43da8e5d02b234a23dac7b5007a1cb412881dd00de2fc4600851b0a62304c0d78bad1a762d1c3048c3118c7008400b84c9026130c607280170046060419e8bb303f648aa5d6c0e50a62146c037806b02b22acc68086091862318c2cf8d31046a2ecc0c08bac98c72acc88983911a622f2c6a24bad80de02fc00b809d191201ac6808bad01ca167c19f8d31046a2ecc83481851a8a0c746864c3180de01ac6808bad1566039406780cd1eb20cd42cf8d31046a1ccc83482d306f23512609c06f1a3205646f94c0181a249d45f8c7b508121cb4128806f1db205646a84bcb85ae1cca5d9d0e900e91ed6396868f04a201bc76681591a8d1cb60ee82510d1e0ffc201872d02b21ed2396c06b19fe129439647b588060ffc34781dd00de01b403592b51b36396c5e5859f1d311cb621e806d00d6017c95c8d4b19fe349c93b81b90a62167c3f88d2f190e020c5e8468f84a2009400b83cf091a0f443da81dd01a202fc03580690a9e1324232872d173a2e843478bb08e5b01b403584031a0634ac69084a50e592e8e0358069035e06e45dd47db819e02fc889912705691ed60ee806f0fb61ed46a88ba30a4234625d1c06f00d22ebc5d6843300d634040368d29004a005c68c83d11746153c3b68d1f04661d5a5d6c06d00de34a413b82851a62166c6ab47b58f6a2e6e0ac82508fb709443dcc3ab24ed1ed60128017079e094424687bc8ed7009400b84a789160f3a1d6c3ad186e102c76643ad880a0ff461a4251875a0094010801704a213dc27a83cf0ed604c4253479d8ba617ca3b5c021002e04c403780690ed62ebc2058d468ed710141fe8bac84a349dc12844a780de01a45d98d5307fe3532184c1cd0a5109461d681dd09f601bc01182510a721dac184879d0f6a3c5c70684090a42129c78347b580de01ac3dc840b081a3c146d8848f093a1f8a3b5c4fb0a7201a43b587b9080a100424d83fd0fc6123c62a476b80da01ac011876b07fe100c7878e7f1b7245442528e450e5b08cc3cb43ad83ba13ec39687db04a20eb45cd87b50a661daa3dacb9b09f601a4200849b0a661ed25cdc06f00d213ec0358c5f18c22f1c28e849d0a661faa1d6c06f00d6)) (q (ReplayFast.packedGroup 6 0x39cc70183e104ee1f62348c0e7007201d431c8fd10cca04040368bb508060ffc7398e031c7a09dc39a81d707ca0862347c189030632ba331c1dd023e348a1a9c0d1017e005c23291eb174e18220fac3530cc61a440fa46618372128e252813888b718ec7de8353817e009400b809f079e0604396409d88b60774037806d013a37cc6ee84a31bd20d4c32482631ba608cc05f8017013e01bc57d80d10fb613dc232879908ba382a324c0bf002e02821a9c06f007232dc06e83530cc2192404a466186a601bc65b80dd00d635e4080806d1bba00e47fc865f2092048c6e984772132167c70084091c150d4e0378cb701ba01ac6bc810100da377401c80cf019a02fc0108181195205fc188868f1bf606dc14182d7225e41a433682330da2374c1a98385056a0954330468f804203340bf831100de4774330cde300da01bc6ee81db04fa0374041805f004a005c81486a51ff218a48248dd3078a407c70044a383ba116c04e806f00da37747fa86410d6609dc11a80e7054502760ee845b007201bc036806b09460274330868f016a06ac0d68d9d1b1236c46c88409081a11747fa82351b4e36cc31c863b0bfe3f447de8bb508ee048c0078105042e345426487fc8d1f116c0ee80e5007201bc036806b0ec239e46d88eb502023fd411a82770c722ecc332851b0e6a1a3c78b876309f91d8622d81dd01ca00e4037806d00d6102422e81d10d0e3fe432f807517261db47fa8d890ec239c23b6c06f00d63aac6c88761a1320404396c477024519863de877308ba116c20684090ec2027439681dd01ca00e4037805f004a005c5e38101035619841ca81d10d0e197c33481230e7211dc16983cf061e3c1c26692948cc31cb43b0845b0ee6102458f81dd178e040404e80e50072047c067806f0fe60e143b6847709f2048c0d2865b0cc2406c332863f225e412471b476d83ba116c3b9840909461cb43b08b1f178e04040d580e500de017c01280170b360f3c5c38eef1e16182414182d7086a13dc316845d0ed92c7e037806d004a005c58f8b511ce12f1e037806b004a005c5678da716a34a2430447f381ca00e403781ab2046073c81982d70d0e08cc777865f1c6e048c23b90988ee71d8439684a300de2d949404761853a027439684a308b60774072811f00de01b4035806900be1d840ae815f0fe61dcc73c8db11ba22d440b78311178e0e141ca90a11ded2f1e035806f1b6201b473c8039019e033402f8bc70c7213f43328283183a1ce25e3c06b00de36c40368e7901ca033c06680bf2092390415a826323aa33bc7498095207a415c77b4b518356040407286750ce23fe43349049225e1ce415c90e08ee712bc3b0845b03ba039401c805f081230c428d84c9099a1dcc3bb87790f0a06bc21984690ba607442f986870d061d047fc86690e521c4403a84ad0e72082c5e347f38ec2116c0ee80e500be1fcc2048bc716a230c428d8773035e10cc8614bc780de01b458f8bf11ce12d46010806f05062d448ee859b178d2d460378b5117e23bba3f9c021019a05fc188876100de01b473c87f3050609f477b91dd1d251fce035806f1b6201b473c80e50072005c01184fd209239040fd826304aa33bc80e8e9289fb06ac08080e50072017c31c863b0c7e19943948fbd0d121cd409181d108ee146c27e929e813b128c22d81dd01ca033405f806f00da01ac0108017030206240c18c011cf236c46778dd1035602740bf83110fe63fbc12c8e411d2641240eb827d20c11fce01080cd02fe0c44035806f1b6201b473c8eb50fe63fd411a90690c723bdc35091dd23863a4a600c1dd0302116c204840d03121cb40378dc119d22a646788bf18ed618223f9c06f004209dc141827d1d464774744472d8946116c0ee806f017e005c303872d0a761fcc5f881810306304c2048c01013e32a2609c06f19de1f346e84bf18946181c396853709f614ec28d845b03ba039401c806f00d61dcc6098db117e206ac5d94c1388b6077439684a30c0e14ec29b84fb0ee61fcc28d80e5007201bc035840918022fc403a863f0d1207440d581a91acd2fc619d833d019e02fc5f84c0180de009400b87cd05b233a23f9c4a30c0e1cb429b84fb0a76116c0ee811f004a005c04981890ee606742708c1308120b643f94ba5868a2e123f9c06f083a3c0a3b9c4af099213343bb87790f0a11a42e984a90e2a45f2396c4a308b6077401c811f0f7a1dcc5d2809303121cb40ce8c0108ba01b40378e790ee21fcc11a8b9b04c23ad25d2c4a30f7a1dcc0ee811f00de2e940ce8ca919de30c622e877a974b1dcc303860508b607745d287f308ba1e645c9911317311fce0728039019e0334037806d00d639e46d88dd11c8206ac0c1823320661dc47f88385066e0b4c16b83791ded1dce22d806f00da1f343b98cef198e117461887f319a530c6036806f198e181c30280cf017e444c3cc82b50466098465e47bd83ba047c3de477383ba06243e6872d08b600e4066802118021174609817f066a1dca609c06d00de39e406780bf067a0cec60982b51d6930768718ef6982706240728039205930060d580e521e12fc615a8b9b17251cb60ee806f00d636c464d845d0e591f3606680bf0042005c0ca87cd01391cb60c487ad0ef5128e39681ab00d601bc0d78db503ba01a408f84a324ed1cb606880bf0e5a) (q (ReplayFast.packedGroup 6 0x3ddc1268bd70622060c0b7472d84ba45245ca46a5813a198c0fa8207002a077405f8017086e1a948f584fd0202034405f806d00d2119429784c90e5a30246138c5904ee12945f38767835603ac7f1472d8c0e0334010801700461f94396831d09ca05fc2df833d0ec307ec2a8472d823e01a43db819d078e1dda352c66303ea081c06880bf08ca14c4264860900d217243f28a7a8d17172c2e384ce89fb13f406880bf00d2119426487f10ed20f1c53d44fd86060214044808300d229945c08b9509b61822181c0850106021c06780cd00d20084011825117022e2418f824d067a05fa128c0bf002e47aa103c1f5013a01a427e82070106021418187cd17b20fec5e9420789fa02740fa820700d200541288277171a03ac0d581dd0202017c1cb868b18aa1a941d2804717851a96034805f18aa30841d280470c4e075c5fe825b173513f604e81f5040e01a400a825104ee1ef45c680eb03560774080805f0d1631541d2804709fa1a941ee8397039e2f0c3138181031230840eb8303178a2ff2352c0690046021c042876718422f64183839d2156400227ec20704ee03ac067806900460e1c62484fd010e494c1298c2089fb01a462a8047074a06ac103810100be0e5c7de8bc3184213f41e38122872f199c1cb86508d1702740fa820700d200541288277171a03ac0d581dd017e005c1fd845d0d160e141c38c430d4a07440c08189013e0c0a345c27701d606ac0e98fdd0d151a960d5810100d2017c34383dd0cd2021c042873918362f4c348c2d3236513f603480210302060c8ee8bd888b70404394865b25550f7634386830cd21ca41cbc3e1027100560fa86630f7a02740ee859f171a17fc00a8069072e2e645ea8302802b027403481f503ba1ef42cf859b07ba10fc1038559171a06ac0808017002a3154076845b010e020c60d91df1721116e14280cf019a01a402f862d0cb20b4c16b86d318860b562c783951741005604e806903ea07743de86630b3e166c1ee843f040e15642ff8b8d053a04041fd83a51502182416a857b08b600542528661094f3d541f74015813a0fec0fa8663095e01a4636852b002a4aec3cc445b80d2005c04380831842477c5cb401583ba02740fa805f002a20121eecc6f07f6316a16ac09d03ea07743de86630b3e081c2ff8b8d035601a414e810100be10fc2ac82850ede1e7c405801518aa03b422e8fe30fee12942958c58802b0a142ac843f02020e940238be90e5e163c80787490d3e08ec0eb80151ea619848978b84840f01b403487ab181107d610381f5013a0ffc331806d05aa1ee46ed42d583ea167c0fa86630f72081c04e83ff03ba198c3de81011bce17fc7fa823504ee18e433286df0f4619848978b851c0e37e43d386191c1210fc832420783ea02741ff81dd0cc6034405f805f040e129c23280e50202009400b851b0a5e132416a83cf035604041ee86690d0e07440c4859f19a10b5628d81ab01ca02fc00b835305aa0f763308d5c86a74adc1a94207835603940fa809d07fe0774331810100da49dc29784c9040e0f743308b2706a639da1eec51b01ca02fc00b82d58cd21a1c7ed81d0840f198c297851b03560774080809d00da2ed46628e7703123f2433041f5813a100c1ff81dd0072198c3de806d0e5a1a4416a81f501ca081c1ee8e7308b601d43ed91030ffd116e20183ff00da116c73943dd81ca0ffc201872d00be129c1ee84fd08b61f6c75744fda0921f6c712445b8072040422d44a7835603940808ff5046a09dc31c8ff90cca3f4439a83e507c2455a1eec1ab01ca0ffc201872d0202017c88187db1d5e3fd411a82770c723fe43b18ff30cca0f8439a420787fe100c2538207220633aa103c40307fe01b410391031ce5081e0c4808303e6039401c805f09fa01d410386670417191c04a42078356039401c81010e721cd4105820707ba0f847e544a78202129c072840301a203340368cc9197e08cc82486390cca3f443308735225e33d41f28ce50a32498c30c8cf6894f17fc07283ff08061cb401c81010312129c35280750c763ef495546a58d4a1ffa253c5ff01ca0ffc201872d0072040402f84a709fa3fd471286a58c120e5c5ea44fd8312020c0d580e500be18e431f84fd0cca1a2413b82830e72437c0e744a78106129a0fac3ff080600e4080806f00da017c9568ddf03ea32e404180dd22063754253c1d7094e41241ee91c483eb07d48818dd483eb01b46ef80390466075c0fa44a783ae08cc04180dd209218e43328fd123d204e41ef80b504310b560ee809d0f7a198c34883ff00de009400b82d5094e4ab216ac6630ed6198c3de85ff05aa13e426742d58cc61ef404e83ff080617fc0368e730356039425781dd017e017c00b809f19d6020c0c4877b0f0a17e43a587270a4a10f42528bd105aa3abc2cd8f108d2313bc264851b07fe100c39686910d4a1d845da8e030c121db45cc927d19d60624958476d819e02fc304857b056a0cf43b681210ef20f943bf476d8fc60f943f44761807201b46f58eaf1caa039484c87651c491a96396806d060e1a948898eaf1caa42641198e248e5b4adc5ae46a5870a00e43c587950f2e04d4090877120660cec57f86088d23132420183ff0d220a7403682350ffe4264739469181ce00e403a86390992100c1ff806d00be1a4488187630f2e) (ReplayFast.packedGroup 6 0x11f25f5c6b70bf12fa68c0926897cf0d041b7896b17c31ae49094bdf86b249aa5eec5ff17c52f6e1b682fe97b3476c5d449dd8972130c4ee4bd7a57e1d0a387c9c713ae270442484690e1d12a623d84a907f614925eac5e32235120623d848113e204844324bc39786446a5e9c5c50642187a5e6c61f0b7a49a25e4c38f0e8a17d25dac46917692f1e00f8200978b187c5e1c5b10c112f0622785a0977f1d9c0b242ad855a09c25ddcf6f0a511d563aa85f2819f033c0194bb582422ed25dcc4e70b6a45d25dac5d323112ece50b8855137a289c5078f8f0ba612e431986d88e1f12fc090847d0e1e1b7435e8f8f242624fa5d3c70f0d7a484a27ec87309fa29025d1d16b1e592e860fc8550973f34dc6a1860d1a812e660318fe4972f12c4520467f897a12fc4fe418b8242062c33f8482831707340c54b9382422e4a5cacf4502b92e4e0e68529233e062a5c8c1e70522094a5c6c5e30c3d2e2e086813093e312f425f84b113e12e262d082950af6165a166c47d0b5a0b325c3c30f16992e0613a924696ff016c80f4b5181be43c258fc1c5028d116e074845a842b039410a4a6181d64522405c0e924e1201604192548fff03bc15347fd81ca07423fbc1b922990d5e13f83568feb0a0c88f47f384ea40ba317c0e90c5d1fc60da81728fd700fc8a4423f84fe08fa3a9c0ed0ea51fa621d84168fcb10dc3a8474f85021d3a3a3c0670e8d1cfe01b873e8f4713cc3d1477183d21dc20ffc05b03fd1f8e0e1906c8fb70d247c947d9838e42ba3e6c0f523d51ce603187388f7b03dc03f47b986663d7a068c56501a11ede3cb80a10f5b007400f87ab849e035c20c47a78ab218923d1c17909d11e7e0bc879989ce170c197479781860314127803108311e5622a829501b11e2e236812b092d1e162de83288eff077c113477b857e0bf23bcc36524ad1dde145822c8ee700b400d82008ee30b84115476f83be08aa3b6c5c306011dae7e180768ed300e48994767a1e6059a3b2c0f5014518968a086248e5b076c925470b80ae04c2352c68f19763712331c4f50925196e2ee85d30bb22982324c32f04aa3d8a27ec1210e150c7601b831c88b71034291845e87bf1a6409d43dd83ae0a0c10b43d781e242c20ffc2550a9e07840ff43ab88da139a1cbc38307020ccc19743918ad2496a1a9c1e71ee90c7606e90528607386411a87f4842b06c47e48fd284270dfc8918378842313dc1eb420b83860e02103c1df045d077619d839a81a316e42d985bf03d60276145822880bf021408481b11f95005e2ac9260802b198c0358069002a027402f820b03ba2eec06880bf004a005c1ff821508ca084410383ce83bb017c00a809d03ba084c0728403007201ac06880bf00da009400b84650422362c1e8854f0eca3602109c069002a01ac534820b00be027493b8bf10421082e3de805f00d601a400a809d03ba034405f820b1776084c2328bc8842701a400a806b03ba11741098b7f0f9a19245dc833d03061dea109c45d03ba06243d68c308417181c302806b00da00e420192770422362c8818d81046635ec07290490c7218ec323820b1b261f6c8a48c9e84173f44035806d1b16075c13b821907be452464f87cd1ad2021408191e880bf00543de809d03ba084c10583ff00be2e7410ac06b256e2b3202fc3ff0a5e033c066806d00d6017c05a80a9042a06a40d681af1b5e35b46d28d8f0b3e440c18e839106f2365c6c282d3046a446210ac0a9016a01ac06780cd00da35dc6b88d7f0b3e440c0da81bb1ae635bc6b08d75046a0c741c8837905a6446202fc3ff007214bc035806d00be08546bb8d711afe0d4c2cf843d192a35cc04180dd05b308d413b8fd684a318e403a421587fe085405f806b002e47ac1d58c98842b039401c851b031243c2105c21300d601a400a8a69173a09441818b7f00d601a400a8213013a14bc5e68ba3087a2eec0ee803f01be0624034806b00da2efc02f859f178209dc10586508427027400a83ab042301ac5cf83ff080636aa103c48b0c1105be0eb92c2802b198c00a8025002e0b640b741f58c6e17e20b7c1dd013a1ef433181f5002a4a5c0b78025002e11743f583e50fee15ec1e8416f820201b4034805f004a005c0b78083007e1ee46328c0f17da10dc1d481ab0312037c1e784770992132c091845b0cb6199431182110e7105be3dc806917da2e5c0b78c2d0ed64adc3ed416f80d2319421b808900da303c08082770ece12941d5876b256e0854267848509d61f343044015a52e027433181f5040e13f400a81dd020201b4034805f02de0e5c21b83a9042630245f38c27188609dc0d580eb20f9084e080806d00d2017c023821317ba2f845f28277036e44bc16b862d0cce478c3138bc303ae2f7c81b8bda8427011c080806d00d2017c0d58213184a300c89782d70506199c31686271786037c0eb8c15171640dc5f942138356011c08080d1017e01b4034805f01d6084c603838704f20f7482181d2842703ac0d5810101a2033402f82771fe618b43b38be90c52084c2528eed0a5e1464362879e872f01b4034805f17d630346158c47035603ac13b82d70c5a10fc2cc8c6882df027433181f5040e13f400a81dd0202033c036806900be008c3528beb181a314c61581ab074a011c0758277072e19cc32386271786075c60f8bfb0e5a))))) (q (q (q (ReplayFast.packedGroup 6 0x17e25f0c02517c231be27885cb24112f8601284f10b962f848ba891c98cf12e426189ee98a70d248024c2b8a8a171260dc0f30b4130561a9832897e317442e98a3e979307345e44bed89e211b4248919117d30ec402c83d097cf047c9094be1a2ea10aa47dc8fb097624325efc4f118552f36278846d1787016c02b84969777171c15f85e70b8918de31b85f497730afc1984bb7844e15e223fc2b908fd1a060e68680976732242528c908ab70f9425d85f30e921cac2ad4b97841e0f947294715982a2852254c7270e2a1c342ec84a8909b130425f884c895311a427f84a897132e9c8d547ad88d21e7e5f692128d6f1adc79647998bc6186a215c38d0f5907be2e885f4804b009421540a580a60292012c1ef0f3e00943cc88268fab0ae4165479f89e60cdc3cf4799804a1f541c684190b02249c2e4812109b6482427787988fab009448e47b9877a493a3d6c4db08311eae25a84bf14590e36018801f0719136e06b80c509b51e1619b817909ce16d4304442b804a241a0f7c025085607bc48e46fb86660afc1ac832a8b4b16ec27344db856a2f02215c02d005e1eaa0f7c7ad03de00c41c6c3bf07621d820f7c419019607bc0f0832f879e1542166c4bf031704841664025866a02445dc842b0316432426d832d065e0b1415f838d0b4a2f5420c8025003e41bc93d82688b4b2e2437d8380871b030406a8419003e027c93d826e8317062c19a8bb908562e241c687850f720d041b985a517651af615c8bba871b062c19a8bb908561bec5148a2710aa26f42e784d70be61d3450e838d0b92325450b44d798ce283a1c6c6bd0dba0cd40e6838d071e0adc14e84d70595062e19a8bb908562e240c5878518da1ee41a083730b4a1f540908873109220dc6008f2d05721d0c3a68fa30dba0b2c1c481f317270a7413447d58f322f9c527479998020b322d2c09109de2f0c20c802522e113f625f82cc831710ac5dc818b09fa219464a85c910d513f65dc8335171216942778c950f3216dc2e4817b0652048427e8a588b4b293c0908bfb059913f616684af096a1304299844308c61f548e942cd8b4a0b320c5c335177210ac37d818b10e621d44248819097e173c2f987430e821d347d186bf0dba13f4806883689fb21cc25f85cf0be61d047988335057e0ca41a0900510b5062e5dc83350df6062c4eb89d9024232da0c5c1cd09fa298c090868112d60afc5cb8f5b02d2062c2118b929713030c06b82a9083209b4387c01f013d1bee1578bc104d209b420c80530062027c06180f522ca41542cb468186922f8227ec33509f90e3634086dd039a0cd47ad832902d20d040c6838d01260a7413644fd897e306c14e848109af07cc134442b97720cd462985c9192a13f463787b922ea135c26d8bcd06822ecc5e6842b10e6293c0908be688572f341a085a7066a1054387886510de212425f85d10be61d0c3a68fa30df61c2436e8389053a10aa387cc6d179a0d045c4829d0e1e048460d838912b22edc36b4bd3868218825c4cc6d0b92092419a8bc10832009401783bf17a616f493484cf061e0dcc30a91d3028e168407c816489fb314c2e48c95049609245dc83350b0213f48ba857b09b628a45138855142e288c2e78b89137a0abc5ef894d057217d465d88b6971328a42e781cd17120a745e44b89945227745c444fd98a6172464a824b04922ee45f48873024245d42bd84db14ba13f44eb82af17be2f044b58f27083200bc00f83b111aa280c098820f078e349a27eca4f14c62fc427e4be998a6172464a824b04922ee419a91750af6136c5f4887510ca21bc2e784bf195e0abc5ef8837057245ec40c8cbb873a1d0410783410d7e0b6a657c865097e21d42e788490be61d0c3a68fa30df61c2436e8caf053a0e241a0834924d620da657c41508552fa65f482af195d2fa60908caf053a2fa44e389d9196f12fc2e782cc97d3048460d8a510b9e17d43a1874d1f461b745f483410711306e09084bf0b4a306a657cbc108320efc1d88c010aa207cc240c1210b4a30c2215c86510a20f1c22e842b0902024c2d68271177707cc1654b8997822e2422b8bbb22f5326e5e0841899330ec40658418992b13bc8ba4c1b897e073460d4bc188862f02629c33518a61ee41578bb9143a296c4358121192a25842ed8c9914b243242778a4524261aec38691ab146d326609092c0992b0cd462ec359178b0c1c1cc47b986be2f1430f84db0b7a1ee2629cbb9066a314c6378c5d143931be2e385e3171a432430d832109ae48f2636c36f18d317ac30f4c5398a62872633c4bb13c5318e277853298a72ee419a8c63219213bc6298a3709622912629c9cf146e296c522886b08d2073427f8c5323e1319627f8f9498c72ee462eca59146e2ed44354543857e150a62dc3bd0831316677e8ef907f63bca629c70908fa04844354bb989e605e45dc43b5876a1d7a3c2c7850c3d1ade15c86b6988f0a6c2d04c3197ae17ca615c5cb22e92f9e43989d7039a2f9a610c127211d1b2e06a83808c671b2c2e78632983f130c25d8a2e97470d0c5d147dd802a1f7260ec1bf06fd306e81a85f2982b12e45054c138bb60d243074315868a403c7c28314981b17a42bc4c03896a13044f74c01897e2fee25a8a2e97e70ae485b921297e30d041a4926b12d50b362f987431f461c241664beda40e) (ReplayFast.packedGroup 6 0xe244948dad0c1a133c67d8f21083a3c72495c7691702347c5fd8c730af62eac4ec8c71012e060449584fb099e36142df847312f207cc4bb49798aa20cbc89b801d006a02744bc4d1f871a10625c0c0d7170133e65fd89d9123224ac27f89c099df030468f4ceb81fa0362639cde7239531c607d9106975724548854b81818a0ad2529c0c301ae36ba4d3c3b10065265627d8b84931b0074018832e92f326544d38979037606b4709497992f2183467c8c711c8e384c741898d1e3d25e67248c731c2a3a144bc8cfa934f339c71c8efd01c633aa4caccef132a31c47238e131d0608cc89849958a0618347248c731c2a3a141199032931b038c5d5497981be2eaa485c13900121ca2480c1010271238e1578270812f025c3b4c4f30ed122961578269073a1e2e14982528ed30cec953476189f24a9a04bc097114a1ae627c878a832f1ae41654097812e172419b8c030c12133c0cb819b066e431c4bc830f02be0afc173832a8eb7363c458450f987a3a7c11a8e62812f22946da80970a1e12bc8d384f70b92142c60181950a76413c00f8053083215442df84ea8a1f025c45285c90a1e154429f8c03032a16fc27b8d7109cd1c4e17e81530609143e04b8db50af61724029904f03f600b40f984f7218e300c0cc85370a7613ec287875b02ba051c38981df03c6014c6f582fc8eb713ec02981fb03be078c0f9830f02a61d847a787138b9a24043898dff13ad1c4e5d289091c0e1d643ad8fa30e26400c4ca89a71e3226123b0c5bb1bd60c12055c2970451025e4ee87611b6a22942bd80ab012d0d5e14d85968697040c87e903906ad02ae02981fb03be40dc0f984f3218e060482780a1018203140798de7122a10641fc84cf131a14642748191125602ac7808ec31d0a38546af8c73046a1da2055c60d08823a9c77c8e8f170239b204bc8a50af636d43b085c90aa2150449485bf09e6431c0c088e314a636142738097083248ec0ba80d708860ad41bf82291256133c05589c109fe2462055cd91121602ac1a58e3919de33aa471c4f31462374427548e1868a238c27f88e092ef25dc8074e1ba01e1d0c7d1900311cd38662ed918c935f129490c496f935e0d0c4b74e0981e6378a6b9c34507151d866da88a50ec130b66168eaf07fe3ad20bbc4f308ea05dc5298a2b946213aa4c6c98d1455294e2798d8509ce10640bb80ca9457294c6b98beb1455381e30883451355380e70a8ec3070e0df24c6c2bb131937fe2fc89778e863e8c80189769ae735cc5024dfb85ee05724bcc19b02cd24de45888b9097a2322492c8b108ba2322452c57b124922662f68dcf0b89223e49b8978911b00e403b4885911a22641a188a49107223c44188849b1f363c5fa92791c2d37e62368d849bd702846f3c0c301820dfa6f1c9150b41249602a8db5236224926edc4cf02cd3756264853a9ba306543044dcf8582373a492cdb51b4a24942d04da580aa413a5d2c8f5174a239a6abc1c502c924ae49488f51b5a249a492cdb500aa028448ac0c3018a165a485c30f05a6242c3068e3918963a9c67780e719d5242e7248ec318e63a1479080ef17792406495890b1202245449285f308d2355c7d04d8f9b4a363a6e7c2c3006537262238464911f0d241a8888e9b8b0a641144bd180ca2f424bcc97906a22502294c45d0a5137067318e31046630f26dac33d0b924a026d6d00f170a1d2c1a28727133636b42924daf88ca16826d6cb85068a11744c14da5846e08c46024d9d82ea06824c6c98d133d366e0a1815e9b2f055c0ce4d938b860bf24bec4c112f936467658e9f070e37da6c7ce4f24f2308a6c6c2c9076524de1a48345126d362e361875a9b13043c08885c49b0b13cc272498d930e35cc4c64d83a41a403a6a1cd43182536061078f6c94a72fac5294d7388ba35ca526c8c9041e29326bfc09b03452fc62fa900f17e135de2e88a3e9ae70f1c25e8f0e980713dc30449bb813609b21aec4cf02bd0d6e1ad835c920712ec48848f791ee130425a88f891ef240c25d88f689af300c26b49b1936212ec4dd4d71a33a13aa6b7c0c301820e026b6c3a102b214ea6b5c3710b2a18726b4c4f722e6186a6b3c435050202ea3aac5cf0ea930561b785eb182911fe2ea847e9abb0cdc0bc8cb69aaf1c443a0471d89f2355a283c0bb0e3a141a60ac2bf182a1dea6abc46d1a8135560b481a0876b0ed48024d458fb6350e7c687d49a8304ac26584929a5f0a547c34bfb97f62472693c3bb07f1348e1e38f0f1e1a10746764d1f81aa119268ac4bd230a3daa67fccff09d533960628518997f0d7c6724bfb89e632fa518c44d083128661e38f6a942307848eb49f189f6187a4f2c01d00620f3a4a5c5d50ba2252a4efc2b90baa0b6a4eec9df13e227744f24a09858a0ca24efc9df17f628424efca09143212ec4ef4a1193f212cc51849e5942212dc4f247618062007c29f87609a031134227879899ff113428c4cf786560cb404782c499eb0234047832c99df37fc77e85211dfd0b1616282c7006533ae6ff8eff1cda312c0d78baa99cb0cb4195808f0b7a3392674c35f073533961af8f83065a0a5430e4ce386523dec2e24cd182463efc0e84cc787621062662c5c9058a15042e24cbf866e4a9a65ecc1306924a3a65dcf4f03f532de15f836f065531962588c64995f047c2578bd797ae)) (q (ReplayFast.packedGroup 6 0x5ca83dc33504d9032606480c7242e0de283cc4ef09d541b6047808d06de2ee2832c18503a10cb6047808d066a0cb2830c74720f21fc2829c031005e0b22615c5e91855413e19a904f04962822827c03302fa33da5d0c3cb1741411e13780f3013d41162018b0ca07b100c5b35039958e2b3c56680e91d0140de0738076958f2b442cf8ac6960f2c442cf8b068437075c119821aa06b171c2e589dc9f4b17547d287d4947308d457749eba06a17242e38a39098227aa81ac5c90b96282a817c189104940b62e4804d040207840fe8605218e3d1c13650298c0a1ef4863826ca04b17242e58a14a04741ec759501f881610345ae501d850a09dc5a0501383ae403613b82189ffb06dc48049f581d2202a4f0c4630a7519fe2e485c70b9627d433f89e09feb013c8204fe58b92172c8204fdf81b207046c94f2993ee307c5274ce3864e137c6714b9386863ca41c4823d17253f7604d82709fb7172c19e91249f8f0074865492b838224aa7e2c0310052008c00e833714113f0e79682371ec5308623682bf02fa30827dfc365073d3ef62e584f10c113ea6264849899a304040d58cd09b77181c13649b3809226ca651c05909211c1e7b484690e0d27564ea8dbb19453d760708f5c9b27181430181a093ab062465149758b76364a49ec9d512ea0d4449e47a7887e1e9a7cac29504a538962ef820f1c4936fe22283f6996b4a349184ca7994e061c0c18cb4994f329c0c48dbe9a1b34346444d199e6e345e00f8f449a23323c68881851a39342e68581851a2d343668c81851a19328e6588183194536ee0c38dba9f1b013465d4f2d80763cb27c2c03b00ed3c6e116822905da07aa27cc0370129122678d848d091213e27c1c10902713dee19d81a29ef347cc1264f7583ce41fa7b1d04505413d7e13c8fc69eab15942e24d65835a3592796c23700e93c8601b80769e373c6c27a84c902ce14d40af8493060e3c7e0e292489e3b110c6634dd589ea375218bc01b1e390af615e83168a9b07040bf42038a9a080a78ec02f07a13636018802f1b193c6e27a84c91e333ccc29d4f1581da4372789c1e70522089a788d15907d6004e00680131e493c3606885a90aa13c2e1d88a309e1313bc28684e69e070a641164f0181ce3b0403c420380b6080a77fc5bf09ce13ac1df8a309df70d8c1cf4eed860e0e7a774c339208d1bde35486f68ca701843294789811e022c13587889d8715c479e4ebb8072040c0c180e502e2265403b4eb98ee20fe4693803105da08aa75bc43d24c93ad607c8069038e420a759c43707520fa2753c103035205c274ac51f035e1ff232ec0390cb93a4e0dc90c49d2303e4747c52f1b910eae27883aa8abf083c2af46ed8e121bb2744ce6305ae3b2a742d007240e46aa4f8c34113e112ae2de85bb02f2460c19b915e88d7040423584aa9d0705e4195c337065537fe21f81d71bfd13e627c91689cfb149422b91649cef04849094e6d89e63de272ac2bb062d394e07281cf1ff601da724c4f91ef1391e6098d8b1ed938e62e085b9060118ae15d862a9c6f30142ac8c369c4b0af41a182da8f671ecc2a84e238aee3712530c03f14c11ffe13d87fe9a8313e46a047eb81be1faa70dc4f1233138562f3830b2439384e03292a28c5b018c3164e07835a450a701c063259d37fe2ac8fc5002d37e60d589009017102401e80768e6b202c2018f530e6a0044001913e9bd701347cb4d918a4a46a43084cfb99f613bc6c84cfb899a33ec4b54dd1847a09aa6d6c3e51db53646286853499f745b4257852f0992253467d89449aef04848034d7180b20f3a6afc41b1c2133ee4a983c71ed61c343a58fa90b4e2592331c4c90cc533e62c9916e988f0a3462345118a22446a1b4c36906ce0362674c33319d133ae0e68526855b026c1564c719dd2129476d4ba582820c024d9c0f10141033e06480ce936317042dc82fe932b19cc31d498d888611924b7c343032d24a64b789da91d739641198c32812f36d404b48e98a82263232dc65b1aed23761588de28bef09bc13882a904a5025e49389290b9217dc47f809709e61da446e88f491bf26c425a84c11365237625788e7068a265429a46b98ba23e922fbc5f7012e12bc09591908bef277404b44db899214d204bc92909b623cc2e484db11fe1da404b85f70d7245ec3a186c911ba31c446f45f78bee249a46fc8eb078e23a246ec8df078e23722fbc4db09e61da421585c911fe173c2f987430e121b245d285f709f613a40b488e719cf0aec4704c71a0260aec63888e091ff0cdc60148f3825648ba476c11f245d1ae648483c711fd17de47588e91ed623b226dc9290af6136c35c85f689b7249c2fb83c317f61da426d8df909f636b48bd87490de223ca26dc76909b6331a479c8e911e623bc4df88ec8bef17dc4934c7397021682638c169023e067260ecec51daa183476b49a78122269a495c1c7065523861a283168bef24a4638876917f615ec49584f3012e06046758dad09f6361427484cf08e60fd460e858511c217da60ecdad0bf21d3436e85a11c063074306838b18e63a9c6738ef9035e03ac13d806723ca191484d8e1a99d71da467c4c1d9bce441460e4c739e3a183477d4c7192562eae5e08d1e92f305d46754977817a032415a492b92561da45fd8b811a3e15ec5d58c71053a025c2fc874d0dba) (q (ReplayFast.packedGroup 6 0x2a2a553c60321962a7a54ec53b148d2a6e2e3830f05a6180c0ac814b153e2a2c29d8aa7151d009633f8aa3024a1cfc212841d15360abc551873f030219fc074821b007601dc21286390cca115c09286030b8e172c18782d3153a009409881590296016429d8af916be2b34553ca47035604ea012caa30e7e060433f841d084a049430185cb0b6a2ac40128ab4953b060430185cb0b6a062457e802515f12a6e0c086030b9616d45a28b49004b0ec4012467f954604942e58a9d154e04c400f80591536180c2e585b50b3e009433f4ac188821ca2553c1810e7e2a6a54eca9d0b3e2ada54ecaa30b3e2a7439f818915fd2a8e10d85c90b8e172c2cf859b0b06154c5518a9d16ee2a9c591857116ca0ffc85f4aa781ba2a9a551c5c70b92160c2cd821b01d2100c5518403081217242e5841d079a2d6c7a68b589547154c5518a990ae22a4c553c23320923f049314aa1889e106233fc67f16b92a6e2cf8a9c804b106451880d5004a2a5e0bf84e6952310cc28e90248cdb0144098421b85520abc10d80e501ba2bb480d8a8e8437167c10d866d1522098c5858b111fca4112548d0b116ba100c857466d843604942e5866d15222a6c57c8a970e7e06040c4870b15612a6e12a90b70b92172c02d83d49523172c5768b0b15221cfc0c08189154e1fb602c81308cdb086c13190b11615086e2cf82a9055e00f410d866d04c62c4420480770c861fb420d8b0e8fdb098c58881250e0a1d4c58a84e115b606a42e580771d7618e431f8aa70ce21a24028813103023c540b88b1302120534560466d855e0aa42cf821b007a19b454e8a910812095485b80770c861c143a98aa11462106c54d466d824a19b420483ff16ca3d3433fc41f16d919b63368425162119b62e5873f030206243858425156d086e5768aff20361094547413f8b921814158906f20e2022c8fd41258b92171c157829d0ee619b409f810b021a086c187815905a604945898ac115b63f4c7a9863f160e17242e5840d212e42aa092c5c90b96425c33682af0b8e086c18782d3027e0494086810b00360ac457087ed0cfe2b945668fd31ea618fc2cf901f1f092b8607280dd013e2a3a33fc21b027e0564336867f0fd91fd614e859b158e2b5c21a845a8fdb0abc2e3821b061e0b4c09f8159021a042c3368aeb21d22b4c7f68f848cff180c205859f0a7619fa10dc66d0436039457a421b827e042c33685c904360084013906f085a01c4017801b0b8e172c0b290f116960f4c5a287f508121fb210dc13f0216043457085c90ee62c24336802d0c0616d4154821b038e139a3fac80b0b3e2d2a10dcac90b6216dc17f8b43044e2c6c11981d70fe904fe2cf821b0b6e16d409f811d0b8e070487186031643172c568c537099d086e871866d0b921dcc01682a9043605040a98113044e2bd46c98ae116122ab458d81830466205a10dc5c90ee619b48718021004e41bc87890fb005e006c10d8b11085a17242e385cb07a62c2c20487ed1015086e2db85b5023a0abc07f85c90cda438c1548021004e41bc87890fb21be00bc00d802d0b962b441e9821a8fdb190c382904d099d086e21685c90b8e0a742cd858316ea086c31c8f852092202c2018b1d0ae22d6210dc5c70b92160c2a9842d0cca1b7c10d8b570fda112c2b88b2108362c723f6c5530b6616c45db82d3026e02d40dc81b70b1e1d5481c84030fd940e62e485c713f92d5e2a98b6316523a042b88b6a84373f443328233225e086c931869305a62d5c8d98b3496eb154c56b8acd2072202c2b8863915863f44119926295a319b48718021004e41bc87890fb005e006c56890fd0c7210b403085c90b8e172c1e98b5d0b36160c5bb85531d022d9422584510ae22db45ba8b2303720a148f250fd8cda00bc00d85c90b8e172c7c2904916460f4c2c1857116ba0ffc5b250fb81d2039457f50f18b8e172c23084cea1c7437c33680710b921dcc07f82af162600ec5c382d30282058c56990e3026e3d4c31f90e900ee03a42cf8b72a1d319b4017801b0b92172c1e9859f16be10245b950e385a602d405481b7177a2d541728b24970f171c5c350df895e19b40388021004e0ac415490df21c2036409f815ea1c3171c2e5846113b9437e25790dd8c06432e29d9034a04b03a4888466d80360ac47a2866c948f17242e390cb204a12d452350cb8b92171c2e584b10972287a7efc523145919b6336859f150119b6157801b219e050453482d30b921dcc53780ff005e171c2e58a6d1fbe0f4c2c1859b035604dc53d8553150e19b41fd8fbb14fa15c4538828503ae087a7efc2b121963f7a867c5c7061e29da865c125005e006c2e485cb07aa027c53d842514c93f7e2e482b1003600bc01080270b960aa486583d514f6106c2128a7f14ca11347ef809ea197299c53680ed08ae180c29b8a850ea614843808689035e0744090902495fb10740c48afca18b47dc2d4826ea17f0f345ae50b78062007c9004fe580aa3f92858c5c90b960f32857ca9716b23d3420e8b5aa15703a47c2880b16151636140858ca1433f8c701909980220fa2849c345069224ba847c11902fd421e18582fa9a230074849447d88d212d423e46a58d4a3442841c08b011e43ea65accb50fb53f2e13f862c82db10dc90f416b82d605b47e54d0d811e023415f8f5a995332a4686507d8cd6) (ReplayFast.packedGroup 6 0x322a539d06918e929be2708a6b98ee299e0d48c788b170e94643800d074609ec077843100ce196480586d30d52162c2a9855918fa2dfc63d91bb14cb47dc63f4a47991628c464849d5990627460a7815316fa101464749a998f206a48da8c7693470ecc0194971829e320a49ec559074a10fc1f745679f0239522b0c5670ac124ce19e809b0349195606c8cf90caa446a494c92918ae100c787492987f60ffc635488f93aa341a3fac93d13520d0c4b4473992c627441a189a286a3192c49d835112e5192e1a483451261096649e8349068a24ca120c88f1251085649c835112e1064607281ce827f473c6a54125824a356420f8c8c824b109420d8c8a804b00940928a6d024a04fc0ad8a93160104fe57a8125804a0ac4157812505a6433c33f859f055e171c09282d3061e2ab409f8a95004a433c3018b4b03222b240a890cb170d06463f5864b0d12062401f85c70b9606ac5a88f150a36133c5c3413f855e049416980250481049601282af042a01b42cf8a47151e433c5408a6901da06ac092815d14ce0b948a581010e7229e4532866704b2098c7f08a7314de076454d823f085a10cc535813f03822a12092c2af004a2a3c5238a690b3e2a0486787f5042a01b409285b10b6e181415882a902b20bfc53f8571218a08a40c88031085a0fe253fc5b10b6e291c1578025151e433c3fa815905fe29a42cf8a81042a01b409282b114fa10c40c88215004a2a3c532859f15021fd40368a9d038e04fc226841d14fd06460d580ed0b96022c12c866d032229cc0c08a6b010e04247e9862d0cd20a043438a8703a23d2c2908a84951f1fd40ab8215151e18145518f13218e09ba551c215151e1fd40ad8a470b3e01b409286030b6216dc30285b505620bfc7a2804904de06948ee8a9d038e04fc22684ea953b180c2e38b20951f01345474a478fea00940a88aa48feb167c301853b153a009430185c90fea2a0c2cf853b1502291c7ef47f582aa171c1578215061e0bac54990c70fe92a4e2cf90dc94e3114c5384a8f8b924242538ce230aee00c41fc4215804a08545388b1b02aa053c5548ac32296431c5494215804a08545518a8f154b054c53b4a8f804a171c2e58a83151e2772551c21502a22a3c0a78a9da06a2d32547c06b0c0614ec29a8461038a04fa3fec1ab093e04ea351c4310a46100422f4215842a009430185c70b961a8c3fe8a6914ca452c53381591506167c29d89dc8ffb0854351815502b6167c86e87f5953e2b4c8a58ab88d4700942d885b705620abc18090cf152a2b248a58aad0cff012c7a24215842a00942d885b7055e0c04120d0c7219d085610a82590b361fd42cf802504821a8c33f42418c0629a45398a810482021c076843502b22e6454e8a828d470124814467f8b9216cc2d885c70af2160a120ca6914e62a0453381ab010e03b421a821b820218b210ac59b004a431c5434025824a171c157821b004a0964120830f05a6085417282e70cfe03942cf859b0d462ef43fac27d050a2cd2351c0e500c22c5c56186a316462ca404381ab1ea6359a351c5cb15861ce47e98aa915ba0644336467f84820abc2e3830f042a0b94169802504b2086c5788aef04fa2ef4074867e842b09042e382af042a054c3518abf02b22a940808af7036e1fd418782d30b3e166c57f90fb160a10d454d46a38fea021c120821502a6009410d803b00c20a7407286a3159606b413f859b158e2b5c21a8ff31ff201dc4058403159a3f9456746a381ca086c3fa81d9048208540ac81ab0ffa2abc13f808700c2167c2cd8ab7157610d435147fd8356039410d87f503b2021c2db85b1055e171c120830f042a054c182806d05a60094045803b00c204942e481010e72199c7a986270c7e0e8c03b85830b3e166c1128571006601543fe8b5316ee2d9421f8a9a8ffb202c2018b588feb16dc2d882af0b8e0904187821502a60c140ac82d3004a096410d803b0b922b145558af10e7203947a9863f00ee160c2cf85711662100c5974215855e171c120830f05a6009412c821b00e204942e58aa3154e057c336818103221fd456f8ac516662bc410a85230b3e2cc23fac02500e2171c1578241043609641878aa3154e057c2e581250cda064416981d90fea2bdc55f87fd15b11fd601280710b8e0abc120821b04b20c3c5518aa702be172c092866d0322060416987f515962b8c5aa82150a46167c5a947f58436076401280710b8e0abc120815f0b9604943368191061e0b4c3fa8ad315d61ff65478fd28feb086c0ec802500e2057c2e581250cda06443fe8abd047e1aac38287f48ffb06b401280710b8e0abc120815f0b960494336819103020c3c1698603156a1ff434386690276167c54e4ab5835a086c0ec82af0b8e090418782d30a36148c523813b0cce3f8411f859f15d12a9e169814b05d62a945558aaf1552039413f8bbc95470abc2e38241061e0b4c0128259043601c4301811f02be366c03582eb027e2a8c81a90e10a752a8e5808b33164a039413e8bbc9537021c7e54a8f8cce3f8411f4a8ba07a2dca120caf501ca086c0128259165a07642cf859b16962d3c12086391f0a202c2018a8b1689090614086a104812a2e7f28b468cff167c57f4025843600ec1578aa30cfe115c07480770c7219940128a950b8e0c3c54d82d315122a9c0a98a8f0e72)))) (q (q (ReplayFast.packedGroup 6 0x4ec64881c70ead2af6069822703be31ec6418abd0afe0c3a55ecb7d190608dc64083950eaf3ae463c413b991212946498553034e0b4c09d866f0dd61d5c1f78073001a0044316828705022af4642503981a641fa24bc4f5092d2bbe21f843b15dd1d5e25283ec82670b4c7898c7f0502021c069822703be31ec00e822d01823d145be8757087e04ca75ccb7d01ca32140d380d300c23ae4169877f1e2608b463d8c7f0ae215ac11b8c891926320421f8aeb1ff23e1420190298b3e323275ccb7d01ca321406a8a891fbe31ec11b8c811906166c6498fed191215c475c4fed834e0a1c21f8fe1094a32440e08c77238e3f96042862c9fc3380c5cc8087001a31fc1f7855323ed3f7e5be80e501a6077c92c91ed1912154c2b58c93087e3a048e08c869f97321c645841b19193f0e5be8c85070e09e4072877f1f8631ea7e0cf2d18f53e06789808718fd3dd62ce8c809e870b4c1134c2b9e4a0946394800504a104ce2b88c888047079c63f808703be31ec63a8f43052e129464881c703aa154c5448071169e324c21f80231856322c0998c8d01f631e464082370ead30ae11281e703d20a5c0e384dd185613841cb402398f631d424f8c8f094a32440ea802900460364223844d191a322c0998627954a2df2099c3a900ce00ec82e862f0dc604cc3134b4f8ad6079c63f81df18f600c4014802324b63224252849f1922323c7a581c7169e2bb407e4f4383ce31fc0ef8c7b006200a4011828119263ce47a58c91094a32242bb925a9e730a046498275190215ac5a74e238386051a55ecabd18fd366e13c82871902324c07d844920d5364e7898c7e9acf1a8c63c4d598d461c143374d07851616a41168ae318f531ae13b8bb6894f0a5c07c8c7903562c5c7998f451d6a321c00e8c91074a08a42528553094e04ea62bcd171e712ede2cd8c80970f154c1488c7f010e0a2c64082991926018c13991ef0e521c7c341858f01ae034c305860d1922146428d8c79070e074a5bbc31302e52dd60db806305ae2dcc7f98ff70d2e003c10f4b738012002c9494b6d84d608dc43c4b57870e1ca4341900b0da20b4c1759147215a31d41888c770c5a064407f8b0685eb06ac0d68c7505ea32125aac27505452d3e07d8c8d16aa036c07b8b7d01f6323463c8b4f18fa030c5b68c8916ae08a25b6cc7901ee2df40d5808700c203ec64680db018a03042018735094a3e1464886390c863fe4394870515d60a046428c930c32413428c4b57806203141fc4b55885e10c45a9cc8b233632225a7c087035609f41198bbd0eae4b241698433086a320c6428c9119262d361ca87d8969312945374b43835e31e2599c4331e852cc61928b90965f03e47f48c7b165b08c4591c59f1901242e37f86fd0cd2242a590c57123720fe258bc019017a3d1258ac06901ee0362588cc791136018403880db191e059c17582e718fa321414181ad0e5200048124b0f88061014646852f191d2c261888b07830205fa582c1ad04f21ca2575c08704fe3fca44dc89b15fa2baa57fcc8b192615a48cd4afd82a6320a44dc15111352bde13b827d190241d463f4aed88921864297851891372a2457b8c8d1136321417882f715da322421f86df0536324a57bc43115e310bc577ca7919112bae2168a8902ce0bbc17182e7190a226c6468431086a3224649889d8ad2349a44dcc79191e2bac07d80f919022df40b3838705d60c1c1858c7d046a228c44e84bb11352bae0a1806b05a6323c544897116fa059c17582ef05c631f45758c8915db0eec79b4aeb815a02e42168405086e10fc6458c930122036414a828f18fe32040ed823515d3085c7e0807a95cb0edc79b4ae384662b8664182eb18f92b761d991bc95b701b45448f2d00ea31ec01a81df007a00cc1d98c8695b3320c1758c7495af06ac0a88c74959f2b5c5678c8095af44dc8e74ad38b36324a567cacf035625c463a4acf9596019c044842f01da1ca437e8aa501da1a8c6474acb84e609d413b827b18fe31f47ba8c92958f09dc218806701de11542278c911916022463c81af1fe61b945638ac988022a9a563ceb3158b129424d8c75158705446474a93990208dc077827b05450d361a6845e94df051c63a472f9eae03147a246df887a2a4c64846afa4ca3ccc64346ab81d201e22c6c0ef08bd162e5238c7d03be03bc36f86fd0e5e1b9438f843f00ce100c22f834d0aa647dc8f68c7f052e47bc64281b718ea08ac280c2eb19050d36201843f0e6241741f6858b191614045378c90854b09d404391bb0d563f8436986af0ca216341a682a4957f0a04922457985120ad42e18255157e2e4463e8c7b0b7e16ec62d80d5089e112c2268c93191215e4648911b0ab20dfc642860d0fea234c4ba83050466053c5be4abf89ba2f8255ecf1315770b9464143a7874e44d46434787810e1e1a55bc2d3156b31fc557d1b318ed268e02d8a89034e06bc0d681ab035232446428c7518ee111c297806b011a044c28c91b50c2e137c1788f4f1345087610e89b51fa200041284aab846208d463d8b7d1553291c8548c8c948f156421f80ef15462df4641815b191e31e435184010dfe1b941f583ed07460ea424d8a46954f323c552c15b19052a8e0778285046a2a7620187a6952710dc2188c8b191a024475a4a8f84ee01947da4a7f8002002c8904a799e9a) (ReplayFast.packedGroup 6 0x18c5a785770cde18e47fc86e10cca04dc00480111a0e324c5388c8908621cc4575855314c919be5a78a891016321c1d98077080632242b883f48aef06dc0318b4f0002001c001803b026e31ec33786690b521bac2a98731191215dc6498d07886a0a1c7f94ad7990a06b463c4ac588a603341478b1500321ef2283c49d00ca02240d784330a462d3c13b850687db31f40eb8c89002e1a7434b8fbb0dd60fb456b8ac519212b5e3b58c8d154e2d3c63e8c8903ae005c34e87051acd0fb621f82850ab2019463c893d07de0fb4643800d009e341c648876b191a2d3c200900b15ae323a683cc79035e3fcc06d8f44976f00f41d2843f07fa154c1f586eb0c86167c81b8c80965f039403b4b2d9686100c5a7843f00ce0a0404380bb0e5219647a986390dd62cbc596855918fa16a43bb8c7b05a600ec03c8d0718ea129484c8e92965b021c140843f00ce2d3c32c86eb0e5218e42018b2c965f019c5a786590dd61ca431c84030aa62cb682c87308ed71dac5534879810e3ed23b5c0f9088e0f746448069019a42a463d876b190244dc58b8c8701b241ac1d283fd051e31f46498b2f1bfd1dae79990a901f2111c1ee8c8900d2033464383a507fa1dac645809101b2320c5658c7901d60a7463d814f18ea06ac24f8af1087e324c14c829518fa09ac118887895e3380c1f4476b87ba322464383fd159631e40758089086e320c0a78c750356127c850464f876e0ebc7e543dda1ca0edc1d78c87024a439407c8d1682770334139827b162a3202066c13b16fa03341ee8c8d0182320c0ad8c8f226a101c643413b819a0f74646813b191203542048aee819b0f7464680cd02762bc2066c3dd191a069c63c80cd190a070c0df81c718ea471c648864f191e127409c8bb70cdd193e3278626819b0f746468b4f165a1dac63c80cd18fa01940d382831e5a31d40e28b3319213cb60668c7d00ca0f746468b4f0ed6069c1418ff30d2e0b5c10f800f0c591dae09d8c8901aa022464583b71ead193e1ee8c8d169e033463e864f010a00040048c77037a06fc63a8c850ed644ba635c643176f1c143a9464f819a31f47968c9318d63cb464983dd191a2d3c59680cd18fa069c3278235176d3cb61ee8c8d169e04ec64480cd18fa01940d380d5050a3fcc7fc880b15dd35665698c80969f03b463c4b2d8aa604ec64480d507ed129e8e78c8a82770f7464680cd18fa01940d3813b18ea070c0de81c5190a31dc6488c790506021407684a716fa100c59944a7827631d40a884a68ffb0fec87a44a787ba323409d8c7518f207146488521191e14e4200849b13d104ee1ee8c8d0862033463e81a718f203b409d84a51922071c0e08c8518ee471c14182d71fc904ee1ee8c8d18f210c4076873516fa2a9c63c83dd191a03b46ac80cd18fa1ff409d84a695ff25c45be43dd98f2033463e859f190209dc07580cd18fa2bfc6488ac1169e02140048c77037a06fc63a8c851e5a0b5c1ee4aff95fe071463a4aff838231dc0e38c85019a31f416b902b07bb1a641ee4ac1887a2bfc64443dd990a033463e8ac116fa42a463d8b2d07b92d3e5608b7d019a31f403281a701763d4c4b88c75169e32440e381c1190a40ac63b4b4f95822df463c80cd18fa3cb48e381bf190a2d3c7094f2d95822df40d38139169f12745534b2182b6323a560c0cd18fa01940d38ac1190a06fc0e38c7918ee324407280851642322457f859f07e232046438277046a00f47eb4aff888210e457f4b21958232140df8c77010a071c64881c318ea033463e81a7087a12945e88b2295832c8c5908c7518f203940de8c77010a071464880cd18fa08d40668c7d050601940d38599214a324c56086ac9643033463e8b21046a2c8a590c0cd18fa069c96480e716452bbe8688c86957b47cc12948938c7201ea253c2d71909128e1888172828b03ac63c413b834e070c0df81c718ea471c2518c908267039c79640cd826603345be8501094d0336066813318f2039403081c51922070c642813b034e01d43208ff90d6605147898c7f214a2bac64084410866324c2ce8c8c828b140409940cd8266034c06680c7151200ec01e8c7b190e077c11482270bda0bcc0a28adc8eaf2aec64246af8ae208a2099c133154a1aba099cc7918ea2df409d80e50266324c81c81df18f600ec03a86390c8219943598757190a42945db4757834e06fc5a791c7027104ce5be8aef026600ec7ef8c7a826704ec09980e5034e1d5c03a800923e91d5e030813b034e03940998ff11fae31dc14381bf19091abe2538a8902c20b8417686af07762c82357c161191e31d425382d318f204ec644849f0ffa19bc3758757192210f428f86af0a7222ea3abc4a705c20b9409d80d303821d5c0f3926a8eaf070463b8c8518fe0cc41898892894f034c11380c1211104ee2538c7512e204ea253c757094e04ea3abc0d3044e00740608f450275129e3ab85530ad615c46498c89087e030489a8c8705a631e455e8c8d094e32147f68eb981d62c8a55ec43f074a03b41fd8fed07d6321437381bf038e3d4c8e38e9319211d5e06080d3236d04ee0698b7d027647b41168c7b15c631d464182e50ead04ee5be8061034e154c2b585711926322421f813b18ea070c0de81c5190a31dc6488c79050e183404280e50cad04ee2b58c930ae2322421f8b7d157a)) (q (ReplayFast.packedGroup 6 0x324c14c822f058611d408e42c5805a0b1414b85739576089a162cb53190a15ac16282a71912324c2b1c43f07e701fc63a8085036203fc058862c858b0a9c6448c93087e01fc63a81b1010a018c05880ff05a6091464081451e26194463f867316ed0a9e03f8c75072e01fc63a83f30d3231f464182d7190a19e45be863d0ae6154c1698063016200bc00d8021004e0334544869d054e320439b8395191a0e041bc8b4f0c1617a416285630ad21714649811b18ee021432b42a78162051431e85730aa619e45be82350f0e31fc03f8c7507e60b5c64282d3151e0a9c0428385155d0a9e0a28a8f054e002c96886b08d3b0a341498c8118fe051411a87868d3315c42b94679805e006c3974649818a3d5a31ec02f085a3d5a314c07f18ea008401380cd21f203ec642906b05ae31f22b9c02f07e90fce1f98451192201fc63a842d037211146468b4f01fe02c42258c8b011218b21f9c02f1ead01e603c8005042d0e5e0d58c7886371a643964245851600b47a1423f85a608aa08bc6790d52076c11f407f805e01fc649811715ee091403f8c93051e320414c8c7d06360a6c64281450162320c0a78b7d13a201ec31e8c78863708d457f411780fe324c08b81151512158203fc31b048a044c63b8085022e04540588a8900fe3204145839707e615cc7a88c888ae731f4032843f0ca2151e5a7902887e70e5c122807f19020a2c63e8065022631dc18d808501621a9c328897116fa039463c4397822631dc122807f19020a34642828918fe0c4c18d80ff049f19cc0b9407f80fe31f40168115022e2a2464182eb045615bc7aa407f848a030c00d824f046a2aac5be807f191105be0a2855902de2aa463d424f805e093c21a843f191a3cdc644424f80ca051418d8245022631dc0428117022a02c4017900b0d663eec1278c85214a31e2127c0d7052631fc0ed8017049e322218dc11314d5093e54483f2848b045c08a802f15120914127831a8663322c2a9919a849f0e5c649824f004e0084066824501b2036c1988c7d022631dc0588559087e151a1cbc397048a19246428117022a00bc54483570aa615cc6448629049e009c01080cd048a036406d833118fa044c63b80b1086e151e53389d51e210e5e12780270042033412280d901b61924642833118fa01940898c77010a02c407f802f005a186464881b50832322c21c91e50176402c356866b1f761fc4188825318fe3ee41698379070a3dfc1538c80849f091408b8115005e2a24127831b87e63222127c0270042033412280d901b61924642833118fa01940898c77010a02c407f824f19262aac21f8c8118f206a464180bb221a19ac251424f804e091401080cd01b219246428117022a2a242b0839718fe165c08a81170ac200bc01686150b8a094c127854706360ac42a58270872f00bc0898115022e09140138021019a0364544833118fa158456480db0c9232140328c77010a02c411e83970c3232440da86590df21d44314c41919150e5e0668397074f0b9c64142458c9232141988c7d00ca044c63b8085022a02c4062842d16a618a434e824519122b0c5558c81190644341ca8f5b0569091634e833118fa2d4c3148c7f03b610b40628649190a01940898c77010a02c407f84510896114c6488c8b192606d432c82450df20c443f483a716fa08d4641910d19011a7608981170d3a3224228844b09d91a7675c8c8d066231f45a9862918fe10b4032811318ee0214058869d1587324c22a844f1922322c0da83a9082f196437c84168d3b076c216811318ee02c400b85590d3a1e1c37581b5158632441d4844d19153ae65a9862918fe10b40628649190a0cc463e811318ee02c401384451ffe111c6448c93192215640da878696a72d3c6468eb918f118a63248c850c52320c17389a88c5318a4226802d17c2094a561c42d07d61cc42008ac316f918a60898c77010a02c4216833118fa019405d866b0c52324c7f986e501fe00b4645825306221fc46488451191215641d489d507d518a607f802d08aa324431487f095932b24648843d15ef496c6444ac9a4b63224518843719151d5e0108027019a036c5a780d908923232353c43f08762d4a324c11318ee06cc1a0833118fa0454016864918fe076c189823f01fe41f4353464984a649a412743318a020cc2314c31104a50cc60168226816302c4139802d044e02c41988c93050e1d5a1a9c40315922df2198c0b104e600b483f40b3a4d20d4c19840b184e60084013802d019a31f413b827d190231fc058906f049d02c663e827d18fe09cc0168253050a324c2278c8b08a632241d484551922008457b8c8d04fa31fc13b8c810506321405980b101fe00bc00d802706220b14192831b18ee1fc433a841b190e192463d81d70c5200ec89b8b7c95ef0a1464980cd08922bda7f2c1bb13520b9c6424fdf80620fd23dec1af166508960ea8031003a154c7ef82d3044a31f43de8285043e2df47e886391e6e32345a7880b2092321c63d854f1f8d3f7e01680cd028d3f2e1c0860b0b1d3f0621a843f087632346448c8b01221cda1aac60b18f206ac16980db017a320414c80cd00e203f464182e5190a366c1c383550d9e15ac7fc8f2da3da3f026ffc1ab01fe000c8e38b07206529c60db8ff900c62d3c5758c7f0c720024394828318fa15ac8fb4a65836e) (q (ReplayFast.packedGroup 6 0x8605380cd00420a3c84240a7802e00a400c802b0122322c21b8c890ad2497203fc0ad016e03340368c7d0e662f2c11a801505a6321403d87d90c7e0e1434481d30a3601fa010cc7916fa3204010842d019a03640538c7d015202c41aa915b085a033428c40ff85c2320a058cb7d00423f0a054cc7916fa10b406680210c321464066915a814f00840668bcb190a456c03fc619085a1462010c299053631f45e58c84802f0a9c644801718ee008421e843702e63242010cc79004205bc0538c91022e091403f8c75016203fc0d58fe2804309140108c7d014e324400b8c7700fe31d405880ff09c2322c04480a90236324c14d8c85036e419a08dc01718ee029c64884e1191609140108c7d054e32242ac90728153035c12280a7192201fc63a80ff01522d3c0a28c8d190218a409e86670dea046a122c02118fa029c64882a7191209145a78145022e323464080d70c520a3c1448c9318fe156439692cd0235091603f8c75072e008463e82a719120b146428245051a0a4c14d8c8118fe324c04381db0ab22aac9374245848a01fc63a802118fa093c64182d3058a32141538c89093e323c0538c9100c602c40668ff30cb23fe436982d5063609446408b4d072a3f2c6494251846a094218dc02118fa005c63b807f18ea018c05887871e4a31fc0eb8325236631ec8ea83851f6e320216ac20f07ca01ec31342c580fe31d40108c7d05ae093e03f8c75016203fc122862c8043029c6488021052231fc04380b1051632040a2807f18ea018c14b8c85036e196437c811b802e31dc1538c8909c21f946454021802e31dc08d802f00360084013802d1512089c1148565113109160538c91002e31dc044817389c2322a08bc021004e033406d8b4f01b2111c64640a7805a029c63e8117052e3d0c0538c7d022e0a5c03f8c7503720a9c64484a5002e31dc05880ff02e63fdc0438b3118fd05ce0168244822f029c63e802d190a045c0b9814519020a2c122c2c50aa608a20b9cc85054e322407f807f18ea045c7498669014e31f40dc84a500c602c47fb8aeb18fe0a440b74117814e31f41228c81028a0b4c03f8c75037200b41158b87044d029e0b98c81054e32241278c930ab20b5403f8c750372129400b8c770162033408b8087014e2dcc63f8b7505a632146418395064a0de216ac2a7191201fc63a80ff05120a3463f8c8505ae0c6c749411782e632042a38116849f05cc640807f18ea06e41538c89094a02c407f828f0eae3f8c0b7c01718ee00b4043816f18fd05ce03f8c7503720a9c64484a5016203fc0a28c79049e324c7f1802d010e31fc0b98f94849f051403f8c7503720a9c64484a50162004e2ac8aab002505ce00b8c77054e322403f8c7501fe0c441928c8505ae3a4c33b914682df05f4129411780fe31d405881b9054e322425280ff1fc5004e8ac801307dd005e1538c8900fe31d40588085049e32040a28017192210f44d74017802e324c1538c89022e10c408ec5991919045e00b8c9302de321430c824f1902045c066814500fe31d40d8808500c602c407f86510ce6047416984a307050476042811d18fa01fc63a81b1049e32040a281730aa60a9c64480b101fe3fdc64189b5093e08d4647825182b62df20b7c24f1902047463e807f18ea0b5c0b7424f802e324c08e8c7d00fe31d40d88085054e322405880ff0042009c066828f0eae093c06c80fb191a10c464189af0c5a324416982d7169a3212127c017192601fc63a81b1010a0a9c6448063016210b42278455089219646458c91191a1bac1284173802e324c03f8c75036202141538c8900c602c46408145049e19643758173089e11542248c8b19223234128c3a9094a0d4c1f44173854e322403f8c75019a005c6498c81022e05cc08e8c7d05ae32141288c91094a009c01080d9028a06c4058808500c6093c32c8721122a182c2844251804e008486980d8849f01fc63a811d18fa05cc16b8c85022e005c64982a71912008401380cd085a10f406c90d3192105ce6408117023a31f41538c8900fe31d40b78c8502e61b7c5be873318f105ce640816f190a051400b8c9300fe31d40d88085054e322405880ff0042009c0668ff7094a127c6488c8f1e962bb455280fc82df045c0a2811d18fa0fcc1538c8900fe31d40108027019a10b421880d9191a03e45be8bcb18f1045e00b8c93023a31f403f8c75036203fc14d8295190a31fc189811702e5005e08e8c7d00fe31d40d88085054e32240588559087e005c1278c81028a05bc2b18b7d05ae1a74642424f802e0a9c644811d18fa01fc63a81b101fe0a241468c7f190a0c4c16b874f049e1a5200bc2a71912047463e855900fe31d407f8021004e033431e801701b62d3c0a282c501b2323464082d7088e110c6428c831922322c1ca90bd20c1005e1538c89087e047463e807f18ea06c404280630162402c7dd82d519022aac0b7801704a22df216ac07f18ea047463e856319060b5c64282a7191210fc0d880b1010a018c805871f0c7a156406682d48ac70a9c2b18c888c7b0a9c644843f023a31f42ac807f18ea06c404280b101fe0b4c31682c5854e322403f8c7501fe008401380cd01b62d3c06c8c8d088e110c64887f71915047601682c5023a051404e8c80823b05a4162811d005a08fc1f9411d854e322403f802d087e) (ReplayFast.packedGroup 6 0x6dc7f986e507d61d1c20283ff1922323c6438b0f0bfe4a6a0b9c0ff191a01b4066844501b200ac2b890b2822f03fc646806d019a045c64884470f42036208bc0ff191a017c2cc8c93168609ec1d484370112051409d8b7d00c2005c0668ff30dca045c3a3824f07dd045e13d814502762df403091550c72154c79640ff80be04ec5be8a89022e322421880ff0aa615ac2b78565192609ec0b9823d046e31ec641858b1faa1dfc175858f190a0b8463a860d0b8a06dc648862f09ba322a11ec14502762df415380070e621ba435982a282e710c409d8b7d0806051431c86430dc21c141a640ff822e322402f829d02762df406691ed18f600ec11b82a70c821acc5498229047a48da02fcc8101fe017c63e828b022f15c40b9405f9646323464080ff00de0334162805f086a10bc6498c8b051e024406c405f99022b4c640805f022e31fc13e8b23191a2d3c09d8b7d00c20a2408b8c7f03b6320402f80b70b362afc64942c5822e31fc13e813b16fa320c5918c8d169e320407f805f00c210b422884531922324c1448fe5037231d2144c0872421045e09d8b7d0512320c1198c7b164632345a78c8101fe01bc03080cd20e2045c0ff84510896114c1ca8c871922322c6498c79190a10240448285035a2cca144cb23191a2d3c64080ff00de017c0668c83058a41c4144842d08a2112c2298c7b1922322c64981d70112498c1428fbb05aa3c92162cc83164632345a78c8101fe01bc02f813b16fa01840668c7f010e09f434986971f760b143d080d9085a11448058c9105ab3f949288c74858b31fc0438b4f02762df4030828f051a324c6428ad71a0d0a265918c8d190203fc03780cd20e207fc22584a681ff167c07f426f85a626a463a40ff9912017c09d8b7d191a03fc645905d0dc61bd43f2425795d61a5c39640ff81fe0334048906b18fa3234644813b16fa166c649828505aa08cc63d8257055e2e6c7bf425782762df42cd8c93191a0a1416a823318f62a2408b8c7f165a324412b860904c23eac518425782762df414282d5046631ec08b8c7f165a134c648411785124a1a07fcc8900be04ec5be8a8904ae181c08b82c50b36167c6498c8d05ca31f406890c504de15bc2bd82f5191611346488b2d18fe15e407f85c485eb04ec5be8b4f20ba1b9437f841b190e0f342458d67191d0b96216813b16fa0a1416a823318f6095463f81db157d0b5609d8b7d169e2a72162c2af022d09be7898faf04dd045e02f859b192604ec5be859f191a100c5a78b81085a018416a8c7d058a31ec641839518f2321408b81ad1e2631fc7c28ff915d50b5609d8b7d080610b41428c83072a31e464281ad0c5e322c2268c910ea618348318702858b41442d442579512095c1628b8084af017c2168a890b36324c304825704c231fc63d81d9157d0b168898c82854f100c355405fa052166c649805f18fa156464485532336322c20d8fad190d017e814855323ee31fc066859b19260a041459237054e322409d8b7d085a2d3c2018b2d1922113464583a902762df42d48c7b00760a2c11481d50eee018454488af15c631d4641805f1e36137c63b42a7851605ca0f5c1eb0451093e56c8b48848b03e462b423f84f63fca09dc23f049e324c09d8c890c9e0e4209dc13b19022b2c4b88c75047e323463c8b4f154e003621881ab0802127c122800d2141093e09d8c81159608fc6468b4f18f225c463a81ab00c610d41278c89154a323c351849f121509162008244849f0a9c641824f18fa29e409d8c81047e32344b88c7518f2141c590424f8ae246e41fb413b962e093c649813b1905093e11f8c8d18f20334562824f19122b3c645413b962e44dc643897118ea056c647813b093e127464482a787ba324209dc23f191a323c2038c790a4610d45a7897118ea06ac4f4853907ba322456783a515e2322c226813a847f2c8c11f825181f2346211fcacb028a1664649897118ea31e43b58c91088206ac6448f3b094a00740278e03190e24f41d28c7d07de154c11f8fe0849f113c1478b14848b06ac24f8af080f3322463e807918f609146498aa307da2df203cc27700ce2d3c21680c5002e03345238c93089e11546458c9101120ea41a98b4320161ca47f98fbb0c721b941f48b4905a601e47f48b7c848b09dc2278c8b08aa32441a98089169e10b45638b7d00762d0c329423d992611546488067169e10b40f38c7f04ea2d0c43c41739fbe1aba0b7cc8302de3204145827f010e0bd407282d300da0334175811718ea32340b98b991536471c04690950e6e2eca0b9c0fb051603342168fc120d6029c649416f84fe08f404382f501ca0b4c0368061002e033414e816f046e320c63d8b5703be10b40b9825100ee0914643805b049d0946216806d002e00d401e8c87049f269c7618c8b086e32220b9c3870c7205cc3668311228d09161ff8ac1191232442b890ea82e7005c06686390c7e1b3434490ad03222c1c63b416f85ea0b4c6408145002e033455d8c85070e05cc0b78c8305d60bb41708c7515b637fc8fa4173990a31fc0468c7717720c4c3c7416f85ea0b4c0a2801706220afc8a386cf0da23fe47f58adb05f231d209ec77701f6323408dcc83022f0b4c17582e505da0b8463a8a65190902c663a81b714e502a61d7839080ff0a2c2b9402198f22df4010807f1ee9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ea003c00b00be31d400980db018a04ec5be8061046a08cc6408c7b190603ec1ca8c8d18f206ac00487291fe618e4372880b0162321c00380030c5a083c398800e8013017c63a8c790356021c0428ab7001102c600980db018a04ec5be880b00ee01ae6438403001f4344644400b80be31d400980db018a04ec5be8061190a06dc0058c8101f632340358c7d05ae2ef40078c7a80d7002c640806b190a01e609d8b7d1f5e31ec01d8013027a017c63a80fb191a06dc06d806120323c4c0f48c7f0ade2bac7fc866e801701ac09d8b7d001608dc11a807918f6077c63e400b8026036c09d8b7d00be31d464281b700164b2463e400b80d604ec5be800b007631ec037c1df002601b606182268017017c63a8c85036e04ec5be80610026036c7eb806b190a017c63a80130186021c000800b18fe01b463d81e100f201bc31c8fd1014e1dfc63e40a785ae085a03cc013018604ec5be8235044e31f2037c01301b604ec03a8b7c80db01ac02f8c75190a04ec5be823700da31f416b878c80db3e04035cc8500d631f4036808518ee0224645808718fe2a248fb8c830aca17b417084e30b8901b6169805f18ea06dc00980db02762df403087291fe61a0c334806d00be31d40db801301b604ec5be8061002e033464680fb18f232047e983871c0e31dc584819080db04ec009845701fa04ec08d8b7c80d70b4c02f8c75190a06dc00980db018a04ec5be806125922ef411a8c7b190203ec646800f80121ca47f9862d0c721a5c001800f101601dc10f8c870806154c79e8c888013004c07d8c8d00be31d406d813b16fa021c0048c7f026e07fc7a98c870c7e202a02fc017019a051c570806b00be3224009813b00da01e407e406d80d6320413b813b16fa08d402f8c89002e03340a3889b0026036c4ea862480d7005c066814700d60e9c642406b80be322400b80cd028e226c169806b18fa01b42ac8ad280db004c06d813b16fa0a0c5de8c7b18f206b40308e81190e07fc12b8c7e80d7005c0668501028d017e57e8017019a051c44d82d30026036c062813b16fa2a2402f8c8d01f631e40b38c8105d60b9c17782e318fa3214693823504ee06b42a9821c80bf005c06681470026031409d8a8900be324c0b382ef05c6227202fc06b00be3202035c13b16fa323c2068017019a051c00980db018a02fc05e8a8918f2059c29182ef05c62c4469383bb0c720894019803500ed017e09d845700260a7407e401380263224035805f08a22d0c648405f82762df402f806d18fa08d413b81451d8201bc6468013191204ec5be805f00da31f411a80a715dd01ae0378c8d00d6004c644805f00da31f413b813b16fa08d40a280b1190e00f4204865314fe022419840b1802632241d7801319123d5c0098c890896322c04483f50aa602c2053c03d08121aaa037c5990026322407f8c930026322422280cd00de029c56b91c918fe01b463e806b00be09dc09d8b7d046a490c34940a7814e322c04480b10026322407fc5531b7d02c6035805f00da31f413b813b16fa08d40a280611855029e009811680d7004c644806b192610ec53c406b81fe324402f806d18fa09dc0a2813b16fa08d403580b1190a004c644806f014e3d2a07fc05f00da31f413b814502762df411a806b016232140098c8900de03342198441087232346498c8b05363f9a035c017019a03fa009c017019a01ac05b801301ff226c0a3406b802e033403582d314de0e5c07f406b80da31f40358c8d00f204ec5be805f046a09dc07f81450c4a0ffc6438405191e2ef463d89a318f103fe0368c7d00d6323403c805f04ee04ec5be8235028a005c0668013028e0b4c10e40798ab20052009c06b191a004c00ac5991925004e03c855302762df402f806d18fa31d40358c8d04ee08d40a280cd0f4e10fc0098405002a1e1c2528c8f18fe324429784470a324724362407980be01b463e827702762df411a814500c201e46498559087e20246154079823a01ae1ec805f00da31f413b813b16fa08d40a280cd154601e42018431192603fc63f808f052a03640358c75072e1d8c0b740ff80da31f409d8b7d00be08d413b8431028a100c31285531546324c1ec807901fe321414d8173072e31d488a808d18ee06d464881db8c320d5a0b9c06d18fa021c218813b16fa100c02f8277046a05140b7c06102dd03fe0368c7d03b6021c218813b16fa100c02f8277046a051403080ff02df1ca444940ff82762df4201805f00da31f413b8235028a2ba40db826e80db017c036829901fe0a742d041179e9a322207fc0ff20b6322207fc06d052231fc14c8c9301fe10fc14b8c8500be051409d8b7d00c2045c1528c7a822f077c8e040ff82762df464383ff01fe01b4148805f053a045c3b78b6d18f5045e09d8b7d00da0a4463f8297190a05bc63c40ff80da0a64649843f052231fc0438297190a09cc02f814502762df42a98223022e322c78e8c87007a0e941ff80ff229d045e6498c7f010e0a7409d8b7d075203fc45783ff190e4704135888081ff154c21f814502762df4030823718f6320c8e08c8707fe2edc1f58c8f0dca054c7f981b718e901b6036805f028a04ec5be8061019a2a2407f8c8d1fce322c04481731912045c21b83a9046e166463d8c83192647b47ea877f05d60b84176827b0aa615946428c750b8a) (ReplayFast.packedGroup 6 0x3bc66740e181c2038c74e4649875e192236acdef1b32452c66b46d3809a3d1406191ed03be4152368c1ab036e37f2367c083011232aa366c33506511ac6043808301123332357c12d09291aae2e286a788ea1a9a354c4f701691a9e2398032832348840c88c9d084a36da21ac43508bd1a8e026820082230444385469d8e161fb42a8469b8b02211234cc30b0bce489a34bc05304010f7e23185a0836714244ca8074836306cc0d881ab036e36f20d9c3df035206cc6ba43df9aca3582053c1b705ae0f7c0534695811e1e52191c1bf0646423a349cbe10a0101b60368f448d23168430d80f91b9119e622a85a08a1713bc28584e880eb00e407280748cef021c13a8ff28cdf0d7c007440f89663dac376840e8ccf23b4803465d867a21ca10fc21f0715196e0af8f4501ee03e475e46598c3e1c9c27d8cea8caf0d14319418d9c623a7c1188e628127024c0c6465393e24902327c23502d918f6045826a86ff311c1bf463387161d14807462f845247dc145826a8c5300bc00f81308c4f189c343429780fe0a5c18d405b80b6153c82046278cd20d52312cf670fd90af61a182bc8c1b07346b945ed8b82088a2d1d08f1efa05fa2c7c6071dfe15422c5c63319cd15e64208121131509fe141827f1c9515de0c18d728ae70d143aa4023878e008a1a8c3510e7115be2de85b70b862af22b2c1151c45158e0f384ea8abf3d347ab84510a0104b6093812d00650e560d48394895312cc254455b83523aea09ec03d0279029e14180a6801b03b4006454781da1a8a0bbc02d02ed0ab619d82ac862316cc188420388621ff20f2c1e50405151606e8f20833f0abc0cf451189363ada284c1831d4d141e1838efa890717c4241450189e245da271c0f522a5129e046897880d301a46f544a38ba6156a0bbc01b02ed0d2e0d9834a8907173c32d444b8672238a1f9c4f31b390fb61998cbe87bb13cc3c243a783fa08040f08dba872f015c7cb439581be41921aac1b11f050d4e03181b720150d3602a83b107a10cc60708fb4863716ec3b641bb8376183432b406f80de24a4202840107fa3152037c06f0636102c2038c5e86373c142068c5080df01bc7834313a5163b62188c5b90b8202fa17ac29704590bbe1d783d085db0f0c4df42eb89fe3642172c5910ef10b8e1a08ee885c340443ce42d9861a3afa16ac51522350b161b28398854b0cec804429b839a32d214cc5e107ca157a14ac5d9068a409c946861085234924879849283bb13dc19d91ad03b90a2608f8d5484fb17fc75f426f89ea136a12bc5cb234901be0378f16849f2f3485c4079867201e211fc2311eb908f62a28252844f09c413583351f29089682983ba84470bfc180829703d5087e36a82da843b12e43ce4219868a40120d1c1c70c32115428c84f303460cec0d285990b3635b210bc4690ba6461a0d1c29b038e186427981a302f20dfa0ffc1ab03a1068e0d18f7b253107ee2b58f0283d317742d1855c83cf05fc0e084e4832348846d4417387763d5a0b7c297220105b645983c7115502b626287170e321b8434383e9016e02b40e84145a16a187a09ec40b1d2a3fec597413b8206197208ec08902d9046e03082d8822f42341ab832881ff0ce47de40cd80a2417a05fc3bb07e902e60a182bf17b502d619e81a0816313d429d40af8ae2466a03fc5bb0b860bfa03cc2af073101be494840918c101ae19d833302fd017e28889e101b1008e090927f090500860e38518802f17042dc82fc802b03ac11f40139ac6061464b400f86760e72005c1bf0339001e0769116800b01544d34003800a0b4c0038c7d00be31d4001801300163ebc63d8f391b25002e09d80030016004a002c13b0006004c002800b990203f413d8014800b001c63e800300be31d4009800f190a001463f8f3918f6077c03f4005801e32140038c7d000a017c63a813b16fa004c06d801703ce002c63b8ff1006a00ec63d825503f5003e00980fb191a001c63e800500be31d409d8b7d000602e405a80db050e15dc64980750c7229c4954400ba3ba3ddc279893280130c3c2ff815e800f001c00140058006001463e800784ee0a146ac4005800602e400980bd02762df40668005190a09e46cd8c81191a046c03c4005800602e40034003800604ec005801301fa00146458009022d001602f8c75027610ec21c80048017000c0048c890026031406180cd01f63f04646842f1926322c1db90da8013017c63a813b086210fc21e8c8d000b324c0108c908007002c0028c7d0006001e55d805f18ea004c06d80c302762df4113822d1f6231ec11b8c8101f615c46468c791912008c39a400380be31d41cb800b000a31f4003805f18ea004c06d813b16fa01847eb8003007618b463d82d300dd001e043808518fe2cc463b4005800e004c06d80091902003c1c28f63000e004c06d813b16fa01d403580010009003e003800b00be31d40078397000901ae02f839718e900160048c81000e017c63a801301b6031409d8b7d00c21ca47f98fd717a218e434b800500f608641f2855307ee3222007c05f18ea004c06d813b16fa021c04280af18fe31dc348869a8013001c005805f18ea004c06d813b16fa31e40d5869b19060b4c1ca8009010e021455a400980be31d40098c79035603ec64680db018a04ec5be80610e523f5c31c803d00d6)) (q (ReplayFast.packedGroup 6 0x83c7128d81068215e451489e322ea283c26b82991cc6161429586208d2705141f985d50bea1d0c384885510a2286442d447f8baa17d43a18fa30d510fce0f485d50bea1d0c7d19213023e2b120f4c2bd1f4a07cc2ea85f50e863e8c909874d0dba05142f883f303d211fc73b8a171f1e2f24474857b06860a7418788b7045615e46c78335097f431c138447f828a17542fa874303d20fcc7d281f30e12219442a84bf08fe216a0f4c3f3057a051415c85d50bea1d0438886bf0e921cac3a18fa30be221043498a2f13ee3ca42bd88c7149618dc1078d8107ca0a641a08a51243607a2349c5d50bea1d2c39381cd18ce2e8c675852909f61a4c4c148418baa17d43a587270e821afc42d886510a212e47c4857b09f620644378e250d2621021f9c1450baa17d43a18fa307e61aa64358e7714390fce0a282bd10d6291451b81cd09722e8c5ef89a0857b0af42ea85f50e961c9c3a4872b138e273c4e084b90af626dc45089d31f120a6410784fb09fe16145548bd313b10af60a288490baa0ae480b811f024248bc4de414595b617542fa87430d9205147d18be70d5205a415e833d15a605e44d04145828a2b842ea8adb0bea1d0c38483f30baa17d43a18fa317ce1d3436e87090d920cf425f8fa503e62e4c23f8f9f132511fe234847f1ed10fce5178a1913ed05162ea8adb0bea1d0c3848ae1148a28dc8d5811f097e3da43a587270e823cc419e8add0846149427d84f307ba0fcc30485b102892b866da8fdb14392b7652d8a3718a6291256cc7430e122b6256dc33d13822b6c56989ce95b717544e384b90be61d0c3848fdb137a2b6650c89b688ff11fc1e1853d0aa12b5e8638c0495a717246014acf9dc6167c74f4acba1061e547ee80d89593458c3104ac78b7a3e542b7861c8f67181c3d9498992f612ec4c44ac58be20b72547d0c7226e09c21a3c57b0bdd0b761878a8e826b0d1c09a82dc951f13d42648a8f09310eae2368a2b07552b0e27f8f8893cf22044f386378baa1f5431b823113bd2b063bb8f030b41294e3bb822d1e06294a55ac23515692afe2948918948f0c1c7df443581de10d227cc0dd09f105de01781768d9f0214367456f864215ba2b2c2f10ac905ae042816a847f09dc11f4a1380c23f5a253c195094d0476033811c8237039c08d48a586722292405c0eb1609001e0d78006865b0cb440547f799ea1fda4f3c34311cd1e764f3841901aa4684523433181060cc23a8c75109761304509437186e60dc43ce4ab782ca2adc7114abd8ba617544a84abb948a0b36166886a956f059c0858164956b09dc7804a679bea32c42128df082f705ec5334a71867229c40cf47f597c213a212cc2590fe91eae28b85008e2b1eac38a41bb888206ea337c2af0cdd2abe53882689557279c8c84aa9a3fe277a553c1750a1a051235ac6b50d7e3db2552c4ef0ac511f66bb812108fa1aea02fc3750bd613d428984c900bd0d2e1a58e8c9547496c876861a953b03cc87f4a9b8bd60c1c17e437586ea165492b4a939b0a44e2547cf1902cd2a2606191528cc704b43314a7f923212fc4834a79839a14a2539ca3117c129c685d826c917f345445f4a6f89fe33aa535c28b1e35144e2f583770a2527c667589f11f1d299e35384ec94cb13bc3044a35946a290c8d58a1a80ff01fc0f54a47875611344f34a0982c205940258f3a93d3319c4fb49e788da13c44f0c563021a13aa4eac0c119c91cce2e5873285cf057c173816693a3007c20c436da1160bf211ec29304790dae1b5836d01b126d628c81c109d526be6518492849f11b412749a9838e03624d3d23308aa1de2161c2c31749093e2e5824e934707344cac4ff05c11d463a889e683bb47f40ee91a68e731ce45c249798a2e2e340df83aa92e30d7c19985eb24661de467191ae927b172c72449298bd648cc18382d50a2e1e1c7df490b8d8a160a47dc4fb05c111c6238849291db26144dc8343128d238e7028d5f1c1d22ae45588e3083a106c66c48e39d9e109466e48ab99be3b8420f8ed08a27144c30f489d9b1a0f4244dc7d90601226647d84b911f11f7607980a28d2b1f7434a46ab8fba1aaa353c7dd0d4d1abe3ee86ae872f1f741cb412d8fba04b20eec7dd03b9017e3ee805e91271f747f340058fba001243cc7dd15b919563ee865490171f7482747fd8fba45e23fbc7dd14110da63ee83688fe31f7467c44a78fba129a1adc7dd06b51fa63ee8d688fb31f746e747a78fba33da3d0c7dd23911e763ee91d28f2b1f74837478f8fba3d2a3c6c7dd21f11e1e3ee8f7e81b31f7406c40338fba00ca238c7dd08e11e162868c6c8eff14347848c5b09d11c360908e8488fb1c3423e47658eca306c051476d8fba17ac30f83771ad11dae89684e88ec707cc22542a586ca0a923abc2531f2a0a4c30e475586720e823a8c4b513e5136e278850d09b51d3e286861a8e8f0ffc73947459db6398c2ac8eea8e7313ec8d3473588ae3dca399c46d0b891cbe1ff8e0a8e5b0844050472189e2463a19bc33722fd068621883e8833b06843e6819c8e3f0cf413442e189720b8238cc1af03a11c0e7448da08df313248d146eb8dd638b237ac5e50c011bb67168e170dd7156471946e9846e3042371c5c5064e3de22b7c2930add1b7e71085ff1c4d038e0718187030a346a071c003030632e2070c0e119be) (ReplayFast.packedGroup 6 0x142a33cc59b0ef10e6635f83990c4a058c2f882b3226a376a283d0791e16139a1ccc6bf1ece2794111816305ba0aac11482e30c0e0e4c4ba859f0a6e3c2c55242e38b922992111c16305ba46bc47491d682c715ec0b182e305ba088c162c3070ea909be1d084c904de0ccc57b8f0b1c35088e16e8a4702c60b7435f83a1058a0e641cf82230ed2141a111c5c90aa21ecc2df85c1029a088a283c5c9091a12140ae854921dd0e660b182dd0d7e0b142dc8551091a1da46fd839e85e314642ba8678858b0b740b186bf17560e6455541638be20b740b186bf06760b1404b416385ba058c19c8269060e23a403c83590f15058e16e86bf0732291c0b185c90aa216fc2e085b9044644e42c783a082c717c416e86bf07320bc426785071ece05fc2a486250786172424187690be6058c3a187090f6a1f8c87786e908ce11ec43d47b5a13a25b42338ad887330ccc1ac83988ed33ccc56e436186b23ba2178c36105e2172416e85510b8216e43a785bf09de3bfc89c830704451d3e1998c5c8a1729942778333156d0bc6178836186762b4a178c2dd148e1ed489a862505ba17241838a6506663d9c283839f02ba05fc1b082f105ee447400c91151782142a35fc30705b90b8e19d876085bb0b8c3b482dc8cdf19bc176c5f1012d0b8e1768819129a15ec1768819129617d43a086bf028a0b8c40c82ed120d0b8e3a782e313bd206641b84b5098220644a148379032062c41b48198af60bb4474822b028a2bf42ea82b9202e04842f88819104e0abc22583d7109a226257ec5d50572405c09081450b92209c46dc33914c9226626786e885db0bb407f814485db0bb458383f3898623f2176c8db11020bb457e891911fa15ec3bb85d50be61d0c7d192130fba11741f98923104e083c0c4859f19910bb657e82ed11322bf4261891885db23f446d85f911021d243788145160e1d0435f857b0baa4b0408f8923041e277c1a0839d12220bb43d94b0792322bf627a814515fa2c1619c92a695ff167c6ea4afd828a172427a92091baa09bc2238d1f15ef13245554af19c6230f411b8e9e95df423c4b64aed911e44e40ae4aeba18e44dc1354ae98c0e09c2571ce291cb208c474b4ae1839a0fca544ca8904a52b7689b8de32269260e4c18851136e18344fb4765814624543b24adb878e241a56cc47b120d23ae4758e289593166403747898dd21e22562c7fd0d5528662cd8a18957f41dc6dd4ab79dfe158c0bf80d508312aa61818c0b046230a250cc59901fa1fc2410cf611591207e41088231432207a553cf4f2251292e8f98756945f030c1548293155d12c6258894e8f0b03ec232413f985a04fc3c249fd93ce27f2511c58f0aa202343fe497392e6265c0e6883e943f329c6858002840b3cd4102861c854f00ec15343438a261fc210ac343212608524e9cbed15551ed648a83de8e5f1ed495684090e5d08be06b822e9397287c4e589d2943f3bbc62184051de5278e6ab8bbe9397102c1fe8c44933f31644cf8ef108023bba4cfc3fd080e3bda065c3bb0196349a4aecbe313c637c2365c0d70d950f062dd85b907810d0e4cf89cb0686257250ac01f006202443554a11a08e09a24f3c3c7143d278e1ff8df28eff1dfc5f149d398960ffc77c496d99fe139a4b2c3c7142925662a7858292a7367c76482d71cc124fe1ff8e40918b24fc46283ff08123bda49fcef11886100c777413f8812100c7554125824a04fc6a4473799de1cda49ac5410aa1231662283fb18911aa64628c04875b0eb435448d39cf639d41fd8e7e918f007c1fa48c59cba100c73046e98dd22f3c5ff82351c4d1ba672b86e91c3922fe1e6806e916b231445a88bf11a51dfe3bf8df49083135c5208a270966280a3a3c747108115b655b839a82e715b40b948b784aa2842450cbf917fa0fec5fb4841981e30241fd8c0a8e8f1d1c20484031ce11d1e3a38e788f0b309c1fd8c2883a703940e9431386261e149598c3a8f2743ac8ec87988d531aa476947858f260fec61a477f881237c23a7c94d116e083c51146a9987a0ffc76d440f878e103a349cbdd17dd18de1e383e5081d04be1e5812f0e4115de28985eb09de1e14286874f0ed6113c20c877f005e05fa295c5eb0e9d13ae23683ab076213aa10ec2371425051610e8145127e0b7441b8cfb12da403c3a18fa30d921d3436e847f126a236c19a8257129a062c260894488ff339c2bb9006843b051449f82dd106e256410e895287e7130c2948f6f1e5d08760e684b9043a1d2c393852912890b760a282dd19f625b44a988f3129a12d48bd87430e1228644a242dd828a254c2e98959097217cc3a18709128a0b7450c894c85bb05144a9894512b204ac2e984b90be61d2c39387490de23e2427d84ff12da1c842d383c3137e259215ecd1f0efe36142dd8aa68533241c4888a1911f907a64138121120d051615c85d5028a405c08f81e9053217c4413812105ba241a0f4c1450baa0af42fa87430e823e8c35f89e703d20a642e488fe857b0a642ea89c111e626f425a8ad90be50a6614c81450baa17d43a18fa30e821afc4f388f4853305142ea85f517f623d43a587271232209c0e688fd09862afa0f4c91d028b175415e85f50e821afc3a4872b0e863e8c0a285f105723e9490981f303d20fcc23f85c90d2639dc474857b061e22dc1158a230c6e))) (q (q (ReplayFast.packedGroup 6 0xd0414e867d24d209c40b480928657154c2c1431f825e051218ac1ed158d0c2627883aa860b13bc29d41bb850e06ea175c0ed0f7905ee1578a70818f031c0bd42e386ca2a6a16ec9710df50b362ec82ea85270ffc5af423d94d60c120bbc5a50c3505d6260818a825f05d4097817704430d9477441778be204bc0ba8017052617c400b8221033e3c4c225821722ca03d486b81770d8a08f4606422184420a4e2c88582844340c4157916507be11841b4890a842f0d7c77441778be2160a097c12f002e296a097c12f02ea067c10b8177055e088c774834105260e0c1be858519de1682097c12f042f05d410b80ff002e29141668a1c842f05d42259031055e3ba41a0837d0b0a16841ef8461013e0d6c00e88a483e324ac28c4177833e0abc19c8177001e0d041498363170a2b2c27d8461246905de27b8339033e3ba475f83412002459c39c4175802e2472097c17907ba39b427d85b7170a0d041954129a0a61ee200bc57b03e236d416e82170bd607c400b876102ee481409787fd14461ccc1e487d8802f085c16e83750bd607c42e4817705aa4a0400b8a230b1e00640948175032a036403e805c802f005c0f8821705ba0dd45fd88e90bd60b542e492811a3e0b8c1bb822109e61394109922309d21a9c2cc859b009e129a171c21705ba31a4110c4fb044217c44ee85f90e961c9c48c8f8911f908860f8821705ba17ac289920b0a1a1fa210bc2ed03e308841628221042e0b8c0f8805f05b90b8e3f784bb0fbd088616e821703e2088400b82e306120be449a85510a7e0c0a17cc3cb0792121417c43098ff61f443ef8ae10f050be62f585c90fb215242e242e383e20b7410b826f0bd6172415f906d08da30843998cc5158a14fc1e58302844307c410b801705ba132402f808f011641b43d8826b053a022c04685f90e9a1b743e487d10f062e0c347838e83e308840f882c5983e27a2110c21703e2172427a84af044245d41374221920623f20f8c017090617cc3a58727044207c4162842313b221d41848a50858b120c2f9874b0e4e0b143a486f114be28144df8a5083e3088410b81f1090617cc3a18fa30cce26b20f8c21703e215442df86f883e3085c1e483cb04ae13d42e482dd240a0b8c3fe80330ed207c2110c4830be6085c00b83150a7e0c7c11082f907861e743904221862a14fc2a0822105ba085c686830304420b7468683150a7e150410b83cb07310c562a8831f0786005c24185f307e60be63a686dd0e961c9c3a486f10e861b247d1898308ce0be418a89bf133611fc432446793822b0c4e343f38aa2085c1e4822117420b7468683351422092c1ccc03309e20b8a18fc2170442172427a91750532085a18ac74d0dba1d0c3648fa310de11fc4d242f990b611fc4c94299899209ba110c017090617cc3a58727042e23d411082f905310c0e096872085f314fc2a085bf0f62198a110c017090617cc47a874b0e4e088414cc8fd12322b0c14c42e382fa13aa110c55109060b8a0f8c2bf099213d423684eb0e660c7c0f8822105f23c6c0b242e3842e13247d6922d078617cc3a486f111fa248c4888f2307ca109c67842c5946627144f98a7910bd0a6647c882314f2243210bc4d705c6085c16e85eb002e0b142fc874b0e9a1c9c36e8577142e27c442a421785ba0b8c10b85771801085e2e482dd05320b8c18a82170bf21d0c3a087090606174c2348f690786154429e862a862b0cd465b8c6d09aa45d2171c2e3062a300450784b9142d0c56241801705c617d43a58727062a0b145078a29142e29bc42a431589060b8c2fa874b0e4e0c0c18a818b10e90c560c5886515862142181c18b10b50b8e2418299002e172417185f50e823cc41818c95095e13bc3a888df07322622181c2e3096a120c00b85f50e823cc418189c1095e13bc18a875107331e447d34315896a25f2181c2990b923252171c29905c60cd42418017062a15442c7853d02d20c0c162898b0b1628a2181c5f30e820b1410b858b073211a43154217860615e410b431585320b8c19a8607002e0fcc14c82e3066a181c24185f30e9a1b7400b82c5131628a414c8573204e13ec14e853709c6374418a43f389060f0c2f987430e121b2423d8f69058a119c2d683030732141c0b488e08733062c42f4303831620f2162c849031626f214cc2c5053215dc16e42c594fe0b0e47e8adb05850a6647b84830be61d0c3848298858717e43a18709120e464c41342b381ae3e2a155c30315522fe20b1c5bf0bd9005e16e80170ef20d942cd8eec802f058c157801684df2aac8c88e1b07621e7200bc017055609bc57f816284df23dc00b41638be2025c16e82c5002e0b740b1826f05570fcc48c426f860e09ba0b1c2dd02c6088e19d8fce82c717c400b89dd05ba005c3a784af060e3f3c303853b141244e40a08eff0d3a163c7998166802f0b7400b82a505da005e2bd801681a3362434e401782c60abc16e816304460c1c155855101a2005c1c98fbc85570c1c63782b30fba0a7489a8fad05561234576882685573b6c61e88fd08062b3a111c163055e058c16e867904460b0c35f839902c61f7416e85c90be223a415585510452167c2e085b91c7202fc89c8483099e142c352814900de23f2285c5f30e861c2440f42c38d7e0e640b182dd0b9223a41558551045216fc2dc853f0586) (ReplayFast.packedGroup 6 0x397a347c68f018a1be48688e5a8df706247e48df88df300dc7308409180a1b1607886bf884a330235cc41b1cbd1a3e01b8e610d5239741fd8e5b01e21a3c660469d82a2361a2b0c56f09ba1584869468f806e3984062841d198e397a2d4c04f083a397c1d88a61079e1234692443f8816101472d80a91cb90a860c281c8806f00dc2cc8e66839313846e340fb8b5205346c3403781f2301407a8cc1006e036c0e4869d245201dc34e8e5d087e1a3c73280fb1c9e09ec07c8c0500c203d466080831bae036c31c82a10e5206a46e3469d8392396c07a867919811a3e6eb81af01ea330407c8c05088203ec72781c91cb601844028ff90cae48a433ccf4d0ccf107c72f46578a8a3012150c1c91cb603d4660841f03cb138472f41c981f6393c13d80f9180a018407a8cc1006e020c6eb80db16360fc472e843f03ca398c2028b2f0c7218ec320880b0e52191c3598e59035e06a40d58e651b8e361c32b8e17213607246c782a08caf044c07c80c1017a1d9c2b282f710f2137c7a741e587e2397421f80fb1c9e09ec07c8c0500c203d466080831bae036c0f286510c8e195c3f586639a4a123422746578106301401b8d8f142507966eb80fb01f22c6c0d781ad035206ac7328e591b8e361c29791b513aa135426f90ef029a0dbc89c893303ca194e6c788808c7b178c3cc91010c3918ce37e845a8c5707dc0fc8ac48b9b06b43944595849209b2175c27505d512d607290c288fb22fc4fd444f8a9e0f32214c8390242253a1dec49b07790efe01c9024877b0ff428886e70e36131a1a5c44713510bee043910885b707cc00b42678bb60b6c6c58f9284b7096c03c423d8b0208f400b8a02847b160411e8a0284c30e34539423d802615ec13087431f46099c0f982cb056e23f411e926884cf153c0f980130b02025c2bd8267107626044c281ef0e863e8c168811f02421c844bd426783e6004c2bd8267052b160450142679b06280435c9003130d09862fa900f0ba2280212dcee9061d08f62708be0841313fc14a42078b72170411e89b082d7039403d40918122154479991370b4102468548f470b41004e362860b012217247a68261006200bc1d883bf077a15440b5858103e6113468f84e109a6145c2868db522ea4a9c86a8f590f2a096c00983750bd647b42e282b7040e08240aa815b0e4227743528beb0cb9082616982fb02a20524137888f13ba3b2c69f834b1b99081e50c925680271b143b782c9028e051418785c5025a197430985a1215232cc476922912ba0b5c009416b8aa2099c0fb8261077a00bc63486210c3e2f842cc8f950b3617346da816b07ae3fa46dd80c1152d05ae2c08ee9061e05145f08f4d02d60c4c476416b8aa215ec3b78be103e616041d18f4d118a081c104842902d608d44ff898113da3a8c754849b241d08264588811112222a40a2847d01fe229a0b5c06103e610a410682350412083c7508ea51d4620ac496803d086203a40b586c6885301847288e6b1cde3934043827505d63762130c2610831099e7d58d1f04c328c42278620840f3d346228067006215442bd8c4d04c231a4310859517c2081c2cc8f950b36301c62488c51832309413b808705d62f92130cc4d1e9a311403385810aa215ec04b8261171e41dc87b80a521763124462825d122a30645f28c4f010e0baa130c429188508fe0338089086e3fca0ebc1d7047e08c4806416f83f605ba096c607096a25544b3894707ca222c19c830f067a160c130812d1c5a099c72e858b09c62b02133c233046230dc89b8e9a825b25544b383e506720c3c44582610f7e12e42a88ecd0a7e0f1c4a7812d0f65098613082670ede153c74d8cdb1cba3b3411a8425186e42a476c45ed82563ea22ecc0c301820de22e7c56923b116a633286e1094a10f484c86608b4b00f403b89f501ca377a2c8ce7b0462390a1ddc3bb1545163e441888482df3e1c0b787988b173c4c3bb826a8aef030c882457385ea3c0c7c345418bce180229ec441087e3b7229bd0eb23b2186a289c3f51db5142e72e843d1cc9141e6df83f723b231ca275ca1f19520fec071c0e31b86038c6568d0e899312cc69144c1a3ee08a478680c3155d0ca68fb80ab0651017602e8550897315040fb8550896b43ac8cd83f507721392254c46d0b962f3465d44a789521d72242c04d02a2226a02ec05d0ff9119e233886c88ff170c5774467824228821bec1df06f90fce09088b887a72424090882880ff179c2e3807f05f50eae25e85d707ca13fc383439988ba34521c7ce3b1c7a100c45043638bd60d8a125c24b1f890df66e285a90b410d8e1b7877a863f023c31e42e1809e0f4a077c0ef01ce30ea149c29316cd0a260188bc684af401c1448e54843307f40974093863e04bc00b82570432024c4e78a3714b621ac522836f039a23ec6344093802e04bc4e782e110d6024c52242e1802e209448b89a3121d086600b812f063e095c4e7821910d628dc52d8a450bd6073425c865305c1086680787411e6208641b18973132e26544c8421990c2215c10c883e84af0df400b8a37123a21ac5da833504ae28721bec017063e0df451b880314b621ac5da805f14390df62e7837d002e17d4435838386c626821bec12f002e273a1b1c7430e9a3e8c36486dd08fd024e0e6865713420afc0e683350b9e403c3198bc90e86)) (q (ReplayFast.packedGroup 6 0x4ac87f816b883e3302087c001131903ce00090d71cba1234731848f00b22c6c67785771b92224c7328e5f093618243e68cc1006e02567a28c04806f10148118544801b1674727400587e23972000c427198203c460280f31c9e00147328dd7006e3984347800d1c96000412e8d8f18d605aa006c061010e0baa000c427198203c4602806101e6393c0028e651bae06bc01b8e610a4210cc00085c10b7a170c06d80c3163607b412686e30642371c72c8085070e3d7a002c0010d1e00dc7308dd7022a001472d800d180a169401e86390ce2068c6e38095084a394c0b98cc0812b06146608dd70346371c0c18d250002043c0028e5b0ac200dc04a8e610836397c1db855f0cd9068e0028e5b006e398427086b8830b001472d80371bae398415086b8812b001472d80371cc21b1404a8dc70302001472d80011bae045434780371cc230142d2803d084a18e47298cc10ce205ce0798e4f070e39642b281710212361a04ac0051cb600046eb81150b8216f42e1868f006e398406d80c31636003460280610b4a10947fc8cc101e6026c72786e309c2392c72f842f0ced003600286571cb500160008dd7022a1a3c01b8e6101b6001460280f701e2013c7278cc10106003473190e71cba019c2188173030a055c692803f012a191438387291cb209ec0d18e66830b375c0028c05009e03c4660800d1cc605cc07b8e4f00021a3c01b8e6101b6030406181850aca0c8c6c38dc720ae16a20c2ce4f1bae39641cf884282e706040c281891b8e34942468b8a801b001460280f11982375c01b8e61001a0a8439c400d800a30140788cc1006e39840b98117001905ce01b8e611bae000408a8523000a30140788b511981045e20e83b11cbd04560d681ab1cb215946c3400d81e2330400085bd0b8602f458d8041007e385c692810f00d100166eb800d1b0e06ac0308001006e398406d90e71cba10c422f80f300aa393c08b8ff90cee392c0f681150112021472f8dc70232001208ac0011bae439c72e845f01e6393c030800d1b0e06ac01b8e610862036c02a81171ff219dc72581150ade396208bc071000200dc73082a703c646fa08ac0711bae439c72e845f01e6393c01b8e6108620184347880b0c720a9c2a789fa801b01846eb80010d1e00dc73080db0182159408a81471cb20b040068d250072439c03b8e5d0c7210c422f80f3000a393c72f80891015003600080c1022a051c16082bf0aca39646eb80371cc205349268e631cbe0224217800d03022aac3f6400d835a00dc7308f150c661a1c727858d01e63302000c5691cb6072c7318649180a198c6608dd7006e398429180f31c9e018408b868f01b6030405e8b1b02e63974218845b1cce09ec21a800d204a1bf46c38001007200ec40587290ece349470b8e590352042c17b8dc70766137c1cb445b806e39840b98e5d0862198c66081cb1cc619246028dd701e6393c08b868f018a116c59780010c66396430c8305004118ce030880b0c65116e01b8e6102e6397421881cb1cc619246028dd70c861c1422d45698396398c3248c050cc633046eb80371cc2148c0798e4f022e1a3c2b085a50c861c1421a841b1cce397c1db856921d9198e33181168c9300dc73080f119821cc433d86491cb919ee0788cc11bae072c7318117006e398420e8e5f09c2371c0c281a90cf614240b88d2502121d4233dc67b0e0a151a3aac49f0ea305246c3465781e2195c6604731884a396a0e5c11703963304331c0371cc2107472f84251e16396a22fc427198107961ca841d03ca371a213c037069b109c73041cb82e6397408b868f006e398406d80f101e630142b08e5b03960a9c03b80390cc5072e01b8e61022e05cc72e85611cb610c434780db0c72190432186b30e0a117c28d8dd701e6393c07880371cc210c4033868f01b61c1c72c87311cce072c72f834d0a9e005c2c0875a839709ec033915503961ffc4fd874f8a9e363a398c61913a91c1e1a0838710160e7c3e5456181e2301472e868f01b600f403b86391ff200dc7308dd701e6393c218806701b62c6c20d8e5f09c2371c04281a91016005433b8e591cce15847254173822e031458d81728caf00dc2128e6082e705cc8754117822e00dc7308e650a42375a08bc0371cc2045c6608739006e39840628425198e396a2c6c68f1ff2151208bc58d1cba399408b8e651cbe02246eb80f31c9e019c01b8e610d1e195c1758e4a8caf03cc07880371cc2030c32b82a704ba4582153cc051b1e0a9c70b46578c861c1432b4117806e3984219868f01b6045c22f46578d1e00dc730843301b6117a08bcdd701e2301401b8e610d1e036c37f86e5000e03cc72780f1180a00dc73080c5163609e413d82751cb2399c72584190f2e48ec01883a3142a097c7ca87310c2a154c08b458d9cca1c1c2c68e5f076e195c66080f30e9d195e73287070b1a397c1db8657180a03dc3a7ce4f04f62a847334657806e3984219868f01b6443c34785448b1b00dc73084330d1e163437f8ff90e9e393c07980f70cae33023a7c0371cc209ec73380a92449163634780371cc2107466080f30b1a393a383c0371cc239942198707198203c40798e4f0e9e30146eb80371cc21a3c06d800780c21bfc37e8ff9000e000403b474f8d1e00dc2c68e608e73107472f4707806e398437cc41d1e9a) (q (ReplayFast.packedGroup 6 0x404f80ad8302375c0088d251cc602b46e381032182197c09e40ad833202b47308e630a3a03a46eb81af01da0744346870502ca1d4a074c0dd198210540568e6101d206041eb40e9980a03a40c940ad81ba33040008443015a06040a440ad89c239942218e631bae106428f80111a4a0e8c1d883b71cb6397423c83fd093602b206ecdd701ba39940e48dd7002234940c48103035204f432f80f30271037620a80dd0022349473180df035e062428f834d03a204ec3438e5b0dca144409540dd980a03740c9ce631cbe00446928c050072064c5488e608327110c6028cc71cc6004469280391cb6102c03b86390dc21444085418788ca05ce27a83cc82e30ec45d741658802042e7a68e5c8213000489a40759bae01c672e844300022c6c0848071180a3a442328e650216330402480a104220f5a038c4430022349400080e500e218fc344807503020624660814993a2027a03ac4430002119428d852f03a206bc732407181ca0044692803900e201d403b922907622dfc0b94109802234946e38103030606a40798109180a03940088d251b8e06a40c184430002410c0e841099b8e110c00880011d221194732853102123304024819d013d04e60088d250306040c73181392182301409d8e5a827b00446928103035219d40b8413b8762013c5d74139802234940728e950276399472d90e71cba10142ad412b95ca3972086c0eb2101042e28d8dd7010610f403380111a4a00040d780df0312430c0e882730d0e224c33481bd1b0e129448041098022349428d8103036a061c6eb839501e71a143398170812b361c080866080a3126c252869d1cc5010e20e83cf00aa330201bc6b91cc1004602180111cb603cc01b8e5d088a3d5c01b8e5d0022014402180950772468c31440f381e6398207dc41b1cc1016601e8b2e806f00dc00880511c3500de0088e5b0086000487f8cc10cce000402190ff19820f640288e63012a146c02c8d87093e00dc2858dd70392189c1ca405980a2398c0088e5b07fa052460285450c721b842888e6509c2079201bc04300a2398c0088e5b07fa025428d849f21ea1b9c7a9871b06aa131c6e38093021a1c2a008c0511cc6010c04a851b000203ec72e8067002239842718cc10106016472f8437021204e4602854501ba00dc31c863f0936127c3448e651b0e111c0e28dd713c60e546e3808d234203641b582730b9a3962084c0fb1cba004473080511cc6101403d40598022398407d8e5d00a2398c7998c05080a01440088e611e66301402184e3198203ec72e80591cc6151431c863f0cca1a2438d810908ee04c4085810d1b0e371c24f83548213014473180950a36131424d8e6509c204aa008c0fb1cba01447318043000210c420081090dfe1bf47fc90ff1982151460281491b0e375c24f81ab002104ae0f18dc6821303ec72e80511cc6151c6eb40fb81f60fc473040fb81f61be4660405180a204248258e5a821303ec66081090ccd045e2cf8e4e82133d3402840fb8002010c87f405181f639840288e5b091a014472d80430002454c6b88117198103ee02180fb1cb6123431240fb812a375c2978e6502ae30140728e5d07fe00f403b80fb0c7101460798043963602540218cc100020144396407b9e663012021c0950302146c0218e5b027a30146eb81091cc2059406e854500f618fc73286890e3104260848dc7032604f460280431cb6025427b81ed1cc6123409541ed83020fc472e84050e7d04266eb813d180a010c72d8059012a146c1ca86871ff219a42a281650212398c2028e5d1e7e15ec1774109812a12342978d711cca05341d78d871cba04243304165a46a439c354413d8086396c09cc00102ae05240b2412ba54e0f3205bce6704f6393a021c04301be375a021c095016e361c02181810a36375c0d58b50816f04e405b8d87027a04ac0f2cdc7012a146c20585450c7e1a240f1c3951bad04f605b8d870302375c20f8e5f0292301409e819989c2399205bc0b7093e078a05bc0950302066437380b703c719e472e41998302025428d868903fe375a05bc3a507fa010c28d83e9016e2d446eb41738b3e363a09cc14d1cc50046370866507d2004409c407b8a8a18fc34481e4800f1d4c0d780ed0dfe1c040038ff90d12151403d8f8503a6330414f8e171fde393a087c001002a09e4733878f1cb103ce000810e812b0664000817302ae02540798629029a361c0f18f371cba48a44f784a51b9239920f1c1990002025487f8e5b0d7e39820ccc1e3012a396c0f68e6103321afa0f6c1e303da06660cc819b219107b604a8e5b1982000420f8cef0aee224c72f41e382e603cc26741cb85721ad490941739cc603cc4ee80951cb600047a4817303c6398433f841b1cbe11346ab851882e739942f88e63012a396c0008dd70a3e0ef42bf8e5d07ea0fdc300801f01aa179c7a28bbe812b000402c81731cba072c73181ed1cca126c04a41ed839603cc73189dd02e639740f18e61080227bc3aa854113c5078e7a48575038a28220e5c0f3099e068e2c083cc830b160c2cf874e812b27bc202809482e703cc02c90cc82cb44d40b2412b82923012079c12b01e639740b98f4d0a0105ce8738e1a81e704ac73180f31cc210046eb852313ed04ae2468e5b01e63984000812b021f43fc35f40f381e6396c0878e5f0002) (ReplayFast.packedGroup 6 0x23041f288b080f722d4456407784661baa03ac825122e0734478407182f213cc8ba84ab0b6e0b547418d7f06e101662538c5280ab073492085f9068219643a54051841e0002021c12110c100e67a2801b009600de7118160802338dc620400d89aa31b2003c2411bdd001622a81da8003375c0088d25000200140d7800d1cc20d340768521198200dc72d9153030207443438669000e397401c8094800f0034730834d198200dc72d800122a60154050833d000e397c1d780430ec20f4201cc00d1cc2397401c86a9080201c201cc0071cbe0ea47fc86e5001a398407680111a4a0684028888d180900de0038e5f01f600360068059000e397c01b8e5b002234940238005035e107c66080391cba01d411f86e51ff20f1c03b8eb300a2301201cc00116363cdc00f90d7013e1f34601400d8022349401b8e5b008e00346e38103030601ec091400d801a00dc72d80071cbe2c6c01c841f198202d407280eb180a393c5ce8265015902d601c800d016a361c0a8800d0a6201640088d25006e396c02380071cbe001421c81af09f6022460280611fe63fe403b84e5245211cc79b40b58072146c02c80111a4a00dc72d8047000e397c0028439035e0224000810119a2107c7f181811982129472e870f1e6d02b60ca86308073003402c80111a4a00dc72d8047000e397c0028439035e022405680b5198202dc01c8c0500c23fcc7fc8077245211141fb857f099d02de0728ad6816b00dc72d80070ccd02b600887208073001c72f90c708423302006ce63016e1c5c0088d25000e397c00280371cb602b46e38089087206bc02c8039180a11e428f80011636003407484c507fa02d2074c4fb000e2c6c24d91b51cba111479b83f70772150c54940b7800e397c04480371cb6001421c81af00b200e4602800116361b8428880b59cba107c86b80e9198102b60818183218201ee5d6850880a30144002407182a2398a02cc59f0b3202da01bc011006e3ccc0ae403787e2397479980371b8e01640038e5f07523ccc60280e500c2001421c81af0112105a02cc1bd011a000413980d90892399c13d8116806f301407280111a4a018401b80071cbe001421c81af011206cc284866b0ce202ec34181cf053e045a01bc0111a4a06040c484e3198100160038e5f000a10dc72e843b0b9e399a006c01102c1001601b8e65000a00340388e60801b016473380371cc6001421f8c05001a3ccc72d400d80b2399c01b8e63000a0ff42e78e5c800b016473380051cb200dc7328011000201ec056800d04fe1a540e28160815b00dc73280071cbe019c72e80ad1cc2439c91240ad80ce397473180111a4a439c79b8e5b24be11e43e9407b81da03ac03d400d9cca01647338455000a39640d680371cc6001c72f808900223494000900b0e521acc341800d1982022c05681831b8e070406c828f213e393a056c1ad000e397c04487290d06043478a807b9c9e1674730400d835a00446928189069a0434006405980f633040088d2501be016472d80051cb20a1c0d68e65000e397c04490e71cba019c32886470fd501ee02c8e5b000a396414380371cc639940008b1b21ce3974033807b1cc2111c6d284e3067a3d04232407b835a001c72f8089000203b429190c30302454a02cc0051cb20a1c0d680371cc6001c72f80890072301420f80ac8073018420580e51f660162002c0370022059c0028e5b1cca071c00080b5088e1e840038e5f00721e34045816a8073392c0088d2500022c6c72790a91c2e07643f98cc101d21192002c0b500f602d401b8e630072101400240398022349401c8e65016a2cbc31d864701e633040c484f881e718e43508ff901ca01840e38001088e1e84725834101161e3c1a5878d1cce09cc72782fb048646ec0d486c6816b00dc73180111a4a398429180b5077e301205ac34d015901c673184070802396c8738e5c806f39940388037016a0d3405686a881bb429440586ac816b39940008e8e815b431c66040379cca000474780111a4a39940568c050072039403b86390ce219947fc8037000e397c0388e5d086e019c044834d1982015406e8d87020206ac09b8729016a07040e38dc71cb20d3c81f40dd9cca00dc1a68cc100aa022c4f780711cba001c72f84370752004469280ad180a00e407280770c721b841f585dd1ff2019c257808900022c6c0e280b5035204540d68dc71cb2044c8da878f05ee399c1d98555006607543118105020e16bc23540b58116001c72f843700ce0224000872904e6043c06c8e4f08aa399c17d91df1c9502b6084803680eb037c0728ad7198100de0008037088e119472d80071cbe14bc07d40379cb6001c01b4071800e397c00090e71cb603ec228852f08c9001e7a680071982375c1a680710159001e03a8c0513660f5c003801109c213cc05a407580ea398406e8e5b000e375c0088d2513ea18e433884e10a12371a003cdd700ea398407680dd1cb639940d7852101e607440c083d7180a102400340f38216037472d86871ff227d460286e51cca014410140e987ae08444d940dd81ba33041a68075815a3d3403a40dd80aa000404f912b07623f6c1e740ad8022037466080e9009202b40b88e5a815b02b406e8cc101d20124000809e81d303a47328415180a064c0728dd681d303a400f8a3081d33c2c72d80dd1982))))) (q (q (q (ReplayFast.packedGroup 6 0x3b442a78e2e819f033c1144261866a0034953405180a2297212ec55305ea0142126c4b90f1507be01b85ff073d07060df81c11719063e2ff831282fb11946e48bd4821f08c474d40f38bfe0002052c10f185d022611f86a280d717ac2f4822b011200b403540898bd617a43bb839c810f145428b8786810b290c461820f12ad01464aa80511181020e1f183e713dd020612680810106203c80787430cfa200401187f922ba04143c0408384de1d0c3648273100209340408385028a17ac01181491aba1e0402a87f8810309340408085010e0934040900f010a1f3c0418806810b0204042824c810f1eec2ea808681070b9404140878bea0932042c57b010707bc40440818f9e1d0c052808101fe1eba040c6c90cfa093404080850112020c043817d0fce063c3be84f302f2482454683dd0b6e2b9c56f844d1d061edc079825d055905f618c87c4814b09f413f80a5055e4a14130824d002e05f485d9077050f15ec704417d8b924824136817d0d9d09b62698be082fb0abc199826d049a005c2e485f101020c9c0be83470c550986337824c814b02941268bfb04c20a1c00b8f61116e4a0a143c0890106021c666857b0ec902965fd85c924120d7c1f6824d002e029400986b109aa208213fc24d002e0d648d78333116e2f1213ec5c90e8619f4042808304fe1ea419c8e6d1f7a09f213fc7430d920c6213ec7c1031e1dd2139c3190f8d09be1268267829217e2006c00d196d093640685811001092e2c0803704fa2472121c4f3232d09062ac81d6847f40ec138400786f6001a11dc7a500a21efa11cc30f115508be5088a890bed08764ae8df117c6344c6f28047156908465e18200841b0e3c4508409127d080e3bf895d0aee1cda0ffc8a31036073446440779d363b1c1c38df2802301dc00841ed845247b449a41e984962fea0f2caad0c11078e24c804f08e1076e0ef869683b3171c2f183ba83a3390c71f83fb1c89059e793877105ea1b3201bc30d006d01e6138804d074d00de2c080370dea3e644b088cd00f2160401b8f9903c6236209cc3f507ee00c411740378b021bd47cc895f0272076c01b86f51c362e9c51a41398dea04e42c0891a827316041e6833902720ce4864848f02cd00e651f8969144a280423484b30f3d00de0e880390dea3d2401b81d903b900de0e880370dea00e42c08a1a806f076c0e8803700721bd409081d9109e05c408941dd90e2048451241138226218a01bc039023e1bd40ee80371419077637a80390242076442c41d1823e00da09cd137074100e608f803702720e6c09c811f1f3200e40b3413983a204e47cc86f503ba0004107833910f504e6090813903a23d240f181d91039078e37a8f99041e00040eec2f50eee0e7a09cc13903b713bc09e4139824204e40ec858110ad07667cc81da827304e40908f990b02076443081db867640542b68039874203dc01c41d9878e0eaa0e8c11f03a200de2c086010b76125418b84930c0e00da0e8c5811f3225242c08f9912a216040e88f99128a048441981dd02e2255a0e8cf491f3216044b141cf824220ca01bcf99006e0e6a0a4c4af058a135c0e48149058a135c0e485cb09ea48220a4c14904dd07261628023146e05140e484d7058a23cc049802300bf47e402f41c98976174c2fa89b7058a135c27a85cb004623cc52d886b123a45d41c14073a00e01ca0e2c7f101b2187414685a0837b14846d141b99a9e30ea0dacd8f062622ba0d4c45d10610686417882d0c6e20d20cec2b91a8a0d24948823104cd06668018072832b0ae47ec92128327340420c4183824212f453c83c71f2104360d6810c82ef1dbc2c54171878e0e620b1c5b902c505ae2268be0807700ec10e41638b66058a0b2c33d159504d62f08134829313dc24485ec827b133470a853b0a6a278c79d8a0900362c7a09dc58110fd04e62c089fa826f29344ad412ba41e01ca03cc20f00f20bd4000412389160f3208bc3350552165208ace1b195e1c82089c121142d042e0f98092821334f42ff8d5a80e7265c089899d05b625fc44a8113133a042c08a8117133217442f987490d3e042411d8073047208343a087110e863e8c16582d10b5616b42e882d30f86263c1f28fa10246128a084c113133a25fc44a810b022e26642e885f30e921cac3a18fa3059616ac0848113133a25fc0858117133217442f987490de2263c1f2841308461042084c23502121572091c4ad088206e410d41178af6265a08ac113133a042c4cb892f0baa17cc3a18fa30d7a005a089c581132d043e2ff8c228217265c08585811339042e4bf84bb131d04261f2898e820713bc081410789d205dc2398aa08207143429a850d0b4e133407dc5830047041c2c080fb0212040c2e4887309de249c8ba8a271082008c4d5410981f60a52083c0fb0b02249c08185c909de45d414c4103820604162c0809682071724532833b1b6a23fc277916d0a1a482c230876d057903ee2e48a6501f60cec0a2810322da482c29584630685040e17680fb81f6136c07d846d002e07cc2bd854f0906468c24b84af023e30c207dc4d7002e07cc2e484ef0bf21d0c7d180fb17ae400c2bc40fba2ea07a45eb40f386b60dac0a240e994060f9452040e38c3e15942e240b7a18e22aa05acc171d0e08dc70f40ad8a7e1542050c6a501c6101c50f409594ba) (ReplayFast.packedGroup 6 0x23611a88d48117083c15c88a312de225a02ec0e303fd001e6da8581002e008c5278581002e280c2c080171482117402e80070116495c2cd831f0b3217ac2bd853706ea160400b8a5d000a008c1f284b71e2e3b6426782f902b607b409f408b8b02005c53180230b02005c5278581002e02340458a02811b005c2c08a40811716042bd801714ba12dc27f81711f121c9437789bf078612e42a88a270a7e083202ec0050b02005c011834100ba022c046887710ce217422e8091896e0b32046c023000a160400b834100ba022c048808d039a293a048c9c913b61cf44e1845d0599023601180050b02005c1a0805d01160e2c5278a410db61c9c25b8528811726e44fc8853140e27bc0e683b480bb160400b8a030122001c1b785eb00ba02b406e879d0af6160400b8a5d0cba29041f286070122017405683f5000e04b409b808d011504de1e582f908e1022e0458ca8825b02442a480070bd60174160873281bb0f2c2e492a7045e284424391f28123017405684b904190176003857b0b02005c52e8005004623a408c89dd099e02ac02e85eb06de14dc0488551049a16fc29f812d218e03742fb826b0e8a186c303865d056205545188f450d4a006c0f3412d8dd2166c2cf861b00de28c44dc89f910a607344714091800e01741b785eb11d2008c2c084cf0c4a1d5c57582e680bb001c01180170b0215ec08c89dd099e23a4055805d0c4a152409680dd01220b9a02ec5810af6005c00380230aa2017418890c70dd237042cf8141140504b62718e0922a5001e2c08005061e001a071ca5d026e083c4a081cd1071001e011857b14a6001c2c0801714ba00140719137226a2a3c7998335025a16842e785d90002083c451809500ed038e00380170b0215ec0118001026e038c0a5833d0ec204620a5c023002e16042bd8007000204dc071800503fe3eb404a8df281c7000452e820f030a251c22e81b8819b13fc46040078af612e411585510a7e1604002830f000e431c01180171b6a0334071800114ba16841328a9d1f7a052c107894708522f620a5c8af10360fcc5ec40cda18e00042cf90b3019a363c0ff821c81c7166c1c881b4800f36d401184b901ba038c2cf85510a7e16e42bd822b002e16040028239061e29cc20c80010bee0b54003405d804612e406e80e30af618bc002805c81c7038c135405d8aa214fc2dc85c1020a024c2c0857b0046167c0a58a7308320acc02e82fc82970c440498a030b7e22ac0a0815502b612544ee8d23144d05060378159099e1ecc7de405d8b7217042df85c906da081c389814b02820c4403787e100b9038e13883350b4215dc12940dd8b36089a003ca5d066a04b4003820f03fd027e5578f95003a027c11f40d1a18e112a002cdb50b920ce430480e3055e00146dd817b05b60a1a002cebf060e3ba40688db501fe008c2c0815f0af6112c00290c70b7e11d42a88e2301b9057e068903103f207dc353857b000b038c7749001055e00142768bc106ad034607183390b92008c8b28cef055e0bc407f8581099e15ec6da86091dd228bc168836104da0c942f784ed0b7e492404880d102bd038e0ee80e30b02096a071c35f06ce17247ac80ff1b6a038c16882db855e2afc0cf40e38b9236d407f836720623d642bd82af004616842c08615000a133c168819f1b7607e40fb854b218e1a9c06880e302bd0b463c58fcd11d10aae2f5805484bb3f6c03541dd844200aa01cc1dd0071014618780508387297409b820f09622552074c1ad04f2043434480ba8057160412e8375004617ac03589dd0af60b7401582ab05a20b9406280e923da0b8c0e142d18052480c11482e312ee1e22155cb1705ba0b9406285eb1252070a015c5eb0b92170c0158f8d01d100ae2f585c105ba00ac17280c505561e1c0e142ab8bd6008c2bd853701d2153c17588af0b92170c0f9806b13ba0b6c2e0837503d600ac10289290a1e0b7c92b82ab05a10bae2f58ac9075a0b7c30e402b80d600640159203065d0b961ba85eb01b219544d38b8085bb0ddc28b8c6885b717ac2e482dd20da0dbc92b859303850976011806b099d070e2bd806b0046160429b84cf13ba0b6c23281c50a2e187c1bb81c3028a0c3c6d08a5d18e2097216dc581018603a40f9854b22c20aac49342d19592280a155c06b004616044ee85c9028a099c3a18fa31e560b4415f8c6d06de171426f8bb881d316040744119915e22e44608925012a103a056c3c9015901ae03584a90af6004c283842b02320b6c49a820da40a0c0a09fc20d027e1d1c397823103fd04662c0857b12b203a600b892680d7004c2f581450bc6249a009c46d05ca15242bd858112b2005c7d6893d079217242788fbd0612482408c80130a0201ac30980908027326c1c9801280d7481428087ab010e185c03588d514ba03a4155411987920c24278873305aa046466381e685cb24f42e484f108da1c8490489e1071a1e7216dc46f214d0b4690788e6858b062c23d83c7107503462e480d081bb1fb41ae40818102037215ec08121b1086e040821a855b020425a403b810200ea153c081218506ee04081ba854302041a9411b8102046a00ac08100290a7e0408a12853302047094295810218b2147c08123d10a360408b9884ff02047f1427d8102188a05dc081017509ce0408fb48043115430c802084df)) (q (ReplayFast.packedGroup 6 0x392054c0250b4202a480f40af80c202b42e485c70b9642c453d814913cd01860578a83002a172c2e380c714fa02b48588a7b07f6018454040af802a02ec05780c721ce2d7a063c015004a1a2c29780c6815f02ec00a80250b8e172c07d80af00c22cf2057c0bb015e03ee01280c6815f172c2e485c7015a279c02a8015017602bc22886030b6a3d3429789b4817702b400a84fb0b92171c2e583cd0176039420483ff13ce2d942978f7112c9039605685c90b960f3405d80150b8e04dc030c52f099d00562e485cb027e02b400a8061079a02ee149840b080a2d62057c5c90b960f345af905b0c9e2c92030c12d088a180c2da8f57076e139200ac5c90b960f34096815f028204fc00a868b00c202b40128af307fe2bec2e485c70b96160c0b68571147101862cc80ad07fe17242e385cb13ce02ec0d780e508c2118c28d8061015e2dac13d844102b200ec1568ab3161a06040c490bb153102be2e485c7015a172c4f3803d01f6110421c8b71015e193c59440fb835e046c07d827b04ea2ca40a58b3481f706bc28d80610b920ab40c08105012502ee0d780e50a3612bc03080250b8e2cec2cc8b410882054c05d8689025603ec0fa85530375054e0128b41203a0a0458c8b2b029715c48fb40158b8e172c2678015029610e47a68b5a82972be400a8461029616645b1414b835e009459c80e70b9209ec01d81051615005657c81af004a2ce40308b590b3210f45b180150cd2054c56684a502b22404558414182be04fc096814b15aa05040a98b78828302b409f85c90b96102c0a0414b804a2cfc2e485c702d208d42c18b270ae2052c5b44169960606ac0128b3f0b322dec13d80e7015a42c45b0803d07fe0a7c5b4843b1e9a2dba0afc025166e04fc09685c90b9602b41e68b4507fe2d1c82d864f0001052e2e485cb015a0ffc0a0c3cd16c104fe30185c70b9604fc5428141025a29a40af8a7d094a052a0afc5cb0b8e17241e68a7b13fa02b4257845707b2099c3798412829729f421e8067004a29d42e485c70b960f345368a7b035e0e942cc8a87002a1b9419583ee828329dc30185c70b96054c09fca830a6a2772096c12d004a168430185c70b96173c09f8ad1150504fe05686030b8e172c5688a8a826f2d645ae840314f504d620180ac825b180c2578533206904ae0d781d2823310340564117839e2522083c02514ea102c59c410585123d5a012c5c9004a2472079c9cb1e76267a071c157218e223a066c3490d821b5c3ac8f6d026a0e243ed8c13050a03ac28282a6815b23f400389fa81370d1412b409781e639ea02ac05500e3025c04a405580e221ac02a8149031501560078103010e285c4de814900a901c604a8071012f001c04b407185ba025c1ba808700e20b540b24071812e0cf490a807106ea021c7e6809b004a4a0204dc33d13761952038c33d00e1025e015891c810f021c2f58095801e0512043c0870bc602360038926810f178c52c40738b86423c8298a2a8027431c7a38dba801f004c04a800f00e603fc0438613049e024a043c14900e6004c07f8103122e02540098779157a17cc3a5872700e6481404384fb0a4a115c2d04073801e025427d808d0026040c04981f3012e088455e8715025617cc3a58ee90e4e186473e400f812a003c90b8086801f02540a48013054a2af42f987431f4613cc19d851509f60234081800f0742485c1b482191266026c08f815500e61cd407e4095a466004c0668169012a02b2066c097002648cc06685b1015a03762798f58819b025c91980130c3e186c0568593244613cc1a0808d00260da404d8933023e159c49885d5057217d43a18fa30ec60b3a056c09303e63e944b040978026247204ac4f3020e139a046c013042e0862009c5c91cda004c00281490585004e2788b050025022e0118385061e022c04b825d126e36d428384cf012a3b6a045c8af1116008c464881b0116235c046818311710236003806a8117033414d405d82b61212003c005004615ec2c08007011a022c19a82610ede0c3c0a280011b6a3ef402e84cf0232070c6fb408b811a0014003854b03ee07e40f985c90116051413385eb0e863e8c80187c905960adc355408b9b6a001c01180050af6160404589ab0046160400289d7149e160405681cd10e502b62c0800703e6400c35d8727057602342a78023032e0d0463484fb0a4e12bc70d89dc811729740f9876f061e000402e808b12d502360468023000a160408280070a9e07cc2bd80ad01ba3e8c36b89ab14c6293c439860d13ad037680189aa815b07cc5f887431f461c2416590030b5a04540e482c513150236003854f0a9607dc0fc857b0046172419a808d1a1a0afc35580e3015a0ba419686cd078209546df80c78b9e1682056c023000e0cd404682bf1a1a07e40fb80e30af61a9c05681050b02153c0638cef01b9038e0b581f117c1037606385751f7a13b45c58dda818f237485d88aa815b42a47a38de31fd102362bd80070a9e07dc0828335098216040028023061e0514000805d011a42a48638fe9047237d46b78df1233608f41fd8df2811b16040038005028a15ec2a781f7020a0cd4260830f0002008c02e81f9011a045c0568381038e2f84063408d84c637940468be2815b16040a2857b14ba0c3c000823b004601745f1808d1bca167c101823d0471) (q (ReplayFast.packedGroup 6 0xa64198817041e21a2006c00d000e040c01140279be617fc706402381122684522886b0d3228743868a368043001c19a9214802b06141fc401381120054009858101ba040c0568793004e008406089790382145c67783cd08fa13a48638f45009613cc01440218112178c013803702de180406e80150f26004c2c080691f0e1664010806f004611f401987f080df35044e94033815a431c03e814f031603cc0cb88d905ae0642010c089004e01a47c38599002616040fe803702de03743c9802108ea11cc236926d004611f4019807d0fe101a604485e3004e00dc16a8103019217640be81c48053028441240278112178c16a802700523e1c06480690f0e4732034c013011216040fe80dd0ae617fc01485e302061a44329404589960222014c089099602242c080dd002a0f343c980ad0b3217fc05b818e804f022400a80130b02040c06089790382145c67783cd09d213cc2ff80a3115500562f180150325008e0448581079a178c06e81030052006401380bd0592032c0be80ad1e8a01ba009c0130206008404485e305aa05f43c2857701ea36ec09f85990c79004e02280890bc6037408580230025011604485e30b0203747ed846d09e225e40af8eff09ce01cc3994023830a496a009c0890b020f34056810b0042178c02291f905121dcc0758193013e3fa4011801300d203fc060833d09be44b2085c08922ca1684154863c81ff02242c08773051247e41e68103015a03742b985e31fd2008c002804d00d2030419e85d90222492427581911156056c079819705ae06a40d040eb815a022487b90c7011f027c2d04045811216041e680ad00420114863806f831e01ba022c19f011209ac154859b0c79008604485e305aa160406e808f02f62e4410283150eae11d4239846d03b200740ea81e1048e00847c38b8d0a2e134426e8f1f09be05cc3ca81652192036c098825f07aa1664056809f036213ac0c88125115604040ad80f3034a06d40cb81d3046201141418ead023a3aaa04fc18f1591008604485e302f6040c1028757048e0b6431e802123661764239819309d2181c279859b013d03a66c7887e81bb15fc04440d18aee3ad2002c339000a008c068407981e201e2007c00f039102ee00781c280a3003c028408b801e022a057c00f14b9026e007891e812b003c4254093801e228a046c4ef018d003619a800d018d0226007808d001e2962038c00f0056247a02ec6d300b9017e15f812a80ab03ac0744023a18e3d1c044401790ae0484505400f801e008c02a8007002e246427e8121104d005e02a8007002e241a007c00f05da0152011c02300a9005e02a801703e6153c08a4055923a003c52d805510d6403c3a5872700be29140388a1d0126268406e8149146e13fc6758361139d024e522886b201e1d3436e860d01fe273a038c05f00aa2aea02fc055015a21ac0ba8a1d09ea031c05d89a080ab015402f814b0289017e007805504ce1d047988a5b066e13cc0bc834123161fd202ac055123a003c09789a1139e296c13387430d923e8c19e84f301350156133874303e63e8c80189a0801f01540ee8071001e3f6c48b805511e6003e038809500aa003c02f8092801f01c400780af03ba099c3a18fa3021606620eec07100aa07740a48fdb001e025443582ab139d077648e802b012905ae19e816a83a70f1c50e40978bc60f9425b8537012d07462c08a42839f12cc0564137826e08020e4c1810385071e22e80ac829713cc0a541c38cba05aa0ddc3c7015906d60e881b51c7a0ff472041b58802101c71d41a59026132440a406f80de02b20cbc8d3032e39cc1fe8e78832f10042038e7082e703643d08d2e825305cc29d4015802a04a20c5c0151139061600a8224830700540f5417b802a292a0b8c015154d032e00a80ca817f005405f416b802a4a020b4c015072d057e00a85a280d300540344159802a36220a9c0152225052e00a9208828300548f9413f802a3d6209bc0151e9d04b600a8608825700542e240dd81ba0512083c0eb04e5037610c80ad020e037404981f30256130c7d289568257024c0f9800f02561adc4b1412b812607cc8bd87431f4604ac24087d501fe2522095c09303e61adc4194107802a236a06ec01501b904162528ed881f70c4c05640e5841e072a063c01522e902ee0858d82815f01540a285eb012600542789175049d02a607581af04e500961e6816d1d41005630280a9002a055401290c70c06069406382710b92171c049891e815302b40548015015e2d2c05d8b4707fa3ccc5a240bb802a02bc1288b4a815f02b40548401080e2d1c0578b448153005405480f92152005401286030b9218148638f4504e2012c07d815b01762a7c0728b0081f7009430282710c0617240f28a9515ea03960d2902e815302a401285a0817700540ad80ba815300540128605018e12fc05440c7a05a0052054c015218e0054054815502b6031c3018605034a02b42e385cb12120f4c55c84b31225031e05680c70152005401285c90b8e056c59e8583218e40b42a9856b153e2c4c0eb8b24818f12ec4f540bb82aa2ae2054c5990152173c5a340af802a17242e58ff4815302b45a585c90b960fec1e68b4480c3101c0564015802a17242e380ad00c202bc20580bb0152439c82d8107163a052411a88ce8177018405680af0816) (ReplayFast.packedGroup 6 0x13340208917017a30ec06688bd011203ac08884cb095e038427d85250e4621ec3848f690afe141c04740e19dca13fc06cc0070205033604480eb1c5e010405e8c3b0222133448b81b9121e08dc0008e9d05160ad400389d50216248205ec08901d6044426684cb02a2431c6cf8df500ea03341e6890f115613847a681051dc90106717811100823a7405e8cdf01c209ac06c8c3b02a2055c6cf8d3d1bea452c53082d30c9a3c4c359800104ee428a06cc23701b102f68638089187604cc32086b3046e03bc2bf8b5505463a2c13b91f70001010604481110082337c863826501b206e4000828b025a15fc1148123006202f2020c0891c5e0444020857f05620aa408a815102ae44dc7a28d9f1a7a37d4768801d003e04043f5822907ea19140008ed9074a0a3a08ac0890222132c06c81b9000208a40188d1101790366044811109960362088c0890afe3b8c08a811d022230ea08ec115015a0fd40628d16822b3b8c76c80591876431c04480eb1dc6016461d80491da244dc74e8f4901c216043008317226a179c06180c1018a37d40948d6f045a14640a38ec91dca367c4a98279087a1274146411180963eb4768410b89fe3b9204dc4f108da042c0508045232212440938be90135043e04484af0bfe009c349805f1be1042e38e80888207028446840ff899a022207ec0890b022922079c0890b022872074c0e9011103ae125808881d3160445940e7814222f206fce2b07862fd406f80511b7e38ba021c043142d001600280888037006c00f817f2166287c654805f0fad037e7168e2b00be2fd206cc3cd02da3b42068c3f901f503368638d9681972ea409a8d3a81933b5c773806f1dbd02f61fa80fa817708b411580d3005a051a05bc0b7017631140258ef88177012402f8c4a816f3bcc62180591ddd02ce6198ecb00b2012c7638fad1d8902be0d18088815b02242bf83f68147205c44f88c3110e1a0446840a18b02022204fcc3d1da6017c76d409b89e2158a04cc5970b41025e04b8c35026a3b3204bc06f00a230da045c08b1a71025615c85db043d024e08c8c3681233b4461d808f80be3b62045cba900be34ea043c27d0c8901f642b883f10c221b4104884480f30f84056407387b602b2038c3c5015901be1fd80ac80d711640564069880202b202fc3ff0159016620280ac80a31024056404b881602b2024c3fd015900ee1f280ac806f12dc0564035897a02b2019c0df0df500ae2c08fc6804b1a6c04a40238462404a010c06305790066003837e8027039c01d400f82423192006c3490dae03341c5400588ae3ccc00580050afe09142cc859f1e7642a400e8019003e0034007846d0d5d003e22b8f33001600142bf82450b32167c8548f3b003a003411580ad0b02003c009891b07ca00842c884b3120900865cb88d8802702b446583e5002612cc43d401382da3c1a007c581000a243a006c22b015a16042ff84cb099a0034000800f147a083c4a8400f8002003c37683e5021d003e2c0800712be074450d8a57012201641a0839f139900362c0887d119602b41f2816d1d9900160058581000e15fc2cc859f1e7642a48638005003a006400d803500962ba431780c7232e003c0f18f33048a0d441bd80f90026372467785770019004e86380130a36431c571814f0a6a15340d88ca50052330c5a88dd8802705b40128ef51c6a39a4777824119c1003e79d801b099a17fc000802901c615340bf80d301f233bc006c8930ed5002e2f3857f0b3e3cec00590a9218e00741858ae904d618bc30080c702a21e2c843400b809601242c085e705a6001c2bf85990b3e3854185860102a2058c00580d3052e15d402f8921001a2e7c1cf88f111ca0d1436a400d800e248405684570682245c048891080170c2c2f3860102a2385400c801d0452421c1808eb5057e002c10982231a1211fa005c04b009206fc00580e310d5001e003800d0b022472003c00d0486001a006c00d002601c40078006801b001c0c080bb17f6001e01180ad001a004c010800701ba040c0578583061e01ac0438d6b045a014429b84cf13ba36b2011c0ad0046001c00680dd020616042b988d91236083c48b8097121d008e01180210056160444f402b8042024a011c00d01ba008c04580070136008e003813a80430034009800706be0fb401092850b36054c26a8620804300346748012801b001c06e802b0046166c006836503de160a006c00d025a001c01580dd067e160c63682bf06de001c01583750bd6037401085ff06c602cc26f81828047001c015810324ae0dbc011400d800e00ac1ba85eb01ba040c0568537006607f42c185ff001a495c3bc861b09e20b5426883cd030600dc05e80690b3e034407440698b4203dc0c7403782060ad46d7400d8b32001c2f586070066037401585830bfe305429b80ad0d320f340c78151001a0ddc01b84d902bd00de071882480670374003802b004317ac7ce8582801b0dd406e85ff00fd001e043800d002635ac01080c7066a001c01982d5042e00dc30e861f0b32166c28b84d501b249a403c80fd058e02640a381310012057201bc00d0026031c01982d51ad6008419a800701ba0dcc04480d90f2a01e40568793079a023c16a802106e61e546b580d9018e0cd400380dd0b3203d430d907b04e21344190828902e100ce0068bdf0025)))) (q (q (ReplayFast.packedGroup 6 0x40038117041e28f4089803909fe06740844035845a08ac061801d172900ae4ab87ad1459009e42b883317122182011cec500de3b1a010c0ff003f00ac010801f01ba36fc050800508c2118c01181870a69008600f852d0279007e06e80a1007a00ac00f8021007e00d409d88d9011e0d24058816d079a3b14769815b00d20fdc76640218056007c01f803501422364047819d09f6318a00fc03f003d004600088eb0022051200fc0dd004e001401e8021003e03dc89b806900c20122010c0a1004204ec01b802a80433fa40268021040100de00285a10a721154863908d04d5009e06e80370276009c01e8dbf004602842cf8599012200ac1ef85bb08c2061c1e68fc7018e08440708d8f016500de01b803f01463c4c05080dd03b604e48638ac10e3e138c0114037807e00dc0bb40238046027a01ac04b006a0244088801e809700d4025859f0079012e06e803500c201a401380f7226e01267a288c71d9900d601a80378222024201ac0a10276295c09d8103006a00dc06b80c30276040c05080ad01220454115876f1f8e00747a2802315e100de01b822d007f045404840378276040c01ac001041e04ec0508091022a258a015c13b007e00d4002803d005644d44ea804f012216ec05083cd1f8e0c5c2788036805701a40308091022a04ec76680ad02b600aa01fc0350276028406e8091004e16ec01e8dbf004602bc6778fc7062e13c44d78575006f3264272403581ba04ec0508091022a007c74f80350b32173c0fd803d1db610c4013806700de3b4c89a804f004204ac1008df71d960634040401f8b3e00f401380f7226e3d14769801f00de144a01ac037004e00f46df809f0122045401a813b14a615dc0578cef0e8a13c414880cd0e06222201bc0050b4100d6287876f15e100ce7628e99070e37c2013c033004e3eb40498eda806700cc0308119186900ce7698051187900b60dd81c7142d00ae0348ecd08a6114476a8c1d0a3a03f2013c069026a30f2011c023186e012c76640238092016461a402183aa00c406180c501b602dc07c80f701e2001c05080dd07f2033c095822d005a05540a7802b05c205d409683050042009c0198022805702dc016815509e200ac24c402d814202442dd802d09e23f1c248402d816e037406280f9005a0304067814702c2001c095803107f202841708175005a02dc00e8131023a04ac0f4403380c201a42918341005a007401b8a1703d204c401a803f006601b46a3403f942e00d40198d311a520e1c16b8082806706b401981211ffa334c810810c806b27946d34023804634146508db302de3652011c0630046395c6968ccb028239ea011c1ad05060b5c0118d5300d6086a011c2d7050606b4037843102e60a8414c821b089e3eec01d8cfd004634d2013c035004e37b468e8d7d1bc210c413c81b702020b5c14a403580c201a401b8e011bd235e46ee80a7089e08c46e94021816e03c407c80db03aa016c01a8e111af6377c65c8e0b006e1b440808283007e09fc0398020806b02dc07880f701f201546648cf319aa327c16b838701de00d40414055816e03e402d801d031201c401b8f170cb601e40338054806f073c01b8a1680e300fc0c481ad016e03dc07c81d513ca05e47fe8101004219a40388687021a3aba0bccdb91b6201246d54175829204b20b9cf0f1a9a3c1c7588e0519da05be03381418862062402a412d825a3be477e806f1de504b60968ef700923bc2096c06100d23bba084c0ef0242042208ec155027502de05080b7023a0cd448e411d806202dc00e812d02de1fdc3d3811d09b205020b7c007019e04aa08ec0c1022a04745df40b7816e033e08a8123012102de05080c1000e037406180cf018a00c41fc802b029202da059c15f016503ae13d8012814703743bb408981d6028a005c00b0111009e0138088805700ac044407d81d601f203ac0eb00e90296052808882cb03ac159413d827a0222004c0eb0011057e075858e80ff01fc044415b81d61b2a0acc0eb0429054e8cb808882971b7c044402581d6009200cc0eb003105260758350828b03ac12c413fa10e022209dcf49011104ce0758b80825f03ac6f3412b81d635ba094cbbb0111049e075820a824b03ac7cd41238616022208ec5fd0111046e2fd8088822b179c04441118bca0222085c0eb139d04260758846820b03ac44f40ef81d626f2070c0eb06f5033e0758378819b03ac1c040bd81d624ea048c6010111023e07588f0810f03ac477408381d624e202bc08903be015c3b780cf0bce056202dc089007a17fc8c88089007a04240438d5100b22ec402d814f1a06346c0d590c700060c2c89b8d3300ce01b46958277089e348411881d701060cc2036c089226a030c027806d045a15f4688408780b603747d6405b8112352c084804b1762431c0248d510afe466c0924047808a0f32020c0eb138100f601e80871db100f6075808902223d3404780010082132c02380d7018a10b42288fe91dca30ec02d8ed1007a024408d8e9d203622aa048c1af1be9021e0448041008e03147f48c3b03e6044426583d900be02441379194808f02242c08089011e000403280410222132c8ca82891da23d5c76c80fb074a05440ab90c7009a367c69e8cdf1bea080408080470fd60754043408f811201042bf837c808302242c080890222) (ReplayFast.packedGroup 5 0x17c11b8e9a802330d411b8e988017007c0018015008a000405780df088e10b42cf85991b7e115c0b6810300f630d476a8e991d9a3b5c2c480130076140c45d40018022007c0018015008a045401e800b002e3eb42e780bf21d6037c2b282f30002028400c8233005a30d200cc01f008a05b460e8102802f007c00180fb008a02ba005c01f00060114005801707ee02bc07d40178022035c0b2807e8017004400f8003008a045415f80bf06020bfc07d89e50155000e00a801f002204540a890c702ae058c00182bf017204a418082ff052e46e48fb80ab246e03e407b8f9f04d6007c02289e514ce028403a40038022007c0a890c7002a0454001813f05fe46e416083f700fe027431780c3226a002c01e8021038e021a001c12f003e0594232803d218e00440a891351e8a0074055800100ca0fdc092815705a6006406981a7037e038c0018a6701da02642cd80c90a7a0a14153821b03790056050801f008a004408a919503fa0a248fc83f500ba03ec04b8015029a022c017801d002e0afc19a8329006200aa00bc011003e0a2408a91f900ba01148ca83f501f6025c00a814d0116043c0178053028612bc013801b08ce010c00b802500fa0e1c16640318022007c2578975004e0d04018402f8022045401781368063119c02182cd002d00be8488975005e07f4063833509b23d92017c12f02ca1192015c115057e05c2013c05303fa0cf493340158022007c144811523f201743b9815d0022058c08a816900ae0c6a008c0dd002a007c05d8151029a03fc022802701420004015802f006e3e7c279815303fa00446c7402f803e12bc0658ba9011600f41198235089e167c0a5402b8056005400f91b5029a05440038f9f01c2057c6198dcb1a6e06cc6f7402b803e03fc02280a101e600e401f402787ea0fdc01780d5028d008e09080f2804301dc0378032802b037401180270142005443f80a103023f6c0a983cd02da30d40ae819b063a336200ac027014200540b581fc802b028400f80470042009c01180a10056363c2cf801f023603ec00a816b02650056875919b0f460052015c22d0456035c2bb80311f8e0342008c0070b360042011c01f008a00840138157014200141e6803d000e00ac01a80c502560fdc0118f9f02b100d601080a100563d1400e822b010a0002015c005038e00f2001c003084a34e2013c01f008a009a008c0e10021009e050802101ba00d401f8027000e03cc00f84af00822e240154041947601040728a3c804f007c25780f3004e001c4b14027804e00ac4a880bd001f0734007403f800e022201ac0dd0042047c01a803701e600e60908816806f)) (q (ReplayFast.packedGroup 4 0xc32589510016304c05080f3001e02344ab400d8022003406c80a10026000c4434013814204140008c130eb23e8c73b816b102d004600880a1000e2482008c011014221fa008c0a10022000c46c401180020ae41078e470142023a006c0e9001713c4050809b018e2472004c0dd00022952002c0dd12bd0006050800100062582000c2b905a6161c2c485530c161614005820f001a0d240ce8d810396025436086c3023e06bc7d186d90faa0e240f9829d0026028448e800101c2168400280090176301a000c58500020cd42d08269000a09240048127180d0036050810a8017002c05081048017039c1a482b90b0e16242eb80a10f36002c7b68e190aae004427f84a111861cec07f800d17e6047c8c88022802332d494881ab020d002e31a86c30ebe1b64308838b01520e22000c1670001002600480008007048c000c007003e03fc06e80a1003e0114057801f000600042cf85991b7e005402280df0022005c00589d5021e05b476a8e991dae11040d780ea801700040058464802f004400f8003008a05b461a4011802a000c000859f01be00446c791f71b7e005c005846501ea27541358c3f1242245c27f890e8017007c00180010b3e36fc00a8045095e110c05780df0016363c8fb80b50022005c61b8c39014a1f9437b91ba802f) (q (ReplayFast.packedGroup 2 0x14000c0a102160284001800b0aa60034014883305720004003886c80030004723400d82d60042005c00b01e6048400680110142001c007800312c6177c10781950292004c0468a488027002c0798007014204845c48a3a801f002c079800f1f4639dc00180a112c1003e00085d7014200443ac8c130c1e) (ReplayFast.packedGroup 1 0x1420374003800114ae000c08580010012232c00282b9197a350c1188e46800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33620 : (runProg 6 (evenMask 217) (s33620,get4 s33620 0) p33620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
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
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h46 h54 h64 h76 h80 h84 h90 h100 h102 h107 h109 h116 h117 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u54 (R u38 Z2780 38) 54) 62)
  have u50 := (R u62 (R u54 (R u38 Z2789 38) 54) 62)
  have u22 := (R u62 (R u54 (R u38 Z2792 38) 54) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s33620 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5701 u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1823,Z6805,Z1823,Z1823⟩,⟨(R Z3120 u128 128),(R Z7461 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z194,(R (R (R (R Z5069 u22 22) u53 53) u84 84) u117 117),Z194,Z194⟩,⟨(R u7 Z1145 7),Z6010,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6890,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3458,Z7624,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5257 u22 22) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,(R Z6334 u80 80),Z1391,Z1391⟩,⟨Z2408,Z7046,Z2408,Z2408⟩,⟨Z3692,Z7793,Z3692,Z3692⟩⟩,⟨⟨Z652,(R Z5527 u100 100),Z652,Z652⟩,⟨Z1604,Z6715,Z1604,Z1604⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7210,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R (R Z4107 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4927 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z954,(R Z5778 u50 50),Z954,Z954⟩,⟨(R u54 (R u38 Z1934 38) 54),Z6824,(R u54 (R u38 Z1934 38) 54),(R u54 (R u38 Z1934 38) 54)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7512 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z5123 u53 53) u84 84) u117 117),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1203 u22 22),Z6090,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2202,Z6913,Z2202,Z2202⟩,⟨Z3517,Z7697,Z3517,Z3517⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z5302 u22 22) u50 50),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1484,Z6426,Z1484,Z1484⟩,⟨Z2463,Z7090,Z2463,Z2463⟩,⟨Z3757,Z7845,Z3757,Z3757⟩⟩,⟨⟨(R Z701 u80 80),(R (R (R Z5573 u50 50) u53 53) u117 117),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6733 u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7253 u28 28),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,(R (R (R Z4176 u53 53) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4975 u53 53) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R (R Z5812 u53 53) u107 107) u117 117),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u7 Z1997 7),(R Z6847 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3357,Z7547,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5163 u84 84) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),Z6178,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,(R Z6961 u28 28),Z2256,Z2256⟩,⟨Z3574,Z7727,Z3574,Z3574⟩⟩,⟨⟨(R u76 Z522 76),Z5441,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1553,Z6530,Z1553,Z1553⟩,⟨(R u121 Z2542 121),(R Z7134 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3858⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5621 u53 53) u107 107) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,Z6753,Z1706,Z1706⟩,⟨(R u121 Z2962 121),(R Z7300 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4383⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5036 u50 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1113,Z5868,Z1113,Z1113⟩,⟨(R u120 Z2064 120),Z6865,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3417,(R Z7592 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5226 u22 22) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1369,(R Z6254 u28 28),Z1369,Z1369⟩,⟨(R u109 Z2336 109),Z7001,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3642,(R Z7754 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R (R Z5495 u50 50) u53 53) u117 117),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1584,Z6618,Z1584,Z1584⟩,⟨(R u116 Z2640 116),(R Z7173 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3899⟩,⟨⟨(R u65 Z843 65),(R (R Z5666 u50 50) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1770,(R Z6782 u80 80),Z1770,Z1770⟩,⟨(R u57 Z3034 57),(R Z7419 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4508 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4695 u53 53) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z921,(R Z5754 u107 107),Z921,Z921⟩,⟨Z1831,Z6810,Z1831,Z1831⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7467 u80 80),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5097 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),Z6030,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2171,Z6894,Z2171,Z2171⟩,⟨Z3472,Z7636,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z398 1),(R Z5275 u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1427,(R Z6362 u28 28),Z1427,Z1427⟩,⟨(R Z2427 u45 45),Z7059,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3708,Z7800,Z3708,Z3708⟩⟩,⟨⟨Z663,(R Z5542 u107 107),Z663,Z663⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6719,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2843,Z7220,Z2843,Z2843⟩,(R (R Z4124 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4935 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R (R Z5785 u53 53) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u54 (R u38 Z1943 38) 54),Z6832,(R u54 (R u38 Z1943 38) 54),(R u54 (R u38 Z1943 38) 54)⟩,⟨Z3321,(R Z7522 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1212 120),Z6118,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2210,Z6925,Z2210,Z2210⟩,⟨Z3524,Z7702,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5309 u22 22) u53 53) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1495 u125 125),Z6446,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7100,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3763⟩,⟨⟨(R u7 Z707 7),Z5580,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R Z6738 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2945 57),Z7266,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4199 u22 22)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4987 u53 53) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1051,(R Z5842 u50 50),Z1051,Z1051⟩,⟨(R u71 Z2013 71),Z6851,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3375,Z7563,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z325 71),(R Z5176 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1282 u90 90),(R Z6194 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u76 Z2281 76),Z6966,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3591,(R Z7736 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u76 Z574 76),(R Z5467 u50 50),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1560,(R Z6546 u28 28),Z1560,Z1560⟩,⟨(R u116 Z2589 116),Z7146,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3862⟩,⟨⟨Z761,Z5636,Z761,Z761⟩,⟨Z1746,Z6759,Z1746,Z1746⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7328,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4408 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5042 u50 50),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1124 u118 118),Z5962,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2086 57),Z6873,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3425,Z7597,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5235 u22 22) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1374,Z6274,Z1374,Z1374⟩,⟨(R (R u109 Z2345 109) u125 125),Z7009,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3649,(R Z7763 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z599,Z5502,Z599,Z599⟩,⟨Z1589,Z6642,Z1589,Z1589⟩,⟨(R u116 Z2645 116),Z7183,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3935⟩,⟨⟨(R u65 Z851 65),(R (R Z5673 u100 100) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,(R Z6786 u80 80),Z1787,Z1787⟩,⟨(R u121 Z3055 121),(R Z7437 u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4909 u84 84) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z928,(R Z5759 u107 107),Z928,Z928⟩,⟨(R Z1842 u52 52),Z6814,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7479 u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5103 u84 84) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),Z6046,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2183,Z6898,Z2183,Z2183⟩,⟨Z3495,Z7663,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5281 u22 22) u53 53) u107 107) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,Z6382,Z1447,Z1447⟩,⟨Z2435,Z7064,Z2435,Z2435⟩,⟨Z3716,Z7811,Z3716,Z3716⟩⟩,⟨⟨Z683,(R (R Z5553 u50 50) u107 107),Z683,Z683⟩,⟨Z1633,Z6723,Z1633,Z1633⟩,⟨(R u120 Z2856 120),Z7241,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4959,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,(R Z5800 u107 107),Z971,Z971⟩,⟨(R u7 Z1984 7),Z6838,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3328,(R Z7527 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z5136 u84 84) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1224 120),Z6138,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2243,(R (R Z6936 u28 28) u80 80),Z2243,Z2243⟩,⟨Z3547,Z7708,Z3547,Z3547⟩⟩,⟨⟨(R Z491 u90 90),(R Z5425 u50 50),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1499 u125 125),Z6474,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2491,Z7121,Z2491,Z2491⟩,Z3823⟩,⟨⟨(R u7 Z716 7),(R Z5588 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z6743,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2949 121),Z7273,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4240 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4998 u53 53) u100 100) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1073 u117 117),(R (R Z5849 u53 53) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2021 71),Z6856,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3384,Z7579,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5182 u50 50) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6214,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u109 Z2322 109),Z6984,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3611,(R Z7743 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5475 u50 50) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1566,Z6574,Z1566,Z1566⟩,⟨(R Z2611 u118 118),Z7153,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3868⟩,⟨⟨(R Z780 u12 12),(R Z5642 u50 50),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6764 u80 80),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u57 Z3020 57),Z7378,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4456 u53 53) u117 117)⟩⟩,⟨⟨⟨Z141,Z5050,Z141,Z141⟩,⟨(R Z1128 u118 118),Z5978,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2119 121),Z6878,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3441,Z7605,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5241 u22 22) u50 50),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1379,(R Z6302 u80 80),Z1379,Z1379⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7018,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3656,Z7771,Z3656,Z3656⟩⟩,⟨⟨(R Z621 u45 45),Z5514,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1594,Z6670,Z1594,Z1594⟩,⟨(R u116 Z2649 116),(R Z7189 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4050 u84 84)⟩,⟨⟨Z859,(R (R Z5678 u100 100) u107 107),Z859,Z859⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6792 u80 80),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z3071,(R (R Z7445 u28 28) u80 80),Z3071,Z3071⟩,(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4917 u53 53) u84 84) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,Z5772,Z940,Z940⟩,⟨(R (R Z1920 u102 102) u117 117),Z6820,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3257,Z7494,Z3257,Z3257⟩⟩,⟨⟨Z285,(R Z5114 u84 84),Z285,Z285⟩,⟨(R u71 Z1174 71),Z6074,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2188,Z6909,Z2188,Z2188⟩,⟨Z3503,(R Z7689 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6406,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2452 u107 107),(R Z7075 u80 80),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3727,Z7824,Z3727,Z3727⟩⟩,⟨⟨Z695,Z5567,Z695,Z695⟩,⟨(R Z1654 u128 128),Z6727,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7248 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4964,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5805 u50 50) u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1992 7),(R Z6842 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3351,Z7535,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z316 7),(R Z5155 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6154,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2248,(R Z6941 u80 80),Z2248,Z2248⟩,⟨Z3566,Z7715,Z3566,Z3566⟩⟩,⟨⟨(R Z515 u12 12),Z5436,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 Z1541 126),Z6502,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z7129 u28 28),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3833⟩,⟨⟨(R u7 Z723 7),(R Z5596 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z6748,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2955 121),Z7283,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4346 u50 50)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5024 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R (R (R Z5858 u50 50) u53 53) u117 117),Z1105,Z1105⟩,⟨(R u38 Z2031 38),Z6860,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z3390,(R Z7588 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5216 u22 22) u50 50),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1361,(R Z6234 u80 80),Z1361,Z1361⟩,⟨(R u109 Z2328 109),(R Z6993 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3616,(R Z7749 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5490 u53 53) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1580,Z6602,Z1580,Z1580⟩,⟨Z2632,Z7158,Z2632,Z2632⟩,Z3882⟩,⟨⟨(R u1 Z817 1),(R (R Z5649 u53 53) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,Z6774,Z1765,Z1765⟩,⟨(R u57 Z3030 57),(R Z7414 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4490 u50 50) u100 100)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5061 u22 22) u84 84) u100 100),Z164,Z164⟩,⟨(R u7 Z1137 7),Z5994,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,(R Z6886 u80 80),Z2151,Z2151⟩,⟨Z3447,Z7613,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5249 u22 22) u100 100) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1387,(R Z6318 u80 80),Z1387,Z1387⟩,⟨(R u126 Z2393 126),Z7031,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3670,Z7778,Z3670,Z3670⟩⟩,⟨⟨(R u109 Z635 109),Z5519,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1600,Z6690,Z1600,Z1600⟩,⟨Z2665,(R Z7195 u80 80),Z2665,Z2665⟩,(R Z4086 u107 107)⟩,⟨⟨Z909,(R Z5691 u100 100),Z909,Z909⟩,⟨(R Z1817 u107 107),Z6799,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7453 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4659 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4680 u50 50) u53 53) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z915 u90 90),(R (R (R Z5703 u53 53) u100 100) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1825,Z6807,Z1825,Z1825⟩,⟨(R u126 Z3205 126),(R Z7463 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5088 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),Z6014,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6891 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3469,Z7627,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5268 u22 22) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,(R Z6338 u80 80),Z1392,Z1392⟩,⟨Z2411,Z7048,Z2411,Z2411⟩,⟨Z3694,Z7797,Z3694,Z3694⟩⟩,⟨⟨Z653,(R (R (R Z5528 u53 53) u100 100) u117 117),Z653,Z653⟩,⟨Z1605,(R Z6716 u80 80),Z1605,Z1605⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7211,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,(R (R Z4108 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4928 u22 22) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z956,(R (R Z5779 u53 53) u117 117),Z956,Z956⟩,⟨(R u54 (R u38 Z1936 38) 54),(R Z6829 u28 28),(R u54 (R u38 Z1936 38) 54),(R u54 (R u38 Z1936 38) 54)⟩,⟨Z3317,Z7515,Z3317,Z3317⟩⟩,⟨⟨(R Z297 u102 102),(R Z5125 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1205 u22 22) u56 56),Z6098,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2204,(R Z6922 u28 28),Z2204,Z2204⟩,⟨Z3519,Z7698,Z3519,Z3519⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5303 u22 22) u53 53) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1485,Z6430,Z1485,Z1485⟩,⟨Z2472,Z7091,Z2472,Z2472⟩,Z3759⟩,⟨⟨(R Z702 u80 80),(R Z5576 u50 50),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1659,Z6734,Z1659,Z1659⟩,⟨(R u57 Z2939 57),(R Z7254 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4979 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z5838 u50 50),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u71 Z2007 71),Z6848,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3359,Z7548,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5172 u50 50) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),Z6182,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2259,Z6962,Z2259,Z2259⟩,⟨Z3575,Z7729,Z3575,Z3575⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5445 u100 100) u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1554,(R Z6534 u28 28),Z1554,Z1554⟩,⟨(R u121 Z2547 121),(R Z7136 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3859⟩,⟨⟨(R u71 Z748 71),(R Z5623 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R Z6754 u28 28),Z1712,Z1712⟩,⟨(R u121 Z2963 121),(R Z7302 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4395⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5037,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R (R Z5871 u53 53) u117 117),Z1114,Z1114⟩,⟨(R u120 Z2076 120),Z6866,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3418,(R Z7593 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R u7 Z338 7),(R Z5228 u22 22),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1370,Z6258,Z1370,Z1370⟩,⟨(R u109 Z2339 109),Z7002,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3644,(R Z7759 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u76 Z596 76),(R Z5498 u50 50),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1585,Z6626,Z1585,Z1585⟩,⟨(R u116 Z2642 116),(R Z7178 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5668 u53 53) u100 100) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,(R (R Z6783 u28 28) u80 80),Z1771,Z1771⟩,⟨(R u121 Z3045 121),(R Z7427 u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4554 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4702,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z922,(R (R Z5755 u50 50) u107 107),Z922,Z922⟩,⟨Z1833,Z6811,Z1833,Z1833⟩,⟨Z3211,(R Z7469 u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5100 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),Z6034,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2173,Z6895,Z2173,Z2173⟩,⟨Z3473,(R Z7647 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u65 Z415 65),(R Z5276 u22 22),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u76 Z1430 76),Z6370,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u109 Z2429 109),Z7060,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3710,Z7802,Z3710,Z3710⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5547 u53 53) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6720,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7222,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4954 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),Z5788,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R u38 Z1946 38) u46 46),Z6833,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨Z3323,(R Z7523 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5132 u50 50) u84 84) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 Z1217 120),Z6122,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2212,Z6926,Z2212,Z2212⟩,⟨Z3525,Z7705,Z3525,Z3525⟩⟩,⟨⟨(R u76 Z479 76),(R Z5312 u22 22),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1496 u125 125),Z6450,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2481,Z7102,Z2481,Z2481⟩,Z3789⟩,⟨⟨(R u7 Z710 7),(R (R Z5582 u53 53) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1674 1),Z6739,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2946 57),Z7267,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4218 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4989,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1054,(R (R Z5843 u53 53) u117 117),Z1054,Z1054⟩,⟨(R u71 Z2016 71),Z6852,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3376,(R Z7568 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5178 u50 50) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6198,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2284 76),Z6967,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3593,(R Z7737 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u76 Z575 76),Z5468,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1562,(R Z6550 u28 28),Z1562,Z1562⟩,⟨(R u116 Z2590 116),Z7147,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3863⟩,⟨⟨Z768,Z5637,Z768,Z768⟩,⟨Z1758,Z6760,Z1758,Z1758⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7353 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4423 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5043 u50 50) u53 53) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1125 u118 118),Z5966,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2099 57),Z6874,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3427,Z7600,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z342 7),(R Z5237 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1375,Z6278,Z1375,Z1375⟩,⟨(R (R u109 Z2346 109) u125 125),Z7011,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3651,(R Z7765 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z602,(R (R Z5504 u53 53) u117 117),Z602,Z602⟩,⟨Z1590,Z6650,Z1590,Z1590⟩,⟨(R u116 Z2646 116),Z7184,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5674 u50 50) u100 100) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,(R Z6787 u80 80),Z1788,Z1788⟩,⟨(R u121 Z3057 121),(R Z7439 u80 80),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4594 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4911 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z932,(R Z5760 u107 107),Z932,Z932⟩,⟨(R Z1843 u52 52),Z6817,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z3254,(R Z7483 u80 80),Z3254,Z3254⟩⟩,⟨⟨Z247,(R (R Z5106 u84 84) u107 107),Z247,Z247⟩,⟨(R u71 Z1169 71),Z6050,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2185,Z6900,Z2185,Z2185⟩,⟨Z3498,Z7668,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5283 u22 22) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,Z6386,Z1461,Z1461⟩,⟨Z2437,(R (R Z7072 u28 28) u80 80),Z2437,Z2437⟩,⟨Z3719,Z7812,Z3719,Z3719⟩⟩,⟨⟨Z684,(R (R (R Z5555 u53 53) u107 107) u117 117),Z684,Z684⟩,⟨Z1634,Z6724,Z1634,Z1634⟩,⟨(R u120 Z2859 120),Z7243,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4960 u50 50),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,(R Z5801 u107 107),Z973,Z973⟩,⟨(R u7 Z1986 7),(R Z6839 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3333,(R Z7530 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z5151 u50 50) u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u120 Z1228 120),Z6142,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2244,(R Z6937 u80 80),Z2244,Z2244⟩,⟨Z3550,Z7709,Z3550,Z3550⟩⟩,⟨⟨Z506,Z5426,Z506,Z506⟩,⟨(R u126 Z1530 126),Z6478,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2501 u128 128),Z7123,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3824⟩,⟨⟨(R u7 Z719 7),(R (R Z5589 u100 100) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z6744,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2951 121),Z7274,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5000 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1075 u117 117),Z5852,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2022 71),Z6857,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3385,Z7581,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z330 71),(R Z5186 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1341,Z6218,Z1341,Z1341⟩,⟨(R u109 Z2323 109),Z6985,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3613,(R Z7744 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5477 u53 53) u107 107) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1574,Z6582,Z1574,Z1574⟩,⟨Z2613,Z7154,Z2613,Z2613⟩,Z3875⟩,⟨⟨(R Z783 u12 12),(R (R Z5643 u53 53) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1762 u100 100),Z6771,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z3021 57),(R Z7404 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4473 u100 100)⟩⟩,⟨⟨⟨Z160,(R (R Z5052 u53 53) u117 117),Z160,Z160⟩,⟨Z1129,Z5982,Z1129,Z1129⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6880,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3443,Z7607,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z363 71),(R Z5242 u22 22),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1381,(R Z6306 u80 80),Z1381,Z1381⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7027,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3658,Z7772,Z3658,Z3658⟩⟩,⟨⟨(R Z625 u45 45),(R Z5515 u50 50),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1595,Z6674,Z1595,Z1595⟩,⟨Z2651,(R Z7191 u80 80),Z2651,Z2651⟩,(R Z4054 u22 22)⟩,⟨⟨Z864,(R (R Z5679 u100 100) u107 107),Z864,Z864⟩,⟨(R Z1814 u100 100),Z6795,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7446 u28 28) u80 80),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4618 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4919 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,(R Z5774 u50 50),Z941,Z941⟩,⟨(R u38 Z1925 38),Z6821,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7496,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z287,(R (R Z5115 u84 84) u100 100),Z287,Z287⟩,⟨(R u71 Z1175 71),Z6078,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,Z6910,Z2194,Z2194⟩,⟨Z3505,(R Z7690 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5298 u22 22) u50 50),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1475,(R Z6410 u28 28),Z1475,Z1475⟩,⟨Z2454,(R Z7077 u80 80),Z2454,Z2454⟩,⟨Z3729,Z7827,Z3729,Z3729⟩⟩,⟨⟨Z696,(R (R Z5568 u53 53) u117 117),Z696,Z696⟩,⟨(R (R Z1655 u80 80) u128 128),Z6730,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7249 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z4165 u50 50) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4967 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5806 u50 50) u107 107),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),(R Z6843 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3352,Z7539,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5158 u84 84) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6166,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2250,(R Z6942 u80 80),Z2250,Z2250⟩,⟨Z3569,Z7717,Z3569,Z3569⟩⟩,⟨⟨(R Z518 u12 12),(R Z5437 u50 50),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u126 Z1542 126),Z6506,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z7130 u28 28),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3835⟩,⟨⟨(R u7 Z725 7),(R Z5608 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R Z6749 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2956 121),(R (R Z7297 u28 28) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4347 u50 50)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5025 u53 53) u107 107) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,(R (R (R Z5859 u50 50) u53 53) u117 117),Z1107,Z1107⟩,⟨Z2035,Z6862,Z2035,Z2035⟩,⟨Z3412,(R Z7589 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z334,(R (R (R Z5218 u22 22) u53 53) u117 117),Z334,Z334⟩,⟨(R Z1363 u28 28),Z6238,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u109 Z2330 109),(R Z6994 u28 28),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3618,(R Z7750 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u76 Z592 76),Z5492,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1581,Z6606,Z1581,Z1581⟩,⟨(R Z2634 u52 52),Z7163,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3883⟩,⟨⟨(R u1 Z823 1),Z5652,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1766,(R Z6779 u80 80),Z1766,Z1766⟩,⟨(R u57 Z3031 57),(R Z7415 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5063 u22 22) u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1139 7),Z5998,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6887,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3449,Z7614,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5251 u22 22) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1388,(R Z6322 u80 80),Z1388,Z1388⟩,⟨Z2401,Z7033,Z2401,Z2401⟩,⟨Z3672,Z7783,Z3672,Z3672⟩⟩,⟨⟨(R u109 Z641 109),(R Z5522 u100 100),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1601,Z6706,Z1601,Z1601⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7197 u80 80),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z4094⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z5694 u50 50) u53 53) u100 100) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1819,Z6800,Z1819,Z1819⟩,⟨(R u116 Z3105 116),(R Z7454 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R (R Z4660 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4686 u50 50),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5704 u53 53) u100 100) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1827,(R Z6808 u28 28),Z1827,Z1827⟩,⟨(R u126 Z3206 126),(R Z7464 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5089 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),Z6018,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2164,Z6892,Z2164,Z2164⟩,⟨Z3470,Z7629,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z5271 u22 22) u50 50),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1393,(R Z6346 u80 80),Z1393,Z1393⟩,⟨Z2418,Z7049,Z2418,Z2418⟩,⟨Z3696,Z7798,Z3696,Z3696⟩⟩,⟨⟨Z654,(R Z5530 u100 100),Z654,Z654⟩,⟨Z1606,Z6717,Z1606,Z1606⟩,⟨Z2825,Z7212,Z2825,Z2825⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4931 u22 22) u50 50),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,Z5782,Z958,Z958⟩,⟨(R u38 Z1937 38),Z6830,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3318,Z7517,Z3318,Z3318⟩⟩,⟨⟨(R Z298 u102 102),(R Z5126 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1206 u22 22) u56 56),(R Z6110 u80 80),(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,⟨Z2207,Z6923,Z2207,Z2207⟩,⟨Z3521,Z7700,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z467 76),(R Z5306 u22 22),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1487,Z6434,Z1487,Z1487⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7097 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3760⟩,⟨⟨(R Z704 u80 80),(R (R Z5577 u53 53) u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u1 Z1663 1),Z6735,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2940 57),Z7262,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4985 u50 50),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1049 u53 53),(R (R (R Z5839 u50 50) u53 53) u117 117),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2010 71),Z6849,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3372,Z7557,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z322 71),(R Z5173 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),Z6186,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2264 u12 12),Z6963,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3579,(R Z7733 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z531,(R (R (R Z5450 u53 53) u100 100) u117 117),Z531,Z531⟩,⟨Z1557,(R Z6538 u28 28),Z1557,Z1557⟩,⟨(R u121 Z2548 121),Z7138,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3860⟩,⟨⟨(R u71 Z749 71),(R Z5624 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u38 Z1713 38),Z6756,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7303 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4399 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5038 u53 53) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1116,Z5954,Z1116,Z1116⟩,⟨(R (R Z2078 u100 100) u102 102),Z6869,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3422,(R Z7594 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5229 u22 22) u50 50),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1372,Z6262,Z1372,Z1372⟩,⟨(R (R u109 Z2342 109) u125 125),Z7004,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3645,(R Z7760 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5499 u53 53) u117 117),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1586,Z6634,Z1586,Z1586⟩,⟨(R u116 Z2643 116),Z7179,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3915⟩,⟨⟨(R u65 Z847 65),(R Z5670 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,(R Z6784 u80 80),Z1773,Z1773⟩,⟨(R u121 Z3046 121),(R (R Z7434 u28 28) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4566 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4715 u53 53) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z924,(R Z5756 u107 107),Z924,Z924⟩,⟨Z1836,Z6812,Z1836,Z1836⟩,⟨Z3231,(R Z7470 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5101 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),Z6038,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,Z6896,Z2177,Z2177⟩,⟨Z3475,(R Z7648 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5278 u22 22) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1439 76),Z6374,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u109 Z2430 109),Z7061,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3713,Z7804,Z3713,Z3713⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5550,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6721 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2849 u53 53) u56 56),Z7223,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4956,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R (R Z5796 u50 50) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1977,Z6834,Z1977,Z1977⟩,⟨Z3324,(R Z7524 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z5133 u84 84) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1222,(R Z6130 u28 28),Z1222,Z1222⟩,⟨Z2213,Z6927,Z2213,Z2213⟩,⟨Z3545,Z7706,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z481 76),(R Z5419 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1497 u125 125),(R Z6454 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2482,Z7103,Z2482,Z2482⟩,Z3818⟩,⟨⟨(R u7 Z713 7),(R (R Z5583 u53 53) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1675 1),Z6740,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2947 57),Z7268,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4226 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4995 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1070,Z5845,Z1070,Z1070⟩,⟨(R u71 Z2018 71),Z6853,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3378,Z7569,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z5179 u50 50) u53 53) u84 84) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6202,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2287 76),Z6976,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3606,(R Z7741 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5469 u53 53) u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1563,(R Z6554 u28 28),Z1563,Z1563⟩,⟨Z2596,Z7148,Z2596,Z2596⟩,Z3864⟩,⟨⟨Z774,(R Z5638 u50 50),Z774,Z774⟩,⟨(R (R Z1759 u100 100) u102 102),Z6761,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z3018,(R Z7358 u28 28),Z3018,Z3018⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5046 u50 50),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5970 u80 80),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6875,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3428,Z7601,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5238 u22 22) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1376,(R Z6294 u80 80),Z1376,Z1376⟩,⟨(R (R u109 Z2347 109) u125 125),Z7012,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3653,(R Z7767 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z605,(R (R Z5505 u53 53) u117 117),Z605,Z605⟩,⟨Z1591,Z6654,Z1591,Z1591⟩,⟨(R u116 Z2647 116),Z7185,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3947⟩,⟨⟨(R u65 Z854 65),(R (R Z5675 u100 100) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,(R Z6788 u80 80),Z1790,Z1790⟩,⟨(R u121 Z3059 121),(R Z7440 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4912 u84 84) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,(R Z5768 u50 50),Z935,Z935⟩,⟨Z1871,Z6818,Z1871,Z1871⟩,⟨Z3255,(R Z7485 u80 80),Z3255,Z3255⟩⟩,⟨⟨(R Z268 u22 22),(R Z5108 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u71 Z1171 71),(R Z6062 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2186,(R Z6902 u80 80),Z2186,Z2186⟩,⟨Z3500,Z7672,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5284 u22 22) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6390,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u109 Z2441 109),(R Z7073 u80 80),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3722,Z7814,Z3722,Z3722⟩⟩,⟨⟨Z686,(R Z5557 u107 107),Z686,Z686⟩,⟨Z1637,Z6725,Z1637,Z1637⟩,⟨(R u120 Z2860 120),Z7244,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨Z35,Z4961,Z35,Z35⟩,⟨Z976,(R (R Z5802 u50 50) u107 107),Z976,Z976⟩,⟨(R u7 Z1987 7),(R Z6840 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3339,Z7531,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z314 7),(R Z5152 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1229 u84 84),Z6146,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2245,(R Z6938 u80 80),Z2245,Z2245⟩,⟨Z3563,Z7713,Z3563,Z3563⟩⟩,⟨⟨Z512,(R (R Z5427 u53 53) u117 117),Z512,Z512⟩,⟨(R u126 Z1535 126),Z6490,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2503 u80 80) u128 128),Z7124,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3825⟩,⟨⟨(R u7 Z720 7),(R Z5591 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z6745,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2952 121),Z7275,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5017 u53 53) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R (R (R Z5853 u50 50) u53 53) u117 117),Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z6858,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3386,Z7583,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5188 u53 53) u84 84) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1355,Z6222,Z1355,Z1355⟩,⟨(R u109 Z2325 109),Z6987,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3614,(R Z7745 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u76 Z586 76),(R Z5479 u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1578,Z6586,Z1578,Z1578⟩,⟨Z2625,Z7155,Z2625,Z2625⟩,Z3880⟩,⟨⟨Z811,Z5646,Z811,Z811⟩,⟨(R Z1763 u102 102),Z6772,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z3022 57),(R Z7406 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5053 u53 53) u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1132 7),Z5986,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6884,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3445,Z7608,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1384,(R (R Z6310 u28 28) u80 80),Z1384,Z1384⟩,⟨(R u126 Z2386 126),Z7028,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3663,Z7775,Z3663,Z3663⟩⟩,⟨⟨(R u109 Z629 109),Z5516,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1597,Z6678,Z1597,Z1597⟩,⟨Z2656,(R Z7193 u80 80),Z2656,Z2656⟩,Z4067⟩,⟨⟨(R (R Z887 u22 22) u50 50),(R (R Z5687 u50 50) u100 100),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6796 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7448 u28 28) u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4650 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4920 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z942,(R (R (R Z5775 u50 50) u53 53) u117 117),Z942,Z942⟩,⟨(R u38 Z1928 38),Z6822,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7497,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z294,(R (R Z5118 u84 84) u107 107),Z294,Z294⟩,⟨Z1182,Z6082,Z1182,Z1182⟩,⟨Z2196,Z6911,Z2196,Z2196⟩,⟨Z3506,(R Z7692 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z436,(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),Z436,Z436⟩,⟨Z1476,Z6418,Z1476,Z1476⟩,⟨Z2459,(R Z7078 u80 80),Z2459,Z2459⟩,⟨Z3754,Z7839,Z3754,Z3754⟩⟩,⟨⟨(R Z699 u80 80),Z5570,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6731,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u120 Z2914 120),(R Z7250 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R (R Z4166 u50 50) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4970 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R (R (R Z5807 u53 53) u107 107) u117 117),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z6844 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3353,Z7541,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5159 u50 50) u84 84) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),Z6170,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2253,Z6952,Z2253,Z2253⟩,⟨Z3570,Z7723,Z3570,Z3570⟩⟩,⟨⟨Z519,Z5438,Z519,Z519⟩,⟨(R u126 Z1546 126),Z6518,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2507,(R Z7132 u28 28),Z2507,Z2507⟩,Z3840⟩,⟨⟨(R u71 Z742 71),(R (R Z5613 u53 53) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z6750,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2957 121),(R Z7298 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4350⟩⟩,⟨⟨⟨Z87,(R Z5027 u107 107),Z87,Z87⟩,⟨Z1108,(R (R Z5864 u53 53) u117 117),Z1108,Z1108⟩,⟨(R u38 Z2041 38),Z6863,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3413,(R Z7590 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5223 u22 22) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),Z6242,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u109 Z2332 109),(R Z6995 u28 28),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3619,(R Z7751 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5493,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1582,Z6610,Z1582,Z1582⟩,⟨(R Z2637 u52 52),Z7167,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3885⟩,⟨⟨(R u1 Z827 1),(R (R Z5663 u100 100) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1767,(R Z6780 u80 80),Z1767,Z1767⟩,⟨(R u57 Z3032 57),(R Z7416 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4498 u53 53) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z5064 u22 22) u84 84) u107 107),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u7 Z1141 7),Z6002,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6888,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3452,Z7615,Z3452,Z3452⟩⟩,⟨⟨(R Z386 u80 80),(R (R (R (R Z5254 u22 22) u53 53) u100 100) u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1389,(R Z6326 u80 80),Z1389,Z1389⟩,⟨Z2406,Z7039,Z2406,Z2406⟩,⟨Z3689,Z7787,Z3689,Z3689⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z5523 u100 100) u107 107),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1602,Z6713,Z1602,Z1602⟩,⟨(R u116 Z2694 116),(R Z7198 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4099 u50 50)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5696 u50 50) u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1820,Z6801,Z1820,Z1820⟩,⟨(R u116 Z3106 116),(R Z7456 u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4691 u50 50),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z919,(R Z5707 u100 100),Z919,Z919⟩,⟨Z1829,Z6809,Z1829,Z1829⟩,⟨(R u126 Z3209 126),(R Z7465 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5096 u50 50) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),Z6026,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2167,Z6893,Z2167,Z2167⟩,⟨Z3471,(R Z7633 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u76 Z1426 76),Z6358,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2423 u45 45),(R Z7058 u28 28),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3707,Z7799,Z3707,Z3707⟩⟩,⟨⟨Z657,(R Z5531 u100 100),Z657,Z657⟩,⟨Z1614,Z6718,Z1614,Z1614⟩,⟨Z2842,(R Z7217 u28 28),Z2842,Z2842⟩,(R (R Z4122 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R (R Z5784 u53 53) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u54 (R u38 Z1940 38) 54),Z6831,(R u54 (R u38 Z1940 38) 54),(R u54 (R u38 Z1940 38) 54)⟩,⟨Z3319,Z7518,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z5128 u84 84) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1207 u56 56),Z6114,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2209,Z6924,Z2209,Z2209⟩,⟨Z3522,Z7701,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1490,Z6438,Z1490,Z1490⟩,⟨(R (R Z2477 u46 46) u64 64),Z7099,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3762⟩,⟨⟨Z705,Z5579,Z705,Z705⟩,⟨(R u1 Z1666 1),Z6737,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2941 57),Z7265,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4186 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4986,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1050,(R Z5841 u50 50),Z1050,Z1050⟩,⟨(R u71 Z2012 71),Z6850,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3373,Z7561,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5174 u53 53) u84 84) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),Z6190,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2267 u12 12),Z6964,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3589,(R Z7734 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z545 u107 107),(R Z5452 u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1559,(R Z6542 u28 28),Z1559,Z1559⟩,⟨(R Z2556 u117 117),Z7145,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3861⟩,⟨⟨(R u71 Z751 71),(R (R Z5634 u53 53) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u38 Z1723 38),Z6757,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4407 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5040,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1119,Z5958,Z1119,Z1119⟩,⟨Z2083,Z6870,Z2083,Z2083⟩,⟨Z3424,(R Z7596 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1373,Z6270,Z1373,Z1373⟩,⟨(R (R u109 Z2344 109) u125 125),Z7005,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3647,(R Z7762 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5501,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1588,Z6638,Z1588,Z1588⟩,⟨(R u116 Z2644 116),Z7181,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3923⟩,⟨⟨(R u65 Z849 65),(R Z5671 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,(R Z6785 u80 80),Z1782,Z1782⟩,⟨(R u121 Z3048 121),(R Z7436 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4567 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4719 u53 53) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,(R (R (R Z5757 u53 53) u107 107) u117 117),Z926,Z926⟩,⟨(R Z1839 u52 52),Z6813,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7475 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5102 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R Z6042 u80 80),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2180,Z6897,Z2180,Z2180⟩,⟨Z3489,Z7656,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5279 u22 22) u50 50) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6378,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u109 Z2431 109),Z7063,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3715,Z7808,Z3715,Z3715⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5552 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6722,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2850 u56 56),Z7224,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4957 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R (R (R Z5798 u53 53) u107 107) u117 117),Z969,Z969⟩,⟨(R u7 Z1981 7),Z6835,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3326,(R Z7526 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R (R Z5134 u53 53) u84 84) u100 100) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1223 120),Z6134,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2242,Z6928,Z2242,Z2242⟩,⟨Z3546,Z7707,Z3546,Z3546⟩⟩,⟨⟨Z484,Z5424,Z484,Z484⟩,⟨(R Z1498 u125 125),Z6466,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2485,Z7120,Z2485,Z2485⟩,Z3821⟩,⟨⟨(R u7 Z714 7),Z5586,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z6741,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7269,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4231 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4997 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1072 u117 117),(R (R Z5848 u53 53) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2019 71),Z6855,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3382,(R Z7578 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5181 u50 50) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6206,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6982 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3609,(R Z7742 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u76 Z580 76),Z5471,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1564,(R Z6566 u28 28),Z1564,Z1564⟩,⟨(R u116 Z2602 116),Z7149,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3866⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5639 u50 50) u53 53) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6763,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u57 Z3019 57),Z7373,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4455 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5047 u53 53) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1127 u118 118),Z5974,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2117 121),Z6877,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3430,Z7602,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z344 7),(R Z5240 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1377,(R Z6298 u80 80),Z1377,Z1377⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7017,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3654,Z7769,Z3654,Z3654⟩⟩,⟨⟨Z620,Z5508,Z620,Z620⟩,⟨Z1592,Z6662,Z1592,Z1592⟩,⟨(R u116 Z2648 116),(R Z7188 u80 80),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3955⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5676 u53 53) u100 100) u107 107) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,(R Z6789 u80 80),Z1791,Z1791⟩,⟨(R Z3069 u107 107),(R (R Z7444 u28 28) u80 80),(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R (R (R Z4608 u53 53) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4915 u50 50) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z938,(R (R Z5770 u53 53) u117 117),Z938,Z938⟩,⟨(R (R Z1897 u45 45) u53 53),(R Z6819 u28 28),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨Z3256,(R Z7491 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z284,(R Z5113 u84 84),Z284,Z284⟩,⟨(R u71 Z1172 71),Z6070,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2187,(R Z6907 u28 28),Z2187,Z2187⟩,⟨Z3501,(R Z7688 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5292 u22 22) u50 50),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6402,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u109 Z2443 109),(R Z7074 u80 80),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3725,Z7823,Z3725,Z3725⟩⟩,⟨⟨Z687,(R Z5566 u50 50),Z687,Z687⟩,⟨Z1643,Z6726,Z1643,Z1643⟩,⟨(R Z2877 u117 117),Z7245,(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4962 u53 53) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),Z982,Z982⟩,⟨(R u7 Z1990 7),(R Z6841 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3341,Z7532,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5153 u53 53) u84 84) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,Z6150,Z1235,Z1235⟩,⟨Z2247,(R Z6939 u80 80),Z2247,Z2247⟩,⟨Z3564,Z7714,Z3564,Z3564⟩⟩,⟨⟨(R Z514 u12 12),Z5429,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 Z1536 126),(R Z6494 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z7128 u28 28),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3830⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5594 u53 53) u100 100) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),Z6747,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2953 121),Z7278,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5023 u50 50) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1104,(R Z5856 u50 50),Z1104,Z1104⟩,⟨Z2030,Z6859,Z2030,Z2030⟩,⟨Z3388,Z7584,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z332 71),(R Z5192 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,Z6230,Z1358,Z1358⟩,⟨(R u109 Z2326 109),(R Z6992 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3615,(R Z7747 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u76 Z587 76),(R Z5488 u50 50),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1579,Z6598,Z1579,Z1579⟩,⟨Z2626,Z7157,Z2626,Z2626⟩,Z3881⟩,⟨⟨(R u1 Z814 1),(R (R Z5648 u53 53) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1764 u100 100) u102 102),Z6773,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u57 Z3029 57),(R (R Z7413 u28 28) u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5056,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1135 7),(R Z5990 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z6885,Z2136,Z2136⟩,⟨Z3446,Z7609,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5248 u22 22) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1386,(R Z6314 u80 80),Z1386,Z1386⟩,⟨(R u126 Z2390 126),Z7030,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3668,Z7777,Z3668,Z3668⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z5517 u53 53) u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1598,Z6686,Z1598,Z1598⟩,⟨Z2658,(R Z7194 u80 80),Z2658,Z2658⟩,Z4082⟩,⟨⟨Z897,(R (R (R Z5689 u53 53) u100 100) u117 117),Z897,Z897⟩,⟨(R (R Z1816 u100 100) u107 107),Z6798,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7449 u28 28) u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4925 u22 22) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,(R Z5777 u50 50),Z943,Z943⟩,⟨(R u38 Z1931 38),Z6823,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7502 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z5121 u50 50) u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1187,Z6086,Z1187,Z1187⟩,⟨Z2198,Z6912,Z2198,Z2198⟩,⟨Z3512,(R Z7693 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z440,(R (R Z5301 u22 22) u50 50),Z440,Z440⟩,⟨Z1481,Z6422,Z1481,Z1481⟩,⟨Z2461,Z7088,Z2461,Z2461⟩,⟨Z3756,Z7843,Z3756,Z3756⟩⟩,⟨⟨(R Z700 u80 80),Z5571,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6732,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7252 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4973 u50 50),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1044 u22 22),(R Z5810 u107 107),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u7 Z1996 7),(R Z6845 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3355,Z7542,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5160 u84 84) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1274 121),(R Z6174 u80 80),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2254,Z6954,Z2254,Z2254⟩,⟨Z3572,Z7724,Z3572,Z3572⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z5439 u53 53) u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1547 u90 90),Z6522,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2541 121),(R Z7133 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3854⟩,⟨⟨(R u71 Z745 71),(R Z5618 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z6751,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2961 121),(R Z7299 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4364⟩⟩,⟨⟨⟨Z88,(R Z5028 u107 107),Z88,Z88⟩,⟨Z1110,(R (R Z5865 u53 53) u117 117),Z1110,Z1110⟩,⟨(R Z2055 u56 56),Z6864,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3415,(R Z7591 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z336 7),(R Z5225 u22 22),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1368,Z6246,Z1368,Z1368⟩,⟨(R u109 Z2334 109),(R Z6996 u28 28),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3620,(R Z7753 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5494 u50 50),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1583,Z6614,Z1583,Z1583⟩,⟨(R Z2638 u52 52),Z7169,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3886⟩,⟨⟨(R u65 Z840 65),(R Z5665 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1768,(R Z6781 u80 80),Z1768,Z1768⟩,⟨(R u57 Z3033 57),(R Z7418 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4500 u53 53) u100 100) u117 117)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z5067 u22 22) u50 50) u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1143 7),Z6006,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2160 u58 58),Z6889,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3454,Z7623,Z3454,Z3454⟩⟩,⟨⟨Z387,(R (R Z5256 u22 22) u100 100),Z387,Z387⟩,⟨Z1390,(R Z6330 u80 80),Z1390,Z1390⟩,⟨Z2407,Z7045,Z2407,Z2407⟩,⟨Z3691,Z7791,Z3691,Z3691⟩⟩,⟨⟨Z646,(R Z5525 u100 100),Z646,Z646⟩,⟨Z1603,Z6714,Z1603,Z1603⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7199 u80 80),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z4102⟩,⟨⟨(R Z913 u84 84),(R Z5700 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1822,Z6802,Z1822,Z1822⟩,⟨(R u116 Z3117 116),(R Z7457 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4674 u50 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33620 ok33620)
