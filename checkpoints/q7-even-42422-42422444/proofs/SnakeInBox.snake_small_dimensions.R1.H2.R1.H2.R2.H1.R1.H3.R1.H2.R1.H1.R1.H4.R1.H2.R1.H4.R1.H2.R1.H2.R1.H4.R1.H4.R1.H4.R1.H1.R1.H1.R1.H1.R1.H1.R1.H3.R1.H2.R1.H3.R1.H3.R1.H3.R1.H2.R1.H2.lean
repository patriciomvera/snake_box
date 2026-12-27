import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s31233 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035933476472012864) (lf 57349) (lf 57349)) (node (lf 15235063971) (lf 8412616119798322495546) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 6272586614173472079880) (lf 125908377182403) (lf 125908377182403)) (node (lf 136354878750920) (lf 7305703376888051138596) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 900799099506311300) (lf 1117018061242564708) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 9150620998433449492552) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385788735498) (lf 8781623031379431981064) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121139288) (lf 909828291207708714) (lf 8121139288) (lf 8121139288))) (node (node (lf 1712273) (lf 102260353220648) (lf 1712273) (lf 1712273)) (node (lf 12550856883) (lf 1103464381473275916) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530437) (lf 7674755338759085572108) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195173) (lf 7674737355146901635140) (lf 3195173) (lf 3195173))) (node (node (lf 711654513434574986) (lf 9150539918246993887276) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 35738356244527) (lf 1103512761998884906) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332622901328) (lf 855785094336987158) (lf 53332622901328) (lf 53332622901328)) (lf 1116978478823964700))) (node (node (node (lf 1597573) (lf 109960223342664) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 7822320312737077985344) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 828753600028393480) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958095) (lf 7674737337554715590692) (lf 1958095) (lf 1958095))) (node (node (lf 95118293082253) (lf 7822239228152575868956) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577741) (lf 1035944469642133588) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 6051207673089068548108) (lf 6376005711) (lf 6376005711)) (node (lf 16040845503) (lf 972878686393663536) (lf 16040845503) (lf 16040845503))) (node (node (lf 5704491029) (lf 109958276907048) (lf 5704491029) (lf 5704491029)) (node (lf 105015777091763) (lf 1103473178103300116) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232641372183) (lf 7453232284685629177876) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244337) (lf 8191291228506517274698) (lf 3244337) (lf 3244337))) (node (node (lf 10537312397) (lf 1026915280154820652) (lf 10537312397) (lf 10537312397)) (node (lf 12819325087) (lf 1103512763341062206) (lf 12819325087) (lf 12819325087)) (node (lf 7181492323) (lf 8191246163922941165590) (lf 7181492323) (lf 7181492323)) (lf 125353386082344))) (node (node (node (lf 1409392645) (lf 1117009264881107028) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 1026926274868363328) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 7453277314084833198088) (lf 44535120453701) (lf 44535120453701)) (node (lf 811059) (lf 7453277330577507614758) (lf 811059) (lf 811059))) (node (node (lf 647199) (lf 900805694495195164) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 1026943867054456922) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 7305649320498383061004) (lf 16040714439) (lf 16040714439)) (node (lf 3178761) (lf 8191327243009885143088) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279781031942) (lf 136347495645224) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 1103496267982045206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900407449987498068) (lf 8191237155624174780436) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3342673)) (node (node (lf 1564831) (lf 8486403093894271664182) (lf 1564831) (lf 1564831)) (node (lf 12953559217) (lf 1103512764549021776) (lf 12953559217) (lf 12953559217)) (node (lf 15369789605) (lf 891813891624452122) (lf 15369789605) (lf 15369789605)) (lf 1026915279751708679))) (node (node (node (lf 1105927) (lf 123154631229530) (lf 1105927) (lf 1105927)) (node (lf 32438613270563) (lf 1026930672914841672) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912455614601) (lf 7453367386077380771848) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007253) (lf 7674737338654227218470) (lf 2007253) (lf 2007253))) (node (node (lf 7600842271574581133446) (lf 900814488306286632) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055115281) (lf 1103458883646619656) (lf 26941055115281) (lf 26941055115281)) (node (lf 1008921229322158224) (lf 7674638245168773726220) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3326223) (lf 972888582535184458) (lf 3326223) (lf 3326223))) (node (node (lf 1515657) (lf 8412553061706957799468) (lf 1515657) (lf 1515657)) (node (lf 105015911276699) (lf 1103492970386636836) (lf 105015911276699) (lf 105015911276699)) (node (lf 50033282596890) (lf 6272631657866327261206) (lf 50033282596890) (lf 50033282596890)) (lf 9060401163)) (node (node (lf 12953297041) (lf 1026920777310224438) (lf 12953297041) (lf 12953297041)) (node (lf 14161633475) (lf 7305577260705321746440) (lf 14161633475) (lf 14161633475)) (node (lf 15503777959) (lf 7969930273233320935450) (lf 15503777959) (lf 15503777959)) (lf 1116992772206690358)))) (node (node (node (node (lf 548869) (lf 954873081494143048) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 1026922976333447226) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276696404162) (lf 7674539163777948139528) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 60480320978986) (lf 882806693040783396) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 352267) (lf 1117019160754192486) (lf 352267) (lf 352267)) (node (lf 26391299260428) (lf 116555346788436) (lf 26391299260428) (lf 26391299260428)) (node (lf 113263322349706) (lf 6124985642184786214924) (lf 113263322349706) (lf 113263322349706)) (node (lf 16711884985) (lf 7674728333653995716650) (lf 16711884985) (lf 16711884985))) (node (node (lf 1812111379) (lf 1116994970222805032) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 1103475376589717516) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 7969930265536739541004) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227943) (lf 7674755369545411149892) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 1035922479141011500) (lf 1286173) (lf 1286173)) (node (lf 34638576148511) (lf 1103500667773452336) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510280784) (lf 972878684648833046) (lf 6510280784) (lf 6510280784)) (lf 100059182333963))) (node (node (node (lf 1204363) (lf 1117002666804314123) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 8412616123096857378880) (lf 125355399856260) (lf 125355399856260)) (node (lf 56630687948871) (lf 7674593206973476683784) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958097) (lf 8191264186018032074788) (lf 1958097) (lf 1958097))) (node (node (lf 774698310208405636) (lf 819740901202378780) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 126450683035734) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731147) (lf 7674521151578461880332) (lf 7449731147) (lf 7449731147)) (node (lf 15973728446) (lf 7453367408067613327408) (lf 15973728446) (lf 15973728446))) (node (node (lf 14295408787) (lf 1008922871206674472) (lf 14295408787) (lf 14295408787)) (node (lf 135802505339063) (lf 1103489670777962516) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 7305703368091958116372) (lf 1777753) (lf 1777753)) (lf 3277119)) (node (node (lf 103914386137229) (lf 7379535399074901999670) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 1103500669115629636) (lf 1581121) (lf 1581121)) (node (lf 7181459491) (lf 6272631660065350516762) (lf 7181459491) (lf 7181459491)) (lf 126453166161960))) (node (node (node (lf 4630683653) (lf 6040502283) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583015338118) (lf 9150593972437638709312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 855785093397463048) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007267) (lf 891813892429758502) (lf 2007267) (lf 2007267))) (node (node (lf 1302673) (lf 1116978477548617756) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 1117018059967332442) (lf 11879702699) (lf 11879702699)) (node (lf 5436465225) (lf 8781388846397831544844) (lf 5436465225) (lf 5436465225)) (node (lf 3293449) (lf 891820490707484740) (lf 3293449) (lf 3293449))) (node (node (lf 1237141) (lf 125351439925288) (lf 1237141) (lf 1237141)) (node (lf 16711622839) (lf 1103472078994309146) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930389) (lf 8191246162823429537812) (lf 136904298930389) (lf 136904298930389)) (lf 3342687)) (node (node (lf 14966579355) (lf 954863182601158710) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 6272523563778688778248) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 999900282681540634) (lf 1892455) (lf 1892455)) (lf 94567328989228))) (node (node (node (lf 581639) (lf 136347495645195) (lf 581639) (lf 581639)) (node (lf 90068884532267570048622602) (lf 1008916274136957000) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119311039013061) (lf 7453376393276635529224) (lf 119311039013061) (lf 119311039013061)) (node (lf 8121147447) (lf 7969903258232626429990) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957261) (lf 1008900880973791272) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 1103472077786349576) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107619411) (lf 909828289194442764) (lf 6107619411) (lf 6107619411)) (node (lf 3277077) (lf 999913478834339920) (lf 3277077) (lf 3277077))) (node (node (lf 972878684649324680) (lf 900814489246040108) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 855787295844155546) (lf 1103478676869480486) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123160135106716) (lf 7969732112650693017622) (lf 123160135106716) (lf 123160135106716)) (lf 819740903416971292)) (node (node (lf 1843345) (lf 8486511180285328752694) (lf 1843345) (lf 1843345)) (node (lf 4899512387) (lf 8191020976244990836744) (lf 4899512387) (lf 4899512387)) (node (lf 131407143297191) (lf 7453232293481722200100) (lf 131407143297191) (lf 131407143297191)) (lf 102263910219834)))) (node (node (node (node (lf 286739) (lf 1008916274136809479) (lf 286739) (lf 286739)) (node (lf 2751766563) (lf 8412724206189379584058) (lf 2751766563) (lf 2751766563)) (node (lf 1026937276495052932) (lf 828752500516749320) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941677) (lf 972878685588357156) (lf 1941677) (lf 1941677))) (node (node (lf 1400971) (lf 837755296490520604) (lf 1400971) (lf 1400971)) (node (lf 103915460059301) (lf 1117009263874228308) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436383245) (lf 7010429357724455305228) (lf 5436383245) (lf 5436383245)) (node (lf 2007229) (lf 7674755355251759988778) (lf 2007229) (lf 2007229))) (node (node (lf 14161191059) (lf 105559156588584) (lf 14161191059) (lf 14161191059)) (node (lf 3355738132) (lf 1103492968776024076) (lf 3355738132) (lf 3355738132)) (node (lf 9002984002601856041108) (lf 7969669061156398088212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162411) (lf 7674755370644922777670) (lf 3162411) (lf 3162411))) (node (node (lf 15944663597068) (lf 1026915279752085548) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953575611) (lf 134703463465030) (lf 12953575611) (lf 12953575611)) (node (lf 15101321425) (lf 8191210135125922136086) (lf 15101321425) (lf 15101321425)) (lf 109960491499560))) (node (node (node (lf 1597587) (lf 116557561380948) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 8486457142587358347328) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821735768159698950) (lf 828755799051681800) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941681) (lf 8191327236412815376420) (lf 1941681) (lf 1941681))) (node (node (lf 253969) (lf 864776896402423836) (lf 253969) (lf 253969)) (node (lf 8707709976289488437388) (lf 123152416637014) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448523) (lf 828747003226963980) (lf 14027448523) (lf 14027448523)) (node (lf 3195139) (lf 7969885249331675054128) (lf 3195139) (lf 3195139))) (node (node (lf 954848892909928580) (lf 6040502312) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841239) (lf 1103466581167652886) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348809) (lf 891813891221798932) (lf 53332287348809) (lf 53332287348809)) (lf 3227975)) (node (node (lf 2080595991) (lf 7379562420672666271798) (lf 2080595991) (lf 2080595991)) (node (lf 532528) (lf 1103503967784779846) (lf 532528) (lf 532528)) (node (lf 1035953273856082082) (lf 6272640667264605274138) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 136348770959400))) (node (node (node (lf 11074084997) (lf 123154631229526) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 1116998268758081600) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166948361) (lf 936849886690279432) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023635) (lf 999900283486847014) (lf 2023635) (lf 2023635))) (node (node (lf 1433739) (lf 9150593952646429409308) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 8486529217773582450784) (lf 11745452199) (lf 11745452199)) (node (lf 5436416017) (lf 7453232280287582666764) (lf 5436416017) (lf 5436416017)) (node (lf 3244301) (lf 999906881764573252) (lf 3244301) (lf 3244301))) (node (node (lf 1515671) (lf 7379517379178834346028) (lf 1515671) (lf 1515671)) (node (lf 34638576050203) (lf 1103496268250480666) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272265) (lf 7969930269934786052116) (lf 15101272265) (lf 15101272265)) (lf 3309935)) (node (node (lf 1302685) (lf 9150539923744552026166) (lf 1302685) (lf 1302685)) (node (lf 3615931174303144902723) (lf 7305541231908302716936) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 531485236082262054) (lf 7305793443383040573466) (lf 531485236082262054) (lf 531485236082262054)) (lf 900819990092513334))) (node (node (node (lf 1630343) (lf 1026943867054456843) (lf 1630343) (lf 1630343)) (node (lf 6862972516324592599178) (lf 8412724213885960978504) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119310502109321) (lf 8781541966586139164680) (lf 119310502109321) (lf 119310502109321)) (node (lf 2040055) (lf 8191291208715307974694) (lf 2040055) (lf 2040055))) (node (node (lf 9731940489) (lf 1116987273641295912) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 1103489669972656136) (lf 11879686289) (lf 11879686289)) (node (lf 116562394103954) (lf 7453340366678639755276) (lf 116562394103954) (lf 116562394103954)) (node (lf 3277079) (lf 1071978769453793374) (lf 3277079) (lf 3277079))) (node (node (lf 32437673615379) (lf 8486403088396713525292) (lf 32437673615379) (lf 32437673615379)) (node (lf 12685107373) (lf 1103492970520854566) (lf 12685107373) (lf 12685107373)) (node (lf 53332690001951) (lf 7674593214670058078230) (lf 53332690001951) (lf 53332690001951)) (lf 900805696709787676)) (node (node (lf 1335331) (lf 1026920777712959542) (lf 1335331) (lf 1335331)) (node (lf 5704851525) (lf 6493929528659879837704) (lf 5704851525) (lf 5704851525)) (node (lf 16711999717) (lf 7010528450110397169700) (lf 16711999717) (lf 16711999717)) (lf 1035930178205564986)))) (node (node (node (node (lf 1106053) (lf 1026930675263766600) (lf 1106053) (lf 1106053)) (node (lf 6778331173) (lf 1026922976736215098) (lf 6778331173) (lf 6778331173)) (node (lf 47833655337027) (lf 7674584199774221926408) (lf 47833655337027) (lf 47833655337027)) (node (lf 1648378493627121710) (lf 7305793448880598712356) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 3020038157) (lf 1116978477548240924) (lf 3020038157) (lf 3020038157)) (node (lf 103915728511141) (lf 9150593983432754987092) (lf 103915728511141) (lf 103915728511141)) (node (lf 5369266188) (lf 7674512144379207122956) (lf 5369266188) (lf 5369266188)) (node (lf 134156258083004) (lf 882806693846089776) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 14161240211) (lf 109956934729768) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 1103512759985618956) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 7674584206371291693076) (lf 52232775721031) (lf 52232775721031)) (node (lf 3309867) (lf 8191291226307494019142) (lf 3309867) (lf 3309867))) (node (node (lf 12684861595) (lf 8412724198492798189612) (lf 12684861595) (lf 12684861595)) (node (lf 105015911309487) (lf 134705074077790) (lf 105015911309487) (lf 105015911309487)) (node (lf 1013431976714764496) (lf 7969876227838769135638) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 9060433960))) (node (node (node (lf 872488965) (lf 1008922874092453972) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 1008911876090413120) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035937878814244998) (lf 7969759126551875895304) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 974947) (lf 7453250308979743342630) (lf 974947) (lf 974947))) (node (node (lf 385035) (lf 900805693421453340) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 1117018059967332438) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 6493992581253686394892) (lf 13893198023) (lf 13893198023)) (node (lf 3285391) (lf 8191264192615101841456) (lf 3285391) (lf 3285391))) (node (node (lf 10256632915856606773254) (lf 7114244136) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7010591510958326464662) (lf 134702523662358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769429) (lf 7453340371076686266388) (lf 66526963769429) (lf 66526963769429)) (lf 3195211)) (node (node (lf 6375596055) (lf 900819986804178998) (lf 6375596055) (lf 6375596055)) (node (lf 12953575609) (lf 1103503968053215306) (lf 12953575609) (lf 12953575609)) (node (lf 6778798116) (lf 828755800259641370) (lf 6778798116) (lf 6778798116)) (lf 954857688331354156))) (node (node (node (lf 13221601413) (lf 136348502523990) (lf 13221601413) (lf 13221601413)) (node (lf 26391030841380) (lf 954873079279550536) (lf 26391030841380) (lf 26391030841380)) (node (lf 119310502125765) (lf 7305766411889671651336) (lf 119310502125765) (lf 119310502125765)) (node (lf 1728691) (lf 7453367402570055188518) (lf 1728691) (lf 1728691))) (node (node (lf 1695879) (lf 9150620974244193681436) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 1117015860944126048) (lf 16040452263) (lf 16040452263)) (node (lf 15101206735) (lf 828759097855049740) (lf 15101206735) (lf 15101206735)) (node (lf 3211535) (lf 972886383511928902) (lf 3211535) (lf 3211535))) (node (node (lf 1220745) (lf 8412535047308448284716) (lf 1220745) (lf 1220745)) (node (lf 32438948806682) (lf 1103478676735262756) (lf 32438948806682) (lf 32438948806682)) (node (lf 52232909840411) (lf 7010456384819777716246) (lf 52232909840411) (lf 52232909840411)) (lf 3219847)) (node (node (lf 15101075615) (lf 1035927976699150390) (lf 15101075615) (lf 15101075615)) (node (lf 15235326147) (lf 5534689829625983565832) (lf 15235326147) (lf 15235326147)) (node (lf 16040911047) (lf 7969885237237047148570) (lf 16040911047) (lf 16040911047)) (lf 100064886997046))) (node (node (node (lf 9740205138888510980100) (lf 1035953267681312868) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 837765199679471754) (lf 8486529204579442917448) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14564270217) (lf 8781559980984648679432) (lf 14564270217) (lf 14564270217)) (node (lf 16577781943) (lf 7305703380186586021930) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187977) (lf 1026920777309929512) (lf 1187977) (lf 1187977)) (node (lf 450611) (lf 1103500665089097736) (lf 450611) (lf 450611)) (node (lf 48384216547396) (lf 7969876222341210996748) (lf 48384216547396) (lf 48384216547396)) (node (lf 3195163) (lf 7969885257028256448574) (lf 3195163) (lf 3195163))) (node (node (lf 85232590831888008332066826) (lf 954857685043019820) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12684992669) (lf 1103512761730449446) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 7453250300183650320406) (lf 15101321375) (lf 15101321375)) (lf 85771235835932)) (node (node (lf 2886000675) (lf 7379562422871689527354) (lf 2886000675) (lf 2886000675)) (node (lf 6778691653) (lf 7453160220494521352200) (lf 6778691653) (lf 6778691653)) (node (lf 2040037) (lf 8781415881189735350308) (lf 2040037) (lf 2040037)) (lf 900825487650652224))))) (node (node (node (node (node (lf 90117) (lf 1116998269764829248) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 8486403096093294919738) (lf 11476983971) (lf 11476983971)) (node (lf 125908377215173) (lf 828747002958528520) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076801099) (lf 7453277329477995986980) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1138699) (lf 126450951569419) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 1117002666804592712) (lf 26941055082509) (lf 26941055082509)) (node (lf 113263322349706) (lf 5534689831825006821388) (lf 113263322349706) (lf 113263322349706)) (node (lf 991320) (lf 7453340383171314171946) (lf 991320) (lf 991320))) (node (node (lf 14027202705) (lf 1008908577555300392) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 1103466580496564236) (lf 12282388643) (lf 12282388643)) (node (lf 121510330785989) (lf 7969903243938975268876) (lf 121510330785989) (lf 121510330785989)) (node (lf 3309861) (lf 7969885260326791331908) (lf 3309861) (lf 3309861))) (node (node (lf 837756402579759242) (lf 94564040491052) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 35738356244511) (lf 1103490772168654896) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510329944) (lf 891813891356016662) (lf 6510329944) (lf 6510329944)) (lf 94560953106443))) (node (node (node (lf 1204359) (lf 109960491778120) (lf 1204359) (lf 1204359)) (node (lf 94569074278532) (lf 900825484362317888) (lf 94569074278532) (lf 94569074278532)) (node (lf 47834057990211) (lf 7231871349203642138632) (lf 47834057990211) (lf 47834057990211)) (node (lf 1958063) (lf 7969885242734605287460) (lf 1958063) (lf 1958063))) (node (node (lf 95118293049477) (lf 819740899860201500) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460010125) (lf 9150621005030519259220) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 7231799293808627335180) (lf 7449747535) (lf 7449747535)) (node (lf 16510730462) (lf 1071957878195994672) (lf 16510730462) (lf 16510730462))) (node (node (lf 5704425477) (lf 1117002666804314152) (lf 5704425477) (lf 5704425477)) (node (lf 101717107957927) (lf 1103475377126588436) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 7674593213570546450452) (lf 65426780905495) (lf 65426780905495)) (node (lf 3309873) (lf 8191327257303536304202) (lf 3309873) (lf 3309873))) (node (node (lf 12684861589) (lf 9150611975841031946284) (lf 12684861589) (lf 12684861589)) (node (lf 12819292335) (lf 1103490773510832196) (lf 12819292335) (lf 12819292335)) (node (lf 6913024067) (lf 7674755344256643710998) (lf 6913024067) (lf 6913024067)) (lf 125351036780555))) (node (node (node (lf 2483134469) (lf 1117009263874179083) (lf 2483134469) (lf 2483134469)) (node (lf 127005338427555) (lf 1035933474257322048) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933166964805) (lf 7674638242969750470664) (lf 48933166964805) (lf 48933166964805)) (node (lf 679987) (lf 7969786164642314584102) (lf 679987) (lf 679987))) (node (node (lf 81605370723245044590002182) (lf 9150485866255372320796) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 1117015860944044122) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 7453223273088327909388) (lf 16040845519) (lf 16040845519)) (node (lf 3211529) (lf 891817192172601406) (lf 3211529) (lf 3211529))) (node (node (lf 10671546515) (lf 1026943867054456872) (lf 10671546515) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 1103500666028621846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900403601495457864) (lf 7453376399873705295892) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3178841)) (node (node (lf 1826975) (lf 900819988146356278) (lf 1826975) (lf 1826975)) (node (lf 12953526449) (lf 1103512765488545886) (lf 12953526449) (lf 12953526449)) (node (lf 15906676933) (lf 909828290133966874) (lf 15906676933) (lf 15906676933)) (lf 1026915279751708683))) (node (node (node (lf 73735) (lf 126450683035659) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 1035937872303800392) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564270279) (lf 7674728314962298044424) (lf 14564270279) (lf 14564270279)) (node (lf 2023543) (lf 7969885243834116915238) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 954857684640038952) (lf 1187857) (lf 1187857)) (node (lf 91880723694654925561987088) (lf 1103463281693196296) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728595) (lf 7969786150348663422988) (lf 1728595) (lf 1728595)) (node (lf 3178773) (lf 999910180299456586) (lf 3178773) (lf 3178773))) (node (node (lf 1777801) (lf 9150422824656682041388) (lf 1777801) (lf 1777801)) (node (lf 105015911211163) (lf 1103496268921569316) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 828752501456273430) (lf 15101305045) (lf 15101305045)) (lf 85770966990876)) (node (node (lf 15100780689) (lf 100062672404534) (lf 15100780689) (lf 15100780689)) (node (lf 15235375299) (lf 7453151213295266594824) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 6272640672762163413028) (lf 131407143526599) (lf 131407143526599)) (lf 1116992772475125814)))) (node (node (node (node (lf 155659) (lf 109960223178824) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 1116994970223034426) (lf 15235113123) (lf 15235113123)) (node (lf 954873085387358340) (lf 7969687068957837836296) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 60480320782378) (lf 891813892295540772) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 614411) (lf 136347495776267) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 1117009263874195540) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436432453) (lf 6272559594774731063308) (lf 5436432453) (lf 5436432453)) (node (lf 1121531563521802424) (lf 7969876238833885413418) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1812127763) (lf 900825483422728232) (lf 1812127763) (lf 1812127763)) (node (lf 837769598262853778) (lf 134702523580428) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510330671253) (lf 8191327223218675843084) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260711) (lf 7969930296323065118788) (lf 3260711) (lf 3260711))) (node (node (lf 15944730714125) (lf 94565114232876) (lf 15944730714125) (lf 15944730714125)) (node (lf 96111964126363120197550110) (lf 1103503966308384816) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321437) (lf 1071957876451164182) (lf 15101321437) (lf 15101321437)) (lf 100064886702120))) (node (node (node (lf 1335435) (lf 1117002668079775816) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 8486403099391829803072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 7969741112153366380552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958065) (lf 8781559996377811468324) (lf 1958065) (lf 1958065))) (node (node (lf 774704907479523466) (lf 9150404801462079504412) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707655931444491223180) (lf 136347495645270) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989319) (lf 6051225687487578062860) (lf 6375989319) (lf 6375989319)) (node (lf 135255903944894) (lf 7969876242132420296752) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 117108525670547) (lf 1026937269984591912) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 1103492969312894996) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 7453277320681902964756) (lf 53332287348821) (lf 53332287348821)) (lf 3350935)) (node (node (lf 121506572181645) (lf 8412553067204515938358) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362584112) (lf 1103512763743715396) (lf 4362584112) (lf 4362584112)) (node (lf 15369789635) (lf 6493992588950267789338) (lf 15369789635) (lf 15369789635)) (lf 9060565032))) (node (node (node (lf 4630814725) (lf 9328869462) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 8486529200181396406336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 882806691161735176) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007251) (lf 909828290939273254) (lf 2007251) (lf 2007251))) (node (node (lf 1433745) (lf 1008892084881145884) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 126450951569498) (lf 11879702695) (lf 11879702695)) (node (lf 6510223439) (lf 6272640659568023879692) (lf 6510223439) (lf 6510223439)) (node (lf 3326217) (lf 909834889216999492) (lf 3326217) (lf 3326217))) (node (node (lf 10134659209) (lf 1117018059967332392) (lf 10134659209) (lf 10134659209)) (node (lf 16711688377) (lf 134702523695130) (lf 16711688377) (lf 16711688377)) (node (lf 15101272277) (lf 7674755343157132083220) (lf 15101272277) (lf 15101272277)) (lf 3162479)) (node (node (lf 12819095703) (lf 8265096208204882935862) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 6493884492663606050824) (lf 5033730115) (lf 5033730115)) (node (lf 56631493189671) (lf 1071957876719599642) (lf 56631493189671) (lf 56631493189671)) (lf 1116987274916986924))) (node (node (node (lf 1122439) (lf 136348770959450) (lf 1122439) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 1026930672914874440) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027399365) (lf 7674737322161552801800) (lf 14027399365) (lf 14027399365)) (node (lf 7986798679) (lf 8191264187117543702566) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473609) (lf 1026915279751708712) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 1103473177297993736) (lf 11879702701) (lf 11879702701)) (node (lf 6107586627) (lf 936849886958714892) (lf 6107586627) (lf 6107586627)) (node (lf 3162391) (lf 1071971072872398928) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 900814489514475564) (lf 1269787) (lf 1269787)) (node (lf 846779546229620890) (lf 134702523793446) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1826911) (lf 828753600967917590) (lf 1826911) (lf 1826911)) (lf 837755301658050588)) (node (node (lf 1843393) (lf 1008906379203444790) (lf 1843393) (lf 1843393)) (node (lf 46734143692867) (lf 8781316786604770230280) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805189808295) (lf 7674593222366639472676) (lf 135805189808295) (lf 135805189808295)) (lf 102263910252602)))) (node (node (node (node (lf 548883) (lf 1008916276754251848) (lf 548883) (lf 548883)) (node (lf 3020202019) (lf 8486511182484352008250) (lf 3020202019) (lf 3020202019)) (node (lf 1026937276696404100) (lf 7231862342004387381256) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15906676909) (lf 999900283352629284) (lf 15906676909) (lf 15906676909))) (node (node (lf 1663115) (lf 900805692213231644) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 8412724220483030745172) (lf 95119232770189) (lf 95119232770189)) (node (lf 5369315396) (lf 7231790286609372577804) (lf 5369315396) (lf 5369315396)) (node (lf 1941725) (lf 7969903260431649685546) (lf 1941725) (lf 1941725))) (node (node (lf 10403111059) (lf 1026926274868150312) (lf 10403111059) (lf 10403111059)) (node (lf 294932) (lf 1103496267310956556) (lf 294932) (lf 294932)) (node (lf 9003002017000365523092) (lf 7453178241490100633620) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195179) (lf 7969903275824812474438) (lf 3195179) (lf 3195179))) (node (node (lf 1946320908) (lf 1035922479141044268) (lf 1946320908) (lf 1946320908)) (node (lf 12953575607) (lf 134703731900490) (lf 12953575607) (lf 12953575607)) (node (lf 15101305049) (lf 7305793441184017317910) (lf 15101305049) (lf 15101305049)) (lf 116557292929064))) (node (node (node (lf 1597603) (lf 116554273030155) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 954868681233039424) (lf 56628540153895) (lf 56628540153895)) (node (lf 113812943986883) (lf 7231889363602151653384) (lf 113812943986883) (lf 113812943986883)) (node (lf 15906513073) (lf 6494019617145101828134) (lf 15906513073) (lf 15906513073))) (node (node (lf 385041) (lf 8412580074508629049372) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 1117015860944044118) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 7453178237092054122508) (lf 14027448519) (lf 14027448519)) (node (lf 3227907) (lf 8191246178216592326704) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 123151745466408) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 1103472078725873686) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769431) (lf 909828289731313684) (lf 66526963769431) (lf 66526963769431)) (lf 3260743)) (node (node (lf 4228112411) (lf 864791190053584950) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421881) (lf 1103512763877933126) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876069) (lf 828753601236353050) (lf 1876069) (lf 1876069)) (lf 819749699509993516))) (node (node (node (lf 13221568645) (lf 126452897726550) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 954873077937373256) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852041) (lf 972878683709308936) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023603) (lf 1071957877524906022) (lf 2023603) (lf 2023603))) (node (node (lf 1695883) (lf 8486529180390187106332) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 1026943867457142880) (lf 12819226795) (lf 12819226795)) (node (lf 6510223377) (lf 828755799320117260) (lf 6510223377) (lf 6510223377)) (node (lf 3260685) (lf 1071964475802632260) (lf 3260685) (lf 3260685))) (node (node (lf 1777815) (lf 7822239236948668891180) (lf 1777815) (lf 1777815)) (node (lf 32439015923739) (lf 1103500666297057306) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711950553) (lf 8191327227616722354196) (lf 16711950553) (lf 16711950553)) (lf 3342703)) (node (node (lf 15100797085) (lf 100061598629942) (lf 15100797085) (lf 15100797085)) (node (lf 13356277955) (lf 7453115184498247565320) (lf 13356277955) (lf 13356277955)) (node (lf 531481387455791142) (lf 7453367395972985421850) (lf 531481387455791142) (lf 531481387455791142)) (lf 900819985864507403))) (node (node (node (lf 1122313) (lf 1035951068658057312) (lf 1122313) (lf 1122313)) (node (lf 783720904639398026) (lf 8486511190180933402696) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13490495625) (lf 7674755336560062316552) (lf 13490495625) (lf 13490495625)) (node (lf 16712130743) (lf 8191327237512327004198) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187981) (lf 900819985864507432) (lf 1187981) (lf 1187981)) (node (lf 12953460881) (lf 1103490769484300296) (lf 12953460881) (lf 12953460881)) (node (lf 1744981) (lf 7305793435686459179020) (lf 1744981) (lf 1744981)) (node (lf 3293463) (lf 7305793463174249873470) (lf 3293463) (lf 3293463))) (node (node (lf 50029859659795) (lf 900814490588217388) (lf 50029859659795) (lf 50029859659795)) (node (lf 12685107357) (lf 1103496269055787046) (lf 12685107357) (lf 12685107357)) (node (lf 52232909938767) (lf 7969741119849947774998) (lf 52232909938767) (lf 52232909938767)) (lf 954848892238331932)) (node (node (lf 2617548835) (lf 9150611981338590085174) (lf 2617548835) (lf 2617548835)) (node (lf 6778593349) (lf 828744803935240200) (lf 6778593349) (lf 6778593349)) (node (lf 2040039) (lf 7305676355290286866468) (lf 2040039) (lf 2040039)) (lf 102263910383674)))) (node (node (node (node (lf 1138821) (lf 1026930675532202056) (lf 1138821) (lf 1138821)) (node (lf 3020201989) (lf 9150611983537613340730) (lf 3020201989) (lf 3020201989)) (node (lf 56629748359235) (lf 7969732104954111623176) (lf 56629748359235) (lf 56629748359235)) (node (lf 1648378493358686254) (lf 7453367401470543560740) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 3020005381) (lf 7379472334386467536924) (lf 3020005381) (lf 3020005381)) (node (lf 97318390243469) (lf 8486529211176512684116) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 7969660049559096819724) (lf 1695823) (lf 1695823)) (node (lf 16577847519) (lf 891813893100847152) (lf 16577847519) (lf 16577847519))) (node (node (lf 7748434236364146507923) (lf 109957203165224) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 1103464382010146836) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775720983) (lf 7969732111551181389844) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326251) (lf 8191327255104513048646) (lf 3326251) (lf 3326251))) (node (node (lf 14832345243) (lf 1008900881645305900) (lf 14832345243) (lf 14832345243)) (node (lf 105015911309471) (lf 134706147819630) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859683) (lf 7453376400973216923670) (lf 1859683) (lf 1859683)) (lf 9328869416))) (node (node (node (lf 1409359877) (lf 1026937269984591879) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 1026926274868330560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035941177416278150) (lf 828759097586614280) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 974931) (lf 7674611237864660615206) (lf 974931) (lf 974931))) (node (node (lf 647179) (lf 8265042150715703230492) (lf 647179) (lf 647179)) (node (lf 7449485359) (lf 126450951569494) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 828752500785184780) (lf 14966972619) (lf 14966972619)) (node (lf 3293443) (lf 8781560002974881234992) (lf 3293443) (lf 3293443))) (node (node (lf 10256777031044682629126) (lf 136347495612456) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651925158) (lf 1103489670912180246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865737) (lf 7305793440084505690132) (lf 66526426865737) (lf 66526426865737)) (lf 3342667)) (node (node (lf 6375858207) (lf 900819987072614454) (lf 6375858207) (lf 6375858207)) (node (lf 12953575601) (lf 1103512764146368586) (lf 12953575601) (lf 12953575601)) (node (lf 55531914428452) (lf 7010528444612839030810) (lf 55531914428452) (lf 55531914428452)) (lf 94567328825388))) (node (node (node (lf 11074183301) (lf 136347495612427) (lf 11074183301) (lf 11074183301)) (node (lf 26391030824968) (lf 9150539933640156676168) (lf 26391030824968) (lf 26391030824968)) (node (lf 13490512069) (lf 7453340364479616499720) (lf 13490512069) (lf 13490512069)) (node (lf 1108019663920054450) (lf 7674728331454972461094) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1433759) (lf 1116978477548781596) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 9150621013826612281444) (lf 16040583343) (lf 16040583343)) (node (lf 15101206729) (lf 7010555458514021908492) (lf 15101206729) (lf 15101206729)) (node (lf 3244303) (lf 999907981276201030) (lf 3244303) (lf 3244303))) (node (node (lf 1515669) (lf 819749697295401004) (lf 1515669) (lf 1515669)) (node (lf 105016045559979) (lf 134702523777060) (lf 105016045559979) (lf 105016045559979)) (node (lf 51683154083914) (lf 7453178242589612261398) (lf 51683154083914) (lf 51683154083914)) (lf 9060024331)) (node (node (lf 1286289) (lf 100062672371766) (lf 1286289) (lf 1286289)) (node (lf 13624729795) (lf 6124985639985762959368) (lf 13624729795) (lf 13624729795)) (node (lf 16040911015) (lf 7674755346455666966554) (lf 16040911015) (lf 16040911015)) (lf 1008906381149601846))) (node (node (node (lf 79791760605864921497911300) (lf 125351439925259) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 1026930673317609544) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 7969930263337716285448) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2039929) (lf 7453277332776530870314) (lf 2039929) (lf 2039929))) (node (node (lf 11879456905) (lf 100062672109608) (lf 11879456905) (lf 11879456905)) (node (lf 483379) (lf 1103503963624030216) (lf 483379) (lf 483379)) (node (lf 48384216547348) (lf 7453376395475658784780) (lf 48384216547348) (lf 48384216547348)) (node (lf 3244315) (lf 7674755366246876266558) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897410068490) (lf 8265096202707324796972) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864795044787617948) (lf 134702523826218) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123160269275294) (lf 7305703369191469744150) (lf 123160269275294) (lf 123160269275294)) (lf 85769020735499)) (node (node (lf 11208532131) (lf 900822185827434554) (lf 11208532131) (lf 11208532131)) (node (lf 5704818693) (lf 7674521149379438624776) (lf 5704818693) (lf 5704818693)) (node (lf 1876169) (lf 828759099465662500) (lf 1876169) (lf 1876169)) (lf 900825487919087680))))) (node (node (node (node (node (lf 155653) (lf 1116998270033264704) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 9150485882748046737466) (lf 12013854883) (lf 12013854883)) (node (lf 117111478853765) (lf 7305604282303086018568) (lf 117111478853765) (lf 117111478853765)) (node (lf 61030076604459) (lf 7674638258362913259556) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 106507) (lf 1117019159478976519) (lf 106507) (lf 106507)) (node (lf 26391299309604) (lf 1008922871206690900) (lf 26391299309604) (lf 26391299309604)) (node (lf 13826089098) (lf 5682263784414951669772) (lf 13826089098) (lf 13826089098)) (node (lf 16712130777) (lf 7305793452179133595690) (lf 16712130777) (lf 16712130777))) (node (node (lf 1204243) (lf 1026922976333217832) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 1103472078054785036) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 8191264172823892541452) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162407) (lf 8191246189211708604484) (lf 3162407) (lf 3162407))) (node (node (lf 837755303000948874) (lf 1008900880974135340) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 35738356211743) (lf 1103492971191943216) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510329936) (lf 909828289865531414) (lf 6510329936) (lf 6510329936)) (lf 94567328481320))) (node (node (node (lf 1335431) (lf 1117002666804314119) (lf 1335431) (lf 1335431)) (node (lf 125355869642914) (lf 900825484630753344) (lf 125355869642914) (lf 125355869642914)) (node (lf 56630151012419) (lf 7305658325498614562824) (lf 56630151012419) (lf 56630151012419)) (node (lf 16040911023) (lf 8191246171619522560036) (lf 16040911023) (lf 16040911023))) (node (node (lf 6346382602072256233604) (lf 8264961085922410414108) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 1117009263874359380) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 7305586270103599759372) (lf 5302214727) (lf 5302214727)) (node (lf 16510730430) (lf 7453340386469849055280) (lf 16510730430) (lf 16510730430))) (node (node (lf 10182981046450943836164) (lf 116554004594728) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015777091751) (lf 134702523645972) (lf 105015777091751) (lf 105015777091751)) (node (lf 4353854988144777773126) (lf 7969741118750436147220) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3162431) (lf 8191327260602071187536) (lf 3162431) (lf 3162431))) (node (node (lf 12684861581) (lf 9150620983040286703660) (lf 12684861581) (lf 12684861581)) (node (lf 12819292319) (lf 1103492972534120516) (lf 12819292319) (lf 12819292319)) (node (lf 6913024035) (lf 7969930271034297679894) (lf 6913024035) (lf 6913024035)) (lf 125353654517800))) (node (node (node (lf 4630618117) (lf 1117009265149542484) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298467) (lf 1116998268757950528) (lf 127005875298467) (lf 127005875298467)) (node (lf 40136939708425) (lf 7969786148149640167432) (lf 40136939708425) (lf 40136939708425)) (node (lf 64877763379250) (lf 855785095410728998) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1187979) (lf 85767947468828) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 1035953265466703962) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125297862) (lf 7674584201973245181964) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3227913) (lf 909831590682116158) (lf 3227913) (lf 3227913))) (node (node (lf 12282159251) (lf 1117015860944044072) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 1103503964563554326) (lf 12953526455) (lf 12953526455)) (node (lf 12691900407449987498056) (lf 7674737328758622568468) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3277145)) (node (node (lf 10671579287) (lf 9150485880549023481910) (lf 10671579287) (lf 10671579287)) (node (lf 869299194305118384) (lf 5460866824533992112136) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369543845) (lf 936849887898239002) (lf 15369543845) (lf 15369543845)) (lf 1035922481624170540))) (node (node (node (lf 188423) (lf 9329000538) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 109958277021768) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119310502125705) (lf 7969876220142187741192) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121147495) (lf 8191246172719034187814) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140957193) (lf 94563771711528) (lf 1140957193) (lf 1140957193)) (node (lf 11215841098488869093392) (lf 1103464381204840456) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839167571) (lf 882806691430170636) (lf 5839167571) (lf 5839167571)) (node (lf 3195157) (lf 1071967774337515594) (lf 3195157) (lf 3195157))) (node (node (lf 1777849) (lf 8412580083304722071596) (lf 1777849) (lf 1777849)) (node (lf 855787295844221098) (lf 1103500666968145956) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101304989) (lf 7305649325995941199894) (lf 15101304989) (lf 15101304989)) (lf 85771235426332)) (node (node (lf 15101075613) (lf 1116992771199811638) (lf 15101075613) (lf 15101075613)) (node (lf 8338874188302428700867) (lf 7674512142180183867400) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 828753601907441700) (lf 127008828350631) (lf 127008828350631)) (lf 900822189115768890)))) (node (node (node (node (lf 286731) (lf 109960223211592) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 1026922976333479994) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026930679425286276) (lf 6272631650169745866760) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 58830449360938) (lf 909828290805055524) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1155211) (lf 136348770959466) (lf 1155211) (lf 1155211)) (node (lf 103915728511147) (lf 1026937269984641108) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436432397) (lf 6493920523659648335884) (lf 5436432397) (lf 5436432397)) (node (lf 2007277) (lf 7453376411968333201450) (lf 2007277) (lf 2007277))) (node (node (lf 10134659219) (lf 954868679756480552) (lf 10134659219) (lf 10134659219)) (node (lf 409636) (lf 1103489670241091596) (lf 409636) (lf 409636)) (node (lf 9003002018649834406084) (lf 7305586274501646270484) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3309863) (lf 8191327254005001420868) (lf 3309863) (lf 3309863))) (node (node (lf 1946370068) (lf 1116987273641639980) (lf 1946370068) (lf 1946370068)) (node (lf 11732412989545260630046) (lf 134702926594110) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025179345) (lf 7305766419586253045782) (lf 123710025179345) (lf 123710025179345)) (lf 102263909990440))) (node (node (node (lf 1597579) (lf 116557292945492) (lf 1597579) (lf 1597579)) (node (lf 125355869642884) (lf 9150485886046581620800) (lf 125355869642884) (lf 125355869642884)) (node (lf 98531217785703672605851654) (lf 8191102041038283653128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040730801) (lf 7969930278730879074340) (lf 16040730801) (lf 16040730801))) (node (node (lf 774704907278172292) (lf 7379535384781250838556) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707709976289488486540) (lf 1026943867054456918) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731143) (lf 6272586616372495335436) (lf 7449731143) (lf 7449731143)) (node (lf 3162371) (lf 7453376415266868084784) (lf 3162371) (lf 3162371))) (node (node (lf 14295474325) (lf 116555346772008) (lf 14295474325) (lf 14295474325)) (node (lf 135802102669479) (lf 1103496267847827476) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 7674638249566820237332) (lf 48934106603593) (lf 48934106603593)) (lf 3162439)) (node (node (lf 8117414155484147122316) (lf 837769593363054646) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 532542) (lf 1103496271203270726) (lf 532542) (lf 532542)) (node (lf 15369789603) (lf 828752501724708890) (lf 15369789603) (lf 15369789603)) (lf 9329000488))) (node (node (node (lf 9463472261) (lf 123154362794070) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652230) (lf 9150611986836148224064) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852101) (lf 891813890416492552) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007219) (lf 936849888703545382) (lf 2007219) (lf 2007219))) (node (node (lf 1695889) (lf 1026906483659063324) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 1117019159478976602) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412361) (lf 828753600296828940) (lf 53331750412361) (lf 53331750412361)) (node (lf 3178765) (lf 936856486981271620) (lf 3178765) (lf 3178765))) (node (node (lf 12416376981) (lf 1117019159478976552) (lf 12416376981) (lf 12416376981)) (node (lf 136352328261814) (lf 1103489671180615706) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564368585) (lf 7969903248337021779988) (lf 14564368585) (lf 14564368585)) (lf 3244399)) (node (node (lf 14966579351) (lf 8412670160794827784246) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 828739306377019400) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 7453340374375221149722) (lf 61029808136231) (lf 61029808136231)) (lf 837769595577647158))) (node (node (node (lf 1237127) (lf 1026943867054456839) (lf 1237127) (lf 1237127)) (node (lf 102816082665643) (lf 109958277054536) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455598217) (lf 7969885227341442498568) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798647) (lf 8781559997477323096102) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957257) (lf 1035922479140667432) (lf 5435957257) (lf 5435957257)) (node (lf 12953460911) (lf 1103478674856214536) (lf 12953460911) (lf 12953460911)) (node (lf 14295916739) (lf 972878683977744396) (lf 14295916739) (lf 14295916739)) (node (lf 3211543) (lf 999917876880851032) (lf 3211543) (lf 3211543))) (node (node (lf 32437673631771) (lf 8265042159511796252716) (lf 32437673631771) (lf 32437673631771)) (node (lf 855786745484361882) (lf 1103489671985922086) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690034775) (lf 7305658333195195957270) (lf 53332690034775) (lf 53332690034775)) (lf 837755301926486044)) (node (node (lf 15101075601) (lf 9150593966940080570422) (lf 15101075601) (lf 15101075601)) (node (lf 5704818755) (lf 6051207670890045292552) (lf 5704818755) (lf 5704818755)) (node (lf 9076870067985174806694) (lf 7969741127546529169444) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1008908580441292858)))) (node (node (node (node (lf 548899) (lf 1008916274136809483) (lf 548899) (lf 548899)) (node (lf 3020234789) (lf 9150593969139103825978) (lf 3020234789) (lf 3020234789)) (node (lf 1630279) (lf 7305649318299359805448) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 1071957877390688292) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 85767678656540) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 8486511196778003169364) (lf 103915460059277) (lf 103915460059277)) (node (lf 5369315340) (lf 7305577262904345001996) (lf 5369315340) (lf 5369315340)) (node (lf 1941693) (lf 8191264189316566958122) (lf 1941693) (lf 1941693))) (node (node (lf 12013723795) (lf 1116998268757737512) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 1103500665357533196) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 7305649324896429572116) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244331) (lf 8191264204709729747014) (lf 3244331) (lf 3244331))) (node (node (lf 10537361557) (lf 94565114265644) (lf 10537361557) (lf 10537361557)) (node (lf 12953575599) (lf 134704134553680) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 7453367393773962166294) (lf 15101305041) (lf 15101305041)) (lf 116553870016523))) (node (node (node (lf 7158066364012550996100) (lf 116557561413716) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540137507) (lf 9150539929242110165056) (lf 56628540137507) (lf 56628540137507)) (node (lf 927851487757353094) (lf 7305676339897124077576) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1712305) (lf 828755801064947750) (lf 1712305) (lf 1712305))) (node (node (lf 647185) (lf 9150449837458353291292) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 1035953265466703958) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 6125057699778824273932) (lf 14966989007) (lf 14966989007)) (node (lf 3252619) (lf 7674755358550294872112) (lf 3252619) (lf 3252619))) (node (node (lf 47832446984211) (lf 125351037157416) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802505322663) (lf 1103473178237517846) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882121) (lf 936849887495585812) (lf 66526426882121) (lf 66526426882121)) (lf 3293511)) (node (node (lf 6375596059) (lf 8412580088802280210486) (lf 6375596059) (lf 6375596059)) (node (lf 12953575613) (lf 1103496271471706186) (lf 12953575613) (lf 12953575613)) (node (lf 55531981545509) (lf 7453232287984164061210) (lf 55531981545509) (lf 55531981545509)) (lf 837764098019508268))) (node (node (node (lf 10000375941) (lf 126453166162006) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 8265096218100487585864) (lf 26940786663433) (lf 26940786663433)) (node (lf 396360752573235268) (lf 999900281473581064) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 1859795) (lf 7453340380972290916390) (lf 1859795) (lf 1859795))) (node (node (lf 1302663) (lf 1026906484061798428) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 9150612004428334268512) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502259728) (lf 7453250294686092181516) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3293453) (lf 909835988728627270) (lf 3293453) (lf 3293453))) (node (node (lf 14563860617) (lf 819749695953223724) (lf 14563860617) (lf 14563860617)) (node (lf 34088820293674) (lf 1103473179177041956) (lf 34088820293674) (lf 34088820293674)) (node (lf 16711885001) (lf 6272586621870053474326) (lf 16711885001) (lf 16711885001)) (lf 3252619)) (node (node (lf 1581215) (lf 1008906378532274230) (lf 1581215) (lf 1581215)) (node (lf 13624713411) (lf 7674476113383164837896) (lf 13624713411) (lf 13624713411)) (node (lf 15504007367) (lf 7674728324857902694426) (lf 15504007367) (lf 15504007367)) (lf 100064618528822))) (node (node (node (lf 40134926016521) (lf 1117015861950873696) (lf 40134926016521) (lf 40134926016521)) (node (lf 837765199746654346) (lf 1008916274808094792) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14564335817) (lf 7969903241739952013320) (lf 14564335817) (lf 14564335817)) (node (lf 2023655) (lf 8781623047872106397734) (lf 2023655) (lf 2023655))) (node (node (lf 11879456909) (lf 100061598367784) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 1103492968507588616) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972369429) (lf 7453367388276404027404) (lf 48933972369429) (lf 48933972369429)) (node (lf 3326231) (lf 7453367415764194721854) (lf 3326231) (lf 3326231))) (node (node (lf 50031738740763) (lf 9150485875051465343020) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559213) (lf 1103500667102363686) (lf 12953559213) (lf 12953559213)) (node (lf 12913153249393488019486) (lf 8191102048734865047574) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 85770967367708)) (node (node (lf 2885984291) (lf 9150620988537844842550) (lf 2885984291) (lf 2885984291)) (node (lf 4899512325) (lf 7231799291609604079624) (lf 4899512325) (lf 4899512325)) (node (lf 1892553) (lf 7453250307880231714852) (lf 1892553) (lf 1892553)) (lf 1116994971229945914)))) (node (node (node (node (lf 1204357) (lf 1035937874518523976) (lf 1204357) (lf 1204357)) (node (lf 6778363941) (lf 9150620990736868098106) (lf 6778363941) (lf 6778363941)) (node (lf 47834058006599) (lf 8191093033839028895752) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503516619794991923246) (lf 7969876235535350530084) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3020136461) (lf 9150359765465805717532) (lf 3020136461) (lf 3020136461)) (node (lf 130304007577765) (lf 1026937270387376212) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465227) (lf 8191020978444014092300) (lf 5436465227) (lf 5436465227)) (node (lf 16577847487) (lf 909828291610361904) (lf 16577847487) (lf 16577847487))) (node (node (lf 1220629) (lf 1026930672914726952) (lf 1220629) (lf 1220629)) (node (lf 531458844581576726) (lf 1103466581033435156) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 65426915254343) (lf 828753600833699860) (lf 65426915254343) (lf 65426915254343)) (node (lf 3178801) (lf 8781623065464292442182) (lf 3178801) (lf 3178801))) (node (node (lf 103914386186381) (lf 9150593961442522431532) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325111) (lf 1103492972131467326) (lf 12819325111) (lf 12819325111)) (node (lf 6913040483) (lf 7674737329858134196246) (lf 6913040483) (lf 6913040483)) (lf 123154362794024))) (node (node (node (lf 2483101701) (lf 1035944471588290644) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 1116998268757917760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035941177349128326) (lf 7231916385199915925512) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974899) (lf 828759099599880230) (lf 974899) (lf 974899))) (node (node (lf 385031) (lf 8412616103305648078876) (lf 385031) (lf 385031)) (node (lf 3154468903) (lf 1117019159478976598) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 7010501415318493364236) (lf 16040714443) (lf 16040714443)) (node (lf 3318163) (lf 7969930285327948841008) (lf 3318163) (lf 3318163))) (node (node (lf 10256777044238822162438) (lf 125351037190184) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651925142) (lf 1103490770423824406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 7453367392674450538516) (lf 66526963769417) (lf 66526963769417)) (lf 3178833)) (node (node (lf 1302683) (lf 8265042165009354391606) (lf 1302683) (lf 1302683)) (node (lf 106115557171377) (lf 1103500669920936016) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778552356) (lf 7453250302382673575962) (lf 6778552356) (lf 6778552356)) (lf 94567328858156))) (node (node (node (lf 13221666949) (lf 136348770959446) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 109957203279944) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 7969849198544423469064) (lf 110514274869385) (lf 110514274869385)) (node (lf 2040053) (lf 7969876236634862157862) (lf 2040053) (lf 2040053))) (node (node (lf 1695903) (lf 819749693805658152) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 1117018059967381604) (lf 1450033) (lf 1450033)) (node (lf 14027399313) (lf 7305703363693911605260) (lf 14027399313) (lf 14027399313)) (node (lf 3260687) (lf 1071965575314260038) (lf 3260687) (lf 3260687))) (node (node (lf 1777813) (lf 9150404810258172526636) (lf 1777813) (lf 1777813)) (node (lf 105016045559963) (lf 1103489671851704356) (lf 105016045559963) (lf 105016045559963)) (node (lf 51683154083866) (lf 8191048005539336503318) (lf 51683154083866) (lf 51683154083866)) (lf 100064618266635)) (node (node (lf 1581213) (lf 1116992771199778870) (lf 1581213) (lf 1581213)) (node (lf 14161600707) (lf 828743704423596040) (lf 14161600707) (lf 14161600707)) (node (lf 16577781959) (lf 8191264180520473935898) (lf 16577781959) (lf 16577781959)) (lf 1026920779659116598))) (node (node (node (lf 9740205152082650513412) (lf 1117018060974129252) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941055131685) (lf 9150611991234194735176) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 8191291192222633558024) (lf 1663051) (lf 1663051)) (node (lf 8121139288) (lf 7969786166841337839658) (lf 8121139288) (lf 8121139288))) (node (node (lf 14026940553) (lf 1116992771199516712) (lf 14026940553) (lf 14026940553)) (node (lf 417827) (lf 1103512759717183496) (lf 417827) (lf 417827)) (node (lf 46734747664404) (lf 7674737324360576057356) (lf 46734747664404) (lf 46734747664404)) (node (lf 3277083) (lf 8781560010671462629438) (lf 3277083) (lf 3277083))) (node (node (lf 102815008792731) (lf 8412670155297269645356) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 1103489672254357546) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 7453277321781414592534) (lf 1843297) (lf 1843297)) (lf 85771235967004)) (node (node (lf 11476967587) (lf 900822186095870010) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853827) (lf 7969669054559328321544) (lf 117111478853827) (lf 117111478853827)) (node (lf 16711983305) (lf 7010555471708161441828) (lf 16711983305) (lf 16711983305)) (lf 105562176667712))))) (node (node (node (node (node (lf 286725) (lf 954873081225707592) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 1008908577555529786) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 7453178234893030866952) (lf 125908377182341) (lf 125908377182341)) (node (lf 60480320979018) (lf 7969786163542802956324) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 221195) (lf 1117019160485757030) (lf 221195) (lf 221195)) (node (lf 24741830492172) (lf 1026937269984608340) (lf 24741830492172) (lf 24741830492172)) (node (lf 13624688778) (lf 6051198665889813790732) (lf 13624688778) (lf 13624688778)) (node (lf 16712130745) (lf 7453367404769078444074) (lf 16712130745) (lf 16712130745))) (node (node (lf 1543675923) (lf 102261695397928) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 1103473177566429196) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237829) (lf 8781559983183671934988) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211559) (lf 8781541999571487998020) (lf 3211559) (lf 3211559))) (node (node (lf 837756402512576650) (lf 1026915279752052780) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576148527) (lf 1103496269726875696) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332622901328) (lf 936849887629803542) (lf 53332622901328) (lf 53332622901328)) (lf 100064618266664))) (node (node (node (lf 1597575) (lf 1117002667811340360) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 8265042170506912530496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687883331) (lf 7453232278088559411208) (lf 56630687883331) (lf 56630687883331)) (node (lf 1958125) (lf 7674755351953225105444) (lf 1958125) (lf 1958125))) (node (node (lf 702640716170477700) (lf 8412535038512355262492) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 6936768500368374268044) (lf 125351037190230) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989323) (lf 7453160222693544607756) (lf 6375989323) (lf 6375989323)) (node (lf 16510599358) (lf 7305793455477668479024) (lf 16510599358) (lf 16510599358))) (node (node (lf 10537312403) (lf 116554273030184) (lf 10537312403) (lf 10537312403)) (node (lf 105015777091735) (lf 1103486372243030036) (lf 105015777091735) (lf 105015777091735)) (node (lf 4353827965996922093590) (lf 7453250299084138692628) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 3211583) (lf 8781623070961850581072) (lf 3211583) (lf 3211583))) (node (node (lf 14832345229) (lf 1116987273641803820) (lf 14832345229) (lf 14832345229)) (node (lf 7084410014100092207262) (lf 1103496271069052996) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7181459523) (lf 8191327228716233981974) (lf 7181459523) (lf 7181459523)) (lf 126452897726504))) (node (node (node (lf 2483200005) (lf 9060434006) (lf 2483200005) (lf 2483200005)) (node (lf 819750800901554310) (lf 8412724209487914467392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852103) (lf 8191147077034557440008) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023669) (lf 882806693175001126) (lf 2023669) (lf 2023669))) (node (node (lf 1187975) (lf 1035913683047989276) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 125351439925338) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 7969732107153134878732) (lf 1712209) (lf 1712209)) (node (lf 3260681) (lf 972881985465417790) (lf 3260681) (lf 3260681))) (node (node (lf 819742003734659206) (lf 1035953265466703912) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136902151184567) (lf 1103512760656707606) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709622493385) (lf 7969885233938512265236) (lf 123709622493385) (lf 123709622493385)) (lf 3318163)) (node (node (lf 12819095707) (lf 954863182332723254) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 6051162634893771505672) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 972878684917268506) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 94565113888779))) (node (node (node (lf 319495) (lf 136348502523994) (lf 319495) (lf 319495)) (node (lf 90068884478223274941366282) (lf 1117002666804428872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490512009) (lf 8781532959386884407304) (lf 13490512009) (lf 13490512009)) (node (lf 8121147479) (lf 7674755353052736733222) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473613) (lf 94564040146984) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681310224) (lf 1103466580228128776) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6107603027) (lf 891813890684928012) (lf 6107603027) (lf 6107603027)) (node (lf 3227925) (lf 972891881070067792) (lf 3227925) (lf 3227925))) (node (node (lf 14564139145) (lf 7822320301741961707564) (lf 14564139145) (lf 14564139145)) (node (lf 855787295844221082) (lf 1103503965503078436) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832803997) (lf 7453223278585886048278) (lf 14832803997) (lf 14832803997)) (lf 774704907143184412)) (node (node (lf 1581201) (lf 8412724203990356328502) (lf 1581201) (lf 1581201)) (node (lf 1613893) (lf 7969660047360073564168) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 7305658340891777351716) (lf 135805726941383) (lf 135805726941383)) (lf 954865384912748602)))) (node (node (node (node (lf 548875) (lf 109957203165195) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 1116994970223067194) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 6493992579054663139336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941733) (lf 936849888569327652) (lf 1941733) (lf 1941733))) (node (node (lf 1269899) (lf 819740897712603164) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 1035944469373599828) (lf 97318390292621) (lf 97318390292621)) (node (lf 5033730061) (lf 828743704692031500) (lf 5033730061) (lf 5033730061)) (node (lf 2007261) (lf 7969885246033140170794) (lf 2007261) (lf 2007261))) (node (node (lf 10403094675) (lf 105558888153128) (lf 10403094675) (lf 10403094675)) (node (lf 409620) (lf 1103490769752735756) (lf 409620) (lf 409620)) (node (lf 9003002018649834406036) (lf 7453160227091591118868) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326247) (lf 8781623064364780814404) (lf 3326247) (lf 3326247))) (node (node (lf 1946370060) (lf 1008900880974168108) (lf 1946370060) (lf 1946370060)) (node (lf 106115691405495) (lf 134703329247300) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321433) (lf 7453340372176197894166) (lf 15101321433) (lf 15101321433)) (lf 109960223064104))) (node (node (node (lf 1335443) (lf 116554004594699) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 8412670166292385923136) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 6494019600652427411464) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941713) (lf 8191291207615796346916) (lf 1941713) (lf 1941713))) (node (node (lf 139275) (lf 9150422815860589019164) (lf 139275) (lf 139275)) (node (lf 8707709974640019669132) (lf 1035951066443415638) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449862223) (lf 6493947545257412608012) (lf 7449862223) (lf 7449862223)) (node (lf 3187075) (lf 7674737344151785357360) (lf 3187075) (lf 3187075))) (node (node (lf 14295408773) (lf 1117009263874179112) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841255) (lf 1103500665894404116) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882133) (lf 7969786154746709934100) (lf 66526426882133) (lf 66526426882133)) (lf 3211591)) (node (node (lf 1302559) (lf 9150422830154240180278) (lf 1302559) (lf 1302559)) (node (lf 4362584112) (lf 1103500669249847366) (lf 4362584112) (lf 4362584112)) (node (lf 15504007331) (lf 7453223280784909303834) (lf 15504007331) (lf 15504007331)) (lf 136348502523944))) (node (node (node (lf 10000343173) (lf 123151745466379) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 9150620994035402981440) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 909828288926007304) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023651) (lf 972878685722574886) (lf 2023651) (lf 2023651))) (node (node (lf 1302667) (lf 1116978477548650524) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 136347495776346) (lf 16040468655) (lf 16040468655)) (node (lf 6510223433) (lf 7305658327697637818380) (lf 6510223433) (lf 6510223433)) (node (lf 3195149) (lf 972885284000301124) (lf 3195149) (lf 3195149))) (node (node (lf 1237129) (lf 136347495776296) (lf 1237129) (lf 1237129)) (node (lf 1531963) (lf 1103490770692259866) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 8781559987581718446100) (lf 16711885013) (lf 16711885013)) (lf 3285391)) (node (node (lf 14966841503) (lf 8486457137089800208438) (lf 14966841503) (lf 14966841503)) (node (lf 6644392003) (lf 7231754255613330292744) (lf 6644392003) (lf 6644392003)) (node (lf 531485236082262086) (lf 8191210137324945391642) (lf 531485236082262086) (lf 531485236082262086)) (lf 900819985864507399))) (node (node (node (lf 1368199) (lf 1026943869403299936) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 1117002666804461640) (lf 102815948431523) (lf 102815948431523)) (node (lf 14564270277) (lf 8191246156226359771144) (lf 14564270277) (lf 14564270277)) (node (lf 7986667575) (lf 7969930279830390702118) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436219409) (lf 94565113888808) (lf 5436219409) (lf 5436219409)) (node (lf 12953460909) (lf 134702523547656) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 999900281742016524) (lf 14295916691) (lf 14295916691)) (node (lf 3227927) (lf 1071975470918910040) (lf 3227927) (lf 3227927))) (node (node (lf 50031738724379) (lf 8412616112101741101100) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559227) (lf 1103490771497566246) (lf 12953559227) (lf 12953559227)) (node (lf 53332690034719) (lf 7453232285785140805654) (lf 53332690034719) (lf 53332690034719)) (lf 900805696441352220)) (node (node (lf 1008911880251736208) (lf 8486529194683838267446) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 6778560579) (lf 6124994647185017716744) (lf 6778560579) (lf 6778560579)) (node (lf 1892581) (lf 6494019616045590200356) (lf 1892581) (lf 1892581)) (lf 1026922978950807610)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008916277022687304) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 8486529196882861523002) (lf 55528357437477) (lf 55528357437477)) (node (lf 43435608825923) (lf 7453223270889304653832) (lf 43435608825923) (lf 43435608825923)) (node (lf 13503516619794991923246) (lf 7453340379872779288612) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 24740957921293) (lf 85769020833820) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125901) (lf 1008922871877861460) (lf 130303739125901) (lf 130303739125901)) (node (lf 4966613004) (lf 7453151215494289850380) (lf 4966613004) (lf 4966613004)) (node (lf 1810621) (lf 8781559999676346351658) (lf 1810621) (lf 1810621))) (node (node (lf 12013756563) (lf 954873077803057192) (lf 12013756563) (lf 12013756563)) (node (lf 30239992635415) (lf 1103503963892465676) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587207) (lf 7453223277486374420500) (lf 48934106587207) (lf 48934106587207)) (node (lf 3260715) (lf 7969930297422576746566) (lf 3260715) (lf 3260715))) (node (node (lf 10537361549) (lf 1116987273641672748) (lf 10537361549) (lf 10537361549)) (node (lf 12953575583) (lf 134704671424600) (lf 12953575583) (lf 12953575583)) (node (lf 15101272273) (lf 7674728322658879438870) (lf 15101272273) (lf 15101272273)) (lf 9060401192))) (node (node (node (lf 1089541) (lf 1008922873824018516) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 105559156768832) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486430125394151096454) (lf 7453250292487068925960) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130857723101360) (lf 7305676356389798494246) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 253963) (lf 900805693153017884) (lf 253963) (lf 253963)) (node (lf 3288719399) (lf 125351439925334) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 6272631652368769122316) (lf 16040730831) (lf 16040730831)) (node (lf 3260675) (lf 7969903263730184568880) (lf 3260675) (lf 3260675))) (node (node (lf 47832447049751) (lf 126450683002920) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322647) (lf 1103478675795738646) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287332425) (lf 972878684514615316) (lf 53332287332425) (lf 53332287332425)) (lf 3342663)) (node (node (lf 4228112407) (lf 7822320307239519846454) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 1103500669518282826) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778798148) (lf 6494019610548032061466) (lf 6778798148) (lf 6778798148)) (lf 900814492802809900))) (node (node (node (lf 11074117765) (lf 9329000534) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 8412670170690432434248) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614661) (lf 1071957875511640072) (lf 114912455614661) (lf 114912455614661)) (node (lf 1859763) (lf 7305793449980110340134) (lf 1859763) (lf 1859763))) (node (node (lf 1433735) (lf 9150611967044938924060) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 9150621011627589025888) (lf 12819226791) (lf 12819226791)) (node (lf 14027448521) (lf 7969759128750899150860) (lf 14027448521) (lf 14027448521)) (node (lf 3162383) (lf 936857586492899398) (lf 3162383) (lf 3162383))) (node (node (lf 14564139159) (lf 8264961094718503436332) (lf 14564139159) (lf 14564139159)) (node (lf 34088820293658) (lf 1103475378200330276) (lf 34088820293658) (lf 34088820293658)) (node (lf 1117015867454554312) (lf 828747003898052630) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3187075)) (node (node (lf 1843359) (lf 1026920777310191670) (lf 1843359) (lf 1843359)) (node (lf 14161584323) (lf 7969624018563054534664) (lf 14161584323) (lf 14161584323)) (node (lf 15504007335) (lf 7453376403172240179226) (lf 15504007335) (lf 15504007335)) (lf 100064886964278))) (node (node (node (lf 9740061023700435124228) (lf 1117015862219309152) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 837764100167843978) (lf 9150593976835685220424) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027399305) (lf 8191264170624869285896) (lf 14027399305) (lf 14027399305)) (node (lf 2023607) (lf 828759099868315690) (lf 2023607) (lf 2023607))) (node (node (lf 14026940557) (lf 1008906378532012072) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 1103496267042521096) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 7674728317161321299980) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162395) (lf 7453376422963449479230) (lf 3162395) (lf 3162395))) (node (node (lf 85231410240267290920763402) (lf 954857684774584364) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559197) (lf 1103503965637296166) (lf 12953559197) (lf 12953559197)) (node (lf 15101321423) (lf 828755799991205910) (lf 15101321423) (lf 15101321423)) (lf 85771235803164)) (node (node (lf 6644080675) (lf 1116992771199942710) (lf 6644080675) (lf 6644080675)) (node (lf 55531042054213) (lf 7305586267904576503816) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711999689) (lf 7969759141945038684196) (lf 16711999689) (lf 16711999689)) (lf 1116994971498381370)))) (node (node (node (node (lf 1335429) (lf 1035937874786959432) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 1116994970223198266) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630151028807) (lf 6272640657369000624136) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958119) (lf 7453376408669798318116) (lf 1958119) (lf 1958119))) (node (node (lf 80999653353768227677749252) (lf 7379517370382741323804) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511117) (lf 9150611997831264501844) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465223) (lf 8781316788803793485836) (lf 5436465223) (lf 5436465223)) (node (lf 16577716415) (lf 936849889374634032) (lf 16577716415) (lf 16577716415))) (node (node (lf 5704425491) (lf 1035937872303685672) (lf 5704425491) (lf 5704425491)) (node (lf 531454995955236886) (lf 1103472078591655956) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 48934106488855) (lf 7305658332095684329492) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211569) (lf 7969930299621600002122) (lf 3211569) (lf 3211569))) (node (node (lf 121506572230797) (lf 8486529189186280128556) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325103) (lf 1103500668712976446) (lf 12819325103) (lf 12819325103)) (node (lf 7181475939) (lf 7969885235038023893014) (lf 7181475939) (lf 7181475939)) (lf 125351036780551))) (node (node (node (lf 4630585349) (lf 1117009263874179079) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952419553286) (lf 1008911876090445888) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1646665) (lf 7305703361494888349704) (lf 1646665) (lf 1646665)) (node (lf 811091) (lf 7305703377987562766374) (lf 811091) (lf 811091))) (node (node (lf 385055) (lf 8486403079600620503068) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 136347495776342) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 7231862344203410636812) (lf 14966972615) (lf 14966972615)) (node (lf 3350935) (lf 8191291214212866113584) (lf 3350935) (lf 3350935))) (node (node (lf 10256777044239291965446) (lf 126450683035688) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076626847213796245654) (lf 1103492969447112726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210438565960) (lf 7674728321559367811092) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3244369)) (node (node (lf 1302679) (lf 8412616117599299239990) (lf 1302679) (lf 1302679)) (node (lf 12953559225) (lf 1103503968455868496) (lf 12953559225) (lf 12953559225)) (node (lf 15369789637) (lf 7453277323980437848090) (lf 15369789637) (lf 15369789637)) (lf 1008900883859898412))) (node (node (node (lf 13221798021) (lf 123151745499147) (lf 13221798021) (lf 13221798021)) (node (lf 32438747504683) (lf 1008916274136924232) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027399367) (lf 7305793433487435923464) (lf 14027399367) (lf 14027399367)) (node (lf 2007269) (lf 7453376409769309945894) (lf 2007269) (lf 2007269))) (node (node (lf 1695919) (lf 864785690750451752) (lf 1695919) (lf 1695919)) (node (lf 35737416605737) (lf 1117019159479009382) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206673) (lf 7453277316283856453644) (lf 15101206673) (lf 15101206673)) (node (lf 3293455) (lf 936859785516154954) (lf 3293455) (lf 3293455))) (node (node (lf 14564139157) (lf 7379535393577343860780) (lf 14564139157) (lf 14564139157)) (node (lf 105015911276715) (lf 1103490771363348516) (lf 105015911276715) (lf 105015911276715)) (node (lf 51683154018330) (lf 6125057705276382412822) (lf 51683154018330) (lf 51683154018330)) (lf 102263909990407)) (node (node (lf 1843357) (lf 1008906378532306998) (lf 1843357) (lf 1843357)) (node (lf 15235342531) (lf 7231790284410349322248) (lf 15235342531) (lf 15235342531)) (node (lf 16577781927) (lf 8781559990880253329434) (lf 16577781927) (lf 16577781927)) (lf 1026920779927552054))) (node (node (node (lf 9740205152083120300038) (lf 1117018059967332363) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 26941055131661) (lf 1035937872572366920) (lf 26941055131661) (lf 26941055131661)) (node (lf 7181393995) (lf 8191327221019652587528) (lf 7181393995) (lf 7181393995)) (node (lf 991350) (lf 882806693443436586) (lf 991350) (lf 991350))) (node (node (lf 1450129) (lf 900822184887795752) (lf 1450129) (lf 1450129)) (node (lf 3959873587) (lf 1103463281961631756) (lf 3959873587) (lf 3959873587)) (node (lf 48384216432660) (lf 7969885229540465754124) (lf 48384216432660) (lf 48384216432660)) (node (lf 3293467) (lf 7969930293024530235454) (lf 3293467) (lf 3293467))) (node (node (lf 6862900449933387776138) (lf 954857686116761644) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356244535) (lf 1103500667370799146) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018385) (lf 7969786155846221561878) (lf 53332690018385) (lf 53332690018385)) (lf 1116978478555529244)) (node (node (lf 12013838499) (lf 8265042167208377647162) (lf 12013838499) (lf 12013838499)) (node (lf 125907571876035) (lf 8191029983444245594120) (lf 125907571876035) (lf 125907571876035)) (node (lf 2040009) (lf 7231916400593078714404) (lf 2040009) (lf 2040009)) (lf 1008911878707740736))))))
set_option maxRecDepth 524288 in
private def p31233 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x329c12a80eb06a207e413f871f04d542b634b83c4a1573a7412a8c4e93c7278c854ce4b0632361239dc72b0e75429e3ab86f6a14b00c420850a3811e072484550a18bfe0d3284fc1fb05b242160379084a13b06fc070509b8066104284cc1450235425e80a826a9e7f024479f509580d601440405093896a18da36ec6dd018541260339048a123119c040508f820612cc070508d89d23d02845c103211312d407046e98e9e1ba2843c27b05c942162ed8248a1070224806508181fe038283fc72d0d811af6031808b0d7a417a83ec6f90e5d4166037845f20b141ee0c480a689030f342404fbf857a3efa83cc10320ed1ce63ac8738a0ef024416480e0a0eb0bc40704fe981863fa409d4489812612227a5cf4b09a941ce03782cb01c141b60d9808720d9414e0319052a0e3015c0564485812612ec242506f86321c32836c10b06324032835c66f0c8941a6258900aa0cf0d0c0a8833a8dbf030c36f90658e8e1d4430d5063a01e1c5282fc49d00c60f3482f506180c6417e224842c8db71b6c061505d81220b5413c8033097a122282dc093097a121236dc6db201e01ea82cc5e10875415e2cb84e0a0ab0a6c7f2502580c600f40fa902504d5414e00480788dc31b8406144818c0a120235ac0630d691b5e36b80c29f833f0411d504da09a030a828c57d09a9413e3aa86ef206d3fc60318253007a01da7e4d00f0e411c360318ff10e8e1c3411c8011000e3f227f8c0630d921bcc7f8504d8dba1ca63a78728a09709ec17a5049821606c40448351063205dc81b90479fd61bea822c3c9093e3f3e00b80c31f9e1ac2821c7470e313f4e0488fd2a08307f415647378e561cda7f3cfe7018540fe36c80c29fa30d440618fd102ed40f607a82f4a07707ec7ef503980c6039404f8079201e1b4281bc10b027109961a88264a06b13a42b6855c9f6b01bc7da503381120992818c2df076140be3a78716a05b01c4259843587a610d2815c7190e8e1b52814c0f505360bd2813c08d01ea0a6c80150258e32005c3a386baa0470b2c1234fb585963ed2810c2ff06ad407e7f58714a03b1b7c061501b85f60c3a800c1f920023efa7dcc0f31f71406625b80e08d7f03c435f501784ce40560618fcf0e251c463ab8710a0270bec18650118eaa1c22807c7550d89401e0338255200d403603280c31fd20502805c0930909402604680a88e3f1c4c38f82e4a00f00ec03b46cf8eb21b3a38ec71d05c9401636b8711018605d4135500380ae02927fac08900ce07e47fa900184ce1c1c7ffc7590e253ff60338ff49fcf1b5c3ab86cc8d7f023402680a48d7b1cdc06186bf0dc11abe382870d0d5e1af436087351fcd1cc636d80c28d6b030c36b86db0d5e1ad436087311fcf3f9c03d4ffb8eaa1cc27fcc7051fe93fde38687470e693fd60fc823a9fe70f3429084309fe301dc00281389fdf01447aa471f8eb21c7a7f6c0930962038235cc6b901853fae3aa86ee9fd31bbc3aa86da8d731ae436e47238d7a1c8a7f3c00908593f9602b82229f7302340d08fb88dd71d5c3754fe38bea02027f0c0771f77030c7dd86c09fbf0b5c0378325048d3f763a786fc9fb708744a446f184322ab235cc6b90de204e27ecc08d014d3f167e287049faf06c409c4fd58eae1c1237cc7590df13f4e0fe82788e5b1d5c3964fd18df23f3e3ac86d88307023c0c14fcd81920bd27e5c6f10e9e1c2a7e4c13900ee3f1e3758fc58eae1b02372c7590dc908b6048822c9ebf024c7af4fc38d7a1c327e0c70d01861af436f422d85a609d2112c225003e08b27dfc1f904713ef6171871d81861c747ddc7570dad3ee602a80a49f6f01bc16b8fb583f6091a7d9c06f05ae07ec1244fb18a5219f27d7c07107a610e27d6c0210066088a7a2c0531e89061e04781869f57199433f4fa9897e16627d3c61f0d49081e10282070cb53e963388fa38a9e19741a5868a9f43199433e4f9f82de06327cec5330d013e6e08081ee9f3319ac21085249f2f19cc7cac65d06921a2a7c9c6730cba0d1c3454f9186fa0eb27c7c1fd00ae089a7c6c6710d493e2e07f82f49f130d9c1b4830704e53e0e7c1865a9f0f0bcc17680e09f0b189c34c4f83805e00c42d84f8186ee1a62138c2d304e13dfe16882729efb14b47bdc4e509f13de600e8031081533e667c82831d553dde1b3836b012207f41698272852307f414882709eeb12fc7ac4f7387220d9a7b8c09309720f6c2444f6f86e20daa7b6c0c9019a15ea7b5c4bf039a15ea392c7570e493da61ba86989ecf01c421a400180120014000849f088e147c215813b1ecb1ccc7b1c74f0de1080606980d9006907fe0ff82010cb53d8603884b908693d7e25d84889ebb130c0704f5b896a3d660e1857a9eaf031c06a81ee9eab01ac23b80809ea71974338868a9ea3036c0f74f4f80d603ec0404f4d80d611cc0404f4b8e5a1d5c39e4f498b2a1a62241c09307aa120a7a3c4b300e2115c1e984369e8b01ac07e846d0101120e25884829e8712cc23084349e8311fc2ad4f3f85aa09d279ec47f0ac13cee08c81809e7319a43404f3789da13bc01a4f358d0218f41864f3384060b441274f318ada3cbe274855a947314c42678454944f28e42998535144d28e6511853d14713cb679689b90a7a2752796c5330a6a26f2795ca3d149214c45164f298466096222ac42108a9) (ReplayFast.packedGroup 6 0x10c0fa90c3813e40ac13350b1a162334413f80e7211e309c01c8e4b02a2056c0b28d6f1a4239a40d8810b0316027c3ac86d10dce3fac860c1250a5a04ea85dc315064e3f5c6b743d9834a069c34c43d787b20f5c32d4fc780ee3f1c7eb50b181e62dc48478c272162095c6f490b5034a069c85cc699216f015c85950b580ae029a859c2a5201142c6725908f184e03ac84890b1206e3482858c1511ade00ec08481b100ee1b043758139215f0be4186509181d60ad413e81f50e3f1c7c133508f82c2392a83dc15902b642aa838c18b204541b608084e09f773eec7fc506189ce41661f884f8a09f056c693504d9b860584603503982b63d6a81bc055204b06840535023821210f2385cfbf0e163d8c7eb43398672194c1a04ff79fee10b27fac15b1c953fce257861a8e4f06ec3934fc180ce3f027f1c08920491af625286bc8d5f01a4357443d857e10f2132c08904c9120604584809e570b0c8364a27894e3fca3acc08520711d5e5138f2a8eab01ac7f1475380e242423a8c071211d1d3e24f90608e970af47fa407b80c601ea03bc06300ed01f6031807c80f3018c03c407f80c601fa0bbc08702ed08e6033823884cf02241334179810e05e20bdc08702f510b6034842c813f021404f442b80d210aa218c069086110be034842e847b019c11e424180ce090211dc067047508fe033823e828301940a0413b80ca04ea09ec065027904fe032813e8273019409c426b811209aa134c08904d11ace3aa86b28dcf1d5437346d78eae1b5a356c7570d591d263ab874a8e571cac3a947478e561d223a0c72b0e811d163a387508e071d1c38147018e9e1d12358c7590d611aee3ac8700802f1aec00b46b78d6e005a359c6b3002d1ac635880168d5b1ab400b438b86a206cc15f838a9f7f019c7df4fd7821601947eb500789664162802c06f20453dfe0488f7e84e30244138429181220a427f7c05f1e993d0e0388f42815b0234056424780de091a243c093090d093e037824e849701bc125424980de0922126c06f049909e6048827884e702441394275812209d213bc09104ed143e330850e886f01c421b414780da051a052c08d014902ae04680aa8b8f197c2e345158cc21452288c6610a211436330850c8a271984289408180d60202345c65d0d153cee0478f3a8303023c0c0417f811e05fa0c2c08f030910e60388438887701c421d4f6187b63d827a7c0511e9d3cce07e8fee9e5f01bc79940c381863cbc801c1511d890f962d583e48d8b1c543aa86c51ff13d6e5f1818b17a53cbe0618f2f02a23a72797c0c31e5e05447404f2f81120ae479780c31eb607e40a8814920061d5438a826b06a2370a801c6c5189e34cc7fcc0eb200d3f961ba82a89eb7030c0a88e4a9e5f053c061443d811206cc1a890b302ed030e061843d0e251c6612882e48e270584762443d887a36fc7208e7b1afa021c1a882c303f23cba21ec43d0e261c62797c26b0e2a1bbe3aa86ef0ded1c6615c8e391b6a35bc668808903660d44085827f04d21c643a386ff02ee062c0ac8d20887b10f4389c7131d4b058474047138e2605846e1471383f2022415c835104d61c543aa86ef0dee1c160b08d848def06cc0338319206d10f621e8db48db316447ad443d9c720134078808d20f635bc085806503660d4404481770df61d54377903702c242a2061c0c30db239547528dcd1d06316c6c78ec50dee03ac0fc808704aa0adc382843c814f023407980a68e0b1c140d08d388e130f4c2e2840c8153023413d80a88e0b042c07581f9010e095415b80670076401c36087570d5a1c1480280170476126c1e384251dee01c421a443da16a023413d827d20e2385a21ac067086a10f436085c90eae3fe221ac07700fe00fc21f84351de91bde08581b101d607e404382b70dee099c38a87550d8a401c37ec15b1a711bde07980eb010e023413d827d1f72385c69c8057200e029436081890eae1bdc0bc46d981861c247208e39184e36d46b7808906a206cc08586fd02f605dc0c4806301120ae407987130e2a1d5437786d91e5e04ea36cc0eb00c60ae436c471381120234135826903ea09ec8018de88db31c5438987550eb21bbc36c90b902751bf61a8808905721bf43a7871704d609a40f881f504f63f946f447278ae641341c6470985861c2485483191ab635f45fc8d79010e0d440fc826b0e2a1d5436280eb02b61c9a800c087031206840bb81091a1d1c9e8038d0e8e130b0c3848c071b7e356c0758255036e1c32384c2c3010e06cc39381b3058642c473d40c3a16e030c85487091c8238e46138db519a20ae4044835101d600e413f82690e321d1c36a809f0316056c6904709863242bc6ad40c3a16e400485b80870366030c7208e39184e35bc66882b906a2018c13f8269209e1c52061c1b3010e019c16190bb188239ec6be8cdf06a207e408580e5007209ac38a87130eaa1d6435987090db2005c12080c3078e10942e4849b217f3ab485ec071087942ee16181b3010e42ec393c35103f209ac38987590e4e0e3285dc2c3036642c66bc8c3704aa42c285cc573018542de72a8ea51b9a3a0c62d8cf1056e021c0fc825501d609fc85ac71f04cd40066da8c071b7e32cc6de806705860954042827f200142ce817826aa16303ac386502fa05e1bf2857c08705860c646be8bf91af2)) (q (ReplayFast.packedGroup 6 0x5e0618017014e34ac72040438502010a695ce7b1b7e337c0b08c411afa056c6954d7d857a07e40c590b104f6042401c80e50772021c0338b8502a205946be8eb70362430475d90e70e623ad41a7849b02023aa4270862f03be0dec7a44ebb88a63aea860d00f0dce3fac8608078a16300e407290c29eab00e407281f9057a01dc360871104ce09ac14090129d2f0bec1aa4c07829a325a38fc0fd1ea9029e05380171d2e36f465981f904fe039c0b08c0704aa1c7a74bc0a7002e030c0548cd502c230dc12a80e7056e3a5c7ddc1511af13a5e01c80770d821bac04380670362042c7e3813b0dae0c5c74b8e911f7607cc1864e978946128474b86a11d29029e6da90b11c71005e0618161002e39040538c40a1db117c7b350e389663d9a75dc0790d821b5c356849b093e128c1e38ead1d760a962ec90bc814f36fc0438e7b170a03cc0a890371afa34ac0d8803b054a029c1298e0300ae43648718fd89d53117c23a846b1d5a3adc754851f079242fe09d8f630d6d029e04381b1054a042c1dc81c1057a07e403380a700fa1b043758fd51a061ab409d8ffd01be0f1c21385c9217d029e5c280a721d70694871c1a71d71029e053816500b23adc2288ea89fdf12cc2704eb98c5e1a62152c3b901e6070415e8067011a3ad407682a504a6380c7f780790d821b5c75c849f00e23ab27f7ceb501e610fc227844908a63aa47568eb7216e171434486010bb218da152c0ed057a019c03b86c11a061b5c06b8eb8802f058406180171c7230dc15290371a4d06a60d486989f77126c7ea8067047617242148e8d217a3d1c1e38e87007e1ab2152c2a51d2203dc6de80eb010e0adc033808d038205446bc81b11ff21b0436b8fbb1d2e12bc36c8e949f77126c16d80e100e21a8474684ab1d290a960758dbd010e0adc033808d01e60a940a88d7903623eea152cfef093e01c474642a3854a0a8c34c50df81ee06ac7ec509187a63d9a822c0330819005e8228161002e09540548c06802f41140fc82b502c2005c603909102b6438c68950ab82761bac3715045a16236d275cc4a1208a073c75c507b8a420502822c49b0946038416d8eba9fdf12847f781cf1d293fbe24d84a301c20b6c74b46e989ee0492022c045074d0aae37486b6815342c406180170152095412881f920f60aaa170c3d321790aae15a82ab19d234cc13f80e70316010486142ab856a3fbc13390430daa0aac07780e705c22f4c7998cc2855705841554fef84fe05845e942e182c231ca054c0a901e609440fc8067056a02248558e0d009a05640a780811e663fbc6998d8508ce3b7c765810903623b540778049208902a612a81f905c2056c05442e1856a02c417080ef04ce1c547f5816121be31ca054c3b901e60704046825504a207e403382b5011205840a88c1717c62fe402b810903623f640c481df0152439c1a783a7062a3f5c3768f631ffe1b74133849b04f60384872c025044502a60798057056a022406f82db18f202a40d88fff207e12bc7ac8c76a18b01dc01c8ce89a0707e47ea8711047209ac18a86c5869e0e9a00bc6c5002e03ac85881f9056a340c0ad8ce904fe00e48624d038d8a005c85890eb01d607e403382b5011205440b290e504fe325c6538d03021200ec7fc81b10d821b5c3758fd50d5a126c09d8ffd078e147c2e490bd19f543960fc82b50e96099c2e48715201e4392875c1f9056a33a4699827f1ff2418c13350e98b9242f2873c177205e09aa86ec0571fb11b1600b86c521614096260870787a610da362c6c500ae4094383909103f20ad48718d328e0f1b1402b80f303f20ad40ad816521ba1c1c7ff80a98152099a86ed09103f20ad47fe85c921ba43960758ff900fe43946a684530896352c7a38d428d8b4244706815b0d8943960758ff900ee00fc69e46c583f20ad4362827d1a2e438e7fc90dd8d821c44809826a8d8b03ac0fc82b5218e099c3628d16808b0b6c3514017802e039c02290dd17a543861e4842ca1bb039c0b08ce8808b005c07190b1008a437402b80a9216201140778c73016207e415a82670e2a3fac62790dfa06e2f8c084815102ca2fe463a813b0a361b6463b50dd83f2019c60b827d0e96437481b8be2a1bb0ad460b827d04ce1c547f585c901de31cc05880890212011c62786b3078e05445fc813b084e31a4859c4b321790116071804d008a06847ec4045809a038c054804d01c642c4022816121b23b840d390b321732e4c34c4ee1809a3f62022c1f9056a099c38a8feb0e96172407780b100ce02240a7816302c234cc6c28edf1c1a3b8408480470276146c28f86b31dc63b541e384b52179005e85890b903f2019c15a808921ba2f4c13f874b04ce172438a90431fd61b54155814917f206c4085813b203a10a424d8c69217a0f1c1e98017008a3182155cbd31eb60aac5f150dd82c207e4674827f0e3d4356020818b013d0aae020809e854f0aac34a82a6a17342c486a90b8a1b70f4c22d840ea1b3015c07982a321a7069405250b981e6434c13d827d182e015c05281a5034e2bd407990b8a1ab435413d90d7809a03cc80450d5a162434e0fc871f856a1c7a868c05701ee3f62867c34f07520e9a866c09f0da2403c03b50cb81ee402272fc43f08a611247348e5f0a121714864c3d3081d431e0fa803d218b099c83180768087) (ReplayFast.packedGroup 6 0x108c09983d103660c74678803900ee1b0436187110dca09ac133816d02e20a040a486ad1c2e34e41e3812509e60fb477a805f0b8a104218ec1b3057a07e41c58fb91a7200ec03b86c11faa1c447df8ffd04d619b41a9831c87a3005c021826908460af40fc808900ce109420f826b06a233c401c80770d821b0c7ea86d70dca3ff41e881491a710f4685383d0883f0af404480670e2a3ffc8079011207e01dc03f8ffd093600fc01c843f083e172467a870719f5109600b804304d2108c27582bd071601b415e81f90112019c7dc8d39021200ec03b86c11faa1b5c3568ffd09360f1c21284351ded13ae15e81f90112019c1a890f504d6062438a8fff204e403c808903f1fe201dc03f8ffd093600fc21f841f0b92386c3838e1e87a304240c586ad02f204942d1842509d60fb41e849ada0e234ca211c2bd03f2108c6c7835121ea09ac0c48715201e3fc403b8d67007226b24f1cebb1c2d108e15e82e90e1a0c6408584231c2e3aec7aa8cf088470af4386831903f20224033803d1fe21b043758fd50dae1ab409d8ffd09360f1c21185c9217a3bda4d6d027194d0e2e13d829b218e385a134c043002e09a41c5904c8dab12bc2508ddf0c5a376a1c5c0ff07161b543b5cbf902a2313a394cfff094640fa36acc4f0daa1c2681c87268dab0edc0d882cd057a07e404480670e4e062436a8709207d1b560e0808d059a126c87c80e087170e2c0b083bb059a0af40fc815905ea09ec13390430daa4354699470583160564699432783960b341db8327074d0e2e0a7838b03121c14393c1c107760b3415e81f90362042c873834f074e0c543938fd68717070416681611b0a0af40fc806703620e2c67447278dda1c2617a8fff04f6099a1c5c06b0112023435f80e104f6126c80b4269802e03fc826804304d207e4392838b18b641c482487088e270b3c17a438b8e2607e4838904907151c9604a82bd03f2062c21e8c5b1eb60d4413587151fd61bdc0a48bf8887b1c4c15e81f906a209ac38a8feb0dee0e2e0a781591a1d09a6134804303f20e2c62d843d20920424384cbf902922f8a1c5c269008607e41c58cf1087a41240848ca70296325a1c5c269008605841c581a10d9b3b140fc843d021234ca134c2690312010c15e81f90112019c1c58c5b17a60d440d9808d04d61c547ff8feb207e1bdc24d8bf90c6701b484e438b80860af40fc838b19e20d4413587151fd61bdc0a78ca687170af40fc86bf04f6099c38a8feb029e058476286f71b090ba60d981b11b1d09a60c48043002e0b3c06d82bd03f2022403382e903de09a42c8838b18b631e463b8351036612bc84b438b802e0b3c06d81ef0b220af40448067029e058419c8ee119e2341c6828ca706a242a44f184af0e4e3caa134c017059e022413486331dc2316c1c58c7884d3005c77d8c731a0209a41a8814f02c20a7c19c90a906d226b2174c2e9078633a435f8c4e8c6702246788d0707170d440d984a3212d09a663986bf1a0102a602f87088087005c71c838b002e38e484780a919a209a4021438d8c661a621c5c2c10c5639b2134cdb5184e0e2c07281c1077603fc166803905ea09ec04f86d10d9a3fac3888269069e0e9c85d8e4a8717062c7fa8d208347037c2704043a11e309c71c8e55057e02a466880e50e4a010c6f480391b6a43cc36080790d9a027c13d8d6f1a421dac733843f0366018c0438b71002e03fc1c681a31cb2037c24d82f50dba1ca41c54e5981fe13843198f488ed7016c2278e5f1cb10e3600b80ff1b6a38e40548cd1211e309c01c8e550e4a0afc07280431bd243cc36686c100f2027c13d8d6f1a4206cc1a88063010e0e3417a83c107160da4394876b0eda1b740ea849b01c135be87986e3021241c409281f107e2088c02f8e588e4b36d472a81b31c720d4415f908f184e02a466880e50072018c0438b71002e062c69080ff0e4a01e421f8e6b1bd20e346b782f504f60a7414c82691ffe40fc24d84c91cce3d242704d6f802e0f0c725438d9caa06cc1a882bf00c635bc0ad814921520e326b7ce5503660afc04387291ade1b72735c0e500c607d41358fff207e1324845472581fe062c6908e5503660d4415f80e500c6021c36087110e4a1b5c134827b1ade0e2c17a4e698b2207ba1c5c3a907860e2c0a490a89adf126c1678e6d094612bc7338e6b0b223d62054cd6f002e03d471c8db516e202a40d081a5034e34847348e55059a0eec17a82a10d3139a60849055087935be0c480a9a11e309c00b90271bd2392c71c81f501ea02346da8087078618d473380ed21823954166815105ea35bc315827b02ca06c40858e6d1cd20b0405490f980323f62860d0271bd207d415f835104d61c5480790271bd200f403c86351cce114c86050f7839e0e9a87ad0f30d8201dc0028007087943ce1a882bf214e1c44861801104d543c602a8fd8a1df03d475dc0571d7541560f881f520aa37a2861c351036605da860c1651cd1422e31a8e669ebb0de430882ae9e130b340e7908a9d770a6c8044dbf839e36fa054c06504ce1c547ff8feb207e04ec24d851b0152038275bc3c9085502a60e78e6a802f005c0548e9c9d6b172421b40a9802e02a47404ea9866e0cc432d4e41897e42f26dfc2db1eb935f625f843a8153005c0548dc29a573c243838f1081870f4c053c4bf1ecd))) (q (q (ReplayFast.packedGroup 6 0x2ce07680b10166038c20d8d331dbe0b340e0808d0ea202cc1dd8d030d8200ec03e843f02121b8c0fc80b101c6108c0c4872721ce04946c2834f17263b5427983a7088a0cdc19884c91d95108e0e083bb01c607bc2ca80ab05420a7c85c441b87760b340e08d030dc61b0404681512052106c084803b00fa108c2758189084913ae16681c1011a1d4421f803b02120eec0fc872721ce049459f8d9b069e13cc22283a71b2a0ca419084c980b210f61eb840a884b0b340e083bb03de13643d580e0884710fc0a881c107760b340fc84351b461c2c18a83a7069e05941358fe31e3e1c541e3844b20223c447fe85c90871106e0e082cd1a96345c3a8803d1a8601f422581651a9909a60548133008609a400b43c187821a62134c0b301da18d40fc8efb06a209ac38a8feb0dee368c0a88ede8267413405480e30086005c099826908360564627814d0e122fe220dc2690836056c627441b81c6106a20fc2a12011106e0d08ee084d3038c134841b1eb61c9c3b5441b82c2053c0718ce90e0a1c9c6c24269816202cc071826917c6313c57a81c10776042416681f902a22fe4393818903de059463a82f504f60a8414f82670d321c542c58feb18ee0ba628d813a84d3038c0b08ee103121c9c0a78d84826704cc08e8043015202cc21e82e9189d04ce02180a9016604cc366804303f202a4059813302c2316c8118be28267062439282e90266053c627413383f204cc13442e982a20584134c1f918b62fe41a886f7203e09aa099cce90d7e09ec13387151d8a1bbc6c240a98086005c054813304d20ba474044178c421a8a18ec2cd01fe108a174d04f1f760c741298df5076e0b348148cd50c6a3a446de818b09223a1c2e2810905d2021c03381b11fae08c420b827b04490c7682783b7059a36f418e8cd50316106a18ecdbd076e0b3418e841b9f7600ec03b86c1214e04240d88fc702ee0c541a781c1074d0c7607a808d007601dc36086eb02120edc166818902a235e40d8813b038207bc0b28e930a36147c74a8e8d0aee01c4070426981523a040548dbd1d0606cc02182c30266021c033801704d2094c6fa90ef19aa106c18e86f7029a35e218ec0391ec61b1c36e831d00f1106e6fa90ef19aa36f4693810903160ba437b8fba882f00e43ac809f09923f9a18ec4c902e10ba601c86ed1ec61b3c37286c7013e049403c827b07e208942e28e8684d33a0c1348dbc853b07cc7f88fc5047109a616181b320de3eea0b8c6351d2104ce0548ea5186d02a6021801703f20af41348133059a05c414e8cb305d2094c6d78dc3076e32cc01c80ff05ea18d413d80a904ce418c03c42e9807201dc3608dc303f20af4388826704f60b341db8fcd1a050a760b882cd053a094c6d78dc3076e40a214ec1711b860b3415e83b7205236bc7f8829d0d8206bc681429d859a0af404480671fe21b0436b8d030daa073c6ee4171859a0af40fc8171035e06d40d8841704a60ba418e8b931c1a3b8c67480ff07760bd413d8299053a42c434c81890b1607ba18ec3b702e206c420b825305d20b3407f82f504f605440fc82bd194e0c74858818b1a1d0ba620d82e8882f109420f8171035e0b3415e83bb082d109620f8171084a0ba221ad0ef1c4d10960d782cd057a3fc436083bb1a05107e0b881b1035e0b3415e83b71a061b047f88077007200ec20d8c07194d106e1db82cd20520c9e0a88d6682e30af40fc806702e20c9c129841b01fe0b34044841f203a410c133827b08470eec17a441f8c6a18ac76f84a31dc9106e07f83b7059a022417a827b04ce1c547ff900f207e126c20d8039216201e4264818b087e056c68b8b2b1a960a6472c441b8c6a18ac68084a31a0d0c9e0b88327059a0af41dd81c1082f340c36090c4864f07e415e841f04ce09ec135834f059a0edc19382f50192340c1d386c1062a01dc3858039194d0d4e03681cb01c105c616682bd077607041a986c11a06094c0b8435387760b347f8817085d343bc706417181ea0af40fc808900ce40a417a827b0c6a18ac1338e270e5238aa099c1331b9a05c40db8d5b02a2370a0b8c2690266005c02182e902e102a66ed843f0892113c6eb80a91ba505c66e68dc3196600e415e808900ce056c0b880790d821b5c31a862b1bb6128c6ef41719b8632cc01c8d1302e210fc15e81f90112019c18c810702721bb43798f630d623f0c36e83c7082e090424d8eb51bad0ba66e680f505d20d4c20d86c11fe201dc6d7803b204e0684689441b857a07e47ea87111f7e0e2413543d18c6a376a1c5c3bd0d310ba66e180f505d20d4e1298ebb1b5d0ba66e682bd20de05c60a88d5a8267005c07f81330366400c174416d88a601e4365874109a904ce13480430266094c15e81f900ce005c0b681711d8a33c41e186fd00720224084818b216209ec17a862b0c6a037c77e8efb094640743988745201e1acc30b8079078e106c2e4843f086e3bda0b8c043057a07e41a8826b0e2a3fac37b801704d204cc129816d02e2052418ec15b1b0905c60b88151135a33a20b8cca720e2343a0b6c9e3057a07e4044806706a209ac38a87171ffe3fac7ee903f0dee05b4036849b011a06fc07082cf02e206240d381a5218604240d08b2b1a9e128c75c8d4a82e3409c0a88e0c82db0d446b39001204d04ce1348043057a07e40448067002e) (ReplayFast.packedGroup 6 0xef43d9809703ba1de43be81eb10c11df6068802b011e05bc17f8d5706ae0c641238db28ef31de41de809301221f243be47df8c2a1aa23ebc3f909f11f26131847f1d01025e0ee80970ef21df43bb87c588fe3cc204bc0970fb205bc81a87d6812f3c841de80970f650e262bd86a8812f19a4049808d01060244047867d0a66215c17f82631d7636e46bb8cd31d020e241c380971d06127425385848f7318541be86a48f671ecc3e287b90cd2343c0f587be8f8b1ecc1de8f2101a20234015808f0f7a091c3c28c010fbe1ecc0498091011e05bc6dc8dc31b6608cc3e2861f1b9618143e44c018f7a0bfc04785670ece05bc6ab8db306320d5a3efc76706ee1f7a1dec34b1e9a0ef43b687b30fdb19a433f47eb811a006c048802b04520aba3f4c08d01220ab415386131df51f9e2a3850c8edb0dd4046809105de3c52301c2f9061d0ef61a58f4d1e42034401586030f9a091c1de81e50ed91f7e09681ac8f4b04740d643bd877a1db63f68f390a661fa21dec76d0cd20ef43f388830fd10ef63c6827b011a006c01586610ac61fac3d2869907660ef411182151aaa32f404e8ca1063232d23d2c78d04f6024c046801b0056183c3f987ef044e085c04e847f19851e2e25486de8ecb1d1480e46039e42077465786030f161d941e183b902c230040b7879a8f1700ac13d801b04461e94068802b048e09ec062801b0122378c3ef8def04aa1e2c60647df81a23a423d2c0d10056091c13d8093011a02440b087a5183e38e466582571c6618d42468e3a8f4b03440488e911fd11e2e2fd80808c0732bc79081dd01a200ac123827b0036089c66d86030f4a1f7a301c27b0056006c11380d1048e180c3c587a58f4a355604883b91ac1180e0488093011e085c6d48df51bf2371c30185b899b732bc7908cdb1aaa09ec015801b044e02446d58217077237c26d5c7df05fe0d526aac27b0056006c113837d0f4a18ac0b08fe699b709ec015801b044e034412380910f160bfc1aa837d0f4a3582657c0d104f63a4413d808d003600ac1dc8caf06a2336c1118cbc995f09ec00d802b195d3006068802b048e02440478d551b6236dc6dd8c01063236aa7f4c25304a230ba7f3c0d10056091c0488de31bde35846068dab84aa1e2a66dc28104fa336a657ccaf044636aa657c08d011e0a0413e8cae997b32f413f8dfc8f4b085410e87a49fc7167c2dc4dc79b8e1df27e8c5391a053f1e23f86069ac337c46b083191bc53efe10c82331abd3d367a687f69f7704841874fb98b3e098c23f860c9b570234048808f195636a413f8daa9e9b3d343d88f5b842a404a7aac01b0056088a7a6c7cb06ea023404887b12026083c10c82af0c262202790c0cf0052051a78fc6ef055d3c5630882ac9e2305448564efd855e3bee00d802b0451371e0b788649a6f34dc6e3818b19d93bde168820304913bd61658ea49d8b24ac1f989169d77098c1aa4eb58412082c32d4eab81120ad480e4ea583f6092274ad0cb06f23f62749c06703e61ab2748c0ff07860bd2746c4a9079a17342184e878b9a10ba741c10b1b3539b604584a70dad39ae0e3836302fd39a607f8e678382038272fc0ff0386038272cc4c10875395616482729c573a6c76181c1059a0eec1d34e278b3e16ea70fc48d0916324a70dc10101e6326270bc27f013e40ac8194ddf8362042c0bb4ddd859a0e9a6edc2cd05e91ba602486e88c33181430c4dd781220b4c0704dd3820e042c6424dcf8c2240226e6c117030d366e0328fe89b23041c0c58d8f836205dc823813a9b0b017c6bcc5c5045135be02f80349acf0ad40fa827d04cd35760e28113028d349e25c8d269ab7071c1b182d3074d35661b1827085430a8407a90089a9f0e3c18083649a9b139429584fa9a8716742dc4d398ac61a62699c5630a19349e1ed84369a4308741434d178c1e1a62689c65d08270de430886988813102401084129a1f14e433e4d078a5e13ea682c2f7061d340e27d8d018c7619f267dc2eb20e933d61b8869899e3188c0704ce18cce19f20f1c1e303a6038263cc54b0b3131de2948c75825a143a441c52f0d01218e441808701160224306863f0ac2218a62dc2ef0c6d0d6617d8358984f022c0448c06831f021c042818e980f167c3064bf989ce15825f1c0670e6a3fec7e18731001a08ea4f1c08b09521b5a4d6c08d01e603823b5c01d04451ca61e984591ecd1c9e02c8fd88e4b016c114470b8e4a06c438547258e4a35640dc8dce8e4b06dc0d981bb1ab91c5e0808e688e1706d40d98d908e1303b407280eb19c11c1e216907f00f51c1625f81bd1e76078c2bd46fd8386040484446f780ca14845138f6502811bbe32f82288dab00fc222842d20fe01e2367c6cd1d62114475346cd888a112c75546bf9a0e173467d45e7811e15dc07080230301178e07d85a380a63d32275c1b7063204e2264c05108f2020221ac6c100f5109602c90088847108c25084ab1e21108e790849f1e29106e2f185e70cb50f7e1298fbe87a30a7c34c41718ace1a62099c6770d4502a61ef83dd0cb5010e04482bf1fa1005e00b80a9008604cc61b80ed02e10cde7e2823a84d30c6437b8fcb047104ce0218ea48167069c7ec40438152005c09980ed07a202a409980e501da005c02186351a01010e81b80a9026603b4021801704d202cc12986350869)) (q (ReplayFast.packedGroup 6 0x640128229068217fc3c784cd0892367c2f981370f4e398c11bcff10d8208dc36b434180e2388c2248e3a846b01c40378019004a0d0411a84491cc617e412982291c4508d6037806b0032009461585f90452306c2f98234868317e40378019004a08a41a08ded0bfe086440c47dd8fba3e5c2ff8879026a01c40358027003217e441e844708a611342068c5e9aeb17e420746d587921b5243cc5ff10f135c6038806f00d630946b1cde704ae38fa43cc1350fde036406a807100de21e42bd8e6490f3036406a806f00da202c28f857b1ae91fbe038806f00d6111c2298c24826b37e41a481350fba109c06c80c70bfe1384038806f00da01ac6148d711bc639823eec79d1c761e862988796884f0d042f984270a6237521a0c5f30bfe358a11ac2190fba08cc43c41359bf20d2409a83410bfe08d2214c25104a6311211ac06f00d6006401285f9045208d46158e6f1bda18d4314803d0fde390c73a825701d60aec6d08076846b006401285f9045217cc03587a10852094c11a8c7a885301ac60d8e2d04aa10a23d0c0710f0e1e9c11b8c7d0c5238cc31a87a11b4e3ac2719c07100d632042e68c6c9b4f0064012822900e203ac3d08e230fde3fc46d0cfc905c931f6038806d1b4a3c5c18c85cd1dfe1a84793423580de01ac6158019004a18d411a44298032009431a85f90452381a213c7db046621ca11acc4504a235dc60d4135868201c46d08f1b00de39cc0368da71e4a31f47198df900c20d24738875b0f0e04dc09a8e890ce21a8c31685f708d63b043d38f0d056e03ac11a8429084e00fc7e74e89868201c46d08f1b18fa3a062f9878f08421e9a738c2551c7318d47604da1868231f47198df900e201bc0368e391aea368422583490bfe1e3c41ec7d10be620f271cc07118fa147c78c83411c6638e43ce85311c7717fc3c74e3980de01c473282550c6a3aca719c07100da01ac63f8bff0a3e31ba70bc7970faa08cc2f98852862f0d243cb87d504a60c5c1864c7d80de19c43518c7d0c5239c263ec7970ce231f435182550c5619c435186291d7d31f633886a300d618a463e4df986823d4a6f1c44b0a3e202a6eac8530faa08cc3cb4dcb84823f2c0a0476f82421dba6e4c4210f2d371e14582f49b7715ec3534db780de01b41ce8301068536b6037806b184238f412b8de49b5709541298dfa9ac71f4441ec23310390d0633885290aaa153c34483411ac51e863cb84210f1d0d066d586710be617e43d08d97004e0064207806b1b6e0d0440e883d10f20fdc62582531c110d060138019081e08cc1a08dac9b6f01c40358c4d04a6382a1a0c5cd00e201bc036806b0ece108435083410fa91e860138019081e01c43cb878f0f261e9c3d0842107ee3b226d8c07100d6313412a8e9a9b5b16044094dab80e201bc0358027003239247268c210c6a17e471e840f1c8e365c2228de504ae1e3a6cbc019004a08a26bbc5f90451358e35186291dd13586037806d07260ce26abc0d9018e13826aac5350a661e3c26d879c9a9f1a4478f4d0f856e3f02357c6af047533de32a86590419336e1808ccb86e20d9a65fc3c9088610aa65ec1f319770b1411d4201840210da658c4c1086d32be2f08ea499530f542444ca18cee1a9237fc207048d1b4e1a8827f0da605dc002801119411b4e37f8fdd20861b4c1328007013d328e2ac817a99430ad470b4c1f8362042c0a04c0180ca06e480e488387c6196a430c2bd0481215e0c4834f02de060c604484b81e2020240dc81b0e1d20d6133871b10371cac30b47658eca185a40bc40700b6171a3f8c36f1a9d1fbe10e82150f411f660378249005603823e6c16f0ab91f2604e81928f7f0dbc34c47bd8c3e19d435147bb8a1e1454276840c8f6b0fdc3d9c59f0b6d1e3633b83930d4d1e2e31e867e8ef307046eb47778b3a16da3b9c01d21491d9e7698c57088a3b723afcc211c8e111472443bd9c6a392c3028e52866f1db400b42318a9e1a2a041c33700f5005e1de80170f6a1f3479080d1018a023400d802b048e1e343b3823104661fc43aa85ef0fde089c10b8c11197603946b1808f1b5a024c70687f10ebe020c0d8861f0f1638523b3c7b50126023400d8091005638d46668e4b04fe0a0471e8de50c6a089c2e28e4d012f122c7234017877a005c04b86710ed1025e00b81e5012e0ef43e58781013a1d9c131888c8ecf02340488cd2802f025c1de80930122005c3e5886b0f92223220ec66d0b42191204dc37d013319d47d3401783ba005c04c83bd0eee034c067808f109615ec04d401781320ef40ee876710961074049808f0122005c2ac808d19621eec04e87768ecf212c3dd8091011e098c3bb816f1b7109862ce864484bf097c654848b1945097e246848f1b2d02660ee8671077a1a2c2a783bd01a6033c2bd808f01321dcc41c825f1069026e0b78dc881333c841de82610bfe1a2c29484e50132026a20ec0d1083300ac123426181a6033c2bd808f0f7e1d9c3de825f82de15b46e4409ba0b2205a04cc0d3018a0234041802d00360244015808f1ece138420580990ee202742fc881b044e1e441fc8217197d02661f884cf1baa365c7448f0119ee06c4085806504be098420c841d013602647e747698aa61a2a04bc3bd0f66077404b87790ed11df633388828ef31f640b7808d011e027465840979e42) (ReplayFast.packedGroup 6 0x312a266c4cd1ce2056c5f244cd80da2f645f08d0d089613340ad8d10899b133468685211a8a2f645f0844b1a3e056c5f38d2e9a3f01bc0ad8d249a1b2f84038806f1a1a056c68f4d0d97c201c40368d2902b63432694cd4517c201c46a3815b1a51351e5ec8255099a2f845ef807102b6351a6d8c0eb04aa0adc36b8d9b0d82001403b4be197b201c46a284cd00de01b45f08ed91b12393c7508beb8a422f9e12a879697c301c4266806f00da112c6c18e491b622f7e28d879697b3133421f807100d62f646268c530a32110c625806f00d630840388c4d004e0064314840d1dda315a5edc43f1aad2f660ad84cd087e01c4036806b17c22f645f3852108862f7c035806f17b601c45f08027003218a42068beb1ddb17bc7764e17909a14f442c83491c2d35461df86989a8b3d3431a8be580e22f946a88d4708a635126a8c44b089235425f2c07100d62f945f04f4d8c6a056c7384eed8b9a214a738c0711ce23bb42258ee788923b9a776ced91d07114c76b4d53975e11445d1479d975a113c5d145238a422132266cd531d06112c22484cd0f3a148c0ad8ee68a471334291879d1aa63a0c2258eec9e4f07e47e04f21843e16cc2064eed8b22056c7764f1f9b2e2ea2741c4cd0f3a354c0388e831e3e114c0ad8ed69e3f01c40ad8ed89e330af47fe4e838a4613342c88e829d83094c14e4e8985ba09546b84e8380e2056c76d4e399c723c926a9c79d099a354c0ad8e7180e201ac6268c53088e31426a9c4cd0a4616446a94e3b888630fa6f1d0110475343e1288d0e9b2f009c00c86610cbe103a6a9c06b02b631523cec523099a01ac3ce8d530b1a057c62a4d53899a148c3ce8d531b2e057c2a5844100d6312c21f87249b2f13343ce806b1d1131ce639848f17a9354e3ce8d530999345633b8db68f3b148c266879d088a113c1f380711b2e163468a4d9780e2057c740479d8a46133421f80710f3a16340af854b0e4a0d047664d1582be3b6a3cec43f0a961c940af8ed08e4b009c00c840a8a47378c68a85231d8221ca291c523026a133421f8e3b1bc6133468a85230e4a01bc0358e711842312c2208c510c6a17bc61d879d04a2365c6084e718a46057c2664725887e009c00c87250a1217bc2074d1984a6383a392c445089201c4037879d02be3a0472386351ce1148e68a8de3099a148c224844b0e4a3a0a291cd151bc604d443a806d00d634645fe884d0a4619f2760c42110993a0e222844900de3c2c72e86351a461b3268ac4cd02ba34526a9c07100d6057c6264d1580e201ac68a8d1918d9345668a843f01b2031c0388d191e06113c7604d159bc604d443a8d1509991c9603780250e4a3bfc3ce4d498c7a0c3a68ccde3026a346443a4d159a2a346629a884c9a2b10fc06c80c709c2009c00c840b0a121fbc038806b004a31b43928d5317d11fbe038806f1cc61fbc7304be99c46114c71044cd9bc610fc038806f00d6009c00c8be91a3e2f8468c8d45099a352420685c51aa634526a4cbe900e234646a2807100d62f842298d47099a10fc7414d1980e22fa46a485911a31350674a8eb89a33378c5f4806b00e22f840378d1f0c6a348c6944be997d2378c21f8d411aae3462691c2550f39346622284491a7e348c7198d189a4701bc6918d5384a61e726a0c43f17d2111422584491a8216442c78d509a83354c6a08e83804e00642a5840a97cb2f9c2238be497d301ac5f4806d17b22f746f1816517ce111c28f8be50b222132437c3e70b3616fc2db886e9bc710fc06c80c700d615f42678e831bc613845f24ed38e663fec7b18731001604ea6f1c57d1bc53afe11987ae9bc710fc06c80c71d061384267813500d63afc6f18c7a9d7f01ac2678e8982be3142741cebf1d12057c7414e899d12112c3418ed29e2b0b0c8374ed39d12112c2228ebf099e04d403780251e32221c7698f1f1e2a1c962e287249e3f3c2c3148f0e9e3301bc01285ef0e4a3c563d78eff9dfe094c12b8e6f0c6a390a77fcded1c5a095431a8e069da7112c21f80d9018e01bc2e684e11cdd3a2609a8de3099e04d4038806f1e2e398c31a8eb104aa3a22760c4e11e2d3afe267843f01b2031c0388ebf09c2351275fc4cf087e11142258d571a7e3afc7608d971a313b060378d2304a604d47444ebf80de348c09a85c51a32094c744c6830f5d3a0e267843f01b2031c74184e11a693a0e0ae84cf087e03640638e83026a378a741c4e11dcd3a0676b8e75888a3b32738c2551d3136b66d58dac9c7714242ab4e338b8a365a68bc65f1a2d37e63ad86d69bc714f429888589bab01bc038806b184a0b141618c710d4231623b0c02700321d826d3c5010aad34ee06c80270911311e0d88e82985b01bc0358c2b00c2320471982c50dbd201e037806b185a30741288c468fbb08648094787843a16f23b0c5c3081904de3b08d9a826b04d409b8689100e153c21f807100d6009c00c87870fba31323c3c43f00d6009c00c844908821e1a43cc3411899201e2ff8806907b00540038706900f04dc294858310251f76224844f0bf2103c764476f900e07743b747879aea312a266c071099a11242278d3a899b01c40358be108822f7a1a0c449089e3b2211ac6130d3104de3ee813500e201ac7a98349046a1e5c3c385f9026e17fc7408c6c826f03b43cb879d0eb601c4037806d00c2)))) (q (q (q (ReplayFast.packedGroup 6 0x30ec14f86ed0dca2bbc01380190816103427985070b8617141e08c11008e04940c4854b1ead04de035806d17e601bc61082b701de04da18dc0b300d6027c3b38c511ce214a40378c2100e201b462a858f099e0c6c3ed83390d421a7c62b833f0b9a195c2f68872863704d443a806b00da2fcc0378c21063619f214fc0b300d6027c3b38c510882312c73884cd00da2fcc083806f184201c42758c490ae631542c784cf0d421a7c62b85cd10e621bc2f6417b8ec20364063801909c23a546a38698816705ec07580e5013e1124222843f053e3a7c74c80b319b10a7e31a817b01ca027c224843f018e01c400c8e711d022e546758be10c621a6414f90d282f7027c224807100de05ec3738e811c9a3fc47198e0e8dcf13340bd809f088a01bc3738e471ff22f92373c4cd007605ec03b86351c6636b20bdc6c10dd61b0c04f8449099a01b40bd87671ce2361c08386e70b1e15cc77446e7899a027c224806d1b0e041c738843f1b2e1b9401d80d5004e008c00c840b081a1bbc27985070b8633ac09287bb03123d5c3738dc48ecf10fc06c80c720ae01ac266811d0c5f01b40b445738372148409d417b813e11140378e4708923b3436487230d823f5406b807100d6009431486350ece3a642e682bb04aa0b947fe827b04e639fa04fc43f01b2031c038809f02f615cc317834120ae3b5a373c7bf02fd18be2b9807102f6027c0378e49087e00640128be71dae03b431786c11fe235e4705462f82f6027c266806d00e2360c083843f0ae62f9c76b80ed0c5e163c76d81b909421b9c1be85931722031c00c86eb214e04e418a87991c560d3c3b0869903320dcc1b88dc1014a377c0c58ce68f3301c40378e4900c2095415b8df88dcf01b40388d8300de392403083391d860b0c18c875d0d7118be0bd8071087e01b46c1857317ce3b5c0378e49099e18bc373837d06320ce43ed46e780e23a6c76183bb075e1ffa317c09f00e205ec21f857317ce3b5c267806f1a4639222b9c4cd00da05ec035811d02d105ee04f843f01b2031c038806d004e006462c817b02ca15cc7588d7b08a63abc270840d0b22171475986e717bd15ce0b2843f02f6133404f803b0ae6041c31780b30fde3fe436186e50ddf031c01380191fb2102c0c486ee8c5f316401d843f00e218bc3f782551ff21b0c35d8e3317d21e6467e845319fd1e660f9802700320a0c790462f80e2009c00c840d0bf2171424186e70f2e1ebc3cc87ab1aaa11fc789457381d600ec038843f00de01b46b68d9f04aa114c6ce80770d921c8c0598ca500da01c40378d6d056e009c00c840d0b8a0b941418d648167365c063801901663502174c1b9027105ee04f84cd00e205ec0b28c0482f718bc5ed859500e20ba46a8817a85d305946a9417b98b201c421f80d701aa01bc036806102ca1b3c0758d5305d2367c73181071ff20adc36086eb214e13ac77c8d571e9216440cc8f1b1bb206d40438fd70dae04ec18a8573074e0d3c0bd42e980e210fc06c80c700de01b42288d931cae041c7fc86c10dd61384038806d1b2601bc72b84eb1de63d242c881991e0a37440da82e898b318d40b2843f01b201c401380190fde30141f3840d0b8a17bc2448be904a61eac3cc847f1a56114c7894c05980a114c2288f00980b3c0c2278f1697ef06dc78a47258c620f42377c4f302491b9e74480711ae21b461298e00877f01c400c80250dde2d7a14ac01921c9027e038806b099a313414a809e86bb02240fc86b0813f01c40358d3100d601c421f80270032027c27984f70816317a04fc06b00e20354011809f17a20d74602819703010d760358071013e2f4406380191fb201ac038806d17ee041c0d8813b0dda1b9404f8bd1031204940238c15018e42dc035807115e60f6204fc06b00e201b45fb8107013e30140d890ab0f75027e020806b00e201b45fb810700de309406b80d5004606040c38189024a1b8c37386eb0da213ac09d8c5901620d8c04f8c3504f609fc7488c3e852b1334035807100da2fdc626843f1a5e34d46358d4518da146c29a852d089a31bc62f872506ba316414a8d1118090a56035807100da2fdc083806f184a13ac37686e5077e3ffc16180c700321eec5e890d9014a0a5460a827b186a07cc13247bb8082062c09243bf80d601c40368bf7020e06240d2812500822f421aec35d077e01ac038806d17ee041c06b80d500c2066460280870f760e9c18a8dd50d4231c476484a3034a1ae40748bd09d930d24433877f02de1fd23ddc06b00e201b45fb8107018e00641a7837120122f44020818b1bbe049437386fa83330354011819886bb01ac038806d17ee035401181b703623164602819983320d740bf47259a8e01c40358af3023a006434c87250b861eea6a3c0270032158c2054d4580d601c40b28c4c9a6b34d46974c69891e31a269ac06b00e201b45fb85910b2e31bc28d8c6c9a5f01ac0388c4d00da2fdc6978d3182ca31b2697c51b1a5314c429a813510e92f9631a8e9887a3035c063838b07a20bd2266cbe502ca1332692c1f30471347e0cb8fd89a23035401181871a1b0dcc0c04be597ca10fc2668be78b2e355a5eecbdd1a62112469a4be5899a2f940ae8d3497cb2f9403584cd089205745ee4be5899a01c40ae8d3097c3009c00c850708152f665ec8c4d08a23b225ecc44b0886) (ReplayFast.packedGroup 6 0x7243a345c38bae170a148c2d305210c5e026884a8457072479d40f180aa437a05dc7c30176021404586110c1e03c41128cc281e3183c3088782817718443e180850112183c05d80cd0f4612240198021045502ee05d87c3010a0224308860f044a03c2115c22b01e31e0c65b40bb8c221a54349868d01e23ae405d40f1803e008413980df091102ee18b80bb011602243aa884d10c502ee30880bb006603c424480df04e902ee30886d10c1e1f0c05780bb01720214139822b01be0b54164848907b61e0c6628cc119922f1c65a8cb90892173412a86ae81e303c430887c3010e021401981fd091212f442b8cab06c61aa242bc60f0f051f1e2e686ae8f871f0c07987c6908f18fc2b047c78c22183c804805701561e0c043808b032e36ba3e1c7c7019a122401980210c221e8c056860f04561f0a3e3c6110156402400f802100ae122406f82730f87021c044860f0f06065c6d447838f06086410a87c2862f021404483168f47032c066827300661222078c085011203c418bc7c70c1e348443d40f1810a0224242831701e2083c143884681e318c4044808b1bea021466a860f0c2239ec42b80f10f45215e042808901163354804804d0f4730dc12b8782862f121430886d110ae032c139801f03fa18c4307808b010a1e8c18b886f19851e8e3078087011603c43d180ac90af184436884850c1e215c3188225010a022c66183170c1e21be66f82510f05218626182d501c1215e368860f010e022c0559009003e013402b827305921e8e0cb8db51b5e215c3c1c7a3043a1e0a42bc857182e0954701485784a2094c620484d8b421832394c4bf0e51211e308860f184e1f0a41ec12d0a251f1e30887c6906f151c2cc482d83f6091a403c30106751ffe1c98ca08ffb085c6a147ef859609323edc02f003a08a23d5c3c303dd1e860fd824a8f3303ac357479381ee02aa357c83d0d5d1dd60fc886080b7016c098476787f2389a3b1c5630a1d1d861b5828b1eed1d7652b812111791b3601c86cc8e8f04640c3472581e23b82377c28b0b8a07f411346e78bb232c2368c2031efd1b3607290cc8bcf358c12a86d0826704cc1d344138aca104a2e1c64f0c9219541038587859609222a0c05901491336043810b03623f3a14ec29d106e14cc416429d8a7214bc42640b385f2191204fc5cd1975018614e8061013e1334059806d00de161c2258d73088a36647198d6903e611246d286351afe0adc12a8ff90a821b022c3c06d00d601bc5fe8bef088e110c5fd8bf50c6a2fc42c3859117fe14647198bed04a21e5a2c3ce170a3234a22bac6c100ed15067ea8dc90475148e27384f889a307cc68744278b1a15ea148c35b05210f4611185c68653198432e855686370c546ad4317810a022c668406180c20a760b280b282f71e4c0908762826f13c432d4061899a041c059809f087e01bc030844b088a112478f813702f639bc7858d4703be0c5c75e80eb1ff2095415b86c10dd63f547198e2d053a07cc11d857318fa3c9218bc0d701aa01bc011863107a21a647488d0906e20a640bf8eff1bc2062c3b1417b82f604dc2c88061013e1114225806f1cba3c3431a8beb0d9905ee26681370b2215f421f809f00c2112c2228f1f020e120c0bd8317013e1124266803b089601bc7398d0b1e4638e404283cd1ff21b047498e331c610c5e0dc84ab0a4215cc37a87470ae904de2668061013e111401d844b020e02cc21f80d5018e01bc0138019026e0c6c29085730dda2164372834b03de0624092831709e635d472e431b813e04dc18d8061089611242c3431b90ea148c09a413780c2027c225868280c3027c037806b00c2111c28f813718520c6c426853d0166213442c8349084e1e8218dc09f00c2111c09b84cd0a3e0354063806b0046006442381df0eea060442b8c091b223f645ea4137899a018404f851f023a2f6c2be85950b2207ac0ef87fd0eea04dc42c853b105a143c328829f875a0df435341378a3e041c08e867b0f2e048441685410a2a1d0c37585730c6a38cc40340618166027c266843f00d60a7c63d8441093e31942e184d11a8e1b9c18d8061036e04dc62e4061820e01ac03081390d721bb404280030dca1bbc5eb431b80d62be407480ef17ae1c946224137816604dc194806b01aa008c0d88c0b1b6e061a09bc6e7087e01ac04f829f18f6110463284d11a8e02cc2668107093e0c6c06b80d5018e1d741d381df026e16642f38c450d42302c0d887608dcf10fc035809f053e31ec2208c6509a2351c05984cd020e127c18d806f1856035c06a80c7062a0c6462e83a70b321a8437385e71816021c09b81b10ec2311209bc43f00d6027c14f8c7b088231942688d4701661334083849f0636035c063863105ea0dc409b476181de30b2373c1df09a302cc04f829f00d631ec2668107093e0c6c26884cf075a1ffa2e1c06f00d630ac15b82c5188a18ac64044d180d60354063831b03de170c0378c2b00c20b0c18c81b709a21ae22e1c085010e2f5c0cb8c0a863701bc0358c2b00c20f0c1dc8c4518ba0adc0778319036e1ae41a2875c853f027c266843f01b2031c27080d5018e01ac01180190b2231fc29081df0eea0604605818b1fb22f5a09bc06b15f21a62059c06b016610fc266806d17e6041c3b38e7118a2027c24f844118960c6c0dc8521026e)) (q (ReplayFast.packedGroup 6 0x183461b83e11a912aee2f985ff1b1e3cc455b8abb17aa29926a4d00b1882343c4d38add1a8227da1f0c4870066402c06f827307aa0f8401880dd09ea35240c084170ca6198c1b586971b3d3786096851499eb184467a4dd98cc619f26cbc5330a7a2992306cd970c1937561a4880698f3087410c88e88c1b13d43068c078ac641a463c43d18062198430783d11ede33d42b381808c1b121c8058d0f082e12f435483910ca61ef46d483e1006613d4330847d0c1a159c1b986990c22183c6d6816b180e167c6b48db70ac23cc43218d93131936de4cb8d4113c9301e5648db715a91836243900b07aa0f8c01884bd0962037423e8181180e18447b7863704ba0a2c2e3860c980f0f541f0803308fa30dc6d68dd50d2e144c08e8d450c062572306cc070c1a168456d4d93843a364a6eac9a3149a2b6c4f985a10c1a0ec413e90ae9ba319e42d7865a9b9f03d431b4dc9843a08644784db79e622ae241ec567107936be36883649b5b0dac1b382d304e536a68058d53082d352624383d507c2159c6a44da5843a239a6a4c50d0a2614a408e8d489b270c446c985ba9b3f3ec42864d499a9219f26cec5351559366610a89429b270f9c08e851287330c041cc83649aff15342874a898a662a2261bc60f07a113d627a8c37201635fc6208aa49aff3eac3de8aa09aab0b7c1d54c37a016310461b4a21945e2f545104bfb97f609ca62dc60f2016121c25884bd18b60f42655c61118b530de68784f5186e183c8058487082e0f8c1ea86630b8e083c857867f13a130de27a8d0f2016105c331867f15222a7c4e88a8b0b3e3362616c4e9151513d66cb8d9309ea402c20b86530cc612f4354837d186e121c01980df04e611f4616869506d605ac33f8bf9159d30b66c984f52016105c33184bd0d520df46164c37a0161844616cc0905ba0eac33f8a508ecf2b6455f8f31159d13d66c987671b2e13d432f860f11a60dc467a900b090e159406e8417181200c41f183d50ca606043b085c689eb1d9c834900b090e037c0198031185a09cc27a4c0b89ca2aaa27ac4170cc6194c23e84f50d261a542cc836b0a5205ac655867d1afd13d620b86630ca603746058d0f09ea06046aa836b0d2e3ec42cc4c0b86e615946054c2da01612f4354837d1a1e121c20b86470ca61d9c01880dd08fa184467a8c090aca0b740c08f6f04ba0eac6038a4d147614bc61b48d38c1e234a3b3c767185a365e620900a985b30b46c9c39120b61aa2616c60f1a1e402c24388d301ba3024018802107c60f542fd85c7028e0d347a785570516365c0b448df843a086446f476788fa402c24380df082e310401986530cc630b434a861104e60dac0b58d931afe19f429c852f0ece26126bfcbf91afd364e6558d35194932ae5fc867d159130b680584bd0d520e442438033004211f46048c2d082e191c32980cd01be0bd41b88cf50ad208a46c98cab055d30b61c88c2c9b2f105c329813106e6302c0cd836a985b0b746164d9386e2067c147836a985b0df41d58c2d148d364612385ec9b1f2b1c5658bd514d9361e10c85bc97f716b45fd4d838b3e08642dc4d7f8ece265a6bdcc09201535e609084fd87f213f26bac215125535ce18087f1071e19cc1a386d1067535c600f90049adb0be43368644996332c45494a5f8a5e14ec52f4d6993da35044ce4d658da2201a6b1c5391e71355e33886a29aa7198c33f4d2f8cda19fa469c3d11a5d13d63de84f50f7a34a44698d5311ad13d669488d3114e168433682f9016619f427a830e9aab34a40908d55013a125c1f8860313e617fc4df4d558c0625626a9c5a11aa319c46a7c6a30c0f18543034d4780ae02b26a2c21d1fc5350610e90ae8ecf0fe4603849705021d9a441c3e1110534be69784889a6b14bc29c8aac87a300cc01083d09a5f037c0668d2e9a630dbc180838f06cd34be17a8c0887a30f8c1ea83d09a57171c2fd840a9a53167c691c3f90b6d30262588c089a43194c3aa4d1189621222687c39d1a1719dc3534d0989ca13f2652cca515a9341e26785888faf13943eb4cdf87c2122266cc2f9199313a43224cc582ca0cfa661c59f0c0d330631486a2956314f429a8ab09977018441347f980c21fe265cc6671f3932de7988abc996314cc5434cab84ba301a652c52b1571328e0e880e098ff0f9c3d94847908e183263ec6750bd9317629c853b14e931662978ab098ab0cf40e2c1c502260602624cd490cfd294e299853d14a5310633884169817302c20b4c37980e26d479c8a4c985b29047988a3a97e713945f94c17804208a2605c6470d31302625e8636980b13946834bff85f210725fec5a10cd619125fdc1fd0b8d2fd60908d4c81af035c01a4bf38242341a5f8c1210c052fbe0de80e089ff048427f418d824206325f6ca870a62295a5f5c20305a209e25f4c6710d4d2f9e087813097cb14dc29c852b14cd2f860de81ee97bf0d345cb46d385721b4a021c1b300852f6e3468d4e97ab0fcc3bb46f783721bda134c2c304d11af607686bc8f5703fc3d547bb82121eea1aec06706b9289e0da8ca290f703dc6e7486f895a3a1a42bc2cd1cd1212e0858d8e84cb0afc1324481894a12023f3c069144d1d6601c87588f87158c3f346ef80be1bba3d1c1c903011e0e07b8e948e2f070c38b441f81ee107a3a9c0fb0ea51d561b78f728e8f) (ReplayFast.packedGroup 6 0x18364f585331a82274a2ddc21d06260c3408e86410b76144a143ce95050d15be1f38514850f1aac155856f02d60a1a2b7c9490c1a08744c684e90add252631f859f131e2afa306d0af0c190a1e15586ab07c2159c1b9836b04ba0a1c2cf8949043a25744db898c850f269c14389f692930f842b382ab129242bc4ae494986e635944a446ab8556265c10e86aa8efb199c33489d28d570aac7f18ace87c32a141f086ab02ee2a4c3be8aac8d572a141f0817712fa1aac3be89868d572a140bb83e112fa0dcc3558d631d2a27c2355c53917ca0e7433b8c07157605ac12e877d0d0218e431d86ab154d2f9629c8f391e6a085447c4ac39e7233844eb497d86e62a344be89cd180e05ac81a8a8692fb25f46ba90ae950b0f84155817706e62b5454f8a8515331f3c0b58ac9206a2ae2542c17705562b541b98ac9150a301c5ff8ab8950b268c56e8ac909ce29344f982f9083a026456d4a5f86e638c2526ca4d06fa0eac16f894a8d571574355860893d7087479a46ab8ad6185435549cf84ba1854304498f8ade167c81a8ace8adf26542b743e187c20aac4a9898f1d2a1df44c28d4113a9263e1558ad91566263c74a89ec931f13942cf899492a72a64542883b8cce19fa1f0c83b07c214e479a821d1e721df474a895487c320ec15583e10a562afc4c6821d1c4e13dc18943e185563a546db89530a46167c2da83e092a736dc2738e69215e265410e898c90770aac41d8e95131e08744bb87a512a5263e79a8533215e271a41dc3731516260410e883b180e42bc4e8483b82d640d4548460d93ba15be81a89e4855705dc155860d133215bc6b989e705f235244a1456f855605dc3068999148e15bc4a182df18120eaa2b7c60d055605dc569887110da06241a789e715822ab417c830f09d219bc2b7460d855620ec4cd821d215e18344f5483b907605ac30682ab131e0874857830d0c8637824c7c59f131e255c4db898492f72fa422a857a907725ec2b38e710cb220ea4bdc2ab1a5225ec7f149a184323692143c21d05f20a1a4cac2f920d525fe29587d68b770f9c2dd4949843a0a1a41dc12d0a9e143a3c3c52b14c1157e16a8f8c892b167c30444938466174222acf8d09862fa21fac4bb0af50fa644184888623087418642ab82ee18343c382ab134227c4857821512910aae3c38a5f0bfe05dc3068ac3099e0aac1f48311154e17cc1f3853108aa2b121f4cbed0b110aae267847f0abe124c24a808707ce0fd41f4831112fa20ec4e682f905551e1e52f85ff0c1a0dcc5f289cf12fe0fcc3c3899492ff133c1f98499012a1e1c4bf8567025a262c0d68bff82d640d25f2cbe507e61eca5f2c5ff14be2f946a2896697cb31fc1884a5f8bfe05dc52f83ed0c1a2b0e4b789bf215e085448e4a5f9a520fb430689cf938635044b949b785f213a4835484787f2148a421c0dd09c120fe30a856b1aad20a606f82d507112096372872e902b10847054811842a0b7c70247d380b206b22afc47f1e7a157c31f856b1aa118361ce860c82ef17e40bb47cf872238ca3ddc3f11ef916a62b58d4e8b4f07f472a41778bf605da2b7d0af008e0be405985a909f73d043228f3d036a169c1fdc1091d7905de74a834f031237543dd881107f605dc53783ed8a6e341a0bbcdd50312294c273834f09f6148c08f812307e20fb44e28829104a25d45418f411e7a15bc0bb86fb0d66084c85743fb8a720fec79c853913760fc468084f887f7139c29c834f0a463ce41fd83f107da1f4c3e789c312a213ec79e8f41023e15bc0bb86fb1e6a084c359481190222f945618ad917fe3d042b587bc90233a7c29d8c5d14be29a44b68811102a11fc17c866909ce2fe4187830d1e8219140848123042606d42d38ebc8f77375476489b713a22a4452d8aa5107e260442182f9099e11fc249849507ea0fa4155c30f061a084c140884702120aac3dd49b7939e14f43f689b6939f3ce47d085ef139d3b2654c87ed13953af60bb8fdd0d6d3a7e79c89bd20c2277a74cc4e71e793a561b9817d980e05f41ce8d0f19423a26310857a8f171e2c1864bff93da2b5c5f28bff15b125ee494821512f52f9656184e71531297e4e5853b1379294e52f8be514a63a2252fce9914be3a5274cca85153214d452a4e9594ee14b45594e89951614c452d4e878ace04b40ed842503593a068058e7f897612f46ab4e7b811e02441b44daf8d4a130c7ac4d658c860be47344309873a19dc6d7836502a23592183c307061200d2739c5ad041938ce1b483670122194c7194d219a4237d2738c12d0ace0dcc0d68dad03b6007c8044e6993ca27744fb8e398ada3d02719c3911c633e241b48e2b85aa1a9270bc6670cd227526d7c301073a19dc6d783429bf3037c2bd4df587221a9a6f0cf3d13bd0c462b383109bab159c1b98d169b53159c096854d0a2933be7718ed1091e33ba6cfc6670a6a19f26c7c16b06cd352610a830c98130df430647a58cd23e72111c20f061907fe0ff82228c1b19cc18083730c190c462a78de0850f0c4414380950f49301e180839d06cd2aee180839d06c91d9e10a90ae8c1b0d943688dd489eb0a0c18943e387aa121a1f0d0af13ed0f4627a8c072016183423e83d11b520f8455d847d0ecd0f866208ad887a30f84243900b09ea0f5430883e30b8e037420b8c090ca60a2c1e843e1890e))) (q (q (ReplayFast.packedGroup 6 0x3d3622b902c9e770f34252842c9e7300e403c49b98cd2199c4dc4f358112021c6564f2581120ad413e8fbc9d87392418c8ec29e47080c16882469e4312e41ed90bc802b003c00a8fc09e3f0f547af4f1b8c223f92789c2d904993c3633f86390b7136860758da100f53c162b184db106d3bfe79b850c9c57167c71585b89df315646d94799856e1e6236dc0630db53bce103824a9ddb024404682a70f093ba62f082e09dc706e428d8ad29dc312ac65f4ed3893e147c65f4ed181220b440704ec9894a0f342154ebf876a1a6275ec1b920f53a8607b84b11fb200842444e9f8a9e3d4a74ac6111ed139c6075807a886b094c21a4e699972204a6ecc7d518eb0474301431f8ce20c7c7ab8dd91cd219442948c75053939a618f8f571bb2194442c852918ea385a6ecc8130b063764734867110b139a63388dd9102615b44334db7895a07cc6db4d7f80c2202a63ac56718e90c7e6a9831e8d0b159c0968d7e863f0c7c73886850cee1f8433a888710b2385c038806f1d7e398c0b28e48863f39c434288591cd219dc3f086630a423a5417c831e9d2b19d444386771d7e1f82734ce710d0a216470b858310251a1633980d500d6008c00c8e690d0939c63388e7100c2209c036806b0a9a05a408e86031ac21f82738c7af00c2209c42c8019004a39c42fa85fb110e21f411482191d2a08cc1a287e09d2b01c40378de70a3e15346f64e878a3e37b273ec5671f0139c633b87e100de01b400c80250bea17ec443887d04523efa734c1dd02613956038806f1c6739242908e509c63195c327833e90eb0bec3224873984217346264435807a3a4c21a481390e621d403085ff102538ae24a820f04ba0aa2439ce2b1f5621ca715c0610bea204a70bc29d108214ac43a4df78bd2266a211c56b08451da633983490ed108de03382369bc30b1c7f946b980ca1ae26eac0651da536de2e68ff7013d36c6227803f00f13386670817689eb13d41d84dab8ce21a8c16d8be89b5318a47c646258cea18943524da588423b626c7c121203535d602e840a9ae7040480c421b8d4a0b5410d8369022e06026b4c54b0ec533c63108cf09acb07a40704d638aee105a6a8c2cf1cbd353e1cb839501c13406328865302351b4e07386d281af034406b4be58b5a2f9267cc60f055e0ac42e382eb0b5a09e2677c2af05620bac13c428584c60a12671c1bd030d33861b988709023133c4084cd9811e02441b54be58c1e2f9266bcc3b0c6d328e0e7836698ef31dc73e8ce30502381a63fc60f0c6d31de63b827d0506335a63bccc704fe37da62ec0c501a20bd261dc0df1875210e0648842988f036c7e64c3b819a0bd213bc1fd04ed261606580df130930b60e381869817098c1ac476b805e1daa604caab08fe2afa5ffc4870b560f542e34be5803e00cc6954ad3820e04ea561c2ef0561108e2538422955b0b4c13c42678c0a099a54cc2df12812a166298ea104aa393a52fc2d7049110de25f8436949b14846234287850e302c54849f18b9a25324f5c923099e25124edc6791306196a4e9c03b00f11a1e3438c111b56379212cc21504b1260e18189d28d0f1a1c4c149d3860a00d24dbc4b509c1266e16c8248931f019c6d8498b9c9e38441298c52930b138431b4499899e1262343c25704a23082095c5671e6e00d4095850e835b06b40e881868d0b1a1c342814702d1260e71e8dab187525f60ed8ca292ef248c497852d1275259e2b68cee92ab133c4aa495b928a08cc56b495587e214dc78548718aca1a62436c86d0a7614bc4b4486d92ee14d44b3477d82b211ea306c39d013115be67c8e1c89f7077c0bb43e1873e188c35242ab8aee1aa2143c4e71859086e1cf8e2b06c905de143860d02ee0f845608ad313320aac56a834f04363a544f3421b8ace21c443681890cd20be42b7830f061a138c109821b09f5183614382ab02ee183456e877d0a662ada3bec177050e183455b817705560a1c3068ce115b91836306828702ee0f843be83010cb2159c65c856f13ad1df674a877c8adf0be42b78f388efb18340bb828707c2159c3be8cb913ae2b0c17c8529061e047428789831ce125260b58f3c8efb2a9c2998ac28c1b05dc14382ab06e62a640bb828705562ae43068177050e0aac4d186531592220481a8a4d02d6297a306c287055605dc4d18ac906e629344be8ab8850f0a1c17b860d0efa0c444cd477d850e19641f0856718ee25241f085670c1a0a1c18082f70cb21df479c895692930aac306895513391836143865907c2159c63b82870c1a252418082f7061a08744ad49498c1a0aac4aa89a68adf14a42b7850e8efb167c6c9460d8efa159c4c2859f050e0c0417b86590c1a364c4a485290a6614f44c7477d930a0a1c1808d450efa25224c2c2ab0b3e0a1c180895512ba26343378cd9132d255614382f7062115be08e830e861320ec4c242878ade0a1c1848e170cfd1aae2b58f408adf0a1c15583091ad10a1e2b7828712aa14cc4c58d410612276a2b7c28712aa14f429985290d560f842b3856f131f159c1b989691b5204b4743850f130705ac2718f3c8adf14a410e83131c4e04742b7497d9b1e40d24adcf3912b52556355828706e627ac4a48c0702d640d447282191e6925266708f3912a91df6299853912ed1aae355830986e60c22355c2870c1b1df43068f9d1305) (ReplayFast.packedGroup 6 0x41432f87db027a044c011802919f6051480f8031003a198404f8b63163e2ccc01d80bf087e118c03c8b5f0d821bac2b98b67097610445b0848b16b902fe24d865f0cba19842078b5d089e08f46d8409f8c9a192c08d82ef020a197c09e811305d6008c0148cfb028a407c018801d005e1984749809f081e02fa11ec6cb0e8241442ab40bf8936197c32e82dd0c5618041f780bf0d823e047f88db108922db42f08ba2817f197432f86010b92126c3758749047a13ac05f84b90bc22dc42458b6c817f172432486471b220c5409c80bf0c351aee10c892289d717245d58b790daa17845d9423d9faa1bac12984eb047a32f478c83151742356c5c043ef8b922d1c59d8b371b6217843608b351faa094c65e409f827a00f424d810500620074017865f0cc20bac16e827b087e118c03c86c10d861bac7ea84110c5617d4124809f168e2cf459a85cd166d027e04f8b6f16da15cc2458b7709762dc204fc6bb007a018c330825303e6087c04f8ba307f20fbc3ca86b0813f15cc04f8bab1786122c25d8bba9d2704f401e810502260bac011802919f6051480f8031003a00bc5a090890d821bac8458463175a15cc5df84bb0bea2ed4124808b079a3a4c5b9508b8936018c32f865d0cc2103c5d3862b0c022f042e486d5175a12e425f85e1176a2efc5b981b9058a39b2844c13d0062007432f865d0cc23e047f8843f16e6103c30085e1174e11145d6501f81da05945ca41458cba198426b84d90aad044e089813d00e6197c3ed810505de2d9401e8afd062a05140b48b4317be04e47b186c7203e01e407686351779407e09e8031003a197c330843f081e18d45d4844f17792f7e18a80bf016206dc7608b9f064a2dd257ec65d17bd044e09e802300520bc417582ef02262bf407081438c9a192c0a181bd02352bf632e866109ae136452941138a52197c3ed802300521a3c13d8afd0afa166472f84bf0976126c08981511b6e2c7c596803d02d936de01d853b02da2eb428f8b4082db03b40b641138a5201cc32f87db020a00bc0b481450226091c5a58b9516b62e445c98b6b010e03b422983cd08692bf632e866114a610fc32f87db0c9a192c57e811b02a22d6c3a98b2495fb2f840c481970eb22bfc5828753998a14ea09ec65f0fb6007401782f105d604f4040843f0c561d4c2fa84790bc609240b0814f15f9331632f865d198a407c2978ad51b3308644a24cc58cbe1974330852b0a66366257ec65f16b62e3c5cd8b9716722e445b583c90a3e17346db821915692b9e26090bc827b04f431a8af6827b198432f8773198a0bbc17882eb15e2131c83f814515ca008c014802f0c8e19343158afd094604f42fa824906860cfc42b816502b611ec57c8ae3097e14ec28d8afa827b131c83f814515ca0c54082865f0cba18042e4908915e60f2421687331ec612447eb813d0ae62b84573851f15f6065c5f0858f15f142260a2802300521a3c323864d0cba19842f08343067e215c0b284bf15f216645294cc585de007483f81450062197c323864d0cba198421f840f0c022bc4220844d15e62be42f08cc4a0ff19741a68aeea0fb3bdc77a82aea0f710245d34bdb806600845ed507588122c327fac0591fe941c632f8661081141ae5868ba31ee212345d2461985821862831cd9b1baa4186009842aa0b71654836491391be244a82cc0fb10a3014c040483982423122418c8310a5e14e44284831906214cc41c505784c6024c0468091011e027466a8cad08fe05bc3f94f5d811a02447ae50558a8e1d8a827c2bf0d71370e0b78dc29797024404783011edd2f260468091178f2f248278bc704fa2f2a827c27f0502303a826c0d1019e005c1d35049805a006c2064c2f866e0da6048808f06de0da2606c7e720fa289a5e4cbc9181a0a0c617430b806600c418550478ace0ddc68b5045855e03d47ec502b8cbe40aa66cc64d0d221a34048808d19b20ab400b502d82a60cf2814c449175d2cde59b8b3d167603b436a453ba052197c32e853b157224ec10c8aaf8cbe197455c8fe3157d14ee816853b0a723eac2fa8aaea08703ac03c503981da03ac5c350379f920b9a816c53b1ff12cde5a08635166d409e5b1863516b108f60f9825304793fe632e866114a5366654f8219125d14ee0ef8ff91b3214ec0908fab116e17d44634d9983be3fe432f8661204d31e663c8d9913311bc63788932a0570a6c11246418c820c32814c65f0cba19845459027950e3c3432f8661124a086454350238e5a1d0a80fc65f0cc22a4c10c8928a033017c84d8228a02f41fc764500388a2114c5d3500181da36c27f9c02d1fe53ff609088c29ff319743308a8b0242232214ec29d10b13fde02990c89feb197c33090c89fe7197c330801b08213fa62048af09fcf147c28d8bb0892719b42494d21838606f469041718cc20de40b84fe5843a3c3260ccc19089638827eec01f20893f3e10c8f0c9aa3130c6a84ca38392328a7e6c65f07b2184c21242e39ed2095c1714fbf9aae3c247c64fbd8d261a5c1564eff8ace3bfa3e3c4ad0f8d3e9e16a82789f4312cc21d4f9da1c600840404f89843208544ac41ff80a207fa411c6051045106620c80e09ed300f47b44f81807a01e27bfc24d04920cb4103410b821604ea7bbc10b02f13dce101908485c73f241714f6984ae01da7abc51f0a7d)) (q (ReplayFast.packedGroup 6 0x19c7e084d10e3a07c40fc8c8704f6322c1488d5904e20d7c6d640838006003404148b5a0de320a425c151191d1e5677b8c8a8c670f341e484968ae3357464243df8b9a0f2425684308797116c37343c781c233c4849841685d70bac63284491e150bae220844518f509965b18b5d09222c120e8ca35024222d20bdce1f1a7d05160a28d4b091e32620a2c491024f122c64b4113822637bc15c8df082270ad415f8dfc813f027c093814502b605940a88ae315f22b9429d851f0a362bcc57d80710225051604f8aef024f0bbc093814502c62bf20a2c2ef0cba049c1a6814f16720564592806b0a76147c28d8b911732044e0e18112824f0584093813d82c62e5a093c159164a01ac29d814f0c8e193459c833d0a3e146c0e08b911732044e25f8112817f13046fb85e9006642f204fc2ef0cba02fc1a68315027a0a3c0468127013e1a3c323864d05e209ec0ad816502a205142be81d703be07440bd834320e6126c26c8599097e36dc5a18bdf173e2ef408380ed16fe0224827417b8afa191c330832504ca05ec6b1885684cb00f41298b750c6a18ac5b98b79094605b20e8cb23163607440c08b1c83a307d418a8fd70dda1bcc7ff8fc304ca0baa0a2c0bf0cba0bbc0a8816502b60d3418a813d051e049c178827b028a2cbc5918b1b198a07d40e88189032e2c747eb884b0de60d447e182eb964e0c941ef8b2083a31eac5f081af03822c7409f8b270dda3ffc1324145817e1974177815102ca0d3418a813d051e049c01e806305e209ec3a98b7f168602240fa810717be04e43768fff0d6205143d58be103822d4c1328b9e828b0f1c32f8661014610445d483c907962ebc7b88bb6828740a45de40bf8cc2027c09e83bf051e0234093864d05e20bac177827b16f607d459280bf0312065c0ef81d11ede2d2c3a98109172e054c0a18b8d04ca40bc861414396722d2c5bd86470c9a0e9c18a833f1fae01bc83986f319e2126c20b8745173612ec30c8b92817f04f40468127007a0bc417582ef017e054c31981bf172e126c0a181ee817f198404f813d077e0a3c5bd808d024e01cc17882eb05de05a40a2859703de2f840e08b4b017e007c7ec4145964a2ce4039816903ea0224031827b172a407c0a281ef17c206bc0e181c116962e645c684a1057e4054132414580c6163c5cc84a10ae21b040a24571973206e408380890dd61b5c5698573057e0af41608e5517222e345cd84c110ad0efe0d0835c828b197c3308f811b6210fc2048b8e827b049c01e809f05de051409e80ed00f21b0437583bf161605940ad8aff162a14ec66281df0cba0d3418a8151047a2c047eb8b02877f04f4248848d077e051413d8759027a124404f857102b604f4246849116520f8c59545718312062c32f866102ca054411e8b4d16a62cc4204853b0a3e116c5a743bf971e0f8c5c9413d828a027c330827b077e15c4098802100ba2cd431a8487027915c60c4875916690efe1df863516590efe0a2809f04f618d458987590312062c5a8823d837a06020a2c1270cbe1974330843f0c6a18ac30085c9047a2c4c5e0814516e61784134cbad088a41ea0a2c0e5028908f632e865f087e1804315812701da112411e8449089e10fc32f8661091a10245d28f61174508f62e48b19161e1784583814584a63fc47e28cbc824f049c0a284c7047a113c599423d828a049c134828b17b60efc32f866109d603b40318b0d091636c458886c10d961d0438b872d1612022458c823d1ee2128c1608b17161e135436b83c90ae210aa38bc4bd09110efe0a2812704d20a2c5ed8795091a12442438ba4828b049c134828b17b6197c33084eb0cbe09a477d812705d6051458f8717162618b458c84af095a2c5c1df86fc8e2f051458f82ef04d2049c1458bdb04f61d640c48487027a18b438b8b37177612bc5dc4b378952123c5d5413d827a2e9a0a2c1270c6a2ccc0a28b12963f049c59a80e5024e2c7c59ac63516252c7e093826905162f6c2438b1f091e2e9c5be862d175600e403c86c10e92186258fc635176909a65a38127160a00e413480e505de01e4365874104f61d640c4865f0cc20bc4246849116c22d741ea8b3508222d7c02e849f163e13540c5857d17c22d2259ac45b20e10fbe250857f02d909a632f866105ba10fc813844f1669049e0938b6d0536197c33083ef0146436c13443ef824e2db414d83ef00b209a65ae8f7104d10fbe1788fd8824f18ac093435d80aa04c2093cb6d05362d7c2248b37051e2d5c17882eb17020fbc5b083cd0cbe198420481270e4e17d40cb81a104922d2458f8b550076042403c835d0d850fbe02c865f0cc20fba5c0c29b16da02341758b5d09162d8469d8b810976397a5c0c6470d452db614d8b4785ba409a59bc29b05ba03b48134b3588122d72599c43f20e22e9c224906a8f2b197c33084eb80be1042207c05d02610fbe1ea841084d3122c5b0423d9ebe122c5884145888a2eb47b8813d891e2ed2093c65f0cc2007c84d41138cbe1a44178861119f641dc0468efc813f044c0ad809e8227027c09e82ef05e2197c3ed8b5b007a044c011802919f6126c093815d03de2e5c0a1c57d09b205b45ca411381ba027c086810f1696197c3ed8b5b027a008c014802f05d6215c05fcb390c8e193419e8b8d048e2dac12981f304d1027e0a1811302a6) (q (ReplayFast.packedGroup 6 0xbc57f81b9036232746428705022e0b0c12445e99bde327c2f482489e170b2c0178d3a9dfb404487487749d574034749c31504952c1e6e98d6e89a32c742e684d1160e321a6b8c07f087e3d9a5b0cc970b923c82513cb290f8e2f123b0c4bb192d1bee6e98c99160235c45e245eb894a17962448c9686a3386c07042c7804600a403a80e31ba6038425b8c98858717942f5865a817302e4159802f048e02e41618c9f058e0d42161c0b9056600bc84240bd99961b441b640b98566008c014802f00ea322415b82bd191a322c05c8cfb04e502e664482bd19160acc0178279058a327c25e8c97098232541e684c3193a008c5b08c99057a322c15b8c8d0586324405e80b9020a00c400e8029069e0c1c1b1835b190a289c37d848b19261d8464381f30d6600f42f18bc496c30b1464f8075096e2d82738c1b91cdb212c6414e5580c612846e98731201e36c26fec0331e4210e464b845b1c3d37de3028c8a97670b1429085cd176537be25184ad0952326464a8c9701261d426a5cea51a951e560db80651ba637bc6f886c1201e1cb437581390016004c6f08c9f017e325424f874f057e17243ca4df19ba62bfc6d88c9307ae01e421f8449192a178421c4def836e01946e980030012001401e8139190e1bd47f58ef50e6e17243a78c950bd2327c6f0c4a3058e1cc26eacc91036e05446414d9184aa39c25efc5c91e42051236ec03f079212b422185c9085a1cdc365863520863232217c449095a1b740dd81b91922320c5ef85c9085d2f7e22484ad17be10be6e98153193614642bf842e97bf173464483330fdd1b762248dd3095a01a416080890dba1b5c3708f630d821cdc6ea8d910b9a322477a87ef190e0c5401e807b17be320c29090611d79364604482c1095a01a46e986e10e6e1b5c36084491b2137560348dd30dc21cdc36b86c1089217246c8d0530e9d357677b8249191607c4133c2c104cd2db677b8c88837f022413e871c837b375421541af9f861dd209fcdb1192501d66c88c9900ea04fc5b640759b2232646e98075191206bc0df81bd038235746414dd381da2c0a6dbce1f192d04fe6db813e9b97110475b4d5d992232146e982c306323572217cf4b085d36de6c88c99093e01d46448b01037a070c0e08bc5190a327464880ed0a423caa6c8cb031b2207046484d91827e01d46448d9104aa2e026c8c075191206bc78a8d7181d62e025edceb504f12e86360807e963b03ac581489181d63da203ac1bf00e90d4658c8c908327178412440759906070464881c3193a06f464280db00ea09241238d910b920c5464f8fd70de61d146f04075838232440de8c8500ea037406d80d5019e08141018c8b06da0d444be8193112101d658081af01b62f1403a8ea51dee09346438bdb19160c5412b8b51193e02241608c8d190618d464c8ba101da06f46e986b880eb01d409fc1bf190501d62ed8c9f0bc232542568bc5027e01d40e18c9c827f036c12381fb190e323c09f85f3069904fe5e28c8f04ae0f0c6464075992a148464f85c9035e0c5409f86f50e6e35c42188075001e004c35c82c705822c746484d9181b642125edcc8704ae2f6a6b8c521085d35be31a8c989abb021c35c4d59801e322c21885c91ded352e7b48c869a7f3c8c0448c8a9a770c5412345759f821b5c003857498f703b436d4c6581fe323260fc1cb028d2c7658e8c8a97c3147c0b28c9a97bf0b2c77a824d16a2321a5edc62b19192f0e2e482d119160b2c64682d9193e019415990651d551cae395861a978306dc032831917761cc48069011002209025ddc00b001a372a5dcc2d7160a32225dac2b305960b346448c9103f20c645d9c2411f96307a5d5c2a704fa095c4704ba5856a09f41724ba1893a127c64b8f2119290b8e15a827d05c6433c8194b9f8a422cc25cdc1b91906053c2b8c57117892e4e1b18bea971b323c81d8c86970318d46464b7f80d603ec0704b7b862a0ccc7eb8c8296f311242258c990b1a326a59bc519166d0afe04482bf0e612dd624f8b6d893a128c64a8c97193e17647904b61856e0af4646907919152d4e22f90e296a3094c647832b19112d3e1eb8d6e969b06dc5a4cc8f0656320a5a3c62b193d2c9e15982b5056e0aec6458c891ee6327a57ec2b701de130c25e8c9d192e022c24f806916522bf47fd873103722c9a2b8cb2900d232340778257007a01ec3608fd5168e322415b81f315c608e464f8315098612f464e8c971cda06e40da857119052d1e5948c8d01de095c01e807b0d921c8c360872d0c66172459a8c9f098612f464e8c971d92148428c8c83166f054c64d4b35991a095c07782bb1dee0b9413e8c8a966703e470d8bc51652095c01e8b2a9663051c6414b2f9ece03340404afd9d922c9c28f8afc965703b403d4b298892111c57e8bc48e3309f438c4b27829e320a3a6cb05191207ec077874d1ff61d1425680690c66172477b8ea519160b5c7558c91036e320c125832b191d18ce319874e8c3318146b3871b0e561862591cd71010120d616088349643194466f8b1f8976105a58ecf2316330c946474b1797d60d8c7eb8c8488bb11744284b1181123c9a587cd5b19092c261288255190e2f14583cb051e663262582cae316072f14580c161191d2bf664d8167191d2b8e07782c504aa0a4622487c684e33dc464b4067856e) (ReplayFast.packedGroup 6 0x327c2e68bc119220b341698c8d19162c245dc8f1919321c3c39b8e8d07be325c2418c92820b037c2138119191202bc64e8067192a212c64181050162374c58e8c99191a119416782c90282327c64586f30b9a06ba268c427023232244258c830172041416d82d51922322c0db83192105109e0338c951096320c5f08c8e8233046421382cb191a2c744258c8305ae32440db8bc2884f04644258c8301be02bc64e8067192a109c28f8c9b0b1e3d62213c1190596323458e884b19060b5c64881b705a2322c04480b9020a00bc755411986a2321408c8031003a008c014802f15fe091c12485d713b50b1e25d8f58822f008c014807501c6374c07084b5193102be01780af1912045c16b8d3b015e322408b82d71096320c0dc8067192a14841a88c8501720414163900d01120d8e5c98c8a858f00bc1b14117815e322401782c7022e2c7464682cb06c7161c127c5c90491045e648836300ce3254082884b19060b1c75e86f50e6e3fac0578c89037214841a88c85022e019405c802f201a0afc0078c8b08620b442e4824f0cee0cf21b1c067192a04144258c83058e3af437a87371fd602bc64481b90a42019405c8363201a0afc6ac436386a2321408c8aff163a32341658f7f0b92161a163c0af19123c2c6468b1d062a212c64181b9005e092c5e18246815f17a46468067192a0b1c64f85cd09a2212c64181b90a420d4464280b900ea109c04480af1776322c5e083151922323c1db8363074d13460338c951096320c08282c9059a322c64883191e563af2213c5e9191a2c1c21342c78bd232344258c830372019c64a85210172041416782c71b3600c426845e98bd22c0a00ac5cd161200522f4cb1d1096320c0dc8067192a148405c803104aa00542e68c9f084e13460458717192d109e4258c83017206e40338c950a4204146cd401597c60054218435180ce32544258c830172021c2688c8d163a0d4464e84ab1499106e3148c9886a3109c64f85e909a2323420d8c891096320c18c835089a3109c64f841b1912212c64181b1010e019c64a80b9020a008c0148075059e0b1c26880e10206326424f8a4d0d72327418c85e98d423242268c427193e212c64181b1010e019c64a80650172126c25e84c3096e1b8464b8c9d19321cdc1e68521165210aa1a8c4d1163a17a40338c95004600a403a849b093e0d42268cb1d084e327c20d8c891096320c0338c950062037c16d8c91063217ac2f44427883632244258c830362021c0338c950172173425686c5084e323458e84d10c3a2f1418c8efd1921109e36280df00ce325420d8c890b9a212c641807505920b346458c9103f22ed418c8bb30a3e187464e8c9b1ba6109c64c46c580ce325420d8c890b9a212c6418105004600a403a86df0dee038c6e98b1d0b0e038464c8c8d063212d42588c91191e327464b83b70d8a303237bc84b1906106c6448067192a12b40d880b9010e019480e87450b9a186a30ec0670c3a325236fc067192a12b420d8c890b9a212c64181b1010e02e408283150d72161e0338c951096320c0828023005201d40718dd301c2326425a84b1193a1bdc64b441b805e106c36f8b1d0b0e323236fc41b0dbe00bc74985e88df712d421346df80ce3254011802900ea12b424f8c9f19320b646b9441b8df617242ed841b00ce325464f861d895a17a64258c83010e06c408280b90d71106e0338c95193e12b44258c830362021c03280b9006200bc18a8f0b191a2c741238f23203a037c64587450912325c302861c827f12cc64c4067965e2f1420d85c9027e0c544258c83017200c401180291bde322418c8c91191e019c05881b90362327464284bf0772356c42b8c8b191a07e412a823b1faa1b046b840679096320c09f8def1912323c18c8c91165e2f142f4841b0b920c5403280b900620074011802900ea2bfc77e8067191a1d441db8c99074e374c33a83070baa176432d8c9f0232321404386de80cf02e458e85e9083617245978bc504aa2c44645884b190604fc18c8c91062a019c390808707522c3a390cb1d00ce0b9c0068de30e413bf616682d3191a322c58e8255162137be2f0841a965f119c018801d165d17a620d85e91932128c2ec8c9e8bd300c424d90ec88cb212c6418023005201d4232441b8062106c85e44659e12040c648907306323222138c48b04e1106e4258c830172041424d84bf097212cc64e8c97193206e40458dd31b3612cc64c8dd31096320c032849b097e32740dc80b90972325c04586d70d8200c428d8439193611642328c931b622f1209fc13f097e32744258c83093606e42598c991ba6041405c84b9192e022c35c413f80623d9c20d8f630d8e2c045e2813f191217a4646845f19322c746d88ee9192517a601780751dfa0b2c2f4413f96022f1420d8f630d8e1bcc7e1843f017237bc09f8c8d016a3bf209fc45f08b604fc64c472b8e5601ea6f7c2551b221cae00382388837212c6418f2719223d2c06081b11dfa32146468b01022e04645e28def1912095405c803115fe42f42e4841b047e327c395870e9bdf0b5c6f74f4b9096320c08281389e4f212c6418105036e04e277ec84b1906019405c80311e4e0b2c16682c91912324464581b701123bf43988dd321da3262795cfcb0ee93c9e011802900ea42026f7c029004601d4070884b1906)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cd42e281fb0e46421c113419396022f14360872d0c6504fe0a08c95015e0b745808bc500ea3a94643803d04ae12ec3648723166a09240df87d8815f32340578b81193204fc64482cb028317840c9413f9702326464680af00e201d4148813f0946127464f8c97059e024c070413f991a2d1c646813f0282322c15e8b811932374c5808bc500c607e4044873120221dd418a8291015e01c4033807504ce325c04980e1059a13346484267991a04fc0a08c8b057a2e0464c8dd316022f14031826703f30a440a08c8b03f2323c64680af00e204fc03a80c11baa0b341db80e10c560bd40498c9f04f6325c30288348523050464582bd16022f146478b811932374c64680af027e018c24d84bf0972130464e8c97193e099c0a881b91905099e30280890ec905065808bc50282323c1298c87191a0f0c1c54141970232646e98c8d015e01c409f8075191e099c83b8141093612fc25c84c1190e327464b8c9f011632f41628fc30529099e6478b811932374c64680af00e204fc03a8c8b01120af478c90111f860a4413380e1093612fc64e829582a2300464142679916024c3d48267192d0a4664580891ba62c045e28063059e0b3464f8c911baa3782133c5d902eb327c30287ac82832e0464c8c8d015e01c403a90770dde12e46db40af8c6a02bc64a8b01178a01d464c8295192e0504645809120e632243158c9f1c3e0b1414886ef04a6321a0a0cc95027e32641338141191210bc736414184ce097464a813f16022f1464c8295192e417c3978739015e01d403782cb0832050483987f1193e023c16086050902321435e81750fe5099e14a8c97192a2c045e28c99089202bc03a826719120b2c3ec814120e617d44118c9e84cf04fc5808bc520be1cbc7ff81f9057a1af43158c8f193e375413382cd2095133618c8b30885f127c5808bc51ba6018c64783b71922375418c82bf20221dd214ac0af00ea024c8398c89193232545808bc50c56327c162829104a6321c21782ef052a3e1a217c62b193e32645808bc5058a0a441298c870716322c2178c9d093e374c09f8f1f0daa324a1c5c2c91b8d02be64a813f15fe126c1c586930d2e17a430b862b0c6a327c64c84cd1912170c83e85eb0bbe17d42f7861d192e2c84057865a8c3b2c045e284491ba601d482f8ffb0e7e1354245857d192610242b381ee899b09ec24d8b01178a0b141488253190e0a2c645842f03f21332148cb01178a374c148461785de17a22f5cf231f6a0aba2f4cc3b0786323a1c5cc9515fe17a461d8631071517a6318827b027e126c5808bc515fe18ac31a8c9f19321a6414682991916321c0fa842f099b20d464e86050ec10e2e1c58c8e89771124595413f827e35ba10fc1b902a6320a09fc62b193e04fc64485cd192a172410f8d27192e122c7d78c92843f117c22d8bdf192505fe22d8c9316022f147388e5482e7094c0f9803d1656087c38186c8827f35bc2e48ef7191601d43158c9f0582022416587d9027e32545808bc51dea321c01e824903e2126c03180671ba611242178c9d097618c464b83cd0c0a133461d827b20fa35741b883790e2a1c6c7ff817f0d661cec81f8c8502e61202266cb01178a3bd4643803d059609240f887ef1dee018c57f87f105de17a45a88c83191e13347bf8747190917a649088ef0bf63f6a09fc2cb032604fa2f2c2070491161e5a48b9e8ae303f47ce4203893e110487041af992a32240d78c8704062c1464f41af856e01a46e9849b019a019c03a8b05193e12f42618c97193a022c1e68b29035e407436b87311f861b047fd842b173e146418a8c9b0e5613245e241af8372320c5808b37178a06bc764420385ba2bf42b841bf85ba327c2618c9d00d2374c24d81fb0406321c64582b5173606fa0c9cdfd0325134625f8427884e42f2232cdd305ae0b4416c8c911916327c0db80891bc1109e1e983db1b6d0f7e3f7810319320f2e647831506560c94196832319061e54648435184aa2c74807807e8667320c0db88b4840312b464d82bb163a112c1008c8b011209ac6448b090f8d09ae64d844b20761e84648832b1906147c0db906284030aec58e82011dee2c24644420188961f1c5b6414185b2176c3ec411987a60f2a08bc165191d041608b81051915045e3758f23062a0ccc58b8c82820b0b5c3a48711095218140828d67190e045c7524105895218143a48c8d020a045e2e48616820b181416b86eb0e22019c03a87ef049207c4135834f030e2dec64240b980ce00ac00d802d0126325c2528c950bb2117c10040af8646323a033c03100ce3254057849b0bd502be011802900ea02bc64e81050172327c26180e11c36046408280af193a045c0338c9516022ca45e28141035f1cdc365807e8283019c64a8b290172327c0578c9d084e130c0188ec90bc9046605c8c9f023232240578c9d004600a45808d51178a095464640b9835e04140578c9d00460d446428141191a428c64c84271096320c08c8c89022e02e40338c950b9a2f0464880291602397c1dd8b29178a12ec61d886f04a6325c39a8c870e8a0a2c6fb8616835f04140578c9d00460d446428141191a428c64c8067192a0464644811701722c04513414180ce325408c8c89015e3274082802300522c0437e8bc515c63262082c427023232240338c951096320c05c810509a2) (ReplayFast.packedGroup 6 0x32340818c990017002c36b87310d721b048088005002236c403c8241192611242e482e11929002e00481031932212c64180e316022f14044800b191604e43778f6319261b1c6d8401581fe002600a8c950106002425f8e711939002600a8c9516022f1405780091912095404180c1190606dc648807500e2375c64582b7163a02e436086c91faa1c8c78c82e50e32172413d8c871f5a42f2060c0c11932005464a80af0012322415b8b01178a09540338075028e0c5405c86c11faa08fc2e484268173030464c8015192a2c045e280af0012322412a8b1d01a201fc649843f2121020e0608c990172005464a80af0012322415b8b01178a095458e8105192600fc22786db0106022c5b041058172005464a80af0012322415b8b01178a095458e806307a60414398808b192e045c2e48083024f10fc7b04117802a32540458c9709720b82082c015192a04147b38105002a325425c8c97011610e42e48116820b2c045e280af0012322421f835081a300fc2278b2a818318a40688015192a049c0608c97193e005464a84b300ea01c4068813f020a375c64586050012322405c80af056e2c045e2825510363c6209fc0c1192e022c08b8015192a0344093c5c91f41045e05c80af0012322415b8b01178a095458e80630ae9041664881bb193a02646be40d1802a087a060c01501a2325205cc0c101723262060c0c1193a02bc0048c89056e2c745808bc504aa212c1998c91002a325403884a3093a327c64b80931b7d02e600a8c950172327c2548c9701a3117c7b040b981823274057800919120adc58e8b01178a095442583331922005464a8071017236fa060c0af0012322415b8b1d16022f1412a884b0666324400a8c9500e201d425084af094e326464f8c9705b63fb200ac0d10182212c00a40d196022f1405780091912095415b80d11932041458e86af0896045c64d41058b9a041200ac0d119320054082c629193d005608285c916022f1405780091912320c0688c99056e095458e80750f8e12b400a8061162214846458c9d096a375c04c4105815e002464482b716022f1412a8b1d00c6041464f85cd095a218c2ba41058836034620a80af0012322415b8b01178a095458e807515c606bc224849f193e0344645809105aa03840368c83024e1d6c0824127836e04fc64840d1801232245808bc5015e09545718c9f082a06bc0688c9105b6049c09f8c8306a6023c64281b50d42327209fc2db00ce01d457f81b1190a023c070862703321a640cd8180824f00246448089093e2c045e28449015e0adc12a8b1d020b018c08240d180123224044849f16022f1422480af056e095458e806301a2041636b8ba081a306dc7364009815e2c745808bc5020a0acc16c82d1193e322c09f8c990946034464a844903f2321c3a680090b92186a004cb01178a02bc58e810505660b6464f82d1191604fc64c80d1192a11240fc8c8705ba00242518089191e09ac3448c7f0c010346004813f1932041406f8ee90bc2324c69381268013041416c8c9f015e04fc64c82d11916022416b8c910566034458e8b01178a10fc0fc8c8702ae00240bf8c94801310fc2518b1d16022f1400485c90f4205040fd806f16022f140338037007e00d464983ff045100260c9800882af02bc08282b305a2322c09f8c99011205fc64a81bf02ad05fe2f0817f09a232720abcc9316022f140578c8f163a041416c82d119160b5c21f81f9190e04fc64c8415079211ec0ab87a1065a1a920abcb01178a018c2e4874f02ae3fec2328c82827f04141688c8b05b2327c0578b1d16022f1409f843f03f2321c647845f08ea11ac64a8c9b19261b74100421f88be32520fcc03d04ae01ec0bac6c90e462e9209fc13f200e325209fc13f02ea120c64b4175820a0b4464582d9193e04fc25680af02ea186464341bf96022f1412b8c8702eb07ec6c2413f96022f146498445027e04141688c8b015e0b740ba87a11756321a0bacb01178a324c222803f027e041416c8c9f095a0b44645808905ae324415980af02ea095c6438c8f02ca08020bacb1d16022f140a0cb4d0db504fe08282d9193e12b41688c8b01120b5c64882b3015e2c745808bc50b92090c0a08c970906324c01f83c9088a04fc3834141993e322c04482dd16022f1430283cd027e24842228c931b0a321c153827d11dd04fe2e484ad163a2c045e2806304ae321c6478d851926111436e842d19363fec0ab8731036e320a082c06f015e2c745808bc500c601d457f813f19323fb464b808b0282325408284a5079a095c3148c87191e327c752903b105a0cac191832d057617242eb8c911906196c0db87311ff610b43f3843f0896111464e8c9b19262de43448da6828304fc64c806f00ea12cc070802d0bc242ca082c13f193201bc03a8105193a12d476880e1191618a40ba4105827e32640578b01178a041422586291936327c10f82bb079a12940458b1d16022f14031806700ea1cc47fd81410fce161c218414185762c745808bc500c6278c36085c91a950416252808b027e32640578b1d16022f143148c9f0576041435a86db0b9200f47528c86820b2c045e281bb192204145d0413f815e2c045e28141192a127c09f85c90bb6327c15d81930012095c643874d0c35002658e8b01178a12ec01b8009007e00f43a78c93190e)) (q (ReplayFast.packedGroup 6 0x166225dc7f90bfe200a25cc257185512be02e87d2827f0dbc1c88e7b027d12a633386690fa9129e035862e894729ec75d896e825f0b4c097449b9bf61a2470344938ace14521adcbeb0da20d6c158404f809e0202240c6051d39023e0478bee837b0314040400fa0c6003c0de4465810a022c659443186e20d9212fc5470ac61452082c25f020a329c2488da2885f14bc29c8932885b014411441bf8d4e06fc2cc4231869219cc11844278d2a0e7455d89cf0d49106e02b82288833137c31b436d82420c4a033c06706d90ffe048886087bf146c08543cb88921e621c5c39106c70dbc1b24357843a404a1a9cccf1c7e09fc71b43518d4a354435342b581120ad4398433586f20dc445782fb1192233c46d84e9211a15ac3de8bfd11b10cce08185ec865f15b47cc432d84320c32195c16f057d0c8e07c90948637168424942eb83820112172c08d054d0b8e34b84b31f510b86018802102610b3e00c802300d60b3a168c67b06990b3e0988168858b3de420742c386fe0eb215fc37f20410af623b8636825f194c326865917b5045608a8c1e825304a40978034837f04040df424181b609020d9c1b30da5033e03580ce852b127c6e5429385263e3a148c0fb16450a260728f3884e30bbc78d426b8a323b8211fc611047d02960ca80a484cf021479a424f81ee1c9a10dc39f0435091e3088cee8487183c6954241872a20a211fc375158508f61b787ce84770c0c6e84239844a08a40fe8fbc846f03cc393423588ae3fba113c0f31a3d042e0d8810a843f01641ea840c801b0034175844b088e110c631400d801a087c228844d18d5087e780845318bd00360068f02840b21e476b42038ac615242cc420185ae09320fcc64306ad07ce308817083e3187c3ff41e18cbe08d20dfc4b7000906ee3308d38801b003478b401186ea00420dbc09d051106d62d78278835f0ac415383711f4d06662cb906c827f0e4409f8df4832708640bfc6410b71055e7e788fe8283176c789413f878a3544352411798c61234630410584be3652081c0a91ecd038e76280e307e22472071c3f91d89034607980aa819f03e43bc4045808a1a9a05ac72f0d8610ac05a80788183117c7f740b9838207bc06583a6816f031406781ee815f043c0c040a5821e08f2041c4bd195101fe10c831280eb073c04c405f8cce1994554805f0bde2a9a02fcfcf00bd019e686836480bf199c49840158ca2196419e401185de0f12006c2eb089e31b2005cd631ac9002629787d6800f03dc052400585b6399a001c003001203fc5938c8c800700240018b751c35000e00580031912001458c800916022f147db8c8704ae3192002c00500fe1b2439186c10e5a212c64181b1190a002c0018c89002a3234003832f066a003464a8011190e0d8c00480e3174900460048e1b0196031c062806715fe07ec0578c93049e080a006c0091c36212c64181b9193a06c46428aff09a21c1416140078012001403f86c10e22212c64181b1190a002c0018c89002a323407180cb16022f140338075001a322c0038b8c801b39ac0f08d5a800f07d417140058016000c64480071096320c00480e316022f140318fe1000a00f435c8c87062a020a003c089010e322c5c98c848007002c64783b916022f1403a8007190e07cc00480e30196002c00680030d823f5411c83150e22005464682e3191608ec4258c830022356c11b81b11909001e006800901c60054646805f075240dc001c00d0012038c5808bc500ee01fc001800680bf0054646800d0016212c641800916022f1400880070372327470d807f0d823f5402f8c9515c61a8464f405f8012386c00680cd018e0314033805f04e2324a02fc05f07a600d40f8823b0b920b8203fc0091096320c70d81b9193a038c5808bc51b6201fc6498b2908a632543948c9a800f0054646800d1096320c00480e3019a2c045e280630dae1cc47f0898f0d824044003807f047610fc21085c908763252008c84b190600240718b01178a022404380b71916321418d870c801b00245808bc504aa3192005c84b1906002407180cd16022f140318c91036e003464681031932004464483191d82002c6434011801a32340088c9116022f147da8c87007a00241ef884b1906040c64c81b701c6018c8028f23040a322c2ef82bf201e37c2006c01116022f14006825704aa030464381fb1911003600480e316022f144258c83192206dc0068f15191100360088b01178a003401e8c87010707ec00480cb048d00364258c83192206dc5808bc500c600240718fe1002232444258c830012032c0448003001a322c0418c8703fa030405c86c11faa03444168c8881a30c6411c40c18012032c5808bc504aa091c64440b98012038c58080771789020e008884b190632445808bc504ae020c64483190f11020e69f80119922004464480830116325c0448c8b0012033457f8ef7191e175c33c832319be196a041c84b190606dc00480e301962c045e280630dae1cc43608ffb0182020c05c8c8d1926034412b8c87195e3a9464a85c90405030670d80088173212c64181b716022f14031800901c61b5c36080cd018e03140338aff010632346478323065a02bc6438b331dd23252057c1fb169d020e58083cb1789004618a884b190632440db800901c603345808bc500c63c547608255190e) (ReplayFast.packedGroup 6 0x3ec420646d392a23ee44e14359804a055c00481f30da605bc17783750c220d62369c7ed113d055e0ab84a28d8b0e4c06c45af8cc239f2251ca01004a16bc4b782fb14f6098c251837d013229e4426847f14d516be004861106ea0bbc0f98a6b117a05bc1acc35904ba09c485a82ac83f311fc274816f0ac100962d78025001207e42baca6f14ee299c2b6908d150507e641585bb03f2047433b85748b7735a432881f88b5f0094030c06114f9129e8098a0480c328143ee8922804b009403043bf83e605da0fcc1d703f1036604c8600804b009406c8fab077e32e436983ac877f1fb42d740d9804a002406c8fab077e02641ce86c4877f158c0eb866119ea25c440f85bb0ca207e61f0800a804b0094030ca291f9e242a012c025094e01840ab9013043a0efa030c4a7004a077c0308fab02ae404c10e896b03f225c2030c89b115a018480944a7804a00242538fab0db63f3c48f81f912351b6e501809b0759129e0f98fcf1125009601281df094d009645e8a0105f629843338a6b03f213a453c80250c891b4e04d8a628da3175c15346c983d20382362c9b90cfd036606c867e8a1f170c28741bf837e1a8a35ec16f1e791ae60e786b59bf20e9a277c0cb1ea1109e33b8426835b159c28784ef03591ace48e8d4512411abe1dd83508d2b1a54357848d09163392357cecb092233a2011c02318e6122c2488bd28d2b33ac76f848f1d991a2e1c9904d0c3519062bc86a6881b159c287851509de13b4671840c8c6736bc35344af87ce124a254c671037e355a206c4af08190cce306833e82070c2c08142f38caa196419942ed83da1862155c2f305da076430c82ab01c10ffe1c884a91be90cae3528653071500260048a570326245a004c00907fe0cac3c38a7086570cac29584bb832624621ffc00907fe1f5c25d43ff94e229842728a7b1c7229aa00cc01907fd023e00c808e827f006409f41bf803206fa1a8c01906a104a600c812880170064005462f80323fb2002c01900090f1e00c83c68c4f00647df461d80323bfa30dc0191a9d186600c8cf08c2f00644be412b803204aa306c01913050c1e00c83068c0f00643bc45eb8032375a2f4c01910ad177e00c8cfa8baf00644d641e38032078a2e8c0191f0d038600c80e0806b006401a45c380323cda2d7c9bd0c1a29ca254ce890d49002600484a91af213942738a5c801312a400481df116e139418fc7690be60c7c44f44a98012077c3ae87690c0626fa012c5a114f500260ef8009004a12a453345758c062712254c06b1a1100260ef84a91072002445b44f5882613ea254c1df09510db610e836c897734a45324285842a0a12055c7931b9e02aa254ca7d14c21d7460244a794e232e453043bf92da32e44b4432b87f21ecc53a431f917e0c662ce8d6c853f167433682330f9a20fc2e8429d93820cac45f41f982de1ef404c856b06fa07e42ae413584f23e9c16986a4822f0dfc6aa40d98cce298206ac47f0c0d031e30a8cc280db101c40b851280d7296c1fc8a7c80c3087445e40259ffa296a011c117179d006601180190696008c00c829f026a15ac18f80610d163e8c5f483910aaa1f943b7901a8033009414f8813003232e43cb40279db2393c2e68eee804b1ebc00cc019197600646bf829f1cd1006614f8319004a0a7c409802301b2035406380270032358414e88590fc20774035852900da129c2858fd90af612244b3886680d7008c0ee806b0efe15345f88840853b008c6b084a90cfa008c6b088130a5214cc6ec84a6804b006401283bf0bf608a414e8574877f0a7c18cc31f0046036406a83b91b750a7601183bb0c5618c41e086470d4901be1288aea80db385c14e406b804601bc036806b150a36241dd8318859f104c804429f83d6008a0b8cfd50d823642038c61302e1008e1678023077e214a011c02300e20d24167829f1a2a12ec7d5887d0fba1fd225dc7af1f561e9a1dfc2cf004601c41a4883b110d0a7e2fd829e85a30de415442cf8bea0a7e030878f059e086440c85ef004601c41a4829e859f008c038834900c20a7c2f788191fc6208214fc06119763eac40e4071859e018414f88270fa2018400c8025101635dc011868900c21e3c038806f00da17e42f98819103a08641198de71d0e357a058c0b100f10b3e8508022853f0b44011c4bb00de01b42ef8023095219fa011c0230b5e170c420854d094e047414f86030fc10a7e08e8d1520361fd2011c4bb0b5e008c167806b00da047440981690a52160c2b5831f053d0b3e08e8551094d008e27985af0b8617a40118fd1102601b42eb40238976170c2d785e909e610fc036806b004621640b482cf077e06240ef8e1718a633b427a87588bd314a468188590aa2353440945df9f220ce22ebc1df059d16be2d7806d00de0ce41be83ad097516be2d780610fa201b40358c7502d116be03085c319761f443348fb0863316bc038806f1d860c6428f8e4e8b5f01b42d78d810a3e3b1a2e1cf530aaa170c0308769102604d4405856d101915262a48e0a8b5f01c4037806d0b5d170e7a986710cba03540638019004a17e42a981350ad601146ab862b0c4e07bc11483d919c20dcc15845af9d8636322c3cc3d1c7631122bac06f00d61a1a25dc7f9097617d440045498b9a38522a3c4db0c6d12ee7d584ba89a3158c41b44cd8ac6))) (q (q (ReplayFast.packedGroup 6 0x2aa242ac52f0c8219dc362800b10a719fc333866510a9183620384010a0219dc32f860d0b7e196a06ec0dd074a3d64685484b8cee0e746878ca1042e3a2240ec0551039106e558841a9083281c29e89fa907f139443a48378bce200460a47f18fe234c477b883690730d140084837838a0ce241ac1c30bad20c629781eb105b0754176c78d053e15ea13ac24104e907660ec82ec90530c5c2f182a6904f1a5c158482381f22142410c46f0aad207e1418cfe903b1f1c87880cb04f110be2178278903718a4006481987e23dea409c08d085231dc77645c38cb608342e1480da1a23ef23b2c7650011202e7b6857b05ea034c1e344b7896e12d435448039132027447848018bce30941288c3e8ff3250c65c89348f73098c75d87b90c111fde75a81348c4b0e5431247f5994a2a7a19fc395072e0cfc65547f38fe6277433589f48fe719b43378abc8fd702744c647e798b22a5a3f2cabf15b214ac55247e1863e251449d852b125d1f66119816f1b691f565458aa30842296a035c7af00d51f4e44687810fee1f2c82b886a845b3cfc11686a48fa30f5c09b420b8cce199455a40af86ca082c6d687d1015d0d961b58365015d1f4606d827306c91f3e541847f14dd0d961b281c706d50b8e171843a8f8f411415447af87e60fc454f47ad9062211443b852b10b91ea630785c689030fc454943bd89020ef23d3c5c50c0105ee3a6894e828b05140bd8d3c8f332c7c80547978c1e16b42e3478f8eb61e3a25cc4b918411d265ec87488f2b30942218c228f1f3b647738c52897339242248e4c885312e42148c1b04aa381a25cce43097237b23c4cc1b1c5a11247114787881200323bfc409040901de15b80768ef3382c2248e0e8c0b0e541e344818902095430244819cee120475147758eea30a42238c248eeb112c2298e608edf1dbc61542e79856398c2248e6e80ef03ac12a82e71f9201da3b7ce5d088a398a2d3c28b0b4d1d967b3800c8ec326044aa899c800700ec01c8002868314a4228844b0d9e095c70c4205840a0d0473a8c508eb71d6c628844718991d6e2258e828ea3148476e474f9afa39646ab474d88fe25023a4c7491d9d0d061a0844118951d2662984451db118fe1fb85b70c7e13e2382c59d1a4514be297867f0bde1bda297c7ed0e921c140ef86830cfe199c31e852f1f76271a382c7490a96158c624811d0e091d263f6867f0d061bdc2fa8f2c8e0b14541f387048e8b1c6c44b473b8122023415747398c221faa39ac23315891cbe3298fa7025e1a92395c67b0bf6294a302cc4f18ae1814618472981da01e2391c3170bc60ac2390c47f092d1c6e10c90ae8e1f1fbc78986368d171fbc1268f131309159e2b38d1689a30954387426f84de33da1cdc4db09a1085e1cd821688cb0e443454331810e1192097c35f025d045619881148437036c10d471981e63f32179c65105e51c5e30881ba8e2b196c1eb85051ae90bae17586a68e23075c07047058cfe18e433386690b6e275a29cc5390e0a272a29cc5390a66271a297c8a10a5e228a268c57909a11c3e15b8da08397195432b864f023607340e586a68e1b19a433289ee8e0f14e454447058a5e275235cc3750c221ae413847039a6a32c237ec5790d511bde33286670cd22762379c6b905511bbe07982ac8dc3048400146df878a07542e846dd8d8a19dc320800a8db70de40f046d395ce3904351433b8cee0d1419d46c58746188c650442f81961c9a18fc42f063d0ece1d986988d77210c7cd46b9a1ba0ab2359c0cd01ba07ba320c677074a1902095c3fd0255128e1d2833e802b00542f2441b9b2e29d21bbc6610cb50cfe26b84dd01c10cb60b28153067d0c7e492853312510c6616981b485ff0aa420d82ac85ef073c070429f8f1a130c3ff422386020e3c62a8d30840707a4002415785f2088a004c00902ae3e94101429d9eb237d2101c157001208c41014217860207340e480bd0685080e1018217032623cc6a088e0842f080c514896f20622472101c157001217cc101861106e206ec10b829d1446289418c89b0853b0dc430885f3075a0df47c68be912f618543158ca31c560bdc53f86d314d9085e5358a7114f61f14530420382ae0024118829d06ee080c10b829f0dba0bfc5118a2506330c6451542ff853a0ddc10b86dd06fe0bfc6aa831e842f27e44d488ff12be085c16f83ab06fa3ca404c8a02840700240ab823104050c7e6c1897285ff1acc470420382ae0024101856b0be60ddc14e82ff0dba077c35d831e85ff23fc4af87fd14050a7e3de86b901310a76004815706ee08c40f985f309461b1436e82ff053a0cb448d429d82de0a7414f86da8dbb1f7447944a3894626a215fc57b00890a7614e8a2a853f05bc15f829f09d2288a36dc90b057e23ca369c59d061a086448c866b1991080e6ab862904051b1645687dd11251aee35d891b1b0629b235dc2ff061a1f3410c84e91231128e4fd89fd14060c662748318863f22dc45c84e9063d0dde0048157145228041618231137d055e0ab835994fa2a0c35d8fe282af00940ab83910d8a02643f68fab1381055e01286c502ae1fb44dd415782ae1b14012415782ae128c1ac837702de1b4c810837d013234bc6a089708da70d5c4a8437782ae0d6425186d306ee350444d4377801200941bb84a302ae0d643698669025a) (ReplayFast.packedGroup 6 0x133400185990aca04e406881d7020a04841f888c281a303440114139804616642b284cd02722a44467812101a104e626680230b32159430a80d103d6075c0e881050242139c36d847f1e7a0ec41d6860b0366125a082c1e9108a1862068c20f0625008e01180030012000c2ec84cd0812003407c808103ae006c30c40238bf213345f285ef1336000c2cc85650d2e1a4c30a862b0046034411b82c5204a21f41588105125e226440186e0820b1e242148801042a1dd422386d104a234b2068c615099a166434986970aca000c31580230b8e35ec2d586e7001a020e39281610d29008e4618a5b14de048401185c71506166c7e34023918608dc3e482b112e9000e08280d10b32008c0418565046e08a401286970d2613342be862b0bf60ac43b985ff023211cc2078673183a38a47128e2f000612940b641058b321594011823703d608a434b8693099a18ac01285fb05621dcc2ff840f0ce6331c68d8e071006074416f86d081a3166401180830aca08dc11480250d2e1a4c26680d1020a00942be85fb0ee617fc08c8473081e19cc2118c1511263882082c5990aca008c11b82290d2e1a4c08240d1887e15f428c85450e861cb42558ec901a2041631582b081a317ec2ff8673064e3832011c1e903ae16642b28229004a1a5c34984cd0afa17ec01185ff08f60cfc0b0862b056219cc7058e131c12384428c8886804707a401284c100461cec2ef80e105aa1bba011cf71098207a40f5843f01a21c4c2ff846709d6080c07082d50d2a056c0a280230d2a1c240a8834d10ee041418a83990d82041c0c186eb0e1604e2275c01b00521e04422813102420512114c62b0b32159434b8693099a17ec31c82250bea13ac37781fd04520144573847a9127000c0b64887888609ac39987010a890bde25a82f685a3184416842e78eea0b9a35cc38f068a088a339cdc9129608544d143478ce60d1c35c8f92897712ec530888714c617e47d58a66910f17bc00447898f12306422984471829220e6078e010896381a43ec0f90b4521e6107901285d3041c1744877800601e243ac8a5013a255a437ce0f18a2393476b8eeb04a627c2433c93b0a622512430c5fb0c1e1cc42e38f450bc618da398cf331e9e18da240c06901161294398426f856e0944692424591be244c10a8964847708ec122826e87970f2c240868290b32b344f28233128109de0ef817704ed040e0818f6690af3f746c245d98bb2396242ac5f900110d861b08dcc89571bac3968521095641842b948538382070c5f440a981521b4a411cc391d1e1114745462d8682208c2218c3c8c4f18b431348419eda26da0d1c0cb034520e667f8e2305063ac241ac4471885208e4008e00903b08047898f8c900f339c5e6844519c91fe66018dc5089237023f8cce7179a112467547e79afa39643514305860a3e0a3e6ce49095639421dec09301221ec41de888c8e5f25dc3974745918606dc4ba443b9f4210ec72c8cd68e5f248c4978819127506de16f81b68b5b175c15842218c2616b411085c68ddf1bbc379470d8c1e197c1e0466595022af43dd8aa2866701440aa833283f707ec332470782d60dc460346db91b6048455246799546048446c42238fe219e411146d19302048444e40158ce6197400a8338890f220c24346b986020e3c816467b8bae0ab22dcc21d0b7119a629b8f7a8c3b19dc30e4207860619dc10381f08ccf208c0b4466593363bd431b426d83ce09b230ec39d100d0b9604882e4825704ac30e463d8e0e1f9a31dc4bf09821aa218fcfcf063d036606c8bae8c7300cc60b45b783ba0c22060c225018116d60e281688b531d1445444198242225a206c15700490c26012820f1e19082e105867e804b14bc41d802501ba2adc33f86390819097e40e8cee804b10642d4852f073a0c0406080dd0cf60f2c1f383f3004a312408e825f061219a4665816b19723f3c33f863b12723cf449843099fca3f3c1ce8301061219fc665863b0cce017c4a489388b533f3c33f863b0cce24e448088950d7a24c220cc52f1e1a3f3c1e583f90b6a19fc496840d8c7619dc02f847f0b523d021e5c67f0c7216da19fc7250e4e11ea19dc6070da10826104872e83b309540ec400b83ae002a18cc379081909b617786b883e30e4c19d41d9893e0f2a06cc445175103060ee81f1047e03043c6829f0d8a20d2060c1f104e208fc13680c11f4e007c0f38fd8818319ec06e80d904e23c8c11f826d195603dc06081d90eda32ac33d8601067e1b6435441d981320c6463e40d98eda07643b682ef0c2232ac20c84d909b6186c06c426d872209b469085d70c4212dc65541f18c7a19940f88fcf1fca3eac47646658c7a3f3c33246699f9e3f944748cb911c919967f287ed11b918f606e81eb0cd207c43fc867f0c7a19946a4899e8cd3037436d86690fda23e2334c0dd0cfe19a47c4901313551b6e1c880990e1a19fa257c4e90f99120629484ae88372be45c4825716c90c2e1c78838848f0fcc240417d8616220a06ec5ef0a5e210420d860f01ba07cc36d8be510a6171c32a86570b563d741bc817d048e028c0cf81ab213200d2429c1f317ca0de40be8719048d202e7b6801881bb210420d852f1062183c42986c50cee037440584170c2d21060ef841b90aa1a0c29785fb1096106c33f863b0cce199442088c70d7a)) (q (ReplayFast.packedGroup 6 0x116c7b041a99c9a3084360848d0512392c21f8f61097106860d886eb214e1b5c7eb8ddf05660e1c18a834f074e39120c8ce53057638f2052c04f014a393c24885971c99029616280a50a3e39240278491091e393472580f189b63d82052c04f01e21ccc0528e49091e0ff2078cf63021606546d940a59da609ac72685911ca1013e0278189014a064421f80f1199a11dc31a8c211c7a09dc3ac40f1809e03c4052404f814a013c0d082e11a2106860dd8ccd009e06840e280a503763334078c05510f603c45b581a8838b04341ae41bb838a06ec72341a19c9602940c8843f05aa35ac23a845f08ee393c7248c210a3e0684149822883430714723848f034233320e2c19108d6029209dc4c301c102960528e471c9a06440a48d6b0276127c0e2413b814a391c0ae8e4f032204ec28f81c588b6392209dc0a51c8e017402781c51c9204ec0d88db3032a2f9a0e2c0a51c8e116c0c8413b82ba393c7268191087e000400986c102b21ca461040138e5a1bac2158013027502960e280a51b6507160e28e5102ba393c72681491ad60f7c7b186c72002056461041c582b20b54027819102ba0f9c7278e4d08f6071425f8f530f5a0b841cc8e40846b0b541c04229a1e233320e2c1a1045106460ae804f1c9e3d4c529414b8c0218d4193404f823a13cc11a8e4d070a393c1c783fb1c92052c6b581c5009e30841c183d3084604b445d840f0a7e1d0c38086eb0d8e042c1448190881f146c207442387f639241c183d3046a39341c28e4f071e15fc207c0a71ca1013e1c782d5009d071616a844d08a6391c610805d0101052e1c28e4f046a39340e28453029630820e2c3851c9e08d4726838f07f639247b58e510afe04b47b08e4b1ca229a40e28ef887f70e1472782351c9a111c1c783cf09750e3e1c28e4f046a39341fd8e47081e392423d833f071d103e24583fd9ee2392a1c7c38507f6391c21f8e4f046a393427983fd1c92119c61090010d8e1c041c7853e87fb0fec1c28235082a1df21fdc43f070a393c11a8e4d09e60b5428283fd08e6116c6108e490782333434290f087830f041e7c51f05890f0614486c70e020a8429f8e4b0afe3d7c72843998386038431281ee871f15fc7ba8e50870b14241c1ce47046a393416a812d070343c41144235846a391c8348e4b05aa04b48788367891e333211ac46b04690ae68118542846b0b5411a8e490a12393c285805d16d6210c0d189b70c5e394472585191d721e0c66682a101023082150c44b05250a5e225851f0527405c144427784f609fc1418e3504ee3792021c3a9184203b40438b6b052e3afc1e08e451c7a010c15c8e3518f61a1c2e28292852f016416a90b71bca109415082971c7a1a1c7928e3486ab054c6b54343891a0f54725433f8a3e052c6b543398922391a193c5c50d0d0c362488e4c85b3123466642d5820239340798ccd04da040472680cd092232a472342c5829235aa136c48d1c9508a62488ccc8447122c72542098c52394a0fbc7a31b6506ee2478e4a820b19c46ab90f70d4903467d6876b09e100662f580190d4902ce2978a5113ee0dfc50f4047820a293c0688a1d008e236405981bb154619e40c6816b03ee180c4fa41f79f22336a0e8c1d1016506ee0688a1d01660dc456681f70ac606ec0f08abd15be2b6c274859f132a109c4fa41f795ae2b3456f847f196d02ce4a689a5020a40c45274047959a034450e8373157a13a40238c071a1e05ac2b5855c808f0824566837d157a13a40688a1d06e6011c1b3816b1e7a2b7a023c209020a293c4fa838506fa1fcc5668abd09d203440c4888510c6194c353856b05f202cc187855b079e0c342ae81f7008e0fea068c105149e034416189f481a3034413d8105149e221443181d115ae0eb41d8837d07020e0c685856b0b0a133c26584d315021c742fd87dd15b5078e809820f07563a5c16e825d05a1034606889a483a32b7c0e8861106e206ec551820906fa078c353865306ce05ac74c8acc83c72af430881d106e206ec55184e515be15ac7a08acc83a307444448a1d0c4618845668adf157a078c27486bd11b10746104837d020a293c0e88a1d06fe32844fa4209820a0eb452741d18c220dc40dd8aa303a2136431b809f10e223646b1867717e227d20e8c88903a2177c0fec3a10df907463088371037618dc26d8664820b041430882ef03aa079c0e88637111218620e8c1eb15ae25342638adf1b062b6c2fd8a81157a14c42c44105934a04144fa8767129904160ee81d1134a041450e80d185f603420e8c105143a06ce17d834504da004412e837d06a905165f586c504120a7c3c68135045a0d0c0e681fd0bae08fa082c345071e077411140d19a922532011cef10ea2362a002c7870011000e002862b0006041406885990aca008c01290b50d2635ec0a24005836616642b28023004a133402d815b029207a40148711000a0b6419c852e8367000c08280d10b3215940118025216a12f40a2815b0d29000e2cc85650046009400184cd03a104162cc80030aca008c01284cd03a2000c2cc85650046009419181b281a3000c2cc8565099a034440481210ee10346011852f0c42080c6854023800616642b284cd0046083c0828323045217e4068875d1fc6296409088c0845306cc0e8c5c5081106ce2ec881a827322ac09089d0820b) (ReplayFast.packedGroup 6 0x13602e8e4b0082025a024c0411c8e000402e8e4b0966042a020c00107a63d9c7d78001097e1ef2009c001026201547a28e4700ba392c0008461062e0d9a000c001029e30840098e49089601047274013809e347401d804d0092004c02e8e4b1c920f34034808b16d60a4c76480b5199a1cdc0cb86cb1b6601f44e9810901d61ac471e821107b2379402b841e809b0134000814f097101367268001009a03b40b6404d80ba392c0098e491d921cdc3658001009e34744e9816c8093004c0008e4900ba392c0278d1d009239340a78c21097200ec076810c8093004c000805d1c9639240278d1d05aa053c61081531c9e0a842258ccd1d92093c3998e470e0213dc2a190dd0049004e72480411c9e146472880130db23932009c01300ba392c2458e47091a08dc666404182a60002009c00102a6392472785191ca2004c0208ccc8027013c7248e4f0a32394428b851d002630842258d1d0076017472583cd00d2022c0cb8db302121b6472680ed00f21b0439686ad1e76169417e864480871c642084013829e00060278d1d1ad6041c02e8e4b1c92129416a80011c9a010c723848f199a004c610875f01d2394407280490a3e0292024c0491d6e1ccc39b8f630d9602c45694013809e3474083805d1c9612940268725044e058c0c48db31c9e06c4221851f0dd2004c37140439ad600047268e4905aa010c6668063184211b40728e51037201c407385e31c7903962c889b680e3018c61081631c9e147c0278d1d020e017472584a5011601c2031c05d1c96018c14b8e4e80c703940278d1d020e017472584a501160b542348597136e018c72881b900e301c46cd40439ad600047268b6b21d6093a000c04f1a3a041c02e8e4b1c920f34034808b05aa12342458ccd1c8e016411b8425044e06240d38db30362010c07680ef184238f40b1828f0536393c71a8de50a3e00040fa90be808706c40278d1d020e392402e8e4b00861bb47f586f9090205e415985591ca2070c2eb84c31ca60aec1608e3d051e38d2021c1b1098e013c68e810700ba392c72484a500d2022c56985730a3e394472781c302c6308425c803b00f2010c0d086c081e321ec7f78fd90f0621c2052c4751c9d01c631a862903210156723805500bb0174052805d1c9a03c402e835500ba04440388e47021e308480086c10dd615cc728858f058d04460278d1d020e0d52087c16300b903c672484631ec103a62b985210dea1cdc75b407180e2049c666407180ba11bc02c82d51fb210941ea840b00e2087a02ecf71021e3334078804d05aa3f642428e511c9e392428c80f1009e34740888db30212062402e8e470906393407481ba81e31214728810f199a393c23e8b6b184203c40a480eb1c9a38f47b890ef1c92112c0ca81a7034a0e320cac519009e347412780251c8e13dc15c826a82db053c6104111822212147284111821e33340cb810f199a11f40888e4d0e4a052661080ed01e104460878ccd032e3a82087c11108fa043c72880418db20102088c11107b63d0c0888131061a391a098c2d508b904460888e47024f120c02041119c92393c0a78d6b0a3e013c68e8443022212440938041197e12b4104412789ee1ccc38085850a7d04467718f6504d5043e61080e501e3393c725804f1a3a308401d80f107de3932078c04f1a3a308401d82d5096203c4270843f00f21b0439684831c9e391c1358f711c9103c62588c211952393c0278d1d0076391c22880790d821cb413580f11c91043680b807881d3111c0938e488083393419c8e4d04da3dc40868e4d01d2013c68e8041091a392c1ea8f5f1c9a392424f8e4f088e39442bf816d09aa308439e84ab029e35aa086ce4d0672043416a847110a104367268c210922391c08682890d821234725810f1c92044478f8e50822312ac1aa410f88b23d82086ce4d0972049c13640a5896211d40cc406385aa3fbc4db8e3280bb09ac41286e880ab088c726404f80aa0174723810d00c63924259810f1ece018c724805d014a015402783dd1a660b82087c4db009d043611a8e4c8217122c726406380ba391c0528e4f00aa013c2be844300c613cc2b1850d022205246b5851f1eae1d0c37584ab021607dc728406380c6393420a804f029235ac08685910f99043602a80a51c9e01747238443009e15f428f8eb70e663d8c380810b0a8a36cc012810f00b5018e02e80631c8d01760ca8e4d035239240528e4f1e8a308422580a5032a39347a28c2100aa093c66681a91c92017472782890d821b1c3758701038a13cc098810d021e35ac6d9851f021507160528e4f009e15f47ab82c4832b06a472481c503a60294727844700ba0154027857d02b230840ca8ccd0512104436387010b8a00941e7854483a7015416a81d2838b015416a81c503a70f54725872705b107162798e49038a30840528e4f088e06541e08ccc838b39240528e4f088e0cfc0ddc473097506a60d48f4d1c9906a60ca8ccd091a0ff20cac2d500aa43c2052c0a5032a39340318e470a12018c723805505aa1c9c6ba8343199906562cb804e814b15440274063846a01565b5804f00c6333416a8055059d018e0ac80a51c8e0624027819503a607946d982c50362018c2c885971ca2393c1ef86ed0df23ddc2ac84831c95018e61080e500c6021472681a90342127c24e8e491c96)))) (q (q (q (ReplayFast.packedGroup 6 0x66e338822c817719c40c3822d010a02ec1638be91b56071c15d83a6810b061c338808701160224042822d1b7902160c38085017719740ce819f01761a62042c67101160214044822d19a9061e045808501120a8c0cd8187034233541988be91b5630b40178278834339fc0c382a30cba06d4133867117d206841f441b5830e066c82e8d56830f066c1518087010a02240c381c9039e0cc4656905d1f19061e0cd82a307ea19c432e8331030e37343a3802f0cb615ec042808b0112335406f84c3097e06d415c88628337344c0e982a303360cc215dc08501120d2466942b98d7e092466842a38cba18441ec42a185420a8c2a9823885470a841518c2711150a8e033887e85430a8415182b390d2021c045856109d2216a151c2a30472153c4198555101e1eec42442a38472153c043808b17f23cc441742a190be213c27480870116158214dc39705de184430242998a121022128c78905ce09441298429106a20da14bd04105610a4e24e84d4851f1ec402c87e285170d3434a42898d261f1c349842f19dd09de1248ea50f2d09be192878e84db2c9434c413b838604ea135c47b0ec9029e05385f71c8106b610c81ac84730d2c7a940518562014411c425b8416016211dc375078a0a2c1b142358ede1e54228844b1cad089e1138f1d1e1e11146404227844e3c1c2258c66844f110c2288c70812f197474a861105de025a10fc07d0c6d082e10087ef0789075e10c81d6837717a41a8412b8f9e28146e18a6e812b025429781df004a019c77d86dc812b0254095872b0e0504ae18f80958a5e025408e8c48812b04ac113878b041e025410f83cb004904ae29e8533097617ec299853d097606ec04ac0950a521984012817709262f2c202812b04760f2c1054095812a08a60dd8024812b089c04a883b07961e2c49a81ad842a261a04ac2270a52124c1f38379035a025441d83cb156e1c84553422783760372111c67706e2301c1ce8abb1a1e072440586a4843f367400442098c32038435282cd0c6d07f668c8c5083ef1a1c102817883eb094460941e58ce20afa082c62b1f1a0b3408241e18e9e08120ebc3f30b79074e24283d083a31b3c2c341c58b3a16e204bc593012d06ee107878a8363214c0f741a98c960bca0d3c5ff10a9039608080e4834b1bdc3f941a1838e0d820ccc0911025065e2398722815f195c057419588e620a20c8c62910821a8a0bcc0090bf205c60b8820f0f16248a0b8c92301ba00220b6c03d02e209ba0afc95b13d9055e5f8804c8293055c06e41458b423f1a098c3a50bbd049e3bc8c10824b043c09285ff1429049608785f51f56284a087c10f142a0494341410f8bf2043a092c10f024a17e450a412593fe14d4503411184320b7c12d410f93fe28441f98d87120504363f588c882171644175410980ce1802078ca8308422afa074c3170d2901a661b8f5e80cf01a42fd83230bf2183c03386970aca16542c9858b000618dc2d381eb0d461aa4329867703820d346ee836b06ca16d2033c1eb00cd039e50289751eb6248a033c0670c5218d42c884df09b201a42fd83230bde17e407381fd0d520e747d9839f069a14bc1de80e081cf01a403386290b22165c2fd83230b8a17bc2fc820f1f421a8c33b834d0a5e1d2425340678bf201a4073865f0c1e019c31b85fb0646171431182a30826176407480f1069a056c320867703d2024c0b28515078e12ec404882b17e61dc2078c0690b8a1a52074c60f1af5039e034860f00ce18dc2fd83230b8a3eb437381e903ae024c30c87910ff640c43db409390360594102406780d218ac68b8299063a1a9432985a70532311c18e876b03be019c1bd40698bf201a2038c5a10b9d01a607381eb03ae07a42f7860f00d215ac2c780930bf635f407486a51942193c297870f069a21840e8878f0002013c038892281d3039c30781e903ae01a42b580930c6e0b742bb81eb06fa17a406e83ab1009024e30c80dd111a21ac846885c80d3039c0ef80dd00d21a9c35184170406000c00d802d011a024c2a8854b081613aa034c1eb01ba039c0eb81e903be17bc307864f0cee171c2fd870f1f5e0d341f3887d00d218ac30c86870f6101a61a680010bde0744307865f0c6e1aa402785491bb637741298cf51132158c03440e783d6075c0f481df0bde183c26d84d90b2203740e880e71982193c33b85c71f4218d4314834d049e21f435485eb04020a9c3438001129e200c3a686be81cf344424180b58b56171a058c7f10ff2062c5ee40a582be081202bc89900ae20da04bc5950b16000c31b407d8b26162c0014079808e24ec210892280e3094c2a44069924624bc3ad84fe80c73e2446e821d11f101763398b5a80b308cc00040579192108446140558c7a1f92027c87318ad0136027804d1525013e02785ff12a5013e4a98a550be62f5454a404d8bf2254a024c37503c2079c0ea86190d5232ac2fd84b520b5010e177861106ea0e4c14f878d0cee1b140e181450cf501062f9881c807711442298dff1e8e3812009c24d0cea1bfa000c0491c8e000402084571c9a0174725848d199a08dc1e980590026308421f804f1a3a00ec07680790d861b940c482271b66042409284f300850126020800100ba392c245845f1c9901060268e4d000201247b380210082391c02e8e4b05aa2dac24780f11999) (ReplayFast.packedGroup 6 0x141c31981150772199a008c06701b6183c2d78653002208f41c58273005e07540c04011800e005c43e806701b6197c33b80130ca60f8c20185ef0bf21e9c06e8faf0c1e16bc20380ad080209d43e98e73006a01a434b850700221884315869d1e22079c047811a802319dc06d80470022015c31b88431082060c3548d01020a0544000812b006e34da008ce9107760042034c60f0b5e001c2fc84030bde1e9c06e806710fa036c32f867700263ebc10080690e1a1a1c31b83b310821aa2034c5ef0bf2011c315869d01ce015c41b80f108422aac0888a0a802f183c2d780070bf216fc20185ef0f4e037432f850b0f7e10043e980670a0a09d406d811d0f4e04a410380131a0a0832003c0070c42005c0f38464807313b41f240378a62057a00bc0670c66183c03380db17f6001c31080170bde193c33186710bf61ea472c867f01ce0c8c3148092802f0e2c329829c800f183c03380db17f6001c1c8832a800f019c06d85ef04ee1ffc3078bfb0b5e17e401b81a500d217ec3d4820f0e623eb421c80170c6e001c0368c5b0cfe1aa43ff8047094e04142108263014a10841d4803918be31a45e84039884201dc01c803f19e501de210820b00ee0d4c4ce40a59d4e33742478eac80db019c4204017802e0e5c03686a8802f01a43d486350bde17ec7d684390ffe005c2e8806d18b61312036c0670c1e01a43d4863505ba1ffc00b85f90bf617bc7d6843900da19442d78731034a1a7c33f80a501be144a052c11d021e0294006410f80be07947cf8a0480db036c35286a3072e3db41dd83c6806f00dc034c64f0d4601a435283970ffe005c03380db0c1e16bc7b683c705ee0edc0558694806f1ffc01b80210bf2183c2d7806701b617bc13b8bfb075217ec3d488170872083c39881a518b601b41dd863710821a8c32885110a521a0402384a7020a1084131820b021e2b640fc88d084c7283c5678859132e098c71b410591923024082420b884215b46378eb300ee3992100c941129e24ec3e2894480db183c40b86a50ca201b406fc5110d2e059400840db81b6037c1ca8623071107b629b863e83cb227445788db050a2262042c0850869072604286b68363021438e418f831e2e5a06bc0d7049105be8098124803315dc00c414580ce088a09fc0bb008d049e2f78046812f17bc023893b157e049c0338aab0bf6025c25d41279b062ae2088c85d02de302c024898c820b062455585c912760e4c1cb8391040227740c187d91415025e55984cf157e0eb42c2837d0ad61f7c0a2403b84422ab2002c5b3000a08942f989a10076025c0028c5d0c4e311c61d805f0ce204140888631041203ec09341118c4e19c43188689041203ec3c4410580be10fc3a7403b800a26846a1803a80e70b7c2108e00807717cc04b800500be16cc5218993043a089449f811105be01cc6fd8689093600ec441409790a608e4002809703da163c0e440978ce217cc00285b3044a08e4176881d069604fc0b183370d5e1a1c4738d4111e901d63448204800b0a5c03a88530ce2358c308805f087e16cc32e80970aa633d41b885f30ac61ce43a780050bbe014204bc09700ea0a5c308805f0ce21da42f981050c6e188c105879b0015025e04b807580be06c403a81e50417086410541e597aa24fa0d8c1e503621e6c6c1886483cb0d2413341b180be10fc2f9874f12f60a5c33885b303ca033414d82670d120a8c0f981b08547058400241e580be10fc2f9874f052e16cc2ef81e50d12099a0f2c6110af636ac21f865d0472079467a837100a2003442b85ac80a30c5c02842a18c52355a14bc05f04ff10fc31480e51aad099e7a982670c523e346ab81cf0df5099e7408e9f00be10fc2d984090be61d3c074820484170fcc7138d43159506d6344800080bf017c0da80090bfe074e564819312810726620846517d101d603a87bc838f0ec452241b58bf6215453741a185f61ee20cec04712820d3402c89e480bf017c33f419b84fe0a0c6f9418f8a762c920c3c297085905f610c8adc802319dc1e28c2f055619dc008856b0d5230bc31086de8293011c42c815f0ada02ea008c6770ce205240c388fd002224bc5f881dd113100463388149030e19dc47e867504160044478866302fa000442c8d41129613a482388990aba05bc0b5823d1211061e33a86770ce2082c00081490022198c0be81870466257410a819b031e08947098f590d3618ec2a4419b8626077409c418f8ce2052433b867504160044331817d000221642749047115615740b5816f047a26ba0a4c6750cee0044331867102fa32e41e286750cee082c00886630ce205f40c38149000208cc2db80ff13ce063c06e90ef1f5a17ec2b38439212a26f443a85c5100d063e33b86630a7219f20a4c6770cc619d4338801102fa32e447b86750cee0044331867102fa16dc65c81491285061e33886770cea011c2db8187197227a20c3c6750ce2011c3d28d9f14e617ec568417d841605f449b89890ece27620bec67f0177277402c893a811737d41ff836f194502260338568810b0214043c0950d0502160c78085056617cc045808910c621343bd408585660a840ef818702ee061c32e8671010a39fc05d808717d236ac116819b02fa12220cdc3a50bae099a043c0bb010a061c338865d010e02240cd819d069236e20cec17d1ebd)) (q (ReplayFast.packedGroup 6 0x19c00b8ca10c2a00ec335803514ee2b642108070806b17bc2fc80dd008e004400b803b0cd60514685856b194218542fd8035140a2a0c17d85a10b06191428b85ce806b17e406e803b099e00d201dc049012e28f201ac0170022328431582e50c5219dc2fd85ef0fce17e406e804700ce10842988f171dae155c30681670125009e2988d06802f0df402485f901ba17ec00b83ad1459005e01a85bf00220e7433b85fb0bde184c01380170872019c32f803b009e1424282871503221fdc19081950f1d013e34b8035004e00440248067009e02dc203860d0a1d013e2f785f901ba00d42df80110cee17ec3098027002e10e4024806700560c0c306819100ee013c0ca826f0419013e77b828d04a21acc067403b880e184c32f8d1705121f1c2818eb4806b0044362839d0cee17bc309802704421ea413b86550cae0cb428685110d2e097a013c0110bde17e406e80470bf6019c3098be50e5e294c2ab8a5f0cee0e741d287e7009e00ec01a831700ae0a9c3d58026809f00441d2839d0cee17bc5f28a5f0bf6019c2fc855714a603743978135032a00d621487ab131500462fc8049069a184c03385ef0bf61a2c008887d002203742fd85f90bde019c000815f006a013c1bc85670e5d013e2fd806701ba17e42f780110002057c01a89eb00923ebc35d80791dad00d600080470466052c4e284cf03f900462f785f901ba011c2fd804900ce16cc13d82210f52092c2d5834d000201a418b80350d7601b40088d270a920814027817310dd00462fd85ef0442092c3d485ab0bf201241a68069062e019c01a86bb002201b631586e703ed00462fc85ef01ba01243d4834d0bf601a418b864f0cae197c0548010806b17ec03483170bde17e406e80470442092c02487a90b560d34147864f0cae197c1bc80a11a2e028c243819f035600d40e586190d4610dc0084069809217e411085fb00ce184c02b80690c6a2ffc1454069854e0ac41b88637034609e202bc62b035d01263b680490722184c3b682ef00920e5c02b863703ce186202bc76d00d2019c32f8e950c2616bc02480db00ae3f4c11f824f007501a60ee865f01123a5202bc2ef101a09c2029c21d02fd00e64868069145e015c51885fb0072014a034c2191fc628ca02bc5f300a7021c51a40398bf2288201bc2f90b4210740d084e7141d00a61a6813e804717e401c86770026197c01180290b821dac7d68136805319dc036802300ce1b1400985fb14a617bc01480370c1e023a01bc02b1eaa09240f88c5d033100a62fd8029003606f2014c0290bf60c5c036867700ae08b4033801314a6183c03980fd01f600dc2e08c7701ba1d8407340378c1e00a401186770026197c32d80d10b8d00a62fd80230cee004c32f80530879008e2fd86770cbe196432b802310c207fc0348621018a00a2011c0670cee195c036860f011601cc06680370c56008a01bc5fb0cee019c2f787e7014a171405681790cbe19640098a5300ae1b142f28a85064232840438036815b19dc40d874906421a92052c60f00da195c33b808b011f01cc06680288117004c00d802d1eaa090a039c6c50cee03841e3829f187501b61d281c31a1501a684a88510f51015e033884a8073019c00985fb0aad00de40d80e68053032406580130bf6019c2fc8a530aae17bc5f280dd049209cc397802921ae2dfc63b898d130220644ba402994a6155c0dd8428802f100405a40138bf600dc2fc8013000e183c03385ef0876234c014803900ae064431b81fb002e01a4191800c80d33d5404990d702ce0ccc14540578c1e17bc003843b11a600a401c80370bf2004c03380dd0b8e1e5c02b81910aea18dc4cd809321ae05540b38e310515015e32a883d0a1a144434b80af0fa604a2014c00711a6183c2f7843b0bf200dc0098067080e10043d380dd008e00a402b806d21ae432c21280690c6e3db4789801704de1a9a036c5ef0c1e10ec20387a701ba0f9c469806700da1c7c2ba8047011601dc0478a4915660854039408f811e204451e408f884214c441c40779276251403c89eb0a623c5a036c0dd008e0f9c034822f1dee01b40458c7700ee219a045c98d1472267203bcc77178e1d5c22582df19ba39e41408e0080db05e4516897505be0962034c0dd07ce01a40bc8a2d12ea0b7c10a87cf1c0501a6034898d127628f410a82df110501a6210883714722512014c0470f4e00ac0488029011a031441587b10f96217406b85a30842179c5e340578026197c2df85010cb617e403385ef0f4e03740238401080e001c307843b006e1834183834d1de608b400080bb0402005c11986870842257486b8e9b0336339a01bc013000e019c3158c3b188e008e2bd86a2802f12ec41d85748027001c469860f0cea193c2fd843b0cee19c41a6852f0ca2019c00986750ce2011c33b869b1e2615d405d80010842052476d40138c1e17ec21d834d0a5e011c0338861002217143d0876b107a02ec0008d4702920a2c4218841028e008c2e68eda8023011c0088e0d1daa3b9462780790b9a095c00087ef1d3900460238c090f9e05ec2108e0b189a094c12b80010fde3a6a003c0070806101c30785af00ce197c2f785f90b7e1e9c06e80110ca2196404580db04ea1f4c2e1882d0499004600b80070b7e100c30780670cbe004432d80130d2e3afc31940138d32) (ReplayFast.packedGroup 6 0x18dc32f866100ba17d42ed800900b624d449287b51271017632e805d00ff021c49d405d804a197432f860100ca003c34686370d22016c77b80bf05520174237807f15d22d8c5b38b5916ae2d7c5ae90390372128415a8ffb052901fe32f81ac80bb009420d400f804a1a3431b868f0cba1984294859900ba294c21f85f50fc202bc03f8b5b16ce2d6402d81b90a361c3c77b8325017e044c5b184a101de003c5af407f8a520174330868f0b3219740128a530fc217d432f80a50d1a18dc31c8ae71fce14ec03f406f804a027a02ec02500de017404fd03901de2bb2037c68f0a521664012868d0c6e197c32e866116822efc0378b2d0a7614645298bad0bea130485e87530c722d8a037c14d172901760378453013e017439f900f20023e044e980ab02b6054458d40ab8cbe19845c7901916b5027e5a28151173101be572815115dd01762bf84a10cbe198426a843f08a611347f4405b80b60174574825516a9017612b806e80b700945768b5904a62da2025c1010c0d00f601e8af100962ba201fd0af11f90096315805b0cbe19743008025007e016c32f86490c8e19743308635013e089402e85ed01562ba4339886d15f2059457740ab8cbe089402d865d01f6416418b808100423d9c1328c3b018219ca02ec05b0cbe027c31a82cb0bc202ac07d829105ea03041a2805c8157197c012805b0012198457b8af308823fa2012c63500b600fc004865f0cba198404f82250156031420482650ce600940c486cd1b3e06b201fc65f04f60894056403d807e00f45ae40ad815a016c00486350196178c18b8b0d162611340b18b14819709ec0568635018a016c32f865d0c561804324864715c22ba433980cb0bda0b2c060903c81972bdc02d8f611fea2bd42458af0818b016c004865f0cc202ac589844f20e902ae02d865f0cba18ac300866101562d8c06285e11fea2dcc5d3825301c5031602d80090cbe198413440ab81ea016c004865d0cc21124227845301561e745d780c50a8102ae02d865d0cc21a347fa8ba9015603160ef8556815b09ec05680c5010e0172062c2c91d2102b602d865f0cc21024056805b0177197c32e866100d7021c03540ad96ba0a045be40a58e061fd202dc05b015a0b3416580a5016b191c326906680b70f0c042805b15dd02160a7846708f2056459c8b91172e147c0c7405b83ba0eec1e1843f0d1e197c32686910cc21a340428b5b205608943ed823b00b62c2c13d818504da1d640c58b4a810b07ac1dd83c3087e1a3c323864d0d221974330868d015e2e5c410846308ea05740a98b8f17222e541368b39067a0f2424f80ed020e021436a80010b921fba057c65f0cba19843f08cc504321c0c55c40ad813e3e2a02ec65f0cba089402e40a5813e19741a6865f044a2d6c049c0870ce5023e07f81ee80c3172412d400990aa021c00481dd00c2023c35c80098126019c0044093812625d451680a502f208543a240a580c205dc049c0110011023e1ac89c50022023a030c061012600444ba409384f6024c4e280090bde004c0238a8300f200dc52d409384f6008c004408f85f225d46a48170809b0134049843f17da2a1c04789cd1256021c54f8079008217cc54d87e70466108404bc1b51cc5024e0438a9f0bfe0022047c04d010e2a7c2f983490bfe01e43f38a9b034e2a1c2108bed099e160476b856b0541022e043808b154a069c2f98bd51541022e04781930116225c17d836d031a241c38388ee811f023c09085a8811f180c189821911f5022e20c830e8113004401140798ce219dc2978675008e022403882871ada19c433b852f00760224143807913e613f40ef81388113019c01d40798076019c33886771aa6274454f871b125d00ee6a9803a80e316742d08adc80d32afc36d8d4c807701c401d86710cee274449780110ece260201dc0710ce219d402386770cc601a400885fb00761cbc03c8767131901e603c876712c501e61198f5b12ea269c210806d8b42174a01dc9dd135e27dc2d0803a80d301c433b8671002205dc034895d11fa0854036406980e200440bb80710ce202243388675008e01a414385fb00f22fc4464408997e2234203ccbf5119e0cbc46140718ce201c454f86711572139456a8ac90ada2b247a08adc80e301c438d8671125e19c433a80778e0a011a038c6710cea011c2ce86771a462742036c139062501a604a867114a617ec33887e103261fd202bc0390a5628f2017c39106d2079c0ee81eb1a4201a4329838b0eaa09040c080e1005e12dc02b827280d30e441b4836f1bea1a9410d813a80b317e42ff800900b2039411c85f31afa0d2c7d281630efd01662f980590bf217fc5f483b90472058c6ab862903c2002202ccbe904720ed46ab865d0bf211bc20485071f09015e30c8caa809f05e40338945009e0fb4497404f8022004a01dc66b107d00462fc803b028a00442f787a100920d3429780470002013c033815f033a1f14014404f929e01644fb403b810e019c2fc85fb007604945028027141500ee43c8010806b176431b4017994204c431b40118bf617e42f7804900ce0374008801706f2159c5f2872f14a6155c33b86c5028a1f9c0c88249006a10a43158ca106fa00ec51681e3140900ee32f800d0f1e16fc7bc83210fa100d63098197062e33e200bc5fb002217bc2fc80dd008e))) (q (q (ReplayFast.packedGroup 6 0x2360e8808d015a304c1418bce815b02441418bd708862f42048cc150886306a046c08d08a2111440f8e22811b15bc2258e19050633ca015c1d1005602440468fdf033202a47768bc9089611440cd8cf2805b1da4055867110a6027c0068577014e02142ec802d1f1a0e7c36440a580ee17e41124077814a355c36c8076814b18a403bc0ad014a02bc31c80a700ee355a057c5f10bfa1d3a056c0ad014a154c00685c5034e10fc42b400d801a11ec00440ad8aa602ae0b08f52814b029417880a50ce2154c31a88530bf217cc2ff8d630bbe41243f380090036020400640a58ce20b9405582a7014a07a400c8553037d00662bc80188157154c05586930d2e0aa4172859510a603cc0568577013d02b607085eb0abd02ae2a9806d05ca19c425485790aee175c05680ab034d02b61b8821a815708dc3b482e50ce210fc2548577010a0c5c36c800c815308d421488370c5a0d0422181f4814b1a4c413409f8006355a04dc09b1476064c487409b8bf2021c51e400f801e3e1204ac00f01510216007810280f7003c182406f801e1792036c00f082501960078ea880bf003c1ec405d801e3ae2020c00f07ad00de0078f48806b003c32d4031801e1a62012c01f004216c2002c0370bf201740128005148100960128005800a00da012c037004a00d401881df00be10fc020803100da24f41df8031008204b401b854f0632283408b8990808300dc01885f90082077c560404180be019401b85f9151a24f421f831504fe102402085f307e2133c39a8e5a80cb009401a8036804b00943b48036804b0194036805f006e0094298823110322a32036c5f9006d019601b85f9158100de043803680bb07740184037806e074a02dc00f09e900de008800f0062183c67081270062016c52290471522265c0118079006e279202dc023141e265c4f2837f1aaa2502018c03100ce08a402d8ac9127a1da401a85f3158a08cc336805f004a10840368ac6807b003c67a4031806200f42fc805b119a01744f085f9127a17cc56283ad06fa3e3430a831b158d01762fc8231127a2a3409083132036085403282231321016e002803c806300c44588a3f00b600e40908d4d146d016e018803d0bf2290411889110e3626ca01ec031007a021c522403d80b6021c0188011007a265a02dc08715920eb41be809900be2f54023403d9532071a018c031010e016a018c005007a0d1c02e80652036048401840658bf2283202dc05b007a01940d98a0e80cb016c185803c80b700f435c8a0f132e3d6c4a04037806e2b3a01ec05b007a0c2420689e0807b016c01e81d280c3026c023405b906200f4024899713ca1d9c4a0403d8472154c2fc803d00b601745538bf5119901767d285f91519016e7d2834b00b627242f98a8f038a25e41ba8061124d016e01e85ff001208e429483f709fe19a4462403d9f4a232c0ab89de806b17e44f040318bf22332012c5f9154d003e0078031004a00f4004805b001e00d45ca805d1722110c7a28b8e80bb003c01a8571172900d6004805b088e11345c88035171d0096012868d0579016e0078161027a003a018c031007b05840074035801e197c3308ff6806318a40078163172a2e5c01a8031172100d6007811908ce2e3c22680088063003c5ca8447010a0022007c6470062003c31486a4801f003c01a803109b612d40e7857a8063003c012868d0c6e130c01a80310c8e3d642c7862308f63fcc0054031806a009432f86910cba1a3401885f508be18dc01e909f1dee2ba41548092807b0094346803508be18dc00786a1016a003c0e18031006a117c25f80250c8e1a3483f8cd903ce0822018c03508be00d4012845b08c617d434686370062003c25f865f0cba198403b80bf1e4200b431c805b00ba1f840129039006a10fc01e805b00f61b2c3a0868d0c6e15f4037806505262e9a032c035087e197c32e806509162dcc5b184d102da09ec3f6867280df2cfc5b88bf704062e7202ecba9177a122c5db4031801e009434681cd00ba18dc03b80bf0062051c35080b480bb117c01ac095006a0024037845100b9025604f8035001201bc0078591004a1a3404a409f9ff200d204ac6370232400a037c0350012197c32e866120e22bc404a87ae806b01bc57c800f0cc2197401a8af3001241c45788441013e2bda037c00f00de02ec01a80c3175100d600780250d1a0ca42c6803480df002432f865d0cc2017434187ae80bb002432f866108120174007865d00de027e2c6855680bb0364228844b1745003e3238cc100ba003c012809f087e029481c80ab16822d145a184a108c611bc59e8b3b20021b04365872d0e820a5426a856d00bd02ae0a9800f02a22e5a052c05d001e029204fc05d001e009434686370bb2027c052cae502a62be204fc0090286054c5a08449167901be5d18ba708922bc2032c025170e122c5c2405d80ba083c0328087155d0196012868d0c6e197c02e863900ee089413d909f0cba19840328bbf15f62e2c5d88b7704aa076404385cb014a348c497406580ca06e4290806e80ef1304152406f804a2eb45c18af316de01bc25082b704aa06c202ec0250d1a18dc32f86910cba017403b805b0bb63bdc05f82a901262d9c2908b5e80ef1974330809f014a021c03b892e814b197c32e80871295027e012868d0c3e18da02ec0250d1a) (ReplayFast.packedGroup 6 0x1ecc056801880170014005800708fe00b405d807900621a8c2b5855a8063002c002800708fe019c0638018805b00140058067003200b430a800708fe330a016c5630016019c00c8005005a1844003859f00623c142b58f4109c6190c2748d93011100c60058067003200241f9802d0c220014003847f03be00c4351856b1e8213a40608496806300240058067003219d45ea8046805b002c003800b006201240164031800a11fc00580310cea04240058675008e19dc328806709b63c1482a87c3090a0894387809308b6056c2a48de88063002c352803102120c742a340318016019c2fa801900120fcc0498e26805b002c01680030d4900b600586770cea011c08484db1e0a0e6c2a385770e1e0d3406285de80370eb401c400386fa18440e0800300360dc401e802d006e1c5c03e858b00f21a8a016c2dd0092023c1df801100320eac059803912fe026a00dc003038201246ee86770036019c6b18019000e177c00fcd830151006e02481c100060b741be808f03e6001402483af016600e40088057108e0062001c01f0036070402486110062000c036810b0b2e056c328876300f1000e00d83250062004430880030b2e056c26d84d9003218a4300800703521d8c01640038c6e1a840b28002806300c4024801f002200640e08611016e07bc35980b9020203cc00b80070c2a00cc107817e8067021c153403186f21fa40ed81df0382012a00fc39d003d00b603587b2803f01241a6801b8022184402481c100ca00c400c801b03de03cc07c8007000a3f8c10782a706b61a1c01687c500fd006e0f980190c2201240e0805f00ca01b40188033003e006c01d83a30c6e001c1e380f31fc6083c0d740338032184402481c100be0194036803100760e8c31b80070c3e18842eb8fe3041e0a9c0d7835b019e04bc0198095065a1044135406d874e188c31b40658062012430883710fd2019427786b30122083c00380111fc60062032c0310382076c1bc87e90c220e7c0f9803b078d017e0e08049006204040f783790fd2012e30881f300be00ec15682d3078d00c6018804b0c2218dc16d80f903821884350833b0992000a025c03101f2136c26c804b212a0a9c16887248063019c00c81c10092184403680cb0062136c26c84df006e03942cb804b0b2a0024314813305ae01943a483e70e4e0a9c1078e27000d01961718f4d16a617742ea81a90a1a0b84042806502d100c630881c100da032c033863705b61884350807d0306175c0018031016a154400485d9040a0a6405840cb8c220dc401e8037043d01260f580cb05de012430880cd0c6e187c30040cd8196012442087bd0c01032e00380cb0c220bbc2a38cab09ae13743b681d50c360e22065c1e70c220bbc30a804900320dd40ee86f3010f097424a402d810e00b200cc087003100fe043803e80e3021c0384029810e00a2027c087009d015e0438056818b021c14740c3810e057a060c0870219011e0438046817f021c3ea40bb810e0a1a05ac087066902ce0438a48815f021c4e840ab810e2512054c0870f61029e043899c814b021c4f64099810e2422044c087131901a6043891480b7021c47e4055810e24ba003c08700c2016c52880550092001a02ac08700aa022456c8069154902260338061810e253c0be80612026287a030c08700b600bc528405b810e015402d8061073a0264023807b134e008c00c87fd129d01ee33b839d1a16085c04c830119960044115807b03010186043805511b627dc0308bf11549018604389f705f2022455f866f010e2afc00284e9002200641d6826100c1022604389a70026021c17c83110031016e02d8087143e0b0c4fb405b9f22021c55f8a1f00aa236c685856b095e001202ac08700b6287c17d80a5014e022400c8311134e07cc5528abf00aa1f5a053c08703ba294402d80b30152004405340a9810e0774528805b143e0bec00c831103c6269a053c9a71aaa253a052c067010e016c50f806d134e0d5c00c405b80b6021c002817700220efc00c8aa507f2139c02a84f8813f11047054097862e3d3c0c34091838217a42d64077887e19c421085310fce025a016cd9902dd006600c8ad5000a00b455c401983be235c048800500ee286c54f84e7024201e456e802b0c060062048cadd0122286c44086dd0b7631d44f9409183be235c00281f9157101de6c78a9e805b15b456e908d157100ae35586a680330e744f9400b8aa602442ff80a7013e01dc0058f9703be3d4c4298009028218ac01580a50ce205840f482510a82006401687850c31029e31480918bfe17e4004807704723d4c0b08d571f1a0df401580a50b221e24046c3ad048900b663b8bc708a6112c67e819b1d5d00ae005811907a6029c6ab400b8bfe00b46d4800b0ce217cc3f3400b805a00ac2bc85770016137c2f5402b854200b2005c009005a3d4c31a80a5015600ac338800b001202ac3508227005a15ac7a98635014a00ac04681d10ed201dc00282d7046a02a446e88e509d202442fc88eb015a317c61987b30b9a1d2a056c3f300110246337809108a21114292409181d602bc05a81751121023605581d1014a19c404680f70b2a12a400c8091015a02bc13e80b59c32112c70e40af9d0a112c41140ad81221144222882304fa388a048c0ad012209f461c8443186902b6609827d1865)) (q (ReplayFast.packedGroup 5 0x93401487e70aae294c6d2402b804e006c004801500020034016800b0bf22074017802b0ece267a017c063114e06dc4ac402b84661d9c4cc8077130d009e00d800903ae005200dc001005a17ec2ff80470032024c6a14015802a006c2fd804e803700040068015012600fa00ac00d000200b400585f90bfe002400a888f11ba23e401e88f6802b002400a8943004e24d200acd410065003e006802f00610036000802d004600ac00783930c0208e40a9800c801f006c01b800f00560004011802d06f618046878301073a00ac00080230d8a19dc01680150d12187405e822b00dd00de0168001004600ac650839d00361ffc1bd8009006e01741be808d044a002433b82310692102470787e7013e382201ec3f3013a126201bc04717aa0062015c001004600aa00dc0010046006c015c5ff003f001c02b801880371a4c00086770036328435183a5001615ec7b680d300e5006e31480010cee006c01680230c021f9c00482310812058c03a401b805a000401180158cee3e54300400d8d8a00b43448014800300b4005800d0ca619dc338803100060124665843102d63cbc0028029069a000481a80c2801b0034018803d001615a400680310016006c00f885307fd007e005800d0062007c31582f10d4a0e840f7401f80161844006803106e2006c2ff8191001200b43a7803d0022014431b801f019225ec01b805f00560d7c17f402b8a0601042d88376803f002c30880310bfe064431b862107c2011402d81c301c1006e308800d00620dc4008802d0016000c30086a50d4e18ac02c8f6d04ba1bca00bc19300a900360058011009600640328fe3041e00b402386c50eee0f9c00686290c6a064435282e50945003600280650022012c00c802d00f6010c0338601002e00342a680bb005634a41be801a802f012c0168047002201943088601003e001403886d30866035400b40678f32020a025c011005a002c2ff80090fce08c41a48f53081206443cc804a80cb01ec008800700ca08c40454065800e286446a82311b1e2a7200fc007003e0062030c12518f2404a02fc5ff1fb9016e35186a70742186202cc615005a17fc023800700e2182202bc0931fc5011600883710e7100c602b80310ce2002c31988530d6a011202bc0590061012e074807480770024040803980ea003201bc075103500ce4768bd511d500c6016800b0062183c2fd868b006200440058033015602943b380a68067002c01680310022004c2fd803307da0022019c079008e015405782330fce02fc2ab8a531cc500c600c803101260864024809900b60b0c034403180323f8c030402d8bea17bc2f98019000e) (q (ReplayFast.packedGroup 4 0x19c41f080071882185a003c0010016001401883bf000617e42ff8009001a0dcc13f86710e72184420483e1005a001c0ed861708aa12fc01d801d00420094278803506be0abc04b8038800f00c4000800d0006002c2fc85ff077e102401680a301421d3c01d4005800617fc00485f9000200b400281f308120d2413f8f530e9e058c1024005800a000c2fc800b000e08c402640078326000c00280530462238a002c0030bfe00241f6800b000617e42ff8007000a003c2798009048e049429190130a5a1bc2007c00b0445001e007800b000617fc00485f9005a01840f68537000e00444b082151209004618a901b0246047c00988eb133e1f044c382110021004e08f8123042608544a3879f126a004633584e508423e642938f7d05d20fac7b181c8800f000c2ff8009001617e4007806103da089401680092026285c1a4874f102a2822001c0030062001c011801e800f000400881f30032005c0088019005a1c1402340038002002c1b983bf00f2003c30880110006006435280070c2a18ac715400f89f60002006c001001605dc0184001805a002c000800d001e005400d8009004e004c2fc881d005608945258245148e22cc4da8965099e02741198deb0f2632d2009c01b00120034018800f000200b400580470c020d34009807907c2) (ReplayFast.packedGroup 0 0x14018800106e6003400185f90e72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31233 : (runProg 6 (evenMask 217) (s31233,get4 s31233 0) p31233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h46 h54 h61 h64 h76 h80 h84 h90 h102 h107 h109 h116 h117 h120 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s31233 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4450,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z847 65),Z5526,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,Z6767,Z1746,Z1746⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7515,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R Z190 u84 84),Z4688,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1082,Z5700,Z1082,Z1082⟩,⟨Z1897,Z6880,Z1897,Z1897⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7646 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5106 u84 84) u107 107),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1274 121),Z6034,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2164,Z7022,Z2164,Z2164⟩,⟨Z3489,Z7798,Z3489,Z3489⟩⟩,⟨⟨(R Z647 u109 109),Z5275,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1555,Z6490,Z1555,Z1555⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7248 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4498 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z5588,Z897,Z897⟩,⟨Z1773,(R Z6808 u28 28),Z1773,Z1773⟩,⟨(R u127 (R u120 Z2859 120) 127),Z7547,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨Z287,Z4956,Z287,Z287⟩,⟨Z1118,(R Z5779 u117 117),Z1118,Z1118⟩,⟨(R u7 Z1986 7),Z6903,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z3257 127),(R Z7693 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z5134 u84 84) u117 117),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1368,Z6118,Z1368,Z1368⟩,⟨Z2207,Z7101,Z2207,Z2207⟩,⟨Z3547,Z7834,Z3547,Z3547⟩⟩,⟨⟨(R u80 Z689 80),(R Z5299 u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u127 Z1595 127),Z6598,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u57 Z2518 57),Z7275,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4582,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,(R Z5626 u109 109),Z943,Z943⟩,⟨Z1819,Z6833,Z1819,Z1819⟩,⟨(R u57 Z2946 57),Z7582,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4998 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R Z5817 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),Z6952,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3351,Z7727,Z3351,Z3351⟩⟩,⟨⟨Z519,(R (R Z5170 u84 84) u109 109),Z519,Z519⟩,⟨Z1392,Z6214,Z1392,Z1392⟩,⟨(R Z2265 u12 12),Z7149,(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3696⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5449,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u80 Z1646 80),Z6686,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2590 116),(R Z7355 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z4229⟩⟩,⟨⟨⟨Z88,(R Z4624 u109 109),Z88,Z88⟩,⟨Z1028,(R Z5674 u107 107),Z1028,Z1028⟩,⟨Z1851,Z6857,Z1851,Z1851⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7613,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z5061 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1194,Z5954,Z1194,Z1194⟩,⟨(R Z2078 u102 102),Z6987,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3390,(R Z7755 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z5229,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1485,Z6378,Z1485,Z1485⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7203,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u80 Z798 80),(R Z5482 u109 109),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u65 Z1703 65),Z6741,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2649 116),Z7388,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4476,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z5553 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1759 u102 102),Z6774,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7523 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4704,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5757 u107 107) u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6888,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u116 Z3117 116),Z7662,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5113 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z6054,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,Z7027,Z2177,Z2177⟩,⟨Z3501,Z7803,Z3501,Z3501⟩⟩,⟨⟨Z652,(R Z5280 u107 107),Z652,Z652⟩,⟨Z1565,Z6518,Z1565,Z1565⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R Z7253 u28 28),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4507,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5592,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1782,Z6813,Z1782,Z1782⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7554,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4962 u117 117),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1124,(R (R Z5791 u107 107) u109 109),Z1124,Z1124⟩,⟨(R u7 Z1993 7),Z6912,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7706,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z470 76),(R Z5150 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1374,Z6138,Z1374,Z1374⟩,⟨Z2242,Z7121,Z2242,Z2242⟩,Z3610⟩,⟨⟨Z695,Z5419,Z695,Z695⟩,⟨Z1606,Z6614,Z1606,Z1606⟩,⟨(R u57 Z2525 57),Z7308,(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4591 u107 107) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),Z5636,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1825,(R Z6839 u28 28),Z1825,Z1825⟩,⟨(R u121 Z2951 121),(R Z7590 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z5027 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z5826 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u38 Z2031 38),Z6958,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z3357,(R Z7741 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z5179 u84 84) u117 117),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u76 Z1430 76),Z6238,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2280,Z7155,Z2280,Z2280⟩,Z3757⟩,⟨⟨(R u71 Z746 71),(R Z5465 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),Z6719,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z7359 u28 28),Z2613,Z2613⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4643 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1047,(R Z5680 u109 109),Z1047,Z1047⟩,⟨Z1855,Z6863,Z1855,Z1855⟩,⟨(R u57 Z3022 57),Z7619,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z5066 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,Z5974,Z1210,Z1210⟩,⟨(R u57 Z2095 57),(R Z6995 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3417,(R Z7760 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z596 76),(R Z5249 u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1497 u125 125),Z6406,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2396 u102 102) u109 109),Z7211,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,Z4064⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z5489,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u38 Z1713 38),Z6745,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2658,Z7495,Z2658,Z2658⟩,(R Z4388 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4485,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z866 26),Z5566,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z1763 u102 102),(R Z6796 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7527 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4907 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1107,(R Z5766 u109 109),Z1107,Z1107⟩,⟨(R u38 Z1937 38),Z6892,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u126 Z3206 126),Z7673,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5119 u84 84) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z6078,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨Z2186,Z7049,Z2186,Z2186⟩,⟨Z3517,Z7818,Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5286 u109 109),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u127 Z1583 127),(R Z6542 u28 28),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u80 Z2489 80),Z7262,(R u80 Z2489 80),(R u80 Z2489 80)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4556 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,Z5612,Z922,Z922⟩,⟨Z1791,(R Z6819 u28 28),Z1791,Z1791⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7561,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4983 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1128,(R (R Z5798 u107 107) u117 117),Z1128,Z1128⟩,⟨(R u71 Z2007 71),(R Z6922 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3319,Z7714,Z3319,Z3319⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5157 u84 84) u107 107) u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1379,Z6170,Z1379,Z1379⟩,⟨Z2247,(R Z7130 u28 28),Z2247,Z2247⟩,Z3645⟩,⟨⟨(R u7 Z716 7),Z5431,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z6642,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2556 u117 117),Z7320,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4596 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,(R Z5648 u117 117),Z971,Z971⟩,⟨Z1833,(R Z6843 u28 28),Z1833,Z1833⟩,⟨(R u121 Z2956 121),(R Z7594 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z325 71),Z5040,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),Z5838,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u38 Z2043 38),Z6965,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3375,(R Z7745 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z5210,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1461,Z6274,Z1461,Z1461⟩,⟨(R u76 Z2286 76),Z7163,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3824⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z5471,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R Z1680 u161 161),Z6724,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R (R Z2635 u52 52) u179 179),Z7370,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,Z4322⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4651,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,Z5687,Z1070,Z1070⟩,⟨Z1859,Z6868,Z1859,Z1859⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7624,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z5071 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1224 120),Z5998,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2131 u107 107) u109 109),Z7003,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3427,(R Z7767 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z611,Z5253,Z611,Z611⟩,⟨(R u126 Z1535 126),Z6426,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2408,Z7222,Z2408,Z2408⟩,Z4076⟩,⟨⟨Z811,(R Z5495 u117 117),Z811,Z811⟩,⟨(R u38 Z1723 38),Z6753,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u116 Z2694 116),Z7503,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4490,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z879 26),(R Z5573 u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1767,Z6801,Z1767,Z1767⟩,⟨(R (R Z2849 u56 56) u63 63),Z7539,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4919 u84 84),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1113,Z5772,Z1113,Z1113⟩,⟨(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166),Z6896,(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7689 u28 28),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5129 u84 84) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z6098,Z1358,Z1358⟩,⟨Z2194,Z7090,Z2194,Z2194⟩,⟨Z3524,Z7824,Z3524,Z3524⟩⟩,⟨⟨(R u80 Z681 80),Z5292,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1590,(R Z6558 u28 28),Z1590,Z1590⟩,⟨(R Z2501 u128 128),Z7268,(R Z2501 u128 128),(R Z2501 u128 128)⟩,(R (R Z4158 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4564,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,(R Z5618 u107 107),Z938,Z938⟩,⟨(R Z1815 u107 107),Z6825,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2939 57),Z7572,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4994 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R Z5805 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z6948,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3324,Z7720,Z3324,Z3324⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5161 u84 84) u107 107) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1388,(R Z6194 u28 28),Z1388,Z1388⟩,⟨Z2254,Z7139,Z2254,Z2254⟩,Z3663⟩,⟨⟨(R u7 Z723 7),(R Z5445 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1638 80),Z6662,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7333 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4614 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R Z5668 u117 117),(R (R (R Z992 u28 28) u52 52) u148 148),(R (R (R Z992 u28 28) u52 52) u148 148)⟩,⟨Z1846,Z6849,Z1846,Z1846⟩,⟨(R u121 Z2963 121),Z7606,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z329 71),Z5049,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z5848 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2064 120),(R Z6982 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3384,(R Z7750 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z5216,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6358,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2310,Z7179,Z2310,Z2310⟩,Z3868⟩,⟨⟨(R u80 Z794 80),(R Z5476 u107 107),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u65 Z1695 65),Z6731,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2645 116),Z7379,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4674,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1075 u117 117),Z5693,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u116 Z1864 116),Z6873,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u121 Z3059 121),Z7636,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5096 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6014,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7012,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3443,Z7778,Z3443,Z3443⟩⟩,⟨⟨Z621,(R Z5269 u109 109),Z621,Z621⟩,⟨(R u126 Z1546 126),Z6446,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u127 Z2437 127),Z7232,(R u127 Z2437 127),(R u127 Z2437 127)⟩,(R Z4092 u109 109)⟩,⟨⟨(R u1 Z823 1),Z5509,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1729 38),Z6758,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7511,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4462,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z5527,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1752,(R Z6769 u28 28),Z1752,Z1752⟩,⟨Z2731,Z7516,Z2731,Z2731⟩⟩,⟨⟨Z194,(R Z4695 u117 117),Z194,Z194⟩,⟨Z1088,(R Z5703 u117 117),Z1088,Z1088⟩,⟨(R (R Z1919 u102 102) u109 109),Z6884,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z7654,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z370 71),(R Z5108 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),Z6038,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2167,Z7023,Z2167,Z2167⟩,⟨Z3495,Z7799,Z3495,Z3495⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z5277 u107 107) u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1556,Z6506,Z1556,Z1556⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R Z7250 u28 28),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4500 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5589 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1776,Z6810,Z1776,Z1776⟩,⟨(R u127 (R u120 Z2860 120) 127),Z7548,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z290,(R Z4957 u107 107),Z290,Z290⟩,⟨Z1119,Z5781,Z1119,Z1119⟩,⟨(R u7 Z1987 7),Z6909,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7696 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u26 Z460 26),(R Z5136 u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1369,Z6122,Z1369,Z1369⟩,⟨Z2209,Z7102,Z2209,Z2209⟩,⟨Z3550,Z7837,Z3550,Z3550⟩⟩,⟨⟨(R u80 Z690 80),Z5301,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u127 Z1597 127),Z6602,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u57 Z2521 57),Z7278,(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4583,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z956,(R Z5627 u109 109),Z956,Z956⟩,⟨Z1820,Z6834,Z1820,Z1820⟩,⟨(R u57 Z2947 57),Z7584,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z317 7),Z5000,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z5821 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),Z6953,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3352,(R Z7734 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z520 76),(R Z5172 u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1393,Z6218,Z1393,Z1393⟩,⟨(R Z2266 u12 12),Z7152,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3725⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5450 u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u80 Z1649 80),Z6706,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2598 116),(R Z7356 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4231⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4631 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R Z5675 u107 107),Z1032,Z1032⟩,⟨(R u116 Z1852 116),Z6858,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z3018,Z7614,Z3018,Z3018⟩⟩,⟨⟨Z334,(R Z5063 u84 84),Z334,Z334⟩,⟨Z1203,Z5958,Z1203,Z1203⟩,⟨Z2083,Z6988,Z2083,Z2083⟩,⟨Z3412,(R Z7756 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5233,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1487,Z6382,Z1487,Z1487⟩,⟨(R u126 Z2386 126),(R Z7205 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R Z4050 u84 84)⟩,⟨⟨(R u80 Z799 80),(R (R Z5484 u109 109) u117 117),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u65 Z1704 65),Z6742,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,Z7489,Z2651,Z2651⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4478 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z5557 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1760 u102 102),Z6775,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7524 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4715 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R Z5759 u107 107),Z1103,Z1103⟩,⟨(R u38 Z1925 38),Z6889,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z3120 u128 128),Z7663,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5115 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1282 u90 90),(R Z6062 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2180,Z7031,Z2180,Z2180⟩,⟨Z3503,Z7808,Z3503,Z3503⟩⟩,⟨⟨Z657,(R (R Z5281 u107 107) u117 117),Z657,Z657⟩,⟨Z1574,Z6522,Z1574,Z1574⟩,⟨(R u80 Z2484 80),(R Z7256 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4508,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z915 u90 90),Z5593,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1787,Z6814,Z1787,Z1787⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7556,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R Z297 u102 102),Z4964,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1125,(R (R Z5794 u107 107) u109 109),Z1125,Z1125⟩,⟨(R u7 Z1995 7),Z6918,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7708,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z473,(R Z5151 u84 84),Z473,Z473⟩,⟨Z1375,Z6146,Z1375,Z1375⟩,⟨Z2243,Z7122,Z2243,Z2243⟩,Z3613⟩,⟨⟨Z696,Z5425,Z696,Z696⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6626,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),Z7309,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4174 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4592 u107 107) u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z967 u84 84),Z5638,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1827,(R Z6840 u28 28),Z1827,Z1827⟩,⟨(R u121 Z2952 121),(R Z7591 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5029 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R (R Z5828 u109 109) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u38 Z2032 38),Z6959,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z3359,(R Z7742 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z574 76),(R Z5181 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u76 Z1439 76),(R Z6254 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2281 76),Z7158,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3818⟩,⟨⟨(R u71 Z748 71),Z5466,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),Z6720,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2629,(R Z7361 u28 28),Z2629,Z2629⟩,Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4644 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,(R Z5681 u109 109),Z1049,Z1049⟩,⟨(R u116 Z1856 116),Z6864,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 Z3032 57),Z7620,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5067 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1212 120),Z5978,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2100 57),(R Z6996 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3422,(R Z7762 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z599,(R Z5250 u109 109),Z599,Z599⟩,⟨(R Z1498 u125 125),(R Z6410 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2401,(R Z7217 u28 28),Z2401,Z2401⟩,Z4066⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5490 u117 117),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1714,Z6747,Z1714,Z1714⟩,⟨Z2659,Z7496,Z2659,Z2659⟩,(R Z4392 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4486,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z869 26),Z5567,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1764 u102 102),Z6798,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u126 Z2816 126),(R Z7528 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4909 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z5768,Z1108,Z1108⟩,⟨(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166),Z6893,(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3207 126),Z7674,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5121 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z6082,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2187,Z7062,Z2187,Z2187⟩,⟨Z3519,Z7819,Z3519,Z3519⟩⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z5287 u109 109),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u127 Z1586 127),(R Z6546 u28 28),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u80 Z2493 80),Z7265,(R u80 Z2493 80),(R u80 Z2493 80)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4559 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,(R Z5613 u117 117),Z926,Z926⟩,⟨Z1792,Z6821,Z1792,Z1792⟩,⟨(R u120 Z2920 120),Z7567,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z305 7),Z4985,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,(R Z5800 u107 107),Z1129,Z1129⟩,⟨(R u71 Z2010 71),Z6926,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3321,Z7715,Z3321,Z3321⟩⟩,⟨⟨Z493,(R (R Z5158 u84 84) u107 107),Z493,Z493⟩,⟨Z1384,Z6178,Z1384,Z1384⟩,⟨Z2248,(R Z7131 u28 28),Z2248,Z2248⟩,Z3647⟩,⟨⟨(R u7 Z719 7),(R Z5435 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1633,Z6650,Z1633,Z1633⟩,⟨Z2560,(R Z7322 u28 28),Z2560,Z2560⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4602 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,(R Z5663 u107 107),Z973,Z973⟩,⟨Z1836,(R Z6844 u28 28),Z1836,Z1836⟩,⟨(R u121 Z2957 121),(R Z7596 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z326 71),Z5042,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R Z5839 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u38 Z2045 38),(R Z6972 u28 28),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3376,(R Z7747 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z5212,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1464,Z6278,Z1464,Z1464⟩,⟨(R u76 Z2287 76),Z7167,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3825⟩,⟨⟨(R u80 Z788 80),(R (R Z5473 u107 107) u109 109),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u65 Z1689 65),Z6725,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2637 u52 52) u179 179),Z7371,(R (R Z2637 u52 52) u179 179),(R (R Z2637 u52 52) u179 179)⟩,Z4323⟩⟩,⟨⟨⟨Z141,Z4654,Z141,Z141⟩,⟨(R Z1072 u117 117),Z5688,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u116 Z1860 116),Z6869,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z3048 121),Z7627,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5090 u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u120 Z1228 120),Z6002,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2136,Z7009,Z2136,Z2136⟩,⟨Z3428,Z7769,Z3428,Z3428⟩⟩,⟨⟨Z612,(R Z5254 u117 117),Z612,Z612⟩,⟨(R u126 Z1536 126),Z6430,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2412,Z7223,Z2412,Z2412⟩,Z4084⟩,⟨⟨(R u1 Z814 1),Z5497,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z1724 38),(R Z6754 u28 28),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7505,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4492,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z881 26),Z5575,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1768,Z6802,Z1768,Z1768⟩,⟨(R (R Z2850 u56 56) u63 63),Z7540,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u38 Z266 38),Z4925,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1114,Z5774,Z1114,Z1114⟩,⟨Z1977,Z6897,Z1977,Z1977⟩,⟨(R u127 Z3254 127),(R Z7690 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z436,(R (R Z5130 u84 84) u109 109),Z436,Z436⟩,⟨Z1361,Z6102,Z1361,Z1361⟩,⟨Z2196,Z7091,Z2196,Z2196⟩,⟨Z3525,Z7827,Z3525,Z3525⟩⟩,⟨⟨(R u80 Z682 80),(R Z5294 u117 117),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1591,(R Z6566 u28 28),Z1591,Z1591⟩,⟨Z2507,Z7272,Z2507,Z2507⟩,(R (R Z4160 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4565,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R Z5619 u107 107),Z940,Z940⟩,⟨(R Z1816 u107 107),(R Z6829 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2940 57),Z7573,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4995,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),(R (R Z5807 u107 107) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R Z6949 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3325,Z7722,Z3325,Z3325⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5163 u84 84) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1389,Z6202,Z1389,Z1389⟩,⟨Z2256,Z7145,Z2256,Z2256⟩,Z3670⟩,⟨⟨(R u7 Z725 7),(R Z5446 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1640 80),Z6670,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7334,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4615 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z5670,(R (R (R Z996 u28 28) u52 52) u148 148),(R (R (R Z996 u28 28) u52 52) u148 148)⟩,⟨(R u116 Z1847 116),Z6850,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7607,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5052 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),Z5855,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2073 120),Z6983,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3385,(R Z7751 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z5218 u117 117),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1475,(R Z6362 u28 28),Z1475,Z1475⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7182,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R Z5477 u107 107) u117 117),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u65 Z1698 65),Z6735,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2646 116),Z7383,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4342⟩⟩,⟨⟨⟨Z164,(R Z4679 u117 117),Z164,Z164⟩,⟨Z1076,(R Z5694 u117 117),Z1076,Z1076⟩,⟨Z1866,Z6874,Z1866,Z1866⟩,⟨Z3071,Z7637,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5098 u84 84) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6018,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7016,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3445,Z7782,Z3445,Z3445⟩⟩,⟨⟨Z625,Z5270,Z625,Z625⟩,⟨(R Z1547 u90 90),(R Z6454 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2449 u107 107) u109 109),Z7241,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z5523 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1730 38),Z6759,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7512 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z4424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4464,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z5530,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1753,Z6772,Z1753,Z1753⟩,⟨Z2735,Z7517,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4701,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5754 u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z6885,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u116 Z3105 116),Z7660,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z387,(R Z5109 u84 84),Z387,Z387⟩,⟨(R u121 Z1277 121),Z6046,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z7024,Z2171,Z2171⟩,⟨Z3498,Z7800,Z3498,Z3498⟩⟩,⟨⟨(R Z650 u109 109),(R Z5278 u107 107),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1559,Z6510,Z1559,Z1559⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R Z7251 u28 28),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4505,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5590 u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1777,Z6811,Z1777,Z1777⟩,⟨(R u127 Z2869 127),Z7549,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z294,Z4959,Z294,Z294⟩,⟨Z1121,(R Z5784 u117 117),Z1121,Z1121⟩,⟨(R u7 Z1990 7),Z6910,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7699,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5148 u84 84) u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1372,(R Z6130 u28 28),Z1372,Z1372⟩,⟨(R Z2210 u171 171),Z7103,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3606,Z7843,Z3606,Z3606⟩⟩,⟨⟨(R u80 Z692 80),Z5305,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u127 Z1598 127),Z6606,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u57 Z2522 57),Z7283,(R u57 Z2522 57),(R u57 Z2522 57)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4584,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,(R Z5630 u109 109),Z958,Z958⟩,⟨Z1822,Z6835,Z1822,Z1822⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7588 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5021 u107 107) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R Z5823 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2024,Z6954,Z2024,Z2024⟩,⟨Z3353,(R Z7735 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z522 76),(R Z5176 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1426 76),Z6222,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2267 u12 12),Z7153,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3729⟩,⟨⟨(R u71 Z742 71),Z5452,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1654 u128 128),Z6713,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2602 116),(R Z7357 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4236⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4636 u109 109) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R (R Z5676 u107 107) u117 117),Z1044,Z1044⟩,⟨Z1853,Z6859,Z1853,Z1853⟩,⟨(R u57 Z3020 57),Z7615,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5064 u84 84) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1205 u56 56),Z5962,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2086 57),(R Z6993 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3413,(R Z7758 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z5241,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R Z1495 u125 125),Z6386,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2390 126),Z7208,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R Z4052 u84 84)⟩,⟨⟨(R u80 Z800 80),(R Z5486 u109 109),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1706,Z6743,Z1706,Z1706⟩,⟨Z2655,(R Z7491 u28 28),Z2655,Z2655⟩,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4482 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R Z5560 u109 109),Z859,Z859⟩,⟨(R Z1761 u102 102),Z6794,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7525 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4716 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1104,(R Z5762 u109 109),Z1104,Z1104⟩,⟨(R u38 Z1928 38),Z6890,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u126 Z3204 126),Z7667,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5117 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z6070,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2183,Z7046,Z2183,Z2183⟩,⟨Z3505,Z7812,Z3505,Z3505⟩⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R Z5283 u107 107),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R Z1579 u63 63),(R Z6534 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2485,Z7258,Z2485,Z2485⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4554 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5596,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1788,Z6815,Z1788,Z1788⟩,⟨(R u120 Z2914 120),Z7557,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4967,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1126,(R Z5796 u107 107),Z1126,Z1126⟩,⟨(R u7 Z1996 7),Z6920,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3317,Z7712,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5153 u84 84) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1376,Z6150,Z1376,Z1376⟩,⟨Z2244,Z7123,Z2244,Z2244⟩,Z3642⟩,⟨⟨Z703,(R Z5427 u117 117),Z703,Z703⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z6634,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2542 121),(R Z7310 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4594 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z968 u84 84),Z5641,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1829,(R Z6841 u28 28),Z1829,Z1829⟩,⟨(R u121 Z2953 121),(R Z7592 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5030 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z5830 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2035,(R Z6961 u28 28),Z2035,Z2035⟩,⟨Z3372,(R Z7743 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z575 76),(R Z5185 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6262,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u76 Z2283 76),Z7159,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3821⟩,⟨⟨(R u71 Z749 71),Z5467,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R Z6721 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z7364,Z2632,Z2632⟩,Z4316⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4649,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,(R (R Z5683 u109 109) u117 117),Z1051,Z1051⟩,⟨Z1857,Z6865,Z1857,Z1857⟩,⟨(R u57 Z3033 57),Z7622,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z5068 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1217 120),Z5986,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2117 121),(R Z6997 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3424,(R Z7763 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z602,Z5251,Z602,Z602⟩,⟨(R Z1499 u125 125),Z6418,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2402,Z7220,Z2402,Z2402⟩,Z4068⟩,⟨⟨(R u80 Z804 80),Z5492,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u38 Z1717 38),Z6750,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨Z2665,Z7497,Z2665,Z2665⟩,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4487,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 Z875 26),Z5570,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1765,Z6799,Z1765,Z1765⟩,⟨Z2825,(R Z7530 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z247,(R (R Z4912 u84 84) u107 107),Z247,Z247⟩,⟨Z1110,Z5769,Z1110,Z1110⟩,⟨(R (R (R (R u38 Z1948 38) u46 46) u54 54) u166 166),Z6894,(R (R (R (R u38 Z1948 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1948 38) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3208 126),Z7675,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5125 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,Z6086,Z1341,Z1341⟩,⟨Z2188,Z7088,Z2188,Z2188⟩,⟨Z3521,Z7820,Z3521,Z3521⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5288 u109 109) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u127 Z1588 127),(R Z6550 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u80 Z2495 80),Z7266,(R u80 Z2495 80),(R u80 Z2495 80)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4560 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z932,Z5615,Z932,Z932⟩,⟨(R Z1813 u107 107),Z6822,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7568 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4989,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R Z5802 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),Z6946,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3322,Z7718,Z3322,Z3322⟩⟩,⟨⟨Z509,(R (R Z5159 u84 84) u107 107),Z509,Z509⟩,⟨Z1385,Z6182,Z1385,Z1385⟩,⟨Z2250,(R Z7132 u28 28),Z2250,Z2250⟩,Z3649⟩,⟨⟨(R u7 Z720 7),Z5437,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1635 80),Z6654,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2570,Z7326,Z2570,Z2570⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4604 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,Z5665,Z976,Z976⟩,⟨(R (R Z1839 u52 52) u164 164),(R Z6845 u28 28),(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u121 Z2961 121),Z7599,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5043 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z5841,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2055 u56 56),Z6976,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3378,(R Z7748 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z581 76),(R Z5213 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6350,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u76 Z2288 76),Z7176,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3854⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5474 u107 107),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u65 Z1692 65),Z6726,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2642 116),Z7372,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨Z160,Z4666,Z160,Z160⟩,⟨(R Z1073 u117 117),(R Z5689 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u116 Z1861 116),Z6870,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7629,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5094 u84 84) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),Z6006,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2140,Z7010,Z2140,Z2140⟩,⟨Z3430,Z7770,Z3430,Z3430⟩⟩,⟨⟨Z615,Z5256,Z615,Z615⟩,⟨(R u126 Z1541 126),Z6434,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2426 u63 63),Z7224,(R Z2426 u63 63),(R Z2426 u63 63)⟩,(R Z4086 u107 107)⟩,⟨⟨(R u1 Z817 1),Z5501,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z1725 38),Z6756,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7506,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4494,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z882 26),Z5579,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1770,Z6803,Z1770,Z1770⟩,⟨(R Z2851 u63 63),Z7542,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u38 Z267 38),Z4935,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1115,(R Z5775 u117 117),Z1115,Z1115⟩,⟨(R u7 Z1981 7),Z6898,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z3255 127),(R Z7691 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z440,(R Z5132 u84 84),Z440,Z440⟩,⟨(R (R Z1364 u28 28) u155 155),Z6106,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2197,(R Z7097 u28 28),Z2197,Z2197⟩,⟨Z3545,Z7829,Z3545,Z3545⟩⟩,⟨⟨Z686,Z5296,Z686,Z686⟩,⟨(R u127 Z1592 127),Z6578,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u57 Z2509 57),Z7273,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4570,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z941,(R Z5623 u107 107),Z941,Z941⟩,⟨(R Z1817 u107 107),Z6831,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2941 57),(R Z7578 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4996,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1141 7),(R Z5809 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z6950,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3326,Z7723,Z3326,Z3326⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z5166 u84 84) u109 109),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1390,Z6206,Z1390,Z1390⟩,⟨Z2259,Z7146,Z2259,Z2259⟩,Z3689⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5447,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1643,Z6674,Z1643,Z1643⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7337,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4616 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R (R Z5672 u107 107) u109 109),Z1023,Z1023⟩,⟨Z1848,Z6852,Z1848,Z1848⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7608,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5058 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R Z5858 u117 117),Z1182,Z1182⟩,⟨(R u120 Z2075 120),Z6985,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3386,(R Z7753 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5220,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1476,Z6370,Z1476,Z1476⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7185,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3915⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5479 u107 107),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u65 Z1700 65),(R Z6738 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2647 116),Z7385,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4346⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4686,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1077,Z5696,Z1077,Z1077⟩,⟨Z1871,Z6875,Z1871,Z1871⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7639,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z367 71),(R Z5100 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z6026,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7017,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3446,Z7786,Z3446,Z3446⟩⟩,⟨⟨Z628,Z5271,Z628,Z628⟩,⟨Z1553,Z6462,Z1553,Z1553⟩,⟨Z2454,Z7242,Z2454,Z2454⟩,(R Z4108 u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z5524 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1740,Z6760,Z1740,Z1740⟩,⟨(R u116 Z2706 116),Z7513,(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R Z4434 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4474,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z5552 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z6773,Z1758,Z1758⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7518,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4702,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5755 u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6887,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u116 Z3106 116),Z7661,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5111 u84 84) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z6050,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2173,Z7026,Z2173,Z2173⟩,⟨Z3500,Z7802,Z3500,Z3500⟩⟩,⟨⟨(R Z651 u109 109),(R Z5279 u107 107),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1564,Z6514,Z1564,Z1564⟩,⟨(R (R (R Z2479 u16 16) u64 64) u176 176),(R Z7252 u28 28),(R (R (R Z2479 u16 16) u64 64) u176 176),(R (R (R Z2479 u16 16) u64 64) u176 176)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4506,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),Z5591,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1779,Z6812,Z1779,Z1779⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7552,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R Z295 u102 102),Z4960,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1123,(R (R Z5790 u107 107) u109 109),Z1123,Z1123⟩,⟨(R u7 Z1992 7),Z6911,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7705,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5149 u84 84) u109 109),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1373,Z6134,Z1373,Z1373⟩,⟨(R Z2213 u171 171),Z7112,(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨Z3608,Z7845,Z3608,Z3608⟩⟩,⟨⟨(R u80 Z693 80),(R Z5308 u117 117),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1600,Z6610,Z1600,Z1600⟩,⟨(R u57 Z2524 57),Z7287,(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4590 u107 107) u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z964 u84 84),Z5632,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1823,Z6836,Z1823,Z1823⟩,⟨(R u121 Z2949 121),(R Z7589 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5024 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R (R Z5824 u109 109) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z6955,Z2030,Z2030⟩,⟨Z3355,(R Z7737 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z545 u107 107),(R Z5178 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1427,Z6230,Z1427,Z1427⟩,⟨Z2279,Z7154,Z2279,Z2279⟩,Z3756⟩,⟨⟨(R u71 Z745 71),(R Z5464 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,Z6717,Z1659,Z1659⟩,⟨Z2611,(R Z7358 u28 28),Z2611,Z2611⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4642 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R Z5678 u107 107),Z1046,Z1046⟩,⟨(R u116 Z1854 116),Z6862,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z3021 57),Z7618,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5065 u84 84) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u56 56),Z5966,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2089 57),(R Z6994 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3415,(R Z7759 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z592 76),Z5248,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1496 u125 125),Z6390,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2393 126),Z7209,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z4056⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z5488,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1712,Z6744,Z1712,Z1712⟩,⟨Z2656,Z7494,Z2656,Z2656⟩,Z4384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4483 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R Z5564 u109 109),Z864,Z864⟩,⟨Z1762,Z6795,Z1762,Z1762⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7526 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4906 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R Z5763 u109 109),Z1105,Z1105⟩,⟨(R u38 Z1931 38),(R Z6891 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 Z3205 126),Z7669,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5118 u84 84) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z6074,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2185,Z7047,Z2185,Z2185⟩,⟨Z3506,Z7814,Z3506,Z3506⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R Z5285 u109 109),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1580,(R Z6538 u28 28),Z1580,Z1580⟩,⟨(R u80 Z2487 80),Z7259,(R u80 Z2487 80),(R u80 Z2487 80)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4555 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,Z5611,Z917,Z917⟩,⟨Z1790,Z6818,Z1790,Z1790⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7558,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u7 Z302 7),Z4977,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1127,(R Z5797 u107 107),Z1127,Z1127⟩,⟨(R u7 Z1997 7),Z6921,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3318,Z7713,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z481 76),(R Z5155 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1378,Z6154,Z1378,Z1378⟩,⟨Z2245,Z7124,Z2245,Z2245⟩,Z3644⟩,⟨⟨Z705,Z5429,Z705,Z705⟩,⟨(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z6638,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160)⟩,⟨(R u121 Z2548 121),Z7314,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4595 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,Z5645,Z969,Z969⟩,⟨Z1831,(R Z6842 u28 28),Z1831,Z1831⟩,⟨(R u121 Z2955 121),(R Z7593 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z5034 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R (R Z5833 u109 109) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u38 Z2041 38),Z6964,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3373,(R Z7744 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z5188 u84 84) u117 117),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1447,Z6266,Z1447,Z1447⟩,⟨(R u76 Z2284 76),Z7162,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3823⟩,⟨⟨(R u71 Z751 71),Z5468,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1678 1),Z6723,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2634 u52 52) u179 179),Z7367,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,Z4321⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4650,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,(R Z5685 u109 109),Z1054,Z1054⟩,⟨(R u116 Z1858 116),Z6866,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z3034 57),Z7623,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5069 u84 84) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1223 120),(R Z5990 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2119 121),(R Z6998 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3425,(R Z7765 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z609,Z5252,Z609,Z609⟩,⟨(R u126 Z1530 126),Z6422,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2405,Z7221,Z2405,Z2405⟩,Z4074⟩,⟨⟨(R u80 Z808 80),Z5494,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u38 Z1718 38),Z6751,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7501,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4488,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z877,Z5572,Z877,Z877⟩,⟨Z1766,Z6800,Z1766,Z1766⟩,⟨(R Z2848 u56 56),Z7533,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z261,(R (R Z4917 u84 84) u117 117),Z261,Z261⟩,⟨Z1112,(R Z5770 u117 117),Z1112,Z1112⟩,⟨(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166),Z6895,(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3209 126),Z7677,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5128 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1355,Z6090,Z1355,Z1355⟩,⟨Z2191,Z7089,Z2191,Z2191⟩,⟨Z3522,Z7823,Z3522,Z3522⟩⟩,⟨⟨(R u80 Z680 80),(R Z5290 u109 109),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u127 Z1589 127),(R Z6554 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u80 Z2498 80),Z7267,(R u80 Z2498 80),(R u80 Z2498 80)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨Z35,Z4562,Z35,Z35⟩,⟨Z935,(R (R Z5617 u107 107) u109 109),Z935,Z935⟩,⟨Z1814,Z6823,Z1814,Z1814⟩,⟨(R (R u120 Z2928 120) u128 128),Z7571,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4993 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),(R (R Z5803 u107 107) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),Z6947,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3323,Z7719,Z3323,Z3323⟩⟩,⟨⟨Z512,(R (R Z5160 u84 84) u107 107),Z512,Z512⟩,⟨Z1386,Z6190,Z1386,Z1386⟩,⟨Z2253,(R Z7133 u28 28),Z2253,Z2253⟩,Z3651⟩,⟨⟨(R u7 Z722 7),Z5444,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,Z6658,Z1637,Z1637⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7332,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4608 u107 107) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,Z5666,Z982,Z982⟩,⟨Z1845,(R Z6847 u28 28),Z1845,Z1845⟩,⟨(R u121 Z2962 121),Z7605,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z328 71),Z5045,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),Z5845,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2062 120),Z6978,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3382,(R Z7749 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z582 76),Z5215,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6354,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2289 u107 107),(R Z7178 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3866⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5475 u107 107),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u65 Z1694 65),Z6727,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2643 116),Z7377,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4336 u107 107)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4668,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1074 u117 117),Z5691,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u116 Z1863 116),Z6871,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7633 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z364 71),(R Z5095 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,Z6010,Z1235,Z1235⟩,⟨Z2151,Z7011,Z2151,Z2151⟩,⟨Z3441,Z7776,Z3441,Z3441⟩⟩,⟨⟨Z620,(R Z5268 u107 107),Z620,Z620⟩,⟨(R u126 Z1542 126),Z6438,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 Z2435 127),(R Z7228 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,(R Z4088 u107 107)⟩,⟨⟨(R u1 Z821 1),(R Z5504 u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1726,Z6757,Z1726,Z1726⟩,⟨(R u116 Z2700 116),Z7508,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4496,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,(R Z5582 u117 117),Z887,Z887⟩,⟨Z1771,Z6806,Z1771,Z1771⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7546,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨Z268,Z4954,Z268,Z268⟩,⟨Z1116,Z5777,Z1116,Z1116⟩,⟨(R u7 Z1984 7),Z6900,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z3256 127),(R Z7692 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u26 Z450 26),(R Z5133 u84 84),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R Z1365 u28 28) u155 155),Z6114,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2198,Z7100,Z2198,Z2198⟩,⟨Z3546,Z7833,Z3546,Z3546⟩⟩,⟨⟨Z687,Z5298,Z687,Z687⟩,⟨(R u127 Z1594 127),Z6586,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u57 Z2512 57),Z7274,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4165 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4581,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z942,(R Z5625 u109 109),Z942,Z942⟩,⟨Z1818,Z6832,Z1818,Z1818⟩,⟨(R u57 Z2945 57),Z7581,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4997,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),(R (R Z5812 u107 107) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),Z6951,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3328,Z7724,Z3328,Z3328⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5167 u84 84) u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1391,Z6210,Z1391,Z1391⟩,⟨(R Z2264 u12 12),Z7147,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3691⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5448,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u80 Z1644 80),Z6678,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2589 116),Z7347,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4623 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1025,(R Z5673 u107 107),Z1025,Z1025⟩,⟨(R u116 Z1850 116),Z6856,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7612,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5060 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1193,(R Z5864 u117 117),Z1193,Z1193⟩,⟨(R u120 Z2076 120),Z6986,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3388,(R Z7754 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z588 76),Z5223,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1484,Z6374,Z1484,Z1484⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7202,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3918⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5481 u109 109),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u65 Z1701 65),Z6740,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2648 116),Z7387,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z4348⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4687,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1079,(R Z5698 u117 117),Z1079,Z1079⟩,⟨(R u38 Z1879 38),Z6878,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7644 u28 28),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5103 u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 Z1248 57),Z6030,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7018,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3447,Z7787,Z3447,Z3447⟩⟩,⟨⟨Z646,(R Z5273 u117 117),Z646,Z646⟩,⟨Z1554,Z6478,Z1554,Z1554⟩,⟨Z2459,Z7244,Z2459,Z2459⟩,Z4114⟩,⟨⟨(R u65 Z845 65),Z5525,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1741,Z6761,Z1741,Z1741⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7514,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z4442⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31233 ok31233)
