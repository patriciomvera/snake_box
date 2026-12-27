import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s34980 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 57349) (lf 57349)) (node (lf 58827831877675) (lf 9150620983040286703660) (lf 58827831877675) (lf 58827831877675)) (node (lf 8117504253868195217548) (lf 1130488178931875862) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811059) (lf 828747003226963980) (lf 811059) (lf 811059))) (node (node (lf 900803498022609030) (lf 1008906381418037302) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 2523186) (lf 1144024264971190330) (lf 2523186) (lf 2523186)) (node (lf 14967005383) (lf 138001058676774) (lf 14967005383) (lf 14967005383)) (node (lf 1941693) (lf 111063023648842) (lf 1941693) (lf 1941693))) (node (node (lf 12013707411) (lf 136349643374616) (lf 12013707411) (lf 12013707411)) (node (lf 140200551833759) (lf 9150593976835685220424) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114587355) (lf 1130514569895690302) (lf 17114587355) (lf 17114587355)) (node (lf 3408153) (lf 7453376403172240179226) (lf 3408153) (lf 3408153))) (node (node (lf 1826975) (lf 123158187999296) (lf 1826975) (lf 1826975)) (node (lf 15503843527) (lf 134702523547656) (lf 15503843527) (lf 15503843527)) (node (lf 1892581) (lf 7231862342004387381256) (lf 1892581) (lf 1892581)) (node (lf 3342663) (lf 909820589123387434) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 8412580088802280210486) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 134700241453078) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 909804095509233676) (lf 1859763) (lf 1859763))) (node (node (lf 918813498284261508) (lf 126453166161978) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101717107859607) (lf 1117018059967332410) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 138000118186026) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099733975230) (lf 122055723565144) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 84022336846697872777953286) (lf 900803495471939608) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 17248559289) (lf 9150611993433217990732) (lf 17248559289) (lf 17248559289)) (node (lf 15101321425) (lf 1103512763743715396) (lf 15101321425) (lf 15101321425)) (node (lf 3260711) (lf 891813892295540772) (lf 3260711) (lf 3260711))) (node (node (lf 123158188507288) (lf 139651667968076) (lf 123158188507288) (lf 123158188507288)) (node (lf 14027399367) (lf 134700107661324) (lf 14027399367) (lf 14027399367)) (node (lf 61030076604459) (lf 765686709349597192) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539285) (lf 104465953390654) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630618117) (lf 12214255627) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 9371864823832450269238) (lf 3288719403) (lf 3288719403)) (node (lf 12396576851988690042896) (lf 1130514567479771162) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2089207) (lf 855766402505097238) (lf 2089207) (lf 2089207))) (node (node (lf 1302673) (lf 1117002668079775816) (lf 1302673) (lf 1302673)) (node (lf 136902151184537) (lf 918839884214009920) (lf 136902151184537) (lf 136902151184537)) (node (lf 12765696388194831515674) (lf 134702925594672) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3219847) (lf 101165136805910) (lf 3219847) (lf 3219847))) (node (node (lf 101715094462613) (lf 105564659515436) (lf 101715094462613) (lf 101715094462613)) (node (lf 8338874188302428700867) (lf 1117012562409242714) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930162274341) (lf 138002668650576) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424565) (lf 828755801064947750) (lf 3424565) (lf 3424565))) (node (node (lf 12013854883) (lf 136354877866086) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 1130512367516958732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941677) (lf 7674728314962298044424) (lf 1941677) (lf 1941677)) (node (lf 3440993) (lf 999903577189843006) (lf 3440993) (lf 3440993)))) (node (node (node (lf 319495) (lf 16644137080) (lf 319495) (lf 319495)) (node (lf 1071961176664260774) (lf 1144014369366818870) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206729) (lf 1103490771363348516) (lf 15101206729) (lf 15101206729)) (node (lf 2089211) (lf 936838892379308068) (lf 2089211) (lf 2089211))) (node (node (lf 5435957261) (lf 1117015862219309152) (lf 5435957261) (lf 5435957261)) (node (lf 35738356244511) (lf 9372062987713613070400) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825498701855) (lf 138001461477438) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178765) (lf 7453232287984164061210) (lf 3178765) (lf 3178765))) (node (node (lf 119857170497674) (lf 126456051843126) (lf 119857170497674) (lf 119857170497674)) (node (lf 1026930679425286276) (lf 134703328747588) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13208400242012121219142) (lf 101165002981384) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3309887) (lf 882796792335859750) (lf 3309887) (lf 3309887))) (node (node (lf 1368103) (lf 8265042159511796252716) (lf 1368103) (lf 1368103)) (node (lf 59928820162573) (lf 16443179156) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773452463) (lf 765693309909024780) (lf 140203773452463) (lf 140203773452463)) (lf 3441003)))) (node (node (node (node (lf 548869) (lf 3539321) (lf 548869) (lf 548869)) (node (lf 90068884478223274941366282) (lf 9372062976718496792620) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898083468) (lf 1130496975025029142) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056437) (lf 7305649320498383061004) (lf 2056437) (lf 2056437))) (node (node (lf 352267) (lf 100064887128118) (lf 352267) (lf 352267)) (node (lf 34638307680295) (lf 112157300195386) (lf 34638307680295) (lf 34638307680295)) (node (lf 14966907031) (lf 1130511269750145062) (lf 14966907031) (lf 14966907031)) (node (lf 69826975227967) (lf 936853186030469182) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14161207443) (lf 9150359763266782461976) (lf 14161207443) (lf 14161207443)) (node (lf 1144019871287591070) (lf 9371972920119112007752) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 17114587343) (lf 1130525565012131902) (lf 17114587343) (lf 17114587343)) (node (lf 3293467) (lf 747687704002871332) (lf 3293467) (lf 3293467))) (node (node (lf 12819095703) (lf 136352327729216) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 1103489669972656136) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892553) (lf 738665111585325064) (lf 1892553) (lf 1892553)) (node (lf 3293515) (lf 12348751920) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1204363) (lf 10201653272) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 7527172402059630149686) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893198023) (lf 1103472078994309146) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 936849886958714892) (lf 2007269) (lf 2007269))) (node (node (lf 139275) (lf 136348770959418) (lf 139275) (lf 139275)) (node (lf 105015642841239) (lf 1144040757645852730) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287234073) (lf 1130511270018580522) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105599) (lf 7453178242589612261398) (lf 2105599) (lf 2105599))) (node (node (lf 10256632915856606773254) (lf 8412634115505134338072) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5033730115) (lf 1117004865827848268) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564942032) (lf 1130517868967493702) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195179) (lf 999900283352629284) (lf 3195179) (lf 3195179))) (node (node (lf 1335331) (lf 14630600794) (lf 1335331) (lf 1335331)) (node (lf 114912455598217) (lf 1130488178260787212) (lf 114912455598217) (lf 114912455598217)) (node (lf 109412288176133265261412394) (lf 936823494652854280) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359067) (lf 107764488273988) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074084997) (lf 12885426187) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 981884781439172662) (lf 3154468903) (lf 3154468903)) (node (lf 114912858317001) (lf 1130534358689366042) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023607) (lf 747682210471264282) (lf 2023607) (lf 2023607))) (node (node (lf 1433739) (lf 1117004867103031372) (lf 1433739) (lf 1433739)) (node (lf 136351858475160) (lf 8486484164185122619456) (lf 136351858475160) (lf 136351858475160)) (node (lf 9224371956933029675210) (lf 138001997414448) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3318163) (lf 882787996242837526) (lf 3318163) (lf 3318163))) (node (node (lf 10268876937) (lf 123156845821996) (lf 10268876937) (lf 10268876937)) (node (lf 6778593349) (lf 9150612004428334268512) (lf 6778593349) (lf 6778593349)) (node (lf 13134568224772871192612) (lf 134706147213400) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3359031) (lf 91265371078694) (lf 3359031) (lf 3359031))) (node (node (lf 8338730055520019054755) (lf 7527091331768779194412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 134699570364428) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 891787498916200456) (lf 1957999) (lf 1957999)) (node (lf 3391845) (lf 8191291225207982391364) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1368199) (lf 94567328596012) (lf 1368199) (lf 1368199)) (node (lf 11215908654132681342992) (lf 981890277923356730) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8265082710607389065360) (lf 1103496268921569316) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105595) (lf 909818394126663718) (lf 2105595) (lf 2105595))) (node (node (lf 9731940489) (lf 1117019160485757030) (lf 9731940489) (lf 9731940489)) (node (lf 69823350956063) (lf 918844282260521032) (lf 69823350956063) (lf 69823350956063)) (node (lf 12913288357932669026334) (lf 134703731900490) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3162383) (lf 7305676349792728727578) (lf 3162383) (lf 3162383))) (node (node (lf 19059130380) (lf 12885426234) (lf 19059130380) (lf 19059130380)) (node (lf 56629748359235) (lf 137998642511880) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504007335) (lf 936830095480979464) (lf 15504007335) (lf 15504007335)) (node (lf 3440961) (lf 999890383050309670) (lf 3440961) (lf 3440961))) (node (node (lf 10847144912193109417990) (lf 9371846803936382615596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 121510062301387) (lf 134703328952388) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958097) (lf 882786900220870668) (lf 1958097) (lf 1958097)) (lf 3244399)))) (node (node (node (node (lf 286739) (lf 3391869) (lf 286739) (lf 286739)) (node (lf 783720904639398026) (lf 981884780365168694) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 138001058545686) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 828753600296828940) (lf 2056439) (lf 2056439))) (node (node (lf 1400971) (lf 105562444922938) (lf 1400971) (lf 1400971)) (node (lf 65425170161687) (lf 1035947767908483130) (lf 65425170161687) (lf 65425170161687)) (node (lf 122059885166742) (lf 1103496269055787046) (lf 122059885166742) (lf 122059885166742)) (node (lf 14093884496544902529086) (lf 107762072354884) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 83572884127876) (lf 918817891968040984) (lf 83572884127876) (lf 83572884127876)) (node (lf 21475369022) (lf 1144024264971468872) (lf 21475369022) (lf 21475369022)) (node (lf 53332690018385) (lf 1103492972534120516) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473693) (lf 7453250307880231714852) (lf 3473693) (lf 3473693))) (node (node (lf 15100797081) (lf 123158724870216) (lf 15100797081) (lf 15100797081)) (node (lf 48933166964745) (lf 1103492968507588616) (lf 48933166964745) (lf 48933166964745)) (node (lf 16711983305) (lf 7453232278088559411208) (lf 16711983305) (lf 16711983305)) (node (lf 3211601) (lf 891820483057057840) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597587) (lf 1035911486239457304) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 8486403093894271664182) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 1130496975293464602) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 7674755338759085572108) (lf 8121147447) (lf 8121147447))) (node (node (lf 385035) (lf 139647305891898) (lf 385035) (lf 385035)) (node (lf 9076653869361651925158) (lf 7527172407557188288576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 1130517867088445482) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 738672808166719510) (lf 17249018081) (lf 17249018081))) (node (node (lf 12282224791) (lf 9371927857734559154200) (lf 12282224791) (lf 12282224791)) (node (lf 13624713411) (lf 8486511200076538052698) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 1130534361642156102) (lf 7181492323) (lf 7181492323)) (node (lf 3326251) (lf 7674737337554715590692) (lf 3326251) (lf 3326251))) (node (node (lf 3422871587) (lf 126458870415456) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 1103475376589717516) (lf 1663051) (lf 1663051)) (node (lf 7315742821) (lf 909828288926007304) (lf 7315742821) (lf 7315742821)) (node (lf 3539291) (lf 111063023157322) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221601413) (lf 15033491552) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 8486511180285328752694) (lf 7449468967) (lf 7449468967)) (node (lf 14027448521) (lf 1130496975964553252) (lf 14027448521) (lf 14027448521)) (node (lf 206716307161176) (lf 882790199292624922) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695879) (lf 1035947770391609434) (lf 1695879) (lf 1695879)) (node (lf 11585104751532957909034) (lf 8486511185782886891584) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224371956382669815962) (lf 138002668585008) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3547567) (lf 8781559988681230073878) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 136350985551916) (lf 1269787) (lf 1269787)) (node (lf 125907571876035) (lf 1144037459111002208) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906676933) (lf 6051162634893771505672) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 909828290939273254) (lf 3359035) (lf 3359035))) (node (node (lf 10773348923200854310916) (lf 9150404810258172526636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 981897982089117834) (lf 1130534357749841932) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13503584176538449985582) (lf 8191291192222633558024) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3539301) (lf 8191264204709729747014) (lf 3539301) (lf 3539301)))) (node (node (node (lf 79791760533807327459983364) (lf 1116987274916986924) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 450611) (lf 1144019866924613690) (lf 450611) (lf 450611)) (node (lf 1728707) (lf 1130525563267301412) (lf 1728707) (lf 1728707)) (node (lf 2105589) (lf 855777397621375018) (lf 2105589) (lf 2105589))) (node (node (lf 14026940553) (lf 139646433312779) (lf 14026940553) (lf 14026940553)) (node (lf 96114251527134608856825886) (lf 8412697192288196706376) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101321435) (lf 16443179096) (lf 15101321435) (lf 15101321435)) (node (lf 3293455) (lf 855785094605422618) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 15033172026) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 1103472077786349576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 7453160220494521352200) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 93464394334250) (lf 3195205) (lf 3195205))) (node (node (lf 127005875298467) (lf 918828889097732140) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886871749) (lf 138002266488906) (lf 130305886871749) (lf 130305886871749)) (node (lf 1007735) (lf 81373256417292) (lf 1007735) (lf 1007735)) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 1144014369366425654) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 1103492969447112726) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 7453250294686092181516) (lf 2056419) (lf 2056419))) (node (node (lf 81000834017446539126980612) (lf 119856096297018) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107957927) (lf 1026943867054456890) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568218308758) (lf 1103503965637296166) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 140204310388959) (lf 999907978860281926) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10000416900) (lf 1116976278525132824) (lf 10000416900) (lf 10000416900)) (node (lf 12953575609) (lf 8412724216084984234060) (lf 12953575609) (lf 12953575609)) (node (lf 193520556769360) (lf 134703328460868) (lf 193520556769360) (lf 193520556769360)) (node (lf 3309861) (lf 891802890870849572) (lf 3309861) (lf 3309861))) (node (node (lf 15101075609) (lf 139651399532616) (lf 15101075609) (lf 15101075609)) (node (lf 48933703852041) (lf 134699301928968) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030211084331) (lf 765686706665242632) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391829) (lf 111056580591664) (lf 3391829) (lf 3391829)))) (node (node (node (lf 872488965) (lf 11543830572) (lf 872488965) (lf 872488965)) (node (lf 1062952877763674252) (lf 8043699250522946633782) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412361) (lf 1130507970409906202) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114800375) (lf 999876089399148556) (lf 17114800375) (lf 17114800375))) (node (node (lf 647215) (lf 1116998270033264704) (lf 647215) (lf 647215)) (node (lf 9076653868811560468630) (lf 9150485886046581620800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033349713947) (lf 1103512761998884906) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248821441) (lf 765694405930991638) (lf 17248821441) (lf 17248821441))) (node (node (lf 153937533673494) (lf 9371972893730832941080) (lf 153937533673494) (lf 153937533673494)) (node (lf 14161600707) (lf 1026940568922259546) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 1130525565817438282) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 8191264186018032074788) (lf 3309873) (lf 3309873))) (node (node (lf 11476967587) (lf 126459138850916) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 134702523580428) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315693613) (lf 7453340364479616499720) (lf 7315693613) (lf 7315693613)) (node (lf 3318163) (lf 130854232637528) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7231862348606289805445) (lf 15436144742) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040452267) (lf 1026920777712959542) (lf 16040452267) (lf 16040452267)) (node (lf 114912724066449) (lf 138001058660388) (lf 114912724066449) (lf 114912724066449)) (node (lf 1040507) (lf 765702106538917924) (lf 1040507) (lf 1040507))) (node (node (lf 7600842271574581133446) (lf 1144034161448697946) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953559213) (lf 9371972915721065496640) (lf 12953559213) (lf 12953559213)) (node (lf 123160135155916) (lf 138003608223792) (lf 123160135155916) (lf 123160135155916)) (node (lf 3227913) (lf 738675004505620506) (lf 3227913) (lf 3227913))) (node (node (lf 50031738740763) (lf 109963377180726) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840311429) (lf 1144039658134257764) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808365607) (lf 675621317093015560) (lf 61029808365607) (lf 61029808365607)) (node (lf 3506491) (lf 1071957877524906022) (lf 3506491) (lf 3506491))) (node (node (lf 125355869642914) (lf 94565114003500) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928551710789) (lf 134701584121898) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 675621317361451020) (lf 16040911023) (lf 16040911023)) (node (lf 3457383) (lf 999910174259609674) (lf 3457383) (lf 3457383)))) (node (node (node (lf 684626317392527492) (lf 100064886734902) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12282388643) (lf 1026930672914726970) (lf 12282388643) (lf 12282388643)) (node (lf 186922882973764) (lf 134701314867238) (lf 186922882973764) (lf 186922882973764)) (node (lf 2007277) (lf 111060607123504) (lf 2007277) (lf 2007277))) (node (node (lf 3422773267) (lf 10201022488) (lf 3422773267) (lf 3422773267)) (node (lf 140200686117047) (lf 9371927884122838220872) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101321375) (lf 138004682702958) (lf 15101321375) (lf 15101321375)) (node (lf 3227927) (lf 101165405241370) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 16643981370) (lf 6375858207) (lf 6375858207)) (node (lf 13490512067) (lf 1103475376321282056) (lf 13490512067) (lf 13490512067)) (node (lf 135805726941383) (lf 693629115311538184) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211591) (lf 855777393594843178) (lf 3211591) (lf 3211591))) (node (node (lf 1035927981061849222) (lf 1008900881645305900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301325) (lf 16845537368) (lf 121510062301325) (lf 121510062301325)) (node (lf 1007715) (lf 7453160222693544607756) (lf 1007715) (lf 1007715)) (lf 3424627))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 58827831894059) (lf 9371981911925203976236) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707800064226900869260) (lf 1103472078725873686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 7453178237092054122508) (lf 679987) (lf 679987))) (node (node (lf 1138699) (lf 1026920777309929483) (lf 1138699) (lf 1138699)) (node (lf 20669939748) (lf 981896874993221690) (lf 20669939748) (lf 20669939748)) (node (lf 14967005335) (lf 1103486373450989606) (lf 14967005335) (lf 14967005335)) (node (lf 1810621) (lf 114361558532176) (lf 1810621) (lf 1810621))) (node (node (lf 14161191059) (lf 139648178307096) (lf 14161191059) (lf 14161191059)) (node (lf 864796144030826654) (lf 9371954905720602493000) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967070879) (lf 1130517868430622782) (lf 14967070879) (lf 14967070879)) (node (lf 3195163) (lf 6272640672762163413028) (lf 3195163) (lf 3195163))) (node (node (lf 10671579287) (lf 125357211287616) (lf 10671579287) (lf 10671579287)) (node (lf 8486430125394151096454) (lf 138001058430984) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711999717) (lf 7305649318299359805448) (lf 16711999717) (lf 16711999717)) (node (lf 3162443) (lf 999892582073565226) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 59926403964965) (lf 864791191127326774) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448519) (lf 1103503964563554326) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 76971719917580) (lf 1728691) (lf 1728691))) (node (node (lf 7527046280383705464964) (lf 7114014731) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802102669479) (lf 1144039658134208570) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973286937) (lf 138001058709546) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099197104318) (lf 130851816718424) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10256524826167014998022) (lf 9150485864056349065240) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1153027620231151800) (lf 9371972922318135263308) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17248821471) (lf 1130534361507938372) (lf 17248821471) (lf 17248821471)) (node (lf 3309863) (lf 909828290805055524) (lf 3309863) (lf 3309863))) (node (node (lf 123158188507280) (lf 123159932829786) (lf 123158188507280) (lf 123158188507280)) (node (lf 114912455614601) (lf 81373256704012) (lf 114912455614601) (lf 114912455614601)) (node (lf 58830516477995) (lf 882780298319101960) (lf 58830516477995) (lf 58830516477995)) (node (lf 3178841) (lf 891820490707484740) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630814725) (lf 12214951990) (lf 4630814725) (lf 4630814725)) (node (lf 3288719399) (lf 8265123229802647207990) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502292496) (lf 1130517866014703642) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114783927) (lf 909809598033641494) (lf 17114783927) (lf 17114783927))) (node (node (lf 1433745) (lf 1008918476045942860) (lf 1433745) (lf 1433745)) (node (lf 105565532897432) (lf 9150503900445091135552) (lf 105565532897432) (lf 105565532897432)) (node (lf 122610379350219) (lf 138001460478000) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227907) (lf 7453340372176197894166) (lf 3227907) (lf 3227907))) (node (node (lf 10268893321) (lf 109962706092076) (lf 10268893321) (lf 10268893321)) (node (lf 1613893) (lf 1144034160576118874) (lf 1613893) (lf 1613893)) (node (lf 1603340847750594628) (lf 1130525566220091472) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3473717) (lf 7453250308979743342630) (lf 3473717) (lf 3473717))) (node (node (lf 15235080355) (lf 16643981418) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 1103492968776024076) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676941) (lf 882780299661443080) (lf 15906676941) (lf 15906676941)) (node (lf 3490145) (lf 7674737355146901635140) (lf 3490145) (lf 3490145)))) (node (node (node (lf 581639) (lf 17046683659) (lf 581639) (lf 581639)) (node (lf 35737416605713) (lf 9372062982216054931510) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085524113) (lf 1130512369127571492) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056411) (lf 90169886310436) (lf 2056411) (lf 2056411))) (node (node (lf 3288473609) (lf 1144037459983581280) (lf 3288473609) (lf 3288473609)) (node (lf 69823350956091) (lf 8043699260418551283784) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451407) (lf 134703329247300) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195149) (lf 828755800259641370) (lf 3195149) (lf 3195149))) (node (node (lf 981871590588432522) (lf 12214681654) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026932878448541828) (lf 1103458883646619656) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13208400242012121219110) (lf 855765302188163080) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3350935) (lf 7674755353052736733222) (lf 3350935) (lf 3350935))) (node (node (lf 56628540203047) (lf 8412616112101741101100) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551661581) (lf 16845832340) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144045712428351662) (lf 81373256089612) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3457387)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 90068884532267570048622602) (lf 864791188308705334) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 134700241125398) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 7453223273088327909388) (lf 2007267) (lf 2007267))) (node (node (lf 614411) (lf 1116992772475125814) (lf 614411) (lf 614411)) (node (lf 34638307680279) (lf 1117004865827602490) (lf 34638307680279) (lf 34638307680279)) (node (lf 16577716375) (lf 1130512369261789222) (lf 16577716375) (lf 16577716375)) (node (lf 69826975096895) (lf 104463537471550) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12013756563) (lf 819738702179123224) (lf 12013756563) (lf 12013756563)) (node (lf 9371810785588483047582) (lf 9150620998433449492552) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587295) (lf 1130534361105285182) (lf 17114587295) (lf 17114587295)) (node (lf 3375389) (lf 828755800930730020) (lf 3375389) (lf 3375389))) (node (node (lf 14966579351) (lf 139650862661696) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 1130511267736879112) (lf 40136939708425) (lf 40136939708425)) (node (lf 16711999689) (lf 8191093033839028895752) (lf 16711999689) (lf 16711999689)) (node (lf 3457357) (lf 130854232637488) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335435) (lf 774702708119928856) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 8043681236124437119030) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 1130493676758532122) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 101164465717260) (lf 2023543) (lf 2023543))) (node (node (lf 253969) (lf 139646432919559) (lf 253969) (lf 253969)) (node (lf 100617327796375) (lf 136347495776314) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769369) (lf 1130512369530224682) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249067233) (lf 8191048005539336503318) (lf 17249067233) (lf 17249067233))) (node (node (lf 10268893331) (lf 918817893981454360) (lf 10268893331) (lf 10268893331)) (node (lf 5033746499) (lf 1144026463994724428) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 134703462678598) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 1071957877390688292) (lf 3244331) (lf 3244331))) (node (node (lf 2617548835) (lf 136354072559706) (lf 2617548835) (lf 2617548835)) (node (lf 13490495625) (lf 1103472078054785036) (lf 13490495625) (lf 13490495625)) (node (lf 109412288167125515646877738) (lf 74772696662024) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3391835) (lf 936857586492899398) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221568645) (lf 13422878792) (lf 13221568645) (lf 13221568645)) (node (lf 4228243499) (lf 9150566945342316298294) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 1103473179177041956) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 84672327843866) (lf 2039929) (lf 2039929))) (node (node (lf 1695883) (lf 1144026464867303500) (lf 1695883) (lf 1695883)) (node (lf 1116998273120780440) (lf 9150566950839874437184) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 9224371956933029675162) (lf 134703730999344) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3350935) (lf 7674755344256643710998) (lf 3350935) (lf 3350935))) (node (node (lf 12416393365) (lf 125355869110316) (lf 12416393365) (lf 12416393365)) (node (lf 6778626117) (lf 9371972933313251541088) (lf 6778626117) (lf 6778626117)) (node (lf 1603340847750348836) (lf 138004682096728) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3408183) (lf 855785095410728998) (lf 3408183) (lf 3408183))) (node (node (lf 1351717) (lf 8043600165833586163756) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 137998105247756) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438324327) (lf 909801897425715208) (lf 69826438324327) (lf 69826438324327)) (node (lf 3424613) (lf 999906875724726340) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1630343) (lf 918828891312324652) (lf 1630343) (lf 1630343)) (node (lf 1369129474381430800) (lf 1026926274868150330) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1728595) (lf 1130517866685792292) (lf 1728595) (lf 1728595)) (node (lf 2056429) (lf 91269397938214) (lf 2056429) (lf 2056429))) (node (node (lf 1187981) (lf 1117019160754192486) (lf 1187981) (lf 1187981)) (node (lf 69823216705591) (lf 9150503904843137646664) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 138002266783818) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211535) (lf 7453250302382673575962) (lf 3211535) (lf 3211535))) (node (node (lf 2326540) (lf 13422362682) (lf 2326540) (lf 2326540)) (node (lf 56630151028807) (lf 1103464381204840456) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577847527) (lf 81372987981832) (lf 16577847527) (lf 16577847527)) (node (lf 3506497) (lf 1071947978161979430) (lf 3506497) (lf 3506497))) (node (node (lf 88859811120685952352403462) (lf 8043699245025388494892) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323595) (lf 134703463170118) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941713) (lf 891794099475628044) (lf 1941713) (lf 1941713)) (lf 3260783)))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 95669055742090) (lf 1026920777309962294) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449747535) (lf 1130507970141470742) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 7453232280287582666764) (lf 2023651) (lf 2023651))) (node (node (lf 1663115) (lf 112159514787898) (lf 1663115) (lf 1663115)) (node (lf 11437512784544503578662) (lf 119853881704506) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135254830104726) (lf 1130517866820010022) (lf 135254830104726) (lf 135254830104726)) (node (lf 14093884496544902398014) (lf 909835986312708166) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 83572884127876) (lf 1026904284635545624) (lf 83572884127876) (lf 83572884127876)) (node (lf 21475369008) (lf 9372062992111659581512) (lf 21475369008) (lf 21475369008)) (node (lf 1585320401457315920) (lf 1130514570298343492) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490077) (lf 765702102512386084) (lf 3490077) (lf 3490077))) (node (node (lf 15101075615) (lf 125357748158536) (lf 15101075615) (lf 15101075615)) (node (lf 48933703852101) (lf 1130514566271811592) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040009) (lf 7674593206973476683784) (lf 2040009) (lf 2040009)) (node (lf 3244369) (lf 936856480001851440) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597603) (lf 1116976279532273688) (lf 1597603) (lf 1597603)) (node (lf 846771849111306380) (lf 900819988146356278) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040845519) (lf 137999044444186) (lf 16040845519) (lf 16040845519)) (node (lf 8523800679) (lf 909804096448970764) (lf 8523800679) (lf 8523800679))) (node (node (lf 647179) (lf 981890281211904064) (lf 647179) (lf 647179)) (node (lf 9076653869361651925142) (lf 8043681241621995257920) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905995) (lf 134701583630378) (lf 52232909905995) (lf 52232909905995)) (node (lf 17249018049) (lf 828753600967917590) (lf 17249018049) (lf 17249018049))) (node (node (lf 6715326495144419672198) (lf 8412724187497681911832) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 14161584323) (lf 1008926170412744794) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 1130517869235929162) (lf 15504023779) (lf 15504023779)) (node (lf 3178801) (lf 891802892078989348) (lf 3178801) (lf 3178801))) (node (node (lf 3422904355) (lf 15033253984) (lf 3422904355) (lf 3422904355)) (node (lf 50033081294923) (lf 1130496974353940492) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742797) (lf 936849886690279432) (lf 7315742797) (lf 7315742797)) (node (lf 3244383) (lf 114361558040656) (lf 3244383) (lf 3244383)))) (node (node (node (lf 11074183301) (lf 15033524320) (lf 11074183301) (lf 11074183301)) (node (lf 7449600047) (lf 1008906379203444790) (lf 7449600047) (lf 7449600047)) (node (lf 15101206735) (lf 134701180649508) (lf 15101206735) (lf 15101206735)) (node (lf 25233924184) (lf 909811797056897050) (lf 25233924184) (lf 25233924184))) (node (node (lf 1433759) (lf 119856096428122) (lf 1433759) (lf 1433759)) (node (lf 11585104751532957909018) (lf 1008911876761583680) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305051) (lf 16442392624) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 936831191771381782) (lf 3383707) (lf 3383707))) (node (node (lf 6107160603) (lf 139649520484396) (lf 6107160603) (lf 6107160603)) (node (lf 125907840311491) (lf 9372063005305799114848) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369543845) (lf 6272523563778688778248) (lf 15369543845) (lf 15369543845)) (node (lf 3391803) (lf 936849888703545382) (lf 3391803) (lf 3391803))) (node (node (lf 125905692565667) (lf 900814488306401324) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 134700241944598) (lf 1679437) (lf 1679437)) (node (lf 13503584176538181550126) (lf 999873890375893000) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3359079) (lf 936857580050448454) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9740205138888510980100) (lf 1144008872681259052) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 483379) (lf 918844280247222330) (lf 483379) (lf 483379)) (node (lf 1728659) (lf 1130534359360454692) (lf 1728659) (lf 1728659)) (node (lf 2105581) (lf 909820593149919274) (lf 2105581) (lf 2105581))) (node (node (lf 1712273) (lf 139647305891946) (lf 1712273) (lf 1712273)) (node (lf 96114251522628260181950494) (lf 8486484168583169130568) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862875) (lf 134705074077790) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326223) (lf 882806692369694746) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 15301640250) (lf 6375596059) (lf 6375596059)) (node (lf 12027736542807803314182) (lf 1130493675550572552) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15503777959) (lf 675614716802023432) (lf 15503777959) (lf 15503777959)) (node (lf 3227973) (lf 909828291207708714) (lf 3227973) (lf 3227973))) (node (node (lf 127005875364007) (lf 9150503889449974857772) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 134704134258768) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 999880490532716556) (lf 974947) (lf 974947)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 26941055131685) (lf 7379562420672666271798) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 1130514567211335702) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 765688908372852748) (lf 2056403) (lf 2056403))) (node (node (lf 112711552868493) (lf 123154631229498) (lf 112711552868493) (lf 112711552868493)) (node (lf 101717107957911) (lf 1117015860944044090) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288969) (lf 1130525563401519142) (lf 6510288969) (lf 6510288969)) (node (lf 140203773386943) (lf 936859783100235850) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10201768068) (lf 8043645190834743672856) (lf 10201768068) (lf 10201768068)) (node (lf 141300197744825) (lf 1008918473831350348) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025212113) (lf 138001863344196) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162407) (lf 936838887815643172) (lf 3162407) (lf 3162407))) (node (node (lf 15101075601) (lf 125358016593996) (lf 15101075601) (lf 15101075601)) (node (lf 114912455614661) (lf 1130525561388253192) (lf 114912455614661) (lf 114912455614661)) (node (lf 59930564976683) (lf 7231889363602151653384) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424597) (lf 114355115524144) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483101701) (lf 11543085067) (lf 2483101701) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 8412634131997808754742) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 1130511268944838682) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040055) (lf 693636815919464470) (lf 2040055) (lf 2040055))) (node (node (lf 81605370723245044590002182) (lf 1144019867797536832) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106115288719513) (lf 9371846814931498893376) (lf 106115288719513) (lf 106115288719513)) (node (lf 12765696389844703002698) (lf 1130534359763107882) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162371) (lf 909809593067372566) (lf 3162371) (lf 3162371))) (node (node (lf 153937533673480) (lf 9371981900930087698456) (lf 153937533673480) (lf 153937533673480)) (node (lf 15235342531) (lf 9150612001129799385178) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 1103512764146368586) (lf 15504007331) (lf 15504007331)) (node (lf 3326257) (lf 936838888352776228) (lf 3326257) (lf 3326257))) (node (node (lf 12013838499) (lf 15301689444) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 138001058463756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315497005) (lf 855758701897170952) (lf 7315497005) (lf 7315497005)) (node (lf 3342687) (lf 882809986475393086) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1105927) (lf 15435874315) (lf 1105927) (lf 1105927)) (node (lf 12819226791) (lf 9371972910223507357750) (lf 12819226791) (lf 12819226791)) (node (lf 15101206733) (lf 1103486373316771876) (lf 15101206733) (lf 15101206733)) (node (lf 1007723) (lf 90169885982756) (lf 1007723) (lf 1007723))) (node (node (lf 1187857) (lf 1035951068658057312) (lf 1187857) (lf 1187857)) (node (lf 12886450348) (lf 9150620994035402981440) (lf 12886450348) (lf 12886450348)) (node (lf 1826911) (lf 134706147213360) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 7453223280784909303834) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897410068490) (lf 119858981978166) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026932878649893058) (lf 1117019159479009382) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 65428391780391) (lf 693635715602530312) (lf 65428391780391) (lf 65428391780391)) (node (lf 3522875) (lf 7453340380972290916390) (lf 3522875) (lf 3522875))) (node (node (lf 1026915284114751620) (lf 1116987273641410604) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 138000119005226) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718415) (lf 693635715870965772) (lf 17114718415) (lf 17114718415)) (node (lf 3539303) (lf 1071967769371279434) (lf 3539303) (lf 3539303)))) (node (node (node (lf 7379382255801213173892) (lf 864791193341919286) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12282388627) (lf 1035937872303685690) (lf 12282388627) (lf 12282388627)) (node (lf 22817734738) (lf 137999849750566) (lf 22817734738) (lf 22817734738)) (node (lf 2007261) (lf 9932832816) (lf 2007261) (lf 2007261))) (node (node (lf 5570256915) (lf 123155503644696) (lf 5570256915) (lf 5570256915)) (node (lf 140200686117039) (lf 8412724213885960978504) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862863) (lf 1130511271360757822) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277079) (lf 7453340374375221149722) (lf 3277079) (lf 3277079))) (node (node (lf 1302683) (lf 17046683706) (lf 1302683) (lf 1302683)) (node (lf 13893181639) (lf 1130496974085505032) (lf 13893181639) (lf 13893181639)) (node (lf 131407143297191) (lf 8191047997842755108872) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227975) (lf 7305793452179133595690) (lf 3227975) (lf 3227975))) (node (node (lf 1035927981531652230) (lf 9150593961442522431532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130306155323533) (lf 134705073782878) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007699) (lf 6051225687487578062860) (lf 1007699) (lf 1007699)) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 155653) (lf 155653)) (node (lf 58827831861283) (lf 1116987273641803820) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707854109071898132620) (lf 1130493676490096662) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13651140118577370775602) (lf 828752500785184780) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 106507) (lf 1035927978913873974) (lf 106507) (lf 106507)) (node (lf 2523172) (lf 1008918473160097850) (lf 2523172) (lf 2523172)) (node (lf 14161600663) (lf 1130507971215212582) (lf 14161600663) (lf 14161600663)) (node (lf 9445858999802391134396) (lf 12349243480) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10403111059) (lf 7379472332187444281368) (lf 10403111059) (lf 10403111059)) (node (lf 1144019871287656622) (lf 1026930673317609544) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140202699612367) (lf 134702925807678) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244315) (lf 828753601907441700) (lf 3244315) (lf 3244315))) (node (node (lf 12819095707) (lf 126456722931776) (lf 12819095707) (lf 12819095707)) (node (lf 1646665) (lf 1103486371437723656) (lf 1646665) (lf 1646665)) (node (lf 15504023753) (lf 7453223270889304653832) (lf 15504023753) (lf 15504023753)) (node (lf 3195211) (lf 111063023042608) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 9150449851752004452406) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 1130525562327777302) (lf 14966989007) (lf 14966989007)) (node (lf 9224480056518695862450) (lf 882806691430170636) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 918828891648401546) (lf 9329000506) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 135802102669463) (lf 126450951569466) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901657) (lf 1130507971483648042) (lf 8120901657) (lf 8120901657)) (node (lf 9408965512754617893054) (lf 6272586621870053474326) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10256632912558071889926) (lf 9371846792941266337816) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1597507) (lf 9150621000632472748108) (lf 1597507) (lf 1597507)) (node (lf 15101305041) (lf 1130514570432561222) (lf 15101305041) (lf 15101305041)) (node (lf 3326247) (lf 936849888569327652) (lf 3326247) (lf 3326247))) (node (node (lf 1008911880251703440) (lf 125358956118106) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 13490512009) (lf 137998642544652) (lf 13490512009) (lf 13490512009)) (node (lf 109412288176133265261609034) (lf 891787497708060680) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3277145) (lf 909834889216999492) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9463472261) (lf 1105978) (lf 9463472261) (lf 9463472261)) (node (lf 4228259887) (lf 8412697182392592056374) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 137999044771866) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023655) (lf 82473304915990) (lf 2023655) (lf 2023655))) (node (node (lf 1695889) (lf 1026932874555457612) (lf 1695889) (lf 1695889)) (node (lf 136352328261814) (lf 9371864829330008408128) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066955) (lf 134703328297008) (lf 122610245066955) (lf 122610245066955)) (node (lf 3252619) (lf 855766398478565398) (lf 3252619) (lf 3252619))) (node (node (lf 12416393367) (lf 112161729380396) (lf 12416393367) (lf 12416393367)) (node (lf 5167980613) (lf 9372063002007264231514) (lf 5167980613) (lf 5167980613)) (node (lf 1603340847750594596) (lf 1130534362313244752) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3506485) (lf 101166210220070) (lf 3506485) (lf 3506485))) (node (node (lf 12013887651) (lf 17046683754) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 1130514566540247052) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676909) (lf 8191237149027105013768) (lf 15906676909) (lf 15906676909)) (node (lf 3514795) (lf 891820484265033796) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122439) (lf 819749699509993516) (lf 1122439) (lf 1122439)) (node (lf 11215908654132681342992) (lf 900825483422728250) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027399313) (lf 1103492970386636836) (lf 14027399313) (lf 14027399313)) (node (lf 1007725) (lf 999889287162609700) (lf 1007725) (lf 1007725))) (node (node (lf 5435957257) (lf 125353654567012) (lf 5435957257) (lf 5435957257)) (node (lf 69823350956087) (lf 8412634141893413404744) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451359) (lf 134703463465030) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244301) (lf 7010528444612839030810) (lf 3244301) (lf 3244301))) (node (node (lf 2326554) (lf 136351656640566) (lf 2326554) (lf 2326554)) (node (lf 1026932878649892996) (lf 1130480481410842632) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040911075) (lf 891794099207192584) (lf 16040911075) (lf 16040911075)) (node (lf 3375425) (lf 909818390100131878) (lf 3375425) (lf 3375425))) (node (node (lf 10846928735012479320070) (lf 900814490588217388) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12249124497688531386436) (lf 134702926299198) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958125) (lf 101165003014156) (lf 1958125) (lf 1958125)) (lf 3539307)))) (node (node (node (node (lf 286731) (lf 3219847) (lf 286731) (lf 286731)) (node (lf 90068884532267569981440010) (lf 900819985864540214) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 137998776008726) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 738667310608580620) (lf 2007251) (lf 2007251))) (node (node (lf 1155211) (lf 1144014370239397942) (lf 1155211) (lf 1155211)) (node (lf 34638307581975) (lf 1144026463994478650) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577519767) (lf 1103492970520854566) (lf 16577519767) (lf 16577519767)) (node (lf 69826438225983) (lf 909834886801080388) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161240211) (lf 864774695634288664) (lf 14161240211) (lf 14161240211)) (node (lf 1144019320927797406) (lf 9371981927318366765128) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9371954918371161129118) (lf 1103490773510832196) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391773) (lf 7010528450110397169700) (lf 3391773) (lf 3391773))) (node (node (lf 14966841503) (lf 112163608428616) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852103) (lf 1103490769484300296) (lf 48933703852103) (lf 48933703852103)) (node (lf 2040037) (lf 828753600028393480) (lf 2040037) (lf 2040037)) (node (lf 3490125) (lf 909831583300042800) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597579) (lf 83566776221707) (lf 1597579) (lf 1597579)) (node (lf 103915460059277) (lf 8265042165009354391606) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714443) (lf 1130494776270176282) (lf 16040714443) (lf 16040714443)) (node (lf 8523817079) (lf 1071957875780075532) (lf 8523817079) (lf 8523817079))) (node (node (lf 647185) (lf 139647037456442) (lf 647185) (lf 647185)) (node (lf 105015642742935) (lf 139646433312826) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426767385) (lf 1103492970789290026) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249067201) (lf 6272631657866327261206) (lf 17249067201) (lf 17249067201))) (node (node (lf 12282175639) (lf 9150503878454858579992) (lf 12282175639) (lf 12282175639)) (node (lf 5570617411) (lf 9372062994310682837068) (lf 5570617411) (lf 5570617411)) (node (lf 6913040483) (lf 1103503967784779846) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 7305793448880598712356) (lf 3260715) (lf 3260715))) (node (node (lf 2885984291) (lf 139652607492186) (lf 2885984291) (lf 2885984291)) (node (lf 14027399305) (lf 1130493675819008012) (lf 14027399305) (lf 14027399305)) (node (lf 109412288176132714901618730) (lf 882806691161735176) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3440987) (lf 108863999901766) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000375941) (lf 13691347020) (lf 10000375941) (lf 10000375941)) (node (lf 7449468971) (lf 9371927874227233570870) (lf 7449468971) (lf 7449468971)) (node (lf 14027448525) (lf 1130494776941264932) (lf 14027448525) (lf 14027448525)) (node (lf 206716307161176) (lf 101165405732890) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302663) (lf 1008926172627337306) (lf 1302663) (lf 1302663)) (node (lf 136352328261784) (lf 9371927879724791709760) (lf 136352328261784) (lf 136352328261784)) (node (lf 9224371956933029609626) (lf 138002265882672) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3449251) (lf 909809594007109654) (lf 3449251) (lf 3449251))) (node (node (lf 12416393353) (lf 126455380754476) (lf 12416393353) (lf 12416393353)) (node (lf 97926681079912863791333380) (lf 9371981940512506298464) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789637) (lf 1130534363252768862) (lf 15369789637) (lf 15369789637)) (node (lf 3424567) (lf 882806693175001126) (lf 3424567) (lf 3424567))) (node (node (lf 6778363941) (lf 8412535047308448284716) (lf 6778363941) (lf 6778363941)) (node (lf 981897982156300426) (lf 1103503963892465676) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438324303) (lf 8191264170624869285896) (lf 69826438324303) (lf 69826438324303)) (node (lf 3457381) (lf 1071964470836396100) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1122313) (lf 1008900883859898412) (lf 1122313) (lf 1122313)) (node (lf 1369129474381414416) (lf 105560230330426) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 745555) (lf 134701180977188) (lf 745555) (lf 745555)) (node (lf 2056413) (lf 93468420866090) (lf 2056413) (lf 2056413))) (node (node (lf 14026940557) (lf 1144040757645852683) (lf 14026940557) (lf 14026940557)) (node (lf 69823216705567) (lf 9371864833728054919240) (lf 69823216705567) (lf 69823216705567)) (node (lf 12913288357932668928030) (lf 134704134553680) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3244303) (lf 7674611231267590848538) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 13690830906) (lf 1302559) (lf 1302559)) (node (lf 56630151012419) (lf 1130485978969063432) (lf 56630151012419) (lf 56630151012419)) (node (lf 16040911047) (lf 999880490264281096) (lf 16040911047) (lf 16040911047)) (node (lf 3522881) (lf 101166478655530) (lf 3522881) (lf 3522881))) (node (node (lf 100617059360931) (lf 8265060173910305767468) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912724082829) (lf 138001998053446) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105553) (lf 909808497985142796) (lf 2105553) (lf 2105553)) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 3441021) (lf 548899) (lf 548899)) (node (lf 94569476931722) (lf 100062672142390) (lf 94569476931722) (lf 94569476931722)) (node (lf 5302214727) (lf 1103489670912180246) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 828755799320117260) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 119855827861562) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578646) (lf 1117012562409111610) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135254024700054) (lf 134701315194918) (lf 135254024700054) (lf 135254024700054)) (node (lf 14093884496544365527102) (lf 936857584076980294) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10201768082) (lf 1035911484024504344) (lf 10201768082) (lf 10201768082)) (node (lf 106115691421881) (lf 9150566957436944203852) (lf 106115691421881) (lf 106115691421881)) (node (lf 193520556818520) (lf 1103496271069052996) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522845) (lf 101166076002340) (lf 3522845) (lf 3522845))) (node (node (lf 12953264273) (lf 13422641224) (lf 12953264273) (lf 12953264273)) (node (lf 44535120437257) (lf 1103496267042521096) (lf 44535120437257) (lf 44535120437257)) (node (lf 136354878750920) (lf 747672310840082440) (lf 136354878750920) (lf 136354878750920)) (node (lf 3342673) (lf 107758045659184) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7158066364012550996100) (lf 1143997877296545816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877763674276) (lf 9150485880549023481910) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1712209) (lf 134702523695130) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 8191264172823892541452) (lf 8523800631) (lf 8523800631))) (node (node (lf 385055) (lf 1035933476740448320) (lf 385055) (lf 385055)) (node (lf 9076626847213796245654) (lf 8265042170506912530496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909905947) (lf 138000118513706) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105569) (lf 7453232285785140805654) (lf 2105569) (lf 2105569))) (node (node (lf 1253401) (lf 9150593950447406153752) (lf 1253401) (lf 1253401)) (node (lf 15235326147) (lf 9150593986731289870426) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 134703731114058) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 8191246171619522560036) (lf 3211569) (lf 3211569))) (node (node (lf 6644129827) (lf 136354475212896) (lf 6644129827) (lf 6644129827)) (node (lf 58829979623499) (lf 134699570036748) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742765) (lf 101164197281800) (lf 7315742765) (lf 7315742765)) (node (lf 3277151) (lf 1071971072872398928) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221666949) (lf 15301927012) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 9150593966940080570422) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556937) (lf 137999715532836) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153058410315284664) (lf 936833394821169178) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1695903) (lf 1117012563684425818) (lf 1695903) (lf 1695903)) (node (lf 11585104751532957843482) (lf 9150593972437638709312) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832853197) (lf 16845045808) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 999881586957287446) (lf 3178761) (lf 3178761))) (node (node (lf 6107127827) (lf 12214288438) (lf 6107127827) (lf 6107127827)) (node (lf 125907840344261) (lf 9371981942711529554020) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 630578717843881992) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440955) (lf 101166210547750) (lf 3440955) (lf 3440955))) (node (node (lf 125905692565637) (lf 918828887084318764) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 134701181468708) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718439) (lf 1071931485487562760) (lf 17114718439) (lf 17114718439)) (node (lf 3408231) (lf 999907975236354118) (lf 3408231) (lf 3408231)))) (node (node (node (lf 9740205143287027277830) (lf 100059450884103) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 417811) (lf 981894675969933370) (lf 417811) (lf 417811)) (node (lf 14698569923) (lf 1103475378334548006) (lf 14698569923) (lf 14698569923)) (node (lf 2105565) (lf 93468421193770) (lf 2105565) (lf 2105565))) (node (node (lf 1204243) (lf 1144050654123114616) (lf 1204243) (lf 1204243)) (node (lf 106115691372719) (lf 981894677043822664) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321423) (lf 138003608961118) (lf 15101321423) (lf 15101321423)) (node (lf 3162391) (lf 909828290133966874) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 15435874362) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106405347334) (lf 1103473177297993736) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407143526599) (lf 8191029983444245594120) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342661) (lf 101166478983210) (lf 3342661) (lf 3342661))) (node (node (lf 819750800901554310) (lf 8486484153190006341676) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849485) (lf 138002669142096) (lf 121509793849485) (lf 121509793849485)) (node (lf 974931) (lf 1071938084570775564) (lf 974931) (lf 974931)) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 7527136373262611120182) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 1103496267982045206) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 101164465389580) (lf 2056371) (lf 2056371))) (node (node (lf 112711552835717) (lf 125351036928011) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015777091751) (lf 1144037459110920250) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120967257) (lf 1130534359494672422) (lf 8120967257) (lf 8120967257)) (node (lf 9445881521099734106334) (lf 111060607238218) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1237015) (lf 7527172385566955733016) (lf 1237015) (lf 1237015)) (node (lf 17248559295) (lf 9371954907919625748556) (lf 17248559295) (lf 17248559295)) (node (lf 15101321437) (lf 1103503967650562116) (lf 15101321437) (lf 15101321437)) (node (lf 3211559) (lf 90165859450916) (lf 3211559) (lf 3211559))) (node (node (lf 105563720712336) (lf 13691076684) (lf 105563720712336) (lf 105563720712336)) (node (lf 13490512069) (lf 1103512759717183496) (lf 13490512069) (lf 13490512069)) (node (lf 61030076801099) (lf 7305676339897124077576) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473749) (lf 122052099637296) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630585349) (lf 11543863340) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877763625100) (lf 918834386655871030) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750363153) (lf 1130512368456482842) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130743) (lf 765694409957523478) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187979) (lf 918844284475113544) (lf 1187979) (lf 1187979)) (node (lf 136902151184567) (lf 8265060184905422045248) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765696389844703002650) (lf 16443179056) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3187075) (lf 82469278056470) (lf 3187075) (lf 3187075))) (node (node (lf 10268893333) (lf 100067101294636) (lf 10268893333) (lf 10268893333)) (node (lf 14161633475) (lf 1035947768177016922) (lf 14161633475) (lf 14161633475)) (node (lf 1035953273856082082) (lf 1130534361910591562) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375413) (lf 8191291207615796346916) (lf 3375413) (lf 3375413))) (node (node (lf 15235063971) (lf 136354743648356) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 1130507969470382092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941733) (lf 8191210127429340741640) (lf 1941733) (lf 1941733)) (node (lf 3375457) (lf 909831584239665214) (lf 3375457) (lf 3375457)))) (node (node (node (lf 73735) (lf 1138794) (lf 73735) (lf 73735)) (node (lf 16040452263) (lf 9371981917422762115126) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556881) (lf 1130507971080994852) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007707) (lf 891802896105521188) (lf 1007707) (lf 1007707))) (node (node (lf 1140957193) (lf 123152416636939) (lf 1140957193) (lf 1140957193)) (node (lf 1564735) (lf 1116998268758081600) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 138004682096688) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293449) (lf 6272640667264605274138) (lf 3293449) (lf 3293449))) (node (node (lf 86871821664394) (lf 123157516910646) (lf 86871821664394) (lf 86871821664394)) (node (lf 918844288368394372) (lf 1144040757645885542) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029808136231) (lf 738671711876317192) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211583) (lf 855775194571587622) (lf 3211583) (lf 3211583))) (node (node (lf 125355399856260) (lf 1144008871808286764) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928551710733) (lf 16442884144) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114718383) (lf 738671712144752652) (lf 17114718383) (lf 17114718383)) (node (lf 3359083) (lf 1071971067906162768) (lf 3359083) (lf 3359083)))) (node (node (node (lf 900799099506311300) (lf 918834388870463542) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 100067571941522) (lf 109958276907066) (lf 100067571941522) (lf 100067571941522)) (node (lf 22817685572) (lf 134702523793446) (lf 22817685572) (lf 22817685572)) (node (lf 2007229) (lf 104465953882174) (lf 2007229) (lf 2007229))) (node (node (lf 10134659219) (lf 125354526933016) (lf 10134659219) (lf 10134659219)) (node (lf 140200686117023) (lf 8486511190180933402696) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202833862815) (lf 1130512370872401982) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293463) (lf 855768597501820954) (lf 3293463) (lf 3293463))) (node (node (lf 1302679) (lf 109964048269376) (lf 1302679) (lf 1302679)) (node (lf 15503794375) (lf 134699301601288) (lf 15503794375) (lf 15503794375)) (node (lf 135805189808295) (lf 6272631650169745866760) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260743) (lf 882798991359115306) (lf 3260743) (lf 3260743))) (node (node (lf 8486322024707295297670) (lf 9371954890327439704108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793800333) (lf 138003608666206) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007667) (lf 6272586616372495335436) (lf 1007667) (lf 1007667)) (lf 3375481))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 286725) (lf 286725)) (node (lf 90067113590792198824411146) (lf 1144008871808679980) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854107422429315212) (lf 1130494776001740822) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023669) (lf 7010501415318493364236) (lf 2023669) (lf 2023669))) (node (node (lf 221195) (lf 100064618692662) (lf 221195) (lf 221195)) (node (lf 1499191) (lf 1026932871938015290) (lf 1499191) (lf 1499191)) (node (lf 16577716423) (lf 1103489671985922086) (lf 16577716423) (lf 16577716423)) (node (lf 2089087) (lf 909831588266197054) (lf 2089087) (lf 2089087))) (node (node (lf 12013723795) (lf 8264916047727113371672) (lf 12013723795) (lf 12013723795)) (node (lf 1144019871287656606) (lf 9150611991234194735176) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 140202699612319) (lf 138001460691006) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277083) (lf 7453232293481722200100) (lf 3277083) (lf 3277083))) (node (node (lf 14966579355) (lf 12885770304) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 1130507969201946632) (lf 44535120453701) (lf 44535120453701)) (node (lf 2040039) (lf 7674584199774221926408) (lf 2040039) (lf 2040039)) (node (lf 3244363) (lf 114361557975088) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597575) (lf 1105931) (lf 1597575) (lf 1597575)) (node (lf 59926672416805) (lf 9371810780636921724982) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040730831) (lf 1130534358420930582) (lf 16040730831) (lf 16040730831)) (node (lf 2040053) (lf 909828289194442764) (lf 2040053) (lf 2040053))) (node (node (lf 918828891447050372) (lf 136347495383051) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015642841255) (lf 1117019159478976570) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769417) (lf 1103489672254357546) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249067257) (lf 7010456384819777716246) (lf 17249067257) (lf 17249067257))) (node (node (lf 10256632915856673923078) (lf 8265060162915189489688) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4765294659) (lf 9371981929517390020684) (lf 4765294659) (lf 4765294659)) (node (lf 17248821457) (lf 1103496271203270726) (lf 17248821457) (lf 17248821457)) (node (lf 3162411) (lf 101166076330020) (lf 3162411) (lf 3162411))) (node (node (lf 123158188458128) (lf 126458467762266) (lf 123158188458128) (lf 123158188458128)) (node (lf 14027399365) (lf 1130485979237498892) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133265261609002) (lf 909801896485978120) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3342681) (lf 936856486981271620) (lf 3342681) (lf 3342681)))) (node (node (node (lf 10000343173) (lf 1138746) (lf 10000343173) (lf 10000343173)) (node (lf 7449485359) (lf 8486484158687564480566) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632368042000) (lf 1130525562596212762) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577781943) (lf 738675011216506906) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302667) (lf 112159515033676) (lf 1302667) (lf 1302667)) (node (lf 1116998273120780440) (lf 8265123235300205346880) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122610245001371) (lf 134703462531120) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293443) (lf 8191210135125922136086) (lf 3293443) (lf 3293443))) (node (node (lf 101715094462601) (lf 119858310889516) (lf 101715094462601) (lf 101715094462601)) (node (lf 55530505183301) (lf 1026943867457142880) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603336999258325028) (lf 134705073340504) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522869) (lf 909818389160394790) (lf 3522869) (lf 3522869))) (node (node (lf 15235113123) (lf 139654620758136) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 1130517865075179532) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906480301) (lf 7674737322161552801800) (lf 15906480301) (lf 15906480301)) (node (lf 3375461) (lf 936856480538820676) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1237127) (lf 94561892663303) (lf 1237127) (lf 1237127)) (node (lf 1369121227842879504) (lf 918839882200645690) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101206673) (lf 1130514568150859812) (lf 15101206673) (lf 15101206673)) (node (lf 25502367852) (lf 101166211039270) (lf 25502367852) (lf 25502367852))) (node (node (lf 5436219409) (lf 1144039658134208523) (lf 5436219409) (lf 5436219409)) (node (lf 69823350956079) (lf 8486421118188385828936) (lf 69823350956079) (lf 69823350956079)) (node (lf 12913153249393756454942) (lf 138001998348358) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326221) (lf 7231889373497756303386) (lf 3326221) (lf 3326221))) (node (node (lf 19059130380) (lf 139650191573046) (lf 19059130380) (lf 19059130380)) (node (lf 1630279) (lf 134700107628552) (lf 1630279) (lf 1630279)) (node (lf 15504007367) (lf 909808497716707336) (lf 15504007367) (lf 15504007367)) (node (lf 3408193) (lf 936839987864404006) (lf 3408193) (lf 3408193))) (node (node (lf 10847144907794593103878) (lf 9150485875051465343020) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082885) (lf 138001461182526) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105583) (lf 855765302456598540) (lf 2105583) (lf 2105583)) (lf 3162479)))) (node (node (node (node (lf 548875) (lf 3375485) (lf 548875) (lf 548875)) (node (lf 783720904639398026) (lf 918834384642457654) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465223) (lf 134702523662358) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 6272640659568023879692) (lf 2007219) (lf 2007219))) (node (node (lf 1269899) (lf 105557411708939) (lf 1269899) (lf 1269899)) (node (lf 65425170161703) (lf 1026940568519524410) (lf 65425170161703) (lf 65425170161703)) (node (lf 135254830104774) (lf 1130514568285077542) (lf 135254830104774) (lf 135254830104774)) (node (lf 14093884496544902529118) (lf 936856484565352516) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7748434236364146507923) (lf 900803493190123544) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 1117002666804592712) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1130512371275055172) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 7305676355290286866468) (lf 3440925) (lf 3440925))) (node (node (lf 12953313433) (lf 119860189937736) (lf 12953313433) (lf 12953313433)) (node (lf 44535120453641) (lf 1130512367248523272) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876169) (lf 7231871349203642138632) (lf 1876169) (lf 1876169)) (node (lf 3178833) (lf 104459510726704) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335443) (lf 981868290979348504) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 8412616117599299239990) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 1103475377529241626) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 7453340366678639755276) (lf 8121147495) (lf 8121147495))) (node (node (lf 253963) (lf 139646432919563) (lf 253963) (lf 253963)) (node (lf 7010591510958326464662) (lf 1144050653250650170) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900407449987383320) (lf 1130514568553513002) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2105593) (lf 7453223278585886048278) (lf 2105593) (lf 2105593))) (node (node (lf 12282159251) (lf 9150566928849641881624) (lf 12282159251) (lf 12282159251)) (node (lf 13356277955) (lf 8412724223781565628506) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 1130525565549002822) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 882795692824231972) (lf 3309867) (lf 3309867))) (node (node (lf 2886000675) (lf 125359358771296) (lf 2886000675) (lf 2886000675)) (node (lf 936859236700815496) (lf 1130494775330652172) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941613) (lf 891813890416492552) (lf 1941613) (lf 1941613)) (node (lf 3490139) (lf 936859785516154954) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074117765) (lf 14630871130) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 8412724203990356328502) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573321) (lf 1103475378200330276) (lf 123709085573321) (lf 123709085573321)) (node (lf 25233924214) (lf 855768601528352794) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433735) (lf 1035947770123173978) (lf 1433735) (lf 1433735)) (node (lf 34638576050203) (lf 8412724209487914467392) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224362949183415074970) (lf 134704133701680) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3514795) (lf 8191264178321450680342) (lf 3514795) (lf 3514795))) (node (node (lf 828746454143238280) (lf 11543593004) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 112713432342723) (lf 1117015860944126048) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789605) (lf 666609719791681544) (lf 15369789605) (lf 15369789605)) (node (lf 3522871) (lf 891813892429758502) (lf 3522871) (lf 3522871))) (node (node (lf 6778298373) (lf 819749697295401004) (lf 6778298373) (lf 6778298373)) (node (lf 981896882577490058) (lf 1130525561656688652) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13503516619794991923246) (lf 936823495189987336) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506533) (lf 7674755370644922777670) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9739988966106397196292) (lf 94567328989228) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1466419) (lf 1116998268757737530) (lf 1466419) (lf 1466419)) (node (lf 1794259) (lf 1103503965503078436) (lf 1794259) (lf 1794259)) (node (lf 2056381) (lf 101166479474730) (lf 2056381) (lf 2056381))) (node (node (lf 1187977) (lf 136348770959466) (lf 1187977) (lf 1187977)) (node (lf 96111964126363120197550110) (lf 8265123239698251857992) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913288357382577569822) (lf 138002669437008) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3260687) (lf 909811792090628122) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 14630469690) (lf 2080595991) (lf 2080595991)) (node (lf 12027628456416746422278) (lf 1130488177992351752) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040911015) (lf 1071938084302340104) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 909820588183650346) (lf 3547567) (lf 3547567))) (node (node (lf 127005338427555) (lf 8412634126500250615852) (lf 127005338427555) (lf 127005338427555)) (node (lf 121509793849541) (lf 134703731605578) (lf 121509793849541) (lf 121509793849541)) (node (lf 140753462198480) (lf 936830095749414924) (lf 140753462198480) (lf 140753462198480)) (lf 3309935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95668988559498) (lf 1116992771199549494) (lf 95668988559498) (lf 95668988559498)) (node (lf 6375989323) (lf 1130512368188047382) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 7010528436916257636364) (lf 2023603) (lf 2023603))) (node (node (lf 5167751181) (lf 119852807700491) (lf 5167751181) (lf 5167751181)) (node (lf 105015777091763) (lf 1144034160575987770) (lf 105015777091763) (lf 105015777091763)) (node (lf 135254830006422) (lf 137999850078246) (lf 135254830006422) (lf 135254830006422)) (node (lf 141304358887615) (lf 108861583982662) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 83572884127876) (lf 83569997725720) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953575613) (lf 9371927886321861476428) (lf 12953575613) (lf 12953575613)) (node (lf 193520556818512) (lf 1130517868833275972) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195173) (lf 855774093315014692) (lf 3195173) (lf 3195173))) (node (node (lf 15100747921) (lf 136352864600136) (lf 15100747921) (lf 15100747921)) (node (lf 48933166948361) (lf 1130517864806744072) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030211084363) (lf 8191102041038283653128) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375445) (lf 108857557303344) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1089541) (lf 11543085063) (lf 1089541) (lf 1089541)) (node (lf 1062944631225090188) (lf 9371846809433940754486) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523156041) (lf 138001058578458) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986798647) (lf 8781559983183671934988) (lf 7986798647) (lf 7986798647))) (node (node (lf 647199) (lf 105560230330379) (lf 647199) (lf 647199)) (node (lf 9076653869361651826838) (lf 8412616123096857378880) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 1130525563669954602) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105537) (lf 7453250300183650320406) (lf 2105537) (lf 2105537))) (node (node (lf 48929945346057) (lf 1026904285038542872) (lf 48929945346057) (lf 48929945346057)) (node (lf 13624729795) (lf 8486529214475047567450) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 138002265997386) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 909817290588504100) (lf 3244337) (lf 3244337))) (node (node (lf 11208532131) (lf 139653010145376) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 137998104920076) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693645) (lf 1071957875511640072) (lf 7315693645) (lf 7315693645)) (node (lf 3293535) (lf 122058139484248) (lf 3293535) (lf 3293535)))) (node (node (node (lf 13221798021) (lf 15301959780) (lf 13221798021) (lf 13221798021)) (node (lf 12819226795) (lf 8486529194683838267446) (lf 12819226795) (lf 12819226795)) (node (lf 14027432137) (lf 134702523777060) (lf 14027432137) (lf 14027432137)) (node (lf 2056315) (lf 84672328171546) (lf 2056315) (lf 2056315))) (node (node (lf 1695919) (lf 1144034160575987719) (lf 1695919) (lf 1695919)) (node (lf 11585104749883086422042) (lf 9371954901322555981888) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305037) (lf 134705073340464) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 6272631660065350516762) (lf 3211529) (lf 3211529))) (node (node (lf 6107389979) (lf 105565330604086) (lf 6107389979) (lf 6107389979)) (node (lf 112713432342661) (lf 1117018059967381604) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 7453115184498247565320) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 999900283486847014) (lf 3473723) (lf 3473723))) (node (node (lf 94569074278532) (lf 981879282807029804) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921869) (lf 134701315686438) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 8781650052977196253192) (lf 16040911055) (lf 16040911055)) (node (lf 3424615) (lf 8191291228506517274698) (lf 3424615) (lf 3424615)))) (node (node (node (lf 110511187370117) (lf 100059450884107) (lf 110511187370117) (lf 110511187370117)) (node (lf 3959873587) (lf 1008916274136809530) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 1130496976098770982) (lf 14698569875) (lf 14698569875)) (node (lf 2105533) (lf 12349243440) (lf 2105533) (lf 2105533))) (node (node (lf 1812127763) (lf 100065759117336) (lf 1812127763) (lf 1812127763)) (node (lf 106115691372703) (lf 9150566955237920948296) (lf 106115691372703) (lf 106115691372703)) (node (lf 17114603743) (lf 134706147819630) (lf 17114603743) (lf 17114603743)) (node (lf 3211543) (lf 936849887898239002) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 868410) (lf 6375596055) (lf 6375596055)) (node (lf 12027736546106338197510) (lf 1130494775062216712) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 127008828350631) (lf 7453178234893030866952) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162439) (lf 7453340383171314171946) (lf 3162439) (lf 3162439))) (node (node (lf 1035923583015338118) (lf 8412724198492798189612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724033677) (lf 16442884184) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 6272568601973985820684) (lf 974899) (lf 974899)) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 59926672416811) (lf 8043645207327418089526) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449862223) (lf 1130517865746268182) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 855760899175481356) (lf 1859795) (lf 1859795))) (node (node (lf 774698310208405636) (lf 126450682773515) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015777091735) (lf 125351439925306) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288921) (lf 134701583302698) (lf 6510288921) (lf 6510288921)) (node (lf 9445881521099734106302) (lf 114359142121552) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 30238650343447) (lf 8265042148516679974936) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559225) (lf 1026932872340865100) (lf 12953559225) (lf 12953559225)) (node (lf 141302345490641) (lf 1130525565414785092) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227943) (lf 882806693040783396) (lf 3227943) (lf 3227943))) (node (node (lf 123155906756752) (lf 136353133035596) (lf 123155906756752) (lf 123155906756752)) (node (lf 110514274869385) (lf 1130534357481406472) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076801067) (lf 7453250292487068925960) (lf 61030076801067) (lf 61030076801067)) (node (lf 3490133) (lf 909831590682116158) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483134469) (lf 12214919222) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 9150503894947532996662) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 1103492969715548186) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783975) (lf 101165137297430) (lf 17114783975) (lf 17114783975))) (node (node (lf 1187975) (lf 1008916277022687304) (lf 1187975) (lf 1187975)) (node (lf 136901614297241) (lf 8412634137495366893632) (lf 136901614297241) (lf 136901614297241)) (node (lf 12765696389844702937114) (lf 16845832240) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195139) (lf 909828289865531414) (lf 3195139) (lf 3195139))) (node (node (lf 84122774184073) (lf 11543199788) (lf 84122774184073) (lf 84122774184073)) (node (lf 15235375299) (lf 9371981937213971415130) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 134704133767248) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 999889283538681892) (lf 3391797) (lf 3391797))) (node (node (lf 11476983971) (lf 139653278580836) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 1103490769752735756) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1941709) (lf 7305793433487435923464) (lf 1941709) (lf 1941709)) (node (lf 3408225) (lf 936853182003937342) (lf 3408225) (lf 3408225)))) (node (node (node (lf 188423) (lf 16644104312) (lf 188423) (lf 188423)) (node (lf 16040583343) (lf 1116992771199942710) (lf 16040583343) (lf 16040583343)) (node (lf 14027432081) (lf 1103489671851704356) (lf 14027432081) (lf 14027432081)) (node (lf 1007675) (lf 909817294615035940) (lf 1007675) (lf 1007675))) (node (node (lf 3288473613) (lf 123154631311456) (lf 3288473613) (lf 3288473613)) (node (lf 35738356244535) (lf 1144019866924957760) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701915) (lf 134702926594110) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326217) (lf 828753601236353050) (lf 3326217) (lf 3326217))) (node (node (lf 119857371897994) (lf 125356540198966) (lf 119857371897994) (lf 119857371897994)) (node (lf 8412634141899923931268) (lf 1144050653250650218) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 65427854647335) (lf 747678911131074568) (lf 65427854647335) (lf 65427854647335)) (node (lf 3277119) (lf 7674728331454972461094) (lf 3277119) (lf 3277119))) (node (node (lf 125355869642884) (lf 7527172396562072010796) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388872717) (lf 16845537328) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452495) (lf 747678911399510028) (lf 140203773452495) (lf 140203773452495)) (node (lf 3391851) (lf 1071978764487606360) (lf 3391851) (lf 3391851)))) (node (node (node (lf 900803497552822404) (lf 981884783653765174) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 20669939748) (lf 1117002666804314170) (lf 20669939748) (lf 20669939748)) (node (lf 22817734724) (lf 101166210834470) (lf 22817734724) (lf 22817734724)) (node (lf 1941725) (lf 108864000393286) (lf 1941725) (lf 1941725))) (node (node (lf 10403094675) (lf 10201415704) (lf 10403094675) (lf 10403094675)) (node (lf 140200551833775) (lf 1008916274808094792) (lf 140200551833775) (lf 140200551833775)) (node (lf 14967070927) (lf 1103492972131467326) (lf 14967070927) (lf 14967070927)) (node (lf 3326231) (lf 8191210137324945391642) (lf 3326231) (lf 3326231))) (node (node (lf 1564831) (lf 119859653066816) (lf 1564831) (lf 1564831)) (node (lf 15503777987) (lf 137997836484616) (lf 15503777987) (lf 15503777987)) (node (lf 9076870067985174806694) (lf 738665108900970504) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293511) (lf 891806190613872682) (lf 3293511) (lf 3293511))) (node (node (lf 1400875) (lf 1026915280154820652) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 138004682408046) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811091) (lf 693631311650439180) (lf 811091) (lf 811091)) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p34980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x328c6088cbf186e09340b780870816023430d861900be42bc07380e319de2e0c02284210846028c81683f70681445e618816f1811316665f911718b142a604690a8a22f086c651511590161bd2889c045013d44462d084b71351434e02f90d2a21f04d403c510d80de42ae05d90ab0da9442e12d806922130a740fa5107803e441a383c7ed0e0d441e337866b04b6023487f8235220b03ac04f51038cc208044bd85cb12e94406330894f12a6172c4a650ff837e085a1afc39b06bd43f60a384948d9b0a1c18790f483bf1b340ef866f0cd608d412b90d519f143be12180610cc202ec85786ed061e1b14182871f050e0792366c17f2172312487781df045632ec67c8319217a309c0b786cca1f705bc09050f984b60ad287bc58503b943d6132904303c943ce405871aa1e3019403c50efa1d6077a876c80d0e0543ae337866b21d308e411e90e78122095c87150e5847a438e0dc8216a1c3202c3bb50df881e018c0b990dd81761bb436290db8ef60dba86cc0bb0e06435e40686ea83bf077c67c4205840a1bc2851c61d0c22019c03482b52145077e0ef90d58cc205fc18c8308a1a703dc868c0bb0dda433e36286f9024543360c28a0683bf077c8138cbb0186032466e821b043a31cc5e890cb809e027a863c0fd02651bee37d87ed0e4142fe090806f213f1bd440586d4a13701ec1d1848ea04f024485f4a0187da0f32366c6cd01ea03dc84f48398126409a366c05f0cc20c141848287047e096c0948c9d0dfa06bc102c1e504071b2439141df8cc6186c30889472136077c0c681851a9a312425b8d3d209212620efd09b129e24fc41e90bf1976080c10286cd129616c42978837107220ec33189470cc2254c0ef861d0c220b74500830506120a1c061825b193a0ad466e81e50e3e1b1437690c70176037c0718bd1173e43260a6804500f1431e32b90a7076e1a542d290c59042430e40987dea13724fc41e8663128e0624858909aa1831c8c05d86c90de142c633190b0a17f095c10950bb9ffa35320efd0bb189205bc61390bd19f107660ec801f03bd42f6330829f06320c1285dc16d2173198c85bc08f02bd42d604790b0a16706bc0f250b1820a058a857c265215b02ec39990ab90161ba2854c04d013d429e331841b082e429669890491a79428e33080cd019e0c32293c61b0a4d428633080c101860c32366c6cd0cc20c14500c31919f101fe032807e8fa718b484286908d9b1f4c2c686cd14091f5e010803303ad1b363e9858f1a9619844f38a090b02280431985312142208c36687d70ac20e441c68389173e351469183a980960ea2850c6611412195c16e8690a13f281c62450958d221b4e40e86d3101f203c33347d3a12a1f4a84ec0ef00f1281e3318a03811e058a3e9c2dd0cc2195c30d86111fd6281c84e89e90b0a280c298862f0c9e1ff436987d30ac20d9c24a509d8942352a84dc15718913fae3168feaa133186c3088383085e124a84bc42f0a51425614f8cf8a12718b432743078c36184424a4305860e034c18250918d52175434f474f8c920aec096827905651b46368874ea0d341a43a841c38382070c31246cf88f61e7c32886cf100d4216842881ca11f04b415a508d8c5e1932845c15702c941be316906ea1131ffc843c8130e7d421636987fd0ca1420e07981a2a10310d42f750718cce145c8388810a0ff207436987bd0a2941f631e86270d660af432a507b8c5a194283cc1bd006941de0dc804f03b541d631a86928ecb1d94188507386220a543b28749903e1d22838c8130f7d41be32c8692a0db18c432747418e820c443668768a0d72074834c81f0e79419e14090298cce40a43a0506584e20a02831c46d08f541862df86848ff31fe4302505f88be17ba82ec70f0f37200c3cd505b8cc218e434f50598f2e1ea640f87a88e9b1b343a68294a0af414431250558e1e414e4018740a0a300bc018853c841f095c107504f8a26200440187c0a09b0074018835ca0971224240810ea00b0cdc8025049812610a419b83d0a08f044401781dca08b099c821c71b2083202c399503f8cc21ab481ec2d90d0940ee06280d5033d40e60358645070540de03280ef029201ea000c009000a0004207838d06de048c81ac77d20671fb437d503180d610a4817c3830ae3159c2b88624a05b032c0688034a057199c3e59029900620520dec1bb037a1892248c645092201ac2148382a04f10ac1e8502582960442811c0ef02fa050c0ce50218866036280fc4d708094076309861f0925406e2068442a033137c28b501781de01940a68078a02b052c08d5013827a03f408941a789ae10220d0c1a701820682808c065075a01f2807c0d3034540363308aaca01701941d5807ca0131ddc803c80b0f1d401604984290791149e3088492892f125c30a84908a3f149c29286848a37147c28d8684a0072e4c25b8b9aa00306040ce819f0d7214743424ff981260cc47fc4fff884601ac1cd832f07050ea603280f1075201f27fec1810a423fee212850c9ff30f9c21083c89fef19741da85b31feb12ec33387a91fe7207c4074ff184b2084a2d4c65d0b660ed42d44fef8c9e15143ff87c990261f227f6c61b0c1a171c231c4d70d09113e227846301b13fae32786910ffa3fa640f881c9fcf129c3294fe58c6219427f1c5f704fd3f860df825503f9) (ReplayFast.packedGroup 6 0x9cc140500392ee195c801500d861e46f48dd900c8e4f1c9c8208264a37f06bc8b1d163216546f633091bd05be0bac56f51bd8cc229841718a22a3770b9450a51b988b617ba8dbd0b305ca09aa8dac27304fd46ce68084191a1546c60c2830ca35f05ec85c50b1830642c28cac0ff02c1450e13b82eb05a5440607590a8a00709cc169481d903e207483741e18cc207840ef8953129e44048ca89510c5a16044a585b10a5e400a866cc310b423102801c663128e24fc32b827308da1b4a41ec0ef028601e241bd00316dd0786813817f0c221874330825f061a078486682b52162446c8c48309061e428c3318953127e251c41e8837235e178c06c855701b6066c8a1850d09c6055c62351af881610b42138433235a42bc0738d431a6612dc62151ad82b2139462350cd84be19840bf830d03c2428c81382ad0ade178c0fb840b084e10cc01790cd22364484330830d055a0c241878c1100be328c677824101ce42ba8cfc42701b14626120824318ed45f6219850ca263017c65b913102ee04a2877c66103120a7c18650c981d2444a0f0c1e121de43220f0c1e121df097c86a504580ce06248be4c5184be090c0308661035e43bc20585e30aae411489f41e198a246240f05193884217ba8c4c16d22f145f614f8132a2f305348c9509d829a427285ec273231107864a78c5103be409c85e81e122f2445a0f0c24303c2018433186190c221684880855722b715fc824915a98a3467c62881df0486078403086630c321844880894f107615fc2e6904922da05348be51ab8176435c39451a990161c9a628c66112a52eb66288bad1765469e3358669210146960748078a343019407883ad01011b163318caf209232aa35ec061048e02ec37686c50e3e1ba435e87332341468e04882570426085c10c81a921dd468633090b3050e0c14187826aa33f05fc86a8319018606728cec061216607a42ae8caaa337441c85951998ff61c7a8cbc0e301be2d928bec0e322fa16845c951958b0e4402628c225043a31428c9c319231b03bc0ce51858ff61b6289cc663172641245c750c9a17a2eec89c90c90cd619a43318661180e46140bb9123193544e60418087011230b463b81852271432606d80e316ee019486451859776301c8c281df231a091c3308319060a0a1c895519180be048a8c7c5a1191d46363318419083a323c8248c8aa257017c89550c981c6037c5bb90c9175d461607a80f72309462e07380baa31309fc83482d2a30f207c3a85185a19a30b28c1c0d506192f06331809320920f345e083ed1a51460613f917fa112193a8bed02701b6039c07180df19622dec5d9817f063201940a6804500f60234051917b88aa06928bcc185217145de394912d04cd2eb610d8baca06f011c81b51758e7e09fa8b9c6610c3a18440bf90d5056a0c328b8cc8f0aba34928b7d12f01311b8e40686e2a2db42b4133516b850e42ca7f9c663185a31042ae904918791b4e30286671fe61fd2349c6d30d2545a6369906ea2cf34a42448d42a2bf2f042448bcea143022c8af8061091232dc3308173214202ec85786ed061e1b14182871f050e07a28afc06701b6039c07180df19622dec8af8bb2a14306242448cb7096e05cc045806104321b0405d80db01c6037c5bd911317651b0610c808b00c2198437586ed0d821b143c2871f03d2079c143801521420c341dd80c907a6025c0528bb2a2cb022403081af227e458e104871d22c32034394515f828601141d1807aa20f441c38f515d80c244fa8adcc8f172644fc0719044a2b31ba440586e0a2af0144051515581be454e1128266a22702348894a018842280288ec419083a3492365c0bb0d961bca364c71b0e461af436486d50efe44728a8c6ed0175453e05d86e90dda1af436286d50ef6447688e8072a29b0c9c05d83710dda452e3fd877aa2870624858866106120c34187828704d61ccc35e86e90e3602ec0f49142a2931c8c3dc877ea28f1ce4133514580c2018c645514382b230b28a0d0bd19e944fe0d781e6a27b157489d4a01811a198c500513b86560dda89cca0704ae00bc10b513780c2079485981a91942095c10b51358cc6106420e90f7999a412466450b1811e42c262cd0491a5d2eee62c90eb204e43dc5dd8ca2a26303d407b90cd1861449e61e904918812eee89381df18b243dc875825b0cc205fc1868287055a44c45dd513380de0014090501180924042898cc1100d244c40b780f700be037c10e824d011244cc89a80d9081644aa89ac66b0cd203cc2f75133812621bc2d08ceaa26342e461b512f8dc644b64068734a24f43dc65f51098126108406c50f784b6435262cc25b00d231640db910902fe43da87fd0ff017544963fd86f8a20f1fec37650ff8dde40cc09050f784b603ac62c81b7009e023487f806903be1984184830d01b20c3c15690b9220e086488d81f7224a32fc0db80690ae643dc8938c10a25702ec37691298d8a1be4094512780be102c30d8611224e109424c5127848e446485747398d921ce2892cc1102de30da891cffd0bdd448688f8c4702ee300288fc16f02e6309288ec00906e143de87b807ca237021c0448c30a233039c0718b96a20f06dc02781d698b3096c04690ff00d2077c337866b0cc2187430d8235220e05fc184830d061e0a7415680eb01b242e4854810f18b2)) (q (ReplayFast.packedGroup 6 0x498c82483cd07a20f4c192833124de33446948d1701c6106c01e838b24b3496405d526f82e6021c02e80e50822437c05d8d0f0dd20e54934c80b0f1e1102931c05d0cae34cc6668c8f01ca10440d780bb21821ba437586ed101620343fd87330e521c7c133820d03ca16d4298922ea4bf45cc12c80cf096e05cc92f51738bd245ca902c66324dd45ce293866d0cc619ac93891730126498a8b9c66124e2178c90284b71a0249a42b79172a4e3481425b86110c3610c42169269093148162f49204a4df024c935c3d1004e49aa933c091042e009493352058a4e19b4331866b240a024c2169263879a0f440139278a40b498c1259271096e05cc0ab808700ba19849268d3301ca104405d86e90dd61bb4405880d0ff61e3c394877b0e3e48142f1855724ee34949048c8f051a06bc0f552059a66104407280cb01a24812931c4b702e6021c331926324de024c216802707a149c625b81570a4e19bc335806724e2109c933926b195e333407980d9011a2f1411c821d10d149ae331809324d60f32933c66f0cd60244109821701b206e4933527180ce055c293866d0cc619ac937824b24e2024c21683cd07a249e606c833101d61022938c4b702e6021c02e86611a66039420880bb0dda1fec3bd92710bc6155c93b856d1a4949de208927580ba0e3c1ba5271810e12dc69980e502e6017420880bb0dda1fec3bd86eb101a1ca4374880b0f1e019c0659205818a10c4692838f240a49c4103527380260dba902c05d035200540d78371240a323a938c66d0cd60864938809f014a01441ff52719a66104433686610cd610145e28097151a137c21f526f896e05cc043926324ca497e92f86c4a4c734cc65784110122473410b925d0352498a936d0ef19e949a6680825f24d1081610280baa4d7117c06c5269a1de33aa933c0ed047949960488259042e00cc331842d07a1498e02e86611a4a34cc647843101ca104412785e324c3155c860525f883612dc04385270cda198c335925d012610b41e683d100660c94198840924be03ac86f80d904b232c292ec05d195e34cc04891cd04b2039492e50df810e03941c790dea4bf08fc12282171941497610b838f191e06e41278c6724b702ec01d92598dda46140395257979e28046a1525597a228046a25253984e342c07b82cf02b549466098c1b249f0ee490346f38de602ea344c2cf0367195c33085a109720ee4556820b041a0ef434481b2a49b309425b8c1aa4971b1420c8cbaa14b198c85252498cc633f46849049096e3402923c68d09dd49161e983cca48716040ee50cd82be433462452078b420f020dac24b240d06ce0da81b30b761b4a904c66124110ee612582cf002600540ad83b90419453e02e914ea3930c9419891c906dd0a4610d89dc85170a4414586d2a23b447469884151a79490610d8ca4a47f1ba405d523da4160914652452782fa149a91dd11b186206bc86051278cc6105c20d9126a47315b46645237a46e09441298c84a46f32741278d0a98b3316469c52358432099a911c6d5244548ce34684b709dd48c63318661194a32bc34684b7167d48be14782890da548b62d08a928a4f060429350c1a182079a915c16d243907a691281e8a4531684652522784362ef48658c5ca44b410c135522387060e14039522190261fde3fb8604a43f079490ec7230f721bf4094521b85c625528ffc6630cc247fc16f82e5152d48663318661143e2b341758a68a42f017401d806ea42b0b3c1775213a30a1cda908d0ab00e9483e1cb8d06a41b155c2f1520b8496090466152098af6178a903c253197548162ab81f6a4071a342e952018ade178a85fc05d22661ee439181e50022001c85f513380ba1b7437e9132a14f107c8535107a20e07a28ffc6630cc229341718a10a3fb1fb43af51fb81761ba4405873304d547e6661828d1819435e8068a6c8d7f005c05d90d70d7d47de378820723eb1ee439751f398aa3284871c09121c547c662482cf197547be18c82cc8ee71fec3b9502580a640928f6c1b9047147ae07e9044a3d31d8c3c05159a2b202ea8f3c04f045606e40eb51e58dd602ea8f1cca1059e330a8f0c0912399477e8e78312a21706dc88551dda30a1b92090c0f70241476e1678206a3b302241035175902645d28ebc66f0cd608f23a9c8130ea540560299014a3ab1ffc39fc8130e7e41028e9c14900f147460298110a39f20043b446cb8d961e528e6c1bf04aa085a8e5c7ff212547261c58c3aa38f42c429346c78f721b1a8e2c64f2387199c3ff88131021470630891bd8c36123a8cac08f2329433e13990cf050146ee8bf8280a19f1d1c3b790039012424a367c46d094a1b3a3d5c2090ea3433c395465190261eaa15ed1250e55057e4bb815f130e19844e282e30622400c3b3415f857a057c61c8319186d057e331885d02bd0af63a8811d12ee198c33089c510ba187430882dd05d6258c15982bb057a270c0af86509003200c400465192ee09cc33089c50c5a19bc32b866b186646ec32887ff10261cfc3a9827f05ae072c10d81ff046a253a8ddc4a511fd304637880ba8ea325dc13987510501057e0bd815e8ea3304433089c512ee09cc32b873d103e1d4416982e3130e450c4b187470ede202415e82bb138623fc31684a50ca1304660890b1186d1e664098798a007204c3a99002a083) (q (ReplayFast.packedGroup 6 0x2ec37687fb0e3e1dec1b391c1191e45c40f3801506ed4706043805d01761bb43fd877b0656156c8e0836ea5030244374880b0daa017410b81b9189a00ec03991c18722325a2adc32b00ba02ec37687fb0ef6156a89ec253010e05c402e80bb0dda1fec3bd8caf18ee44f46558489238144f602e913ca4fb05548a082dd0c3a184465d8d3d0122473464e927d223a0edc24482b9184e0a340ab8a14a4fb32ec04891cd193a0b7491b8171010e017405d86ed0ff61dec93e8d3109121564613527d865649f493fc3911a9549f602e836ea2831984219914124f709749005141886605c4922914124de12248de8c77196a302493cc13724e30a3485f526fa4ba349420685e91a51497620a840f24af17a46995245848a093c63d5141886605c4043805d0cc202ec37687fb0ef61c7c8a0922f195646b412c920ca45f10cc0b88087091246f463b91c18ab230228dec66104b215b42f151ad80ba322c655809104b2085c0d481e6a2831984219805d18e20cac1bb836f0aae0e442f18259196931c62f4925c8ab303dc145c28d225505563318155051615648248d2f18e246f468f8d09235a450488f51ad9a9a46b4126841d010e01740d7855d2181347e8de808702e2347a8dec0dd01ca495a68fcd4d049a198c8248d2f083a024c02e80bb0dd2202c3708cd9234e350c500842122622f3a638c155051635343318559209234bc20e8093010e32dc8e68c9b04a2157463886891a1205c468f4c71851631c268fcd1f0cc641248a78d2e9a3f198c8248d2f07160e3c68f8ff91a851566145855918e3038c66c4aa58aba2a922acc1550516353469c84190ab234243448cb70b4231c48d6cbbb193531c60aa828b1a9a1a2465b808702a2198466c89c50d7a46b44bb46898a4e01743308091239a095c8138c9b042e0c34184821904a206a4143830f03ca1c6c405873304ca33622acc1550516353420c808700ba05c412980bb0dd6203438187290f0a15648f08689196d15660aa828b1a9a1064043817100ba094c05d86eb101a1ca464d8559196e168416781af041915661458c9b02aa353420c808702e2017425c855919b1156e2ae83768ab3024412980bb0dda1fec38f865722da086410a81a9037243040f28c710ab6156414482270da544c610e924505e143be01d80729a170c341568498915b077c685459f8df2149c330830d050e44c460490ef19450a2e3088663051641248de44b580ba34c4691803d071601ca178c03901310a2e25b8155214e05cc0438d3d115a4704657828b1a02096c93b9270851712dc8e08caf115a08fc06181551a7a12d48538173010e149c02e86570cc20b3c3468aad0b32167c66680e301761bbc3f6875f0f6a0bcc178830f19d60a2c9268145034a143c27651c182aa429c0438173115a08fc02e84b7199a038c05d86e910161b5406491cd1a7a095c680868d24de40242ab91711ffe344c01e8073072e34da804c0bb0de21ee43f785d2915b49bc0aa84b71a7a12d48538173010e149c02e9009195e09348e088ad1a0249dc05d86eb0dda1bbc40687fb0fda1ca438f875f177648ba456ccaf0cc20b3c34688b1115a488e07980d8a38349bc21191c0a013055425b8d3d214e05cc04392772012488a93bc0e3199949c664786bd199949be0aa926d8cd219ac2f7522f849a149c3308c8f245e3404186828721bd48be64781af049a05cc0438657059e1a34103820d05e616d42cf922ea447017404891cd042e323c0128033035206e41288c67017600ec37490c11016155c9119170a1bf0174859500981a2032c0aa84b71a7a429c0b980870a4e017433091cd042e323c01781a90372094463380bb00761ba4376880b0ff61b5438f806f03ca04d41438133061a49341468d0082ab021c293805d0cc6055c86f81550126412421683cd24ca0f4469783d3196e0c941988d1f007a0e2c8048d4314022f3c06e9249047e097466c8c9b043a06bc103807324d746143955249812610b4331926aa013021c02e80e5081e087c11f825f1a1205c492c421f881e039433085e30aae1104804926282ab17a486f8d390972055c043805d0cae350c072840d02aa08fc12e825f04b2336464d8d09196e06bc0b880bb0dd61bb440687fb0e521c7c8b6820d2166087c2d1922e82ab437c69c8d43081a0394293805d0cc205549248cb724da02d40b8911f1a120c341848287055a0c3c66c9225193549b633085e30aae437c69c926f24da497e206805d0656497a936c56d1a5d498e02e925f871e0dc2924d0df1a860394043805d012247341098c9b04323364121815322d9055686f8d391a86032c06284311a5e0cac1c792491a12055465b925f24da447a912d2252165497e1c790df1a7203940ab808700ba498c206925ea4df34e420680e5010e01743bd87fb0dda02ec931c24119b105566a180e5010e017410b81a9037231c401d80730daa202c35d8155002d492686f84311a5e0e3c06280cb081a03940ab808700ba05c49248cb70496497e05d86e90dd6202c406878f0e5211041e983b507aa0f5c1058d1f179e455e10c9156a49301748e68217193606e4127925b18e1437e2f490dea2e7038c06e8bb6a1bf45cc12f823f01ae032425b866324be49246808d0307a20c9486f525fa2e6097411f80d7019212d425b817302ae021c02e866324be) (ReplayFast.packedGroup 6 0x48420acc1551a6e06d48d3815920362eec39d415982aa198c33081591ffa49b239dc6630cc249220acd1a70cc6149c69b81b50f02056420a873b07220e2c3ef8d0701260f4412f8331240a345a39dcd37234e05543318661036a49543c0852700ba19842f185570bd2340c668925706120dcc187873a8f0317a4649824319a105668d386610a4e34dc0da805d02b20e44683825f0612178c18785570bd2495c66883770e771e0413587630e75495e192832b23f234ca0acd1a71a6e021c02e8159241302ec37486ed10161fec36a877b06de00240394159836a0554331866102b2482492ac25f24933ff468152098cc2178c2c4896aa34f198c0aa86610a4e34dc286850f036a469c8b7c38f081e01748b7825f1a820dbc192832b23f234028b8c2ad061945be20786610bc6155c8b74c97883a0d9c02e8c97064a0cac8fc91710fbe0dd28fcc6632383024c1e850a3a146036264bc41d00ba0dbc1bb83910aba325a8b7cd4106e93fd61b78d418eee202c3c784449a6f0554334866b084a10cc2f74d1b81761bb43fd877b071e343e195836e980b091c1288c7a836b05540da871b81c603941964447884a10bc694432d8cc619847fe8cd083671c0c3948785036506d619681b5088d157e330841324f64292223c0930cc6055421583d10662412468786610a4e143428783cd07a63fd401e805d072a01cc36c87fb0f26111a0dac55f02aa1984196842b036a10742078c0524f61aee049866308560f4419883250062009c33085270a1a0f3422d824b010e149c02e8c931a2e06bc01e838b00e61b5440586bb0e36005c85980f7050e2fd460f8133028233ba602c66302aa19847fe8d448abf198c0aa86610a4e0cb4215850d0a1e024c1e88331064a0f341e99049036a092c0b8808700ba02ec37486ed10161fec370878f0ef6157c687803d1992245c5e0821d0131245e1ca843e8abf01741b783b387220e2c68d432d836a05c40aa86630cc20cb4205855f076634942448c1b1a6e04dc48b8a891a7a104c8fc4a8984ba482248bcc1b049649c464743b382aa06d4196855f0cc61984293840b0a1a0b3c20c840d07660edc5448917180a116c6a24c0584ba301248bc6630cc2149c205850d05ba136c331861d0c22198487784890572403453681991ffa245c64481371a8143be33186611feb3ff46944c058cc2178c22d856d1a51157e1b38415081e495c88e432d836a092c0b88155010e017405d86eb0dda20343fd87030e521e1437c832d0abe06cc6928489183603dc09181371a6d157e19681b50496021c0b8805d01761bb43fd86f902aa157c602901b180e3fd42ac8d250912306a80dc66124f5301602e8c0501ee048c09b8d4a9feb198c0aa86610a4e157c286850f036a092c043817100ba02ec37687fb0df21bac40687290dd2202c3c782cf09b6301c0d7820d076a1564602901b0bd232268b38c1e984f01749304c059a621224613455982e2021c2ac455f885e10cc698432d836a092c043817100ba02ec37687fb0ef61bac40687850e521c0c167815509b6195c2af81b30fbe0cb41b747df872234da196c729010e0054196820d0b323fd20d9c2cf049605c404381b28abf0554330855f0fbe34f4219927a8fbf06d4125808702e2017405d86ed0ff61dec375880d0e521c0c1dc916f04ba43ba2afc1b50496021c0b8805d01761bb43fd871f0dd6203439482cf02aa136c32b8661180a323c0d7820d040e44fc2da85310b4a157c3ef881310421a3c4bd4c05836a092c043817100ba02ec37687fb0ef61bac40687290e0607fc16e815507723014644826106de0e442f48d40a2df06d4125808702e2017405d86ed0ff61dec375880d0e521c0c0aa83b9180a3222877d27f06dd322602e866119120dbc1bb83910aae178c6a54c89884a10cc6a24c0580ba43ba0dac17102aa021c3318c050762024c824842b079a0f441e98033066206d460b9265042a086464490a51992343c209803d178245bc9434c898cc6412420e840f1a46495425a803d23ba026260bc6630cc20ec4362840f1ffa32c20dac6630856024c1e88331064a009c82482dd00ba06d48e69265246e02ec37486ed10161fec36a877b096a322460b8c8a991301741b783770716157464441b58cc61984293842b0a1a143c04983d106620c941e683d3076201743628ca923820e2c3bb877b10161fec3c786ed087e02ec658823f249206d2602c1550cc6198493e8c05082610648fccffd1a65301693e825302e20554043805d01761bb43fd877b0df230148f08caf23f24a0e6558489181203dc0918137196947e68f0832b238301741b78391196943be1c7836e980b49f40aa913d238205540b88253010e017405d86ed0ff61be46028c0780ba322c2448c0701ee048c09b8c96980b0244129805d01761bb43fd86f90dd2202c39982dd2506033c60b848918c6301484cd2350429301637687fb0e3e1ba440586d500ba00cc0d481b903ce07942ab828d213230141c290ee98c701748fc8cd5181a04dc0934c1781221bb43fd871f0dd2202c39986d504a6149c02e8cc9250e086410a802f035206e40f28c63050e0a3490b8c17026a04ca943c25304cd4a0e04885270cde19ac1098217043200940dc823d250610bc942c0eb01b14a0e374880b0e66094c1338cc8a383094c043817100ba)))) (q (q (ReplayFast.packedGroup 6 0x1fb438187290f0a1be43da81b519921e0407d91e1249e328207dccc319ba05c40aa8c7b01f6491c66c41b5998605c4043805d03d2337412980bb0dda1fec3bd80f902aa06d48f08ca104da0e4466a41b599ba33440da8425192d07a607c85e919a103e60aa86630c3a184407c840b0172103c209840d0e3642942af81e918c641242448d01191e309c8a04c638826103c20690a50e3605543318cfd1a4a499492d8c16984f0ae460d87f7859e0a3450847818cc643da07cc4350cd219ac07c85ee8d17021c02e80bb0dd620343c28155006e00240038039077605645e883d30432029a0acc08700ba02ec37687fb0e3e055485781e5050e47fa07dc48918c503e60ac85270cc203e412f830d01f6406c14e8ce681f703ec34581e92312090c8de8c8a8d17149c330825f061a0a1c043805d086610c46458d2f048605cc8d180bb233632aa07dccc9086246f454481e921be328207cc15902aa021c02e86630cae19843c080f923c2406c91e8433085a10c491c8d251a5e33f43458caa81f3056407c817102de48e467e8489182503e60ac87810fee021c02e866101f233f464291bd048632940d78c270bc60324061916d0432087491340f982b21e042e48155010e017433186570cc2091405d86eb101a1c0c65482cf15262a5c0ad801101f603e46858a910a6218cc2b092210fa9342e2b68c27191532a6043805d02b21e0412280bb0dda1fec38f87f71a1e32ac685806b0ada0e141ca8383065e32a2687c66104b246f42f1855723591fde0aa808700ba032c06b8433086248e46458cfd049e02ec37486ed10161fec399871f22da09ac10c91ff04260a1c8598caa8f0317240aa808700ba198c32b8661198633240b89049086246f46668a891942478c63d9245035e2a4c54b8c270176168c54886eb0c6620342b087030faa056c40980fb01f21fda0acc4350cd219ac0ac85ee836b0d9c30886190afe198c3308cc318f6337466c868d0aba2cfa0acc1b5071e055433186570cc217240ac82dd04be178c2c4858715f23fac57b4159836a406c29386630cc205640b892390a1a143c8b74159871e021c02e815924164822136c08700ba482c05d86ed0ff61dec375880d0e0607fc0aa91e30f0105661368159248a090c642415984da06d41c7808700ba198405d8d0b24ca096490681589a17021c02e80bb0dda1fec38f86eb101a1c0c374880b0e661b540aa8c77194a01cc002800702b6079416f826a84db330c650926524c106d621a86690cd617bc13680d70a4e198421981b5247245c488f41b5886609b406b83670a4e1844330861b1a1610b4043805d226e482c05d86ed0ff61dec1c7805d036a343c6805137885a09b48f0838f24e509b621a86690cd609b42f74c05a46e30140ef426d81ae149c02e8661086609b405a81732472326c66c8309061a0c3c1438c4d244a32da626c0d70196085c10981a9043243d2136c26d03fe31348c490df849231ea626c26d0a4e198406b9157061a0a1c216808700ba02ec37687fb0e3e313486f8c8e989b021c02e8d1a84db035c293866122ae0c24187842d01960e3c043805d23f6085c10981b9043244dc8f98243189a00ec03986d90ff61cdc13651f381ae017466691f3065600ec93dc0730daa202c3bb836ea26f035c06585270cc20c2418791fb0426086402e80bb0dda1fec38f90af0a4e198406b830d050e032c89b8c7aa3f701746508c77048647ea92dc2cf12dd455e21680d701960e3c043805d22ae49ec10b81b924c232146618c5d0486496a930c38f010e01749229260a2af10b406280cb071e021c02e920b01761ba4405878f088206d41e98d0119860f5c1ea916d177a455c67d527b885a49ce043805d194232941229261836a02ea223c44724c249cc93d927f24fa48b293fcd03084633f293ec6630cc20b3c3468a96a4f749846a284231a6149ce65884231955498621384311a51495e05d8c710dd51a2e167868aa4ab0174941522d8cc634bc65b8d4d20920b3c9168d389a3f05540438d4d196e347c9248d3899cf10c467352498656481a69bc05502251a2e5498a970176166c2d1868b0dd620343818d3702b548e60b881731a11056637687fb0ef61bac406870324be498c0ac8d00a453001c03746898d1232da883d1070175484612490b2a40b198c048922911a534de07d80f90da5345e3bc8c71901a1e123efc09307991e06939815a8e37198c208840d18b11af602e80bb0dd2202c36a8073000e43020dac05d0dd61bb440687fb0e061dec1b7815982e2055404380130656056c1678c7082ab055438d86611a6e05643ef825b24022eea0acc78102b2198c0aa866109b648140da8ffd010e198c6498cd11a523224824816f1a66106435e91a3196106d690285c902b206d43318cfd1a2e41248d952058f02056469b81b5115a1f7c8d38c9319a2090c0f451a78bd222b23efc155036a1cec3c0cd37036a1e0480d88ad08262eec66182470fbd1e0621a86690cd61e042f74d17a46e1f7e0ac8155036a021c02e8cfd0912304c68380f702de04dc868478182b234dc3308781047e178c2b692390486322a3c0c1b51a6e056433181e919fa1e04824840d1a0107a6293805d0cc2097c184830d0bc60c3c14385570ada48e40f48c8a8f0305640aa81b5010e017467e84891826341c0b781370732) (ReplayFast.packedGroup 6 0x1b407180e501f2198c330832d1986337466c868d135903e603680e501c60554293866301f2109c0ac925b198503e603680b981ca038c668406d82aa149c07d840b0172167c07c81df17761a24360841d04da01b492540f98bd203e407d859f088e102c05b8155010e198c668901b192631444b782011351111e2e482dd0816149c0ac91a7088d167e07d81550cc619842cf86bb214e1b0445682cf15262a5c2e690ba915b03ec35d90a701f2198c8d988ad1a12412420e90ee8d7717a435d4895843a275a35dc59f01f6102c07c81550cc618743088d0320360b3c64986bb1a52412469984171912459c14682b914211aee07d840b203603e420a841b1a661aec6a146c5a3fe48622cfc0fb0cc619842cf90a70d821b1420e84191ffa198c62c46c58cc6198485d46c181f6429c07c86631a8a350c20e841921de41246994689a26a33722cfc0fb096a32942cf86c50762105c8a08cb68b3f106c92e8c17196d12d62059265237a49ba0acccd11942096493340fb82aa03ec0ac84b503be2eec602859f00db017403686630c321844330896f135a26a42e582010b42456c4d3459f82b212d45dd8c0503be03ec07c8155010e0544293805d0cc618643088661088e167c1368c77135a26a42e589a70afe0d9c36290a1222e02ec360916c8b3f03e407d8159088e12d45dd8c0503be021c02e84250b3e02ec0b986888b3f149c330815901ae0c341438309061e03e407d84470846109425a8bbb180a1bb43fd859f0f0a2cfc645478580ba3132223ccb104ae111a25ac15901f603e4293866104be0c3425a82410f0a17a4143808719260ab460f80f702de44aa3c2c0fb096a0904293866102b21e0612f830d050e0c24187868b80ba489225ac15904be03ec07c85e9088f149c330830d050e0c24187805d196202448e69027042e324c10c81a9048643d20acc0fb01f20554043805d0cc607a40ac91e1247a02ec375880d0e061ca43c284b50d1622542238d03115a33f48248d01240a168490383bf002a0f4c1048219043a2ef407680a4888f111c91e81e9010e198c1678a931132056c936801101ee081c10c821d04362f043c0925124fa168491684891a49225634584b501f207a4043805d01f605648f0923d01761bac40687850dd2202c37081550cc6225468188ad249234040498a01084244c45de48958d1612d407c81e9010e017407d815923c248f405d86ed0ff61dec375880d0e521c0c0aa86630cc20b3c5498a971132056c0098011040e086410e821b24da1e042e583768f032ffc5e88c7300a632a2345c4b501f207a4043805d01f605648f0923d01761bbc3f687b50dda1fec37c8ca50d1632ec0aa9255248e48b2345c15923c203e46588ca5096a32ec0f4808700ba03ec91e80bb0dde1fb43da86eb101a1e140aa86630cc23ff49238d1e896b03e40f4808700ba03ec0ac91e1247a02ec375880d0e521c0c330825d0d161e0425a8d028f0303e40aa80870cc60b3c44c815b0022081c10c821d043617a45fa8bc718d6406c02980c5013d1a2e12e91e10cc232c425ac4272401056607c81e901f60554043805d0cc6056491b80bb0dd21bac376880b101a1fec36a87330e061ca43c2871f096a1a2c3c08d0319fa321445690491a0244fc903855706523ffc67d478182aa03e40ff8447246e07a40438663059e2a4c0ad8011040e08745e08781231e32723c0c0f903d2021c0aa82cf02b6001407a8663112a198454b852700ba42cc89f806f050e339c09a813324a51a2e25a80f903d2021c02e8159246e02ec374880b0daa03ec3458d0319fa321465287811ffe33ec01e920f00e51e060488557192d1a2e25a80f903d2021c02e8159246e02ec37787ed0f6a1bb43fd86f902aa1a2c64e8c07184d1a2e25a80f903d2021c02e8159246e02ec374880b0e6603ec0aa86630cc249b466a80910f02155c34589ad19cf198c2e58a9305c609aa345c0fb010e017405d86e910161b548528d310d163ffc0398d23072e352a66ac4b502b203e40aa85270cc619841308cbb0d8a32ac22383b100d644f4916868d11b2488a3c0c09101761ba44058733220e430414381a923fe085410c8264896b03e40f4808700ba056491b80bb0dda1fec38f86eb101a1ca438186e910161b5407d836724da1e0425a82cf190a22b42ae913e896b184430c857f02aa021c331866115262a5c44c815b152200442e5820717fe12d410c821d00aa2f44654c0ed013d1e060ac923701f207a407d808700ba1e046428ca5115a02442ae8c97a182318e0d48215043245b23c0c0f902b207a4043805d246e02ec37687fb0ef61e0464e8c77167e325a613d24719352cfe06b92808f03055407c81590c2218641b3857f03d2021c02e923701761bb43fd871f0dd2202c39980fb0f0202448b6826b043247fc10a8287035207923c0c3670cc6198465d919d0aba2a441758b3e8e37017405d86ed0ff61c7c374880b0e6646da0f4c1710e7648e20acc1590bd203e40aa866324b6340a0acc5e901f603e46498cb11a06093c0488259042e084c0b881a90432056207dc0f902aa149c3318cd101f607a466e81b519921e042afc42304da32842d089a884db095c93341b5977631ec66e86630c3218441b3855d0afe269a07dc155010e0174661817103d2337412980bb0dd61bb4377880d0ff6)) (q (ReplayFast.packedGroup 6 0x22b46a1840d0d8122b63668045096e216e80b87768d8303bc0438cd901ce1b0405d47f7808a019465b8785896e1ddc38dc14d23491b36337866d0cc619ac11c84050d9a0b3c3c0871b19a2350c10e84b713ad1e06337866b0472198c5db8bcf096e275c5d687770ef7012480b47778cde1874308866905620c8c362471b8cc60f5c4ea8a83043a12dc66c46cd8cde19ac11c86630c3a18443308ca1176632dc65884b707ae27ac5418b17175a0bac0249017056228e2360c6eb101a1ca410386bb8432444a344d24502e2021c0368b77172e2dec5bf806101ce103416781af01761bac4068729040e086410e821b16ca2dcc046804f2209195e0be84928b47168486b43cd80da198c3308b7716da2e7c41b8b9b051a0f32223c28d01ee093c03081af088d09b61368cb68ab7050c0994527884a0362259d1590131111e90e81ea87a312dc926828d19350f363468a4c8767187430882b900da198c5bb8b6d170e20dc3fb430780da198c30c861116ee2e1c5c98b9f059e16845498837091215fc5528b8e82c704cc00e883c82bf32bc65d841918ee018437686ef0ff61fb43bd87b502be058c65b415f995e32ec20c815f186109b665d86190c2232ac2bf826d2461087e09f807882c71224655832b04da0dda0afd2331949056602291a4817312dc67a40b5840e00440d7815b191e12dc64d406d816a01b410f80b8816b46bc05c806d0a4e198412d830d055a47840ac912102c6111a036d1af060e024c0ac80ab016a02e403685270cc619846168c3302be30c412b8309061a085c187828700661e141e8415f80da30cc6168663060e412461e83b102b202dc05580b50172057c02e86190c220ecc0ef857f1fe6440c4a6913f21d61b24500838f18850ece0ac80ab016a02e429386610f010c1e8d78159015602d405c806d0a4e01743308c2d18660c1c048902704ae085c10c8309061a06a4366430780da056405580b50172149c33084470f0230c210fc1b51775056629390b90a4e02e418383b3235e087c3319049017201b402e86190c2230b461e8c33048605640ef857f083a157491d885b2345087e29390b90172087c29383b38cc2096c186829d00da30da10fc21f060f46bc071806d1865087e293821f217201b461682431865087e8d780b905ba01b46198c41185a087c20c840d234e310a10fc06d1882022c05c852700ba198405d91a30dda111c61887fb04be1c7c8b5830c82c710cc80d40b980da02e48d78c38817301b4293805d0cc6198405c80932092058c8f0855f036a087c05580b701f610ac28691f9079a0c1c192833107a642c461e83b30a420dbc6218777200e195a10fc6632092024c03685270c22186c10f84b31879087e33190490126149c308861b0b46087c2ad4657871e11022adc06d00ba156a2d1c06d00ba42c42adcc3322363124071841d01761bb43fd877b0ab647248fc455b8cd219ac8c941b5885a406a0b1c66301724124036805d02c602ac05b80fb085647e41838325066242c461d8c3d076600f493d41638cc602e4824809300da149c0da8c3d02c603fc5f641b58172198c82480930a4e184430d81b5096742c410fc16300620f442158498836b49140ac83b100da01746248c33185a3fcc20e80e3036a47e41988c3b07161af4364800d03cd06d60368421085606d462141598cc64124036852700ba10b493291f900620cc45038c3b186630f488d803d0716038c03986d510161ba405d840f0bd2310a05cc0b9043e02e491b8159235e01b462484471866310461e8c2d01161064259817501f6122460044b381c60244036805d01761ba437686ef10161fec3f686d50e661c7c3da84b318020a3463181e48967038c048806d0912311c34684b3005e4262259c06b012201b402e84b3242e01bc6158037007a06e401a832f187512ce03685270912311c035805d026a04cc14381e509da311400384a900e5056605c8159043f47848d7844682b302e491b91af06ce447403686630cc219a43358c49188230b40ac912301f50566045806d1866038c2ad40b980da149c05c821f02b2087c05c8527217212ca2cfc941127e0b8c4a944b3a48a01b46198c41187a30b407184b309123004622817524f112ce0368c3d237a30c40d7815f0b36168c0458c3301c6017433186570cc203ec6239127218202ec38d86ed0ff61c7c8b690b3040218dc1448a9709661b4a10fc527217202e40368c4120360cac20a806d1866038c10f8c450cc61984293850d0a1e01b402e839106de35047fe8c42843f01b4616821f04b230c40d7841501160914071815f00ba198c33080fb01761ba4376880b0ff61ccc3c7871f0bd2099c13581e518860804172838f08820ed454b421f865601b40af86630cc2178c2c485e918860e3c10f83b5131d157e905923d194102e621980b92162184430d8431093102e6036843301f6109c05c8431081601746198c41188630f4122808b1a35111e03690cc865b0224895426d9976157463b41b580da3124616855d06ce184430c857f04a60394205805d0cc203ec623868d11da02ec37687fb0ef649d20acca89217230f20aad0e10da903ee0ba8179184a42c462340f9817649a4374406d8a4e198c0aa806d01b6038c07280f922e633440468a0124ee03ec0ef81b50abe332207dc25f084e435485140f982aa) (q (ReplayFast.packedGroup 6 0x122467e84b586560e347fa43cd8356039c206824300c2198450390c10dd2155c40585e30e66096492082668523342425b8ce100da2e1c3bd83b31986317433786630cd6329411a821b128d09b612c85e281730194024807c816b02e4334866b0cc6198489180b482bf0b3c2d1415989721b4a05ac0b900da02d45c98d3d1a721a340ac83b319d505660368b9304da1dec67540b582b202e40368291079a02d40af8b9b19ea0ece0778065012205343bd868900f1057e20c924502e2187430884b70d1a1ddc36282b902fa0514811808702be0e8e075819c82bf198c33088d70746465c06180bb034a1bbc28787ed0f6a13aa05ac0b9079a056414886630c3a1844223815f193632dc36082cf0b421e041d98a93201a12d405a415f81720564148861d0c2212dc93e87770d8a31dc0af84b582fa0ae2223c06d16f620dc93e8b9a879b336425a84b7079a1dda148d24502e201b430e8611173e32746a680ef00c2429c25b87770d8a05343bd8287057231cc0be81ab034a079428787230f721edc2734159817249140b8808700da19bc334830f064605645c98c8f199a34e4032877b00c2429c63386bb060e2f12136cc67199a19bc330866b195e08d4167829082b319a43378323017201b4331866104da05643668b771936019425b868d11ae0c1c22346cd82b201842238a3900da20dc5cd868d0cc619844d6444788320f34048924502e2021c337866b0746033c0618447029a1dec11e8215003e01e235dc22501be42ba223c06d106e2e6c8cb80bb0dde1fb43da924682b30f34187924502e2021c0368b9f1a9a01940a6877b214e111c0ac8bd0888f31cc06f8225088d0f36048806d16fe03bc0a6877b079a1a2600f804523ae08521e6c06d21e22dfa136c6690cde0c8c05c806d096a1aec136815f16ee31dc64d86f10f0202d493e426d8cd219bc19180b90c3a184433580c102fa0ae434483cd0ef608d4889415f817212d435d84190c3a18440af826d057228e41e64307808a1c6a136c41902be03ac04680b904c2198c03380d904da0c1c16785a10d8202d4549426d80da2dec13684230d81057e03084b5017249140b880870d121e045d980df02be02ea35dc06d0cde198c3358b9f197647c46a6877b096e08d4639821b13ad12d60368b7f18f6328455286c0888f327403090ae8767198c5348a6d096e16846a643a3812219bc33590e50425098e21285ee840f0b3c04387290366081c10e8bd0817301b4337866b04c6024412c8213042e007c01281b9047a0e8c05c8b930e3633aa1d1c66b0cde098c04882590426085c0dc823d01d606a401292450cc203542f18557074605f40368b7716da01840f380f7051a48aa05cc66b0cde098c04882590426085c0dc823d01d6009400f924502e2021c25a80d9084e10cc21891450766111c38d80b90eed111e12c80910426086488c916c876701b45bf878519b1098e0b8866104c6034c06a85e30aae0ecc6478caf02fa111c60d43b38cc2098c06a80d30bc60304066817d03021a2435d83a307651aee06080cd00da0e8c5bd46898d121e041d98aa50d991a26337866b0472187430882b900da198c5bd8ca118ee32dc60484b7051a1ddc4e5877b17590e8e022858900f9098e9228171010e01b41318b93191e32bc03081af059e0e8c022901719d50f46073841101750e8e6578ccd00da2e4c337866d0cc619843358239178a087406f89d7040e2774394880d0dd602ec2718d391ffa34cc202840f13aa349421b83df13a60e7c68942638cc619843448ffd13d62a943c08867008a216c05ac045154a0b3c07986630cc23ff49228171010e19bc33584b71936018405a880d0dd61c743ae83a301761aec1e8826319ea42cc3bd82e5046a27721e8c065059e03cc33186611ffa05c45369215076a0f44533814322f601ea35dc06501e6198c3308ffd0cde1844334861b0646053484d43a38cc619847fe84151a5e0e8c81b8bfc816b021c38187290d7602d2433c6630cc23ff40368837059e198c4b74781859e49140b880870cde198c3358239112a1e0410e80df13ae219c4ec84b7076e326c05d81af23ed22560368663106e22545b24aa5859e198c3308ffd00da19bc3358b7f19b212dc3bb877b046a31544eb8221176e44045ef49eb8cc619847fe924502e201b45bd8ca118ee32dc0308417096e1ddc4f58a39808a405a4f5c06d16f6053433186611ffa32dc07980871766037c05d86ef0fda1ed40cf850f09cd23b624482b8915b1bbc05d46ed828e4692344c6890dda31dc16788ad008a405c64048ad98f631dc649866f0cda19ac11c8405175e0f5c10e89d48de322b464d46ed8d1249140b8808700c21b04376804511da0b3c0d790c9043227ac10390170e5e1ee43788cef140f10348c549eba02e32fa476d24502e2021c6508cb1196a039c47646ed8866198c330850d0a1e136c03092450cde19b43358239080a27ac16786ed19a22f1c10e89d913ae1fde1da89d48ddb01840b88087081a281c5db8bcb01ce02ec2ac86ed174e1fec3fb915e940f103416780ef00c201940b8808701c20f5c05d855913aa1ba410e82211016303462a878f0286012421f838500f527ae9228171010e32845d98cb1196a037c476c40d017648bc3768cab0ff61fde195838d21b51b06030924502e21b343fb82cf035e) (ReplayFast.packedGroup 6 0x3e1405dc06702fa05140994017802e1d8473940178ec2394c3b0817d00ce39a400b8133028a3a0200bc24501120b3c0d7820d0e522034375872b0ff61c7c36c86c300c205c401880f51ace038c05d913f0aae102c6f68039002e01cc1b6838507063a4a3b0c17d00ce04f4863475f828a3dca3aec6d90ff61cdc135472f82421cbc0a2813d1d011cbe0be80670266007407e872e87f70fec28f475181d60234050809f033a1c6c2e3873b85b208d2397c0eb011a028404f819f033a171c35c84d705b22fbc3424723828a3d4238dc0eb011a028404f819f033a171c11786b908c5156e033817d0ab51c0e07e8e788df3058c09046f18b8e08d20b1c06702fa050c0b146ef84121ca4406873504ca0c3c0ce46ed843a086c70544479ea2011403386ec824744b43944121824604847ad8f8d1df63ddc2238e2f0486021c0d7821d04121ca4406873501be099a223c065008a42747cf412182423bbc7a38f6f1d76021c0b882cf01ee018412781af051a1bba090c24502421ba43788eeb1d6e05c407b828d0dea3c4402484468deb01840d5921e8de3091404481af0de23aa46fc82cf041a1ca440687351d7e087406f814d04ca0c3c16146f1851a06bc0448061048a1bc4701821d22c51bc61468175035e02240308245059e1bc2374c0651cd203bc02391d28243087c0908045088f405c7b941218242111a363c04501d201948874447808a019484e8ef4824306bc0448245059e083439587fb0df201140748065221e048451c8ebe824305c4030828d0241087e770804501d201948878eb501ee017c0b88f43059e03a412287510b3d048e22381231eb63e3477d8f771b723b0c10f81371f79087e07b816f035e021c12180611d0e03ac85482190f55048e223821f1e8e3d0c6c88ee11d6a0b3c0b880f700ba0914075859f0e561fec37c81228b3f0224046820d041606b410c90cb1e0d0f46374817101c60174167824502421bd440586d500ba022489987b90e5e48a4106421f888e0184127859f043e0a347548ebb1ae23adc0438171059e06bc1068729101a1bac39a83d11d9e03ac0c086c7061e06740a58e428d8f038c12782650432440472143d181c602ec1e8841f1d9617a476846bb809a04422cfc24f00c2167c7758089035e42cc38f87fb1ca61cac88082190411111e36386bb088e3d1c7a18d911dc23ad4709824501120b3c0b880f7043a082c39587fb0df20174091c1230dd304dc7b24447851a111c75446bb8d8e1aec363808702e2167c7a38f431b223ad47098245059e017407b821d0dd2082a2cfc171010e0184127859f1ede3aec16781af0de303dc377c20d0dd344a4395459f849e0184043859f059e06bc106872b0ff61c7c859459f849e05c475b859f1b3d1b1e7ad8f8d1df63ddc6dc8e2f0486021c0d780e3043a45dc10446bb9dc23bbc7018eeb00c2093c042821d237d167e071858ba17e157e09b8f808973143423784ce888f021c127828d1d7635c475b8df901c60b3c0d7821d22ee08321dcc6750d060c8a10fcf51051a3afa103c047043d06ce00b86c70e4501e603c81b3030e471a0d9d0b900f1057e018836281f701b45c140b58b260b1203cc0b523c2057c62090cd01f630f40318415186630e461b806d16de03bc8f08c310496446c034814d0ef601e4615801d006e0114025821b0d822ea461d8c0101be0f6c0ba84b282bf057c670815f016a01b45c380ef00d2053403c804717cd057e2cf80b500d2187430884470366081c81182b30772057c67c43b984ba01a430e8611056615bc0fd420781de19b4334814d010206840ce8181075a14a20d9c44701de167c05a91e10abe05c488d80690cde19a41878323029a1dec0408079003e007402380450d761b042c58287242a1d843af875d0f721fb440687090f121cb45f881710cc6198437483b91ffa12e40d9920724a506ce0d98cdd18e606b4103458b80d20b242c581f88dd305c45fe84b724fa494a360c06902fa0a8409946bb888e02d403480ef0cd219bc191814d00f2007c12e86c0888f167c16780b523c21aec22346d3836e1b3235dc0b50d9a007c35d444780da198c33086690cd62e7c89184468d77478435d80eb011a19bc33586cd036e08d404f46cd84ba1b1603486c18ade07da35dc06d16fe2e4c337866d0cc61984335823916ca225410e8ffd13b2275c20287f68b3f02d48f08069194601b45bd80ef029a167c03c415f82be33aa344c17d01b1168e01983628b3f011c5ed44eb836e077225cc40d0832351225ac37d09290f3605d86ef0fda1ed42734307a356083207dc431151102d605a8c4101f60c1c8668c3700da0ecc5b74307985a30e49228307030201b45b78c37029a4632183c6630cc20604219850d188a143c6198ffd1886039c206806d16de03bc030808b187219bc334830f06461dec615830702ea300424484b518790c1e0368b6f215e1aec10c9113175103ee05a8c41011630e4616924501f630dc619806d16de19bc330866b0ef60ecc6158c31046a086c2cf40fb987203ec6198061188e449c0368b6f00ca19bc334830f06461dec61586bb060e2ea2148c0911fe102d633186610cd219ac05a8d01079a448c14843cd990a330c0368b870522060439d8d07079a31743bd8ce0879b198c33084330a1a143c073840d00c2021c1e6816f1826))))) (q (q (q (ReplayFast.packedGroup 6 0x2e5c5db43fb81420fec0d14bb797221e140bf8d670ea236c25d9c31905852e5e00b817f01ce036c0228b97206e052405089d3033e11547d74bad8c821a72391c4370e4606bc1208bad1aae0874104872b224a46640f282871ace1d846b88baf82de03dc8c84bad8b1608dc3bd8e80846f06bc3768b9a846708dc34082328e4710dc00b8723035e02240bf80eb2202086436c830f033a05240a58db096ff06bc120821b16fd1c8e21b8b970e451a5e12f869706112ea6197839d06c12e7e02780eb045e027a391c0eb173e086410d87231b092e9e34d825f06152e7e0d78b9b84822dfa37dc9d90df6275a5cbca391d012e4e3d484ba971f0c3c1814b8b8482022413286d90e6e001c8c2806e970f03b41fb80a297070cbc1b04b73835a00ec374c20924d601ba21bc241002e2dcc709821d01be1ba46c88f51086e052c73444378632384c01c805d02fe022473488671d6a0b0c0b782871eca04dc4eb86f720661b8c36d88ad013201c421b819d01e63d8a5bfd17704112dee33383358eda0c42199c335066618925bbc06f213e275a5b9cf51002e05fc6478c8d1cd21d460a5875096df0c64075817f03391d7e12f86f58d56190427b869c856f01bc36a91152321087e3a4873c802f01e400b821f056e1d7a2c5c0ef088f052402390f0856f01e400b821f088e3bac15b8e190b161bd47b9483d81e611a237ac83d0dea2db606f90f30e66090c8a9483d84860a1c0f281ab0deb3c4441e8e728b173ddc1578eb7050e037c121817101ee1bd42c58d9e96cb1c8481981288deb090c3bd86f51e2120f607e9024888f087c0d78243056e01e400b8287088e380c10e82090e5646644ec4447835e090c223820d04120b3c10e8e2e856f087c03c8017056e1d7e1438f6f035e3e341258eef059e0834223c72b2332079215bc2b7043e01e400b84471dd6367c0718243107a1d7c12180e3107a01e45b24b69809e1c6a5b2ccad02fa39cc3a8c04d0ea120f67bb8171050e3adc85f81351ce61aec13d872d8c920ae2223c21f00f2005c0d78243050e111c4ec871d22c2082410c91011d0d111e14384468e47013c04f459fa24a04a2223c1af0486276438e9161041a082416782192202394a15bc04500f2005c80b883d055f0abc30b82b687a345241b8421f9dc23d6c7a18f47059e092c10f8e13043a037c8bb820a85df03dc094421f9eb63d0c7a38079002e0a1c10f8d911dc20f4475a87231dc20f4475a817d02e20b3c075824b033a167c187872d23fa0bba10fcf5b1e8e111c10f4b3f883e480a36cc2410db112ce04284b2954b01848604a8980c2441a349c6590d25281e035902e8d17090c34546c980c61b22248c491092527ae19b9030922f02248ed483781ca245a40fc08b240d206e20f92468ab3093c2ac4819882e44ea409c65922d1204632c8fea901b014c823480b881e498a178c08505e1200e12491648ff3197c85e47f38cbe450a3f8c06d106d1f4e32c87d28fdf196483a407380ba01ca037c05d00dd01c602e807080eb017403a45ad8cb616b22d5c65b0b55169e32d85a68b4b196c2d244bf8cba12fa25dc65d0975079603081e48133021404c4209811208220adc08702b50dce031837286e3018c1b843bd81160ef21b7c06306dd0dde031837686eb018c1ba41eb80c207aa0f3c06103cd04a602f8128824b017c092412780be049a1ddc08b07750efe04583be841b022410643c181160f02347c6590d1d0b4632f82d08983197426044bd8cba12f216bc65f05ad0b5632f82d485a7197c16946918cb21a4234ac6590d29082e044820a840f019c10346c1828a1b023f6c8030ff11f2e40187ca8fcf204c408470d90261c323e2c80b247d1e0e40587e68edf202c3c1476d8ede1db23adc76f0eb51d1e3b787468e2b1dbc38a47c38f8a1f0a3d7c7c50f5d1e7e3e2879e8f1b1f143c647138f8a1c4a3f1c7f30fc51f663f987d88f171fcc3c547cd8fe61f32302c81f0c091f7640f87dc8ec71d8c3f847bb8ec61eea3d3c7630f4d1e563b187948eeb1d8c3ba47b98f721fba38cc7b90e311ed63f687b48f4b1fb43d24771901a1dc238bc80d0e2d199e40d8666902f206433348119022199a40ac8170ccd1fd640a86668c0b1fd430249dd84ae085a4ecc0612421275e07b805f21f52756074804521e120f6032883c93a705fc8bc48d78cc24242107c091041d0f2604983c8814f023405340a3811a028a0fac06903e90f2e04983ca879f024c1e741fd80d207f20fcc06903f107de03481f683f701a40fd42178122085a108c0910421084e0488212842b024410a46a58cc21a92351c6610d451a7e330869e8d3b198434e46a18cc21a82265c6630995133633184cc899f198c26744c98cc613221c1c06b070504ce033813280f7019403d408180ca0202050c08d0141027e046809e814b023405245558c52155203ec06500f91956313865482bb023c0ae4161811e0582268c66309a12256036913890cf05048f5485b81e240423fdc0691fc11fde0368b9e8f6f01b45cd47ab80da2e5a3c2c06d17251e060368b8e8eef01b45c5472f80da2dfa394c06d16f51c9e0368b768e3f01b45b4470380da2d9237cc06d16dd1bae0368b868d871aac342412184be467a00bc121002e1b0a36cc72704111b0e3b08e8686db170c342401782421be439780170e06) (ReplayFast.packedGroup 6 0x5726a2c6330d21350e0bf80d89a7b3ea41ca8fb29a7303bc5e8481d903a1ff2691c0671a4534ce29785489a630f5c1ea8de89a530b2c31d817f1a5134be6f881371bb134a60d286b11a4b0b0c32a4d2380d6125a68fc4310d39346e07980eb1bdd344e25b83ba9a1f0e641ca8ec89a1711b47fb4d098f86205a683c5a10ba1340e048825701b1340607b8dda99fb030c1814cfb80be434267cc0570aa6077267ac057006933be27b830499d70b642e3809b0471048e120826502464762673c241035a086c1044cd9885233623e0c18504ae0c0a289c7c10a253386829876899bb3fa43474c638a5a151208dc6b30d09045608d801d0229227e6318759113d336619b838299ab1c540b44cd18f961f82666c2830c021522664c5bd0d090d9632c881486b70d6c010836499871abc3424cbf8f3e205a623c5b1188d32ee3cc87c90a8617fc23c42d585c60b5265bc649056532d635c85289963136c3474caf84e20b9414a45ab902a1f8c2d54cab81fe0572654c755194b414c8204ca38c9204b41594ca18c060a0264ec713102d326e324812d0925325e3d68c938f3611ea647c2570611322e3ff864c8f831efc3e087991913200423d85f50c99321629b8535006931ee23784ca913f021c044889e98ef177406c4c73a39e0c42635c6410d41319e3f1881498c70214389808702cd31768c3870a98b31404350489f913e315613982d6842306e41084c47811602246234c51a3861932626c087010a059a623c52f0b55311623684c09887095c8d84c3b8c821a9261cc0610efe452c1019151001a079a61bc08d250930ce26a84ce9857014405042f3859e0bca613c7df23820cc40d34c25984e05bc6124c27984e3a9c0bb8efe984f05d40b881791d55274e07989d2984b05cc0b88ec6983f0dc40aa80728a4f060407985269033017c40c903502511b8688a86e0983718a40ee4c17982e3e5c1cb8f90982f0e2c1c88f9498270114050455b820a156a606c0231405302627f846f0991301e0c1810502b930162e384069803012c8054bff88de134c27884c897fb03fc5fac17b02b92fc6070804107be02625f7c15d216e04342644beda28e1bf25f3c03b00e515e62bc841108363f3a2bccfd7081e3f422bac5750af218925efc0d303392f6e27b8528854b0a6c152833986760ce43124bcfa3d20dba183c08904960b3c1834bcb89ae0ffa5e2c7b509d92ef62118382976f176c34e4b9b873a0e0a5cbc067031203625c5c6410d5613dc3504b7f873201c45b9c6df0f2a11125b7c18b02651ba612481af011201848a891990dd11a26033868896d3035c23449d38a42068a2cfc6ad0d3d10de0c6843680db0c9c1b74017802e01b47c241218312019c090406d802e01b47b9443784be4082036c01700da3bd215bcfdb083e3f6200bc0170b3e10dc7778e2113a6369c06e80391cf2219c75d816f056e04dc7cc480385b6147a2afc54f0c4910de21b859f0abe3bac70181af043a037c5cd455f8b3e005c0368e1913a6367c401855f1d6e219c739480393a6367c18c80df10063adc14f81450585200e01c806f0ea31b54377d115175d10de77084371e85167e00b8a390f0a167c37746fb8066077215bc0f7056d1bbe66586ef1cf117b621184688bd717b42f586848b3f28e43c280170b3e32b473986ef82fe1d42118c231045e1a1236cd187101d167e075859e86370c6c342459f8b3e1b62376c39900e9167e09a859f147201b46bb86ed02963b6c401804f176d1b6636c80168b3f10dc7704237978a0c0a051c16f01ee167a036c06d046e10dc00b80a3018603cc07181af0df61bbc71346fb8df6038c0d782410632219c377817f00c202247188df902de0c24181828713b2080c608841108262da471a46fb835e37b407186ef843a2e6a374c1e5050e0c0a051c06d046e038c21b81af0482005c37780a3026a052c713821d00721ba2051c17f035e028c37d8e2710ce37e409b8e328df706bc0bf80a31c4e0c644338df9172e1bea5b4c69b1c6d1bbe0368237086e1bbc09a8803043a37b2401c1af0482200c10485570e5646145b746ef802e05fc0368237086e06bc6f680a381c60904044821d0ddd01b611b8437002e028c5e7813502fe038c0368ce916fe2da47914723a30a01ca38dc43107f70cbc1c140a382fe038c0d782410e361c8c0278b9f01462dcc880821917160824187872b230a01d4075806d19d23ec41fd83991f5d2dce38d8e8101471c8c02780eb01c606bc120814b177a1c7410191610dba082403a8b7304323a741cc80a307ee3a6a5dec0eb035e09048ae855716de1b548d48bb704112dbe071807516e63a741cc83911d363ffc74947238dda3c8c376814b1cbd1c6e0bf8b6f0e361c8a5b9c0e300de00f4746471b809e01b4674871a8e472dbc79186ed81c6090410d8b728db305fc5e546c78c0a1cf211bc437002e1c8c3638135046e037c6ab8e27035e090418c877b0dda08243959199177908de09a81af0482022411b8d57043a1b6211bc13501de08dc5e8c04921e11b1e39180170d8e36c45e7c0eb02fe04d45e5c31903392f1e18283030c822f1612f869c977b07945cbc28705851b6610486d90e560c3c8cc81e5050e0b0c6d84723802e1c8c06f8b97177a355a5e0c32706e12ef606f89d31c4d2e5e5cb8722976f086404f4b97802e)) (q (ReplayFast.packedGroup 6 0x804014801b01220b5c737819902250b5e13b85b504020b5c0ab8db105d6238c75f88cc8e97213c46f882b064220bc049808d011e38c446385bb012e38043a58e3d099a23cc7638812905f0c84415882f04ee36c416e83b8905f20ac4278321109a135c26988c70e9620ba426c84d09aa23340ab88df04ee16d4756484d8642230c04b808d0122023c70a884d1c0121f63cf847890cb16ec6fd416790fa025c0b3481389b6204a427c82b06421274427879f0cbe0234014801b023211ec2fa864d1bca08a43ff484f8cbe201c40b8fe51cf120be049808d005a006c0478e011dea0f6c1eb8ef31dee11841ae4321905e2184190884f108620ae41588649c6316fc7294e1f8c624712415c2770c6220aa436c7ff0c9d20ae70b84a5093a20ac0cc886c9c2f0a046fbc74710121932437c5b310dd21e6829828090d3023400d80910056077411d48538f9a1d0a427c32110d2210e16c86b3811a02447684321905e218419088790d6641b43ff87e70cb6229225ac64509691ace2da88a4864320bc430821f06421acc18c884302ae213c2698e8710a637dc24e8eba9c0f0bac4084cd599aa199a426c2010cbe22243a5863109a6135471888c70b763142359c219011a006c01583190d660b3c42681d71c0d1ace10c801b00561aca190c21f1c6e0c82421c0c9005607d4048808f1d4a3b74772828d1085383e0cc82c89bef0244738484d8442086c70f4321863e0c8418c80c9005607d44218e93109923ae81491b4909b086400d802b03ae023404888eb1d6a18a434285c3109a025c7078df7051a385a749c20110b937fe74987fe8d6737fc0eb86b29bff02340478221043637fa703ce07043a3c5a75ac1cd10ad3ab610082d69ca7024c046845b080938f6049808f09e6133271bc0c9018e024c330830d00f138be0468091011e055c04b86b31bfe086c6fe4e0b893a322640b87f50f3e32226fdc5b5118d23ae7868ead051a3c0a44dc49f20c520be160882f10f209cc14087450e26031c05e8093033e05940ab887f97fe21fa417c84700520b0400d8111017a031c44d819f043e032401581f5058220bc05e801b21e223ac18c8b8a91d7087c06480c70122023c1868dfb11d639026fdc08f1c160a346fd8ec29c17358c09b8e8a9bf7055c72448eb9c7a0b3c71d482f84ee023c417828102ae1cf471d8e49230e0a34169489b8582394c06380bd1117134c0cf47af88f61d3614086d98e8e1e82359c08d0122023c6fd8ed7043a3b6210fc0c7005204cc10f86d90d660b0443046b38db20324063889b043e1acc75a830d0d5a3afc3208e211116235413b815705a61d643d7874d0bea18dc25e88eb09b6175434e474d91361acc10f80c70db23884445827701923ad41868ebf0e9a235245dc03900dd21ee35686a08db31acc10f889b0052031c09980c906061b640a2887a8acb1594312487b90e209dc06380bd012621ec3ad82d302ae38bc46a487b811e209443d88d502ae3bc243dc093011e11bc75f84d111ea136c3f748718d5e37e236cc029018e04cc05e888b028a382a359c89b018e02f416e88bb043e226c36c86b30d5a3b2a36cc89b018e00a4099821f10f638dc0ab82dd1d92222c17588f50c8221c434f42d78cbe1b6416b48718b92222c13b808d0122235c47588ef0a623b3c43882d91da3170411c4ecf8b6a080416b85a70fc61d5a43dc029018e04cc7298ebf0cea21ec7648ecb91160bac47a4ec9858237e271bc8d510fe38dc16f8df9058222ca709c8150f9a150a10fc0c70052384c10f82dd02663b240a283b89d93226c063821f05ba02f445dc87b1716068a446c7e30b4d21ee45d888d05c621ea45dc2df05d622ea763c88905d623ca761c8d905d621fa14acc670b4d087e06380c911363ad4186821f05291d2e0ab88d2852b09cc75f811d0cbe1f9c333874b0eb60b4c0ab829510fd3afe049808f08de14042684ea78cbe1f9a10fc89b1c26047410f8ea69d6b1d8401480bb1cf90a5631882949b63197c6d84ea78d0619fc04680911cf208e44324e93a10e46d2717cbff03451d3608e874c9c27031c0148e53113604cc08e87611d4e21fc13b8e131c5e0b740cc8e330c623a4a717c0c70052394c43f81331d6a0bac46c8b8b1c5e233275dc091059e39d275ac1991c663a2a709c89b10fe047470988b29d57031c05e81a29d4f1d8444d802901763a9a717c029017638ba368c6d105293a9e04781571c993a4e14a864d0da31b44404474d82ae0b4c3a687549d0f00a400d81189cf316d44444e7384e6419a734c4df097938de16f8e369ca7024c0478e4388de133a71bc8b305d61ab446c4e35807201c48ee82f0843f18c413b8281043e0a52719c49d119938c624e88de9c2718c413b82df20e537e631d86549927324c3fa489b9c2637e406380290266388445481990ec2226c717c49d1d09388631d86b30ca938662db91c49c2700a406381450265382e31d86550d62068a6fcc89110f2031c0648303017a1d840d18b8b11620b9473e4db984aa06fc0fb4229a10e1f9c11482849b6316d4100880f230e0b420e3c1c5038e18926d3c089048230426cfc1b703ed0f0620a832b06ee345c1e04b9b865e2e6a6c8c419065615741bb4d858aba0dd26bbc3cb238235c626a8c7a9acf022c20b87c49aaf038c0728f1a9a9b14442764d4b830a) (q (ReplayFast.packedGroup 6 0x740188360a0db0a640fc5047836e07e281ec0e30d9140c631182b49a530c646944f1b81da0292364cf1b0d913a1e0d78e86a05f19042378501091d40b62808c7aa0531aac3504c1380a604624c6c34b0692263209fc1ab049e0792074c0e91825044e02380fd027e044a812c5530372076a810c0e1082612ca80dc53b00693f5e3168fd6a0231adc2f7500d86520f541dd500b8ada3b42803c42b098e14327fbc1052089222e4458a02822300840884ff583120c2a7f9c1b703f93fc6028809e9fd70e4c1ef80e1081e3b948a58793093e10fa35fc08701ee05bc35f407b80960eac03d4fe1833e17fc0ce4fdd8b6e150a76cc55d1db13f5e842868e9fab075c2aa4fd1a3b247d46d34fcf850e1f027e6c6a90d093e8e30a862305713e7e09a80cd819a02fc0ce4f9782ee46426bcc2431af13e460ba85129f1b0b8c6b74f8587f217aa7b9c0cd004605727b7c5b518a13d1e14381269dff191424c4efb844a026277bc4e71d331eec37f4e958de61e542214df7835607926ebc747050937566ea8daf072e3e8a6eac391071236b2012c02509b6348a6e6d089050136f607182430f8a33ec36a800500dd369635c831f0d09365e0d78aa490a716e40e6854b850a214c2a54d7b849245726bcc17524e135be40e90929adb0e246d24d69a332079a6b2d17f20c9016e6fb9040804b016c0124d5f8bee0a0246dd08720c9009646d806b00ca35940128e9507323a5a012c06b11b63a64290802510a1236e012885111b60e441c78ea10a423a7a46dc02500ca35b46bc8d6900ca01a46af806b00ce17a46b7855d11b619142bf861f092935e603285211ad335ac1c68d689aeb1df48a5903322a2002c8c840258a1e0092664c52f0b621512606c61f0c261252442c4c71405144e1279270804f421c1424025804e009424d85128bcf0e2c7d345138a26217a02dc02300320462013c06b00ca009c02d8daf07323eb202dc05b026a3bda102c6291991016e02d8027040a0e640358e968aa318b4347420580b60e64012814b1eee20ca02dc49b004e01940358dc8804f10f421d8439071a0e3c10286b70bce1aa4013805b0aa201a40328d948aa311bc2588065110a131c6ea85511b95221606780cd00d6019c0328dd7093215743248645061636f444245518656364468b83ba81a30b8c837405b887a10e41c6838f040a19d435b86a90bce009c63d80cd019e01a403380651ae6365477d8d790c9215641858dba804f0344066806900ce019402d80270a1a365c6ba8dd704a215446bd808702de1bcc8f491c11b223732102c387071e0e3403282051b8523a619583ba907f05bc8694551819a3032102c02700320e141b085530b0218a41ae8551071e0e3421c843d1ede009406880cd00d2019c0328eff1ae636546da8d89040a3bec286864909aa1a14474883f1b7523a606780cd1ee5081603280691b2a081434d8f4711d23dde32988070f861452102c06900ca36540d580671ae6016c6dd8175051a093c41382049ee70c541854f6f81a2033403286610cc614343db4f6ba2ea1ffa7b1d1d50ca53d6e7888dae9e931d048204f1b802a001c60f4f11871e0e547d14f0d8daa43841b74551804e00642a883609e071714342483f851a20fa77fc06b00ca374c1c78fd4804b3c0c012858d10aa3bfc0358065004e00641c2834906c2370c1c78fc483c7485c36a81e30f89009678180249e1301ac03384949e0f1b1c13f4f0390a2126c77fc5931095009677f8f07057e04d46918f030b26009270ac85304fd00960348065003200942c681dd1e1a36547b38f090bd200ec70a8f491ed6038c1238f1700dd3c362c6858700d620fc42c81e31e1a17a47a38f111e363e5a7a3c06b00ca37542ae8dc89e37006401281dd00d6038c7888f331c2a485c78bd21304cd3c46425802700320e2c2ae83611f993c36066806b00ce3b4c7e9828d0aba3efc5d38fdc9df70344066806b00ce3bec2864f079e06033405f81a49e073bfc1608ef69dff348c06880cd00d6019c6fc86a70a1a18ec77dc46f09292d965b281ea9def033405f819e9b7b019c0328d75051a36f266eccdd0f793bd63b688249de71b648204ef1802a0dda777c6db0efa0e3c1b7800900e11b2636481e69dcb0c9c1c4836e9db309440f347238e461e4a3b9c7730f0d3b5e81683829da310c41c14ecf8ae6367a5dbc6a9176d3b2e19883c89d93190c34f4ec7838607d2761c3bd0b9e1ee43c44ebb896e056a177c16f05dd3ad6075809e9d5b11c419f86249d27131c8024e87849207aa73cc1750251302626a83c5181139c6074807c9cdf1c943b185ce9ca731cc3294e3d862211ec3cd8768889f14a4691844e9c6f10b419f83ca9c63309c80f4e15839a2152700c06903ee00ac06c4dfb8baa18fc34e4d098c9218922ffc6b9207915262ff86030a92214c1404ccd8f3a1e843e68747199923ce1a488e38a5e150a46fc64909251ebe2fa85f70f5d21ee32182f910f5235e23784c919b21262461c17f1a052206324848e82bf00740af487f85ca0c42427c051014d21367a08f510b423d62423c84302cd20be26d851682cf059c423482b8c7e235a409c2dd0d3d0c861128e1482cf059c43083211c410b5e684851482cf024c415884f05ae220443f8e790cbe055c333871502ce1d2e26b8e3085af20ac42783210e96) (ReplayFast.packedGroup 6 0x208c2a843c3a03e309c1e18838920b12842528904924312842528920a49312545b7848ea40b073490252478186030418551358a5e169280dc34b20352f6e27b8dfa91371aac5ed480f9136203a19ac2e5066a44d280dc34915d511761a5834915c5112e22e844b01b1385670a85448a7314e480d52458c0612f240ec62d10391fb613886350fd949062df8408a47f039c220523d8d521a8291dc6a90d3d48e63548ec8a27f44fc2d34fd184823f42830c6a920c148ce36c847ca4630d245764b9397261f1a783c2711e0d446e0e6895299bb127c3fa90670f36446a43cccdd0a29169e29785a68d2721e43494655857e1952815c65b2055476e6708310a36707348d94b398cba196c59c488d902a14bc4464ce199c20a0222cc50906f6125a224c44908b10f961da83e493e3126c8ed49ef93de27c2917c493092a10bc286522d84e21d32915c0d508d148a621587dea44f11c4312489b8f5212f23a6c74d1135489632c865b16bd488e3f388210d29488621583caa43f12943d7521d8576328a90cc4bd0f17136c350447988da0ed424d8345087611e41f2878b0f39413e827864c9cd311b425e472d825a1cb25a1c01f00660d72580c65b168527e62368e6893db27e42d985b513d927e658d85bb13f1248e5808922923f127425084a5123d2c0624f84a31601485652a849b146924d62508a2c924724d424d892294bb18b4318862f14b9450e8a184069f9b18a42de8fcca4230cc41e5520fa0d60a02906c5f50981328665084bc940b28142d985b513e5281650285bb16512d0e32c865d1685482e19883cea40f32242f885fd1c2d48167f790929c2b17dc70a52038e1e1c5482986670bfa0a02900c1cd129147fe323853b0c4947ee0e68950a3e7187c30a91f2a3ef07344a351f383e215fa43cc7f50bee21e2593c62d0c5e2c9a8f8c6311ac93f562de8fd4a1cb16f43ef842121c947ae2e09010a3c718bc8e250c5963e43148e951df8b721f9a8edc34911c621f643e87ce928307344a0502ba056238a7f1c7471fc5473621091cca3af015c1b051d38b9618cc34751cd88b61f7a8e4c49d149d46de26b91b6a38f1d3423f51bf84e218dc3024fef8ffe421c13f86011fdd46f62378880a2bb45747f251b788b614a28d9d1b30e8609fa8d9c52f0f9a15128d8c435235b17242f751ab84e209fa8d3c1cd0cb246966eb8666a34720543f18b1e93df16c44f747cb8b621f2a7eac03300423f5258fc5310b9616924ffc34b1fb91f2e1a5852f0cb61fd43e58fdc93e327fc2dc85b713e127fe4ff85bb163d27be2da85b313dd3f5619f83311fa946762aa858f06b9466e02780a0a32f118429451938f9e1f443a3879f23160a0a8c7c49d0f5d46361729112a317180c23e51898b6616c458c517b8b6616c459051798c5e193a8bbc1cb04fd45ce8b783caa2e3054463d516f884210b42f7516b8cb218b470c516988420f2a2fdc7450e8e1e7c33385fb08f9447632186a08f5f1ebc88e5167866e10a41e54335866a2092436c46d10d9459632d91638a5e16c48afd02b0a8945761388f6aa2b7097c2f751598bd21a728abd0a322a731746265091a122125a8a0c66122814526820828104e2284a8a3c2711429450e8e0844d08114506320862482370b6408d513f8fc21f2c4714c6b8d5231aa89ec6a7216544ee17290d481e303c403e41118062044222cc45901b144e631386b10d0944de0968496a26b18d41728690a2670cfc8e051318d5a1a72896c6450afd21b632d85310c5e488443651298c76123a893c65f1ce5434e2168259042e00cc8e04823a1a6208a891c49d09422bfa363c2710d8e4192890c61f0c26123a88fd06b0d2142d60c190b4a23b19343ff909fa10e1e6484f511b8c0611ea88bc7c30a31444e3a09064a19719648654d5f8fce1fd43ff90531abe193a64ecc9d02d532fe65f847c804f009c3ff510fa3be424a883c641176d44162398624a17742ec23e5103994211f2880c61f025e043a87dc0e701f134f669e8db4a1ef16c45674cc38c4e330a87ac02103b943be22690e5885a404286fc37d205d046e313811aa1b7014c11e506998aa41a48da481d903a19322d6c5310b9616b286bc0cf006937361388dcd1fc943566398fe4a1a7200484950d18fea43368299064a1971f9c8e550c78936127458350c18936127458750bd88fe42ee36c8284a173030c0608217005e0572859c6390d4142c607f8118a15f05ec0d145ab8cb616c42d5509f994211ea2d5c52f0b5542763f1909ca0db19643168c50a01b0b146784ec388323b0a183c171060d3bbe0728eeea00f11bc64d4efb81ce09aa6a6c4111a9920660bb881885e7092c179468b81c61a2a445c17b11153aee01f8efa9b0b05cc75d48f38b6223ca699c41d1b09245e1258916903f106440f481b82f2206a0e0c1c120d93126206900c9883061c8034885830e221261ec5b11a6530c617287ee974f06345d349d38302274a178c0dd05e130b60438663011631048248c3d011230c48f08c2d24ca312430c8611213d42163569084a14f1ac46fc486f8b7621ba6fdc6a91bf539c60228e70a0b71a9c82d50a58aba1b22851c08701123152850c43304b2036284fc55d0afe227a84ec65f1029426e0db81f4a13313c4294509191021d82842c2f91d9141d6017801d03b9167e320859ea0e7)))) (q (q (ReplayFast.packedGroup 6 0x333a0d8c1ab036209fa992c489075d4c8e1e99220a64318c48bf91aaa63f09742f746fb80ae1bec1b05201a40226ba0aac15525a532ee2dc8cba9a2b0e5c1cc8d14a63b090c0f3531b813608f298cc3f306c54c5e1fb8c2aa62b14b470952dd873a338a815c0e5233d329e2d8902a860703241814b5b8c4e329c6438d111a1a34842d0855d16b531ce3188c729e1314245db46578cae3c24303860d25ba036292ed28924b9431e313862913ce07345a4d0c716914c4e8638afa8caf181c30681810cad3c26303860d1e114c461ad8b88a61f0e0424b477581ce1dd2323c6470571131607f8884867b0cf426291c0902717244094cbb839a3852645ccbb1915361e6c383911e614c360ab87f89f2b0e547ca526da4da00d2985c6410a161a82984c05d01c60904456426584ca485a902c62d0b724812983c18f05f23b240ca890aa60b19240968494a607137c2a853018cfe1a0c11c477386520ef43b9834ca5ff47e41988078972711b4297834b1fba0ed45c942d185d609dc16852fd825a053a5e5c45b1795429620e90a4a5f7037403952f984b2085a77ac6ad255e1a8243fcef510fd0f461c48327035e10741e852f7837e1b12132d21304c94bd62b486248df346bc37c52f3807201c2978c42124214bbe13b82d2a15b061c0ae46938cb21a4a77dc089010e37f23bac247215a3bea091c1ad0436048a373c7750dcd3fee0c58ffaa5db06fc12a81f4a5d7011c08b52e9801e00545524fef8662488239dc5c10e7507ee12e81fa9c2b3fbc2f98e149fdf3fbc32752e781c63c5c03952e5881a110219fc61f0996133c19f9220a5c7188c30b8492920f129424e8906a5c327ec24f8908a56f11cc24a45458a5e1f343f192b70a894b7e0e5823ca07b090c81e517ba2f62d5c2db8b28a5bb149c211848ea4b3017492c52db8ae62e6a96cc41b1dc94b5e2078ee4a5ab024412a80d8a5a71054195836ea5a3041444252cf82fa05140cf431d863a0c5c342412982ee04a2966c0ed08420fb4050802107914b2e2e0903e8f170b743c552c981c601ca963c6db00e14b163898164a58730c477a927aa5830b147d052bf85be4aea95ec41d03560f4295dc27305a54ae62378501093136be6c6855d1b5d430e2d887c92186318c95bc5a7039607fc11a52b58c461252959c7df0b7e473461351358af62b6a0d9c1ab036604fa777c40f1ddd3bee1238efa85e705c4179457989b615e2859c5b12269169e2d885a69f9b19847e648e38b62238a75dc0df1d753dc635390b29e27134c7b846558cb23c4a31ec63d0d62195287fd04900f1078e03081e282b319740ac4b3f84a62cfa6bac05f21fd100e02f8d748803100c33f840087a315741e88ed8a33f0e5401e80708e431c8436d806f000e079a41fc087107d42ce31c869d04be42ca883c63f0bc21a7a814c6810bdd2226079919e910f422c82a90408ebf13dc320875f0d562224443869d1c7b40a45db825f02fe036463bc0f30a5131ce639864e9217176c63b475f8a3a2e2c88392b314461d7c444888702fe03640cb890b1c7a12942518a5f0b2628ca71ec2dd09a629242368e3c8ebf1d7c5c552b39112221c0cd92af17150f161e284c8a56313ec5db505d88da11ec82e908aa55f0bf417d80d899c3338493d52ad89e2448a955c4df0fdd01fe025807e880f02340498406a55304bc24a927f09254a9e09782b4a4db49a493652a5825a326c951c623196d4a8613982e30e811c1630a8617021d028e0518704a1af032486b529f8c92125294ec6210c260aca94dc46d08f948562108468926b24d490a529985be1d0294bc5d9042d4a5613d8a02a4fb49f457052278fbe01e2711c5371c4546763249226a23f49ac2f75105828a125a7bac2e3223e46d27b8c4f118f53db6317917e83c31cbc0f087029e3b09cc94a4f138cbe196c5564f0b8c8a4412711c5bd23390c867b683211e15386e7ba8f89043a38aa706ce0d1ee2388c1108f1c9c1b383410d82251c353836706821d1e254a5617182d2a5270ac439682cc9a1311bc684529189721332947cfd507950b2e1658fa0a457030491541e1a04e078410e8728a51b06e410a418383060414099528b830a280a834c20120d14a2624e84a114ed4a1e1e78535066215528cec01f006646722bcc4170af147e68fc8078a50b10c424b4935926a129c51a47418e8209fa941c12d211e32dc12d81f6a503097c2f1527f885e0e0a657c635195d49f655782df14c549ee1718310a4f345bc3ef4a35945a127451a52778aba2702368c62d0da241ea93ac997093626d221dc997136a10ec4cf52658c8e49a4312525ba4b649924c5c2e3141925a64b3897b05be262a4abc9692436255a939c18d092d49be06180c1061149b6324910493c312744f0526984f249a25c3c051170d279e4f3849b13f549ae06180c50bc549a613d8034a4cf1094234496985ca0bac4b44adb84ba07da553c68f0d2a18cc55382e315b536f60308dbca4cb29bc1758a2488f316cc23c52638c9211cc13d8624a4bb2a6c24d8a7e96a749745a95261825a326c24b84710705423e324908e95ab04b41574ab9a4c22ae424d8ad4a4c3128424e8ab496a72c4c24d8b52a4bb128424e8b02a4b70b941718a16a4ab2b2c26f8ad4a4a705fc184525188e20d02927c503099537fe6ff9092a49b18940838494a497) (q (ReplayFast.packedGroup 6 0x2e8c0db81bf1bba3784167816b0e2a199c1118233127d4ab60be8dd8a4e7034c3625221831249ca87dc7b50ef9410e0be8d2e9dcb003c6f083770aae36e274ad2ed0112378269cc28703e92d9607292588d7f103c3c9914b1dc9058e5b28deb1bc64e046fa8df102c6103c2f48dee82c703bc6008de926fe377c97b8ee50d7e1dfc6ec820302c6050c1438d391bee37725b2c3a516c9341e19c838296cb03bc9c147eb84be402c218802d01b10fae167815a841f37d420980e70aae08fc06b837d07d6376402f81750986377c12a8de11b4e1ee42e785d30b421a346f68df3041e4122261c17500be0a3400591512256466400881ea8017002c0068b648953039c11f825b04ae377c6f093731bba35ec8218d0687d70dfc3f5420f86fe173424484f11bb248842638ddb1bc605bc68084c3096237c4044823f174a2e841e984a91bde0fac2c3891f026a464437b90ed02b60b3c1078de6895305bc02f80e721f63a54254883e8b9b37d420e841f083237ac6f98ded1be20df482484f10a02161c5a985cd255a4e56587849b169d4e4e119821b12850ab66ec82ad1bcd4e461208d06a71f2e945d0840f082237ac9ad8df2971f04cc6ec42658482086c5c782648ab705dc0b98dd91bb6156c80bd0171a9d4e361d08deea71705746ed53898112092c8a84cf5866633d29c3c1751bca0a846ec52f7847e090412182471bc2377c97b8df4a4bf06ac12180e7086610b46f9925f1bd94b5e8a8914b26f64b4a92fc08b081e018c9bd92d30efe452c101915103ca05dc0b982871bb2156c6ed5017a6f6378c073803b00e61b5487090171bbe094492f5017a6f6378c073803b00e61b7439c86d521c2405c2ab826724bf37d421692d31bd9099e6f180e7048e36e4133821b1bc1405e92f8ded085a1cc46fa4fc781de346c6a7937b00764e1235fd37f1bbe090c0778063180237c46f483271bca05343bd90170102377401b83ad035637bc20780e725ae1afc3bc877f1bb6458410181e5050e0a346f38fc706321f046f0537fa70237d412e856f03ee007c9bf53819bc64e0407790f101de01ec6f4841d004202046f88385075a3b946f7914b01ce1e4c220844507a63a6c28892211be54e160728072a70702049c0c14d1bc91e9e3d384aea6ff405c6f2537d81ce11129bdc38d1be1341e10d82668fd34dcc6ef81b701ce1fa48a587b9083a018c39885571b72367c6f0825b1b4e379c0ba8dd903f21d8e1508de48e630e3c20e837485d31684120808919ce086c39891610ec61cd48f28d0705d209a29bcd09b1bb90cf6215833ca6ef0a746f24d978112365a9bac7c11bb54dce1288d4f0ef637929b8c55d083a452c8cc8371002a3b62128c0e704a20e3c85252f187ce4bc2107c31d13a506a61218061154a45b40d481af0432083c6f053239bb249c62448df2a47f3fdc6f24ff59bb234bc93843f187e2379c0b881751bb64b446ec43f182da2e945d0869b063a0c22185c40f06161fa43c1914b0f1e0dc491f832526450c2e215809300d205b412380e7081e174c343830b06e2452c3c9923f088a0f4c2879221188200c46ed817102de379c6ec825b055a03647fa819502650c2e0b68ba517420c941939221107237a426a83f1098e376c0b8816f1bce376412d831d055a0c2a9b7d2471bc94db66f2936b828e4da66a79367872237c2923c0bb028a04146ed817302e237cc6f383191a52491c27b81a08fd7094c20983830912155c6f98df10d1a05e42e98d4d0f6a1faa9b2c55d064e10741bb4fc7835a086c8ec8dcf99524aea34bc697086e14a22b2c56b0ac9370e1ce900a84c71aa406c890b04c62eda549ca931b860e3c7e34a93870e0e2c6e749238cb62a4a48fc91f12454d469a8857b04ba10c49ac83010bc54d8e5389361a0ba2b329afca5b15b20b7c551535da6ba28841758a6aa6bb0b941718a12a6b7120424381c2a6b315ec0fd527da4b649f256bcad7093a2b829abc46f09254d562088b7ea5c3241c9704cb7a4d232da9a9c13111bd3a3e354930a9527197432f8a929a6334c47474e9ba6a63a6c1ed8deea6a70f7c1ea8deca6a315ec12e843126a21aa42f1472381ca1c8c972535184ba15ec218930b0bc54d3e37b9161122d4d3602b83629c6b037471a534b86524d2a98cc0510c524c629a5c3d525ca16843c8c79118e20ef29a4c05502314c661989318a68f4b946325345809a0462972c3d525c9168e314801f0b454d0e09a8114a01b189c8064b7f81ca2dfa9a0c14b16cd4cfe31382c517014cf61668cb69a0f0934683533b99f6100c99cc01306dd4a46292883c992f11b464b84baa317042c0ae498b85ca262a4a0c94113053c1e2db89de9c5f012c03e4d99a316419a6bfc6311e0d23962db85b311c9226632e865f113121fe43f8c309aab198c06580c70126023c9484d538442087472d4d5185f22e2a670c27319c1232e8a592d29163354c4588d5104363552458c21d044235fa439c8b111b2232c71788729afb155c1bb4d539aa635f41128d98a66f11bc2685335806600c413e4cc38b82330a856c65b0b661f9a619c03108ea30cc85684c88d8719843614bad8a022eb2999d1dd05e14cc633e86790122023411c8166a65f05fc65b532d8c0e19f4338867909120df41bd8ef506464cae94085eea65316dc70a4ba786322e9a993c0e501c6) (ReplayFast.packedGroup 6 0x3d401881051bb6021c0958159051e37d412f825904ba378c6f38de11bbe4ddc1678061021237ac2448df315ea37b46c2841721b10426095828f1bea09746ef82591bc206bc362801d1bc601840828ddb04be379c1679377020e0564043810901ea00bc5d28ba113ae051c0ad87090e0e47d44568917083608646f981db0916157a0a3c01d0256030c1478df504ba377c6f182591bc20dc46f281af0d8a079c0a38d4f00c24ddc0ac81051bb6021c258842b0dae479420a840f06d637b46f792c91ff24ab2215c4b102560a3c6fa825f020a09646ed8de71bc20b3c00e80c304ba377c4eb8de5035e1b140a38d4f01ae00c401791610ee2245c106821903b6470429f85531bda37a419583b5071600f41a64147828e43c21b8c12b051e37d412e8ddf00c204146ed825f1bce09646f082cf1bc64ddc0ac80d7010e1b1407a80310e3a4664876915102b610541b8428f851e378a1b8c4b1238237b2147c28f1bbe37940838109005e0a8485581f8851f4ddc1478df3083e0dc493943eb874a0e0a1b8c15900c204146ed80870d8a45448a58c1104060dc46f5855d1de23b621b8c159020a376c04386c50256035c084810700622e945d082f3060f0e1450342f38d7a49642ab803d27050a3e5d1937724e6056403081051bb6021c3629151091237ac9b3937082b304ac06181051bb61b140118029015605cc0b88df31bce10dc0b1825b1bea353c6ef84891bd64d9c852412b820a376c1798deb025605cc938412b8052008c111815901b2346c1478df51bc6104c06d812b1bce15f46ef81051bb6021c0d482f31bd605640828ddb010e041c36280310aae0e0c825838517360e841d28df11be637a46f786cb1a9d0bce1478df50052008c111815901b215f46ef86c501b6058c68d937b214a353a147c031020a041c08481590052008c11180d9174a2e842be8ddf0aca34cc06d812b1bce01846ed80870d8a0bcc34d8df302e622b43da828f21f637b2179c223061a0a7c6f2428f82e612dc940868709dd05666bb8de1020a376c08481591bd610bc21484311be613446f691111be905661478def0afa377c1448d771bc2102c03081051bb6021c36281591bea10cc2168df31bda05cc96b4159835e102c0828ddb0d8a3b642ae87251b2e47a40b981591be60cac2158dec851f0a246bb8de1081603140958de70afa377c0828ddb0d8a00a42118121084a37ac6fa8df30aba05cc6cb428982c64e046a7415988164dec1b8412b820a376c07a802f025615d43838159086610b48ff8df282b304ac0848107174a2e842b285750e0e04146ed817101ea00c4017923f02b237b410b88391bc212c41f54159806204ac91f8449020a376c04386c502e215f46ef8061020e04240148023044603646998c1123ea15d48fe870701ea00bc5d28ba1042e178c6f086870d3206bc16782f3122e1894183815b051e0a2429585b502b148fe0828ddb006204242ba870701ea00bc6f990fb23ff37b46c282cf103543ee8e083cb09aa132a699cd331be6105c57a8dec9a672e945d084891bd6103c6f78d33082a37b2699c45f1c6e122c3124575825611240828ddb02e215f46ef8061010e042408386c5006222b42ba8df31a66103c2448dea9a6704ac0828ddb02e2021c362857d1bbe018422488ad0052008c111840b1a3603622bacba51742104420d8deb0aea4e347684449804600a411180db272e03642138dee825704146ed857d1bbe008c01482231bea04ac06d939701b237bc2118425084237ac6f98ded096e112240dc2171bc111266c890fb103504ae6fa81051bb605c42be8ddf00c2021c36291ff174622b48a887b5229604ac2248deb26ca34cc6f4838500fe4da2224c1051bb605c401880230052088c2448df31be21a3440d8d4d096212dc6f78ded177a112480251ff8aae37d40828ddb02e215f46ef86c5005e085c6f08d971747041c082841f083a37cc8258dea8afb1d8c5d145778aee15f431250ab97422e9432292f4974700bc0fa46c5a15608fc01781f521561b146fa825317451b16855823f005e1b12855cddf0492378411f8d77805e085a57ac42d1aed20de0bc9247053e379a3c8c3850a2210443ca937c8f1f05dc0b981791bb2376c6f3878f026a48fa3c7c03d0a224d52365c05d0a2210449cb87c50f1e20dc9cf83d3200a12c41e6424d974a2e849ad8df31be214446fa81bf1bc209340448413272e00cc00f86cb07064b6c1c283a51bd2353c02e8791209211bc0e1848d1bb234bc0bb90ab233d1e4620984351bda3a6c9cf85a106521e42365cdf51bc209340449397018a10a41bd8ded0b421b2c03e8d4e8d971444209805d07322bfc37a8bff16222bd422284e50d9547ce13c91f323fd4e86209825322a14e7e9cb84351bda3a6c206843ea29b0e1c8a6539d8ae6377a9cdc3991be14e6612784c2a72f03949395383973637a2956c03d1bd1410e1c3806c827f0a3409f4223a4e6088c0bf8de684474ab482182228a2717a46fa42238446377c0b685132703038c6f1537f838e085a9bbc0e324e54bb60719216a4e7058c6a7422382fa058c1114ba3a6ee379a59fc57303ed088e6ec8d4f2086088a4ebcde11bba378c119821b127d088e0bf8de7030237cc0bd8ddb01a6088c0fb81f524e6155c1438df513ae1bf43dc8b3e844705fc6f3817b1bb6))) (q (ReplayFast.packedGroup 6 0x157c01b8009007a00ec4058de91bba1dfc2a981b70e7248d40ed442182c6353c36a90e10e61099e1268deb1bc6058c6a782231b3e377401d855f0dba1ce413381f708423802126c573049a15cc11184311c0115f641b81771bb115d66fa85a110b915a601e83950e451596143936f1bb1157e1c793848ab70e642888b73270914ae20c8395269513be1ce8de91be20e140b18d4f0f1e1b2a0aac15500e512a60d5803b270a074438c86dc885704d409941c3838607da196c40f070e2f020accdeb1bbe05646ee842b1bea094493941598486018c9cb840b26e637d421684331bda37cc045832b26f64374055822302ee37640b18d4f25a61dfc8f482030dbe01d40ac8135065910ae92f9016884337d42168ded086637cc9bd832b0116018c9cb840b036e06fc6ee8de1048243742ad82ad82ee05e4156424d849a2cfa1b8c42f174a2e846f1848926b6376469783710daa44540fc81f7050e096c09381751bcd0fc61cb8df0820b02ac08286c11bb1041636a83f11bce44540ba8f4701b6030c08281fd271e346a1f8c0c31b3e377406d8223053a1fec1328de087df00ec06d807287d702ac09a8d2f208a37921b5c24326ee02ac1119185233201d414781351a5e0cb61438132860f4ddc222428b9bd200f41cc87231bda1b7c3ca86d5222a0e64055842919b22e6c6f487911be612246ec8d2f051646444428d00851702dc0b784491bb50a266ec81751fe9092e6f883912216411c6f382a11bb234bc0ba933a82570e441cb8deb1ffe37a2094cd4b1bb504961978dc2820b01743fd8ff31bc23774044824b00764432056d1a904b602b46f085a1020a37ac7678ddd19ce378a056c4191b7243842ab8573015a37aa082c25b065643848d484190b42378c6738ddd1afa367a07ac0ab0056006c01680931bda10546f5856d07423b5a078d35b03ed02ae01880ab1bd604946ed80f10816106c20a8df31bda131c8e040f1804600a411180f11be603d41448df50866036468d80f506d603c46f981290256377c0558deb020a376402f86c502c64dec6a78de324120a2c3bf91e904061b7c147811f00e90a2e0558deb26f60a246fa80f11be6058c6a781051bb21b1402f80f502520dac90485e5086604946ed803125a60dbc6f68327098e0f246f483ef07e10a266f180ab1bd604ac6ef80f11be603d4011802902c6149c6a782511bdd03d60958ddf015637ac0828dd90d8a0a2c14480f51bea15742618de704ae378c6f084a91af637bc39291e91b224d946f68ff91bd103d60958ddf020a376436280f504be09646f38de102ea0a34196428b8256377c0788df3024a376c0828dd90d8a03d42638ded01160a241838df504be379c0ba828a860f0a240928ddb01e237cc2638ded096204ac6ef80ab1bd604146ec86c50aba130c1e08de70b42095c6f0412b825604946ed810d021642aa095c3071bc64ddc0828dd904b6379c0ba82551bc202240954307824a376c0868031003a008c014802f174a2e840fa81f70ad24992094c0230052088c06d939701b210946f740f1805e0c1c6ef812904b634e41838ddf0252096c0828dd902ee1b1407a80f1225602248f08de081e300bc078855703ed04a66f380ab1bd603d40828dd907d604a437f91e9224a0c1c6ef817700be1b14144912b27123b921f5c3071bbe0a1c08280ab09b604946ed810d005e3bfc0fc4307860e378a1b5c02f0112206a183d27326ee04146ec8177015637ac362802f035215746fa830701124be46f04307820a3764362817701ea34bc67d41a998724ba41bb4125820a054438280ab256d03c60558deb020a376407a80230052088c06d939701b237bc21284211be620646f640ad86560dda055c1631a9e04942ab80f1050e04146ec86c500622e945d0836b1bbe0a346f38de5015a02ac0bb816f023e37cc6ed842f0632042c08687c11bc206bc0f390f30daa0c1c03a40ad86d6377c6f186c526ee02b409285571b2e37840828dd901e20a346f3828703520fac043830f26e90fae9bb81a904d600346b4873686d715cc09240ada4e6041469780ad016e04942ab81051bb21b1407a842b2321051e6f38d031bc10496018812507064e34018812507060e140828dd9086a4e5c1b58df307d6353c6978147016e05bc6ed839d1bd2467c36f879508820f4c7498e9a889300f49cb8723088237b41e98e92828f00c408283eb1a9e34bc9cb8dd901ea46440a3903308261b6c6fa919f1b8637a21f5c031024a0faa1b5d397020a37640bb841124e6051e018812507060e140828dd90d8a03d40a3919119f640cc00192c6828f04146974125820a376436280f5081610bc21484231be637b46f7817701164e5c67d81631a5e353a078c1051bb21b1407a80f1081610bc21484231be637b46f7817701164e5c89540f1803a051c1b58def024a03c46a741259bc64ddc01881470706155c08286c51a5e0494215d0330e424e721b5c1631a9e378c6f881050d8a049437e90331a5e080c1cc86db06e20a3c6ef4147820a051c81986db02c6353c1b58ddf1bc60e846f78d2f06e34ddc8cf92db1bd10dae0b18d4f028e40cc36d86fd04060e14362828f1bc505660ac8072851f4b240acc00703c9051e0b18d4f024b04146ec80f51a5e0492095c6c501ea00bc895828703f1042612e857b03fa0a1c17741058d8a) (q (ReplayFast.packedGroup 6 0x2b46ef824302b237ac2148ded085e37cc6b3873304d60c3c0e38de1044608346f381ef0d0e323a0f7cde3015a377c121937702c6353c02e80f502b237ac2148ded01161bcc3dd80071bde10bc0f78df2841b378c0568ddf04864ddc0b18d4f00ba03d40ac8deb085237b404586f30f7610bc6f980071bde10c46fa868d03df35346f841c7800e37bc07a81591bd6378c0568ddf0486058c6a7937700ba088c04481af1b2e369c8a8855723ea1ee48c2812b1bd20cbc0a38cd91da20e0c6f68df501ae16843ba820d0ba20c3c17186e91bcd051e0b18d4f1bc602b46ef838506d504ae01e83952709001e2f481591bd6108c03581631a9e378c0568ddf26ee088c00382ad1a06378409585571ffe37a401e81470f0e46148cc806f023e27620a3c1ef02b237ac211812b0aae0e0c19281c71bda37d4111806b000e0ab46818de10b4203d4055881f077a12c41e985ed0a4237cc0b98a031bb504ae0e38ded1bea05646f58423044601ac00382ad1a0637842d080ad1bbe03d46f182431cde35ea003c1c71bda022c0ac8deb084603d40358de3015a377c1219377044604ac6cb8007028d04ae6f180ad1bbe090c9bb81c71bda022c0b18d4f01ea05646f5842305e6155c0958df0800f03d46f180ad1bbe090c0b18d4f26ee01740558223154a2a240038287051a44342158dd8855b379c125c17502f24c8a0f7c15905d1071e0ac8deb049605646f5855706fa02b411181591bd601ac8848de31bea07bc1308de7066e024c21180f51bbe090c9bb80ab174a2e8481c84c31bb2121424481c70d4a00d401b81ef1bce05646f580f51bc64ddc0568ddf0486130c6ec84891be61a340bc8485066e108c0b18d4f00ba2e945d08a0704aa218c88642558156088c09a8133053637920f7c1591bd6108c03581631a9e378c0568ddf0446340c6f083a119b2155c9788d7b1bd243cc01e86d507e24b2207ac1591bd607bc6f780f504aa37d420c8ded04970e8466c41ef849637cc6f180ad1bbe090c9bb81631a9e07bc1448de702b237ac0358413081a37d46f68093086d09562e680f5849637cc6f180ad1bbe090c9bb81631a9e07bc1448de702b237ac03580f5086d092e6f180ad1bbe090c9bb81631a9e07bc1448de702b237ac03582230822107c20b8def1bea37b412f910883df05646f584891be6104420f85131bdd047e14380ab044604d408f8b8e83831574289415982c6353c9b381591bde378c0568ddf0486058c6a79377214a144a0acc3671bc602b46ef824302c6353c9bb822304a205641c7840f1bea07046f0809104b203640338dd903de209c0ed41ef82ea092c6f341c1815a377c0b18d4f1bc6090c2079377071e1b242ab82511bea0d9c0ac81c11bce097c0f7824b1bb22e5c0478ddb02e637cc126c69b2501092e12f822302de376c0478f7301b107be0568ddf0112103c0b18d4f071e378c121937703b7017490441c1815a377c0d78089081e058c6a7838f1bc6090c9bb805d2412103c0b18d4f071e378c0568ddf048607040f2872521e61b549648009179d07060ba8564815b378c9bb81631a9e0174056823f04ba095412d8df51bc2379c04481c11bde104c0ed8deb071e07bc6ee81b70fd2092c2ab85d30b9e1a342d08df31bda33e4185914d1bd1092e0b18d4f1bc64ddc056823f04ba37d412a8de1038237bc0ed8deb071e07bc6ee84130112092c6f241db83b607046f780ad04aa378412e8df501ae378c9bb81631a9e4b6c2b98de919b214ac6f641db815a09746fa8de3038237bc12a8de10112096c6f3823f01924ddc0b18d4f070a07bc6ee81db049a37aa0edc38508264ddc0b18d4f03b6155c82382ad036e01a40b18d4f015600dc01e80351bd20d440ee424d82c6353c2b984ef06e237ca0e0c0ad1bc6070411f825d1bea09546f0825b1bce09341c280d726ee058c6a780ab06760bb436a80751bca1b0469742ed81124ddc0b18d4f00ba088c8d4876f0f061f142e8817902e21a1c1768df31bb61484286820d188212c400a881f1bd90cee12e8df5083a0ba61d08dea849b058c6a79377070a022402e80ab0b4237b49788de9007a01cc36a8de50d8237640ba87c5083a37ac22b916683df00ec03986dd0e724e420e0c0ad04aa378412e8df51bc62e945d081ef1bd615cc5de8cd9067637b42d0824d208e46740e08de4849b09346f041ef83de0ba49788dec85d302b412a8de104ba37d40f7841d04b6379c6f1937702c6353c02e842105d23772210c1b719f107be0b18d4f1bd20e2c0f780ad04aa37846f18421208e4e4c6ee442182c6353c6f4838b007a02b412e8df5083a09546f0808904b6379c11f8de326ee058c6a782ada70e49620f7c0ad04ba37d420e82551bc64ddc0b18d4f0aae07bc1568ded25e237a401e83270716307a156cdf51bc2058c6a785a1132a0e2c6f48cf9049b3774119821b129d02b60348223049a37bc8848ded055a02b46f542ad849a37bc034822308460364016857307422ef2056c24d1bde01a411180ad1be6109496a80d91bc217a42ba40ad82c6353c9b38415011609346f78de326ee058c6a785e91bea091c056914f24b2155c01d8d9f1bb902b60b18d4f0156088c156817902ee379c6ec80ad02661b5409a807484cf15f46f2424d9bc609346f582670aae15bc6fa824703b710849bb81631a9e) (ReplayFast.packedGroup 6 0x2d1222cc10b17e9113e0a6808088932fbc26644418a76085a13ec10704f910ae97c8232856b301c24842b3a66a0ce20e1c2b3056a096c0e1442184b607f21f8c2eb13b50fbe280900687d7103c22043bd857e37e21bac1d903ba17048f6437388fa0d2c9184371a55e3a3c485436b8c7e13ec1a8c5df0d390cee837830b90421d4c328924505a50c1e0ae8161030e1322174c98d05d2266a179c095043a0c82176c0c317bd0ba64c6834513250ac607580a4855b102426a91c1080108de11b86a085470b7c1758aba85330e842f6428b882e344a144c17f19fa068a133c7f50bf2150a132c5b70b662d6212ac0eb04a30134050424b8c8248ea111c4df10f1083e32f8c50841b063441541f58b7e1ad423141e38b6222320acc9a303c6056437a41ef88e20dfc24a41e780a601240a7415982b2078e31689ac82b317540ac41c78b8e08cc11e868321a610120e0c409080a0cc48e041598c5e2cc40ac8b3c82c703145c5830109ee21ec22c812d033905663178631148e13dc43d8ac90d562a445c5830104be0b742fb85db1b6227d40ac8af30942394a0acc5c1119e2344227858f0d062cdc61b92df22c9051e3398681064504ae7428e3f026e3582094c927093a24b208fca93072a3722082c2711c2d03d6779847e816f17142aa40ada0d61fba055c6210c260ac200ac25f1a8500461f9920a801303fc5014007923e3a12002c00525ee378a002c009000e036c0b18d4f000a005468d8411082600446f98df51bbe0a246f28ba71bcd00560028287002a377c05b80091bb2001c06d81631a9e34bc85f4015800e346c008c0111bd6058c6a78411082637cc6fa857b06e10046003840f1a35001600a8ddf0022001409a8de5053a2eca002c005001237640b78ddb002202ac6a54005802200546ef80ad0012376400380db02c6353c02e910d000a00ec6ba8ddd050e03d2056c0ab015900560088de506320052056c087025100560b18d4f044602b46ee81ab000e036c061801102561b5487981e5050e04146f182651bc2079c0048dd9002a1f040f1816f1bb504160568ddd035604ac36a90f303ca3794008800701b6058c6a7805d023e1f1418c8104825702b46ee81631a9e00ec004800701b634bc03740ad8012058c6a78d2f015904160448087001a37846ed8fcf03c902b600380db1bc602b4187875d020902b66f180110012376400380c302c6353c1118015015a05dc6f98d1b020a1b7c3ca812b1bd609446fa869b061104ae00380091bb2346c0bb8df302de376c05f80bd02c6353c0558ba5174212040958147089237a20a3c057065e00d424381bc8257001c68d81632736353a082c0071a36036c0b18d4f273601d2056cde3001237640b18dbd1a9d00560048dd9000e036c0b18d4f0112021c0578de11bb63f3c85f4011800e036c0b18d4f00ba00246ec8de702ea02b48a89199224a00546ef828d0256004473c40f5836e001c06181f4802b00540048dd91bce05d40b18d4f00ba001c06d80ad0f8a1b540828de90186426c07a8ddc82570a340f24105800e058c6a7812b1a3502b600a80091bb2379c0568ddf051a2102056ce95002b379c00a80ad1bbd03d600380c501e902b605680871bb602ac111815c815b00246ec8175000e036c0b18d4f00ba1f1436a8105015a04ac6f441059a36001a056c0091bb205d40b18d4f00ba001c06d87c50daa031405f80bd01562e945d08de505320a8c0568ddd01eb3f1c96d8dea815b06dc67a4015800e00246ec8de701b602ac1118559271500266f881631a9e001c00483991a3500260048deb091237cc6f881631a9e378c0568ddf000e036c1b58793002a37bc20885110889005607980068013378c0568ddf0486002436a90e121e603d408281c103ce00541b9410580121b5487080f51bc602b46ef824321e602ac6f7840f06de00540f282870176379207ac16326d100260b18d4f000e036c0558223001204cc09a936d00e900260b18d4f1bc602b46ef800701b602fc05e80ab174a2e841438649001237cc2418df107220fbc03980751bba00f412a81bd19ea37a2004c24302c6353c003841b1a364dec2af828f00122f3c39240ad8156088c0568763026502b600380c3174a2e8409680ad1bd612142468ec6815b04b409a800701b6030c0b18d4f015a1b5490b9378815b04b409a8de3000e036c06181631a9e43846f2936b2136377490b81050aae0dd420e856f1be9001e0ac8deb028e001c21782671be5001e0038def02b237ac03581631a9e378c0568ddf26ee088c0e38de71a06378407a85571af643cc36a8df107d61bb207ac0071bde05646f581631a9e378c9bb80f51be234bc1cc807517360a2a07ac0071bde03d40ac8deb015a377c6f181631a9e12246f88df3073214441b58793060d071e0a38159049637aa0a3c0071bde03d40ac8deb00d6378c0568ddf0486058c6a793770156088c0e38de1028e37a401e83950256496436a808b001a43cc6f681e508520a1c6818de7051a379405d8dd8828f071c6f08091000e37bc07a81591bd601ac6f180ad1bbe090c0b18d4f26ee0174111832f028e45440458ded0852340c06c8de704b2083c0ac8deb011637b42148b9a828f071c6f08091000e37bc0ac8deb00d6378c111814703de0e0c68180d91bce096410741ef82c6353c02e8de326ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb5c54d46e18cb2180696288168a2f145c54d4591a24e2aba281cc8f04650cfe370809882530cfc4688128867f18ec2378f1309e2202a094c2d901a204a419f447b8b26299219fc6770d06449c2378503102a205c83387cd0f3e18046cc833f077a11ec54289ff068a2a642c88a7688f7419c30188170f3e11ec66e849b0b26243a281d2030cb217f45468a9d050205943a285fb02d605443e183df105e132a19fd2030cce205c83387470f3e09c41428d9910ba05940e583430696054419f9148825303440944429a316415c0ae41298b0e04a215ac2e312ed0a6e23782b4825319dc34187ef0b2630241e3863b08de0e0c247849509b6301c72183b10caa04a44cc89b709360b5a094c129218a39cc4bb41299ce625d2068c5030b26140c47484f109b610a4468829b08de0b6444689f5110a1294094812d096a2c9c50e80d1093a2af2068c64f0ffa3fa40688926943b127454249f5910a463c55e8a85103a249a2ccc5990411223628188e909e20b6433b868108ae17bc2c488d10d0649ac446450391d210a4324846f0d060b6433b868113ea04b424a85031c8633642b689d30bdd140e28184ff0c9211bc33e866f23160ce450349f585b223a427881a093d7047c57449d981be12ca4ebc34901e9266e3258594924f463c58e433f8d061a0419f85548aef19f43378577057123a6214846f0d0631ec60388de91af25cc2d8897691a31a0c407488d88de42bc92781a2904f13ec83d47f9a1ee2b4a3add18f155d10a614d82d90d06203c3ad882708521fe4446918d11ad2236341880f0cee1fbc2c6858f04e20a043a3888d10122abc5a98fe48ff31a0c33b8a670fde16342c78a6f15721eba214c8270eb60b64341829b0d021fe446882eb0852136c056c0ad20810ad615a84c891a31a0c4078677158a1fbc2c6858f15c22d4c3d747f9904e1d6c16c8683101e0c1434082df0852136c27892c30b1e16345a992c0885311bc63d84c902a2301c3fc8493203a125c0e58337085240e41ce8554919f41fc618482785b20a6c3ad8827119e463c2c68a16919f0b6414d875b104e1a0c40788cf231e163453148cf85b20a6c3ad88270a1e33842c6858f144a24d43d748278d06203c413885d9482233c50e48278d0619dc3f7858d14aa20963d7858f12691fbe1e38bff09e214a422a82b48eb7209c3ad87ef104a16c46708a14904b3384509481989e21af23f7c75b104e09c444682808eb7209c341880f08de0b643ad84cb09b6209413888190b6229b417587ee903309c443c87efa41e1fba3adc82710320b643ad8825944216c4511475b85b21d6c53585b114d91d6e31a81510d060f1c23786770d020bac3f9875b104a1fbc34884db0b92132415a84570bdd209e34182d9101e209c56c85b115bd209e341880f05b2209c2d888792226296a413c683101e2ab44688a60901f11bc280880f2059206633b867d0d060b6414d846f103221742d88ac1104e235e5468a4111a309c416f91da90330b6414d868310322874533827105d60a0439e8fe9230e1fbc3f984db22e1206614d8819119f338450748199032136c43f488d85ca18d423786830cfa19bc33b86810e7a3fa43a48c310d2232bc26d85c9023a13242f792e3092e0e844f5485d88de2c8c413c501175a2174413488595162b0c6708b2c856b11bc15a8c7a860f185c24a429b8536163414d8307111a22142c784f124b92236183829b0b662234442858f09e24e52446c2d9110a136c27885010b1e2ae47c68b52910b11bc3418c7b0992301c24b8493066e10a42c79038860f1ebc183485d9c6e1322183c5b3155621742d98307161d21762c7829a903b0b8c40e482788de140481686410d42450440dc18523150c1e1a280f4853716dc2d983d30d0619f43378677103613c427f83071c86217424583cb104e3ab46fc829b266921e69ae935e90bb16dc40d84f10d060c1c72185b307a611bc8b388270c761252420cb07231e2bea41bc3ad0bdd0c1e183881a904f2d1c8c78b56860f11bc34184f10a023104183802f20ea0b6485780eb0186085c1194759a58a1d6240dc3d3103311bc3418c7b0992301c8b38496901f1904405cc0709251fb630b860f0c3a188c9bf47e98a12347a267c307099d15960798564878f0f1c61947c581124c223dcc6590fd91e4620a88e88f1f103c8214787845641da0f0d0eb03c10c0e06383028f0716fc5e5477f81ba4bca3bac03925f51dc603492d48ec71704382436b8d560daa3aec6411e111cce0428efa8e6303b498b47238aa22a9a390c5c104791c663578d248e1316d48d947078cc63422382c2d904791bce2d8913e8ddb16fc87746e981d630aa365c05320f11b2612c82108c2b185481846c582f21a34804411f823e2a4c1c8838d0712370208fc11f0d8a0e5c1c98dc68d8b3f0c1cc8dbe823f047c7e246c19eb63eaa35ec6b5236d0d7e197835e8d4b0d2c24e8c8a895712ac7bb46998c761404816913d1fee235a2fcc5d5210917962828bb68bbf17042e9c37504790cb68f4832c8ba3172492545cf893e14522e6c1f1039115f626b86c28af7055c40745758c523c0a2b2c427002915662518e908a872e2c00a86f48a5716341ad451380a23ad227dd1cf24f513be17f8ec88987026c1e1411f823e3f4a248c2d90d6e0c8a243c35b06c2014480f448582ae) (ReplayFast.packedGroup 6 0xede09686490cfa19bc606849524c6188c238872d03da00d215bc33d2092125207bc0d105b203da0a9c25d0e5903de8678a6914ce342c53640cfa19e2242031d05d1595017e096864900d201ac06784950612188c3964045808a00841bc807c808b04b416c80f703ce01dc022927f03e6140c157401780c6054c33b8683002e065c29484f511360644117805e81ef032493480f6845f0b640a582b70612323c12d908f04f608ba15bc14b025a19f4337929d15aa498c3b8822fa68a304c119405f80c6054c0688683002e226c0c890b705b2017a116c6772051082e8ad830880bf04b409a8e571c8a3a7c043816f175e4494819805f061239ec11f825f01ce20fc2098ea280bf04b4722805f026a3a2c1058d6b029a3a12105c6db01ca3bbc81593a11d2e3a440928ea282a7018c3418677002e14a427a80d1032242dc09a82d90242054c853814b028a053472b8d6b1d16391474f808702e201740728baf224a40cc9d086db1dde3a8c8158e970ada2e6c74841bf80ae154c5d441538cee064409086830a52136c44d90b70d02054c0df8a0b1b9a29ba0dfc1bf1432285c8d68fd6837f21fc6e68aae82a7054c0df82df21aa3bf49618484837f054c0df8a4d0407055c30041bf903a0b8c52581571df9054e0a98a27144a18b402d415382a6052c9b0816d85d63a2a0a9cef91f420bac0ab8acc828704640a7401780c603440c890b7002e3be40a58e56824333bc5e3401780c6005c0a2812d09d1005e00b80630a4204d428780d1092e41247ce8f9902a63af200bc0630cee1a0c29081911a4631dc0a881350a1e034416c867d0cde050c09092e3092e40740b6842320923f6476688c302e62ebc7c086fd0dfe080c3dd8bc7050e46740df830904b6097c7b28017056e3f6c74385cb09d906fe37a83a120150486096821f02421bd4182416d9a4604d424b8423118605b41058ed502e6105c0df87b50f8a173a105c1351a46125c21188c302da090410c816f175e1bdc37f903322c21eec0df822d04161f146e9814d1f6d082e1db8157041508b611684191fbe159400d802902323a82116cbaf0dee31c4819816f048220fc3e280df1ba638e4074873107a63f2c19483ba82db3e0c75c815382e61caa0a1c0630a4204d428780d105b208640a992cd045a08bc0b6817102860f343f786e11f061cac75c47ef9e7e3ac4395c4b7082e3bdc5d746e1826a06b448b872b230a44949768baf0b9f35cc0a68ec0879b3e0479b8ecd035a4d3c5d74143828a050c7d8824502e236d402e80e31f6e021c25b8417079905b67e08fbd1ef205cc25b841709ce1ecc3da91250f8a2ebc6dd90231d89054e0318521026a143c06881531f8205cc0b68ec5092e2ebc82486ff1f7a1eec0dfc4b7082e139a0b6c1451f41054e0318521026a054c06f816d254a06fc2e784e91d81173e122883f082e3eda0dfc16d037e13a63b08e84837f1484068849720923ec20b6c0df048a05c403186770d0614840c88c77026a143c068814b028a053424b842302da13a40df90491d9a372c7c88f6489d33b546e98d791ed105b606f824502e21dc411981b7226a41240b68ea1037f021c25b8417079a20fc02e8d7282db3b3415b883e82a738ac0a58004821341349a440f78c9243e465b40a381ba22ea031c1530d0e034408a80a309f213d407b84891d2e018c85b8e5700ce0b64341867d0cde1a0410c82ed0a423f848118c3706123a7c06d8d6b1d1600142078e7b007205c4122815b096605b474e40f7814613e40a9868705b203dc937819c81ef034405184f9216e13d408a81530d0e1a0c33e866f0d02086407b8fe101b603bc0758e8b1cae391473d8109048a39ac1468bed05dd042633e866f1cae391473d8e9f1ad600140b8805f048a00e40ad8e9d02da408425982f11d46103c3728e97224a4d6c084416d87a60f7c7658e9082b70f5c37040f781a23ff2051c2d902a604a406881151cae1a0c33b859102fa4b8c24b817f02da045405181571d163a8417182eb059e1a3450f8e751d46192415c81bf2269028e7458e4509d203dc534815b05ca028a274c5cf1d41054e28780d105b21a0c33b8153025216440b6817d02fe4c2c24b811526c6395c7458e451d4213a454b85cf896e412474e44e985be055c1778e9909d1054e06884f7160213e426d82d90d0619f4337868104320bb42908fe10612036c07780eb0b9e22ac54b860102a6045474f8d6b1d16001473d8039048a11b46498c9707c21b8620684b28c030594387870b20a61ea465045cf89ee14845808273022a3a7c002888720ce03d41f08343034e2c5a2c8cc7703390b5e2b2889a82531a0c33e866f0cee1a0463b817b1fc1034633b868301a23c4c60384f117fe11bc2498529092e19142308cd881a304a446880d105ae164446885cf224e2a722e7c75b0cbe382a28bc65f05be2dea16bc6010dc21964341846f099604a416c80d10fea414c16b904114dd0b5e16c846f01a204a426d82d70fde19643f3882118621efc33b86810b9e126c4058517142e246453f8435025a12d48d687229017196417192230b92420483847ef8cb21fd4829904115350b5e32c82d70cb239ca370c0d12195180606886e1219604a446886010eb62a72300c15101a21802370c1510252234406886e1155e180632f86008dc3054406886e085af)) (q (ReplayFast.packedGroup 6 0x2fc09080f11431048627b86a102fe08da078c887149902fe02f8017015a034416c80bf214e19dc161819102422e2c4d6815719524afa05fc05f017e13dc4bd40bf80be18ec00b82d90d0619f43378677017e064411b897a80bf429c31d82d90d0619dc02f84db0a52054c09483a1092611c420b405f815a21fc00b80ad2436005c05680d10262284423686930eca3fa43d48695008b12ec2cb8a14802f017c22d80f1008a02b400b82e30cbe161c2c082d722f62dea0a1c58106bd005e0788bdb002e03c42c3805f08c2034402282e10942056a02fc01701e2161c02280d10d0619dc29481430406034402281430d0619dc44d80f10a520b6427c82b709ea017c0cb850301b1050e022813199c202b2078c2d90d0619dc34080f1025a04c42c884f709ea08bc061846702850b864438af8845f03c4096867d02621a0c340866f1fc103c6324822f09f203c2117c42b092d03c633b868305b203c4176837317161a042c884f513a6050e2f185ee81e3050c078845308c2498416c89d281e3064433b8681045e4c7c07841438cee0ef40c88143008a1924056850f01a20b64340822f085613dc4e9820b057209bc0ab8ce1058e1212117c64905b2125c24a84f709ea274c11741438c92050c24b849509f213dc27a8521045f188c16c86770d02082c15c80690cee1a042f7825d1b3e30dc6dc82328287005c29e84ed01a2192421584f9216e13dc1db8045050e02b410c8143032e08bc5cd8e511c92395409a806b0cee1a042f78e4b049e356c0a683a50fd60aba127c24301ce3c5c815414385b206740a1811501b649bc6ad8e3b1c92393c09b824f05c242fa29ec6490a4210aa276c649085619dc34080f104ba14842f740f18cde19f432480f108571a0c33b8529092611842388bbc876f1a0c33b8423212d0dce324817f061213dc44d8bb70b22118493042d78622473c84942b7910e2362101c4db09ee0adc1018930856f12940adc8871689011633b8017008a0ef42c988f9094625aa05fc0bf0a51054e0948496817f429c4e9812925c6125c2c8817f09d901160688045113222a46af88a50b661d2c449404585ae13dc0ad82d9008a02fc02f819c808b0b640228153032e0b32116c6212201054e11680d105ae19240ad82d9033a04b415b84f501b2274c27b84db0d06054c311826f04f21254215926906e614f42e484db2016492c2c783b68857172406882d90d061a04010832f06fe0ffc29e80a10e4610ac41081cb22e908b616b82d913a608b20a9c69702a514f654b8aad1a162a32281c6770d0213a62ec85ee86e71a0c340809d08090b5e068815b008a192405682d90d0619f433786770a5231dc691812925c6407424b842301b2150c46f919d160211ac16b82b905ba11841c18b7b06221d9c3b4879910021af42c0917b21260dcc55142d783e611845de415b808a0b640c882cc808b011427c813125c64cba022c6770d060b64022859109ea13dc06890b70cfa19bc3408219022a39340a18d6100ba14847418fe101ca49bc0758e7d000a39dc0b882450072056c6138e8082871a0c33e866f0d0203bc7f040458c920b643418191025a065c03282d70c464b8c24a84f709ea08bc06c8045029d019600c802300ca050a1dbca9515562a2c5c98aa085af328c847825b06120b5c37a42c782b246ea0f6d27f181904a60a2817d0b2102b600b80ad0d0619dc29480d105b219f433781ed076e0454094859102fa05fc24b92e309d213b40ab933d058e3932276c63b214e0ce41d08bbd0ae6191c16144e9921a128c1d08a64876f02b434186770a5219f433783b70c76429c0a2849725c60e8419c84178b0e2ef21dbc2d901a2005c05681ed076e105c4438a6e882f12844438a64876f02b43418677232d07b634186770a5207b40c8841714d218ec85383bd046e052c0a2814d0242287c5669041092e124c1758745074211ac6b1879f15660e5c23e41ed8a52164448d817d0946125c1d08ab2815b005c06882d909b602b40f6891b094a128c5658593156507b6101890d094a128c23d8a6e819f055c1db40ad85b2005c0568677077a033c06881ed082f2b2c250846115650f360f98ad483db11b40f68677015a0ef416c801709ee033c0688b0109b6118422d81570af612f43d687b10f361c541e684a115860d1423e43cd956205a41f1847c83db19dc05683bd05b2005c1e680ce815b034427b8b0109b60b640f680ad141629a407b863504e211b439e8fe90f52181425d868f0b3a29b2056c41705d602b21e6ca6f0942118453243bb88da0ede25e8ca50f5907b65138a71159a11b40ab84bd219a1eb2067c4f709b6034416c81ed05b2033c09a84db01a21a041db83bb214e052c0a2814d079a29a407b846d0e7a1d143d487130f3e12ec0b5847d076202541ed901f14cd0f3616c80d1002e19dc27c8121216e136c28783cd082f080c50f43cd85d6393c7448e411ac62ebc1cc87a70dfd0eee5378acb144a055c0b28c5d0fe50ede16c90930ffe421c86780f7a0ca282a067c67701a213dc27c84db05b21a041de80f703da082c067433b82ae0cea0f6ca7104062b3207bca6f04062b2a067c68309f213dc27a8197045e0b6402f812d0c92034485b84db0cfa19bc34080cf01b203dc1e1809d056e0ffc1db8481065e49a42bb872d0c4a043c0f68c850a79) (q (ReplayFast.packedGroup 6 0x140489e8dfb02ba13448b3902e8853203c2c2415d830a057423b84288b2f16142cb85cf89aa203a2cbc5850c0621042808dfb060e17ec3fa88010b2e13b46538b0e8b2f0c1c2cb8e1f0b9d165e8468ae70b2e2bf2302c5b91e0d180e2c2860189a6203a2fdc5b70b622ba22e8c5c7207d173e48f83ef12691676280887a8237171c08d459b91b61ffa2cbc34b00ce17cc2fa887d1fb916164b58887131d130e00c874b08b616fc35484fd0bde130c4854577a51229fa2b2c21725f2095c34f455189ae116c2df86bd078603ac75a80f7004220e2276d01b160d0c1e32f865b14f9045e2808492819b16fc0d340198aca0062035c3272579006642f8019243e20a200cc019033201aa05ac623060d01ae8c7885080cb43cc36a92c8804b089c5bd40238c52171428f4019819a01ac0328019004a0afc42f885510b245e4317852d0ffa211432f82730c0a11ac011406b8b1e1542032c5890aa1009e0139178804b0094032884a80d3171c11e40678b6e1a92032c0b50031008e0358067253d00662b28f9f00ce006403288328033348c26d806b00ce30348c7885109ee019403580690046006408b88351cfe399c27688310aba492a281c5031e4115962c98551804a212a29ecda31ada36aa281c55d1e5513b603580690ba244b2272c62f0c622582271c2570fd9137694b8594898317ec14085fd0c0632fa25fc3011d1d0dc61b892af04950bc61eb82f0897b238c25dccd1216512ce8f08232890b011c03e447b802e08d2215c6710cf614a220bc4171c52039c70e441781be03847c343e3843638121ddc0170479012602483bb00fa030c6cf81b724850f86042808b1c050f763248495181a186c31183d9a33a49b21ddc049036e163c0ee43b78d56441a1b9c49708de14321afc04903b90cfe0818c128253134c358846f214e18ec278812909250bbe0c0852885db1aac71e42e798264d242aa42e187fa30aa169c04f03b90b0e23385ee841306bc1248208856f10b41e54203812242820f6c1ed2039071e25089e082cb354c0024161a06a2eba0adc0890482454209cc95d093a2592090c7911a2e4b4a07bc4051fe20ffa068c42d1d95018e17f9106802f005c09c80d101ee018c54d88871669018e09c80d101ee26ac0318157027203dc4bc406380c604e406880f70cee0594387870b0e2a1c4c829879b0f52461c3b5906506220b74090865d1cd227e433384db02b6285c88e875a82b746d40ad8c548243410454a40f780c6005c16c8677043203dc090888708da058432e81c70e8a1d1c84387130f3e199c3b3816b02ca418c23e831301be126c02083e31bf2026471a86e5224a2ebc0d0814b040605346ac41c7a0ca06841de895482c304d40d0412181ee018c06880170cee0b640d083bd1bf204840b09041210e1d9c18882df0b2628aa0b0c59314e904860a5849b029a35ac4b7849b208203d43a28395222d03de06880171346221c4b84063802e0b644c080d105b225fc16c8063093603dc443847a81ef04e400b80d105b219dc53781570eb24aec16e81210c9203da090c2d9027229bc0ab875925760b7400b80d10cee496c56b864101ef071c1dd406384320b6406881390cee058438087bf01ee0a1c09083bd00c629ba090c65d20c61e843cf87150e8e205c82082850242243207bd05d01ee08be36c906282c31e64831410d82c242dc85a810d006203541c18498840705140d041c18d061a040e041c789b649543508ae082b711b48318e69188a11f424d84dd0b360f642a080430ee5054e320832f0fd20e0a09cc153027209cc32f801701a219dc820873d0f52461c0ad90cf237617d4315815902ae419c1698c55097a130416e84db0b361a845a8415ba0821d1c4048fe682a7463c00b82d902a6056c55a82d9002e04e42c28ad10c5e09cc8dd415b82a6005c09c80d120821d1c404815b02ae2bbc2c291791661056e0ad813904e60344163415b8272410439e918704e60b4c16e8f1d18aa1d1438987a902a6197c00b867720ce05a404a81c702b60f7462241c79606190435084db097e166c57f415b8272410439e918704e60b4c16e8f1d0f52005c33b815b124e11b4320921882b71a0c1aa8c05076248348dd4153827209cc00b80d105b219dc0a98acf165e055c820873d0f52461c16992bf1e3a0b745278b4b0c921a8426d8e6882a7005c16c81530ff204e400b80d120821d143a38713101245e40ad908b1661056e09c90410e7a461c0a985b1002e03440ad81570b122bba0adc2731e3a0b4c16e882b16a1054e893813882773aec89791548273005c098d18f12e1048609d813902ca05ac28c80e500760bbc1f0833e81e3071c2f740bf93162a0205cc6a10f86136c28a40ad893a418a02fc17f2615011607780b8807f1efc3b383110f16145200bc03f015a03c416f82770cee0b6400b80bf00be034402282810e7a461c9778ce1090903c633b80ad00be0b6400b80bf007e01148c68aae808b47c401fc0ad002e0b64068805f01e2285c33b80bf14320b5c068801705b202b402f80f1142219dc05f8a191602285c02284e509c6443c50b8a192006286450b87150e8e05ac14291cb10ea00fc173821901be12cc8568a14808b208c2a891cb210e19443f382810c060112078c677017e338407840bf8c82048202fc01701a20b6433b863b00be) (ReplayFast.packedGroup 6 0x23de0f680b691d73b4c6878d7291d316f429b855491c73d5409b8eb290db375443648d996ca496406e8e2891a323446c983971ebd23461cc83931b1d230e48088f911ee381c48148bb9b123cec1c78f32915701541b0489b848601ba449cf951f350fa61f49214911b36547b083951ecd09de13b896291130bec131406f81c609ac909806e910b10243ef487d8186034c0cf44bb89763322360c0390009179e360887d0bce36ca1a0c621068121b64368fa89103080414a487d9e220e1c6d6487581ae460a436cdb507163eb2107c649025a083a42cc4d70d6a116c1e183a385de0e8a1e1c45b07861af2414c62f0c5a1f12412c643247904e68f88139144620943af8a61212620243b6927b142920968f881390607463c5294139827247c41818551105221622adc4110ab50c0e18185bd027218a43258017058a209440c845b03ea1af407d83c310d3163c7384825a3e2196c4128d5f0b6628a442ec4a10f5d20962c78302901f097434f4303a3e2217432d83031abe16c452d90cf14250c0e1818139827247c43258824827347c4325813923e2196c32987ff0fce16c4407485f84e621b242ec80110b3196c6af48018b6216cc51d42678c9e1ffc40087c904cd045e2378641022d215632f8e1e8607135c5c58303057908ee048808d0475154640c855090a31704434484b88da46fa271c61725f2138c34f484581ca01c2420ce71047920d61a18ca69067136c35e48318b6216cc49441fb83f617ba417c37f0b291c5e2e080c30fda08d2372c50b0dc9074638b81d0905316d42d989c883db14cc0f644f38b7e417a155c617055502fe32580be857b190415e44c389e6130a161c6b50585002e058800a819b116c06647e98c821fa21e3c4d5078d209e0ae8b0889fb1aac27e43e1810e0f82349c3a10d2515ee32f857a852b196c14a41b380c206ca2adc0e50ab5078e32d81e2851f090c147400b815e002a32bc0f30cad208e32f88ea838f071c4f3481d8b6227c240bc33300aa0d8a2cfc19101b114262cf85090c6919ce33986770469205613891c6901f463c527480ba31e2d1a3fcc24325cd1fd6318862f14ad1fce8c48b468e930b642e087490e751fbe354930b0b2e092a3f5c65f0cb625da3eec4a512711f4e252893a8f8f196c24e8b508f8b12745a647bb893a29422efc4a50bbd1b1620f86c48f6b1ed44e685b1139d1ed62da85b914b11ec607582388f5b1eb44ef85b313c91eb62da85bb15d11e9e07682388f3f03b48cd457d8c52170c2be479ba2ba259a3c8c9570d2109de4e289b312ee09dc4d447738e9208d23b8d29505711dae6dc82348eb311cc3ac476985fe177491c431b8b8a17fa165cbff22ce0b2a18ac31506351d960c6850c8eb712744f647598c924aa23aad22b21051d268cd823883db14d40f6472b88be113406c4715818a03540d144fd8c860c0427e86a08da316cc1da91a28bf7336444045df893a24ca2cdc4d30d0916666dc8d9f04690a6e32f829a8aef463c4fb4545980e4cda243c0c1018a143223bc2d90bbd1146228846501b111d617f80d88557188c155849887bb11d423b83cb17ea1332185c30b0bf62c12169c23505a608e219dc45b090e1e0a185c5fb0b662b9217bc62d09be413a176c87b08664212175c19700290b5e09783dc857b13dc15e42cb89e246f215ec6ab05d90a8e32c865b16b10a6e32d8a9e85270bdc06c427785d64aac26f8157061509262369233208104160188bf4817f041405f8249219e15dc2528199121d09264ac81050b3641ea082c959017e0574318824916a60412124c15d1b9a12940cc8924841f13c49ab40bf82ba02fc107824904ee0a4c16b8ab88527057405f829b05260b5c86585b715621af440c84db06762aca149c15d05460a4c3f942a382a23c4c38a429b94f22994183887f16f6136c2db86bd14e509de124820f02ba2a0455d8b5304ee4afc149c75510020a8a13bc15102ae3c4c57c4249841e057405f8a37145e283451a829b14560cec26d86bd22d628a2107c15d017e1514318864d0ffe1ff43a98749059604d439587d30eb209dc3f982d10da20a4c0d782490eb618c432687ff060e083c8ef8599057a2eba165c15d017e0c14165475ba2762ada3acd13b14c91cae86a8aba8a8b057451b8a0d104e286a19bc43523d50b7e2d8854480b7129402d429b926a134c78984f117fe0a6c6038337092d0a8e32790930c6228da05fc0bf143602fc1518a64817f02fc16f898b146d06f611c81bd05a51a0635486808e4703ac8cd471582ae2bc234ec64118b1169e3e387dd0b4d0bb6176869c8e03030c80746ff818a03540ce46e58a1203621edc3db0dca0f5c1ea8e248dcb3e941ef8e2687b738a47d783db1f4d0d46320850906a11b86945930b14051b660e68942876f0bfc1db46cb83121262358c19b0b2d1a96415859486e31d741b84203a5a2125200cc01904050f7600c83dc85db006417643d980320f6234bc0190d95150e00c85428a73006429c437180320dc234ac0190fd5005600c801484c70064131469380324cb2347c01919091a0600c93068ca3006477a463580324aba301c0191111165e00c890a889700642254585803249a2293c0191a05134600c8c36886f00642934429803210da06cc01901b100d600c803482bb16142cb86390c4e198421484d508de)))) (q (q (ReplayFast.packedGroup 6 0x1ae68c78b1a8d4b1a0413386a509c616c459588c70ed2190c27e921f256224ac0cb80d88d4b424c3ff8799210e1a8e8658541850a150488142678b6e0d2c133468180b604e2133c2670be617c47094229845205aa29dc0e918560eba271cd5f0be217f48dd41478d721a8c0a38521202107160e284e289e700c43ac42ab8d6a0aaa0d6c53b0359139635b84f28537196c368425384a61b12132c38b1a310296320913080b7099402d8763053621ec176876901490a6e02d82650e761d8c14d81ff0d4a17242ea81e30fd6139470c899c8537192c02d826500461a0438b85d50fea008c14d861323891c5e3b186a5908647ac07683708d03210c35888430b8247ac161845308c218d4352426580b6008c13286810bf227bc3f58cbb23c62532340c265004627bc65d893f10aa24f2151c27104e62552132c05b00460994151887b09b6215c340893a8547008c4f7897310aa257a132c05b1aa2279c02dc26500b626843e589c484cb016c0118b2304ca0a8c6af406780ce487c4184067a43e24da02dc71700b6424c3ff90870c5a4104033471780b6008c8658613a31e1fca02dd0930ffe421c0cc86130c5a1c5c02d896c8e2f41044884613a2d6066401190cf243e244a2fbd1eb0b920b7a17bd30323620bda2e6c25f0619133699a8eac8933023c04984cc855711842699098814f1c1c23780a6842b15cc15540238b02008a05bc649025e11cc91740a785521262011c0a71c4608543258023059a27c400b85c50e42023407480fb0c2602dc2e685f68c27005c3b580ab13ba08d22fbc629016e01441ec45cd8e2e30aa10ac58f13e2029c086c017021a02dc3748720814f0854053864b0b9a163c48f45cd8c26481a10ac5bd0c52008c2e680a70b1e1ebc4e489051242196c10a91c5171617dc31782dd1b62487c48a45cd85b6166a053c58f0046173405389f107de136416d8fcc8c271d6c3d745cd814e27c432192b1124d029e2c780a6842b2c046af40a7814e1ebc414875b0429029e053802313e21ad42de810d0aaa184c89b89d309ea4caa10ac7c72389029e10a85cd1686008c05389f08e6b1ffc3cc847e814f1c0438a81f71736029a2e6c6b50b7a008c4f8880f00f21734309cfff0e3617ba2e6c6b5226e1474234c2db0409029e324812d256a1cb202cd0b50ee1008e2c7802313e201643258581123e0aec053402393e23544011422d93c627b2011c22d0b8a0b6411a805913e2192c234891f0b8a18a416c898f250e388c97c89dd23d601e401144698b8a0b6411e80e9033227d409688f6845b192c4f88059045a448c48f81c725120aec096827303da36c416e8147032a155460089f4845b01644e481992196249210ac9f10b7a04342aa41c3968623a202cc58100b106b613c85cc814b0604268405980b227c405285c505b208d40e180a70359070e15d81ad9c46037e43e8216814b27c402c80a5061e388c10a80a70562037a053ce230b7a18a4941862104f6155417380a709b24a0c30e8195063a2b540fb8adb01ae11a480840a7825a1adc2ce814f07522732052c5bd00b227c415d830f1c46085405280df210a43244278f1b014e0084805811f0247463c4c840a5861e1adc05280df822a38340028e631cea39ec0d6824101be09a439a91611ec6476202cc5bd02461ae431485550c3214dc02c82d9046a17fc97c85250bdd043609681ec80b318a44f881230aaa188430986190c3e04340e1812f0246155430c86130c52187c4f88621021a070c0968058821b254c09189f10aaa0aec08a80590c2608b485b84f9021901664a9812313e21ae46a881150aaa14d429b80a51236020402c803510ca41b44394953859627c2091c5bd13e2354448d8c2b0ec627c46a885bd02122d0c35c830f014a08540cc807f1c1a39ec6b58e631cea038c09190cf12a527d648f810905764bf2487c90f140527c68f887af0942163c1838d5f145216cc51949e78dea059c35849e5a46641924f1c4a70f591ac60c986b093c3171411e4427884e277e2198cb481474ccc05149cf830e03622cdc6b50b35273688f8e2e814b029493587ee924b12842528924939312843d6498f8d72166a4c5c4d3099526062f4811e8acf159c606481389aa204a23ac30108e9258e22b83ae92bb1e7c9804097933e025c4a8493b91fa12ac4d748138cc241822d3c5a719910a565618add076a2b2a100c2011b62204c14a406792e2019c4b649199232322249cc6ad05f6441a372c1950dc924663dd91c484af170406182570ee608e41fc85ee901f0cc48b947ef9e3617ba225c44b203d13b6237914088432464276425b84b61fba0fec1fd0842203a148c291204e1a7a0c2d0b7030a061c350455f8076157a499c1651cb124c648d809e924f13dc93047bb8c5e18c43dd491ba4d60b0a437d1d30b96430c41043418c460d02302d31309422d222ddc60515ca16ec4f1486b883a0dba432c86510de21aa48cc34506922c8248bc13924f9166e331859a921b24346dd47c78cb21f1a1e3c3c709aa355401a48d194ba193a442c5bd0aa908ce9bf82328c8b19b4331866b00f24bfc442457f88be03ac20045398c8a14e42bf488d91a22232449c893122e0e5c1cc8f92922f36a41c98da29127224c6d5490f830e125a486cfbf072a3eea485ce9b1a623a32484c90509462422481c18122f9) (ReplayFast.packedGroup 6 0x1ad404b81cb01a214a426986bd02be1af435a852909a603441d583c90b02025c0e5841b15d62c2c15287e5076a045414287450e2605ac04a83df1d363a0c8f78026876b1af457588c10322065c2cb8b0f16260ed4488441b8d7a1ad429484d301a20eac1e48581012e17241a288c9164a0a943d087db20c6128c1c4892d0322065c2cb8b29165a14c4319856087932c541a28af68757025c06886b50a52134c1d58af711aa0a943d0847f08fa128c235892f193606640c8819714962b2c2cb918d16890eae04b82a50f424a6a152c1cb1bad057e2108b3b017711b485d40978d7a1ad429480d1012e02ec21084d3021326ac12489788177034435a85290d0619b433f86bd085603a408491291bf2125c2398145017605f483e819d01d608f42dd815f131a1b642a5415f94f2209c6708ab6821310ac35a85290cda034407486bd06b6047c0778081029a37e2074d00b1bf218ec0188471092605140be82a50265025e2c686bd0d6a034429486830cfe03a43748109047a025a074c6b50a5219fc06885550a6a402c89040d18a76106c35e86b50a52134c1e480d10dd203a409a893300ce1a0c33f850f0b1e08f40af8593024a0eac9a489211b163ce479a8f3d0d8210545bf453b8d6a14a435e83c90dd224cc341867f00ce163c11e815f0b264d244908e6288371af435a852909a60f2406886e901d204d449980670d0619fc20d853b00ce143c2c7815f0b2604941d59349124215e46c1892b1e6114ee35a85290d7a0f2437489330d0619fc11e441b826a0e1428784af0f46438441492d3047a163c2c989211e46051475743c981d2065c0c881350d6a14a435e893300ce134c341867f0a1e163c1e48593075e14ec0a6823d12423c847948f1f12523c9a1e4c58f032e019c21883c90476036412c87b087934014158859312420f241ed814b12150f265909165165103a635e86b50a5224cc20d86ff022a019c26986830cfe03a41e4823b047a1ec42c983a501d60964268868903260b34095890087931af449982b1022a019c2c98097812e0012074c6ff0b1e045403386830cfe164c1d780ef01d243c400e8021047a222c1e489211c8e242c73289371cbd1bfe2c7811500ce17240628431085a1bfc2c9853b0ec6242c0028921164227cc5948e5b043a169a49bc4b71629106e35e86b50a52134c06886e9022a24cc03383850d0619fc287858f047a164c03f81251242397472d8e611cca357472f841b01c6350496949338d6a14a4341867f0d7a163c0ec87b103724be2495c6c116fd24a61c492d90efa1e94257410f8c3e1884087469989aa1a620b2c1651265249e7958f8b044a38b2490d1fb137924562c0926a82d331740b4418d831a149a489c6671fc6471201fc49f213e00fa3f3c799210e15043f348f791ee1242440c5b5110122ee45d8d8707320e346c149118b662c7a436c83d252236944364027918e16342c785810762009c0118b1315d62c2c53f8b0f0b66427458f40278396163c2c68581122229ec0138a7e9223072c463858f0b0224442c7858d15d6072c41185b3161d24466ff8b0d1eda46d454049058c9e424c3178b0c91ef0b240ca82c491e707540e9803487e30fc44e8427d837609f2472cf531f5649dc7da48c798d6140491448c585b21ec2439cb0b1626172c5874857848637da0d5c1ab16da4c72243c495092e11bc243407f875601fa42ac08d01261012427c55d2079118e31484629063127c4da43eb870e0faa414d11521c2106c99c8f96901f05fc0c0913c900b255c4b447f39b423dfc1c58f7c8eb71d6c4c145c381862da2231c5c308c51fae7a7841b1ead1f26268823c8f8f17146dc81f701861dca382c5c503aa027438245378b8a14dc0e985548f631ec43b9411b8cc6135408d47598c921d623ddcfef075d1ed6395840485a30b4482c906286b30d4c1ac85848ee3116c0e04681836e1a023b5d05502d51d7e2dc91a68af7136c2bd444989aa11223adc34912f905960028165044a39b23acc27b254d0f3e75683ce8e2f134411c40f78b7e1cac06c86ed01ed1b4623880348d8b0604917468b86021caa340cadb0bdd184e83a8c128bef2d9c5eb868b17b112f61d883430979141600d802d06c2101a1e2c0d301aa178a185c1ff0de50c0e28283c484cb099469542eb806643d216fc1d900b50b460ab89f8817f02fc09c4209a3ea0822133c2d90b8e115c2fb40bf8d8a02fc16882670ffd0b46329864f224616243dd4267817e421c8328302817f02fc8f8875f14c102fe84987ff0f920b4417582d904ce171c402853f05be17248f5845711e602fa168c30b05d6424c3ff875306064c840e5873b03fe0b444bb430b85d6099c325845b23d6172440882dd1c1e1242175d0930ffe421c32c87e70a7e41943da42cb89221624421817f10fa40ec22885e323d5099e1338067039638542d893211479099e03381cb2651058e16e882480cf019c011826702c6463c58c41638d02019c011826702c62c8c32184fd118a1da495880d9243e065c494416380b6008c1338067157e008c84984fb150d019e03384e304ce008c309406780b604e4133802300ce0b2c59c8d5e80cf016c09c8267004616cc03388e510ba0c2c3688b5917161bd40b182ea8da316cc8678a9e8d73005c16d46a5869611f2133c2670d4a1ae4362c5b109c5)) (q (ReplayFast.packedGroup 6 0x1b5488a876f03be05ca0f0c207264905860b0878e837702641e983df04a238420dacf5510e206d47a681bb1b1a0e5c0f088c1093a22fa0f0c8711eaa07b455c81b51e9a06ec6c6839703c205745a98c7f19c2235c14441ed836a3d347aa81bb1b1a0e5c0f088710c0a00f448f80db03da0a1c3ac812d211e2b5422c82f5268a3acc9718edf086e105c5bb41ed817e265a0f0c8711eaa31fc14485af036a3d347aa81bb1b1a0e5c01e8871123e036c7a2813d01c63acc0f6807103c21b543778ede8513247c83390d104de423c49a4211890a36320dac1b5269108268588ede83d31dfc9a28e10836b07a47a780db01fa03fc8268eb31dbe2ebc8198f55036a1b6c06d83911dde1dfc7a983f71c2107a602a8c7d19022e0c197835d07a607a476f9349005e040407e8eb3041214cc7854209865e036c66c838324fe1c6c7a880d708163d5c5d784b70dee31c41df8217109907a602a90b083c303fc17341bb813212120dad0371b1906be11280a282e72ebc76f410786561054786877e81b74d0c73340c380aa404a04cce670182030c06284d11c2203bc6c68039036a041c7ab81af0c2e188c0f080f31ea602f463e8c810202465476f817303d202640dd8697064a07740eb853f0aa608647a683df17e21b9c1a640998182030c06284d11c2202140778d8d00723d140798f53020e3d5c20881e101b63c143ba88d9044a1b5c12386e31eb20bc404c828b1ea107a67a280c1018603142688e1101de36340f080f31ea6014c02a8f051e9a1dd411291dd17e106d608381af0c4603cc7a981b5099619fc34184d501d638447338f4503d2014c02a8f05047a3d3411283df128907a60d78e67020204620dac1af0182462a083c0f31ea6041c7a681b501de363481586d521c244543b7878f1e9e12247598baf1dbe399c0efd1950962131c6248f50836b03bc0838f4d01e63d4c6c681b51e9e031406080c309a238441ef82ce836b1224471410781e63d4c0838413081e06d47ac410783be06bc0778d8d020e238c15487611ccd041e0ef8d8d035e078406280c101861344708877f0daa44540838eb3175e206c76f4107835e0aa40838b6f032e065414441df9e9603ac70880ef1e8a09140ef81711dbe2ff473341df9b1a00e404281e101b649620d7c21101de36347aa81df01e63d4c1048f4d03d2238c7f581ae83d30d4c0618f4501de36340f08e350432089410e81e91e0908261a98f4501de36340f08209056e38d2199c40d1ea108261a980bd03be03bc6c680f31ea631f464088e31cce03f4245848909060ccc34b82091e9d0d4e0ef80f31ea60f4c1eb83df1ea23fbc7a642cf81e63d4c06d83eb0f26452c3c742099e8a3c1410491dd1d75077e0798f531eae077c2888f54856f0864112821d1e0a3d0402b902483bf3d5c07581df1c210a2e1e983df056e0cc47a642099b1a157c78241df83be03cc7a9841103c208243c991850ee908460758e10841307840798f5301b611120f4c2111e8107860798f531eaa0e640efc0ef1b1906d60928f4e835f12247a7415f9c6a3aec10c821d1e0a1b247a04091a1d20c8a030c3ef21be247a024c76901b101060f08078802b19b433183d30b8a086400a91e10092074c2a9822b13ba4be46028409246e0ec4824843510b622548a287770df21cbc38187f7083a01040f489d8809300548d78c2d0cde187430c86110c3617140af835506a6210437c823d23c21c9c03080910cc60f4c008809b07ee01e43c287ab0e5e10340738243235a1fdc80584290f021edc195828b02e6495a00ac66f0de219bc2e282390aa6198c33083d304320054500885b1ffa01e43bb86f90e521e143db85e917760ca414581df0e4e1e242d08208802b026c2e2866d0aa6101c10c83ff036a01244348663209245141d886f90e521cbc3d5889522321c9c3fb840f035e10b400a86eb059e05c47e841b58b8a46b2024c1b500921fda19fc46d0d8d0abe9138684854b1dac832416b8d6e47843b481c505da21ec2b282910572062c0dc84d10ec5057e31485550cd61892074c0ef089d02ee2c6815c812f18dc3198a62804f163c2c089050f5a470a00dc0270f5e03a405d809700361af435a8529004e019c39180d109a619fc93c890b117a129448e81990322065c09c80d90bb24982074c0bb0d7a009c03381151826405409e8199032e00a42cf801504ba0abc09c40bb812e006c35e86b50a52009c033872301a2134c218842d0bae02ec074890b202a0f6a074c30700ce072c5718ae915ce12942368531123a35fc89b8a2881771af4033804501763a4474f8d6b0ad23a7205dc6bd00ce0cfc84840978d7a009c03380d1012d006e06886bd004e019c04b86bd0d6a0344294867f004e019c022801b0d0626048058033004226042b6843100ce192c25080bb0a86075c13687b08177065c0cd82cd1a79006e00d802d06ba402c4c040978aa60d6a013c6b50a5219fc0688097004e1a0c35e80bb0b1a0d6c83a82eb03b21ec46098787056e242a05dc6b50a52034404b8045004e134c33686bd085602ec29580e90b1a2b92074c0e9130102ee05d834908ba221c53940bb8a7e0d6c2c381cb232630f402282eb1da227aa013c0970396034435a852909a61af4013853f0842057c05d8b1482bf1af406880270a7e108404b81cb0b6e33342a486a4804f) (q (ReplayFast.packedGroup 6 0x64013858f008a16f402080170a3d009e00c85810b7a1ad42f7802703a64be4040891b002e1dca040c0270c5216f400b86c2804f16f4314802705b61b0a013c6b50b7a17bc00c858f008a154c2c687d720162604183858f004e265a02fc823114100662c685bd0d6a02042f780190102006a00cc08100be06640c881970b021ad428e80ab086600e40958019056219142344019803203da095c05f032202ac0cb80190b7a11ec2a840f78b7a11ea055c0810d6a16f42f740818a42020432086b522b102062de845b01562ffc04040aba2d24bc429a85548103017c0408191216d020602f845b0046160404080978a4a1484229845b07ba262a040d22513821484229846108b602045a28b5f0a62498404b833f14c502060cc852101022b748c6926114bd02060cc85211382489429885cb01022b2c56182950b66169493087e1144a11b43dc40818b9602049308335147d02062e586330b660a6c84a82e31529017e2de86290d6a163c02f8193033605bc040819d028e008c072874b08b617bc2e481df092206ec07b8555019a097408a8eb50156007446181330255077e07d831c8377017c0b786b5033a008c072874b0336064c191849101ee144c06b88190ee105be2de86290d6a0c6418f859b037617bc0b782050c3201e42aa920b07e645bc61341bb8c5216f42cd86b508b6114c29282ae833b163c02f819b010216044e085bd0d6a051c0ce85ef08b6149407d81210fde270c4e389510b96249a0cec58100be27042e4819d04b21cec4e1895112f214c4440419d80be064c2c08147033a180c0b789df0bc5067606480cb0bc5051e0a386b11aa2211a0a3c6610b7a18a435a85ef028e149418e405f8d6a16f402f85ef234218a416680fb0d72147a02fc5810376017c233816f018213dc35a859080bf16040dd86b500be06720ddc5bd12360f140ce41b594fe4c3457b417b8d6a05de292851d02e7006c2f7416f8a3a006a0b5c6492525059622d85bf0aa61604920804f1261058688d89be82bf248462b41438396169a090c629063502e6729865305ba02e440341198ed212fc39541138ed21aa42df85ef0d163b22088c5bf2022416c272844d0c69043e26b9138820f36bc6db410389220b24080c19506e103fe2e082d905f20bb443d86430ed206040b5871681cb135c03340e185460a0206dc951138625e449090688187242c0b289f2814b005c4f040998a120292036c029005e0b5a02ac0c7030e043c01a403988660932004c52124cd0006733800100da3acc07e80391e9a3d540898d8d072e0152000c06d1d6600e47a68f550002143c06d86db0f4a044c6c68397095e01b4759800100123d3c24480fd18261af4033406d80123d3c63e8c8100da00c4080810301323d4c21183a1140d02660a18d8d00da03fc76f80391e9a036c3a8902a80db00e47a68f55013201b41c28397042101b65fe8edf01b602645d790330db6044402ac0db03d100260368e110012041c7594009823a015404c806d1c2242a42e3836700723d3400080db18fa320424b84f109f2005c004851b1dbe05847a9406d80aa000401c80950199015604c82511c2201547a983670002030c759806d0a421faa061c0551ea63d5401c8f4d0712000406d81131b1a1dfc36a90e125b214847ab406d9eaa00e47a683890002143c06d806d0efa40cc3d28baf095e3b7c03380ff182501567aa80391e9a0e24000850f081e06ec07086bf087d00e60618f5300723d3c7aa83a91b1a0e440618f53075236343988e1100aa036c3bf86d5222a046407e80ff02e63aca061c0391e9e3d5406d8099071a030c3c9918502423d440728e110efe04462238d8c81cb0fcc12840c380723d3c0888f55071a103c02a80010a1e036c0a18d8d01ca030c21f8e1107a61dfc1b186db0f4a154c03384ae8287026422341119eaa0e34207833102223d440908793028605246c641438002143c07280c303be10fa090cf55071a232a01cc0391b1a0e7c81b4039800200e47a9845b1ffe01540a140398242384401c8f550002143c06d815f07a60f5c7a8900516fe10442788f5682bf036c7aa83990efe1b7c3ca86d70dc60374000850f087e104c7ac815f1e8904867aa80db0e623d4c0908d8d01ca0e640618793230a01d2090c05501320e7c03e40c38e623d4c04c82511eaa000428780e507320f4c1f98333087d00060618001013204841f68250824304846c68001075a06d2090ce1102de3d340da800107423d3c193838501b61dfc36a90e10bd221ac7ac410781fa4d12061c099020e081c6c68f51000206d41c280db07423d3c061804d2026041e7a88001036a0e1406d80991d660e841d68f4f1b1a041c9698e110efa094481983d3175e05ec090416f80020e9c0da40c3820e3842009c43301b100060bb8f4d1ea606d40618eb30002103c1ce8f4e800305dc7a6805500263d3c000816f0411077e1eb8e10802705dc7a6839d036900067aa8f53036a0e1406d800100261b542c588451b19004e870911506de004c8c8417b9dbe12c48ca41779ea6077c7ab84111eaa144406d809903c23acc0f681771dbe46540bd84b1033e139c0a487b31b1a461481541ed9ea6078475981b501b62ebc0b090331e9e1b6c81583a51b19078604c813d02fa067a0efc58b013206d41a181e11d663d4c06d8d8d2056) (ReplayFast.packedGroup 6 0x447a152c7ff0e1a3132149d0a3114509366648cd1188d05a6043808b189a1c2c3d49187188a05a4851889682d305a462690cd0e1d05a6149816922ae22ba0b4d1570c0225c40b486a70c72455c126888f10ee00fc1524293849a021c0448293114622dc8a982d485270a4c32c8087010a428c154889d0b623352154c1690116022462687110fc616b42c1889e852705a4045808905250a961de882c85370c042688732852b1f8c1b242938eae1f8c2d68587113d05a6043808502d10936043808500da05a645381692145092603381cb0be62c9c2db915e842b247c67841df85ea0a4a0ebc4d50ba1071617e85c1111106f62df91b8830706f411a41538b821ec2091c0170e41046e8f6823c8213170446240a7a4521f7c21680a6818709e432480170aca0b4a053c27904f600d41bf82150a71017e6ff8a82808f02e43ae86430246001c90880470a02151495c40478172001c2a98023068616340844007824602e405388c701862094280858f00be163402380490d521984314854f24c6046c479805309b2081416d831f032a001a053c0470b02054c09180b90b7a1aa4330862905f21ae410285ef0a9e00e405384d8818714d492840478b1e017c05c812302a6011c17c86a90c86198435c820501864ae426c40c3825a0682023c6a90c8623a42b2875d0b7a155429a83cb0c42163401187690b02060c39682b9252604bc07f89970d1e047c02389d50185060e0fb8d9f11d1054e02f80f30091048e02f80490b0216f43ae86a90b1e190c330862902a60e0c01980210a6a0ce42aa81d7002e048c0e287a682471aa42c0858f0eba0e0c01980210b7a054c29a855503ae005c3308575097e1da42f792f909a24c0205cc769097e02e43ae84d08173163402f84bf0eba1aa43218629017215341ac8707017a26ac0678978817b163c2c6885d024502e63b4872b0b7a1da432186610c520ab420484010d063ab47ea87ed0471017e02f80bd0b7a198431480b905f2421443d85e910aa0ee415d829481733afc2c78643030602e48918f63114902e635486431d7e060c0ef88b31c6602e446641df8c863afc0c1858103be22d442f889083bf190c75f81830d52163c0ef9289017225c20efc6a9019d060e2c686a911aa033c454405f9d7e163c0ef858d0b02060c02f88e111aa232423c88c083bf21940c9c0170d65060e45288ef0326208a02fc8990046072c8e2862f00bd05b6833827312f1046e330862924c6190c2c280350c4a06dc94982b9090621ea087c0bf0bbd03861bd92b70da2125203fcbe117c61a12009c181002501b62c6858700fe38841608197054a41f408a80e1002e046c2e3816d12be2694036922d094626bc087809482db0d240ef410f88aa043c126871e81c3164c71081d90582065c83e8627012a128c1a485bf17f2398c4af806d134a135434c831502c205b44b9407f9c420b0408a819700fe3a4425181de80ff388416082a520fa18ec08a8627068601fc38f858701c2060c160819704920aa20c1c183181235c45cd8b6f20a20a6a154c9a512b6214c1388947238e005c2e3849f021e268a124c46d049227944aa40e18b0e3884160863b06860a9483e80e1065e0e741c1927f0d7a40ea070c49508d648cc07042a59c420b040cb81150b1a164c04a835b05d21562034c35b06c20144034409f813e028400b86f0853711cc9264295863e4002145c2b307050a264ea8bd10479097e8058bbd23d5095e12b83970726374212bcfc907323712128c5970bdd09364ea80ef00f6069a108c5e7012908263f48d06840f13dc37a85e9003507b62d9865b18ce16a20f4cc170a79078614f8d2880931d7425f80488377072c142419791f2197c1399067032e06ec47e41df8b2602520ddc5b111fd065e00c8196833b0d148e341978b1a24048c788fa8327072c011406d845e419200ec01d00d90026079800882ef1354181416f8b7e2162053c649014d059612f825682af16cc1f24147870a2422099c5bf0785033e2368157019e1e2c6e74095812a25f40b2814713310256091907d12b205944cc8133054a02542c6876313261d7c4a141658176048a0a3cce112d504ce0e58307234a265409185b10b1a264a091c99702662664091815c8267265c0998993024700640914133932e18b418389950b62471200ac6690029019601d806510ad04ae589918f160504162e58f748157163405589b481ef154c170876281571604055858f0c5e21746b28a2c8157163c42e8afc812f411c3fd873a810327743b94045868a42f2020c553068223ca013c5b3104500662de86290d6a00642a9802709ae03345cf86850afa00540b240278b7a1ad40bb80190b1e011435a80270336466c0208205063e051c35a85bd004e163c00c80450336466c02081210fae45cc314928d040a0c7c2a985810102025c1c18199015621b43d690cb13d2249470d40ab87b6179c3d690cb15d9025e01386b50b7a114c21385ee8083198c8728040810300642c780270fae16342c085bd008a154c35a8081196a17bc93f8981132d020601386290b7a163c00c858d140a1f5c0cd919b008a154c2c081cb08a6025c5de804110da208c53f40278c5216f401380ab0032163c0228081012e0104401409788a64a3a040c0270156025c04040ab8f3e006204bd1cd22d2041404b40818c52))))) (q (q (q (ReplayFast.packedGroup 6 0x160412c80590032049c43a826c824f0b2442188f71206063c0eb409784b245bc2f140318b8a231439d858f0aa6040c2c68581012e171416c82391ce20064055805910860c3c3148219002a33ac7c290110b920f148be8031140623cc0b284310d2a178c11f82b30c561234612819f026a0254446889303862434475828d02d2049c32686fd100e1ce43e18269087a14620e1c4a716a6095c26f89aa82cb016408185c50c520b6411c80151f0a40442c083c5003245f42c6816480631714314858f05b208e400a8f852022006408180590b020f148be858d0062097c0b2c5cd0922441416440598b1e1adc2e2862905b2198c3428059020605943a481f30551059635b85c50c520b6433186850402059402c81c284031adc16c86630c52016400c81090b1e080412c85c323d508062c786b705b2198c31480590922040c00c85c50b02054c80883c50b8a006435b82d90cc618a402c84910b1e054c80881090b02040c10084ff04d908062e280190d6e0b64331862900b212442c7815320221604081884324d6075e967928501b1054e91580f3001217b4882819e82071adc081869d020618a40eb82d905f6163c0e181528207210c1b880190c524b2c16c85c509b233ac04d811b0b1a277408141f392ba1cea0e1c9dd21c6070a0edd1b512e9035e3ae8627002e204c06b41d18a161b2c985412189ae0054090413383a21ad40f981db09ae116c2df86bd103204cc17784f509d213420edc2010412076c849865309422bb43e58b108413074400c86530942264a100c58903e7076c0e880190c9e18bc329909316aa2d7455485b10fa6076c327862f2126074400c8b550bea17c410789ad049215ec35e41db83a2006432980af094205720e8c1d103b507ae5a58cbb13f9076e329864f0c5e424c3258b530b121f120e8c6530c9e18bc02381d1094205742c489b083a3127432941cd922617c42fe91808007000c12941c18006076a0d9c003036506e6001925881f3000c07c41ad800622b20d4c00322d9061686b81f6820703fc081416994aa298c1118a4a82b308bc141410b8c7611c424a400f801e47dc08581590b72318c6eb87d082b3003c4a341118d4e18e433086270411042e2c389a6812708346fd400f8c721704068800f01260b6442181110bb61774407826309a2065467580e58236037a049c0d10126203c07240938a7e0234049885111a61a0c41a8c0481cb1a1c06880b3070a14fc3ae80d7801e170438084d10e56070411e82eb23ae0ab2007c6392562130c007874b101e3dc406c40d38eba1984747828b244103461038661002e136466140bb80da1c62059c9ad015202cc0ae8593135502ce2c780bb15ed02c62da8273040102be23086f509ee0342054c96f014f09cc045d18f058d02260ec8066810f463c142815922fd02160428221044a327a042cc4f043a314a041c32105e6088478a406385424d62030c11b06bd016626a836c809f10944e7401197ee2d9c09b8bd2801f119c2e0809b1c61003643e84368007000c006808b011216aa006c169001e23740088653001a1ffa008c49d02d1003e0b4800d0ffe424c07288f0801b1d4c149400382d2000c006889f0b02239c8e581cd010e02243a982d5113900360b4862f054a193a001c00302d20734187813900170064023400380061ffc3a982b0800705a40e6830f0272193c329862f113e0394001864b00c1000e0b481cd061e04e4327862f113e192c054800f016602bc05880870112013c00181ad00b2002c59f800d1dc63ba415082cd06ee3a9409a8402801b05a40e6830f0272018c338801c801705a40e6830f0272193c31782870116022400690b500c619c400e90491d6e002c7a1400d82d207341878139050e00340588087011602140448dfd1dd63b740089049259a07ac7738ee91dda0cb4392405982d2073418781390c9e18bc44f8643010e022c04480d301ae0bfc2f081f300b2029c775400382d2073418781390c864784001808301a60bfc02c4083a16a478410b87ed005e4a2c15c4003a3c2013c0b481cd061e04e4327862f113e0a1c04182130882000c82490d32259000e10c800d000602c4043808b1db63b840f581d10e39020e0b481cd061e04e4327862f113e0a1c05480b3015e02c4043808b01ae0bfc2f08c3b014e3b840058ea903521224780404f82d2073418781390c9e18bc44f8643009e020c0dc91e1251a438c97c89dd0456034c06b805907c2029e82491332259020e3548082803b42d400e890e810705a4327862f113e1984043808b010a02241a88063185e37f477582310fae4702031c169039a0c3c09c864f0c5e227c1a886430cc2022c04490b50dc2042c95b803108e641241be8cad140d013e0b481cd061e04e4327862f113e190c33a806321c6061433d8169039a0c3c09c864f0c5e227c32186610106021c0458085011237f4775804f07ea029c1e740e582d2073418781390c9e18bc44f80830c022e2c27e82bd076e0dac85b80e521ce0a6a0e6c169054a0b040e682db059d07360b481cd054a212405f824d21260adc47841cd858205a416b81cd05b705a415290930582212447382b78bf20ada0e6c1cd02d20a94849884910c603fc41d42c1854a0b040b442d7817e0a94167c8830c62193c0b442c18b020ade8bc889e8563428c44e42a98b02) (ReplayFast.packedGroup 6 0x2dea016c02d00da01144e1402d8a7e00b401f859302ba020c24d89b281070d248e389d7228d00b601f80830cca14fc0228add14be1aa483287e70e7a1d9c18882dd10561a744e08b41005a212a01fc0830cca0114320868701122d3c56e87e70d521d9c3df803f0622240416e86a109b6145424d83ef0166221c55540898d4e19044d98987007e0ef447f408381060a04139897681071d1c333865f12ed01a62a084e2808b01a4022813123aa04ca023c069008e0112034c04500d213f432092b10ed21d2c2df860109a24acc225406980ce072c034801913de0732034c023003201a435c885080d3170402287690c824ac427e80d90586119c5c5869b003501160118138805b14b42988b5680530c8404183e31c39008e01180310059008e016800b005a163c016804502ce008c32086290eba00a4034857f06e101a601680450112008c1a180a50b0201a439a864c814b248c3259123126a071c2da8e1e81131ab43308463062e2e2a034c6310c5e21745184045805a006401680230b02002c2c78923123208b43d7402d805a0224034802d008a02fc3fa80bf021e19343ff9087229101a60168069011304cc07f87ff210e02068c7807da4020a12034c847020100b6057802c808b16240164041a3ae01a2016c99b005a010441588470baa24e431f806705be438c16c85c123d61e9c0e24041805a266c42385d50c7e1ab41a88026805b17e44cd40298cc213348e040278d5a1a7c272863480471404013802910f602fc011860100ce072c9908a592392200490340298d5a13542e884990c1a181c0bb84cb0d4218d485c8cea804f008c2e78088804718a4356859d175a045c28085450b9e008c71b827d09d900568d591b5141d001e014803100fa154c00c8015000e04e200ac029003200c42c6807d002a040c0e580f7142e28fc0138a5e80531634018807d039600a409c80f714c628949508a1680530064018858d002a01f42a781d303aa072c2c0802900820ec401689c10caa01143a18747210e1f8c33387670102029459685b316bd0296052891101722b0a052d27b15b902065558aaf12222a2a022d1b515562abc54589110b660a52016c1cb0c5201643ff908704fe09bc38387150fbd00a6014802d018e03240c28309008a0414137816a808b270445488f511de02e445c4041803200c42c6801500fa072c2c78581010209bc13d804106ce04140228b2d16262d4c0ce4045938209fc3a187d9014a21cc2e58b29169e430402241059ed60162052c6330ac214c456e92a1155502062c0801500fa074c00b87c70b1a00c42e2816b24de020202cc13311a1005602c807d0396029400a854f03a607543148017020a09bc35983d8820b3dac09941038aa6001a02cc58d00fa029400a85530a9e074c0ea81cb0b1e0064314805914fe040c0038aae820725c4454868724c60f641e3826f0936056454a40598b1a00c402c8988817318cc08240598b1a01f40e591b5210e1d9c13980a5002a153c0e981d50b1e006431480b924c60f1c93d8b5300b102962c6803100fa072c2c780190c5204e407b8a25002e285c139874124fa204c05289aa81ef09c44c4929912f1029693a815880fb048c03e809d011a0294442868f0b1e03dc2c084f2814b005c03e83fd01ee02341ac80310b1a029400a8581040a19cc6dc816b02fe323a07bc07d002a18a407b80171f0903de2c78e710b02171407b8db90ce607ea07bc58d014a00c409c927d060a00642c78219027249d46dd8f8f1eba3efc02e8095138e25944c489b50486038c21c88cf09c206a2052c0f70d5201f400a858f0b02171431480170c82034c052823b01363e1412840f780fa006405c40c58a0e2092048c6a90bdd01f62c7807d0062006408681a080fb029437485810b1a008c4e0858f0062006429f82190a6e22140fc8535058a00040528e710eaa024403e8cd90a06179c08384a911c901f62c788850a6a163401882c5014a39c400c80230eaa024430f85c500fa17bc33a86a90992136c4b2898910fe271a03ec58f0b02221429a858d00620b140528e710032008c3aa8091138226ac03e86a90ce607fc4e1899f138e172c0f64091a016084203ec5c50bdd01660ac89ac806300642e2862910860b6435b8059006201f4062809103be136415740918b8a02448088103122903162e28091202201640628ceb0136434c3b185530801031635b85c50c520b6400a86850062210c03e80912022040c02c801903be03dc24885370576240c43e86890d9a067c7d1935280fb171404890110b9200c42c781030b1a016435b82d9003218a4062843101be0054382868500fa03dc29b92f90e76072c09382bb2075049e24885e705ba06d4408812a81bf1dcc97c80a1803e028408d40918b1e0b6400c85c502d214dc04885c3024e031410b8772812300c435b82d90b8a18a400a80df1f0a0aec04840df82d214dc16c80190b8a18a400a8f8501be08e2093c58f003220f2055c0ed21d100c609391eb0062072c21a85810206163400c858f0156016404a81c304ee075c26f90190f7e1ef48438fe923a6076a0ebd18f1355070e4e384a70f3500c609391eb02d214dc01880190b1e0b642e286290ec6155430c8f850b86085a0b4c5530e621d8a093c58d024e040c0188259092205fc18641659ce21d8a093c1030062)) (q (ReplayFast.packedGroup 6 0x141c28071026e4b2460540258ce219e42f78005073a1624993800d000610bc1c286290cfa189c01286d31b7209740138043046a1e4c2f19185008a24840934025800a4c9c1c280250f264614039805b0085009e002839d0b1219c433c85ef000610bc1c286290cfa189c3698db904ba4d4411a8e0124d601144908c69268e317a012c005264e0e14314802503b2086402d804d004e00141c28ccf25ca332a026c005070a013202dc6790cf60ffc314867d006e00f41ba825517d1013666287f9190d009e3fc8c8d25ca3242012d3270086009408e8027000a0e1403986dd0e721b548799115183231946468137175e01949c8813f113630fc1438cad19fe0c3c3e04025800a0e14993804300e61b548798cc516c2321c62f8c1504861fe409f8137004a01ba013c005070a4c9c03986df0f2a1b5487986290c4e04749728c9118d2307412187f9027e019409b806f043231cc490400d8912000a002c04d000a003404a802707220e6403f845b1a4d01360068095004e00140268521000501363388679009900160068095004e0e4400186070ce219e430680a3092a0014026c5ef024a3452002c607001a189c3068003012a009c1c880a3092a18a43028397000a0d6c14c8be901da214c0e3804d00b500160068095004e181c30680030722028c24a8425072e03cc5f48bdd07ee0fec0df92db0aae00145ea40f3801a025401380030722028c1cb86070c4e183424a86290c0a247c42981c7009a04140a58ce28147189c48f848917d605046724027804e000c290800d16ce2e04313814b123d016e314867d0cf2174a026c67d0cf2013486d4027801a025433886790bde2e541c68393171a04945c4400d973218a4013800d1a320cbc4558bf6801b334c0138095072a34fc001867b0c5219e402d83d30a0a116c0798cd907da155c2b98bc9192a06ac63681d90432028c09a800c81e7000c0138095072a34fc02d8489184217a46a4824708be0f4c07186290c4e34d419485950832000c21785570ae63b0c64a85a1273232cc0c68d0480b700240014027812a18a4013805a80ff0254314805b86b6016a013c09500b634ac31490730cf219ec2828095071e000c33d86070c1a34fc22d83e7004e12542678ffa804f17a400184250c0e009c08c900c8007181c3068003091d016e132839707223432001c11701e6046c04a807f027a016c31480030a1e116c233835b021e0e5c303860d092604045f4410f8bd2038c02e86070c1a3524123841f092605140f08d0502f21a345e281ac8007045c02d813d0236043c2f4807f01e6108c00186290c4e20ba001c0950c0e189c30683830926155c2b98003072e247c0a08be88007038c02e86271a3232546a4803d0006341414f82c9058a04d4187889a821f045c08d805b0cf618a433e867906b60fdc19783d30a0a22ac8eb804117aa043c5e4813b047e195a08bc11b012a04f402d86290cfa334c1c88117198e0d6c19781bf18a6116c020810e81e7351c66b811b012a04f402d8629072e0e4468e8d2d06b60fdc0df83d3179a03cc637411b8c0e183424783a100b504060a0811480ff016c09e811b028e32f43148cf100fe02541cb839119c633941ad81bf07a6040462b80f3894606ba03fc17d01e6118403f81a4828f051c03f846101e619f433883230312067a0a3c6290c4e025403f821508b60d6c0a38cf080ff19ec33e86710cf201fa0a3c39719c504f6303860d0926016c09e8b9916fa19f4313867916ce03f435d91d116c608f45b8822525c2051c2308094827b05245c0405b827a016c5cc413d80b619c433c85ef0c0e1834993811b02b234fc09e8627012a057c1ce8cd31a8e33c468c8411059200f414f815d1a09057e303860d091d05760bc82450371056602d8d3f023604b410f805b0c0e18340ac8095091e40340a281950d25056633886790bde016c303860d027b0e5468c8125091d04c65ea8bdd00ca2f5a08ecccf16fa15a4665411b8c0e183424940638ada165202dc6070c1a016c08e849280b7016c031932701ce2df202dcc1d17e603f408d8d3700b5046e0a08cec80b719ec314867d0c4e19e48e886bb19da31a4920823d059a016c490406380c62dac5b3813d0229018e0ac81310f2646148cc80630236052c0a28bd2823719ec33e86710cf2303c03fc13d00fd018e1cc80950c0e1834249848f00c632f496e8107807a4b22031c3990ce219e42f786270592018c143811b020e2f741478bd68237046c2ad4159873219c433c85ef0c0e189c3068cd718460564679848f0592018c143812f17f632648e8806518dd0566679814117f505260a08b66826314442088629088a110c1c2839907260f4c988411b8076046c5ea412b808a4c840f28059211206c2086c6290cfa19e40db810c810b02145da8bab04362ec2093d2c918a5046e0a58114822f2df41cb8cc4800b2f5c0d58004821f025425090c681ef03dc66d406b97122e345b8806b16e903de6628cc718a601ac63c40dd81c603745da404381ee2e240218b70821b0b4c0ec41078c52050440641058c520e6c5c1410380ae18a433e867903b20bac60d836307ee046a080cce307ee2ee207bc03d0076317a064c14917c1031e314862703b2057a05cd27d017e21e2052c6290bbe32ec483408992422f52041cb75171a15745ce403f85ca) (q (ReplayFast.packedGroup 6 0x14006c06d1355001601189ad0c5a196401880190b1e025400282710115001652189cb1492129c7b74003850e04e2000c001000600340028001206e2f82006c6710cf220da001c00100061dec006801100060004303860d074a43f400086290cfa189c33c89d5022a08f40444011800600040a680ef0cf618a433e86270cf2003414489d500f60b3416f83ad08110036001800581d20002001c0030002181c30683a5000a12545f080fd25d500160648000800717a4676800519ca000c678400599da0254002838719c50016000867b0c5219e4025835b06c20cc473884048007000409283a519c60e4c04a40018022003430386270c1a000c24a8001053e0c641624001970232f4303800d0c1a001424a8011004e0e1402e8cf700ca0002001c003002200142c4803880230094013860f0c4e00ac0b580108057009466080271906090c5c280e3000a0e14314830f04d61cdc8c28be700ea316c09a880d17c9009633e800d000a000c33d86070ce219e4306803b0eba1404057824b03a217742f4802b004a0c8c2688405007a4c1407f8042807b000c31382c926621b92012c03b0006140412585e9005600140128027001a0e14307862702d64cfc162932719da32f461a8ce519d210341228171038100ee002867d001a18a4313860d007611841d7803d05d641d49a6805706ea4d148f3804d260a066448b404d800a2f74155800d0c0e1834924816f050e0c3c01385f6807b00ec02681990079013630780270c4e05ac402403d804e00141c2867d0ce2189c19182c9022a0a1c0988b6680770014012800d0c16181c0138589000619ec314860f0cfa182433886790c1a00ec15c9305031604bc01e896308ae21541ab834f0bde00d421984b92632025c1ba81c8808718a431381d905be2484480883118d900f6001818b000a19c433c803d0bde11940cf403d804a003400280030cf6182421985e90f7612e201dc67d001a181c33886270c1a016c19182c9006f051424a402b8762000c33886790bde10cc2e486290cfa189c02291c105d6434c11a89bd1386248425d40258006009400686070c1a080a012c025000a00f400683ae804b001401e80250086009c0158003011e00341c2846508ae013c2f4823f006e3c6c10c92e701ed00de0068005070a037401d8155198e31840268bbe804b0014012802b004e0e14314867d23ce07641ba8219006e014c5ee87f917ad00f61a1802503fe00142c480030ce219e401e403b804e00141c28ccb191a31945e182430076013611292e6805700940ff80050b12000c338867900560d0c01ec3a70bde1724219826d008a18a431389c30de626f2015c0050c4e0034013858917220e14001867b0cf22e24015806b173a10cc2f4826d07fe2e5402283d5133d00ae314867d23ce0dd40298b66804b000c0c3867b0c52183401585c9007a013400184db0cfa19e45b88235004900f601e806f011e000c0028465009e08fc22b85a308c2061c1c286290cfa189c33c810305a601fc5c3808525ce25244a8849d19a501be33e80050b12000c33c802b007217240c384db00de08d4038802518a501c6001818700fe01cc038407f807632ac5ea4073848619f433c8235000a4c9c0a88589070a000c26d86290c4e01cc36a90f3004a04ac06d4071804e00141c28c8318ea0914625803b04364b9a037c67b0c521834026d075099e280a01ec005001a0ebc2f4802b8006061c0478005001a009c2c483850ce2189c33c85ef074e119402782610056011427782fb16b64cfc162803d018e32f400082190ff100ae00286710cf217bc2308003084a009c00683850c0e18342868495096200ac02e804d193e32e463a8065883a213a026c0050ce219e42f783a7004e01346888d3b1a6a0f44646405d801a2fac4338ce4809b19c433c85ef000a0e9c1c2832b25a61de48f48c710dbe207c66d81071a4100ae013800d171a2e445bc8b9d010616841e0402780ba0134002802708ca003430386710c1a07442c481fd0056096c228405d809a0014013845708c2000c006867b0c0e183424a8ffb0b1207e4017803322d2133a02dc6290c4e02e2026c67d0cf200142c48db9021a08d40138461001a181c3068495260a0a8467880a5018d009e0068005070a000c26d86290cfa19c433c85ef0b121b4c2e48adb03f636e411a801f006600945b88c6918a631846ab8c4f18ae0174207824105420a746018c5b02ea056c07c914b07a60d8c3c78c5e804b18a43138026801b001400184db0c5219f433886270cf200342c483a10bde172401286d31b722dc411a80279242011403240258ce219e400283a10bde162400180390006181c30788ed001a19f43388627267e0c8c9a082c8801b00141d0800c80230b1466f400d800a0e1400186710cf217bc9938589073a0de40068d1919a634fc01e801118da4b242b486dd1a6a1ce49c88039107232cc34e80968023334c0028589070a18a4338867903b21a0410c87f919290036002839d0c52003401e80430c262fa2006c005073a162499386710cf2003431480270daa445401281d920ea1a0410c804d182600445ee8bf3049e2f5a012c025000a0de433886790bde17242c4800309b618a433e862700b600e441c869d012e08d44908065a496058202dc025001a000c5ea8c03026e2ebc2628c28804f) (ReplayFast.packedGroup 6 0xd5c23b40138d6e170403784570bde1624421807104b209b400986410ca101c6018800100de099c3a181bb0e7501be03791eb08ca01c4421809880e30b642e0806f23d611943b981ff0b1200c400081e3010a172c038406f8b8201bc0ca808a80df023c0bf83190d6e170416c8843012e165c14480fb004601bc165409d83fe050a04bc2d9033603ac07287b0811f1624248808f032a49ac07f82c8811f1704045c2d901bd01d603a8097011d01d603a884306e20a8c0ca874d0115025e03a803100020b642e0807109be21ba047c5890109000600089bc811700044804089800205b2043c00107e1021600089c0810700044904081800210ea03fc00122f501f6000842080f7000491240778002281203ac001136901c600089c680d300044304067800227ea030c0011411015600089da80a700044bc404d8002267a025c00112a101160008988807f00044b240118002270a006c001001a00044de850f005900365a780011556180400286ab00e1000e7388060800302f400880012196000a000c001001a00442bb85b5101500362a889ee800300040088003801a1eba000c0170b82000402980050c5a1b3c00181968003000484987ff0e7e25c2000c001093a04e416c86b70b82424c40387c30ffa3fa417b80050cc6008c26a80670212438c28c8259066d000600080050cc611bc32480170b820164001887d007d000626f84ab0002065a01ec475018a036201cc4d90045004600880be806b171c11e867701e1009e07d803c803f1324002401182661ffc3cc908700d1003602287dd00070004008851d0a4613d42908003008a06641078191025a192400f800d0b7e005c7f6803d092a082c87f401f80ce076400b85c104160152008c0030002066464d861b0d7200342e086b5004e05ca006c00103b215440334001802201ec001812d006a007c0008615001900060c7807b008a000c0968135054e012c7608f890ace15cc2b78039092e3eb40008fb91ffa3be4123841d1f66039c41f404b83e20a9c0968649094201d404a80cb261e0e04219842501c201dc1d78bbb029e0d5c026401f809604b490e874f003e2b52025c2f5079900d6008807b008a000c096870124a64a8c006c4b50019007e59f80b4802301ec022800302661ffc843812d02960aec040864903de1c54380925323f204cc3ff9087002211bc9ab818109a206ec02540118c92004431186c525c50046755870124a619240f7871523f2004400f8647006a068c0c08b3f092d00d659f8486802319240f785850022191c0f8803480f701fc03e870103ee011403e870124a6000c38a807b02661ffc843812d0c921cb47d1861d04de237c0c084d122ee012a03fc07d0e020114001827900fe06dc929872c80ff000c13c807d0e021c5403d801700ce171c03f85990e5901fe0bf87c880fb01ec00182bb032a01f400f8279211e36e4275809f096501f600182bb00f604b403e81e7002e019c2e3809d047901f600182bb00fa09ec941407d831e000c03e8045025a192401a847103ba019c1e3922e80fb064c03dc045000604cc3ff870d00f6136c80380050cba01f4114857680fb04cc3ff8799015a04cc3ff8799210e01f203dc07b000501f635181ea80f704cc40387c30ffe421c03e849d0a29000e022807b033202fc0018a5b1442003403f858914ad01fe8bc84fb142501ee8c780bf23e2293a03ac0450942025425a837d06e501ce8178385002e214406b80d080e31904067406f8b821474013801b23d501ae2e384d7005d01964f2846d0252001202fc05f00ca01ac10d8f2d07223cba035cf7b07221fca032c05f072e0e2c3f9821b1e65017e032805f043636841c48d9c80cb360410d8d9a80bf360c1c48d8880bb047c1d78094803b0d1c0ab40018002007202dc00101a50166000818280af0004159405580020aba029c0010b35013e000898e809b000440b404b800208ca023c0010ae1010e00092ca807f00049bf403d800207d201dc00123e500e60008706805f00042ff402b800217aa013c0010a3d008e0008684802300040179263016e015480e400f89aa0012006c85d012900160088019134a0044011800d000a02a44d5863d001e256c4d68b01007d0036054802b004e0032015c58d134a16c44d44005800a065a012c3490129001690f8025012a164c01280b3000a2b2c6708a94804f00640084025804a26ac25687ae804b16344d284a3004900460118011135a33844b740118022163400789a4804700144bf4011800a0044563918f159500460028011166a04e40998027004626b2013c047000a04e409987ff16662cbc2d88ea712e1008e27d8970802300448c78a94801b003459d4011935600442c0804500b213ec4d64011802204cc27d8023094e02ca011c13310121db440387c309f6145418889ad09b6058a002c02b1346001403689ab004626b400c8947240a2692002c06d1356008c4d68027000a019c0e5932900bd009e01d8026800b00144198038807701b44d580050242019c0e58086800b00ac002806d135604cc01189ad0cb21ffc01887e7165d00e600082d9005601b44d58023135a00146b7924b05ba17242e0849123d60aec8d08ffd0f6e147c4d1402b80da075a013c06d1356029c547402593ae25ba006c5b1168100160068005002302fc8f88a44800b)))) (q (q (ReplayFast.packedGroup 5 0x8dc00e803700061aa46fc814d0006164c31c800900b6025400a858d0cc21aa411b801d00e60a44238846b03b2081c010836100a200340ec8e0d11620e4400d849b24010086235848103d2017c006401d80ae49fa00ac06d000500364a78949103a252a001c00d000e00340008003002716c4008400d8022002404285310d52190402980b10095000e0018053007e145c0224009840e1aa42ea882b0026160400482f90b12025401085870002020c5d6800d000a33243e787d10f1a1d1c00a80810039008600485870005002600986a90baa160400485c10b0e17bc6fd82070b12499c0768001001a45940e5812280373c3c704821d1e3100262c4801b0b0e020c00981d91bf6081c004858701023c9200dc1d9105637ec33085870b12020c16682c5012a0a5c00d814d11761204023401b802616240048dfa8027004c2df882b0126175435485ef089a117c2c385810a4e0004008865b0b6214bc00d82390106457a00dc5bf0d5217542c080930bde1624341801b0a0a1caa00dc5bf0d5217542c3876910560bec16280930bde113422f85270b02004c00b81d90052012a009c5bf0baa1aa4330808d0b02161c00081130bde0fe4015801105461c2400b804a80071adc4218003002601ac22d81bd004243ac04d842900350086001801300d6170416c804f0d6e124403c819922de4acc08a8a390e3d004e00180130062170403e835b00421244084817b005e0ecc3bb40218006066c35b85c1004217bc2e48031002601f400082d90ee607fc37980108043000c16c85c108ce1dcc05089dc8007004c001803100020b6435b85c1004201f41ad87770046136401385ef0b9216542b5846f00220c2c02c40278042004c35b82d90b8200c41ad800300fa1ddc01184d90bd22eb40098021004e054c24840278bd2004c018859500421adc16c85c106b6000c03e877700461364013877324ce17b41f4803300762772019cc43266d009e16c85c1015500862e086b705b2008400980030062009c019876305d6010426a80050cba072c0009163002101060118663228500ce22682d90d6e17041f683f90086008c33191af00f200143b287f08043004c16c80310d6e1704020803300420b4c23b873109ba17ba001c2d9006217040018164804f17bc031805c80270044018800105b21adc2e0806f08ae17bc2e4801319d6027498d401380de004c06a86b70b82115c2f784310dda01c418c82d900ea40ec144802680eb01bc22b801301aa1bb435b85c10bde10cc224819900de004c35b85c108ae17bc2188433000a44dc03a407185b2115c35b80310b82124403c802300d6067c0a683af07fa) (q (ReplayFast.packedGroup 4 0x135c0d3801f07fd0026000800b137e006c0cb800908b603342c38783003f39c466c805c80130004009863d0686002200ec5b70696130200dc0010b26009400a80f512f500662c68000802701b400040118b0e0002007c967004a2052005c5930001001e4388001800601ec0008088800b09d40d94001800201dc0058001800a004c0004005800e163c00e8019001e00442da80550e7e20840028581010900162e58557000a474c6a284db010e17ec00f40198032006c02a4019803a163c00c801b00ce071c168401d8006018400dc5b50021005e1b48094802b128c04a400d89360252002c46f0009002e003807e801301944b340038006005400580090b26004400680008013002400582070d5216541de907d0341005600180070012007432d8021010a00042d88017002a01341a59314802b001c000806909aa1da42e08119002a0244060809b0b92490425e87b4802f001c00b8021000200748b281cb004617a401a809b0035008e00b8007004200242ca85c108ae024200bc2070b821aa43308017007100862c980ff000e170400482070d52198400b84bf1986214406180d7022240bc26c401d800e081c01689ba8037005c4288048802b190c2f287690079003604191648007000c31c80bb0006164c00a863900121aa43308df900b6) (ReplayFast.packedGroup 3 0x14b43ea88210ac20d9c4f2802308d632c4247401d803a33844b9401b8b9600b42e582b5003500b600d8f4912ed001e0a28006804f009c0034029801a081c0cb80290432045400c800b03b2002400a8659005a398c1138225193900b6189909f0ecd00a60cb82190016005400c8029005a42f2018ccd907f60ffa017c0030011004e00983a28003042c000402d80261d6a015c0130f2100a60098940804f0afc00040238c760002010c6af0001007600989828037004c4c3400f80262612006c013034100260008009136e16344df801b032e1abc2c983bd001a003a004c0091342006400e89be801300042c68008803f))) (q (ReplayFast.packedGroup 2 0x4c01483bb1299000635e85bf000e1254000833d0675003e0028011001d0016002802f00320072002c02b032e000c004802d0016006c319852d004a005423f879d0f2e1f343ec8fe90a8e15842b181cf002e471c00286908057000c004801b0c66196401387e7104200aa016c00b004a00bc46d801b0c6e) (q (ReplayFast.packedGroup 1 0x547484005800a00444dc4001801e00440008003001a009c003c005001246344b040018042001400885bf09ae116c01186bd003e1bec27a80310002) (ReplayFast.packedGroup 0 0x58019001e000400180270022001a000c00500020d6c08a8025032e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34980 : (runProg 6 (evenMask 217) (s34980,get4 s34980 0) p34980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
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
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h42 h64 h78 h80 h84 h88 h90 h93 h106 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u42 (R u26 (R u14 Z459 14) 26) 42)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u42 (R u14 Z2367 14) 42) 62)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have good : Claims4 f s34980 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1032,Z5305,Z1032,Z1032⟩,⟨Z1972,Z6172,Z1972,Z1972⟩,⟨(R u57 Z2946 57),(R Z6922 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z192 u84 84),Z4344,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R Z5531 u93 93),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2226 107),(R Z6412 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3208 126),(R (R Z7131 u10 10) u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4766 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1598,Z5691,Z1598,Z1598⟩,⟨(R u107 Z2439 107),Z6580,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3433,Z7377,Z3433,Z3433⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5120 u20 20) u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u107 Z1808 107),(R Z5990 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6798,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3651,(R Z7674 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,Z5437,Z1082,Z1082⟩,⟨(R u71 Z2007 71),(R Z6218 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),(R Z6986 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4404 u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1375,(R Z5575 u93 93),Z1375,Z1375⟩,⟨(R u42 Z2256 42),(R Z6452 u88 88),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3260,(R (R Z7167 u10 10) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z514,(R Z4845 u117 117),Z514,Z514⟩,⟨(R u80 Z1651 80),Z5741,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2489 80),Z6626,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3503,(R Z7524 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u80 (R Z807 u78 78) 80),(R (R Z5147 u20 20) u84 84),(R u80 (R Z807 u78 78) 80),(R u80 (R Z807 u78 78) 80)⟩,⟨(R u116 Z1850 116),(R Z6030 u10 10),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2735,(R Z6825 u108 108),Z2735,Z2735⟩,⟨Z3715,(R (R Z7737 u28 28) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4131 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),Z5463,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2053 u56 56),Z6272,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7044 u10 10),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4508,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1439,(R Z5604 u117 117),Z1439,Z1439⟩,⟨(R Z2320 u46 46),(R Z6498 u88 88),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3320,(R (R Z7253 u28 28) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z575,(R (R Z5060 u20 20) u84 84),Z575,Z575⟩,⟨Z1706,(R Z5833 u117 117),Z1706,Z1706⟩,⟨Z2579,(R Z6676 u108 108),Z2579,Z2579⟩,⟨Z3566,(R Z7568 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5185 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z6076,Z1897,Z1897⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6858,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3760,(R Z7791 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4184 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1177 u88 88),(R Z5505 u117 117),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u120 Z2073 120),Z6374,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7090 u10 10),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4668,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1556,Z5652,Z1556,Z1556⟩,⟨Z2411,(R Z6536 u28 28),Z2411,Z2411⟩,⟨Z3372,Z7326,Z3372,Z3372⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5097 u20 20) u84 84),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1762 u106 106),Z5923,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2634 u52 52),(R (R Z6738 u10 10) u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3611,(R Z7608 u108 108),Z3611,Z3611⟩⟩,⟨⟨Z917,Z5251,Z917,Z917⟩,⟨Z1940,(R (R Z6130 u10 10) u28 28),Z1940,Z1940⟩,⟨Z2869,(R Z6889 u10 10),Z2869,Z2869⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1046,Z5312,Z1046,Z1046⟩,⟨Z1976,Z6188,Z1976,Z1976⟩,⟨(R u121 Z2950 121),Z6952,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4356 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1352,(R (R Z5538 u93 93) u117 117),Z1352,Z1352⟩,⟨(R u107 Z2233 107),Z6420,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3229,(R Z7140 u10 10),Z3229,Z3229⟩⟩,⟨⟨(R u65 Z428 65),Z4782,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1603 u93 93),Z5697,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u107 Z2444 107),Z6592,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3447,(R Z7497 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5125 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1820,Z5998,Z1820,Z1820⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6802 u108 108),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3668,(R (R (R Z7693 u28 28) u88 88) u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3978 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z5443,Z1095,Z1095⟩,⟨(R u71 Z2016 71),Z6238,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6996 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4416 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1379,(R Z5580 u93 93),Z1379,Z1379⟩,⟨Z2260,Z6464,Z2260,Z2260⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7182,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4853,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u1 Z1666 1),(R Z5748 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2501 u108 108),Z6636,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3519,(R Z7528 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z811,(R (R (R Z5168 u20 20) u84 84) u117 117),Z811,Z811⟩,⟨Z1857,Z6040,Z1857,Z1857⟩,⟨Z2743,(R Z6834 u88 88),Z2743,Z2743⟩,⟨Z3733,(R (R Z7744 u28 28) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4139 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1141 7),(R Z5484 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2057,Z6292,Z2057,Z2057⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7055 u10 10),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4548,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5627,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2342,(R Z6508 u88 88),Z2342,Z2342⟩,⟨Z3326,(R Z7268 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z583 80),(R (R Z5066 u20 20) u84 84),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u42 Z1726 42),Z5841,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R Z2585 u58 58),(R Z6698 u108 108),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3572,(R (R Z7584 u88 88) u108 108),Z3572,Z3572⟩⟩,⟨⟨Z859,Z5211,Z859,Z859⟩,⟨Z1919,(R Z6086 u108 108),Z1919,Z1919⟩,⟨Z2825,(R Z6865 u108 108),Z2825,Z2825⟩,⟨Z3776,Z7809,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4200 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1206 u56 56),(R Z5513 u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2078,Z6382,Z2078,Z2078⟩,⟨(R u126 Z3195 126),(R Z7101 u10 10),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4702,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1563,(R Z5659 u117 117),Z1563,Z1563⟩,⟨(R Z2424 u43 43),(R Z6546 u28 28),(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3382,Z7336,Z3382,Z3382⟩⟩,⟨⟨(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46),(R (R (R Z5102 u20 20) u84 84) u93 93),(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46),(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46)⟩,⟨Z1768,(R Z5960 u10 10),Z1768,Z1768⟩,⟨(R u116 Z2643 116),(R Z6743 u10 10),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3616,(R Z7627 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R Z942 u20 20),Z5257,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1952,(R Z6138 u10 10),Z1952,Z1952⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6893 u10 10),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1072 u117 117),(R Z5423 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),(R Z6196 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2954 121),(R Z6961 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4372 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1360,(R Z5561 u93 93),Z1360,Z1360⟩,⟨(R (R u107 Z2237 107) u108 108),Z6430,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R Z3233 u64 64),(R (R Z7148 u10 10) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4815 u93 93),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5704 u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2459,Z6606,Z2459,Z2459⟩,⟨Z3455,Z7506,Z3455,Z3455⟩⟩,⟨⟨(R u80 Z791 80),(R (R Z5131 u20 20) u84 84),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1827,Z6006,Z1827,Z1827⟩,⟨(R u116 Z2706 116),Z6812,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3690,(R Z7705 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4030,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,Z5449,Z1121,Z1121⟩,⟨(R u71 Z2022 71),Z6248,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),Z7022,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4420 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1389,Z5587,Z1389,Z1389⟩,⟨Z2295,Z6476,Z2295,Z2295⟩,⟨(R u126 Z3302 126),(R Z7211 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4882,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1692 65),Z5818,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),Z6652,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3525,Z7547,Z3525,Z3525⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5173 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,Z6054,Z1871,Z1871⟩,⟨(R u62 Z2777 62),(R Z6842 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3741,(R (R Z7755 u28 28) u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4162 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),Z5489,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2062 120),Z6356,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7060 u10 10),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4632,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1469 u30 30),Z5633,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2347,(R Z6516 u88 88),Z2347,Z2347⟩,⟨Z3339,Z7282,Z3339,Z3339⟩⟩,⟨⟨Z599,(R (R Z5071 u20 20) u84 84),Z599,Z599⟩,⟨Z1741,(R Z5849 u117 117),Z1741,Z1741⟩,⟨(R u116 Z2598 116),Z6717,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3589,(R Z7591 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z887 u20 20),Z5220,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1923 u117 117),Z6100,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2849 u56 56),Z6875,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3783,Z7820,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z163,Z4248,Z163,Z163⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5520 u93 93),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6392,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3200 126),(R Z7109 u10 10),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4719 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1577,Z5681,Z1577,Z1577⟩,⟨(R u107 Z2428 107),(R (R Z6554 u28 28) u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3388,(R Z7353 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,Z5974,Z1788,Z1788⟩,⟨(R u116 Z2647 116),Z6758,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3633,(R (R Z7639 u88 88) u108 108),Z3633,Z3633⟩⟩,⟨⟨Z958,(R Z5264 u117 117),Z958,Z958⟩,⟨Z1956,(R Z6148 u10 10),Z1956,Z1956⟩,⟨(R u57 Z2938 57),(R (R Z6897 u10 10) u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,(R Z5430 u93 93),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z6210,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),Z6976,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z270,(R Z4392 u93 93),Z270,Z270⟩,⟨Z1369,(R Z5566 u93 93),Z1369,Z1369⟩,⟨(R u107 Z2241 107),Z6438,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3254,(R Z7155 u10 10),Z3254,Z3254⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4824 u93 93),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u80 Z1638 80),Z5732,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6614 u108 108),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3495,(R Z7515 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u80 Z803 80),(R (R Z5137 u20 20) u84 84),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1836,(R Z6014 u108 108),Z1836,Z1836⟩,⟨Z2723,(R Z6818 u88 88),Z2723,Z2723⟩,⟨Z3708,(R (R Z7719 u88 88) u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4122 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1126 u88 88),Z5456,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2035,Z6260,Z2035,Z2035⟩,⟨(R u121 Z3045 121),(R Z7031 u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4464,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1393,Z5596,Z1393,Z1393⟩,⟨Z2313,Z6490,Z2313,Z2313⟩,⟨(R u126 Z3306 126),(R Z7234 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u16 16) u28 28),Z4893,(R (R (R Z569 u10 10) u16 16) u28 28),(R (R (R Z569 u10 10) u16 16) u28 28)⟩,⟨(R u65 Z1700 65),(R Z5824 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z6664,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,Z7554,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5178 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,(R Z6062 u28 28),Z1888,Z1888⟩,⟨(R u62 Z2790 62),Z6850,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3756,(R (R Z7765 u28 28) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4170 u20 20) u84 84),Z87,Z87⟩,⟨(R u71 Z1171 71),(R Z5495 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2069,(R Z6364 u28 28),Z2069,Z2069⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7083 u10 10),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4648,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u126 Z1541 126),Z5642,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6524 u88 88),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3353,(R Z7309 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z615,(R (R Z5090 u20 20) u84 84),Z615,Z615⟩,⟨Z1757,(R Z5859 u117 117),Z1757,Z1757⟩,⟨Z2626,(R Z6731 u10 10),Z2626,Z2626⟩,⟨Z3595,(R Z7596 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5231 u93 93) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1930,(R Z6122 u10 10),Z1930,Z1930⟩,⟨(R u120 Z2858 120),(R Z6884 u10 10),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3789,(R Z7837 u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4316 u93 93),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u121 Z1276 121),(R Z5526 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R Z6406 u88 88),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R u126 Z3204 126),(R (R Z7122 u10 10) u88 88),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4754 u20 20) u84 84) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1586,Z5686,Z1586,Z1586⟩,⟨(R u107 Z2434 107),(R Z6568 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3425,(R (R Z7358 u28 28) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1793 107),Z5982,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2656,(R Z6775 u108 108),Z2656,Z2656⟩,⟨Z3644,(R Z7656 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R Z967 u84 84),(R Z5294 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1965,(R (R Z6156 u10 10) u108 108),Z1965,Z1965⟩,⟨(R u57 Z2942 57),Z6911,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1038,Z5306,Z1038,Z1038⟩,⟨Z1973,Z6178,Z1973,Z1973⟩,⟨(R u57 Z2947 57),Z6926,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z194,Z4347,Z194,Z194⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R Z5534 u93 93),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,⟨(R u107 Z2228 107),Z6414,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3209 126),(R (R Z7132 u10 10) u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4767 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1600 u93 93),Z5692,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u107 Z2440 107),Z6584,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3443,Z7489,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5121 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1814,(R Z5992 u28 28),Z1814,Z1814⟩,⟨(R u116 Z2694 116),Z6799,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3661,(R Z7682 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1083,(R Z5439 u117 117),Z1083,Z1083⟩,⟨(R u71 Z2010 71),Z6222,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),(R (R Z6988 u88 88) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z296,(R (R Z4407 u93 93) u117 117),Z296,Z296⟩,⟨Z1376,(R Z5576 u93 93),Z1376,Z1376⟩,⟨(R u42 Z2257 42),(R Z6456 u28 28),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3261,(R (R Z7169 u10 10) u108 108),Z3261,Z3261⟩⟩,⟨⟨(R Z515 u43 43),Z4847,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1654 u88 88),Z5742,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u80 Z2490 80),Z6628,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3505,(R Z7525 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u80 (R Z808 u78 78) 80),(R (R Z5165 u20 20) u84 84),(R u80 (R Z808 u78 78) 80),(R u80 (R Z808 u78 78) 80)⟩,⟨Z1851,(R Z6031 u10 10),Z1851,Z1851⟩,⟨Z2738,(R Z6831 u88 88),Z2738,Z2738⟩,⟨Z3725,(R Z7741 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4132 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1135 7),Z5481,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2054 u56 56),Z6276,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3057 121),(R Z7047 u10 10),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4528,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5606,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2323,(R Z6500 u88 88),Z2323,Z2323⟩,⟨Z3321,Z7259,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z577 80),(R (R Z5061 u20 20) u84 84),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1712,(R Z5834 u117 117),Z1712,Z1712⟩,⟨(R (R Z2581 u52 52) u58 58),Z6680,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3568,Z7572,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,Z6078,Z1898,Z1898⟩,⟨(R u126 Z2815 126),(R Z6859 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3762,Z7798,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4187 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1196,Z5508,Z1196,Z1196⟩,⟨Z2074,Z6376,Z2074,Z2074⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7091 u10 10) u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4672,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1557,Z5655,Z1557,Z1557⟩,⟨Z2415,(R Z6538 u28 28),Z2415,Z2415⟩,⟨Z3373,(R Z7333 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5098 u20 20) u84 84) u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1763 u106 106),Z5954,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2635 u52 52),(R Z6739 u10 10),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3613,Z7618,Z3613,Z3613⟩⟩,⟨⟨Z935,Z5252,Z935,Z935⟩,⟨Z1943,(R (R Z6132 u10 10) u28 28),Z1943,Z1943⟩,⟨(R Z2877 u117 117),(R (R Z6890 u10 10) u88 88),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1047,(R Z5418 u93 93),Z1047,Z1047⟩,⟨Z1977,(R Z6190 u88 88),Z1977,Z1977⟩,⟨(R u121 Z2951 121),Z6953,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4364,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1353,(R Z5540 u93 93),Z1353,Z1353⟩,⟨(R u107 Z2234 107),Z6424,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3230,(R (R Z7141 u10 10) u108 108),Z3230,Z3230⟩⟩,⟨⟨(R u65 Z430 65),(R Z4809 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1604,Z5700,Z1604,Z1604⟩,⟨(R u107 Z2446 107),Z6600,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3451,(R Z7502 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5126 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1822,Z6000,Z1822,Z1822⟩,⟨(R u116 Z2700 116),Z6803,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3675,(R (R Z7696 u28 28) u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3984,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,Z5446,Z1108,Z1108⟩,⟨(R u71 Z2018 71),Z6240,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,(R (R Z6997 u28 28) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z304 7),(R Z4417 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1381,(R (R Z5582 u93 93) u117 117),Z1381,Z1381⟩,⟨Z2261,Z6468,Z2261,Z2261⟩,⟨(R u126 Z3293 126),Z7185,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4855 u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u1 Z1672 1),(R Z5749 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,(R Z6638 u108 108),Z2507,Z2507⟩,⟨Z3521,(R Z7530 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5170 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1860 116),Z6046,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2744,(R (R Z6835 u88 88) u108 108),Z2744,Z2744⟩,⟨Z3735,(R Z7749 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4142 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),Z5486,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,Z6350,Z2058,Z2058⟩,⟨Z3071,(R (R Z7057 u10 10) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z326 71),Z4552,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1445 u84 84),Z5630,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2344,(R Z6510 u88 88),Z2344,Z2344⟩,⟨Z3328,Z7278,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z584 80),(R (R Z5067 u20 20) u84 84),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u42 Z1729 42),Z5842,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6700 u108 108),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3574,(R Z7588 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z864,Z5214,Z864,Z864⟩,⟨(R Z1920 u117 117),(R Z6088 u108 108),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2836,(R Z6870 u108 108),Z2836,Z2836⟩,⟨Z3778,(R Z7812 u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4212,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5515 u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2083,Z6384,Z2083,Z2083⟩,⟨(R u126 Z3197 126),(R (R Z7103 u10 10) u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4704,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1566,Z5661,Z1566,Z1566⟩,⟨Z2425,(R Z6548 u28 28),Z2425,Z2425⟩,⟨Z3384,Z7337,Z3384,Z3384⟩⟩,⟨⟨(R (R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30) u46 46),(R (R (R Z5103 u20 20) u84 84) u93 93),(R (R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30) u46 46)⟩,⟨Z1771,Z5962,Z1771,Z1771⟩,⟨(R u116 Z2644 116),(R (R Z6744 u10 10) u108 108),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3618,(R Z7629 u108 108),Z3618,Z3618⟩⟩,⟨⟨Z943,Z5260,Z943,Z943⟩,⟨Z1953,(R Z6142 u10 10),Z1953,Z1953⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6894 u10 10),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5425 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),Z6200,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),Z6965,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4380 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1363 u28 28),(R (R Z5562 u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6432,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R Z3234 u64 64),(R Z7152 u10 10),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4820 u93 93),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5707,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6608,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3456,(R Z7508 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z5132 u20 20) u84 84),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1829,Z6008,Z1829,Z1829⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6813,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3691,(R Z7707 u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4042,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1123 u88 88),(R Z5450 u117 117),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u71 Z2023 71),(R Z6252 u88 88),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3029 57),(R Z7023 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4440,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1390,Z5590,Z1390,Z1390⟩,⟨Z2306,(R Z6478 u108 108),Z2306,Z2306⟩,⟨(R u126 Z3303 126),(R Z7217 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z540,Z4883,Z540,Z540⟩,⟨(R u65 Z1694 65),(R Z5819 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z6656,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3545,(R Z7548 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1873,Z6056,Z1873,Z1873⟩,⟨(R u62 Z2780 62),(R Z6843 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3753,(R (R Z7759 u28 28) u108 108),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4164 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1149 7),(R Z5490 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2064 120),(R Z6358 u88 88),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7062 u10 10),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4636 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1470 u30 30),(R Z5634 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2377 126),(R (R Z6518 u88 88) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,(R Z7283 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z5072 u20 20) u84 84),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1744,Z5852,Z1744,Z1744⟩,⟨(R u116 Z2602 116),Z6719,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3591,(R Z7592 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z897,(R Z5223 u93 93),Z897,Z897⟩,⟨Z1924,(R Z6102 u10 10),Z1924,Z1924⟩,⟨(R Z2850 u56 56),(R Z6878 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3784,(R Z7823 u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4252,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5521 u93 93),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6400,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3201 126),(R Z7112 u10 10),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4720 u117 117),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1579,Z5682,Z1579,Z1579⟩,⟨Z2430,(R Z6558 u28 28),Z2430,Z2430⟩,⟨Z3390,(R Z7354 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1789 u43 43),Z5976,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z2649 116),(R Z6760 u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3635,(R Z7646 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z961,Z5266,Z961,Z961⟩,⟨Z1957,(R Z6150 u10 10),Z1957,Z1957⟩,⟨(R u57 Z2939 57),(R Z6898 u10 10),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,Z5431,Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z6212,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),(R Z6978 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z289,(R Z4396 u93 93),Z289,Z289⟩,⟨Z1370,(R Z5570 u93 93),Z1370,Z1370⟩,⟨(R u42 Z2253 42),Z6440,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3257,(R Z7158 u10 10),Z3257,Z3257⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4830,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1639,(R Z5734 u117 117),Z1639,Z1639⟩,⟨Z2482,(R Z6616 u108 108),Z2482,Z2482⟩,⟨Z3498,(R Z7517 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z5142 u20 20) u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1845,Z6020,Z1845,Z1845⟩,⟨Z2729,Z6821,Z2729,Z2729⟩,⟨Z3710,(R (R Z7723 u88 88) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4123 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,Z5458,Z1127,Z1127⟩,⟨Z2041,Z6264,Z2041,Z2041⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7037 u10 10),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4468,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1426,Z5597,Z1426,Z1426⟩,⟨(R Z2316 u46 46),Z6492,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3317,(R Z7242 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z572 u10 10) u16 16) u28 28),Z4897,(R (R (R Z572 u10 10) u16 16) u28 28),(R (R (R Z572 u10 10) u16 16) u28 28)⟩,⟨(R u65 Z1701 65),Z5826,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z6670,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3551,(R Z7557 u108 108),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,(R Z6064 u28 28),Z1893,Z1893⟩,⟨(R u62 Z2792 62),(R Z6852 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3757,(R Z7772 u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4171 u20 20) u84 84),Z88,Z88⟩,⟨(R u71 Z1172 71),Z5498,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2070 120),Z6366,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7084 u10 10) u88 88),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z334,Z4654,Z334,Z334⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),Z5645,(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨Z2401,(R Z6530 u88 88),Z2401,Z2401⟩,⟨Z3355,Z7314,Z3355,Z3355⟩⟩,⟨⟨Z625,(R (R Z5094 u20 20) u84 84),Z625,Z625⟩,⟨(R Z1759 u106 106),(R Z5864 u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2631,(R Z6732 u10 10),Z2631,Z2631⟩,⟨Z3596,Z7599,Z3596,Z3596⟩⟩,⟨⟨(R Z913 u84 84),(R Z5233 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1931,(R Z6124 u10 10),Z1931,Z1931⟩,⟨(R u120 Z2859 120),(R Z6885 u10 10),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3792,(R Z7839 u108 108),Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z189,Z4320,Z189,Z189⟩,⟨(R u121 Z1277 121),(R Z5527 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u42 (R Z2159 u10 10) 42) u46 46) u58 58),(R Z6408 u88 88),(R (R (R u42 (R Z2159 u10 10) 42) u46 46) u58 58),(R (R (R u42 (R Z2159 u10 10) 42) u46 46) u58 58)⟩,⟨(R u126 Z3205 126),(R (R (R Z7124 u10 10) u88 88) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4761 u20 20) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1588,Z5687,Z1588,Z1588⟩,⟨Z2435,Z6572,Z2435,Z2435⟩,⟨Z3427,Z7364,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z5114 u20 20) u84 84) u93 93),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u107 Z1796 107),Z5984,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2658,Z6776,Z2658,Z2658⟩,⟨Z3645,Z7660,Z3645,Z3645⟩⟩,⟨⟨(R Z968 u84 84),Z5296,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1966,(R Z6158 u10 10),Z1966,Z1966⟩,⟨(R u57 Z2943 57),Z6918,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1041,(R Z5308 u117 117),Z1041,Z1041⟩,⟨Z1974,Z6180,Z1974,Z1974⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6949 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4350,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R Z5535 u93 93),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2230 107),Z6416,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3210 126),(R (R (R Z7133 u10 10) u28 28) u108 108),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4772,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1601 u93 93),(R Z5694 u117 117),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2441,(R Z6586 u108 108),Z2441,Z2441⟩,⟨Z3445,(R Z7491 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5122 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1818,Z5994,Z1818,Z1818⟩,⟨(R u116 Z2695 116),Z6800,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3663,(R (R Z7691 u28 28) u88 88),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,Z5441,Z1088,Z1088⟩,⟨(R u71 Z2012 71),Z6224,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2964 121),(R Z6993 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4408 u93 93) u117 117),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1377,(R (R Z5577 u93 93) u117 117),Z1377,Z1377⟩,⟨(R u42 Z2258 42),Z6460,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3263,Z7176,Z3263,Z3263⟩⟩,⟨⟨(R Z517 u43 43),Z4848,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1659,Z5745,Z1659,Z1659⟩,⟨(R u80 Z2495 80),Z6632,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3506,(R Z7526 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u80 Z809 80),(R (R Z5166 u20 20) u84 84),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u116 Z1854 116),(R Z6032 u10 10),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2740,(R Z6832 u88 88),Z2740,Z2740⟩,⟨Z3729,(R Z7742 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4134 u20 20) u84 84) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1137 7),Z5482,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u56 56),(R Z6280 u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7049 u10 10) u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4532,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5607,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2332,(R Z6502 u88 88),Z2332,Z2332⟩,⟨Z3322,(R Z7261 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z5062 u20 20) u84 84),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u42 Z1723 42),Z5837,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6688,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3569,(R (R Z7578 u28 28) u88 88),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5189 u20 20) u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,Z6080,Z1899,Z1899⟩,⟨(R u126 Z2816 126),Z6860,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3763,(R Z7799 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4196,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1203 u20 20),(R Z5509 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u120 Z2075 120),Z6378,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 Z3181 62),(R Z7092 u10 10),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4680 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1560,Z5657,Z1560,Z1560⟩,⟨Z2417,(R Z6542 u28 28),Z2417,Z2417⟩,⟨Z3375,Z7334,Z3375,Z3375⟩⟩,⟨⟨(R (R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30) u46 46),(R (R Z5100 u20 20) u84 84),(R (R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30) u46 46)⟩,⟨(R Z1764 u106 106),Z5956,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u116 Z2640 116),(R Z6741 u10 10),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3614,(R Z7619 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R Z938 u20 20),(R Z5254 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1945 u46 46),(R Z6134 u10 10),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R (R Z6891 u10 10) u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1049,(R Z5419 u93 93),Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R Z6192 u88 88),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),(R Z6955 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4368,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1358,(R Z5541 u93 93),Z1358,Z1358⟩,⟨(R u107 Z2235 107),Z6426,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3231,(R Z7146 u10 10),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z431 65),(R Z4813 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1605 u93 93),Z5701,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2451,Z6602,Z2451,Z2451⟩,⟨Z3452,Z7503,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5127 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1823,Z6002,Z1823,Z1823⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6808 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3677,(R Z7699 u88 88),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3995 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1110,Z5447,Z1110,Z1110⟩,⟨(R u71 Z2019 71),Z6244,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3019 57),(R Z7000 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4418 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1384,(R (R Z5583 u93 93) u117 117),Z1384,Z1384⟩,⟨Z2262,Z6470,Z2262,Z2262⟩,⟨(R u126 Z3294 126),Z7203,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u107 Z529 107),Z4857,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u1 Z1674 1),Z5752,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2509 57),Z6642,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,Z7539,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5171 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1863 116),Z6048,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2745,(R Z6840 u28 28),Z2745,Z2745⟩,⟨Z3737,(R (R Z7750 u28 28) u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4148 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1145 7),Z5487,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2059 120),Z6352,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7058 u10 10) u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4624,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5631,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2345,(R Z6512 u88 88),Z2345,Z2345⟩,⟨Z3333,(R Z7279 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u80 Z589 80),(R (R Z5068 u20 20) u84 84),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1735,Z5846,Z1735,Z1735⟩,⟨(R u116 Z2589 116),Z6708,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3575,(R Z7589 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u26 Z882 26),Z5216,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1921 u117 117),Z6090,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2839,Z6871,Z2839,Z2839⟩,⟨Z3780,(R Z7814 u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z141,Z4228,Z141,Z141⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5517 u93 93) u117 117),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6386 u108 108),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u126 Z3198 126),(R (R Z7107 u10 10) u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4707,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1569,Z5662,Z1569,Z1569⟩,⟨(R Z2426 u43 43),(R Z6550 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3385,Z7338,Z3385,Z3385⟩⟩,⟨⟨Z705,(R (R (R Z5104 u20 20) u84 84) u93 93),Z705,Z705⟩,⟨Z1777,Z5964,Z1777,Z1777⟩,⟨(R u116 Z2645 116),(R Z6745 u10 10),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3619,(R (R Z7633 u28 28) u88 88),Z3619,Z3619⟩⟩,⟨⟨Z954,Z5261,Z954,Z954⟩,⟨Z1954,(R Z6144 u10 10),Z1954,Z1954⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6895 u10 10),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3876,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5427 u93 93) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),Z6202,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),(R Z6972 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z247,(R Z4390 u93 93),Z247,Z247⟩,⟨(R Z1364 u28 28),(R Z5564 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6434 u108 108),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R Z3235 u64 64),(R Z7153 u10 10),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R Z4821 u93 93),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨Z1633,Z5730,Z1633,Z1633⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6610,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3458,(R (R Z7512 u28 28) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u80 Z801 80),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1831,Z6010,Z1831,Z1831⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6814 u108 108),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3696,(R (R Z7708 u88 88) u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4046,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1124 u88 88),Z5452,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2030,(R Z6254 u28 28),Z2030,Z2030⟩,⟨(R u57 Z3031 57),Z7024,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4452,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1391,Z5591,Z1391,Z1391⟩,⟨Z2308,(R Z6480 u108 108),Z2308,Z2308⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7221,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z546,Z4887,Z546,Z546⟩,⟨(R u65 Z1695 65),Z5821,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),(R Z6658 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,Z7549,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5176 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1879,(R Z6058 u88 88),Z1879,Z1879⟩,⟨(R u62 Z2781 62),(R (R Z6844 u28 28) u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3754,(R Z7762 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4166 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1167 71),Z5492,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2067,(R Z6360 u88 88),Z2067,Z2067⟩,⟨(R Z3120 u108 108),(R Z7063 u10 10),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z331 71),Z4644,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1471 u30 30),Z5636,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2382 126),(R (R Z6520 u88 88) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3351,(R Z7287 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u14 Z606 14),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1750,Z5856,Z1750,Z1750⟩,⟨Z2611,(R Z6720 u88 88),Z2611,Z2611⟩,⟨Z3593,(R (R Z7593 u28 28) u108 108),Z3593,Z3593⟩⟩,⟨⟨Z909,(R Z5224 u93 93),Z909,Z909⟩,⟨Z1925,(R Z6114 u10 10),Z1925,Z1925⟩,⟨(R u120 Z2856 120),(R Z6880 u108 108),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3786,(R Z7827 u108 108),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4313 u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5524 u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u121 Z2126 121),Z6402,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3202 126),(R (R Z7114 u10 10) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z387,Z4732,Z387,Z387⟩,⟨Z1584,(R Z5683 u117 117),Z1584,Z1584⟩,⟨(R u107 Z2432 107),(R Z6560 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3422,(R Z7356 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1790 u43 43),Z5978,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2651,Z6761,Z2651,Z2651⟩,⟨Z3641,(R (R Z7648 u28 28) u108 108),Z3641,Z3641⟩⟩,⟨⟨(R Z964 u84 84),Z5287,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1959,(R Z6152 u10 10),Z1959,Z1959⟩,⟨(R u57 Z2940 57),(R Z6900 u10 10),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,Z5432,Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z6214,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2960 121),(R (R Z6982 u28 28) u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z292,(R Z4399 u93 93),Z292,Z292⟩,⟨Z1372,(R Z5571 u93 93),Z1372,Z1372⟩,⟨(R u42 Z2254 42),Z6448,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3258,(R (R Z7159 u10 10) u108 108),Z3258,Z3258⟩⟩,⟨⟨Z493,Z4838,Z493,Z493⟩,⟨(R u80 Z1642 80),Z5737,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2484 80),Z6618,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3500,(R (R Z7518 u88 88) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u80 (R Z805 u78 78) 80),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u80 (R Z805 u78 78) 80),(R u80 (R Z805 u78 78) 80)⟩,⟨(R u116 Z1847 116),Z6026,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2731,Z6822,Z2731,Z2731⟩,⟨Z3712,(R (R Z7727 u88 88) u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4124 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1128 u88 88),(R Z5460 u117 117),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2048,Z6268,Z2048,Z2048⟩,⟨(R u121 Z3048 121),(R Z7041 u10 10),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4472,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1427,Z5601,Z1427,Z1427⟩,⟨(R Z2318 u46 46),(R (R Z6494 u28 28) u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3318,(R (R Z7244 u88 88) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z5058 u20 20) u84 84),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u65 Z1703 65),(R Z5828 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2556 u117 117),Z6672,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3563,Z7558,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5181 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,Z6068,Z1894,Z1894⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6853,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3758,(R Z7783 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1174 71),Z5502,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2071,Z6368,Z2071,Z2071⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7088 u10 10),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4659 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1553,(R Z5648 u117 117),Z1553,Z1553⟩,⟨Z2403,(R Z6532 u88 88),Z2403,Z2403⟩,⟨Z3357,Z7320,Z3357,Z3357⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5095 u20 20) u84 84),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1760 u106 106),(R Z5865 u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2632,(R Z6734 u10 10),Z2632,Z2632⟩,⟨Z3608,(R Z7601 u108 108),Z3608,Z3608⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5234 u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1934,(R (R Z6126 u10 10) u88 88),Z1934,Z1934⟩,⟨(R u120 Z2860 120),(R Z6887 u10 10),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3801,(R Z7845 u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4328,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5528 u93 93) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R (R u42 (R Z2161 u10 10) 42) u46 46) u58 58),(R Z6410 u28 28),(R (R (R u42 (R Z2161 u10 10) 42) u46 46) u58 58),(R (R (R u42 (R Z2161 u10 10) 42) u46 46) u58 58)⟩,⟨(R u126 Z3206 126),(R (R Z7128 u10 10) u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4762 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1589,Z5688,Z1589,Z1589⟩,⟨Z2437,Z6576,Z2437,Z2437⟩,⟨Z3428,(R Z7366 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5115 u20 20) u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u107 Z1799 107),(R Z5986 u88 88),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2659,Z6794,Z2659,Z2659⟩,⟨Z3647,(R Z7663 u108 108),Z3647,Z3647⟩⟩,⟨⟨Z969,Z5297,Z969,Z969⟩,⟨Z1968,(R Z6160 u10 10),Z1968,Z1968⟩,⟨(R u57 Z2944 57),Z6920,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1044,(R Z5309 u117 117),Z1044,Z1044⟩,⟨Z1975,Z6184,Z1975,Z1975⟩,⟨(R u121 Z2949 121),Z6950,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4354 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1341,(R Z5536 u93 93),Z1341,Z1341⟩,⟨(R u107 Z2232 107),Z6418,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3211,(R Z7139 u10 10),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z427 65),Z4777,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1602 u93 93),Z5696,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2443,(R Z6588 u108 108),Z2443,Z2443⟩,⟨Z3446,Z7495,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,Z5996,Z1819,Z1819⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6801,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3665,(R (R Z7692 u28 28) u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3903 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1089,Z5442,Z1089,Z1089⟩,⟨(R u71 Z2013 71),Z6232,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6995 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4415 u93 93),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1378,(R Z5579 u93 93),Z1378,Z1378⟩,⟨Z2259,Z6462,Z2259,Z2259⟩,⟨(R u126 Z3291 126),Z7179,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4852,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u1 Z1663 1),Z5746,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u80 Z2500 80),Z6634,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3517,(R (R Z7527 u28 28) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u80 (R Z810 u78 78) 80),(R (R Z5167 u20 20) u84 84),(R u80 (R Z810 u78 78) 80),(R u80 (R Z810 u78 78) 80)⟩,⟨(R u116 Z1856 116),Z6036,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2741,(R Z6833 u88 88),Z2741,Z2741⟩,⟨Z3732,(R Z7743 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4136 u20 20) u84 84) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1139 7),Z5483,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2056 u56 56),Z6284,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z3059 121),(R Z7054 u10 10),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4540 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1443 u90 90),Z5625,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2336,(R Z6506 u88 88),Z2336,Z2336⟩,⟨Z3325,Z7262,Z3325,Z3325⟩⟩,⟨⟨Z580,(R (R Z5065 u20 20) u84 84),Z580,Z580⟩,⟨Z1724,(R Z5839 u117 117),Z1724,Z1724⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6690 u108 108),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3570,(R Z7582 u88 88),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5192 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,Z6084,Z1902,Z1902⟩,⟨(R u126 Z2818 126),Z6864,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3775,(R Z7808 u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4197 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5510 u93 93),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u120 Z2076 120),Z6380,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R Z7097 u10 10) u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4691,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1562,Z5658,Z1562,Z1562⟩,⟨(R Z2423 u43 43),(R Z6544 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3380,Z7335,Z3380,Z3380⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R Z5101 u20 20) u84 84),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨Z1765,(R Z5958 u10 10),Z1765,Z1765⟩,⟨(R u116 Z2642 116),(R Z6742 u10 10),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3615,(R Z7623 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R Z940 u20 20),Z5256,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1951,(R Z6136 u10 10),Z1951,Z1951⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6892 u10 10),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3873,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1070 u93 93),(R Z5420 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1984 7),(R Z6194 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),Z6959,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4371 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1359,(R Z5560 u93 93),Z1359,Z1359⟩,⟨(R (R u107 Z2236 107) u108 108),Z6428,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R Z3232 u64 64),(R Z7147 u10 10),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z436,(R Z4814 u93 93),Z436,Z436⟩,⟨Z1606,(R Z5703 u117 117),Z1606,Z1606⟩,⟨Z2454,Z6604,Z2454,Z2454⟩,⟨Z3454,Z7505,Z3454,Z3454⟩⟩,⟨⟨(R u80 Z790 80),(R (R Z5130 u20 20) u84 84),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1825,Z6004,Z1825,Z1825⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6810,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3689,(R (R Z7701 u88 88) u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4020,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,Z5448,Z1119,Z1119⟩,⟨(R u71 Z2021 71),Z6246,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),Z7003,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4419 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1388,(R Z5586 u93 93),Z1388,Z1388⟩,⟨(R Z2267 u43 43),Z6472,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7209,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4881,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1689 65),Z5817,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),Z6644,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,(R Z7542 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5172 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1866 u108 108),Z6052,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2772,(R Z6841 u28 28),Z2772,Z2772⟩,⟨Z3739,(R Z7754 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4160 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),Z5488,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2061,Z6354,Z2061,Z2061⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7059 u10 10),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4630,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1461,Z5632,Z1461,Z1461⟩,⟨Z2346,(R Z6514 u88 88),Z2346,Z2346⟩,⟨Z3337,Z7280,Z3337,Z3337⟩⟩,⟨⟨(R Z596 u108 108),(R (R (R Z5069 u20 20) u84 84) u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1739,(R Z5848 u117 117),Z1739,Z1739⟩,⟨(R u116 Z2590 116),(R Z6713 u10 10),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3579,(R Z7590 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u26 Z884 26),(R Z5218 u117 117),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1922 u117 117),Z6092,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2848 u56 56),(R Z6874 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3782,Z7818,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4240 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1235,(R Z5519 u93 93),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6390,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3199 126),(R (R Z7108 u10 10) u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4716 u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1574,Z5680,Z1574,Z1574⟩,⟨(R Z2427 u43 43),(R Z6552 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3386,(R Z7347 u88 88),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1787 u43 43),Z5968,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2646 116),(R Z6747 u10 10),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3620,(R Z7637 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z956,Z5262,Z956,Z956⟩,⟨Z1955,(R Z6146 u10 10),Z1955,Z1955⟩,⟨(R u120 (R Z2928 u88 88) 120),(R Z6896 u10 10),(R u120 (R Z2928 u88 88) 120),(R u120 (R Z2928 u88 88) 120)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5429 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),Z6208,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z6973,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4391 u93 93),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1368,(R Z5565 u93 93),Z1368,Z1368⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6436 u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3246,(R (R Z7154 u10 10) u108 108),Z3246,Z3246⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4822 u93 93) u117 117),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u80 Z1635 80),Z5731,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6612,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3489,(R Z7513 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u80 Z802 80),(R (R Z5136 u20 20) u84 84),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1833,Z6012,Z1833,Z1833⟩,⟨Z2722,Z6815,Z2722,Z2722⟩,⟨Z3707,(R (R Z7714 u88 88) u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4121 u20 20) u84 84),Z35,Z35⟩,⟨(R Z1125 u88 88),Z5453,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2031,(R Z6256 u28 28),Z2031,Z2031⟩,⟨(R u57 Z3033 57),Z7026,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4455 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1392,Z5592,Z1392,Z1392⟩,⟨Z2310,Z6484,Z2310,Z2310⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7232,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z555,(R Z4890 u117 117),Z555,Z555⟩,⟨(R u65 Z1698 65),Z5823,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),(R Z6660 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,(R Z7553 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5177 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,(R Z6060 u88 88),Z1885,Z1885⟩,⟨(R u62 Z2789 62),(R Z6847 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3755,(R (R Z7763 u28 28) u108 108),Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4168 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1169 71),Z5494,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2068 120),(R Z6362 u28 28),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3124,(R (R Z7064 u10 10) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z332 71),Z4645,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1472 u30 30),Z5637,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2388 126),(R Z6522 u88 88),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3352,Z7308,Z3352,Z3352⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z5089 u20 20) u84 84),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1751,(R Z5858 u117 117),Z1751,Z1751⟩,⟨Z2613,Z6725,Z2613,Z2613⟩,⟨Z3594,(R Z7594 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5227 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1928,(R Z6118 u10 10),Z1928,Z1928⟩,⟨(R u120 Z2857 120),Z6882,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3787,Z7834,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z182,(R Z4315 u93 93),Z182,Z182⟩,⟨(R u57 Z1248 57),(R Z5525 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z6404,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3203 126),(R (R (R Z7118 u10 10) u28 28) u88 88),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4753 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1585,Z5685,Z1585,Z1585⟩,⟨(R u107 Z2433 107),(R Z6566 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3424,(R Z7357 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1791 u43 43),Z5980,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2655,Z6773,Z2655,Z2655⟩,⟨Z3642,Z7654,Z3642,Z3642⟩⟩,⟨⟨(R Z966 u84 84),Z5292,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1963,(R (R Z6154 u10 10) u108 108),Z1963,Z1963⟩,⟨(R u57 Z2941 57),Z6905,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1080,Z5435,Z1080,Z1080⟩,⟨(R u7 Z1997 7),Z6216,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R Z6983 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4403 u93 93),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1373,(R (R Z5573 u93 93) u117 117),Z1373,Z1373⟩,⟨(R u42 Z2255 42),(R Z6450 u88 88),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3259,(R (R Z7163 u10 10) u108 108),Z3259,Z3259⟩⟩,⟨⟨Z499,Z4842,Z499,Z499⟩,⟨(R u80 Z1644 80),(R Z5739 u117 117),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2488,Z6620,Z2488,Z2488⟩,⟨Z3501,(R Z7523 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u80 (R Z806 u78 78) 80),(R (R Z5146 u20 20) u84 84),(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨Z1848,Z6028,Z1848,Z1848⟩,⟨Z2732,Z6823,Z2732,Z2732⟩,⟨Z3713,(R Z7735 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4130 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,Z5462,Z1129,Z1129⟩,⟨Z2052,Z6270,Z2052,Z2052⟩,⟨(R u121 Z3055 121),(R (R Z7043 u10 10) u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4488,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1430,Z5602,Z1430,Z1430⟩,⟨(R Z2319 u46 46),(R (R Z6496 u28 28) u88 88),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3319,(R Z7251 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z574,(R (R (R Z5059 u20 20) u84 84) u93 93),Z574,Z574⟩,⟨(R u65 Z1704 65),Z5831,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R Z6674 u108 108),Z2560,Z2560⟩,⟨Z3564,(R Z7561 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5182 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,Z6074,Z1895,Z1895⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6856,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3759,(R Z7787 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4182 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5504 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2072 120),Z6370,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7089 u10 10),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4660 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1554,(R Z5649 u117 117),Z1554,Z1554⟩,⟨Z2404,(R Z6534 u28 28),Z2404,Z2404⟩,⟨Z3359,(R Z7322 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5096 u20 20) u84 84),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1761,(R Z5871 u117 117),Z1761,Z1761⟩,⟨Z2633,(R Z6735 u10 10),Z2633,Z2633⟩,⟨Z3610,Z7607,Z3610,Z3610⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5247,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1937,(R (R Z6128 u10 10) u88 88),Z1937,Z1937⟩,⟨Z2868,(R Z6888 u10 10),Z2868,Z2868⟩,⟨Z3803,(R Z7850 u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4340,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5530 u93 93),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R u42 (R Z2162 u10 10) 42) u46 46) u58 58),(R Z6411 u28 28),(R (R (R u42 (R Z2162 u10 10) 42) u46 46) u58 58),(R (R (R u42 (R Z2162 u10 10) 42) u46 46) u58 58)⟩,⟨(R u126 Z3207 126),(R (R Z7130 u10 10) u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4764 u20 20) u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1597,(R Z5689 u117 117),Z1597,Z1597⟩,⟨(R u107 Z2438 107),Z6578,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3430,Z7367,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5119 u20 20) u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u107 Z1805 107),(R Z5988 u88 88),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2665,(R Z6795 u88 88),Z2665,Z2665⟩,⟨Z3649,(R Z7669 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z1023,(R Z5299 u117 117),Z1023,Z1023⟩,⟨Z1971,(R Z6168 u10 10),Z1971,Z1971⟩,⟨(R u57 Z2945 57),(R Z6921 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34980 ok34980)
