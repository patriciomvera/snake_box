import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s28841 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126452897726548) (lf 90117) (lf 90117)) (node (lf 59926403915789) (lf 1035927976967716918) (lf 59926403915789) (lf 59926403915789)) (node (lf 2040033) (lf 101165002874900) (lf 2040033) (lf 2040033)) (node (lf 3293463) (lf 6125057704176870785044) (lf 3293463) (lf 3293463))) (node (node (lf 900803497552822404) (lf 1143997876692008984) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105565532897432) (lf 9150503900445091135552) (lf 105565532897432) (lf 105565532897432)) (node (lf 17114587343) (lf 1130525563267301412) (lf 17114587343) (lf 17114587343)) (node (lf 3178833) (lf 891813892429758502) (lf 3178833) (lf 3178833))) (node (node (lf 5704458261) (lf 981890277923356712) (lf 5704458261) (lf 5704458261)) (node (lf 46734412161093) (lf 1117004865827668044) (lf 46734412161093) (lf 46734412161093)) (node (lf 109412288176133265261609034) (lf 134703731048522) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3506557)) (node (node (lf 794649) (lf 1026915279752036396) (lf 794649) (lf 794649)) (node (lf 44535388921869) (lf 666607519896076296) (lf 44535388921869) (lf 44535388921869)) (node (lf 25233924214) (lf 101164197462024) (lf 25233924214) (lf 25233924214)) (lf 1008906378532012043))) (node (node (node (lf 1204359) (lf 1035951068658057312) (lf 1204359) (lf 1204359)) (node (lf 11745452199) (lf 981894675969933370) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357961290) (lf 134701314785302) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260711) (lf 891794095449096212) (lf 3260711) (lf 3260711))) (node (node (lf 774698310208405636) (lf 1008889885857841176) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35738356244535) (lf 1008911876761583680) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 1130525563401519142) (lf 15369789603) (lf 15369789603)) (node (lf 3539291) (lf 108863999836230) (lf 3539291) (lf 3539291))) (node (node (lf 13745439023113) (lf 125351037141032) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630279) (lf 119853881704532) (lf 1630279) (lf 1630279)) (node (lf 1648386740300070990) (lf 828739306377019400) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 126452897726475)) (node (node (lf 12013887651) (lf 1116987273641803820) (lf 12013887651) (lf 12013887651)) (node (lf 5436465227) (lf 1103489669972656136) (lf 5436465227) (lf 5436465227)) (node (lf 2007261) (lf 6051198665889813790732) (lf 2007261) (lf 2007261)) (lf 119852807700491))) (node (node (node (lf 4630618117) (lf 136348770959466) (lf 4630618117) (lf 4630618117)) (node (lf 12282388627) (lf 125351037141050) (lf 12282388627) (lf 12282388627)) (node (lf 6241869901) (lf 16442572822) (lf 6241869901) (lf 6241869901)) (node (lf 3424565) (lf 12348686358) (lf 3424565) (lf 3424565))) (node (node (lf 1433735) (lf 1026904285038542872) (lf 1433735) (lf 1433735)) (node (lf 1144019871287656622) (lf 9150503904843137646664) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 61029808136231) (lf 138001461477438) (lf 61029808136231) (lf 61029808136231)) (lf 3457383)) (node (node (lf 86871821664394) (lf 1117019159478976552) (lf 86871821664394) (lf 86871821664394)) (node (lf 13490512069) (lf 1144050653250650196) (lf 13490512069) (lf 13490512069)) (node (lf 2007219) (lf 693629111150755848) (lf 2007219) (lf 2007219)) (lf 109960223064104)) (node (node (lf 1026915284114751620) (lf 8265006136212335362102) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750412361) (lf 1130488178260787212) (lf 53331750412361) (lf 53331750412361)) (node (lf 3195139) (lf 7010456379322219577356) (lf 3195139) (lf 3195139)) (lf 105558753935371))) (node (node (node (lf 73735) (lf 774702705905336344) (lf 73735) (lf 73735)) (node (lf 11437512784544503578646) (lf 1117018059967332410) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913153249393756454942) (lf 1103473179177041956) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375425) (lf 828755800930730020) (lf 3375425) (lf 3375425))) (node (node (lf 1204243) (lf 1144008871808172072) (lf 1204243) (lf 1204243)) (node (lf 5033746499) (lf 1008916274808094792) (lf 5033746499) (lf 5033746499)) (node (lf 15504023753) (lf 1130525565012131902) (lf 15504023753) (lf 15504023753)) (lf 3473779)) (node (node (lf 778271) (lf 864785692092792876) (lf 778271) (lf 778271)) (node (lf 99740291179273090748661770) (lf 9150612004428334268512) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147495) (lf 7231862342004387381256) (lf 8121147495) (lf 8121147495)) (lf 94567328596012)) (node (node (lf 1333088032240467976) (lf 1026920777310175286) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14698569923) (lf 137998105182220) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 7305793435686459179020) (lf 3293449) (lf 3293449)) (lf 109960223342664)))) (node (node (node (node (lf 155659) (lf 136347495596043) (lf 155659) (lf 155659)) (node (lf 1351139264859242508) (lf 9372062982216054931510) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 2039961) (lf 1130511268542185492) (lf 2039961) (lf 2039961)) (node (lf 3391773) (lf 828753600833699860) (lf 3391773) (lf 3391773))) (node (node (lf 221195) (lf 8412580072309605793816) (lf 221195) (lf 221195)) (node (lf 1116998273120780440) (lf 1035933474257272896) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510338129) (lf 1130496976098770982) (lf 6510338129) (lf 6510338129)) (node (lf 3342673) (lf 101166210727974) (lf 3342673) (lf 3342673))) (node (node (lf 83572884127876) (lf 1116998268757737512) (lf 83572884127876) (lf 83572884127876)) (node (lf 97926090784102505085681668) (lf 9371927886321861476428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315742821) (lf 138002266177610) (lf 7315742821) (lf 7315742821)) (lf 3408255)) (node (node (lf 10625756967207314849808) (lf 1144008871808499756) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 44535388872717) (lf 1103466580228128776) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056315) (lf 8191210127429340741640) (lf 2056315) (lf 2056315)) (lf 100064618692662))) (node (node (node (lf 1335435) (lf 1117015860944044043) (lf 1335435) (lf 1335435)) (node (lf 1581231) (lf 109958276907066) (lf 1581231) (lf 1581231)) (node (lf 104576584825607806998102042) (lf 16443179030) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162411) (lf 101165404733462) (lf 3162411) (lf 3162411))) (node (node (lf 647185) (lf 1116976278525345816) (lf 647185) (lf 647185)) (node (lf 69823216705567) (lf 9150611986836148224064) (lf 69823216705567) (lf 69823216705567)) (node (lf 59930162274341) (lf 138001058709546) (lf 59930162274341) (lf 59930162274341)) (node (lf 3342687) (lf 12348932176) (lf 3342687) (lf 3342687))) (node (node (lf 10268876937) (lf 139646433132584) (lf 10268876937) (lf 10268876937)) (node (lf 98531217785703672605851654) (lf 1035951066443415636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974899) (lf 666607513118081032) (lf 974899) (lf 974899)) (lf 864774695634010119)) (node (node (lf 6778298403) (lf 900819985864540214) (lf 6778298403) (lf 6778298403)) (node (lf 5302214727) (lf 1130514566271811592) (lf 5302214727) (lf 5302214727)) (node (lf 2089087) (lf 7010429357724455305228) (lf 2089087) (lf 2089087)) (lf 125353654517818))) (node (node (node (lf 9463472261) (lf 1144050654123114616) (lf 9463472261) (lf 9463472261)) (node (lf 20669939732) (lf 1008926169741606970) (lf 20669939732) (lf 20669939732)) (node (lf 794717) (lf 1130494776270176282) (lf 794717) (lf 794717)) (node (lf 3359031) (lf 999907975236206614) (lf 3359031) (lf 3359031))) (node (node (lf 1695919) (lf 1143997876692402200) (lf 1695919) (lf 1695919)) (node (lf 1144019320927797406) (lf 1026930672914825288) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 13208400238163494748198) (lf 134703731900490) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457387)) (node (node (lf 981871590588432522) (lf 819749695819005996) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13490512009) (lf 9150593986731289870426) (lf 13490512009) (lf 13490512009)) (node (lf 2023603) (lf 855758700152012808) (lf 2023603) (lf 2023603)) (lf 119856096297000)) (node (node (lf 30239321546787) (lf 900819986669961270) (lf 30239321546787) (lf 30239321546787)) (node (lf 12396576851988690042896) (lf 1130494775330652172) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3285391) (lf 828752500785184780) (lf 3285391) (lf 3285391)) (lf 1026926277217255488))) (node (node (node (lf 1122439) (lf 819738700702728216) (lf 1122439) (lf 1122439)) (node (lf 105015777091751) (lf 136347495776314) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321435) (lf 134702523777060) (lf 15101321435) (lf 15101321435)) (node (lf 3547567) (lf 909828290805055524) (lf 3547567) (lf 3547567))) (node (node (lf 1812127763) (lf 100062672109608) (lf 1812127763) (lf 1812127763)) (node (lf 6644392003) (lf 9150611991234194735176) (lf 6644392003) (lf 6644392003)) (node (lf 1876169) (lf 1103492972534120516) (lf 1876169) (lf 1876169)) (lf 3424633)) (node (node (lf 4228112407) (lf 8043681230626878980140) (lf 4228112407) (lf 4228112407)) (node (lf 120410416455883) (lf 1117015860944126048) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986798647) (lf 7231871349203642138632) (lf 7986798647) (lf 7986798647)) (lf 981879286095626284)) (node (node (lf 58827831877675) (lf 1144014369366638646) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531274456545771540) (lf 137998105427980) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 3244301) (lf 101165002047508) (lf 3244301) (lf 3244301)) (lf 1144024265575612488)))) (node (node (node (node (lf 548883) (lf 1008926169741606923) (lf 548883) (lf 548883)) (node (lf 12684992677) (lf 981890277923356730) (lf 12684992677) (lf 12684992677)) (node (lf 1794139) (lf 1130514567077117972) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 882806691967041556) (lf 3178785) (lf 3178785))) (node (node (lf 1269899) (lf 900803493995544600) (lf 1269899) (lf 1269899)) (node (lf 32439015923739) (lf 8265123235300205346880) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101313244) (lf 1103489671985922086) (lf 15101313244) (lf 15101313244)) (node (lf 3424597) (lf 882809992917844030) (lf 3424597) (lf 3424597))) (node (node (lf 10000416900) (lf 1008916274136809512) (lf 10000416900) (lf 10000416900)) (node (lf 112713432342661) (lf 1026932872340865100) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693613) (lf 16845226064) (lf 7315693613) (lf 7315693613)) (lf 9060024331)) (node (node (lf 2886000675) (lf 9150566939844758159404) (lf 2886000675) (lf 2886000675)) (node (lf 121509793849485) (lf 1103473177297993736) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007675) (lf 882780301137838088) (lf 1007675) (lf 1007675)) (lf 105562176487482))) (node (node (node (lf 1597603) (lf 1117018059967332363) (lf 1597603) (lf 1597603)) (node (lf 1581201) (lf 981896874993221690) (lf 1581201) (lf 1581201)) (node (lf 9224371956933029675210) (lf 134703328296982) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309867) (lf 891802890870751254) (lf 3309867) (lf 3309867))) (node (node (lf 1187975) (lf 981868288764755992) (lf 1187975) (lf 1187975)) (node (lf 11732696719070832541726) (lf 1116998268758081600) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 13134568224772871192612) (lf 1103490771766001706) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3514795) (lf 909834882237677636) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 1117012562409111592) (lf 1269787) (lf 1269787)) (node (lf 15503843527) (lf 125351439925332) (lf 15503843527) (lf 15503843527)) (node (lf 811091) (lf 828743704423596040) (lf 811091) (lf 811091)) (lf 981868287690473483)) (node (node (lf 6778331173) (lf 1008906378532044854) (lf 6778331173) (lf 6778331173)) (node (lf 7449731143) (lf 1130525561388253192) (lf 7449731143) (lf 7449731143)) (node (lf 14093884496544902529118) (lf 666609716033650700) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 9060565050))) (node (node (node (lf 10000375941) (lf 900803493189976088) (lf 10000375941) (lf 10000375941)) (node (lf 34638307680295) (lf 1117012562409111610) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101305051) (lf 1130507970409906202) (lf 15101305051) (lf 15101305051)) (node (lf 3391803) (lf 828755800259641370) (lf 3391803) (lf 3391803))) (node (node (lf 139277) (lf 864785690750451752) (lf 139277) (lf 139277)) (node (lf 12953575613) (lf 8265123239698251857992) (lf 12953575613) (lf 12953575613)) (node (lf 16577781959) (lf 134705074077790) (lf 16577781959) (lf 16577781959)) (lf 3244399)) (node (node (lf 6241345549) (lf 9150404810258172526636) (lf 6241345549) (lf 6241345549)) (node (lf 13490495625) (lf 9371972930014716657754) (lf 13490495625) (lf 13490495625)) (node (lf 1859795) (lf 999873890375352328) (lf 1859795) (lf 1859795)) (lf 125353654517800)) (node (node (lf 10847144912192639614982) (lf 918834385179476022) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728595) (lf 1130507969470382092) (lf 1728595) (lf 1728595)) (node (lf 3449251) (lf 828753600296828940) (lf 3449251) (lf 3449251)) (lf 1116998268757737479))) (node (node (node (lf 40134925950981) (lf 9371765728147973521432) (lf 40134925950981) (lf 40134925950981)) (node (lf 1107989974287311026) (lf 8043681241621995257920) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 17114603743) (lf 1103489671851704356) (lf 17114603743) (lf 17114603743)) (node (lf 3227975) (lf 7305793448880598712356) (lf 3227975) (lf 3227975))) (node (node (lf 12013756563) (lf 5637619752) (lf 12013756563) (lf 12013756563)) (node (lf 14161600707) (lf 1117002666804592712) (lf 14161600707) (lf 14161600707)) (node (lf 61030211084363) (lf 134703328641092) (lf 61030211084363) (lf 61030211084363)) (lf 3539321)) (node (node (lf 14966579355) (lf 9150485875051465343020) (lf 14966579355) (lf 14966579355)) (node (lf 927853687049044106) (lf 9372063007504822370404) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114783975) (lf 7231889363602151653384) (lf 17114783975) (lf 17114783975)) (lf 100059450884103)) (node (node (lf 10994736881380184383498) (lf 9150566945342316298294) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1728711) (lf 1130488178797658132) (lf 1728711) (lf 1728711)) (node (lf 3244303) (lf 6051225691885624573972) (lf 3244303) (lf 3244303)) (lf 1008918473160097803)))) (node (node (node (node (lf 1138821) (lf 1117012562409111563) (lf 1138821) (lf 1138821)) (node (lf 846771849111306380) (lf 1116998268757737530) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 51133398212635) (lf 137998642298900) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195173) (lf 101165002768404) (lf 3195173) (lf 3195173))) (node (node (lf 24740152582149) (lf 9150485864056349065240) (lf 24740152582149) (lf 24740152582149)) (node (lf 11585104749883086422042) (lf 9150566950839874437184) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6778806339) (lf 1130514568285077542) (lf 6778806339) (lf 6778806339)) (node (lf 3391835) (lf 909834889216999492) (lf 3391835) (lf 3391835))) (node (node (lf 10256632915856673923078) (lf 1008918473160097832) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8412634141899923931268) (lf 9372062994310682837068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826438324303) (lf 630578716099051528) (lf 69826438324303) (lf 69826438324303)) (lf 112159246352395)) (node (node (lf 11476967587) (lf 1026915280154820652) (lf 11476967587) (lf 11476967587)) (node (lf 120960038027404) (lf 134702523547656) (lf 120960038027404) (lf 120960038027404)) (node (lf 893021) (lf 999873890375827464) (lf 893021) (lf 893021)) (lf 112159514787898))) (node (node (node (lf 1409359877) (lf 1117019160754192486) (lf 1409359877) (lf 1409359877)) (node (lf 483379) (lf 1117004865827602490) (lf 483379) (lf 483379)) (node (lf 9224371956382669815962) (lf 138002265882646) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457325) (lf 91264834125846) (lf 3457325) (lf 3457325))) (node (node (lf 1302667) (lf 8486511163792654336024) (lf 1302667) (lf 1302667)) (node (lf 140200686117023) (lf 8043699260418551283784) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369543845) (lf 138000118448170) (lf 15369543845) (lf 15369543845)) (lf 3457381)) (node (node (lf 6107389979) (lf 1117015860944044072) (lf 6107389979) (lf 6107389979)) (node (lf 40136939708425) (lf 1117019159478976596) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023669) (lf 7453151213295266594824) (lf 2023669) (lf 2023669)) (lf 1116976279532273688)) (node (node (lf 125905692565667) (lf 1116992771199549494) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972615) (lf 1130484879725854732) (lf 14966972615) (lf 14966972615)) (node (lf 140204511772862) (lf 6051225687487578062860) (lf 140204511772862) (lf 140204511772862)) (lf 136348770959418))) (node (node (node (lf 13221666949) (lf 83569997578264) (lf 13221666949) (lf 13221666949)) (node (lf 65425170161703) (lf 123152416636986) (lf 65425170161703) (lf 65425170161703)) (node (lf 1826911) (lf 1130514567479771162) (lf 1826911) (lf 1826911)) (node (lf 3522875) (lf 7305793443383040573466) (lf 3522875) (lf 3522875))) (node (node (lf 663569) (lf 1008900880973791272) (lf 663569) (lf 663569)) (node (lf 1597507) (lf 9150566955237920948296) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 1130511271360757822) (lf 135805189808295) (lf 135805189808295)) (lf 3482023)) (node (node (lf 1302559) (lf 981879282807029804) (lf 1302559) (lf 1302559)) (node (lf 58829979623499) (lf 1117012562409242714) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040053) (lf 7010456377123196321800) (lf 2040053) (lf 2040053)) (lf 9329000488)) (node (node (lf 1035927981061849222) (lf 918834386655871030) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470404363979179180050) (lf 1130512367516958732) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3178761) (lf 882806691430170636) (lf 3178761) (lf 3178761)) (lf 981894678989979720))) (node (node (node (lf 79791760605864921497911300) (lf 83568521330712) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 106115288719513) (lf 900825485704495168) (lf 106115288719513) (lf 106115288719513)) (node (lf 14967070927) (lf 1130514568150859812) (lf 14967070927) (lf 14967070927)) (node (lf 3457353) (lf 8191246171619522560036) (lf 3457353) (lf 3457353))) (node (node (lf 172051) (lf 7114014760) (lf 172051) (lf 172051)) (node (lf 8338874188302428700867) (lf 1008918473160163404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930564976683) (lf 138001997496390) (lf 59930564976683) (lf 59930564976683)) (lf 3391869)) (node (node (lf 532511) (lf 918828889097732140) (lf 532511) (lf 532511)) (node (lf 1679437) (lf 1144050653250650218) (lf 1679437) (lf 1679437)) (node (lf 16577781943) (lf 891813890416492552) (lf 16577781943) (lf 16577781943)) (lf 918834388870463542)) (node (node (lf 95668988559498) (lf 9150593966940080570422) (lf 95668988559498) (lf 95668988559498)) (node (lf 14967005383) (lf 1130494775867523092) (lf 14967005383) (lf 14967005383)) (node (lf 3162391) (lf 7010456383720266088468) (lf 3162391) (lf 3162391)) (lf 1117004867103031372))))) (node (node (node (node (node (lf 155653) (lf 126450682986507) (lf 155653) (lf 155653)) (node (lf 1351139264859291684) (lf 9371981917422762115126) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1843353) (lf 138001058529300) (lf 1843353) (lf 1843353)) (node (lf 3326231) (lf 828752501322055700) (lf 3326231) (lf 3326231))) (node (node (lf 900803498022609030) (lf 7379562404179991855128) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 136352328261814) (lf 981890277923520576) (lf 136352328261814) (lf 136352328261814)) (node (lf 17114587295) (lf 134701181157412) (lf 17114587295) (lf 17114587295)) (node (lf 3211601) (lf 909828290939273254) (lf 3211601) (lf 3211601))) (node (node (lf 172037) (lf 1008911876090232872) (lf 172037) (lf 172037)) (node (lf 55530505183301) (lf 1144026463994544204) (lf 55530505183301) (lf 55530505183301)) (node (lf 109412288176133265261609002) (lf 138002265931850) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539325)) (node (node (lf 794641) (lf 1035922479140995116) (lf 794641) (lf 794641)) (node (lf 59928551710789) (lf 1130484879457419272) (lf 59928551710789) (lf 59928551710789)) (node (lf 25233924214) (lf 7231979435594699227144) (lf 25233924214) (lf 25233924214)) (lf 1008906381418037302))) (node (node (node (lf 1335431) (lf 123152416636939) (lf 1335431) (lf 1335431)) (node (lf 12819226795) (lf 1008916274136809530) (lf 12819226795) (lf 12819226795)) (node (lf 104576584825608357357961242) (lf 137999849668630) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3309863) (lf 8191246162823429537812) (lf 3309863) (lf 3309863))) (node (node (lf 918813498284261508) (lf 1026904284635758616) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 69823350956091) (lf 9150593972437638709312) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007331) (lf 134701315375142) (lf 15504007331) (lf 15504007331)) (node (lf 3162463) (lf 999907981276201030) (lf 3162463) (lf 3162463))) (node (node (lf 1677910025) (lf 126450682986536) (lf 1677910025) (lf 1677910025)) (node (lf 56629748359235) (lf 1117012562409111636) (lf 56629748359235) (lf 56629748359235)) (node (lf 1007735) (lf 7231754255613330292744) (lf 1007735) (lf 1007735)) (lf 83565568262155)) (node (node (lf 8338730055520019054755) (lf 1144008871808679980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465223) (lf 1103490769484300296) (lf 5436465223) (lf 5436465223)) (node (lf 2007229) (lf 6124985642184786214924) (lf 2007229) (lf 2007229)) (lf 123154362794042))) (node (node (node (lf 2483200005) (lf 139647037456490) (lf 2483200005) (lf 2483200005)) (node (lf 100067571941522) (lf 7114227770) (lf 100067571941522) (lf 100067571941522)) (node (lf 761947) (lf 16845226006) (lf 761947) (lf 761947)) (node (lf 3473717) (lf 891817184522125334) (lf 3473717) (lf 3473717))) (node (node (lf 1695879) (lf 9150611964845915668504) (lf 1695879) (lf 1695879)) (node (lf 1144019871287656606) (lf 9371864833728054919240) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 65427854647335) (lf 134703329247300) (lf 65427854647335) (lf 65427854647335)) (lf 3359083)) (node (node (lf 981871590588432522) (lf 136347495776296) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13490512069) (lf 8412724223781565628506) (lf 13490512069) (lf 13490512069)) (node (lf 2056439) (lf 738665108095549448) (lf 2056439) (lf 2056439)) (lf 9060384808)) (node (node (lf 125355399856260) (lf 8486367065097252634678) (lf 125355399856260) (lf 125355399856260)) (node (lf 53331750395977) (lf 1103472078054785036) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227907) (lf 7231817308207136849932) (lf 3227907) (lf 3227907)) (lf 105562445086784))) (node (node (node (lf 188423) (lf 9150359763266782461976) (lf 188423) (lf 188423)) (node (lf 11437512780695877238806) (lf 126450951569466) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 105785658228184424664121374) (lf 1130494776941264932) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408193) (lf 855785095276511268) (lf 3408193) (lf 3408193))) (node (node (lf 1543675923) (lf 100061195714600) (lf 1543675923) (lf 1543675923)) (node (lf 5570617411) (lf 9150593976835685220424) (lf 5570617411) (lf 5570617411)) (node (lf 2040039) (lf 138001460871230) (lf 2040039) (lf 2040039)) (lf 3252619)) (node (node (lf 2080595991) (lf 8412580083304722071596) (lf 2080595991) (lf 2080595991)) (node (lf 99740291233317385855918090) (lf 9371972933313251541088) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121147447) (lf 7305649318299359805448) (lf 8121147447) (lf 8121147447)) (lf 918828891312324652)) (node (node (lf 162730472669192) (lf 1035927976699134006) (lf 162730472669192) (lf 162730472669192)) (node (lf 51132995625029) (lf 1103503963892465676) (lf 51132995625029) (lf 51132995625029)) (node (lf 3326217) (lf 882782498147827724) (lf 3326217) (lf 3326217)) (lf 109960491778120)))) (node (node (node (node (lf 286731) (lf 136348770959444) (lf 286731) (lf 286731)) (node (lf 11611234469) (lf 900825483422728250) (lf 11611234469) (lf 11611234469)) (node (lf 15101141145) (lf 1103490770289606676) (lf 15101141145) (lf 15101141145)) (node (lf 3440925) (lf 7305658332095684329492) (lf 3440925) (lf 3440925))) (node (node (lf 352267) (lf 864774698452910104) (lf 352267) (lf 352267)) (node (lf 136352328261784) (lf 105560230494272) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510321745) (lf 134702523793446) (lf 6510321745) (lf 6510321745)) (node (lf 3277139) (lf 7305793449980110340134) (lf 3277139) (lf 3277139))) (node (node (lf 83572884127876) (lf 918844280247222312) (lf 83572884127876) (lf 83572884127876)) (node (lf 97926681079912863791333380) (lf 8412724216084984234060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742797) (lf 134705073340496) (lf 7315742797) (lf 7315742797)) (lf 3506559)) (node (node (lf 1335331) (lf 8265123224305089069100) (lf 1335331) (lf 1335331)) (node (lf 100344827939109294114897932) (lf 1130488177992351752) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1040507) (lf 7453367386077380771848) (lf 1040507) (lf 1040507)) (lf 100062672109579))) (node (node (node (lf 1597579) (lf 1117015862219309152) (lf 1597579) (lf 1597579)) (node (lf 12953428113) (lf 1117002666804314170) (lf 12953428113) (lf 12953428113)) (node (lf 122610379350219) (lf 16845832214) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195179) (lf 909811792090447894) (lf 3195179) (lf 3195179))) (node (node (lf 647199) (lf 1143997876692221976) (lf 647199) (lf 647199)) (node (lf 11732417495893935570974) (lf 9371972915721065496640) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1603340847750594628) (lf 1130507971483648042) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3408225) (lf 7305793463174249873470) (lf 3408225) (lf 3408225))) (node (node (lf 12416393365) (lf 1008926169741606952) (lf 12416393365) (lf 12416393365)) (node (lf 12027736546106405347334) (lf 123152416637012) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1007715) (lf 5682263782215928414216) (lf 1007715) (lf 1007715)) (lf 900803497418096664)) (node (node (lf 3020234789) (lf 918834384642457654) (lf 3020234789) (lf 3020234789)) (node (lf 6375989323) (lf 134699301863432) (lf 6375989323) (lf 6375989323)) (node (lf 69826975227999) (lf 7231790286609372577804) (lf 69826975227999) (lf 69826975227999)) (lf 126450682773515))) (node (node (node (lf 10000343173) (lf 774702701744554008) (lf 10000343173) (lf 10000343173)) (node (lf 169328146415636) (lf 1026940568519524410) (lf 169328146415636) (lf 169328146415636)) (node (lf 6241820749) (lf 1130496975293464602) (lf 6241820749) (lf 6241820749)) (node (lf 3424567) (lf 6125057707475405668378) (lf 3424567) (lf 3424567))) (node (node (lf 7600842271574581133446) (lf 9372062965723380514840) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1581121) (lf 1035937872303784008) (lf 1581121) (lf 1581121)) (node (lf 13208400242012120989734) (lf 138002266783818) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3539307)) (node (node (lf 221205) (lf 8043600165833586163756) (lf 221205) (lf 221205)) (node (lf 13490512009) (lf 9371954915616207143002) (lf 13490512009) (lf 13490512009)) (node (lf 2056419) (lf 882780298318888968) (lf 2056419) (lf 2056419)) (lf 123154362794024)) (node (node (lf 56628540153895) (lf 8043681236124437119030) (lf 56628540153895) (lf 56628540153895)) (node (lf 12396644407632502292496) (lf 1130496974353940492) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3293443) (lf 7305649320498383061004) (lf 3293443) (lf 3293443)) (lf 1035933476472012864))) (node (node (node (lf 1368199) (lf 8043600154838469885976) (lf 1368199) (lf 1368199)) (node (lf 135802102669479) (lf 139646433312826) (lf 135802102669479) (lf 135802102669479)) (node (lf 140202833862875) (lf 138001058660388) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178821) (lf 101166076264484) (lf 3178821) (lf 3178821))) (node (node (lf 10403094675) (lf 105557411708968) (lf 10403094675) (lf 10403094675)) (node (lf 13356277955) (lf 9371972920119112007752) (lf 13356277955) (lf 13356277955)) (node (lf 16711983305) (lf 134703328395332) (lf 16711983305) (lf 16711983305)) (lf 3449251)) (node (node (lf 6375596055) (lf 8412616112101741101100) (lf 6375596055) (lf 6375596055)) (node (lf 120410282221763) (lf 9372063005305799114848) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114800375) (lf 747672310303211528) (lf 17114800375) (lf 17114800375)) (lf 1008900880973791243)) (node (node (lf 58827831861283) (lf 8265123229802647207990) (lf 58827831861283) (lf 58827831861283)) (node (lf 12544200348022960848916) (lf 134700106694676) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3326221) (lf 891794094777614356) (lf 3326221) (lf 3326221)) (lf 112155823800331)))) (node (node (node (node (lf 548899) (lf 1008926172627337306) (lf 548899) (lf 548899)) (node (lf 11611185293) (lf 1008911876090232890) (lf 11611185293) (lf 11611185293)) (node (lf 52233044189211) (lf 134700107169812) (lf 52233044189211) (lf 52233044189211)) (node (lf 3211553) (lf 891813891221798932) (lf 3211553) (lf 3211553))) (node (node (lf 1400971) (lf 8265042148516679974936) (lf 1400971) (lf 1400971)) (node (lf 11585104751532957909034) (lf 8412697187890150195264) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859683) (lf 1130511269750145062) (lf 1859683) (lf 1859683)) (node (lf 3490133) (lf 909831590682116158) (lf 3490133) (lf 3490133))) (node (node (lf 10201768068) (lf 1026930672914726952) (lf 10201768068) (lf 10201768068)) (node (lf 125907840311429) (lf 9150611993433217990732) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315497005) (lf 134705073471582) (lf 7315497005) (lf 7315497005)) (lf 100064886702087)) (node (node (lf 3422904355) (lf 8412724198492798189612) (lf 3422904355) (lf 3422904355)) (node (lf 121509793800333) (lf 1130494775062216712) (lf 121509793800333) (lf 121509793800333)) (node (lf 2089211) (lf 7453376393276635529224) (lf 2089211) (lf 2089211)) (lf 105557411708939))) (node (node (node (lf 7158066364012550996100) (lf 1117018061242564708) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105564794618000) (lf 1008918473160097850) (lf 105564794618000) (lf 105564794618000)) (node (lf 9224371956933029675162) (lf 138001863180310) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326251) (lf 90165322481686) (lf 3326251) (lf 3326251))) (node (node (lf 1302673) (lf 9150566928849641881624) (lf 1302673) (lf 1302673)) (node (lf 106115691372703) (lf 1144019866924957760) (lf 106115691372703) (lf 106115691372703)) (node (lf 1603340847750348836) (lf 1130512369530224682) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3375461) (lf 909835983762571334) (lf 3375461) (lf 3375461))) (node (node (lf 6107160603) (lf 1144034160575987752) (lf 6107160603) (lf 6107160603)) (node (lf 8486430125394151096454) (lf 1117018059967332436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811059) (lf 7010429355525432049672) (lf 811059) (lf 811059)) (lf 1008889885857349643)) (node (node (lf 6778363941) (lf 1026920777309962294) (lf 6778363941) (lf 6778363941)) (node (lf 7449862223) (lf 134699302109192) (lf 7449862223) (lf 7449862223)) (node (lf 14093884496544902529086) (lf 8191020978444014092300) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 7114014731))) (node (node (node (lf 11074117765) (lf 83568521183256) (lf 11074117765) (lf 11074117765)) (node (lf 34638307680279) (lf 1144034160575987770) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832853197) (lf 1130511268944838682) (lf 14832853197) (lf 14832853197)) (node (lf 3440955) (lf 891813891624452122) (lf 3440955) (lf 3440955))) (node (node (lf 5435957261) (lf 918828887084204072) (lf 5435957261) (lf 5435957261)) (node (lf 12953575609) (lf 8412697192288196706376) (lf 12953575609) (lf 12953575609)) (node (lf 16577781927) (lf 138003608961118) (lf 16577781927) (lf 16577781927)) (lf 3285391)) (node (node (lf 172045) (lf 9371765739143089799212) (lf 172045) (lf 172045)) (node (lf 1646729) (lf 1035947768177016922) (lf 1646729) (lf 1646729)) (node (lf 1859763) (lf 6051225685288554807304) (lf 1859763) (lf 1859763)) (lf 126452897726504)) (node (node (lf 127005875298467) (lf 8265060179407863906358) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107603027) (lf 1103489670241091596) (lf 6107603027) (lf 6107603027)) (node (lf 3514795) (lf 7305658327697637818380) (lf 3514795) (lf 3514795)) (lf 1116998269764829248))) (node (node (node (lf 40134926082057) (lf 864774695634288664) (lf 40134926082057) (lf 40134926082057)) (node (lf 1107986675685277862) (lf 8265042170506912530496) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101321375) (lf 1103490771363348516) (lf 15101321375) (lf 15101321375)) (node (lf 3260743) (lf 882795692287361060) (lf 3260743) (lf 3260743))) (node (node (lf 14161240211) (lf 119852807700520) (lf 14161240211) (lf 14161240211)) (node (lf 15235342531) (lf 1144024264971468872) (lf 15235342531) (lf 15235342531)) (node (lf 61030211084331) (lf 138001863524420) (lf 61030211084331) (lf 61030211084331)) (lf 3187075)) (node (node (lf 14966841503) (lf 918828887621337132) (lf 14966841503) (lf 14966841503)) (node (lf 981897982156300426) (lf 1117019159479009382) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2089207) (lf 765686708812726280) (lf 2089207) (lf 2089207)) (lf 100059450884107)) (node (node (lf 10994736881380117200906) (lf 9371927874227233570870) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1827015) (lf 1103472078591655956) (lf 1827015) (lf 1827015)) (node (lf 3260687) (lf 6125012668180596998164) (lf 3260687) (lf 3260687)) (lf 1008918476045942860)))) (node (node (node (node (lf 1204357) (lf 1117012563684425818) (lf 1204357) (lf 1204357)) (node (lf 1433771) (lf 1144019866924613690) (lf 1433771) (lf 1433771)) (node (lf 52232909905947) (lf 137999044263958) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162407) (lf 7305793440084505690132) (lf 3162407) (lf 3162407))) (node (node (lf 5167751181) (lf 918817892505059352) (lf 5167751181) (lf 5167751181)) (node (lf 12953559213) (lf 9371927879724791709760) (lf 12953559213) (lf 12953559213)) (node (lf 7181492323) (lf 134701315129382) (lf 7181492323) (lf 7181492323)) (node (lf 3440987) (lf 107764488208452) (lf 3440987) (lf 3440987))) (node (node (lf 10256632915856606773254) (lf 1026932871938015272) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1026930679425286276) (lf 1008926169741606996) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826438291535) (lf 5682227753418909384712) (lf 69826438291535) (lf 69826438291535)) (lf 9060384779)) (node (node (lf 11476983971) (lf 9150611975841031946284) (lf 11476983971) (lf 11476983971)) (node (lf 990904631520952460) (lf 138001058430984) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 208915397443676) (lf 74774173319176) (lf 208915397443676) (lf 208915397443676)) (lf 5637619719))) (node (node (node (lf 2483101701) (lf 1144040757645852683) (lf 2483101701) (lf 2483101701)) (node (lf 417811) (lf 1144026463994478650) (lf 417811) (lf 417811)) (node (lf 1810525) (lf 16442327062) (lf 1810525) (lf 1810525)) (node (lf 3522861) (lf 104465953177622) (lf 3522861) (lf 3522861))) (node (node (lf 1433739) (lf 1008889886529028120) (lf 1433739) (lf 1433739)) (node (lf 140200551833775) (lf 8412634141893413404744) (lf 140200551833775) (lf 140200551833775)) (node (lf 1099004218327990436) (lf 1130525563669954602) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3506533)) (node (node (lf 50031738740763) (lf 1144037459110920232) (lf 50031738740763) (lf 50031738740763)) (node (lf 44535120453641) (lf 1144040757645852756) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056437) (lf 666607517010395144) (lf 2056437) (lf 2056437)) (lf 94560953106443)) (node (node (lf 125905692565637) (lf 1144014369366425654) (lf 125905692565637) (lf 125905692565637)) (node (lf 122059683872966) (lf 134699569823756) (lf 122059683872966) (lf 122059683872966)) (node (lf 1148555360443547838) (lf 6125012663782550487052) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 139646432919563))) (node (node (node (lf 13221798021) (lf 1116976278524985368) (lf 13221798021) (lf 13221798021)) (node (lf 65425170161687) (lf 1117015860944044090) (lf 65425170161687) (lf 65425170161687)) (node (lf 69825498701915) (lf 137999044706330) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244351) (lf 882790194729222170) (lf 3244351) (lf 3244351))) (node (node (lf 9731940489) (lf 1026915279751708712) (lf 9731940489) (lf 9731940489)) (node (lf 4765294659) (lf 9371927884122838220872) (lf 4765294659) (lf 4765294659)) (node (lf 1108012517094375590) (lf 1130512370872401982) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359091)) (node (node (lf 253979) (lf 1026915279751823404) (lf 253979) (lf 253979)) (node (lf 58829979639883) (lf 1144034160576118874) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007269) (lf 7231817306008113594376) (lf 2007269) (lf 2007269)) (lf 136348502523944)) (node (node (lf 1035927981531652230) (lf 9150503894947532996662) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1794259) (lf 1103492968776024076) (lf 1794259) (lf 1794259)) (node (lf 3211529) (lf 891813890684928012) (lf 3211529) (lf 3211529)) (lf 1008916276754251848))) (node (node (node (lf 684626317392527492) (lf 1026904284635545624) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 136902151184567) (lf 9150485886046581620800) (lf 136902151184567) (lf 136902151184567)) (node (lf 17114587355) (lf 134701180911652) (lf 17114587355) (lf 17114587355)) (node (lf 3195211) (lf 828755801064947750) (lf 3195211) (lf 3195211))) (node (node (lf 5704425491) (lf 136347495383080) (lf 5704425491) (lf 5704425491)) (node (lf 1613893) (lf 1026932871938080844) (lf 1613893) (lf 1613893)) (node (lf 61030076801099) (lf 1130525565549002822) (lf 61030076801099) (lf 61030076801099)) (lf 3416479)) (node (node (lf 794655) (lf 9150503889449974857772) (lf 794655) (lf 794655)) (node (lf 44535388921925) (lf 1103458883646619656) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023607) (lf 909828288926007304) (lf 2023607) (lf 2023607)) (lf 100061195714571)) (node (node (lf 1417261) (lf 9371954895824997842998) (lf 1417261) (lf 1417261)) (node (lf 16577716423) (lf 1103475377126588436) (lf 16577716423) (lf 16577716423)) (node (lf 3211543) (lf 7231817312605183361044) (lf 3211543) (lf 3211543)) (lf 119852807913483))))) (node (node (node (node (node (lf 286725) (lf 126453166162004) (lf 286725) (lf 286725)) (node (lf 1351139264859291660) (lf 1116992771199942710) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 2040009) (lf 1130507970007253012) (lf 2040009) (lf 2040009)) (node (lf 3195163) (lf 7305649324896429572116) (lf 3195163) (lf 3195163))) (node (node (lf 1138699) (lf 864774696976515096) (lf 1138699) (lf 1138699)) (node (lf 1116998273120780440) (lf 1008911876090396736) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 9371954918371161129118) (lf 137999716040740) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244369) (lf 101166210482214) (lf 3244369) (lf 3244369))) (node (node (lf 5704425477) (lf 1026926274868150312) (lf 5704425477) (lf 5704425477)) (node (lf 55531042054213) (lf 981896876067078220) (lf 55531042054213) (lf 55531042054213)) (node (lf 109412288167125515646877738) (lf 1130525565817438282) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3359103)) (node (node (lf 794689) (lf 94565114216492) (lf 794689) (lf 794689)) (node (lf 42336231399437) (lf 134699301388296) (lf 42336231399437) (lf 42336231399437)) (node (lf 3080313) (lf 7305766411889671651336) (lf 3080313) (lf 3080313)) (lf 1026920777309929483))) (node (node (node (lf 1597575) (lf 123154631311456) (lf 1597575) (lf 1597575)) (node (lf 12819226791) (lf 1026930672914726970) (lf 12819226791) (lf 12819226791)) (node (lf 104576584825608357357895706) (lf 134701583253526) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326247) (lf 999880487445594132) (lf 3326247) (lf 3326247))) (node (node (lf 7527046280383705464964) (lf 1035911484024717336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 69823350956087) (lf 9371954901322555981888) (lf 69823350956087) (lf 69823350956087)) (node (lf 1035953273856082082) (lf 137999850258470) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277151) (lf 108864000081990) (lf 3277151) (lf 3277151))) (node (node (lf 1677893641) (lf 7114227752) (lf 1677893641) (lf 1677893641)) (node (lf 56630151028807) (lf 1144034160575987796) (lf 56630151028807) (lf 56630151028807)) (node (lf 974947) (lf 630578719991365640) (lf 974947) (lf 974947)) (lf 819738704393715736)) (node (node (lf 1351717) (lf 9372062976718496792620) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 1130512367248523272) (lf 6376005711) (lf 6376005711)) (node (lf 1810621) (lf 6272559594774731063308) (lf 1810621) (lf 1810621)) (lf 123154631229498))) (node (node (node (lf 4630683653) (lf 139646433312779) (lf 4630683653) (lf 4630683653)) (node (lf 3422855189) (lf 136347495596090) (lf 3422855189) (lf 3422855189)) (node (lf 6510321749) (lf 1103472078994309146) (lf 6510321749) (lf 6510321749)) (node (lf 3506485) (lf 891820483057057814) (lf 3506485) (lf 3506485))) (node (node (lf 1433759) (lf 1035911484293300248) (lf 1433759) (lf 1433759)) (node (lf 1144019871287591070) (lf 981894675970031688) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 13208400242012121219142) (lf 134703463465030) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391851)) (node (node (lf 119857371897994) (lf 139646433312808) (lf 119857371897994) (lf 119857371897994)) (node (lf 110514274869385) (lf 8486511200076538052698) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023651) (lf 747672307484508168) (lf 2023651) (lf 2023651)) (lf 5637472267)) (node (node (lf 125355869642884) (lf 864791191127326774) (lf 125355869642884) (lf 125355869642884)) (node (lf 53331750363153) (lf 1130493675819008012) (lf 53331750363153) (lf 53331750363153)) (node (lf 3252619) (lf 7305604284502109274124) (lf 3252619) (lf 3252619)) (lf 981890277923356683))) (node (node (node (lf 319495) (lf 819738698957897752) (lf 319495) (lf 319495)) (node (lf 105015777091763) (lf 1117019159478976570) (lf 105015777091763) (lf 105015777091763)) (node (lf 12913288357932668928030) (lf 1103475378200330276) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3440961) (lf 882806693040783396) (lf 3440961) (lf 3440961))) (node (node (lf 1812111379) (lf 981884780365135912) (lf 1812111379) (lf 1812111379)) (node (lf 6644359235) (lf 8486529204579442917448) (lf 6644359235) (lf 6644359235)) (node (lf 1892553) (lf 1103490773510832196) (lf 1892553) (lf 1892553)) (lf 3375481)) (node (node (lf 4228112411) (lf 7527172396562072010796) (lf 4228112411) (lf 4228112411)) (node (lf 99740291233317385788735498) (lf 1035951066711900256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523800679) (lf 738665111048454152) (lf 8523800679) (lf 8523800679)) (lf 94563637493771)) (node (node (lf 1400875) (lf 100062672355382) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 1130525561656688652) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178765) (lf 693635708220522516) (lf 3178765) (lf 3178765)) (lf 1117002667811340360)))) (node (node (node (node (lf 548875) (lf 139646433132555) (lf 548875) (lf 548875)) (node (lf 12684992683) (lf 918839882200645690) (lf 12684992683) (lf 12684992683)) (node (lf 16711950489) (lf 1130512368053829652) (lf 16711950489) (lf 16711950489)) (node (lf 3490077) (lf 747678907372978196) (lf 3490077) (lf 3490077))) (node (node (lf 614411) (lf 9150449835259330035736) (lf 614411) (lf 614411)) (node (lf 34638576115739) (lf 1116998268757901376) (lf 34638576115739) (lf 34638576115739)) (node (lf 1585320401457348688) (lf 138001058676774) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375445) (lf 8191246172719034187814) (lf 3375445) (lf 3375445))) (node (node (lf 10201768082) (lf 109956800512040) (lf 10201768082) (lf 10201768082)) (node (lf 112713432342723) (lf 9150593979034708475980) (lf 112713432342723) (lf 112713432342723)) (node (lf 7315742765) (lf 138003608223824) (lf 7315742765) (lf 7315742765)) (lf 3539327)) (node (node (lf 2617548835) (lf 8412697176895033917484) (lf 2617548835) (lf 2617548835)) (node (lf 121509793849541) (lf 1103472077786349576) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007723) (lf 882780299124572168) (lf 1007723) (lf 1007723)) (lf 100064887128118))) (node (node (node (lf 1335443) (lf 1144037459110920203) (lf 1335443) (lf 1335443)) (node (lf 1581229) (lf 1144024264971190330) (lf 1581229) (lf 1581229)) (node (lf 122610245066907) (lf 134702925594646) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244331) (lf 84667764260886) (lf 3244331) (lf 3244331))) (node (node (lf 9961593097067841011718) (lf 8265123213309972791320) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 11732696719620923932702) (lf 9150620994035402981440) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1603340847750594596) (lf 1103489672254357546) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3440993) (lf 882809985938522174) (lf 3440993) (lf 3440993))) (node (node (lf 12416393353) (lf 1026940568519524392) (lf 12416393353) (lf 12416393353)) (node (lf 12027736546106338197510) (lf 1117015860944044116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1007699) (lf 6051198663690790535176) (lf 1007699) (lf 1007699)) (lf 83571944095768)) (node (node (lf 55528357437477) (lf 100061195747382) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449731147) (lf 137997836746760) (lf 7449731147) (lf 7449731147)) (node (lf 69826975227967) (lf 7305577262904345001996) (lf 69826975227967) (lf 69826975227967)) (lf 126453166161978))) (node (node (node (lf 11074084997) (lf 83566776352792) (lf 11074084997) (lf 11074084997)) (node (lf 20669825044) (lf 1035947767908483130) (lf 20669825044) (lf 20669825044)) (node (lf 761941) (lf 134702523695130) (lf 761941) (lf 761941)) (node (lf 3522871) (lf 828752501724708890) (lf 3522871) (lf 3522871))) (node (node (lf 1187857) (lf 819749693805658152) (lf 1187857) (lf 1187857)) (node (lf 21475369022) (lf 109958277005384) (lf 21475369022) (lf 21475369022)) (node (lf 15504007367) (lf 16443179088) (lf 15504007367) (lf 15504007367)) (lf 3162479)) (node (node (lf 221197) (lf 8412535047308448284716) (lf 221197) (lf 221197)) (node (lf 1646789) (lf 1026940568922259546) (lf 1646789) (lf 1646789)) (node (lf 2056403) (lf 891787497707847688) (lf 2056403) (lf 2056403)) (lf 123151745089547)) (node (node (lf 10846928731713944436742) (lf 8412616117599299239990) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12396644407632502259728) (lf 134702523580428) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3318163) (lf 7453223273088327909388) (lf 3318163) (lf 3318163)) (lf 1035933476740448320))) (node (node (node (lf 1630343) (lf 8264961083723387158552) (lf 1630343) (lf 1630343)) (node (lf 855785096552530086) (lf 1144050653250650170) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 123710025195679) (lf 1103486373316771876) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162439) (lf 101166076510244) (lf 3162439) (lf 3162439))) (node (node (lf 12013707411) (lf 109955995090984) (lf 12013707411) (lf 12013707411)) (node (lf 13624713411) (lf 1035937872572366920) (lf 13624713411) (lf 13624713411)) (node (lf 2040009) (lf 138001863278660) (lf 2040009) (lf 2040009)) (lf 3473785)) (node (node (lf 6375858207) (lf 8486403088396713525292) (lf 6375858207) (lf 6375858207)) (node (lf 981897982156300482) (lf 1117018059967381604) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2040055) (lf 8191102041038283653128) (lf 2040055) (lf 2040055)) (lf 94567328989228)) (node (node (lf 10994520700901422022666) (lf 8486484158687564480566) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1531274456545656852) (lf 137998641578004) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 3162383) (lf 81369229344788) (lf 3162383) (lf 3162383)) (lf 112159514853452)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035947770123173978) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12684992653) (lf 1035933474257109050) (lf 12684992653) (lf 12684992653)) (node (lf 51133398278219) (lf 1130525562193559572) (lf 51133398278219) (lf 51133398278219)) (node (lf 3244321) (lf 101165002522644) (lf 3244321) (lf 3244321))) (node (node (lf 1663115) (lf 8412616101106624823320) (lf 1663115) (lf 1663115)) (node (lf 11585104751532957909018) (lf 8486484164185122619456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913040483) (lf 1130512369261789222) (lf 6913040483) (lf 6913040483)) (node (lf 3539285) (lf 104465953325118) (lf 3539285) (lf 3539285))) (node (node (lf 84022336846697872777953286) (lf 1117002666804314152) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1026932878649893058) (lf 9371981929517390020684) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 69826438324327) (lf 138003608354910) (lf 69826438324327) (lf 69826438324327)) (lf 100064618266635)) (node (node (lf 6644129827) (lf 1008900881645305900) (lf 6644129827) (lf 6644129827)) (node (lf 120960038027460) (lf 1103475376321282056) (lf 120960038027460) (lf 120960038027460)) (node (lf 2056411) (lf 8191246156226359771144) (lf 2056411) (lf 2056411)) (lf 105562444922938))) (node (node (node (lf 1089541) (lf 1144039658134208523) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 1035940071326974010) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 134703462531094) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391789) (lf 101166210138134) (lf 3391789) (lf 3391789))) (node (node (lf 1433745) (lf 9371927857734559154200) (lf 1433745) (lf 1433745)) (node (lf 140200686117047) (lf 9372062987713613070400) (lf 140200686117047) (lf 140200686117047)) (node (lf 15369789637) (lf 1130514568553513002) (lf 15369789637) (lf 15369789637)) (lf 3391845)) (node (node (lf 3959644179) (lf 1026943867054456872) (lf 3959644179) (lf 3959644179)) (node (lf 1646665) (lf 1144039658134208596) (lf 1646665) (lf 1646665)) (node (lf 679987) (lf 7231790284410349322248) (lf 679987) (lf 679987)) (lf 1026904286984699928)) (node (node (lf 6778298373) (lf 1035927976698921014) (lf 6778298373) (lf 6778298373)) (node (lf 13893198023) (lf 137997836992520) (lf 13893198023) (lf 13893198023)) (node (lf 14093884496544902398014) (lf 666609718046916620) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 9329000506))) (node (node (node (lf 13221601413) (lf 1008889885857480728) (lf 13221601413) (lf 13221601413)) (node (lf 30239992635415) (lf 1026943867054456890) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305037) (lf 1103490770692259866) (lf 15101305037) (lf 15101305037)) (node (lf 3473723) (lf 909828290133966874) (lf 3473723) (lf 3473723))) (node (node (lf 139273) (lf 94563637493800) (lf 139273) (lf 139273)) (node (lf 12953559225) (lf 8486484168583169130568) (lf 12953559225) (lf 12953559225)) (node (lf 15503777959) (lf 16443179118) (lf 15503777959) (lf 15503777959)) (lf 3309935)) (node (node (lf 761877) (lf 900814488306401324) (lf 761877) (lf 761877)) (node (lf 1663051) (lf 9150621008329054142554) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 6125012661583527231496) (lf 1728691) (lf 1728691)) (lf 9060565032)) (node (node (lf 819750800901554310) (lf 8412634131997808754742) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5704933395) (lf 1130511268005314572) (lf 5704933395) (lf 5704933395)) (node (lf 3547567) (lf 747674509326467084) (lf 3547567) (lf 3547567)) (lf 1116998270033264704))) (node (node (node (lf 79790579942186610048679940) (lf 900803493190123544) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1107989974287311014) (lf 8412616123096857378880) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 140202833862863) (lf 1130512369127571492) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293511) (lf 7453376408669798318116) (lf 3293511) (lf 3293511))) (node (node (lf 945853788618653843) (lf 123151745237032) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 14161633475) (lf 9372062992111659581512) (lf 14161633475) (lf 14161633475)) (node (lf 59930565173323) (lf 1130514570432561222) (lf 59930565173323) (lf 59930565173323)) (lf 3219847)) (node (node (lf 122058542669978) (lf 8043699245025388494892) (lf 122058542669978) (lf 122058542669978)) (node (lf 981896882577490058) (lf 1144040757645885542) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17114783927) (lf 855785093397463048) (lf 17114783927) (lf 17114783927)) (lf 100064886734902)) (node (node (lf 95669055742090) (lf 8412724203990356328502) (lf 95669055742090) (lf 95669055742090)) (node (lf 2023647) (lf 1130493676355878932) (lf 2023647) (lf 2023647)) (node (lf 3293455) (lf 6272586620770541846548) (lf 3293455) (lf 3293455)) (lf 112159515033676)))) (node (node (node (node (lf 1335429) (lf 1144034161180262490) (lf 1335429) (lf 1335429)) (node (lf 1433767) (lf 918844280247222330) (lf 1433767) (lf 1433767)) (node (lf 52232909840411) (lf 134701180551190) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 882786896194338836) (lf 3211559) (lf 3211559))) (node (node (lf 81000834017446539126980612) (lf 9150503878454858579992) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12886450348) (lf 8412724209487914467392) (lf 12886450348) (lf 12886450348)) (node (lf 15504023779) (lf 137999850012710) (lf 15504023779) (lf 15504023779)) (node (lf 3473755) (lf 999906881764573252) (lf 3473755) (lf 3473755))) (node (node (lf 1253401) (lf 119852807913512) (lf 1253401) (lf 1253401)) (node (lf 1026932878448541828) (lf 1026940568519524436) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1648378493627318350) (lf 6124949611188743929864) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 119855827861515)) (node (node (lf 12013854883) (lf 9371972904725949218860) (lf 12013854883) (lf 12013854883)) (node (lf 120960037978252) (lf 1103486371437723656) (lf 120960037978252) (lf 120960037978252)) (node (lf 2056413) (lf 666609712141336588) (lf 2056413) (lf 2056413)) (lf 5637619723))) (node (node (node (lf 4630585349) (lf 136348502524010) (lf 4630585349) (lf 4630585349)) (node (lf 3959873587) (lf 119852807913530) (lf 3959873587) (lf 3959873587)) (node (lf 6510321755) (lf 16844980246) (lf 6510321755) (lf 6510321755)) (node (lf 3375413) (lf 107764488110102) (lf 3375413) (lf 3375413))) (node (node (lf 1695883) (lf 9150593950447406153752) (lf 1695883) (lf 1695883)) (node (lf 140200551833759) (lf 8486421118188385828936) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892455) (lf 138000118693930) (lf 1892455) (lf 1892455)) (lf 3539301)) (node (node (lf 85232590957989897410068490) (lf 1117018059967332392) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 44535120437257) (lf 136347495776340) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007267) (lf 8191020976244990836744) (lf 2007267) (lf 2007267)) (lf 9328607272)) (node (node (lf 94569074278532) (lf 864791189650931766) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535523156041) (lf 137998104707084) (lf 44535523156041) (lf 44535523156041)) (node (lf 3162371) (lf 6272586616372495335436) (lf 3162371) (lf 3162371)) (lf 900825487650652224))) (node (node (node (lf 7231862348606289805445) (lf 8264916047727113371672) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 65424633159703) (lf 1144037459110920250) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825364451407) (lf 1130525562596212762) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277119) (lf 891797393983979546) (lf 3277119) (lf 3277119))) (node (node (lf 1187981) (lf 94565113888808) (lf 1187981) (lf 1187981)) (node (lf 5033730115) (lf 8412724213885960978504) (lf 5033730115) (lf 5033730115)) (node (lf 1892581) (lf 1130514569895690302) (lf 1892581) (lf 1892581)) (lf 3391859)) (node (node (lf 253975) (lf 94565114003500) (lf 253975) (lf 253975)) (node (lf 58829979607107) (lf 9372063002007264231514) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023543) (lf 7305604282303086018568) (lf 2023543) (lf 2023543)) (lf 136348770959400)) (node (node (lf 22542605918217) (lf 9371864823832450269238) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 1130514566540247052) (lf 1728707) (lf 1728707)) (node (lf 3227913) (lf 909828289194442764) (lf 3227913) (lf 3227913)) (lf 1026930675263766600))) (node (node (node (lf 7379382255801213173892) (lf 83569997725720) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 136901614297241) (lf 918839882737614912) (lf 136901614297241) (lf 136901614297241)) (node (lf 14967070879) (lf 137999715794980) (lf 14967070879) (lf 14967070879)) (node (lf 3293515) (lf 855785095410728998) (lf 3293515) (lf 3293515))) (node (node (lf 204821) (lf 139646432919592) (lf 204821) (lf 204821)) (node (lf 55530236715075) (lf 1035940071327039564) (lf 55530236715075) (lf 55530236715075)) (node (lf 61030076801067) (lf 134703462858822) (lf 61030076801067) (lf 61030076801067)) (lf 3441021)) (node (node (lf 204817) (lf 981879282807242796) (lf 204817) (lf 204817)) (node (lf 51132727140427) (lf 1130480481410842632) (lf 51132727140427) (lf 51132727140427)) (node (lf 2039929) (lf 101164197216264) (lf 2039929) (lf 2039929)) (lf 100064886947894)) (node (node (lf 24741897609229) (lf 1026920777712959542) (lf 24741897609229) (lf 24741897609229)) (node (lf 135254830104774) (lf 1130496974890811412) (lf 135254830104774) (lf 135254830104774)) (node (lf 3227927) (lf 7305604288900155785236) (lf 3227927) (lf 3227927)) (lf 119856096297044))))) (node (node (node (node (node (lf 548869) (lf 9329000532) (lf 548869) (lf 548869)) (node (lf 11068532857727317475340) (lf 1144014369366818870) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1646745) (lf 1103489670777962516) (lf 1646745) (lf 1646745)) (node (lf 3375389) (lf 738671708118220820) (lf 3375389) (lf 3375389))) (node (node (lf 106507) (lf 8043645190834743672856) (lf 106507) (lf 106507)) (node (lf 136351858475160) (lf 1026926274868314176) (lf 136351858475160) (lf 136351858475160)) (node (lf 1843297) (lf 1103475378334548006) (lf 1843297) (lf 1843297)) (node (lf 3293521) (lf 999900283486847014) (lf 3293521) (lf 3293521))) (node (node (lf 696341) (lf 105560230330408) (lf 696341) (lf 696341)) (node (lf 55531042086981) (lf 9150566957436944203852) (lf 55531042086981) (lf 55531042086981)) (node (lf 109412288176132714901618730) (lf 134703731294282) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3383707)) (node (node (lf 6510092313) (lf 1116987273641623596) (lf 6510092313) (lf 6510092313)) (node (lf 59928551710733) (lf 137997836271624) (lf 59928551710733) (lf 59928551710733)) (node (lf 2039993) (lf 855758701360300040) (lf 2039993) (lf 2039993)) (lf 100062672109575))) (node (node (node (lf 1204363) (lf 1117015861950873696) (lf 1204363) (lf 1204363)) (node (lf 1433773) (lf 1035937872303685690) (lf 1433773) (lf 1433773)) (node (lf 104576584816600607743361050) (lf 138000118136854) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3457321) (lf 738675003700232214) (lf 3457321) (lf 3457321))) (node (node (lf 918828891648401546) (lf 83569997938712) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 69823216705591) (lf 1026926275271098432) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 134702523826218) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 111063023091786) (lf 3318163) (lf 3318163))) (node (node (lf 101715094446217) (lf 136347495596072) (lf 101715094446217) (lf 101715094446217)) (node (lf 12027628456416746422278) (lf 1026943867054456916) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 974931) (lf 630578722004631560) (lf 974931) (lf 974931)) (lf 83566776221707)) (node (node (lf 2751766563) (lf 864791188308705334) (lf 2751766563) (lf 2751766563)) (node (lf 7449747535) (lf 1103492968507588616) (lf 7449747535) (lf 7449747535)) (node (lf 137455329837244) (lf 828743704692031500) (lf 137455329837244) (lf 137455329837244)) (lf 125351036928011))) (node (node (node (lf 4630814725) (lf 139647305891946) (lf 4630814725) (lf 4630814725)) (node (lf 20669939748) (lf 139646433132602) (lf 20669939748) (lf 20669939748)) (node (lf 6510321741) (lf 1130493676758532122) (lf 6510321741) (lf 6510321741)) (node (lf 3522869) (lf 107757508788246) (lf 3522869) (lf 3522869))) (node (node (lf 1695903) (lf 1116976278525526040) (lf 1695903) (lf 1695903)) (node (lf 9371810785588483047582) (lf 1008916274136907848) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 13208400242012121219110) (lf 138001998348358) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3441003)) (node (node (lf 119857170497674) (lf 7527091331768779194412) (lf 119857170497674) (lf 119857170497674)) (node (lf 1646791) (lf 1008926170412744794) (lf 1646791) (lf 1646791)) (node (lf 2023635) (lf 101164196741128) (lf 2023635) (lf 2023635)) (lf 9328820264)) (node (node (lf 1368103) (lf 9150449851752004452406) (lf 1368103) (lf 1368103)) (node (lf 101553310987325458780586000) (lf 1103473177566429196) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3260675) (lf 693631313797922828) (lf 3260675) (lf 3260675)) (lf 981890281211904064))) (node (node (node (lf 581639) (lf 7084369463003828371480) (lf 581639) (lf 581639)) (node (lf 101717107957927) (lf 1144040757645852730) (lf 101717107957927) (lf 101717107957927)) (node (lf 12913288357382577569822) (lf 1130496975964553252) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3522881) (lf 891813892295540772) (lf 3522881) (lf 3522881))) (node (node (lf 5570207763) (lf 1026920777309929512) (lf 5570207763) (lf 5570207763)) (node (lf 5570650179) (lf 1026930673317609544) (lf 5570650179) (lf 5570650179)) (node (lf 2040037) (lf 1130512371275055172) (lf 2040037) (lf 2040037)) (lf 3408249)) (node (node (lf 6375596059) (lf 900814489111822380) (lf 6375596059) (lf 6375596059)) (node (lf 113813212455107) (lf 9150621011627589025888) (lf 113813212455107) (lf 113813212455107)) (node (lf 8523800631) (lf 828753600028393480) (lf 8523800631) (lf 8523800631)) (lf 94567328809004)) (node (node (lf 32438613270563) (lf 1116992771199762486) (lf 32438613270563) (lf 32438613270563)) (node (lf 1531274456545771588) (lf 134699570544652) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 3195149) (lf 738671705165316116) (lf 3195149) (lf 3195149)) (lf 1117002668079775816)))) (node (node (node (node (lf 286739) (lf 139647305891924) (lf 286739) (lf 286739)) (node (lf 11611234445) (lf 105558753935418) (lf 11611234445) (lf 11611234445)) (node (lf 136354475868312) (lf 1103492969312894996) (lf 136354475868312) (lf 136354475868312)) (node (lf 3522845) (lf 855785094202769428) (lf 3522845) (lf 3522845))) (node (node (lf 1155211) (lf 9371810764144247308312) (lf 1155211) (lf 1155211)) (node (lf 34638576050203) (lf 1144019866924777536) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321437) (lf 1130507971215212582) (lf 15101321437) (lf 15101321437)) (node (lf 3391829) (lf 909828291207708714) (lf 3391829) (lf 3391829))) (node (node (lf 83572884127876) (lf 981894675969933352) (lf 83572884127876) (lf 83572884127876)) (node (lf 125907840311491) (lf 9371954907919625748556) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315693645) (lf 16442572880) (lf 7315693645) (lf 7315693645)) (lf 83571943604235)) (node (node (lf 2885984291) (lf 981879283881033772) (lf 2885984291) (lf 2885984291)) (node (lf 112713566560397) (lf 1130493675550572552) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007707) (lf 8191237149027105013768) (lf 1007707) (lf 1007707)) (lf 1116992772475125814))) (node (node (node (lf 1597587) (lf 125351439925259) (lf 1597587) (lf 1597587)) (node (lf 1417361) (lf 112155823800378) (lf 1417361) (lf 1417361)) (node (lf 122610245001371) (lf 138001460477974) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260715) (lf 101166075904022) (lf 3260715) (lf 3260715))) (node (node (lf 1187979) (lf 8412697165899917639704) (lf 1187979) (lf 1187979)) (node (lf 11732696719620923899934) (lf 9371981922920320254016) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 1603336999258325028) (lf 1130511270018580522) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490145) (lf 891817185193279550) (lf 3490145) (lf 3490145))) (node (node (lf 101165338624136) (lf 119853881704488) (lf 101165338624136) (lf 101165338624136)) (node (lf 13893181639) (lf 1144037459110920276) (lf 13893181639) (lf 13893181639)) (node (lf 1007667) (lf 6124985639985762959368) (lf 1007667) (lf 1007667)) (lf 83568521052171)) (node (node (lf 2751766533) (lf 981884780365168694) (lf 2751766533) (lf 2751766533)) (node (lf 6375989319) (lf 1103503963624030216) (lf 6375989319) (lf 6375989319)) (node (lf 69826438225983) (lf 7453151215494289850380) (lf 69826438225983) (lf 69826438225983)) (lf 7114014727))) (node (node (node (lf 13221568645) (lf 864774695634141208) (lf 13221568645) (lf 13221568645)) (node (lf 1499191) (lf 119853881704506) (lf 1499191) (lf 1499191)) (node (lf 761933) (lf 138001058578458) (lf 761933) (lf 761933)) (node (lf 3359035) (lf 828753601236353050) (lf 3359035) (lf 3359035))) (node (node (lf 1140957193) (lf 94561892663336) (lf 1140957193) (lf 1140957193)) (node (lf 106115691421881) (lf 1117002666804412488) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007335) (lf 16845832272) (lf 15504007335) (lf 15504007335)) (lf 3211631)) (node (node (lf 761883) (lf 819749697295401004) (lf 761883) (lf 761883)) (node (lf 13490495625) (lf 9150612001129799385178) (lf 13490495625) (lf 13490495625)) (node (lf 2056371) (lf 74772159578120) (lf 2056371) (lf 2056371)) (lf 125353386082344)) (node (node (lf 10847144904496058220550) (lf 9150485880549023481910) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12396644407632368042000) (lf 138001058463756) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3350935) (lf 738667310071709708) (lf 3350935) (lf 3350935)) (lf 105560230330379))) (node (node (node (lf 1122313) (lf 819738702179123224) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925158) (lf 900825484228100160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321423) (lf 1130507971080994852) (lf 15101321423) (lf 15101321423)) (node (lf 3211591) (lf 7305766427282834440228) (lf 3211591) (lf 3211591))) (node (node (lf 14161191059) (lf 112155286781992) (lf 14161191059) (lf 14161191059)) (node (lf 13624729795) (lf 9150620998433449492552) (lf 13624729795) (lf 13624729795)) (node (lf 136354878750920) (lf 1103503967650562116) (lf 136354878750920) (lf 136354878750920)) (lf 3506553)) (node (node (lf 12819095707) (lf 900814490588217388) (lf 12819095707) (lf 12819095707)) (node (lf 8043708269824413548682) (lf 1144039658134257764) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712130743) (lf 828755799051681800) (lf 16712130743) (lf 16712130743)) (lf 1116987274916986924)) (node (node (lf 10994736873683535806474) (lf 981884781439172662) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1827027) (lf 1103466581033435156) (lf 1827027) (lf 1827027)) (node (lf 3211535) (lf 999880487445118996) (lf 3211535) (lf 3211535)) (lf 981896878281670732)))) (node (node (node (node (lf 1106053) (lf 119856096428122) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 105560230330426) (lf 103915460010125) (lf 103915460010125)) (node (lf 51133398278171) (lf 134700107415572) (lf 51133398278171) (lf 51133398278171)) (node (lf 3277089) (lf 999900282278887444) (lf 3277089) (lf 3277089))) (node (node (lf 1155085) (lf 900803495471939608) (lf 1155085) (lf 1155085)) (node (lf 11585104751532957843482) (lf 981890278997311552) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7181475939) (lf 1103492970520854566) (lf 7181475939) (lf 7181475939)) (node (lf 3359067) (lf 891820490707484740) (lf 3359067) (lf 3359067))) (node (node (lf 10256524826167014998022) (lf 112155823800360) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 918844288368394372) (lf 1117004865827848268) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61030076833871) (lf 5460866824533992112136) (lf 61030076833871) (lf 61030076833871)) (lf 9328607239)) (node (node (lf 11208532131) (lf 9150593961442522431532) (lf 11208532131) (lf 11208532131)) (node (lf 112713499443340) (lf 1130496974085505032) (lf 112713499443340) (lf 112713499443340)) (node (lf 1007725) (lf 909801896888844296) (lf 1007725) (lf 1007725)) (lf 109960223064122))) (node (node (node (lf 872488965) (lf 1117019160485757030) (lf 872488965) (lf 872488965)) (node (lf 450611) (lf 112157300195386) (lf 450611) (lf 450611)) (node (lf 9224362949183415074970) (lf 138001997414422) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3440941) (lf 891803990382395414) (lf 3440941) (lf 3440941))) (node (node (lf 1695889) (lf 8412724187497681911832) (lf 1695889) (lf 1695889)) (node (lf 140200686117039) (lf 918844280784126024) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789605) (lf 134701583564842) (lf 15369789605) (lf 15369789605)) (lf 3424613)) (node (node (lf 6107127827) (lf 123152416636968) (lf 6107127827) (lf 6107127827)) (node (lf 44535120453701) (lf 126450951569492) (lf 44535120453701) (lf 44535120453701)) (node (lf 13651140118577370775602) (lf 7305577260705321746440) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 1026904284635267083)) (node (node (lf 88255274378863047984037892) (lf 100062672142390) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14966972619) (lf 1103463281961631756) (lf 14966972619) (lf 14966972619)) (node (lf 140204511772894) (lf 693631310174011404) (lf 140204511772894) (lf 140204511772894)) (lf 136347495383051))) (node (node (node (lf 11074183301) (lf 1026904284635398168) (lf 11074183301) (lf 11074183301)) (node (lf 34638307581975) (lf 1035951066443415610) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160135155916) (lf 1130512368456482842) (lf 123160135155916) (lf 123160135155916)) (node (lf 3506491) (lf 101165405175834) (lf 3506491) (lf 3506491))) (node (node (lf 5435957257) (lf 981879282806915112) (lf 5435957257) (lf 5435957257)) (node (lf 106115624304824) (lf 981894677043822664) (lf 106115624304824) (lf 106115624304824)) (node (lf 127008828350631) (lf 16845832302) (lf 127008828350631) (lf 127008828350631)) (lf 3342703)) (node (node (lf 1279072873453092876) (lf 94563637608492) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 50032947060803) (lf 9371981937213971415130) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224480056518695862450) (lf 828747002958528520) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 7113867275)) (node (node (lf 1035923583015338118) (lf 8486421108292781178934) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107586627) (lf 1103490769752735756) (lf 6107586627) (lf 6107586627)) (node (lf 3383707) (lf 828755799320117260) (lf 3383707) (lf 3383707)) (lf 109960223162440))) (node (node (node (lf 79791760533807327459983364) (lf 918817891968040984) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1107989974220161190) (lf 8486403099391829803072) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 140202833862815) (lf 1103492970386636836) (lf 140202833862815) (lf 140202833862815)) (node (lf 3342663) (lf 891802891542118436) (lf 3342663) (lf 3342663))) (node (node (lf 1220629) (lf 125351036928040) (lf 1220629) (lf 1220629)) (node (lf 15235375299) (lf 981896874993287244) (lf 15235375299) (lf 15235375299)) (node (lf 59930565173291) (lf 134703462613062) (lf 59930565173291) (lf 59930565173291)) (lf 3375485)) (node (node (lf 253977) (lf 8412634126500250615852) (lf 253977) (lf 253977)) (node (lf 981897982089117834) (lf 9372063008604333998182) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023655) (lf 882806691161735176) (lf 2023655) (lf 2023655)) (lf 900819990092513334)) (node (node (lf 94569476931722) (lf 1008906379203444790) (lf 94569476931722) (lf 94569476931722)) (node (lf 2023623) (lf 1103473178103300116) (lf 2023623) (lf 2023623)) (node (lf 3326223) (lf 828747003763834900) (lf 3326223) (lf 3326223)) (lf 1117004865827602439)))) (node (node (node (node (lf 1597573) (lf 1026943869403299936) (lf 1597573) (lf 1597573)) (node (lf 1564847) (lf 109956800512058) (lf 1564847) (lf 1564847)) (node (lf 50033349713947) (lf 137999715434518) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227943) (lf 7453376399873705295892) (lf 3227943) (lf 3227943))) (node (node (lf 112711552835717) (lf 981868287690965016) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564735) (lf 8486511185782886891584) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 1103503965637296166) (lf 15369789635) (lf 15369789635)) (node (lf 3490139) (lf 909835988728627270) (lf 3490139) (lf 3490139))) (node (node (lf 1677910037) (lf 123151745450024) (lf 1677910037) (lf 1677910037)) (node (lf 1026932878649892996) (lf 1035947767908483156) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1648386740300103758) (lf 6272523563778688778248) (lf 1648386740300103758) (lf 1648386740300103758)) (lf 123154362793995)) (node (node (lf 15235080355) (lf 9150620983040286703660) (lf 15235080355) (lf 15235080355)) (node (lf 1695823) (lf 1130507969201946632) (lf 1695823) (lf 1695823)) (node (lf 2056381) (lf 5682263784414951669772) (lf 2056381) (lf 2056381)) (lf 9328820282))) (node (node (node (lf 2483134469) (lf 136347495776267) (lf 2483134469) (lf 2483134469)) (node (lf 12282388643) (lf 123151745450042) (lf 12282388643) (lf 12282388643)) (node (lf 6241869909) (lf 138003608223766) (lf 6241869909) (lf 6241869909)) (node (lf 3391797) (lf 108863999754262) (lf 3391797) (lf 3391797))) (node (node (lf 1302663) (lf 9371954879332323426328) (lf 1302663) (lf 1302663)) (node (lf 864796144030826654) (lf 918844282260521032) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 56631493189671) (lf 134702926594110) (lf 56631493189671) (lf 56631493189671)) (lf 3359079)) (node (node (lf 120407194820755) (lf 1144039658134208552) (lf 120407194820755) (lf 120407194820755)) (node (lf 1477224663142154308) (lf 139646433312852) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2007251) (lf 666607519023661064) (lf 2007251) (lf 2007251)) (lf 105562176487464)) (node (node (lf 125355869642914) (lf 8043645207327418089526) (lf 125355869642914) (lf 125355869642914)) (node (lf 53331750412365) (lf 1103466580496564236) (lf 53331750412365) (lf 53331750412365)) (node (lf 3187075) (lf 828747003226963980) (lf 3187075) (lf 3187075)) (lf 105558753935367))) (node (node (node (lf 1105927) (lf 8412490000317058220056) (lf 1105927) (lf 1105927)) (node (lf 11437512784544503578662) (lf 125351439925306) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364451359) (lf 137999044952090) (lf 69825364451359) (lf 69825364451359)) (node (lf 3350935) (lf 828753601907441700) (lf 3350935) (lf 3350935))) (node (node (lf 1187977) (lf 1116987273641295912) (lf 1187977) (lf 1187977)) (node (lf 5570601027) (lf 8486511190180933402696) (lf 5570601027) (lf 5570601027)) (node (lf 16711999717) (lf 138001460625470) (lf 16711999717) (lf 16711999717)) (lf 3424627)) (node (node (lf 516127) (lf 1116987273641410604) (lf 516127) (lf 516127)) (node (lf 99739700883462732043010058) (lf 1026943867457142880) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523817079) (lf 828752500516749320) (lf 8523817079) (lf 8523817079)) (lf 819749699509993516)) (node (node (lf 162730472685604) (lf 1008906378532257846) (lf 162730472685604) (lf 162730472685604)) (node (lf 1728659) (lf 134699570298892) (lf 1728659) (lf 1728659)) (node (lf 3260681) (lf 101164465651724) (lf 3260681) (lf 3260681)) (lf 1035937874518523976))) (node (node (node (lf 900799099506311300) (lf 1116976278525132824) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 136902151184537) (lf 8265060184905422045248) (lf 136902151184537) (lf 136902151184537)) (node (lf 140202699612367) (lf 1103503965503078436) (lf 140202699612367) (lf 140202699612367)) (node (lf 3457357) (lf 882806693175001126) (lf 3457357) (lf 3457357))) (node (node (lf 5704458261) (lf 105558753935400) (lf 5704458261) (lf 5704458261)) (node (lf 55530505150531) (lf 112157300260940) (lf 55530505150531) (lf 55530505150531)) (node (lf 61030076604459) (lf 138001997742150) (lf 61030076604459) (lf 61030076604459)) (lf 3473789)) (node (node (lf 532505) (lf 1008900880974118956) (lf 532505) (lf 532505)) (node (lf 59928820162635) (lf 1103463281693196296) (lf 59928820162635) (lf 59928820162635)) (node (lf 25233924214) (lf 999900281473581064) (lf 25233924214) (lf 25233924214)) (lf 981884783653765174)) (node (node (lf 59926403964941) (lf 9371972910223507357750) (lf 59926403964941) (lf 59926403964941)) (node (lf 1843401) (lf 134702523645972) (lf 1843401) (lf 1843401)) (node (lf 3277079) (lf 693635711844433940) (lf 3277079) (lf 3277079)) (lf 123154631229524))))))
set_option maxRecDepth 524288 in
private def p28841 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b72817d029142d40b66248c510a9e150c60d827704ae40a44db502b85a6313a814c59320520a841538ab2a053164c50382a31389409e80a8661859a19843275025854a26da811c239048d408666e83ad19c5407e04881f703ea00b40628f2ea03b024480dc595202d406604885950072301480bc0eb028d405611e82a70529404e11c8294a02308e4796500f989613fc62c4ed19da22e2a7f2c3af07563f927b7c0eb1edd3d0e05980b91e8540368068bb902962f02806c153029a2fc2804c5932011402e2c9827f04fa0b02804c2c904f20b127f1c2391fc5401e0ae815b183540160ae8c269f4b3e948005003822a03a40718bf0a00301942f98621015a146c0e84fff83de3ff60568f7f0c5518a637986289ff7048c60d4ff98b2a32d477a8cb29fef064426081d09feb1b8c30f4ff381d23e8a7f8cc2717fa2e5c7f7c12102293fb60a58bfc9fd71b8c2ee4fbd810a02240458c49191205bc7de4fe980c6045a7f3c595075a0ec47f2cc991dea32527d1c0631f453f8e1238f1105293f86383864e9fbf0bb41ce4fdd8b2a3f6e77a8cf89fb3091c790cf210b013f5e31f82469fab32642608cf48bcf1bd42f34fd38b2a312462c84c11dea315a763c5370b363b1c36d4f319e6216d278acf311e45175e2eb87051e293d8e25685371ec61aca7e8c6f50c553f3e0328fc29f9b17b437985e48b7f00dc2e68079039e176400985bf0cda0ca27d0c3ad076233d230dc6770b9f02b42e785f68b9b186c31185bf0b9a176433a8fa09f9717c405645c5815a17b42f885bf0b8a17643388fa19f4201e27e4c6e30ce13f1e032806719293f160c581f89f8706440e74fc189823efe170832c9f7b3cbc1118fbb805a07e27dccef519f53ede2fe81149f6b03a47d34fb380ea000c08a4fb19e9e313a7d7c04b00f53eb67d480ac9f4f3e9c0564fab8dc617f27d4c5fd0dc617c27d3c5f31f4b3bbc08a4fa3815a17c42e285fd02353e8600383289f3f02240458c4a9f3b1bcc2fc4f7580c63dd27cdc063007603540918f9980ea3e460568f479e8e17627bcc22500d609a40ea4f5b833607e266bc22b19ae17262c982d304d20b02115cf91190a3d6c1158ca50b9207745da80691ea701247a5c35300fd17267a58f91190a32940c680651eb6023c1158f790b26087c1078cbd011617247a982c9058a093c16981cd0c3e1b8c7bd85f101960e7c0564f539ef23d6c1078cbd011601942c981731a2a3d0405685f10b8a187c7a4824f1ea517266528f5b1f2232140c6822b0b2603545da80491f2e05bc6218c5f01d217247a9cf53058117260348065049e0734310807b0b9204742ff81149f2f087c2c9854f0a863e5616482c51f270b4c1394f919eb6084c7bc4f659eca186a7c7c16302293e3611282729f17065c03f81d709c2070a7c4c5bf0bf2045a7c3c6f30c353e16034807a9eb72fa47ad816f029a317a115cf790b2602cc05a822b05893e0e379866c9f03171433883269eff1bd42f74f799ef2335a7becf470c213d167a2814d011e2fa27bdc54f0a8601ac1398f3c9ef3164c10f82d3058a3dde05982329eeb03a47b9c0ad0be23dc62e285fd022d3dbe0b78f2e9edb014c0504f6b8bfe1b4c3104f69822a01d47b3c5f91ecb1bcc2ec4f638e0e1b6a0e2c09303893d8606c8d109dc702547714f5f8b9a188a7aecef507f93d6e2c98f531eb3087c1624f57809201ea7aac7090d8b1bec3624f5385a6335a7a8c623015a17342fa41c5844607d20dfc1bf003a07127a7c5951e9b02440a24f4b82ba310a7a4c19103993d1e37985ec9e8b052c0a68c1917d23d0e02880a09e8316541d783ab1e7f33fc77a8d089e7b164c05f80c105913cee2c980b3016a0b2279cc19703a9020603480809e6f152c29d804d009e12ea79ac01f006206f2799c5b31e631c142eb86f78dee166a797c5951d7702440a442c38abe3aea160c2c3018a0b02786c0c70589193621f8f0c8bab17543264f2d852a3c7678e864e9e233c443274f2b833a067c2ab45d387d21a4c2c185d30ddd3ca62af8f231e4f3c743824f258ac215fa791c55f1e293c16782864e9e431b9c78fc6fb0c7d174637485d10cca0b3278ec5d70dca160a78dc0f704913c662af85828cc3175c3304f178ace16d2324c7070c913c562c585b49e271c14788c7070c793b9e12486418b363b9c3204f0f846e0922786c3d307d13c2e11b81cb04bd1b7e36f85368d231bac3484f098b2615ac2dc4f078d1a1a5e38386969e0b1c1c3724f038a6e1a6c37586de894b12942ab4f018c163bfe37586409dfb08c411480ca894b00b401784a49df7159c152825e9df3006c01783169def01a406f807a9da70bbc7694ef5812a0ed417783769de70a6c2d34ef18ce63bbe36985fe9ddb01b41da8eeb866613342688556896712cc774c59b0d6e3b9e37586fc9dcb02545d88ee3876e0dda770c45507311a8e37986a29dbf11541ce4edd8b2629aa76dc0691db3037c03f4ed780d20d461a8807e9dab1bcc3404ed3812a0ed41b74ed1975210745d84ecf8b360b3437c86fb0cc53b36220858f06b2142c765c4211d93166c34b8ec78e0e1bda762c581095a3b0e37386b58df61ad2760c4550b4d10a62c7845d08520eb42d84ebf8b1e11041ac84269d7b10f42114ebb8b0216cc75cc6e51d6f1c1c382414381e6050a75ac5630b05) (q (ReplayFast.packedGroup 6 0x165430888b181c2051a308c0d50b2a22c42c988c900c2281c0488253049e04542fc86f30c22062422d814701d60aa460a50039e9e281a7d7c709107b1bec32845b5940e3ebc41e888b059a21f42c988c90b12198c33286670df61bac33486510dd21c3414a85290b6a40fc2c188c69f5f0494091901d17d93c6e37386fb0c7e404a503ca0717e23c6c034804b01be04a403d4f1b97163c6c8158fae9ff719c41944faf9e36281c129854f0a86164c60d827104f209ec09188c910fa3dc44634f6d80ae065c7adc22d03793c6e78d8ffb1eb517ae344865f0bd53c6e7b6806104a6093c2c9821f058a3c6c06a81591836048c03b85d90de617e408c4f6d940e2fc43aa859300e63d6c10f82c502e63174627812b207e0a2a7adca0717e2094c2a7854318a220f40958270907b164c41e4f1b806e00ec5e08edd988e3b6606e82130465281e80380f7189e094c1548279201a27dc62380dd011e04741278ed91dba087460d8f5b0466018c8018c4b1f3e07ec2ff818f140d3b7612982a9189e09e48164ed981ee313c12982a904f240344fb8c4701ba04741278269043e312460d823300ca063480181fb041e17fc6258f9f140f1b4c31781ee93ef023c06e82131ed9173e2e786889347161c145483d919221f4151888a8f17066c11081f889c31b9c78c42a981fa041c45342539dba13842c98253107a0aa41538faf17e10aa62cf8edd09c22fc441e9025205e0a7c16b878b025a306c1548b8a8f1720f42708edd201a03745f882530eaa3b643c58125171513862ca809109c205c40a244e18eaa20f41298edd134613842cf9025205e0a7c16b89f7182a047c154886f025a3c6a4fbc59513de164c50385af08b627dc2018c19023e3b624d1c59309c2281c7a781710f1330fc2d78c4289c3409481787890b260a9c81384e118463ce44d18c1e89c3409c7a782a701221e242ca859303962dd40a380b317da024400d84e102a62ef410980a089c3164c60f81dd03622e1c5b784e100fd409e8138f4ea08708740ea50418b0240ce2cd86e70df61be2813c0c504ae0a9c04887890b2a164c0a3802d03aa2fe47d7c107167d3d1e36c86269e6f13541fe49a3835608b44d14bf5815a3d1c03b478b8f123b6403d804d1e6e27f44f281b102022fd23c3c01b028d0aa6071859f107a4094817829f05ae094c2c98a0705521e2c3c387550b120484437811504fe17fc50286d30472157c2c1862f0dce1bec31f8651048e0a640d381ab03dd3b762ca8edd0122405a78dcbb10b26281c2d78bb49dbb20f4812902f1dba306c07b8c4f04fe3c6a3c4c59310860a9c3c44f1b84a6164c78d8a07140a3dc611c8f7104913c6e129883d0b2608f4153825b206a2de276ecc4f0b0e0a1a76cc59310de0a9c46447b1816602fc7d7425384a6306c12987b5107a40948178595028a051c059801b01d62fb40a98bbd045a0282129c9b7107a095c1298ed90f621ed42ca8145028e031401681d51f622fe276cd02704a73b6441e9025205e0a7c2cf825314d209fc16b4253907a26dc1298edd1e363dc632386690de23c6279cc21d1e713b664db887d107a095c3d88ed9189e0a1c0918b8b080a037c0414ed98f6a165480b8f7110fa1ec45fc8c03050e087409181d5170600742028ed89ee321f40808a42907b20f47b88c2f18a216543da8cc1206630140a28595149e3b740b88ce108b6047c52c840310f940ce2ca8a4f1dba03ac797817119c2116c52c812b08020a1a7b8c83d0f6a3dc4819902797e23ec60838a429ee33dbc6278f2d8b260b4c160483d9e5a409c41e8f7105a627127b8cf2d189e05bc7d84f2d998220f42c98a070b1208e414a864f0e0e1b9478c858714092d7e7b8862c969b13540ed46998df61a6241ecf2d0ace08f43aa858920820a5432786530cb21c1c37586690c7a192c386824704be06c40ee81cb169a20f45b685b520860a1c6608b9b1e763cdc03d4b4d8b123c5c5a684df0b2a2d4c22d840116c92d362ca8b4d08b610045af50418ace16242c086e70df6194480a4f2d847a16242c9904116f2158c79650338b2a40ca820c5930b0e3304627903982de087c16450278eaa16242c99039047a0a5432786590e0e19a431e86e50e1a410475a9045204e091c0d884e716dd409e2c49026a08b16242c98b791e2e410e2c98b790b2a2d6422d840316d141062c982cb05820a04660503f8b2a164c46488b108b6100445d50398b26281c81c8a050abe40f616686650dd61ba42c1503b8abe3c7281cc7550b1208e414a864f0e0e18f412381b109ce27f281bc6eb0dd1402e2fa80ac8eab23e42c989450b3e1d5414f82a3054e241c47482d704f609e44a1855f0472402c81acf210491402e07e88588eab402c3aa87590b2a306c819c16f028940462c183d3087e1b9c1f4868f8df61a3a805d0350eaa241c805903710b2404438486fb0ca240ca81bc11f189e3dbc60150118b2a24bc2c989450812250c791845b080624da805c8f92066193c8088707128618f48058859023e404e11c82488eab23e42cf8589185e40d448382d70eaa09fc4a190132023164c4a288f90b12193c38386e5206e23a42b390108eab1d5442c8123023e2e7c60280df1f5d40de13d8f19128540d647c85890cc31984809503391f21624809503186ee3372814c1f9195540961659029204a) (ReplayFast.packedGroup 6 0x22c406380b90b3a165463e8517035e324c62381f718be3f7c8074c93824603540ac81dd0bc1145e030812302b2184c2ff86d318fa035464985e101aa01840ee8517018a02e40c581f91e6f05345e545178be602240ac80ad0c4216542c981d11dba145c8008b5b027229aa76eccbd03ee3212649c0610246056430985ff0da618bc31085f30112035405980c5032202b40e8823303f607bc0f68f790a2e0a3c0b98ce298fb048c06a8159016603140308c7d0112184c2ff86d30be618843178c9303ba2dd41198ed903f6319c0c881ef015a074428b8c849927048c06a81590bc131f609180d502b2178445880c503ba3b72458c0c5017216540b88c7d1162324c65048b182e21c144588f5d1e823cda7aec5950a861534045808d1eba32d279bcf690246035479b8f6902b202e40308595028e03847d34f498be602b2458c7051e6e3da40b8815900c232ec06a808b1e9202b42f886e30bfa22c27a4c171018e02e42ca8fe51e9234127f2c3ad1a293cde79b8171049e31f46508705197604c40d780c7018a02fc05c859503aa00c41bb8d1509fe341279bcc7d018a02e42ca8f371927324c22e8c88992731f47d980d5026206bc0ac8061011602b42f886e30ce2324c7e2cc9909fe3292649cc7d1f66031c05c80610b2a3bd41bb8c9505b20bb4193833919253ece2ca8fe49e6f093c0b880c5017e150c2a68f3703b53dfe25e81d69efb12241e64f6998fa308c3828c27026206bc06380b90b2a310c27f8c391e930ddc017814698fb02e42ca8c7d2006405c5de45e180c217843538623039a003c0028f6898fb3df40b88159018a02e40308c7d01aa3dfc09185e10d4e188c7a481cd1f8a32ea2f0c0610bc218047d94f7f98fa3df40ac8061205a1b4c2f98621039a002c0568f4187663d0263ec131035e05bc0ee8f7f18fa40ac63750278b2a164c4f982a3135d31f603081dd01aa04c40d7815902e23df40b7854f0a86071c13b902718f940b67be85ff02b20184091811898fb16742c9903f0b3a164c6408c85207231f27bfc1dd01aa3df40b7854f0a86071c13b8f7f205a4114633822d203d41160b8859d0b2640fe0fb8cbb197a32e481cc4910b5e12244fd502f8da61972816cf7d026206bc0b8815900c2409e7bc86d30bfe22c60ac80b900c2165409188b09eff3df409881af02e205bc0ac80b900c2165463780d5024607dc6558f790da617fc458c8b102293df609881af02e205bc0ac8061204e095c7bf8ce103ba03540918c6f03ee32ac045902b0596338c66f83b3091202b47be8188a05707dc65580c7018a02e42ce85951db2338c27f8cdd1fbf0dcc7ef8376a04f400c5de80b90b2a405e80b8146a03b0b2c80dc1fb0465405e075815317d9400e0b88c3f1fae03540ac8061018a400c05685ed0de6176480e8bed0072049403a81dd13ee307a801c08b010e309c7f3cb7517793f5e2ca83ab075e30e477a8c369eff05bc03082572032035409180750bb21bcc2fc8f7e88bb11740fc4f7f82de048c0ac80611efe301407181169eff02e480d4f798322022c2f98621015a074428b8f411a293dbe2c990389dab00540568f7f0b813056353863083ef06640fb4bfd829a312233bc65f0ced2dd6047820f03e92a9e7f38ca491933f3405648438dea1e262f780ac8f0f02b43aac3cd1daa17b2382c0930f151ba606e82328d7f05344fb8bce83ef024c10581f68cc30b4c13b4651832e3de2327c14d179118fe0a68bbc8c4f3fac2f4461381d20452308c28f03d9160e2c985828b6b01ac79c458382de3d6222ec02d028d091604581ec835f091450381af04a61d54037854f0a8616d422e86110abe1e2413b81c70b06077e0ef86ec8bbb1bec7eb41458122165410e82330166051229dc0910b2a1e1a122c24508b9146e15182cc8997086c0fc445d835e094c2da8a0700de184413e82790b122ac453482a30cc109163aa81b10356069c12985b5140e01bc3088279035e0184048854f0a86157c78c845d0dca1ba411c82450e0e1bac50b8a5f0e0a199416680d5053e057c13b878b0a3640745fe445d8eaa094c503806f0b6a18440d78f190dd21bac35686650dca1c1c38286ed0db219e437386fb0ca218fc2af81b10356069c0d28279023a0184048824f0a7616542a7854b0a86162412480f701aa132c166829f02be0a8c13b8a4f0f66297c25d82fb069a28a428d845d015a17c437185fd0f16309c0718ff088bb11742d883a707620cfa28dc7b30b2a293c2c481ef0c561bd42f784dd015a298c22e851b0b61132e29d85950a9616243e78a97142e2a9c14c8295097607bc0af834d0c5629e437a85ef0c2602b40c4845d08860f0424643258c8e19a43788584835f1d541298a0700de16d4308859314d6153c2a1878904ee071c11c81af048e190c0efc6d90c4e077a0d7c5890eaa094c503806f0b6a18442c98a6b04f22acc13e8b790cc2057c06a854f0a861e2413b81c70472210c422811d00c202442ca81af034e06ac0d88b6f11921c1c32786bf053207bc316862b043a1b8c37a85dd0bde13742748077015a075c5ba839f00620c942b0833306ee3e8426548c98dca16123c4c16f043e4022308c54f0a8604bc7b782708b6b281c04885950b6a0494091901717d916d6503900302e205bc0ac85b50596164c46486110f1230ba308ca070122))) (q (q (ReplayFast.packedGroup 6 0x2fc05c85951eff0ddc7bf82ed19b104d609a8fd7055a17243c388b1203b1c147cf815900c202b42f886e30bfa411c6154fd797aa1e1c45882ad0e0a3e7c0ac806119c6052c0a680ad180a2f442f789f71e861bd463781fb0b8218ac7eb44678b5e119a5eac2ad11621c147cf878702b201840568bd518131e1c15688b1018e031405f80b90b2a40b41bb8f7f05da314a5eac8b1055a1c147cf878702b2018405685ef0dea18ac30280b3018a02fc05c8c1f17aa40347f6828f203a04f400780e503da30240fd805501412f5660f88b1055a1c147cf878702b2018405685ef0dea18ac30280b301724114147813d029a00440078bd503da07ec050903906762f82822c8b1055a1c147cf878702b2018405685ed0de61a042ec80b3017232e419d814d179627dc02880a318ce0de401d83c7030201da60fc2ad0e0a22c47cf878717db056403080ad0bde1bd431581390be21b8c822814d026e17f460f814b208e2fb260fc8b1055a1c147cf8159208e309c5de8c1f1e862a9e0c78aa6a08f0184091811697ab0ab4382878711623e7c0ac80b3018a02fc02c8051179640745ea5045855a22c406280bf032e27dc0eb900d00ae40fe26e81c2a07322c415687051f3e1e1c0ac8061015a17cc369865d0be21b8c33880b3018a02fc19484bd2063076c119824f05960aaa80ec061015a17cc369865d0be21b8c33885ef0dea18ac19c82db065212f40eb81db0316093c0f6901d055540b61568705116240ae0d79029a01e317a813c4ff06c9409622c90178642400e2a190018a9a0ff27bfc5f10dc619c416c803100c20ce47bf83288f0f0ec41d18d108bef17dc056419589121e1a0c9c1950326144c7634ffb851e0044009813d06ba07ca2e2c0610b893f9e30d832a9fbf3bd46824fd7855a1c1465588b11f3e031c05c80610b2a00ec0c7801503de0b6427f90309f6f1b8c7db4fb98246184a7d0cfa119fe0ea46844fb38bda02b27bcc28f14913d467dc8d0491fb17647bc44fd829a2f4220dc18514b9104e2ca85890b2616bc1478a53056229ac20e841b082613f42798c9904b20944763451789fe293a156c2ad0a2e22c40ac80c50172018460d8c23187e02247da8fd711fa309c0fc80310332307c0ee8c431ea230cc0678fe69ea3031c05f84bd098230dc1a3833298673d440e748fd8a2e310c28b8c23055a30fc7eb8fb51162306c044815900c216542c4859311fa30e420e84ff16b6293c2d5829101aa02b42f786f50c5619ec0f7836306ca144c17382e9029e3b1a47ec8b1183602240ac80c7017201842ca8ef506ee30dc16c82ed098230cc19c83290ce21b8c2f880d501590ab628b88b10a9e150c2c9817304ee30bc60d8c23055a077460f81f7184e0a3c62188fd039626ec28a89b691fb145c61182ad1162306c0b98c2f03ba307c0fb8c27051e3ed404480d502b201842c98fbd11fa3ecc5334fbd988616542a5854303e6298c31584db0dea3bd42f78c39075a02b27d9c51718460ab462188b11836077460f81f7184e022406a8159018e02e4030859509fe146461c80ad1dea0ddc2f88c3d186e0b64371833b1ff523f62ca854b0a86310c26d84ff1dea30e2156c517184605cc617854f0a8609dc1569025137e310c7da88b11836022406a815900c223f431186a70bea02b41ad83a707623f7461c48fd8b26073415082a511f90ab628b8c231f6a22c460d808902e630bc06a815900c2165415681cf1886130461b8ef518720eb405685ef0dea18ac7d98c27051e13fc0f94fb5818a02e40c5819103f2309a156c51701aa22c460d8089184605cc617815900c2188c35385f5015a187c371865b0c5a3ecc6138191051e0ab40f9851918853ece4588c1b018a2dd431f4f89845a07127bcc333066a01e263ec5870509318e37d86dd0a6d2ff631186a70c02046a5afc191051e2a9e0fd81ec937f16542c9902705420a9452946bf8b2a164c4df8a9b054e284228bcaa70a2e1afc1278f2d19191afe553851702e632847d98fbd1162312409180d502b201847da45f98256042228bc517049e048c06a88b102b201847968c4f01d217e46358f79179d17e645886bf189d145e45885f9189e0b4c28b45f982b2048c06a80610c2617e40a686f30a2e17645e782d316bd2f3e03081dd007601d25afcbcf13ee31aa553c12301aa22c40ac806116be2a9c62886130bf205343798f5d17a2176403b89f7007631ba553c15916be2ff4553812301aa031405c80610bc2077463181f518fa184c2fe814d0dc6196c155828f179627dc6334c7d9162031405c81f51f3e056403081af1896064462d8c5f074e13fc0568fd30be23fd40e84c6397fa2d7c116851697fb2d7c4588aa70246056406280611892323c3098bfd0bfa2f24371865b16ea32245fcc28f05552d7e458812302b203140308f891892323c04480e917fa2f240a58bf91e8607ec5ba8c89051e27dc631818f16be07b25fec8b117f92a9e2c982cb154e093c1608c7d1f13095c7ae8f89006e00ec5e889f718dd3e264588c5101d2048c06a815900c201dc7bccf890bb13da606280b9031606448144f5d916205d466f833b19270fcc66d4c7d8596164c553824f0582048c64782a1054a323444088b11892052c0958bf8954f0b2c09180d51162056403085171892022430985ff0da617cc55380ac8a2f) (ReplayFast.packedGroup 6 0x18405685ef0dea1814315867b1d9641940c9906787e633d2832cecb02ea418e1f98cfe882705940448412a0af0ee467f4ecb8f1602240b28061015a17c437186710bde1bd433d862b0c0a0a3c0ba84590b12415c0c990611d960c9a830c33b1a053b2e315808900260b8c0f9844309e63b2a0c9c28f02ca02242c48593083e10647fd84ff0325415e684878b0112059403080ad0be21b8c33885ef0dea18ac3028ffb1a224136030904c8f1705940ba80890b2a1e2c04a83b706ee00c482b84cb06aa3fe41d18cb8a0af16541db809506ee00c42658595076e02541bb82d906aa01847fc861b20ad1e2e0ba878b07e63e823c5c16502ea022403080ad0be21b8c338878b0e0a32d482e905f87e632ca82ec70505c2415e0308cb9209b0cec193478b8f1605945e285f4a0930fcc64a4bc58126022403080ad02ea086c0fb8b7503ea07e40fd818b178a0fcc67a85ef0dea17042f686f30bca02240308c7517b200ec82b4bc58112018405685ef0dea17045e2803b209232641708136a093018426081dd18652f162f786f50b8202240308c79178a0b8401b81368beb02240b285f49f8301847e0478b853e153c2a18cbd1a12024c3c58ca520920d6c13b8c4304ae04e44db5049997a024c3c58ca502ca02242098c4297c317c4371861f197a024c3c58ca500c23b740ee818d039a095c62145f59912309c209c0e904ae3e8a0bac413209205d41588fdd19c10ac682e808902ca0a3c2ca8ef520be345467d83b100c202b42f686f30be21b8c33885f500d617cc369865d0bde1bd43158681043a34345f0902d097a075c0ed818b049e07cc28a82b097c302542ca82d9209917d668a8cfb0762018465084c1065505d62098d150b2a412477a8cfb0762022465d8be10bea33840b2817497c3104c65d821b17c1417e2ca8ef520be33ea0bac5951dea33ec04a821b02ea417e19d8d0ca093104c824905d81ae343282dc4c114c52dd610d8b74a093104c682904919c2104c7eec1350b26087c7ee82c48beb022409a80610b26024c3c58223194207e4164818b0332093c64081dd039a188c35385f520b3056c0565049882634541d6808900c2059405685ef0dea1814315867b20b21c148248cbaa0b3104c68a83ad0112059403080ad0bde1bd43158ca120b232ec27f828f032207ca82cc4131a2a0eb4044816500c202b404985ef0dea17042f686f30bca104c044806104362dd40fa81f917ca07ec0c5803720af3f5c1ab8136a0ab02b42f686f30d0217c43718671012a165419d83c906f20c9c16c8374998f336c16282d3198d414e09a85932003323c80082c4a0a3093c164504f85da03741ce500185a63232671ccd719c5104e2a1859508263bd4800504d86ea0de41e44be1819e035c65c8b7517c13f5e01b809c969b02b42fa88fd8d4e1b542904413883a3d040b3808900c2340c06b88fd015a17cc369865d043632d4209821f19b9104e10e841d0826342247ec41d1a06035c6848f4102ce022409a80610b262d3447e8cb5015a17c437185fd208a3374164824f1fad4116684828f0b5e340c2ce85930922122452e48fd80c2024c3c581f91932008c018818b033231e405681dd007617b461986f3097a23f47ea4b4d883a340c06b8f4102ce022409a80610b26030c1dd8321208a32d405685f30da619745a68bd520970b141698cca969b10746848167051e16bc158824f169a104e0b38412a08b02f420e8f4102ce022409a80610b261e2c0fc8c990316066463c80ad03ba17c4371861f039a093c1648f4304ae337280ec3a100c20b8480e502d80c2407619d83289fbb0b4c6694fd79f723d0a09bc137002905d6030878b03f232840cc817519013dee379868107913d7677e82d31ef53cfe030833b065522c6008832682eb02b40ee803b0be23fac03c413581aa22c42ca813502ea315c77a902c97db310c67180e9055b0a3c09e417582ea05cc5f681350b2a164c79f82ad1e8a3bd4810828f14a6293c28c90449e8b33fc553cfa1074e3f72156cf3f055a04d40ba817317da22c43828f9f02b202cc0308595015a17b42f786f30dea1764302862b0cf63d145538ef51fae03a409e828f19ba3d740919027000e01da7ebcc2f18723fec8134aa799b60a3c5534f3f855a04d43828fd71e7d307e2e48ca882eb0ab409a8c1f116205d42e48cd711620ab43828f9f02b2018405685ef0dea19ec5f685952096413477a901d002203a48138c38a03b22c480e82aca09b04d4663504b855a1c146544f4599c63d1414781fb027a003c0f6504988860a3c2c4859309fe107c7fd819394d607c40f983610b5a064a7a1cc3f083a30e25f6cbed055a1c1409a8fd7026e04e44588f9f02b2052c0a69045074e0eb47ee8c3918222f744fb8f4318f207ec0c781ed0c5a1b8c2fe9046a08b302481cc3a11a213f9637185c29faf3fe41d68cbc97db22c415687051f3e2fb2553c14b029a30345ec89f71e862a9c63a4f3f91620ab43828f9f02b2018405685f10dc617f409a80c5017e32cc61381230c26093c5a64c1f8b2a3d0467d8fe51fbd30262ca8f3e97ab165466d8ce11dea107466e413591620ab43828f9f02b201843c38135181202b209acbd5055a1c142ca8135183e293c80b81731956338c7eb84ff19b93f5e45882ad0e0a3e7c3c3815900c22f5405680c7018a)) (q (ReplayFast.packedGroup 6 0x325451d8c98826f02240b28061015a17bc37a867b0c5617b437985e5076e0ee406480bd026604dc19d905719ea2d7c1b1835f09fe001c67341378112059403080ad0bde1bd433d862b0c0a17b437985d907720edc099813719ea2d7c63a835e826f02240b28061015a17c437186710bde1bd43028133026e0a3c458813c826f02240b28061015a17c4371867117c217d426081f70b8a40740ee8c78822f04cc04480610b2a04dc5e88be5161233846478cdb02ce01b477a8cdd19c602b42f685ef0be21bcc37a86e30bb219ec2fe900505b200440098cd9066a0ccc25e8c33185e01cc08b4be58b2a0e941d08f50961305945e881370266022409a8061015a17cc36986a5103a2c246508ca508c716bc24484629613165477a808902ca018405685ef0dea19ec099859317ca3e54584828f14a640040b28089026617bc37a860517d92c262f986d30d4a17bc37a867b02ca04cc0448b0917c13e56044816500c202b42f986d30d4a17bc37a86050266004409e828f08263fec5f04be58b2a3bd42f786f50cf604cc04485931f2a2f941478a531ef24006813900097cb165477a806d0bde1bd433d8133011204d42c98be117ca16bc56d904b1ff20d7c1a0837b195d3e562f686f30d02176403080071f2a01da40ec5950b2633ec67f85af14a620741478cb32097086c04981f51fcf08bc0654bd1826e04cc04480610b2a16242c980bd01920e7c7f38ce119b6059c77a8cdd19c602b42f685ef0de61bd42f286050c5619ec80280070022004c17382e9027a2f44655829109fe2d6c0f783630b56144c1be8ec697a32dd40fa8bd103f60e0404e5005a04e0d7c655838116ea2f4266cc5951dea3374030859d05b2001c16e807919b2077463783430972016c4fb8399063140062d78d04961316742ca859317ca16bc23183c306be2c247fc8b7507312f966828cbb06be2dd41c08be49fcf04dc0308133073e02240b280ad19e617cc36986a51fce05941cf84131ff7119c61f4cf38bde1bd4315860502ca02246048be11ff633ca7f3c165073e32842338ca499e717bc37a867b073e02dc05e8133011230241af837906f60e046798be900aa028a7cac1810799339e6598b7503ea2f640fd809c96bf02dc05e808906f20dec1c08ce717b22dd402a8cb316be029263ac165011201840038ffb00f232cc0ee81f718e904de044806107460cec09b8fe719c2059c7ca4fe7826e0cec1d1808900c205947cac0ad0be21b8c338836c979332245ba8bc89ef3167424881330b2a34545f08c1f89123de21b6c321064e0cac16c82e11f823f54684413786760e8c0448061026e3384647816719c613047f3417597a22dd4655413787460c84044806102ca0eec05685f10dc619c42f686f30d02176405e833b074601842ca832705b2001c1ba807706f206041e3413381aa04dc099817507e633e209bc13702ea164c09a8133183e338c1d38089043a0db4164824f02b633b61f98ff3186d307e09a8f9706d928de10f8f9486db04cc0ba8137192504ce190859502ea164c09a8a37090a04dc044806102661e2c1b68ce31f42307c0ad80ad1a0613fc170821d00d601842f785f10dea1b8c33d867106c20c9c1968379066a0ce425e81d7003a00c418b8cec983f1c1465c436d8266087409a859502ea164c51b84850f1604dc04483a3183e3374164824f02b63fcc61c4133826e28dc67183b101120db40308cc70ce21b8c2f881330159331e1d8832100c2331c16c82e11f823f54830832a9f8316547c0c09506ed331e1d88061065a130464e436d826e28dc67183b10b2a05d42c98135090a121c04480610676307c82c83b1064216542f685f10de61b8c3408671078e0c9c195837905b20db47ea4c1f867604dc51b8ce3076216540ba8593026a1214243806105c20c9c5e2c66d0de61a041e64a37826a164c064813702ea0ee466381350b26032409b8a3719be0b141698cce94770cec0308bc4946f04dc0ba83b7147628dc66e85c9199528de09c8a3b026e338c51b833b073e0324061808900c20b8427f8c1f03ae062c0f98f810c59307e19d84e514512f161708326947704dc0ba8a37076e032409a859314762f148258cdc978b05d42a183b90a96136c09b8ce3019204d42c984ff14c613048004a3b826e05d46718a37076e0e7c0648089026a01842c9813b015a17c437186710c3e414c0c884c1203a07448288cdc946f04dc51b8705183e32aa51bc13702ea338c1db83b9073e032405e8089026a01842a5854309b604e451b8a3514762dd46448fc1200a186a51dc15b178928d62ce809707020e6451a4a378b2632d466e81f5045a0b1251ac593146e28ec28a8a34978b04dc0ba8ce3076e0e7c5e28bca826f035409b506584ae413627f89b69d970ee467c4aa780d608740654787997a2dd45f441938c0a18ac33d8192826f3b2c09b87870b2a3bd41aa8aa718111e1e3c381378b2a05d42c981351d960edc242809506ee0bb416c81650112018405685f10dc619c4826813720921e2e04a859506ee0bb40128373043a032c06e8ede826f3b2c04a859502ea0edc1bb82ed1dea0b643c5808902ca018405685f10dc619c48268ce7007a17bc37a85c1032204da826c061209a0c9c19c8cec9d9705d4765906520ce3b2c81cc3ad207141961908fa09d971e2c0b281750112) (ReplayFast.packedGroup 6 0xeea2fec5bf0b92119c2fe45c9819202f408b81af20ae0fcc1db85c909fe33d22fec0d7073e032405e813500c2165435f8149005a038407581f90b560d5477a8ff9192a30dc606808b04ae04847d345ab873e045c0d780610b56022c05685f10dc617f441d84ff193230e43aa8c10907701846218c190eaa32922d5c39f019202f4030806f0b563224613808d04ae02b47d48ff08d7f035c1cf80c9017a045c0d780610b2a315c62f8ef5201e31640fb8b7503ea02346238bc103f602b401d83811f9a02722dfc0c9018602f408b81af026a16542df8149005a03ac0fc86bf03ae12f480b83b710760cec06b839f019202f4030837d0b5630e4608808b007204845fa46bf819202f42ca8135029200b40fc80eb01c2045c0d7854f0a8609dc80b83b70d7e20ee0b48c4318721e2e27f8c268d7f035c1cf8117035e018435f861b011602b42f886e30bfa3f1403084c1188630643aac2571fdd1afe19085430a96136c06b839f019202f4030859306fa342464c85ab187230440c8808b04ae04847d28a028c3732f42608c888b7f035c1cf8117035e018462f85bf0e0a3e7c80783b708ce41522dfc11718be0cec06b839f035e312426085bf201e0edc30d45bf822e01840fb8b75188e2f040ee85be8c37045c62f8c4909820c842a1854b09b6035c1cf80610b26119c62e85af1076181605685f10dc619c479f45f5822e04d406b8f4f18b517b67c185d88a2f045c09a859518a232ac04885168b93045c09a859518ae145c65945ab822e04d42ca8c59196a145e7dd814888cf05a40b68c3e88c702b47bd85ec86fb0184046861b2039045e06a8116855b323c67185950a96150c26d8cdb09822d4a09ec9bf0d7d04ce02c810e822f04d408b8705027a0e7c458837d1e8204cc67183ad055904ce7a0813316be118a1bec8b1073e0ea41d782ad8b2a164c6868d030f16121209ec15b027a045c10e8089026a01842c982ad0592093c05685f10dc617f40308fb918790ab6156813d022e1c14099837d19be145c65c82b11a210df67658cb91a22337c23182b18b2a164c14785af14a50ab608b821d011204d42c982ad0592093c7f9813d18790ab609e81170e0a04cc044813500c216542c98467015a17bc37a867b19be0df415682b1090a1e2c5f0906106fe3442233c13d0112018423380ad19be17bc37a867b027a045c382813301122f9415883b71a220dfc6814467827a337c1bec08900c202b409e81330b2a164c5e8828f14a616bc688413d82b6045c10e8089026a164c1be82c9049e119c09e8ced011201847d685aa827b0df408b81350b260874162813d026616742ca8459092217d2233c37d026a164c09e808900c2165419d90251fba121405684870ea90df609e811708ce0df428b8c9319c1145e3828133026a16542c98463090a418c3c5905f051e293c27f906688c7165467d8cbb1a2a3bd414785171a090df60448061022e119c05685ef0dea19ec38281330b2a16242c984631956338c66d8ef506fa3372233c13d022e1c140998089026a01842ca85930676119c05685ef0dea19ec1568cab19c633841bf84850f163372156c5f10dc619c42f786f50cf6181408b87050266022409a80610b2a164c15884850f160c9c5f0801105590ac609980891a2a32ec158837f1a09119e09e8117043a1c140358133011201842ca80ad0bde1bd433d84631956338c1bf8cdd012a3dfa231c5f30da61a9422c813308c63de209ec117043a04d42c9813d059217240ad824f08cd16ae0308a3688cf022403080ad0be21b8c2fe8fb918550dfe1709026827b04f41bf8165178a0ee466d437f827a045c3828133011201842ca85890b2602b42f786f50cf6119c6558cdb19c63bd41dc8cdd19c20df627f9005149e2d6c1b182e705d20a442d5837d06fe3b1a233c1170e0a022403080ad0be61b4c352813d026616542c98cf308ce30241478a4f14a613fc28a8a4d09aa33ec1db8cf4981332ec1dc8cb2827b04f45f6c16502c630ba09ec1330112018405690250bde1bd433d813d19c2338c1db8cdd05c2401209ec1170112018405685f30da619742f886e30ce217bc37a862b0c0a409405b821d00d604cc5f2828f027a0044007902d03da12f40fd903097cb1c1465d83b717c317c437186710e0a417465a4bd18be61b4c352813308ce2f825e2c16502ce338251bcfb9187d045e09a854f0a86164c51b8116903b13fc65445f58912204c7ae41378b3a16542c98491194212245a58b470a2a2d1208bc11719be045c0998135026e17d440e8b5f87e63d1240ec3b11a2117d61cf85951e8234541d883ad1fbe207209bc165022e022403081370bea02b42f886e30ce234446639049022e104c61e45f5826616542a585430b2602f406483b9076e34447658c9d1a06136c2608b53149a2d5c27f82a30bea2a541b6c22d03e904de0b2808900c2045c05685f30da61a946888d0d02ca04cc2334117916204dc6478117026a16542c98b5f090a121c649833b178a0db25afc13301120ee41db8cdb19c6337426082e1203a40143378b098dea19ea09bc13711630e8c1d383a1181104de08b813707e622c251dc0930436032a458c08902ca018405685f10dc619c41b68c95082630da2e2c09506e50db6030833b06d904de0b28117011201841dc83b7015a17c43718671026e)))) (q (q (q (ReplayFast.packedGroup 6 0x23403283d518be07dc5ba81f5075a311c5e081fb007e0794068834483cb0e0462d4175813207940ba8117173e02cc05f837309f907960ba8099018a02e408b854f0a8607945d48c9904ee30e412b82ad06da32d2156cc9900ca342404481590b260a3c0c889bb136e146428a81d10c461a9c128900a83cb05d404c80c5017207945ba81f90a2e0ab20f2c0990a9e150c13b8175083e02cc05f81e506e7012423342b1822e2ed47688bb105622e5c5ba828c86db145c0fc430b883a0ac4185435d8b5e12245a541e58b3a0e6479b828f03ca18fc12b864e855b045c146c14d16f907962ca89b7135e0d644d54175811202647e38fa103ca33746478ce319b63da417084c1185e03a414684ff195605d40fb8c6f007e0d72146c543191e338c66d84c10a96136c15641e58a8602642a584db018a02e42a7859303ca32646848fd504ee30e412b89b514060a3c1518cb506da270a0f2c0990a86152c26d8fa11f8e02240ac85950a9e09dc0f2809716ea0eec14683771792327414784ff01b20dcc527437784ae0ddc1478c26851b0a34147904c883f045c5cb828f083d0eee7d08089194a310c688825701d20d4606c8fa283cb150c2a584db0b3a0e640f2864f0b3a0e6427d84f1077507966528c431a222fa40f2825707020a3c4d541e5829a1e1a04cc1170132024c10d81f903ca2e2c28b809903ca317c6248c5918a22dd42ce854f0a96150c26d8c57098209dc60d825707320eea0f2c0990126086c0fc811706a22e7c28b809903ca0d440ba81f718de00fc64780652042338c66e80890126086c0fc818b19b60b842608c2f01d20d7600a85c10dea19bc7df435181120264049821b03ea07ec5ba81f702ca0d741a8451781be008c00e8467869601fa1a8c11706a22ea21aec0990126086c0fc802306ba007406f80cb065e01fa1a8c117176a0eb45c9806506a10d7604c8b750a9e150c7d0827706ba326461c8d0317ba034c209435d8b3a2dd41cc8093043607d40fd81f90a86152c26d8fc7031607941ae846709f605345e444fb8b3a0e642c98257187a2ef461b8381146a13041538b1488cf2dd40f28593077613c45e4846719390eee2ca83bb13d913c62c984c119f22f64233c38113b214544ee43bb94020d644eb435d8112310c68887871dba33fc07482e1007e0e04069809d002a3f942f44351822e2eb45c78b7d007e0e0406983459192027204cc09917da0f5204ccf9f07aa0d141a8809919ba338c27f83f303db0c845ea84668133153c2a182770b260a3c04c8c9918723424032819101d2095c4dd89b70a2a2ff40e84099851e153c2a182770b2a107c06f809903da293c0d784ff04ae32920f6c28f083e037c04c83f3083a3d0c12b8ca081330a3c2ca87710eea26bc4db835b035e13fc1ae80e9194a0644209811b0bfe1b4c2e3862f002a07b401a809903f602845f44351868a0f542a1854b09b60d441dd8cdc86a3150c2a584db068a0f542a78277051e0d4464c8c391a123f5412b89b486a30d141ea828f0a9e150c13b8f9f2006107c1a880df00d216542c9848508060ffc041437784ae30dc62181af20b50d46147859506a2293c4d784ff09e232921a8c28f083e3e847e3835109e232941bb8c9c89e33f1c0c88257186e30f462181af098203647de4351816e030c2ce89b706b226ac1cc839500920d4220fc11717262e1c8328bb4868b0f542a7854304ee32ac65a8c89184e32f412b83ad051a104c08b8b9701be01a42ce8cb901a62f2c0248419072a0d1403f44198092023c06f80a2851b32f42ca854b0a8616242c98cb309b6186c4da89ed14062804146841f083216b427d84f11d8d119e670859d0b2a124466f8489168d0c2e68a859d09220c2c68843d5a052281a1ddcc8f19b6338c26084ff055b0ab409c8a6286ef03641b9c84303250c2e2ca8c1e86131224524425181b2340a0a4c11701b22eb209ac41d19a5045e09a8f4f0292094409a8593044a0b241348117189d09662c18f931edd09460a481351f2d06be3c58c428293045c0d7813500c216541288c51185e338c0488149203200bc0758c050242096404584ff19ba3bd41bb8cdb073e0edc2fa8cdf19c20cec0b58bf484b3094428b821b1955094609a859d0b2a0eec12887051e9e119c04a837306ee413c55342518776045c09a859504a2096404a8ef506ee315c017814884b309441dd81351e9e045c09a8c5708ce01b482542518776045c09a80610b2a16ac1aa809506e60ddc1bc8031005e0b641768f2f18a6317c6248fd3007a0ce41d8832d0cda19bc33a86f30dea1a9c33585c10c460c2c18484cb022e06bc284849700c216247cf8c4b03223f0c7fb801503ba096412883d51ec516ae09a8f4f06423e8408b806118be312462c846709820b840fb832d188e19d40c681dd0d4e188c0e74467822e40aa1ddc3bb0b7e119c2d580c30e0a17242ca80bd026a052401680e1073e410c12785f5187a32e40458fa28b93045c62d45ab822e0eec2df8467019202f409a8595202e316c0a4802d01c203ac0fc8fdb0bea16aa2dfc0c9017a045c0d781350b2a34441db8c5b1a06052427f802d03f232e21ddc39f0192030c05e813500c2165406b85bf0b92119c2fe87050d7e052401680e101d6075c1dd83551dea3fe461b8c0d0116048405690430be2093c7db43bb89aa) (ReplayFast.packedGroup 6 0x18ea2e1c6690c1d170635886ae8b7f1ac434f45bd8d621a4a2ddc6b10c1916e636c86c88b6f1b6436045ad8db219fa2d5c6d90cf1166e36c86b888731c1c21c45898e0e1b0a2c1c65f0dad153632f86a88a77197c34445378d4e1b521ecc6d307b11466369861688671bd421945178dea186227ec7030b3513ee380859a89e31be42cd44cb8dfe166a25dc6fd0b351176370853688731b6c29b43d98d160f6200ac5cb002910de2e38014886b170c00a44338b820052218c5bd0029107e07480631f1d0f5606d80491f090eee035904286df02541b740a5811e02920eac06b03a90dc604a837086eb02541ba41d980d607620ebc06b03ad076e03581da83f3024c0fc41f5812607d21bbc5930b710dce2c985b686db164c2dd43658b2a10ca1aec59508690d2e2ca843686671654218430d80da0cca03ec06900f9020e03480828147023c05140a1811e0282053c08f014d0c2e2ad84ba80ff01a403f41438122050a0a0c0910281051e04881468613165421c407b86aa01ea174c04d1db50b9e08b8bb48563045c5d8428f822e2eb2146c1171751096608b8ba484a7045c5cb4251822e2e4a115c117171d07ce08b8b8683db045c5c141af822e2df20d1c11717150516103813d8c8604de36c8638826b059403282570c25049e34083ca815b12141ed843680f702642a7854304b202642c9807b05823e2403d8135024e02b404c8f2d043e164c164859513de07dc02481731e7a3cec4978cd7027a2d4c0e58137193904f62a5854308ce136a056c135140e026410f859300f602b2093c1350132087c2c9807b0592049c09e4135813201ec796881d19ad049e80681290f6102b616481731e5a04d203dc54f0a8609cc04c821f0b260b4c16280b9017e02cc03d8099043e164c16982c5016602fc05c859d0a9e152c2a680ad028a01247ab8ed900fe049c0d180f50066028c1868394828b026410f859305a60b140598251046502b612780ad0132087c2c982d3058a05cc059900703da023408b8b9317622e5c1d58191046607ec0f781f30c5504f608b828d140d02b604c821f0b260b4c16280b3017e02e4056807b96ea132c00e813d035e01ea09ec117051a2e2a056c099043e164c16982c50166401c09e8233015a05cc05f814509fe08aa128c59f0432013477b81af824e40320a2c08d189632ec1d581451eae049c7f641458b3e08645e5804d1dee034408e8f74827b045c14740ad8132087c2c982d3058a05cc05981ed011a0a7c2ca85891846306c7da8c3f1e860eac11981fb015a309c0d78a9703de2d6c527862d0c620a4416686e30d4e198c30f867d0df607441b286dd0aca0b9c1748536815b306c5ba863e8153038c08f8114813302a404c80ad1982045c5cf853b00d6037c12840ad81521c1403580990262167c2a78543015a0b5c138814504a63ce482182190562007401680dd00fe3cbc19a815902e20d24665813104a604f4046835b0612018c6678cd301b20652184cc3d187e30dc06c8f7d00ce173a056c0a900d6026409880ad04a6410c00e802d1e5e02cc12882b181521c1408b8ba9051f2e5c27f8bb4815b02a405680df013214ec0358251825a01ea056c0a90132045c5d48bb5022e1c145cb84ff075a2e1c031815f011a08745d68149015a17bc37a862b0cf609440a281fb03de004c0c78361171e0e0476c8b7c84a317cc369865d022e057c12782cb055e16bc5d881711e9d07de08b8b9a815302640548cdd012216540fb81310a9e150c13b8253195613fc67141f784361172054c0990a9e150c13b80a900d2037c29d8f4a83e313b414141ed80c6019461140a98262094c04881170b2a164c5c98ba9170e0194046815f04ae2ed41d684ff172e407c0fb8b75043607e40fd8b8f16fa00b4068803f068a3cbc1ac817113e616bc5d8409981321c1405483d48327065c0e140a98152026408b8b9f01be01ac7a984fc815302a40f881171752037c04c8d090e0a32d40b2821d1f3e340c12883a7015a064c0f641f180c630e20f6c0df043a17bc2f986f50da618ac32e86110616406a0c9c705196a045c5d4806b0316063c0eb8c79009a05d2054c0990e0a3e7c15881ed03e20a3c05480df043a01ac2ca8f6109fe293c0c986f50d9e147425e81d7003a3d2a0f8c70501b232e20f6c0990e0a3e7c0f682b101be05940358309051e07c41ae83b908ce0d2c26a801f06650d767d080ad00ce1ebc27f8cfe83e30a3c06f821d00d617bc2f986f50da618ac32e830b046607ec0f886110316063c0eb8175009a13fc642430b851e037c0b2821d00d60b2c1168bf92062093c0ba801d20850c26382821d00d632f465c83ad061232cc28b84d503ad0c2606f806705c202b42f886e30ce20c9c382806b066a0cdc03f804f195d0ac60b28705022e16545da8b97075a13fc1478a4f0f5e064c0f9c6f50bde052405641ed81321c140f98cdd1956338c27f81ed202e336a156c0ad0be61b4c352846083e7026438281f31a0a411465a41f3978a026410e87051f3e0ac406f870500d607cc0268f8a83e70ab406c83a103e50ab6686830b197107ce2ce8491055a0c2468a8cbb051e13fc0c787af1ffa07ca184c59d092216542c9841d06160d7465e42ad8b2a319c640828f083a0c220f2c069009a01fa0bac4e500fd026604c80b9018a05640ba8c591892)) (q (ReplayFast.packedGroup 6 0x2fbe0a68da08e931d245f48bee984f0a9c16147498e92161c61580bb005207540f482d30f1a31245f48c26952f2a5c27e4c27811e02446138bca989707a4624c43b0b221e34606856308a61fd428990408c831904811474993561d22623c1390fdd310e2bf8bd197a21b9a3a4c2d50e911d460d581b30ea130fe0f48692985f02540478398902f205c0f48bee98370254048846b06b92fbe60d814d1836023c049814b1b491d2604a8019012600a404885a70a7e2fa437a834b17de205c3a481ab03d231925f7c08f012204e45df815317dd26ae05d80b9012a164c16480988eff111427d84bb0b7a26aa36ec6dd0efd30ae3dc878f185e04e440d880b047a02540488107049218f475b8c0907b6212418482a7185530f61f48c39849230de2e48694985f30bc61b875d03561862617cc370f1e02ec0148091187207543ae81ab185d30e60fd8019005206f261bc22d0edd30ce0478093043130be72582571c4d309e61382571bca054c6db4c2b88b2184a613c08f012237cc0a98dba8d271644349829898471bd410c4c1f8996166c2554c1b811e024c0488dbd02a637d260cc78d054e211a608c49d0aad207610c80190052070a281c81d0a05303609c8816981302540488c0587b611ec1844bfd8b2213c25e0c59117812f4678f90229797023c0488bcb17a12fe604780911b7e054c6fb45d58baa1bc25fac50d0f192fb611c8ee697d3009c00c811097cb116c2114be1812a02445eec3db0695189e01b80770c4e186a5ecc1530296371a4dac9b509752f5652983e697a337e40a98dc09797052c0a68da8979308840cd81d6978b08745de42019e3e13c4100824c978314340f486f71fc20a4a5dec19703ad10c6032818d08610d0e1758342865713041954bb586e23e0422988b0976302341d585f0814b037410780a4975b05bc0a04ba98aca16ca5d2ce15067a38425cfcec30b012e6e24b84b0972f0e041bd8daa97270c0c1ac8eb0971f40cc75a4b8b8d221b1a375c6eb064d2e1e1f983729707015c087451f89fe147a5bec0e301d2367a5bac0631ee52d2e1da8b4a96bf37bc1f98dea96a70574401cfad0231088e0b78223057d1ab622286ad09191ec606e80a48ccb3bfc3324113892a12b2086c113003604323aac755100616ec3d847558cae1d52401c44d10052d2e177830c952f170c0ab45fd8bfa1b1a18fc58b09950c5618a801f063d298e02a838f05da0c5a529c5bd09f51c0e2848702946f1a3c35a84ab0a620f9a14bc2a3052d28d62bd83fc84c308dc1528260940f132c2dc850493e7194c77f901293db15ec13849dd8a6a09224ebc45906c926fe34886529377116c21249b78112023437f83d30d3626d634883e8935f1b9c2bf46ad8d561ab434789aba06e0fa4293857e91930924294857e91630f6c1b247558112022c3aa4843844e3f9a37fc43f0dfd20ee0838156903b16e426547b18112021c0ab810710051ebe7f086068f5713f4291857e8f0f1644044808b0f0d1e2e2c887878dee08e47f082988ee311ec1b647558f561c1e11c82988e0702340458701892e141237fc3d3084d1bf600d81bc8df7114c1a546f980aa028a2f6c5c51f020bb476f41658bda35240b28d408bdb058c0b48d5886530ca42f680788deb156c0e146f3807a0ce419486eb8bda01da216c0211d75050e21681428dc715cc1bb46e181be013c76b46df82d2095c08a46dd87b6114423483328db7034c020838901391b661a9807e85e708542d342f185e60bc42ab46d788aa0e5209ac257026a3dac0e646d587a61082369c18d179e3d940e646cf869201f21a1c34306191b361d285f08d930b542d346c38ae611c41b646c1842a028235fc3a708c51ae60b982be8d6f0b6c19346b184720a4a357c34f01011aa601881c28d4f3fa4352ceef086d1a7e10b85a68d273f8437b46698cd21762345c02303791a261488ec68cff3fac03c467b85d60c32327c1630c9d19e62b983728ceb058c0748fe88ce30bac1a1831a8cdb12e418d466b8d2e1082334cf9d0c3d199e175831a8cbf3eac7f4465d874e0f2232cc57308e20dca327c5d91f3a3fa2325c25f0c9218f2323c04b1f0918fe27d85c1091915263108eef0235107e091841e84eb15ec13b426d84da152413a463b81d2046a1a2c087068918e62c58f308c6b01b4775437d87520df22e6c0670b9918c60ae8f9a8c5f0bbc776461181161842315c3a51ef90dfe046837e8c47162c78a40a982ba02a20bac06902e9119e03684668c3f0574823461b810e3f5a30cc5911fc5185e2c890148587162c16146138b163c5a307c5951dc901e6030807880eb018403a407780c201da283c58d0a0d14162c685048a07163428145018b1a1402212c58f084910862c78420839b01940e6409d810e02720f7c08b03dd0ca6033832886c302341b0432780ce0c9a196c06706590cae033832a83a301940e841cf80ca073a08dc063023504660318118822b018c08a435f811a0d7a1b1c08d06c516c62c585b08527164414944278b1e109a211c58f084518362c78ebc8533164414c42978b220a5a14ac591052916ce2c585b28c131bac36f45ff8dd6192a2fec6eb0d6d13c637d84f08beb1bec31a45f38df6182221ac6e3086917c63798fb288631bcc21845ef8de61b322e7c6690ccd172e33486588b9319a432345c78cd2) (ReplayFast.packedGroup 6 0x1c542bd82770aaa0ff2242c0bf00d2008422983931d761c62167c0c1017e0b3c1624165969a103c0128017063612d42ad83170562030c06080bf00d200841f783f5090a155c22985a702ca0b141678111025d059606180bf090a0fbc207811d004a005c18d84b9062e01a4627812b02ca34b4625814b085e354a627c06b00d2017c6b38d47065235d4401c16904ae200a0b2c0c3017e12141f7840f023a009400b831700d601a40958c47049e312c2178a6302ca313c68e81531a5d313e034818d189e34640a68d40989f04643008f5f189e13040e84c4f9a7e054c6934c4b817e00840a086fa988f00840118242987f030405f82cf058d1c5602f82570e2a2d4a158c0c3017e01a42c98595090a0ac261ec5dd0dcd308e0d8902298373c6c2c24c198e32345c0a68d2a8e33054c0a58d1a865301a4043808d0e3234841c78d7a80272fd46bc4005802600141944b4d8b0e1cd23f3c37906391cd639a8021002e10240874735880a1cd43f38025002e30645a68c0c98333064204872a8e6b1cd42048c190fce10140368025002e1cac19d833d09ce0c6c74b4735880a1cd45fcc1070fad1cd660c8069004a005c204872d09ce0c6c5fc87349833008400b811d0b0e043c4124c0d80da303419d833d1c35303603680691a6e0cdc69a482580d220925fcc3051aed2fd619d833d1d2d2f867c88bce969b139c18d46f385b61bca3e4c1b10f91211e3d28246904b203c6988069102f047c6a3480f824604946f445498a9207423ffc021002e043a3fec0e316e91fd609181251bd91f9e2c387e68fe7082c119473d81fa1cf23f6cc3720251f9e202806d00d601a401280170046139c18d81c31d423a146be8e9b1cd60ce40ee87408f5b01a43d4ce41024635f23ccc0170046070a3c7c5a318451e361a98082800f177c339833b064e001c03b45cd8b9a073a3c1c18d039d19fe33f86848efb012406d807c8d5f013c3574779871e1dd6176836e8cfb15d41bb451d86c2147429b867c8c77058c31d476980c605ac805476387ba0bdc2ab476181b601fa319c1ef0c66160c28e475f989e147234ec5b90d391d2607e810711451cf6083872c8e4b01ac0eb802901951c5e2b883728e2715ec2ab46dd80960202311c3050b5b125c25544f78af6101c16443e58a4e14a461e438b8aea0ad41b642c987b60ccc5a583fc83fb14c41f284b083cf132c2d6838a82eb10f422d8420821739ec74184ff1d110416116809a81f71124820409b8e92026c3b08775017602bc04780190052075439e80fb03961eb40ba84dd0f5207040d68d5f1b92033c71780911c9a025473487170eea02ec05c808504ae398c16481630b522d3473640fb8ec202540478019012600a473d8dd11d0607f472f81c109720e5c7428e7f06f61e6204dc1050802041407d87490ede1a4c3fc809b021607a4420410b811e024c6eb410581f6042c40581e7105611143b78105012a023c1cc8453103604e461f884086af0a7c102c57106ed080614f837683cf1d2407d810b03ce13a43ae87f910161dbc0158019005220cc18e81c1060e06b473241e78ff2202c415802b003208043f3410b8e92009c00c82050812042c5fc8139004e00643b484090216205a082c0fb0f1e04140f342058e9202ec05c8be11812169416482d684030c5c1e183011d35079e3c184090e4904163a481050272188c3af4105812a1b7207dc09509ee080410287830dba1df42268bf50e26164404780850126024409c84fd0dee170c34b86ff0d261de404d83571b7a36dc0ab81e7020a03ec35280a88d27115461746238126024472881e90f19081627b82010e92081431187630ffe1a4c2278c2f0fd91a4e0f4850d047a2f0434982a70272203c60d87fc8ec707a4286823d011e024c2268693029a375a311c201104a201c27b8749040a02540478091089a30bc3fa8513013636fc6068c1b06ba211c60c8622840b13dc10087f308a211543b1823d03d2143421d859109fa1a4c2e38205188d1d8e27b82010e921fcc22a84510fea30343b147f388761fcc22988130272209461fc23d0a1a30fa3f9c7490fe6026c04780930122375c6258dbe97d316f41f3420184022fa43be472583021c92311c4590c452fa627b820117d130ae3738eb4840b026c1024be98ac611242c890410a1a201a100c4f70e9208023cfc4f10dce1612100c4490f3e16f42c8808f004e0064083811107d2149c2bf8da704021b9a3cfc5910dde13ec75a8bf489ef1d243af8767089a08f42b1859109ed1db66fb814d1b4d1d8e04a808f012236fc72a83811cad13de04a80930afe1b9c2788be90ec61e7c631876d09ea13dc747479f812a02441e883d30df61da23a4c58718561d24629879e98b3092462bc5c90de23ad2629c22d0ebe08f42b18767020e40d25f4c50b0ed92f2e77f82488fdf113c22187ee9357023c00c80930052070c10c47a58b36190a3cfc749045a1d823a8c23701fa09223a4c587185626ac05d80290e921dd40ea879f0ea21e942248eb50dce13c42c687b48f3f14343da475197d21e7c5e587510e7a07ec00c80290b4e11543cc809b037a06ac04780911b72052c6d04751803200a42ad86f50ea2041c5f94bcb8e7a07ec00c8029059e06f45e581ab020e379c12b8e0098a3026c1ac8dcc969b0eb45a64c4f8a6e402a624ceff2045))) (q (q (ReplayFast.packedGroup 6 0xf2e286904085630cdc6b541ed9a4a0cdc691403783da01a4158803703da0f2a2fcc0691a960cdc6a743cb8e2201a46068d3a83db0f2c19e81ed00da3a843888e208a9b15dc1fe43cb80da00dc0f68e970e22386a12ac4610a9a180a0f6c33b067200dc0368e1d0ffe04ac3364037866a009400b83170f5a008400b85f9079601a40f682550c620ebc3d68335100620046f6816b006e36c43bcc39305e7030405886c905e608ca01bc06903da0cd44018379006e033c3bc86c9018202c402f823303f60d123bcc0bf0042114c75d814d1bfd0f2e318833b04aa0de41d78c3f00d234a40b580c300be03641e586810d462ec42f884611a72021c20887791a2d30fe24482548c6309540368c3f1c42122403680691a6e37ac0b583a501ae01ac705833500be009400b8c4b188e17dc29d863106320de41e54631897238140ee8630989f17dc29d83ca9897104403680691a6e37ac0b583a501ae017c62582ac839b06340e64c4b816201b400b8087011a36b470f838f0145311e061806d010e02346d687791c3d30fe38887ac97c3172412647ad80d2095419a806b00be30fc1d78c471afa3904742816b078a39ac3d6803b03ba035403a85d91f3a187c0048be0988f30fc034833b05630ac46984c3f80da0ac47094b818be22dd42ec800300e92d7e19e8ce48da707743694a63807e0d1240acf211e1d200e01280170ab60c6a28cc0c300d601a40128fc100f701ec14644bf9e42404a209c1dd1cd50956158825487831b9c78f8f0e84ab0f0412a806d1c4212fc03680691a6e30340358e0b066a0f142098e04897f095403680691a6e388406b8c0d1816388c6f5806b1c1607b41e08335004a005c247815d02460f1418d8e050b4e129c01d818d03ba2f3c2ed85df0a2e14640db8189085b07ec165829c85cb37f40a68dac84ab09541e082e506720cec70e842d0986381a216c06b1c1a104e0ee874a85cb0cd412a83390676389403584691bda383470e83c51c0e10b46ff80d50fea03a412ec669179d09565a683c100d234f412e8403104e1c7c5c0806b1a5e34a402f8d3b0746057406c82551a7d0976034806b1a5e34a45bf8d3103da12fc2388469091e34ec0ae80d9074610b42d38d2b011203a42098fa31a66093c61f425589823f2c7e4832d00220b941718fa304ba0954356c57f08721b921e0c48702b60f04356880180d234ea339c6731f923bbc7e580091fd11ab624386ac8f33125c28484ac8eb710bc75d43c187821ab6356871182561ffa36acf1f04990f060ad83c100da38821e0c15b066a0ce470e806b1c1a2d341e28e0703ba0f02356c15b05623852336cea107eb0ce474d43c5804a005c33643c18eb61ab43a142b18042005c088415b866a0ac45a6806d00d601a40128021002e008c1e2815b078233146bc8e811c7e3a8c5fa840f063604741fa83ef096a12e40ae85571cce2f3c2ec8f9d10020462261c4b90f3112160a9814b1b890f0619a8b4d090a0f02245c55b0b4d0f061e086d502b604940918b5e87831b5419e815b07820f0c1e2833500da01ac01280170046122c2618711063630347228e8b01c6187c2fd8eef0bce177c5e78e7110060702388c815066a009400b8711062d205619e806d00d6005c0118c0d1c8a3a2c071861f0bf63bbc2f385df179e39c40de880383f6084c30d8de08e230cd42ad82b1169a0304058806d00d612d43888e371d1a382c1fa83ef01c6155c30f85fb0bce311c13c823303f6186c6e9871587260bca388c4b9096a156c036802100461c547248e3107ea0fbc0ee8bcf0aae17643888e4304ca090a388c05f02be1c442f847158ab601b402f815d0e2a07ec40a8bcf1cf238141fa83ef01c6155c30f85fb0bce186c6258dcb1cde298c401808d1ce9312e13282d30505205602f88150bb11c5606080b100da312c2ec8bcf046609e416987151cdd312e02f88159f3a3fa400485f09003093c121471d8abe16c2245c6d5067a2d3409587390b0a1b9c34780f709160fb4396471b842a08ca36ac15b00d201b46ca86d507820f14261811d025634dc034806d1a9a05743fe47198296357236ac06900da02340448d931aba10bc21644c3969a12fe19a840e890b04ac207435f85463c8a194c14b1a810b3e044848482cb1614286903282b70cdc19d83c107860f145a6806902b635dc6c78069066e0cec6a58335081e04740958c0d02ba038c7f485fb16120594208814b1ab610bc6c582e106bd05960348d4b02ba02fc01081651d76356a0b2c0891ee9056e19d83c107860f1419a8b4d00d2103c08e816502b635fc6a3832908f610b42428d5682b70cd45a683c507860f0419d81650ae6103c08e8025002e0c6c26e84b50ab60ac4035806902560dcc1f7847b0aae08d4216815b1a5e34a469582cf090b05747ba415b846a009400b8335063612e426e833b07820f140358069091612fc6a28d43059e010c0c6815b1a820394242442d817e10b20adc0bf00d200840ad8ebb1a81121602f87890bee10cc33b8323090912fe0ae84bf017e01ac034802102963aec6aa44bf81c608d41678b74890b200441b832d0b0a0b8437286970daa2052167c08d01121c8438d871d0dfe12fc261858f07a63c0a0b2cb4d081e047401280170636156c18b82b100da01ac03481651afe35b46a8812b1a7a12142d382cf1b12) (ReplayFast.packedGroup 6 0x15ec6084c3d987a3ad2684c58b09f934160868bf29a0715ac1b94cff846e33ee67d8643048d33ee24b859b095933e60d98be1846e091a588cbe109f9266626585b912f10bde28482f683c700c400f81e292f3126c28a850092ef25dc288850f12f125de4cc851316210bde286850b12ed078e17b82ed03c533d618584e9062d2be62268449089e2be2679c053014533b62278b0099cf113c57f4ce18a121c8266fc3db1469337628585091625336e08383e518dd33660d8811299af19142e485bd09fa14b41f549dd93ba0faa669c1070eb5281e2858a0694a7294c1f6475b87ca1d6a667c1071369332e17783b506e1331e28484f099830f4c64e4cbd836232ee2c684970a1232e677484ac987b08dc61e4cb38b2632ca45bc18502fe22da637cc6f0afd32d611a8c8e996715cc2ab4caf85363152655c0370fc91ef601b87bc995305bc1624109805e0422380c5090e0132961458c689943159c15285b2993b163424d85610d5932662c88bec8d630a8c78c8f050d61325678985b28eb715fc3738f1f0d1e1d6a649c53507d1323e61e8584991340dc2c24c8589e212ec3738eff11913206204810c98f3294c1f54ba5974a34c263ac63d048d281e24d8a0698df1b543734c6787be155a631c29f1e51317e22d8f2898bb142454e4c5b81fe404262cc01f038531562ac85a698a71c1c78890228a0f126c28a850698970a8c5304c47818200ca1e0c3c11d6930fe11b810718b12f2e18981bb06152e6e7078e190b5e385a5a9cbcb0ca52a5e0318b52940f163450349bb820e09324dbc181111120de08383ed100730dc12647d7806e1f5a3fac0eb02211d8652b851514b91d4e2c685090ea51d6e4ee83e88ea7125c503474f820e2a5a3a1c58b0e43157c820451d875a1472003c0d7000d0df606b837c85e7142417946238a12188a195c3b106551c7e21e89ba8c570364315437f87520dfa0ccc05b03311c6e0b8875a8e330a943094711887e26da054c0630151119e06f84668c37033c30d460f822e183a387c595028e00bc7a680c71f0205bc04c425d899e0972368c0490ec1050e0b88142800b130400246c18112022c383466d9e02092232fc1b3040d18c60cb81d48bf30ad433e45d1835a144408945cd843a076a28cc02d0036070a261c19703b10f9e0068326878b3d9c03b4005800a1732194c19103a10c8e02b811085e70c1c5cd41c1820e2b220ccc20b097206640e042b181a60e9c1a2405f8abe017a084c01f021109762a2853d0a9615447958259843a075a0e7c055014103a604480e902c63b520adc0df0f19039628784aa818713040e7404582c2057c7944037808a096401b815b01ee01ac01c833b018638e42618e3303ba1fd406a8bcf0bb23e1c0358e39031a073c19186311c5a0224072843082b700dc03486310651030e2fc83390676391a052c43f07a60f9a02fcf270b610116022873d006d01162018259006e197c12e804500be02941d1811d01c6057406c815b0e3e2dd2058c5d10b0902960a980a5066a200c0348d25187e0bca02fc045066a009400b8317066a011401280c31f82200c12e865f006e0de41c6838f0162054c12e825900d2017c69283a301b2056c0ae8c4e81631b2406080b100d2022c0438d1f0b4e083411941ed8a7e14e41fe41e3837a0c2a052c0c1017e402404c404584ba197c12c8037008a01a416a871b02a607b2022c25900d2097401b865f0cda0ec415884c102ba146408e80e3002e01146c68ba101b2056c2d381e30116021c38f8d711a46115405241e3818202fc034805f1f4e17dc12782570b06360c0e4c52105a61c42022c25900d2097401b865f0cda0ec415884c10b0e146408e80e3066e0b6c5d585a7078a13740e480450ef23bc4196404584b20cdc12e80691b32123c022874f060a1d0a0e4c069002e022c043808d1ae634946cb83910149011601b804504b20b6c1d8815d04ba047402f81e30392209c0c18fca8cdb366c19b8d90878b096412e80370cbe0ac42c3815d00d20474071805f076213043908753106e078c6c680d916e9078e26083b101c60b6c02281c90da2148478c86ed1e8e078c0c684371dde1de436f8f28856301ac03482b11ad1097612c833b067200dc08b865f023a0cd433683c505e60ce419d825d02a6130c6f1425d81c6054c06a833b00d6375412e8dce878b047412c833b006e038c19a86c1187e187c06a803900d63bbc2ef815300ea37540ee83c51b9d1b0612c833b067200dc05f80210d82114c75d814b1cb51b0612c8339067600dc05880170146054c6f1466d900633aa32fc03701ee209433680691afa09641d180371a8e038c07b812f0e1e057406c865f00d2351c0ae805f1f9519b638c80cf04b20cec03481f7066a02c403680170cda33346ef8c3f0d82169a61fc025002e0e4c18b471984b20cec036806b0e3219b47428bcf098639aa606c15d1003038c7f44719806e1c640a586311c511de60b58fe88e331c6401b415b890e056a38cc0e30cd1096601b80bf00da00840a582590282397212cc021017e00dc38c833d0282052c036806904b202c400b8c55090a394c72c877901451eb61518f2883933eac07180a9039210d238dc0c101621c6a345c0170d151c6638c803682b712240ad471980d201b405f802102821c62388c5a9058d18c605f80210281)) (q (ReplayFast.packedGroup 6 0x3bb609c86189d1706c46884e1b9c3600ca6e9c57309060db22eac2a70ac636fc2ea8f1886df0f6c1b74dbf83963a2a6aac55f0a2235526ddc45b0e3919ae4ad81b1119d039621f83d3092e0c1c07283590cd50a4e153823d05252abe0a98dbe942b054c0a58dba93872abc50a82a7138500161d88004903f15a40e5881e8b63116c75b86971ba616c2775c44d09e13ba60a58153177d370e0a581531b8537ce6f98da29bf705346fd4df3829a37ca6dfc14b1b7d3b960d881ab12991f8e27f87e29dc300ec03b426b83b6075c1358f2a8eeb0edc3ba41a38e1e068a76ec23d05293b6e0b881409daf3c4414a4ed5823e369a110c19b04420752768c04b021d354e6a98aa50302223a6a9c18502fe22fa352c25d178a0c2a131c06300ca098a12fc26304be018c3524d119a2214946a94d119a221602765c44d0eb53b161d083c884bf097c13181691fd13b0e5b6850f162d3afe0b588009d7b0ea417083269d7705ac08d4d97853e365a758c4450eb53a8e1508e8c9d2f041c7874e8f846e39ba746c23905293a2e11e825e9d1304c430b482783021ce2410c3db08f60ff23edc44d07d91e8e2c8823908711d2e3a587a3104e00dc27687da903f08f4150825e8f4700dc3ed84e9103e3a2441085610b021b9c78f8c230f453a2601b84e50fb539f62a98276981b047c6064e798b26122a69dc44d1a7516b628485ac902f114440b4e418b163902375c0631f4d19ce03186728c3f0cf401e8076800f048c003833b1dde187c00880030dd528064f28e790802281473489ef18b637b45004e6988a239a273dc107202539e6201886e9ceb08e4737c0fd206939b623a8372856f0ae415b80ca9cd311ac2484e6188b6184a72fc04f0101397604880950695396e5a583949c37030470d4e598aaa27b2694c43f1a51395e53b851514f1311e05d8c469cab154c2a282709ca70f4c1f5486585462192728c173058938967128ab49c9b39f40ee8d749c97128467a43dd8af60f72724c219044e07e2723c1e90f1532561518c952045080e0f48202902f11a4458480f901e205c6984e45847238fa721c403051539062c8858d14d5319e2bb8c669c5b025471647138b2a1c4a71fc2a3052938e605780bb04651c4e060835c83eb086c0fa435d87b61c4a056c0ad06b938de0f183709c5f03247174e3383d20a4a718c0c51eed38be05b82328dfb00b437e4e2d85da00ca67ac01d006233d2714c4ff03dd0dbe17a836e9c1b38344f6822503ad389e1dc830c84c3159c1304e2594da0a845044e058af203042ab4a599c0a296228ec4ff0a39388e0d590229c432a341518a449c3f24a405289329c3b02d405982c49c3715ec6334e199ae64102060c23f1c3102fe03580c1017d3866120803294b3286415389c68ec31d8452c4e178af60f7c12085569c1b15ec1394e0b8472323a440c2a11101381e50782a71379381615282a3137103be07680ef0aad380611c823713612f465e88f189bfb072c77d45ed9272072c5b340bf817e0b1413643679dc217b41b38ee29bf30c1469a4d55836635526fbce611cda13fc7344df5843e0b1a6f7c58b0b1a2cfa6f6c4710e2d34360d98d0c9b97372c37b45c78b8e08226f5cdeb087e11045804deb9646112c5834de7860e0c1455c45d788b2175a6f2c3a71e9135b62c684411ad9354e6a984ac9a4f125c2848d26851304741444de38a2214244d046ad8ac61ab26f0c5110a1226126ebcc3707d537566e5863c8cd719ac35948e1836623826e9c5270c19324e25d8ee70d22324a67fc1b119fd34d62c68d348b8f171c35e4977860a029234ec1b319f5140637f869d0a010bde17b897685e7163477482f29b9f01440874dcd876e17121eec3dd0aad372e34b84229873040461c864c9b9311646814dc78b1616345bc4dc5876e0dc26e0c1010c9936f60c784350c5a09126cdc27913d936662118d9788b20db26cac4590e2d364e6c985130a1626126c9caff0a1a25ca6c8c3d31d7d363e00e8031062d30462ad8c109ab716346ad47ab8f561724123852f0a5241025f2c3d317c936362c7858d1641362e2b1856113c5362611b856304bd35ee5a483d316591cae01b872a9af311141f64d738abe158c2b08a029ae30a7c1b647ab8de21eaa6b6c6f70d2e3afa6b5cf13049135a66b4850b0a1a25ea6b4c9a10a262c5a6aec1ab048d356e2c5858f16b535660d58be09a53163c6944a018ac2158c5004d5785da0dd2642cc850a4614bc81a4d559a223c626a9c529108d23660d981b111b135466a88441087a2c326a8cb49088e2c1a251c5790946155a6a7c1b30362237a6a6c44908862d226a5c3c3091919b611b80fd0cda055a58ac55f0ac22c5249ac1ab126935262948c8e9a8b113c2248b0c961711242278b0a9a8711242278b0e9a832c9c4bf85d1123d34fe285850915f534f61ba822d03c534860d98d209a77110c2248b1a973f14245cf85ac9a6f25e47aa8d2a97d3144427846bb97d21aea468c1b30362234269acee90b591dfe083877e9a67075426d4d2f82020fa2696c561208134ae28a85650b6134a61e98bd48d5b08dc3564d27835a3b12692c1010eb5348e2268cd29a4306ac4904d1f98720fb2470c1b111c1347600e83ba9a37190c2cd81129a3308dc2b484389a2b11245944d118dce3c7c12385331d8934360d888d49823) (ReplayFast.packedGroup 6 0x1dc2f1853b0bd6052c5df45eb8c560f245f1839f02e203aa2f4cc711786054c5f9852180b204421a0c0f50ab6084c6388055068214761768f1a868303d41098c7100aa08b41a080c318ee147403b803902222fca28ec3a10ab6178c29d83c906f214661a6831481eb08b401e80f5042631ec19e834100ee3fac2f186850a3210c463b4519842631ec061853b0c5631fc1db85190b8a027c088871b17e6052c6224519885e146462243418ab20d0228cc14b17e60bfe028811081eb08b401e82fb018616841ce80f517be2f0c19e820b026a1e3c03b85e30a7618ac17f8be288630dec76242ff97ce0e9c6e283c906f62f6a07ac0c30ab6156411681fb05fe0cd419e833909de31ec6878cf7097a082c65b8ccb01ea340217fc03d0ab20bfc63d86db0bd23fac03b8341823a329217fc03d026a01dc2ed81530bce0c8c36d8c12826b04740928b83174503d616e83850a3903ae2ad85a3045e210c51d808f1039030e2ac822d01ea030c095828a818717ac06180d71999030e61485eb0ab6146463480eb0042009c421812301c200bc00d8ccd01860c6c661866905fd03ae07a80eb023a0432075c0f5185203ac626855b0a3231a42f5802d044e04d40b98cd1068210c4661434181aa00bc00d855b06360d046628f67199910c62f580f501d6313406a8c2901c2193c17fc61f199904d661485390a8209c465f81d5191607740c6813481eb0084013802d0a7215042ac853f045e089c116843105162e8c29080f518520bfc065816f04e232fc0ea8f2f04ae322a17fc5210bd608b42ac84310516156c28c8c69199a035c070802f003600b411382fe8bdf052c62645218bd608b42188125174510c6113802d0862150429f80f502de14e411685590bd601bc097828304ee075c0b884d5146910c6070855b0a3217ac0108027108603541cf811d005e006c2188c7b17e6307401c8521066a01dc2ec85e31f3a14ec3bc83c918fe0de41db831d18ee0dec6384521873e156c29c853f063631c419e861f0bc614ec1e4837b18ee0edc1da83fc886303842ad85eb044e0084013884301aa0474017801b005a10c417fc0c306360e7c2ad855909de1d1417f85d91dc22f3c30f833b1922135467242ff8ab2156c27784bd073e3e742f782ff174e0cc425e853d0a7234cc127811502d605a42908f2917620cec5af4bb18ab6156457481b112292e9e25e8cf119461bcc26a8cfc8e8b12f46188f2d0c3e13542ec8c2105ff3e1c0ee8782818717ac01d839f01c200bc00d802d0ab6089c0fd8335068e01dc2ec85db0bc63e747c3853b07920de418e84e503ae030c6208c351842130479640c3818632443bc837b193e0edc64b40c38a2e00ec03081dd031a06dc0618ce5060e0bfc3a2843281871de40618cf11a260dec1db8d06886317ac01d80e1044e0084013884301aa0474017801b005a30ec5d385d91f3a2ec41a38cf70ef2342c1db84e51a02075c04682e10862326a5d8c39f00c2156c2ac831b19d613bc25e86f319ee0ed41dc8d011a1605ac5d84ba78bd600bc00d855b0ab23b845e7833519360c6c27784d519d60ce467b4ba38ab20a2c5ff4ba1820e214a2f5c01b045e1b642f54601880e01fa2f5cbab045a08bc00d8f7b1efa2e14127855b0a322e3408e80e1005e15642f58335063613bc0ae8115174212f430083371ebe2e8c26a8b91031a07422f5c22d045e2e9c2f54f7d8ab20a0c5cc4ba780363dec0958b988bd703642ad8519171a08b4117801b005e17ac5d983a7174e1a0c1e48379063a2e841c480a316f52e9e5d98b7f005e150429f81fb1fa2054c5bd820f172a063c0f784ff174e3b8c21780f48bd72dfc00d8f7b023a2ebc31586851f5617aa7bdcf851eed17ae07085eb0ef230a22f5c55905160a0c12780a9025a2e12069cc0b176e2fcc6098c0f074600fc0698381013a17ac1e44f7997922f1410c4f778ab20a2c5cc478f8062007c3c74f0380aa3c0a7bac5a10ab60c5402d839905da0c6a7b9c39d17a63394665861b070233a27b7c11d021a0a2c0928bfe9ed32dd4339801180220c9a7b3c3a5000d2196432886690ab3d9c42a49b185460a944d84f67830205fc481485590aa06144274f6381e205027b0c1d704ed241646889049ebb037c7abc12d01053d5606f8f53809e01fa3bac0df010510ae1c6842b0ee93d4600e8031063535b62858d6c9193041c4644ef5820e3bd26f8c0fd190902f611c8c38815b165405e80b9012a02440564bef856a1b0a242cbef1be10b9624282e49e9f02ec05c809b057d3d2e7f08e8c848700c401782429db71634285844f09e133fe2848cfe8df711242268a3e87c300bc1f086fb1db60cca7a2c44915093d0e2cc8e8a9e83110c2268a3c9e7b164c2d34a49888611245244f3b8892110c5484f3988f619e211dc23b01f2092279bc44909e13cc619d8c729e5f041c4344f2d987630d461880d70de53c8e01480930032023c3c7809a9327143c688493585462902354c05b0d520c6a46cc8d9126a264a299c533048d3486690855b1e462352690c55b1a413c9e0a98bcc9e4706c44c04f21820e22a251bc511146d3c6e1c7831c9e2f125460f4f1581ae187a69ac5091a693c4e24083729e07156c33345798af209da780c23903d20a6277dc1b117a10b3615082cc9deb11347734a37836634424d7ca37135d))))) (q (q (q (ReplayFast.packedGroup 6 0x9a46d3434f849e0d066d282231b3d001619d8004863b27cc74640578b1a015a17fcaaf0ed90b766258aa885b724d454341d39386299c1508a02836f0fdc1f8855683370fe41fd8f2a832704d4440888e826b2194438411194b23892075ceb513fd034e0838a8c8187041c4554075818227b202bc58f0b22293a02ac0d70cfe10c2024c031033e33d418e4039820e201a011c023018608b401c824f1efa015411685590072093c1418bff1e4e08b401c824f00463df41178049036d00e6011822d03f600e403580751eee3df45d58b85023a03640ae8057025e2dfc134815301c602a45ce8b7b0bf6083c1098fd1172a2e340c781110c220e7c1d28b8901d605c45d74057845a008c03a8f7d0072030c2d182ff1ef2074c06980570de9034e01c85a30e0a086203ac0c300aa00e40c9822d026a168c03a8221077630a46348bff0432329c0c5806301c602a402186d1011617ec1a4834f0866331416d8cc280eb00e40c9822d026a01ac01180c30a721504117822703f609c40db801d0092013c0eb84d5033601d45d682dd02e603ac1db8ee9180e0cdc06942dd8a7e28d20dbc6011ef5064e026855b032504d62ac813480eb0ef45eb40398072008c2ac822d00ea0a2c0db8b7b02a604ac5bf41b7845a156401c8075026b04b414540cf803e0c3203ac023018614e42a0822d04e63df45e6815317fe01560948ed08073015401185390a8208b413980391ef9015602a820f00461564116828b026a033c03a4135823a2e145ca8bab011603641d38a96819f01242334075823a156c29e85390ab2136c277812b06a62e145ca8bab16fe057404580d9074e038c375405580462ecc01cc3530da1008e0618559045a008c067820f00ea0a2c141811d049e00e413480d50da603540308c871842015464d8ca3011605747778de480ab308405482ff17ed00e609a808b00ea1564116828b023a033c011803b00c2035401c8c2d02be30ec62083a71f963fac03b861f066a0cec6188f03186900e606a8023026a063c116855900ea0a2c095811d019e07ec0ae8055011601846098c17074e1e247e58fd11fd607bc30f84ff180e00e4607405582ba03540118135031e022c2a08539045a156403a8283051609dc035824f023a033c047803b00c2030c2ad80e3015217ec77784330bbe0b6403b833509de074c26a803300aa06dc6878cf7076204420dbc61f0676339209ac5410a7208b42ac807505060a2c13b812b049e0474067820f004600ec2ad8c2517f602a406a8eef0bbe01dc19a84ef09aa32dc19d8cb08223022c3754075819e030c03a82ff17fd01d603a806f01ee04ba03ac0c3019e373c1168ba3004617bc03a84870b4208bc666849102e2044401b846f01d5044609280d51dc2178c29d83cf06f2044203ac0cf0046030c11680751b9e2e8c09a8f9d181a30a209ac03b0bb203542ac840f066a01dc090c123185101d606a8023019e083c653818f00c2047403a81dd191601ac6668cd5074e04842ec8ee10c3e0cd419d81351985048604581fb0c5217c40f7815902c213fc0758cd1076e332203ac11d01aa008c067803b018608bc03a85e30a7604441bc8121198600e46648ccd07420f2419a833b026b3c0c6624121999a335419e865c8223168429f86f90146330c00f8ccd067a04d42188cc8819f008c01d822d0242033c06b81b700ee17647ce8111179a1564141824f06c22eea088c0cf01ae0484011803b036e01dc2ed85e703f6189c36d837905ba08b40db812103f6033c06b8023007601dc2ed85e70db617647ce80c30ab20a0c12781530682044402c8c3106c3057408c4341836e04840fd80cf01ae189c1c08379004600ec03b85db0bce1b6c06185a10a7e301c60782ed02690b762ad8519198506de11685591edd033e2ac822d019e04741458ccc819f048406181fb0336044400f805917be033c31383790b4214fc09a83608337304c0a98bde8243168c01181a50432030c2d0855b0ab207ec19a84ef097a04845ef81b7193601ac26a819b19ee0ce46758315073238b402c8153182506de06783350076156c0ee818d0f0618747c385e70a2e176430d81b7179e0de407e8303023a0c540868c06824315642ad833509de008c061822d01ae0cf419d834106e20dd408e828b05ba04cc5d1812118510dd62ac855b09de2f3c1ba84d5198a0a2c09583bd82a6302a1bac55919160a2c095815317ed0dc619d833d066a156c0fd85d90bb61a8c2f3861b06f20f0c1de8381062a33a467283b51da601b41f980eb082233bc0ac8460868312f41a08bd7023a13545e381dd179e3d943c142dd8ab20b721b0cceb070a34021a0c55905162f3216ec28b198504d61b88dc506ea031c0a0836481eb1564652403585ba00d201cc0550ab6147201ac37b086213fc3418b0906c1008e06a855b0ab203d4011833509de00d41098c7118f63c0c7984035866a01842ad81fb007231c463d8c83062a0cec1bc8c7307e619c463f8bc3006a05841584039866a16840fd820b1eea33ac1ce8cad19e20cec6728f7309aa332c2f28c9119d218a40c88e28804703d4061855b044e08b40fd802318f633ac76c820b00b604d45ef878f0fce189a011c0f501860d042f4802317a6054c1918c068047156c02d81c30046082c3c7831d06f2030c11681fb026a0c8c3138bb70072) (q (ReplayFast.packedGroup 6 0x66c6d540e984361fca070cdad006a0dd468b8bb9176e0e7c07485a5033e07546da8db10286368c12e8f790392134c27284dd03ea36bc1db8db3002236940e980e10aad07d61ba8d170676036480e8fc90d0a10c41e48dab06f20c520a1c1fb073e0dd468b800503ba36841058da5002206440a1400586ea345c06c800483ab08b40cf41c9844216d410c419f806a36d46d88e2f06ea345c19d839f1b4e0b4c6d4815f06fa36bc1db8db30c5616bc47e868681d336b45dc8bb7033e03a4717419f83f600d41cf83751a2e2ee45db8db51b62169c10682111b4a36840c78011028718cc6d984ff078903a63648da6806b36c40a18db501d2368c2608dad097a0d1c5a58daf075a023403683751a2e018406280d9006a086c51d82330772082c6d98da103ba00ec0b083fb1f3100d606c81431b6a03a46d184c11b5a12f41a38b4b1b5e0eb404683751a2e36940c880351b560bac1a18e271c5e36cc0fd8e29182a062e3b48d9c806b0eb419e8034828703a46d184bd045208b46da8db1098236b41a380d9018a119c1ba8d1700c2050c5a583b91b5e36cc04683711b5216bc0b685f70b06147c0fa8da4828701b4065802b061903a66d884bd179236940628db5043a1c940788dad06ea345c1cf80d9002236cc1db8daf05c20dd468b8bc51b4200ec10e81d7031601845dc8bb71b3a369c074826b0286367a078c21d01e1058e79581d681e313540cf81d681c3099c6d3400b805e03c46d681631b3e002c1cf83af075236cc6d7842f1f01002e0058db30392176c0788dad1b3a038400d8027018a36c40ae80071a2e0fe406f83b71f0a36bc08e808d16e907260e48da301e236b46ce85db1b6a130428e821f1b51072610e81631b3e03cc017801b0042009c0168bb9176e07540eb84cf1c09002e0788dad01c236740e48ebb0c0619dc7d5800b1b4605ac03185db1f460ef419641c98016368c12780f108b2058c6cf80f3005a15340ec400b9b3a002c12b81c91b51002e0788dad1b6a13046ce816b01c2176c0058fa2839303c46d68db50982072422c81631b3e367407080c5049e369c1698223058e3694681808b0bb605ac1448b7483933674070821b043e36946d4825709ae3aea0b1cdb502c603c46d683511b4613046ce821b0a3236920b1c5db1b3a0d446d182bf1b4e095c6d480f11b5a0ec40b1808900c6402c29b83df098203140e442bf81e20afc6d643df81e236b41d88d9d02c60224070824f0bb63e8a1a8c5db08c603c46d68db5057f0ec46ce808902c603847d140f19b3a03c41a88da31b4e095c6d4824f018a087c16982be86a313540178351068e0c321a8cd9d01c2006c05b839f07720ed46d98daf1b6205ac04680d916ea04741a3807d0246345a078cd9d01c203c41cf83b9076a36cc6d78db102d602341a840f19b62118406c802f068e0c3425e83df1b3a03845dc8bb702d60e947d180890016367c6d180f10691135e7b5832888c708740168546878b0edc6d7434989ae13642ab432781b22ee45db8077067636b412e81b6859f0e9c7e5419b874603641fd86f28023058419d80d90762019c0458f490bee3bbc33b819b059e13046d185cd049e36740088eba859f022c1d8806701b218120cdc06701b217dc33b853e82b319cc19340c58692066c68b80c5023a056a062cd9d1b620e940ac833501b215246d680c51b460b3c0b78da904ae17bc25e8b4b1b5e023454b42cf9b3e36c41d280d9059d066e0ac8db101b215246d680c51b46031c19e8dab06860fcc25e8db31b3a066c1fd851d059e36a40b78d9e82b336c40ac83a5069336cc2a483f31b5905666d88159078a345c2318da902de05cc6ce8b7d1b660d247f486030a7618aa1a4c5491b5a3b541a48f5c88c736c406c84631b3a17be0628da31b6217ae06c851c878b36c406c80c51b4617ac04480010012367c0b78d9d1b52048c1e286de8bd736c406c80c51b4601940ac83fb1f963fac03b800316ea3672231c4bd0a9236b46d880c51b4601940ac80c70bd60c345a582eb1b5e02345cb84628bd715241a38dac8a9315246ce45e7866e1ada2a4cdb1074603640038d1701660d4c7ab8da683370ecc6da40c59b3a03142a48d170246066a062c0b3018a075400e85e7023a3e141fd8d168bcf03140ed84d51b5a03140ea801d0166066c03f82211b4a022c0ac8db507620cd42f345498bd602cc26a8db51b5a152408e878c8a93093c6d880d90a9117ae05980c503ae17a600e86d88337066c6ce45e79ed2176e06c8db08337345c06a8159018a01840cd824f0c6208840ed8da11b4a13546d68db507620ef47f58ee1067636c20cdcd1701aa03145dc8bb71b6a15246d684d503ae2f246d2819b011636cc1d98a968a9305641d88673152e022c196c00d1b4a0cb425e8bc88a8f093c0ea453f897a3cfa28ec16900c6095c0058fcb1f463fd400781d08017002400585488a33087410f8da31b52064412b81d11ed618ea28bcdb508cf0ec41d98dad08c30fcc6d9419f833a067c5dc8bb7036d0fee0918d9c832b0e940ca43f980d2037c06543cf8282367a1dec08b1f950dd61a98f5d1b4d0dc61698da680f3035c03c43619b5205a46ce42f59a3a01fa0e9c21b0aaa1c146d185510a8e0bd406383b5076e36d46d684db1b660dcc26082c51b5216bc13b81d285eb0bd41ed8f8084d3) (ReplayFast.packedGroup 6 0x210a1e4ca81030a2c321a8c351154205fc45d41c98792139c21883c90a160fec0e4859919a5072626e829b0b4a161437386e50dde3c7c41e86490b82290c79c81c887f7142c59e850b14d210c428583fb15e1072680981c903ea24a459d881f01fa27a445584f708d2118e0c28b2e83eb08e40fa41c991fe29bc5448a8f01fa175444289bd09ee116423481c9150911861c18c3d0b0a1b9c78f9023048e26b411a835c886313a41e4441f986e092a1e4c50f0792100c3a4859908020ffc285841f0eb62cc220fcb3314c20fec57443c98a1e142c20f83c8885f041c543441f8a1e0a6c20484050856107c0c28a54885726dc54e441f830a2c9c56e83fb860202421f6c35f07c3348c59a43df96c2061455443cf9a462ba21e4cb6d078b348c59843b98262275a1a5ca411a4629820ccc19906950a262b2828886d70dac1f042038a1a080a1d8c44d10750ebe1d185e685eb037c17a4009825200221d6c5731e250ea62848cfa85e7143c1794383889a336a1bfc44d0e9d0df6286869c86eb144432f435d8b2a0d721b8c43f17c90d8611f84a284ab0954400401380263a821a8c181030a222a1a7c447060e26ba0c5c3d309f634a42df818b08410d062b48dbe865b1374164432988fe0dca193c4430272372a18ac2a105db052c76e42e18262205a167c45509210b1e08387da857f12b43d282568527114c1b5830f07350a2624d8515098d09c60838a8e84d3022c7ff425d8cc6146a12bc239049508ce1388273044a058a111ce350246359a110c2a712bd086e0d884cb09fa166c2e48533095908363848f1f107a404c0fac14b1c7d075654684091109074e74588ec83a326fc74641c9888e352a003c3a3000d067e2848df8833b156c5e58712833715847ec40e1876e03820ccc141028e05c41994195820e03f44524193889a20da0c8c39d08a63e041cb418b86f60e0c31f40a3897614ac255405180a2028a0b4c5272081050e52c8a0881e306c4078824c8277171c256413582e60812074c11501d215845a28205022a24ac08a8561168a04ec09a8563022a27ac07482bd10261d2c2ae851113163c4c421413b822a15845a28e8b026b13745a141158cb203a2078c7a5095d03a62af856116ae2d6c26e855f16a2157c49985090a5206c467d40e185da3e02062c5230f3d02ae1a384d51695024622681070fda0fb202ac1e90525012e2268449165900d608e810d101d003e1c78d56801704d40c982a5054e21ca004c04b0d9d001606c86cc8007145c00580031b4609a46ce8005019a02d41ba8d1703b613546d880071b59000e6ce83751a2e048c001800b1b3a001406683751a2e05742f08da7049e0b4c004808b01120d02004cd9d000a057406683751a2e01845c040038016367400280cd06ea345c03081dd1b42369c1698db10246057400485f10bb2003c0018b74801336740ae83751a2e048c0458089069e0022007c005019a0dd468b861f00ee36ac19d84b900b619c46d6400b9b3a001406680b706ea345c0308da902d236c4091800b1b46095c369800f1b41002e0058da906ea345c2da8da1007600146ce81231b6205a40668061077608840ce8da5077a3fac193400b9b5200d40448d9f001603140a04035849e36740b48005019a0dd468b80611f963eac6ce83751a2e002c062841f079d003e00485f11f961bac2ec8ff50006003c30f807703a236ac19d84bd068636b2004c0051b62367406683751a2e022c0048da5022a06647778dab0bbe187a002c005006a03c46d140359b6200d41d38db4806b36d401a80551b4a36c406c83751a2e0184055808b1f963fd419480e1000a01b406280911b5e0254065821f1b52095c6ce4091806a01546d28db101b20dd468b8061012202ae07080551b4a06446d3800500da00d406280ab06c2087c16980cb046602546da81fb1b5e13fc31940e180aa36941ba8d171b620364002803500c20e7c1dc83b51b6636bc6da809102d63672048c4ff01161d7a02ac3751a2e01546d381dd1b4236c406c800500da01840628a3b01d206641dc83b505a636ac6d98daf1b520cf4046815f032901566d880d9000a01b401a80c5012228ec02a839f07720ed46d08db31b5e02343c18f5f031502466d880d9000a01b401a80c51b4a022c7e78ff51ebe038404880cb073e0ee40c58db28123369404a80911b5d03866d2808b01b20dd468b8061043e36d41b082ce812336d427f875880ab36c4002806d06ea345c0628a3b03320ed46d58daf002300f419e8054800b03846d6803506ea345c0628db101b20cec1d180111b5e40747e48685012236940498aa71b460f246da8b97000a06640ee8da0812336b401a8db1033602446d181431b3902466d6803506ea345c6d880111b5e40743378b0901c203145538db5012213fc1bf8d9f06fa04ec3da419b802236bc6d683751a2e36c419d80e1018a066c6d1821d0e4a2a9c27287e31b69066e01a83751a2e40743378fd103220df46da83611c52087c80d414387460dd468b80d900c2369c1698da906c2095c1de8ff50651004607080c5012a2a9c6d18db11b5a0dd468b8db5000a07746d08011045a1a2c77e401186ea345c6da8db1000a07746d08bb9176e03a46d280111b66050c2d38211037e3cd425c839d1b89050e1ba8d17000a07746d080e91b4a00446d980350856))) (q (q (ReplayFast.packedGroup 6 0x4c405f829b001608440aa8aa3089208e419641558546162c74686530b963bfc27e81552025079e0699012833b04c405f829b1e72002c0ce840703ce012c1a4858b065a08e41198a44869329b45a082ef8b2206420f3c19d080e0a6c0988f3900160d846a9419d83ce0f6c2d2833307fa0bbc1da806d02620a6c00582c9099a0d240ce83618e861bec096805c869b1124519419d817e3ce42638f3900160f6c2d28e5d0b221e7c6a1819d07c23a2c224893a86930a6c2d183db0b3e18d479c8235026202fc0058349065a0a021a4c0bf00950cb62c586f71fc23b9c77a80fd03aa3914522428196d6061455a409d81a202720fac5a30b3e0d220f3c131053602fc0058f391c82079c0fa828114ba2a944fd8ea31e0a3ad2140c7430df604b414089c083eb296c0c88b2c83cf3ce422486f709763f8481b85850287079c4dc81431d19079e0fa86171d462ad205fc56d080202fc23d8372817f0a6c00580bf065a079c14d84a3141d079e19686fb069a283450d8a130b16079c2768a0a869b0cb41a681070df6324a1a6c58b08350d2e53f830114e5079e18083c314a6054c0f3432d881208e42c88ef5065a03f419fc885030a2282196c2391dce017422482f182fe2282119c4ad192502fe14d800b017d067e2a98232817f1004204810d0b0e1694276856d07b6168c2cf84e709c602fc164880f08b211f41498bdd06aa0bc402e8889110622140cf888a85e3061445f88b91a6e22ea149cf63094a05020e4c23903620ea20c8c44d020e2fb202ec44d1e89002e00584ed00ba11a422c8f3903920a6c0c883c90526348c0c28a7c852729fc51987ad04c107be27981ee8323002c2d2836b00ba11e410a834d0321099e1788634827f2c9c2848b2a804b228c28488a68017002c012805d08d20a6c09f840907be142459e8af114d209761828090827f169402e847d08f211a41ed8e5d081e2d3442140bf8b4a1df472f839c8017002c012804f8afa13ba005c02500ba11640058f390af60a6c0278553017e3ca414f84cf04ed02fe28b83e10a1204fc11c8a6a809f01741f9800b0af6169426d806b07f5009602e83f308d211640058f390af616641ed829b0b3e139c0278025017e304424e826709b502fe05f819900be334c12aca890a2a2a2a0cccd23151d02fe05f81851a462cba05fcf2900be0a8c0c28760804b168c2d2829b0392002c79c805d004a02fc234845907b63974655819d093a0664108901301a608fe08381851659084652d81f5830a28620ccc63d1d6e06640c28aad156234ac55a419996ce2da46958b6a817f11a41e480ab017e0a4a012c00b07b616942d18031004a00bc00f849f033238b412e835c817f11a422c80bf093a2c542bf86e51d6e0d7c0c28b0e817f11a41ae82350b0a095437381a51e3e20f4347830b049207d417d82c71605013e02e846909ce103c2d2847d00163ce42bd83db0536168c2cf80bf04223d8c11f824117ba09742908e2d009e04ba149cd23145d09866918b0284bb154c02e8469001607241ed85a51cba0a6c2d1859f0616069434f81bb01820a4c12accb507910846608823280bb01741ed85a5001628d42bd8347065902ae6918a7c80bb017400583db0b4a0ccc51a8261015609b209fc5850dce3c7c41e8249048e3ec40fa81b1128904b681d8e4480bb0f6c00585a30b3e16941d984f706c222c4095812d0806101c2048a3506660a6c79c83b505de0c8403681311cba08541088843027e00cc02e82fb099a18bc11a8255069609742c286e70dda1b9478f883d0b563adc1248e8d038210bc151833f07da12245b1425d81222cca12ac50904aa06c423085dd16f229a412e8ab084ab0954048892488cf348c49043b38b0e119a16dc2db1669098600583db0b4a22c451a83330b46167c0b78f63068e18ba12dc2711e32034a12ac8f70a1223e2005cf390b4a002c106c4690921002e12d829b00160834231825513be0a040bf8b2d0812228212ac18504b5083612d829b0b3208346a98409020e06143ad8b6a841b096c14d800b0b4a061411c8599082211fc106845902c222c40988ea30ca6172c77f85ff0e1a09241308ca1023e0ecc12a447f820e05fc3ad886d081227e2140c567054e1694794857f08b21b9c458883d1d11096e14d800b0b320f6c2d2828104b6334c4de428188fe0a6c14089c710ce10040c089c085030a6c005851d0502100455a8a5909b10a0628e847f0536002c1608d5305360a9c0868281086214645cd451d88fe043414d800b058211a41408d53054e10c47078519820e221228bcaab0a122aca26bcc5d154111fe14d800b0472102426b8ab5138e034c52c84d908b211fa26cc29b01a6271c11c85a5116204c45a98edc89af0a6c00585a507b6096c1dccd231379096e2b1857f097e1b9c3728271107a3adc15386170772184a005c5990016286c4d38a0f0ace041c12d84090eb6286212dc23710e639bc50c84010302284a005c59904b6166400584090946041c3ad84d3830a296a263ca471a4629b2005c10d095a31f41608e0f1aa6002c0c389b084b70b042008403050a096c4d689b9095a1d6a12dc10d046e12b46f48e0f04b60a9481a8a6c895b041c07e88788947061451f420d847a083438c447f9ad6184a1a4c34904e5119e14d828a8863383c08f8e3a87f70f6c72e847908fa) (ReplayFast.packedGroup 6 0x27423286a30bc9025e09680a901a2002c14d85a51e76034c5098a9115462a7c09c8a85020e040c54e84eb1cf6041c1e9863d0c8a1a5c2dd85bd0dfe0ec41f58355012e0bec1cd834a8207125448181b104ae190c2cd84ed095e0c1453940d380160a6c09680a901a62a6454a8a111506041c0818a93120212540d882570c86166c27684af060a29c2081c0d300160a6c05484e71531034e14d80a901a606040ea40d38536002c0548103023a10240698a18820707bc34a85c9020e404c08141ef820e19320f5cc370c9903ce2738748818f051c7a680f3005e031c18683fc83a320f434c82950a6a18320b8c1711e9904b614d80a909c604b450c800b153204e40688aa31a9a07ac55a81d1053628642c8878b09f61bdc2df85b10e3e13fc55841eb853602a4271812d1432002c54c8139047216440688d4d03a21bdc7f0835705290746558850909ba2aa20c1cf0f1e223a8a096c12d01a202a400584e31a9a15dc26990130c7a1a5c7f0817b027206145a4417b9d1a39140c2829f16d62d246bd8d98825b034405484e3047d02fe2b982eb1e260c32054c0bf0152306a05fc0d1015202fc0058a490eb628fa05fc1850016034452480a9053602fa081c18110e503e61e88321146902a614d812d020e2a2c11e812d01a2002c14d8f3b020e2a14541810301f202a40c183d70a4e07444de857b03f63c7409c80f902061efc3e082390b223a3414c829f03d60d1421a84250c5a196c2df8ec903de1c2c38e817b055d060e1eb8527053604e43df87c104722a2c1ad8f1d053207ac21a817b03060ef2054c29b025a041c0e889bd0af608f40058a830272034454282851e7608e42c885a30b3e0bbc70b82ed028e0d2435586e704b616a405486530cae172c2df84fd084e2a2c27a860909ba0cb2054c1390f7e1f04746829f068a123406c817b02a60abc32d902f1f563d2405483bf074236dc53e838f1c55096e2be829b04b50d2641e86991d1a108c14f834588b2116c1b68a8e85df124c54582ef093a0cb62b08a8885df164476386090ca61a6c14c84f9084d0bb618581a51c150a16083829b025a2a1c142850915150a1674588fe825b061411e80d1001604b40838139163504b6083823d0016034469d8285053e04b411c859103a22c6c4ef8b2f0af60db422c85850f3e1b9c41e86990532109427c8b2a850b3a346448652850303f443a423d820e08f20e8c10703a208f6068829b0946041c50741d1820e0344005829b050a2a2c79d85910ac641042bf86e70d3220f411e828102960a7c1538f3b053213e40e88a830ae60db422c8424850b0a84140cc2b107a0bb2138c1391baa404a108ce97134d079e2be828281a3100c06840d383aa2a64069816e80eb02ec060807480b7016c25c867083a32a6c547827102dd067677c852080eb15ec7c6807482fb03f428c4177899a0d0a0a1c10702dd03460a180d10802002c0bf817703ea041c256812d0272227a0bbc17711523dc443c4177889a1d6c459887f0c9a08e409c868d1fc238fa0a1c0d10802002c0a1844d020e1d6c0bb857308e20db414f817f116621fc326813903a105de0bf88ca8287050c14f86c302fe22aa0a1c17f113e22a443c88ab027211c474686531dfe40dc0a1901282df1fb432641439e4a1c5c0ca40d18802002c14d80d10286348c5418885151e283c07e857308e20db411c813920260a7c76b414388022a6454681f5156a2864326857308e20db409c868d053e3d2a068c29b03f6162c0688a99151a07d450c87d1111a10fc09c83d31b8226d4346869502ee05f434b85c30b92109c21183b104ae0eac1c38a6281a316a42c5855f0286221c394888510e610fc09c83d3020e0fa44da868d0d2a3adc34b85c30b92109c21184290762095c22f8387007e03441a2414381fa067425f8599017f1d6c507400b8536002c05f816f02863ce40cec19d03ce11344428a0f151a03f47b841e78b1612ec77f874303cd06765478349111e11346f841438806050a0b7c1430806205c0988f3902de067407e80c3025a12b20cec16f0286100c79c800b102e04c40bf8c85089a22ac096887882df02fc2d2814308060ffc40b846905363ce400583db069206742bd8a3505920a2c0b741f581fa3c820b7c10d03ea3d8c059816f1736020c4078f20833b0434160828514b2383c2188f2082ab16445c7414382aa15ec2bb855d017e0a6c00582111e7206742c58f390b4a112437b8fe1050218e422c88b1026238640a142818b16386452c421182aa15ec05f800b1e7215dc0ce858b1c02084477a8a3e842305542bd8e01017e002c79c8577033a162c77a81550af602fc0058f390aee06745968b2913be175448f419d833a29745978e010b223bd20cec349033a1644263419d889238620aac0bf05363ce4005815506923ce40ce8a5d05de2cba0cec4c70b221dfc0c28a8e833303f4061415582aa06642d283db033a0d920f3c1e71431067614d800b017e11642c5804b0422067415186390a4e06146678b2c833b162c02584bb1dfe079a0ccc1990536002c02e8742833316941ed815506ca11643d686fb00161d0a0aac00b0262067422c815503321d0c14d8449089a2a1437d835f1f5e3912119c449089a2cba0ccc0bf1e72131c0aa829b1e72066479c800b0b2208e477a846282ab02fc14d8f390502)) (q (ReplayFast.packedGroup 6 0x2c9a1e7c44d0892247a1e4c44d020e347a1dfc3bf12ca142c4b743bf8a1a144c55f43bd88e20b3a1dac50d1c8d0ece2b18237020240d21d0c2371de9014606e805085770aec33e439b889e245a1cac46d09210ace159826c84d7087413543898aa6383215ec575057a11dc1b643878a160d644cc4385969628d21bdc4510b4d0d862278afa86bf388c496435b9cb2058a1abc00b04310d3e0118e3084e3110c138434ba046199428d43498b1616345b743458c9236220e8c2a71cc2116c09c81d10e110cb621f83d31bae404a193cf1f1cf50c8e538818515a1064623a819085e30a7c2b9877085df110c2278ab885db1124511425788f6095a15bc48101950abe15782b707020dec6ec42b79d320e246ee42af9bbe3a9c1c28e9a85330ad47a78294839f08c40e1c3ad0385029e06e80a6802f005c0e74075802e01d20e1c01703850a5600b82b68183005c0604291802e210a142c0171df9032e00b80ca8067005c01941ef89e212ec3738eff119104b628881b30259010679c804083a711ec1c541438dce039678f8e96808301042fc80e5159224344e48cff1599039607280410bf2050c0e940e581ca287a0a1c1431396243c67f8ad683a72b4c0e0816e81cb0394020806d144a288447684e307a6289c0e985f91351074e0d88495046e346463a40418082287c5648239121a06c41d48acc8083039403680411a76074c0f78ad3121e06c4320850915ad07be0f780bd0812220a0f7c18502fe102444941d3944a23b40d88cbb14510106072856b0ab2010422a8f3d1cda0a741678191802e1a4c23b88428317308c3d285d0822b10fc1e98101083e34ba072c18b01ca2b1450f8ac9159e259c09c81b30472066c30c8357159503960c580e500da045469d819115a62b644b48511097640dc2fc8eb5139506460c58143144a28ac4aa851103a5062e11680e581ca287c5378ac502722b142218acf159201b456685091a5a07bc6ca8aca81cb03941e7818b1a462b620c5c43f02d21424142416980da064208ac04108aa03940b4844d00da0a14284818b15b20454820428599a62bc20c5c3d30272041c326868d0d2e108c22c849082d32b4c574843f03821d6a072cd23145501060728041157e287455b8abb092e1424116828512c90106072804115922b342fc890d19fe2722072c0e51572287455b8abb157e242c284843f00da12ec77f8c2281cb03940208a6f081222446818471030e2b1a020c0e5008205a414c8ad682d30c1c287844b055e0a542718aec80832b4c1e98ae70082340a072c0e5156e2ae41e98abb143a01b4277871708b22afc284832681cb03945698ac51bce112c69a8ad681cb0bb4036844105de143c0728acd159e0d6427d85bf05e22b2c38b845902d21082072c2910e2e116428780e50e2e1164220806d031637b4570429187a60c1c287844100da0c8c1ac849701ca16b422c86b30b360dcc34b85890aba3644282829108b90c8e0368f1715d90bc60368d2c85df1104176806d15922ba41e98ae70a160d646b68ecd08b21c5c572856109361a2450342ed944a288450f83070a1e34a2157cdc901c90a66183844b1a690a560368f16850b06cc08382be84fb11ac1b942578ae60b22036c5910b1a28a200bcb4d002d00de291852d0ba5005e0368cab04ae00dc03680170eee09962b18e8e802f01b412b8037023a1f5c3cb840f002e1b0c3f4855f00d7040425f4017806e005c14f82b50fd2157c794845900d6316c3ec425780da1cac201806d0e96095c3eb406d87fe101c3a5882700da095e2228cd280db0604396406b80da337a010c123023e2dfa00bc0171346101c01040698a164102010c0370e8201a40d887dd09ba008400b827d195600dc12b87df0ac240f400b8037004201ac3cb826504ae0a8c33e87e880d7008401b825700d60a1414f82770aea1fa41518796850b005c010827d195600dc12b87df03e3158481e4069802e008413e8cab006e1d0403484dd0fba3d0c65d87e080d300dc65587df1e4a1b9c78f8bf90499008601b806900422d343f241e78a1e0d3a034c1f1002d00860f38017804201a43968407002d01a600b8069080e1cf2034c735002e008420383ff0e723ac43a54021823a0a1200bc06901ee1cd46558021002e1f5c087875b088a100c3a5406980d204bc407872a850b1ffc41242578f7a13943e582570fa613a439f87c9033608e43c8425b88862ff212bc4ed0f7908fe66b82490a5e14d463c423d857a374a0e1c2b70dc505660ac8484829b05340a5800282b3054c0a58db8816b01340e1807f016a2ef40cb903e801b3da4006815883df410437b85270d2e108c0c280e8839f0f7470d41c3809a065c27481c283070e8c1d383a11d6505ee1918521061504b622681071621040e75a8eb91941034e2268cec81a30e640e78394815302a45898513133502a6288850f12f502766f1899b0a1a2db204bc1b11a36308a020c4591d99002e06880a90016010404b809d14b635345968b490272041c73d81830c7a27e434b8fe10af605ea020c041013b061404b4041801603440968d3b012e07ec020840902fe22b2020c041147e295c08388f5013a139c52a409d892a03c418284ed14450106020840905e1010609c83d3020e39ec0bc863d0c8a1a5c7f085bb0b7a1bfc2118e4507620fac1d583850082) (ReplayFast.packedGroup 6 0xee614e836a85af166416b438987122be41dc448d88ae0a7473c43b98f3e16442c68fb1190900de01b879f020e36321c4caf905af334c6c940c5818a41046698dee85ab13a420742d181923c320cfc5510a96067a135c51509360ee2114c4e9014b1374052419d81de05ea052c22d033a02940348e4b07120c2a0cec0a500d20c2c2a282d30a96156c2a8826b1cf902962be80a5081e08a40ce82311ea604ba114c0a500d215f424c40a585aa3be46c7819d00d208c41148f5303ae0294168826c814b0bec05380690ab60b5c1b582b5028e015c052841b0806123216acef91b1e067417d806904f20b4c16a8e5f014e01a42ad836b1a7a08a40a380570132075c052848b08762fbc246449984f2103a249cd231219123624985610afe1b9c347848c892706543ad8b3a891b056470f40a58abe3c64373868f01490f5e15a82d680d3137424c8d8b091a0f5c4e889e50b1a01a2246c015045a137424c8d8b091a113c2bf86e71b2640dc249448d922e12344b94499987e0f5c669449389762ff42c68a42883f16043738f1f1ab2357420f852f208112460d58c50891b06ac61e426f91ca24bc49988d700aa23ca052c42904de364c05289750a16263a242c50f0a22251a241c50f0a22234a240c8db0a26246a23fce4d1cc50d36227834c88fb0f541cb447995022ac41ac8a9888db08045e0421380a6084a0f3c8f111ea079c477432999ba3b0a15cc2d705720ca4142446b8886113448e426f9b26144c28680a5160902d62268b3c80fb02d4137807c85bb0b745b841c5838a0dda214d0410afe0d16214844d068a1b9a137ce1d04dd11a606e80a082e705cc7ac42e3889a0b8a232caf115820d6456c4461967a2ce428a8b4085f3155417c41fd8996294c5ea859b03f9117622e84611665118e22684431645118618083051625117618183051601112e3b781e90f7110de0c0817f15450dee45e818511190dae2ca837a815b0dac22980ad006510c619c8e76885705740f9442388e611bc142415982b230621f5c42307d60ce419e8eae88473ab46c1833b1d55000e1728c190672370c6fd8002884300bc18d44179b9a0dca1fac4a1061505660ac81dd08410fae6c283371b0d0f666b38e8106763a121b6cd631aca0cdc6b0418981aa0622009c01306da0fd46be42f98aa60be21dcc1e908950db65fa83371aed06460c88490868b3b6c21842e388862c92166c44f088628c213ec57504f90a8622684431639052e2ba836c808739140a59012802b010c201801484bf110c4f540438086097c69189de84cb348c4a4425f808606141dc422584723302108c58d0f3d05f608389848287113422e40c39d2e2492051c5810dce40dc35a80a28087158c0a185810dca19243738f1f008608dc108817d1d2e13744928b37018637f414f822482fb158c2c086e71e3e3a5c0be42118286010c2b185810dce3c7c74b81851655050e0218d231515039629883ea8087005402185630b021b9c07281850806158c2c086f10b9e0b3451f4043802a010c201805d0b1a158c2bf86e71e3e05941504043802a100c12f85630086084417185810dca3adc0a18a83150a09946dd421189ba1b8c14f8c3f0ac62a2447f858103960d14372404384be002c02184531cf2158c2c086e70dca3c7c75b82e307b216cc61382111c0d0f6674b826485c7108c5524265951e137412a425f802a100c02e858d0ac6160482086e70a123c7c1324043802a100c2b184170b1a005408e8af92082142c75a86e50dda16dc3738f1f0ac630f4787804309ba348c11b86490b1a1fac48b8afd07b208ec0d3849b1a321324171825e882f158c2c68af905be410220ac7031b7a1c021f1c9891ab224a21eccafd0396245a16fcd231a7d0a8674b896084cb3a5c54342638b1a10aa112c6c3167d076e17d8d34802b00540ed886f02fe27120edc01504ca222c43e82a1018505f65988925020706c45f04015802a040c6918868820705fc00a80fd1836269a061c5632079005600a81db044a05f42b1857f0dce3c7c78784dd032a040c3a88659018505f62b1857f0dce3c7c0be8f0e844b15f420741db89d200520d4c1db044a1b8a00ac5630afe1b9c78f80150e923c3a00ac01503510916224879e802b158c2bf86e70d6a1e642d686c50a121b94324883d1e3e16348208cf901ce00520d4c5630afe1b9c78f86b5048a06a43cc42458ea222220d4c1b11e1e03f442740e78a123ad4372858d0ac608dc1f19040802b011c38184970b1a158c11b8f0f03521ab413182df01ce005421b8c1507b2105420b87011d46091215bc483056d10ae2868f36872b22dc215419788a20e52024c1970091001e06a800686d7114c1b5445f80822baa225c58d0a0504ee288813a800b05840024049803a012221cc5910c810bce22582f285fb0bf424c84aa86a30d4428488b7136e135a01bc79f006e36321f1c497173e0f8c21c445d88922caa222c443089e2c1221fc14b06e1040e28a81028427084c3d84435820e300477a443188862bda217c44d1a2910a62268ce6884b120c33c44238892334c5474421942a37ca1b0c44d06c1107e224844f13a5106e226844f16050ff6226844913bd0fee227844912310fb61f6894d0a12253a1f6c50d0a2227f21eecde11302143459843d7889a113c4e8439b889a0e6a1e8c449089a)))) (q (q (q (ReplayFast.packedGroup 6 0xe047698e82827704ec05b8c8b191a050c73f834302ee134406e8dd102a63824077852082873a1419e80df1acd04ee06f83d88207054c70440978ad6340c35c837680bb080c624863680ab0aec065404b887634ec2ca805d00aa0f44061804b18aa059c1e7805d00aa0f44061804b07fa040c321859b0ba2138c2174055827610ec0d1804b0df634ec2ca8caf06b6025c119805d07fa050c02a86531dfe35641e741a3827610ec69d859509160a6c1ad86fb012e07cc119413b80ba139c00a804a812f025c1e884dd087634ec2748256812f0174061804b09c610bc2cc86fb012e0f3a02ecd3b03460f442ca843b00ba315409d804a834734ec2ca843b00ba122a09dcf43079d01760b3805d085e0f3c0d581a307a212542e8813b0d7a17240d741a380ba10bc10486e7034508261e781ab0b3217d478f8209035f054c12641a39e4a139c025405d8346017414d81af0bf208ca0d7c6fb06b606bc1e884df009607ce5e881ab079d06be37d823906b60df40a141a3885a059e005835a8293183c03d409981fa214a01fc09900f619440fb400f801e082c00787050a960de40fd830b061e1b840d1822b04a2019410781af00f600fc307828f05ce059c158400f8a96167c2ca81fb09560864185800f0dc20264129828d04560524215829f031e40e467181f309fe018c13444ab93ee12e42ce839c828b12ac5b38145030a2ab2255c4ab053e05145568a6505461b0c5bb44ab9672299473d863d1fc23a340988139102e2d52072c5bd01c905165b984ab14ca14340f48145035625020a2c43918a6408c0a88144895708b44cf44a989ce0102252c10713cd128e5918b0706022b6224ccea91b020cec75244859a9e24f40d5899a89071ebc1d844818d1e3c7c77582d7889a0b5a1a0c2a7068104f60d58203027a388a225c50b12f1010e2e485cb008511068118a2c806706ec0dc80328333162c0cc8c00844308844a8443f95de2bd428a8af0884313742748b4a883f234448281ab12c5033e067808088372d544f881cb12611056220819e87f7006c21042e5889a214a0a6cc19029a0cec17243d794f605fc44c43c59c2634c419c8e1084df112c420414d829a2f646ff407584de01d40eb43b9894206e418543a18b2a114c657426f8af609ba024c6a50092075a073c10701ce3c1c326426b8a1a09aa189c58b0b1e2d42060c30f062603021cdc10716790e1e083892686e3041c4c3436985360f5a1adc449089a25fa16fc1b105bd0c4618281fc85bf06cc46e426d8ade15641ad826c853306cc0d8884a84df090413942658a2206cc65c41fd83fa14ac29686bb0961096e7388e7306760db2122c1391455027e04f83111dbd07be1d68298832300c462c40fb837e0552073c13906e1030e00a80c30a1216340c881ef0ac603ec67f80e7123d07be0c880c30a121634691824513bd064616f82650322030c0f78cff04b624a406180e703df14242c681ef1d16238a0f7c44d03dd099606185090b1a09bc51b82650ac608dc07d8ef512fd09be16f83bd0186096c284858d146e26241d08952818716143738f1f04de040c06143619a46261212dc22d04b509be69189e484b7096c78c86e71e3e162c6aa826f1dd613c4224897e84df129c1f68e971bc1096e16f81971e321b9c41e84a706c209bc12d81390c2e0fb2137c5a91df609ba1b0cf190dce20f42af85a90b160d842218be90e8614244ae436192b2293c693826e832f065c3498455046203441b4828484bf112412f4345888611244c54307887e193216fc2df006e06946888509187a276216fc037034a264a108c6e71e3e20f40214037806e01a41b082df04220f1216fc03700d20b7a13ec00b0539028e1aa8414806f028c01b8af9068909862c685090f3d00de1308307070e166420d827d006d0e1e0518345868a3a2c6428107122d0d162848cd315fd0c1e05183070b320d12183cf190dce1a3c78f87430a122bfc16bc107049a12a44ee40a3889e143c74580a3060e23c42c8879e8527356c3cf426182aa0052051c0a30a4a148c60f42438e8606646424229820e32120c8c4550321079e3878292833f16341c34155845a079c2fc8261048601a4114819f07f60552114c2291d15055651b88cf02aa2332114c22918ae1212121c1e70bf201a41308b0b0486067c47b815511cd090e0348b0b0486158c4ea894d1dca26cc2898438848701a417b8b0b2082107c121426183ce37b4034857d07fe13ba121c59112b5079e0f382d704c2090c1c4cd2312510b5e0f3806907c1079e16b838903ce1d0c74583fa83cf0e2416b850f1e321b9c78f855f07720e6c73d81e6873706c41c1438985ae01a4585874305bf0b7c1e242d79e321b9c78f840305ae0e242af839b077204040358c6f036223ba1dcca2f1df6245a1cdc8771cf6226a1c4c2d70a1e0d16745839b0e850b5e201806906c21d247b8887b1a4a2902121c50f1d1508a60818484833f120c24040c584861d8a034c4dd00d102c62b08c428157290c2858a2e80d30b5c72580ab0afa08a414580690016156c72483450af6067a055c2d70016100c0558e791e72115a055c40315f2031411482d708062be40558e4b00160964034857b1c920d142a98277053e02c21a2c30b045e1be2055c0ab0a16334c54542d78712156c11483b905ae00de2c28345006d) (ReplayFast.packedGroup 6 0x5fc204889481df03bc11681be81df03b407790230c7a1924081827b03823204701410381da117c4e689130682138c57240ef922606ac116896a81db117c57481c11ee1038628a8c9481b717b44fc40b184f60da2052c2011c6500fe052803f09da296a01fc03f09ca029201fca570ac2029405884e9007e2952058c5810dce3c7c057c9bb001102ae2c38e14814b0294053c04b19a60022052ca5b09ce029452d85850dce02ac0538a548157041c00440a7807e1b52052c4e31446295447a8a57092a0024182810701e100fe0d888f4807b06c442d400581b600f426e8005014a00fc2228069034a029c3a18bd119a602aa01fc03f000a029401e844500d20694057801502960a7c6698a431dda2c82057c03d000a01a4052803f034a0e2c61e8a00814f334c59d80b1148d029601e800500d206946a480050afe1b9c78f858d007a01a40d2842900ff0e0c81180aa800b02bc052803d09ce37ac26e814509d2001449389151262250c201830110b603fc0764005815e139c05284dd00fe13a401e80051a7a03840778b23159e0d6420188a903ea043405340ef815e13a427384dd028a029401e80e10a16145424d80ef15b21194122850081df13a427380af007a038420183010a16139c6f581f5047d03b61ac8e531716112a070cb5915e22cf41808107065a29a2002c0051562100c0bf88c6800b142c6f58145033e128c0028b22815f00f42738b01020e139c01e8b01015e2c1a052c4e7007a02945838b01020e02be0b78a38814b0294273865916820c042738b4116ba041c1968a6c814f01cc69c40a589ce13a456c8acf020e05bc51540498602064a019c4b905f200ca01fc03f0846012401f84e701c201fc27483f308060a2c24c83d680ff13a42018774807f00f46e6855b0126006404780af09d201fc052800b06ae00fc07740a5807a3734273847109d202943f780191ab600a426e81bd00d220e442487f9108203b43ea40a5845a023c00c8029037a029440d87f910821d74248876e8093012426e84e709d211c4057801900fe02ec015802908b200f42ad81d70292029c0348f5b1c72002c077c48f0b4d029e41c88490a2a2102024c0e10846139c2378473052203bc26e8145007a3734243804907e600042608ea11d3e060c05384788093137401e8048814f023406c80a71bb60e043fb8179189d03be21184e71c85012610e804881c313a401e8dcd00d20384174803e81c30384239846f0521038601e806905d2084c07084dd09723cd47138659007a15f46e68e4301dd038626e803d00d23cd471380e11b9a123c01e80690972156c17482130d9203ba070c47508ee0a12050c1e31dc5014e4f189231ab2260a01ec2cf08aa156c02980a106d6169c2a5800f0616038401e40a1859e1154005803d020603741db80a1003e036c7c04103859e036c1b3405380a612e476f40538206115410b8052820711542ad85a7001e014a077c2af00260efc1778743158503b628a85650a16105479982a314a1036e228820c80a712e41ce805308d1034677288cd0366239a066c8e1127e06ac4ce40078532001a02cc8d9030a107a01ec39901ba0342006c55b1de500260068009164d003648f81b1147e08e41d48b2a8013139c596800d13be158c004897f147e20542c086e7107a0c541168a84801b28fc0068a8516562cb4025803d165e1d0c35884f300b100f60068a85165a00f409f84dd0cfa2ca414f81f0807b2cac2c68b2d009641042b08b2909ba00f202cc2a3058500f65938e8b123d0036004822d12fd002651f81fb0012247c11c8d5d0c86166c27184e71a822ca2004cb2d146e2c9c26e8b290ac216043738f1f1c46247a003c85f0356215a002c107047d000674280d900023a0c00383ab02c202340028e0901b61ff471a40079d0e0fcc006800700120f643688dd0800f3a1c1f98e8100023a0c00280071c1100361f98e8100023a0c0028e09066a001e75e80ed1c69000601e80591d0a00047438489074a03641bc8007024d00060668e85000239fc19b83a301b2036c0068e3481db3bc460640599d0a000473f80db0832359c78a85d9000f000473f8f831f3a0ebc74083f31d0e001470480db000d0006076800100120162076c38f007b3744004c0050205001e75f8e34800b0014201810c800b0014203810c800b32040038e7f081e04a46b38005000e39fc0048e84800b00f406a80db00ee178c29d8e85000a18ac7434007800e148202cc6f91ba1001e71a83fb00b23a04076840f0252359c0038e8481db322c646856d096a03ba02cc0591916323433382eb062e0de408f8e4f0a4200b40768e3502161274633410b85d6036c5a5830d1c4e3a0c064839f1d0e19d420e85fb16120d8c0fc810a823f01643fa400980020cdc19e8e810012359a06dc11d0002036c6b38e35023e191c70440db80de088a066c3f31d0100360ae800c800b0fcc0028e808003037c0008e811ace3a14002c0071c6900061f980050001019e1a383f707e2099a002ce8509123a1a000c0011d023a1c74283a5027603341e680671d0a0e9409d86850d023f241f3800480033a1474383a50286374406d81671ace3a1409d80cd0446018434286811fd60014000807682cf04ec74280cd0799050e7428e87074a04ec06680871c6a018c0b585f1055a1a0420883c706f2)) (q (ReplayFast.packedGroup 6 0x4a060c08b0182066c02084ed16b22d3c49883ff1a9a32f20dec59b19b224c20cdc4e909522b620a8c23908d90306060819b045a054426e8ad50ac215f44b4858101de1b9c0d58f1f204628820cdc0c109d205460a881e3045a28dc1a288d7197a263a0a8c00507fe0102060c1bd0082066c52584e5149a15840608150833708e40f18d23123a13940d8819b163d07ce691897c83c7348c58e41bd89d2001419141719a462c820a8c5810dce3c7c81181419a4628f209ec5810dce3c7c8118a4f1db628c2060c1b111e502360a88206811702340458b5c811b348c592408b89ce2d44592808b05c624cc2768adb060a039408084091169022e592810705c62d7475880e9190a16042cb84810dcd022622985a6810f061c004403d83ea003402588c70b1a021c461850909fa172401e824c810f0b54006c005118600f400288c3001a227446382f3115100360bb81f5001a218c454844d118e143464c400d83ea11540448087111a0a6c086808b0b2a0dac006808c8117021c4468089116604e4045800d1de60236461803d17e5022e3878bf0811307d40bb88c7000a230c24b8509034a0afa043c17704720b2c14582cb115200e40868435000a231c28488c2810b021c04280890e063224363408981121b9c0604089907a0502043c087011220bc00281851045022609e808501121b1c81b8f190b0220d42b081f28113021409e808d0eaa137441a84e1010e0224045883d052e1e9a046c087011a022c2838835000a0614416413d827a021404382cb002a055e0028028827b0304373883d02ad03062c28084810f021404381710182080c0de40c1810a078c04380c1018604f478c85f91089078e0b8808503c607e4101c085010e3c640b880c10bf220d20fcc1b103660304116873a82e3021c0b8808483e713743aa41e38186021c0dec7850ac61604042417189ba3c943aa41578d821e9a043c6e7107a1b042f98089010e0ec43ce41418d821eca09ec7990bfa1c0a060c0851a461f02042c157027a0214060814103c600220a0c1bd10221f140c3873081831024060413d827a05040b887ba828305c4734803f018205c40428793030e05020b8c1f30112021c0fc8e6902e200220fcc13d0112021c0b8880c83e706140428089010e1b0432b85bb07621f020b8c4830d81055e20080c0827b0214044808b027a1ecc3e782970ca63bfc0c28823000a20bc6118756827b055c2c58089010e1b0409e87a70a120dfc3ce413d82ae1b040428793000a04f20abc0c1011a022c0ab414188121c9a058c5b9063d02160428401010a050441f870301621b2a0a0c005106102160468089010a05040b8881910121bfc35085c3010e0ec2058c5cb016105c62048171037a078e0c0872e837b041c388417188121cc43fd81010f4227cc3604141810a20a4408840900121ccc0808710810b0214060808d01160504416803f10461b040abc6550b72141c27187548283023404581410f6611243a984e70f4d05060a084490f0d05062738089010e05041d086c10cae16ec1d883dc828308b417b40c19012022404383b10c0e3f84058c6c10f6d02160448087018202143db86c10cae16ec1d88808810b0214058814103a61dca0a0c0850812021c04586c10caa04dc1ba818109ce1cda058c18108121c9c36086531dfe3564391408588920224043808502ae02c430540858ad6021407e81070e5e1d9413f829b057102c63488eff1e1e092429a83e90ef602c43b240c18112021c41480c10ed602c41d087810fe2113c33684090e65030606080890116314c01f40c183561d32026c593009a07da05fc25b06da0cf421840a19212061449c4039886e0dea014c5750142208401c859302e200e401483ad047a0a1424640558cfa164c15a827d091600a401c80bf047a0eb41488e370dfa015205fc039014202fc15a85750b2609f4245882108ad02fe2ba830b0aa60aec26e827703ae2ef41fa40a189ba13a41d6830d0062007c05f849f061606f40058593091608f40178039084201560a08c0508ad00e6014805501ba00a411e83ad0aea156c1488f3906e602841cb84b501820fbc65940298bf230242ba81e300521ed401c8c1a8053302401487c7030a204a014c5751812078c26e80290f861f341128794805315d460481e309ba00a409ec185007d00a60478029024e20143a38561027a310c3b381a503e3002c72441e389ce206c3dc81271015070627e8ee70b9208e412688fb0356257a0d7c8d90302001a0d1c0fd1e5d067e08088028327104c6be40979e12087c04b410982120c320c1c2370c963c3a0bcc49504c905860bb813b09ce21ec2768161028501561d6823d00a905de43f8d2310f105c600584570915059e0258bfc82c321e4182844d01e3041c072c1b1049a03c407286448287225c43a814301da072409d414389ce050a0a4c1b10275050e44c8d23112103fe28784470435026607f809882770b94426814310b616443cf813b0292215a0a1c4ed023e050c429414b8366144421c41498a1221620a1c13b10ae0c1469a8858827f0c041e4413b89ce216c69188528253001c811407d8d5e11f2026c04d00f9031e0b880c6824f041c1e9813904e2365c18e411f81de1004077891108120604428410b89ce03b2081c00501d903be249891481db289407680ef14ea) (ReplayFast.packedGroup 6 0x156c2ac84ee815f096406f85e880db01b420080ae80db02c403680e1028501b605c806d15aa2b2c080816f144d01b605784e7017201b40588adf030a29da036c0ed015e138c08f80af017201b456f8acb025a03fc4b683a1157902e605c822d01b502e605d8565017203bc057811f09ce03b40d88cbd14f2325451440ef815e139c076811f017612f428a8e57145206c41a540bb815e042c05d8af3017201b428484cb0b36336408f40db823e02bc27380af017201b407681bf036205e44b38c810b0e380c08080da81c3102405740db8812050a05dc4a9015d02e62cc80af09ce03b405c811f19b206c435e85c9049a0bb42068280817302bc27380ed0472047c2cc8cd90362211a058c4e3015f02bc05880b9020601b42c286e7017613c205cc0af01720014058c04b015e02c403685850dce13c406d850d1a46259a06dcd23159902c6058800f01d902c6057806d0b0a1b9c81b80b1097602ee2848481159902c605880ae817303b4058cf4301dd02be057800515c611240588971023e06ac51584390a1a2bc2058c00f015f2bc40768509159e05a45154041815e129c058804100960c1404880f111f102c6203806909da2da40c0803c815f0024057806908122cf2057c181114d02b60d888f880a3055c028409b801239ec01f406980d2009c06d80690096334a044c5970f5501fe2c8852f0b1a3ec4124407b80961e7a034c3bd006e06947348069064a01ea034c037034a01a400282f70f5501ee81182cc80d3009c002806904fa26aa034c0510ae639b415e829080ab00dc0d285850dce3c7c03f4051804e0052027c49509362db2013c22d004e055c04d81ce8067067428682c71249009e0198f390b52009c19a80c10b1e161411686e71e3e012421e84f11a460f72024c8d9015d00ce1ff8026805308b407d40278bf2013c0828571075a0ddc1188294802f0fb461f83dc80230a8c767400f800608b400884b9000a003c02a8014801f000c002822d09ba139c00880e109860a0c007400389ce08b400884dd000a000c028400f80520002001c005045a139c0078011097212dc0dc81bb034a13a426e8027002e0d5400181451a8a390401986430b9216e427e804900f601a45b4844b161901ee58c850b16f101a6034844b01122a02034c185156101265348a6d089628e2019d02314d229b451c844b0a1602c2001cb4b06aa06942ad85850dce3c7c34c80af048e09348118535046a14a407b834d06ba04f42e28175084e02dc220813119e607940014027804e00ac05c80bb040e0b140198c8f046a09d2019c1450f72212442080890fa9005e11684e7001e00440d284e909ba005c11a824100660c84647804916322bd409f8b408093051412386430b6e01a421f851508c2012458b40698aca131424d8ab1069629a200bc4dd002212e40dc86a5096e06ec274855b002e0ba403d400f815a00440d28069001e12e425b81b90376156c6478235002e023c04a839681c312e402a40ad89ce0044034800f097212dc0dc81bb034a00142ad80e1015a015453640ad8f7216a470b8017148a02b411a81eb14a1038626e84e7028a01a411680110972069481186430c7a16dc75b80e11562126c08885650a2a34ac3d180f9898a116407c4111800a015455a40e189ce00440d284dd028a01a425c8005030a2da4044805516d502262b280e080d3139c116801109ba0014028c4c30506000400a802980d20282008c029001e13a426e855b0022014401684a107ea1b8400583571ef202240d08147036e05ec0a6405183e200460288029001e13a4116855b002204441dc830b093e05cc2a285530aa2080c31a417382220c2c2a285530aa20ee4116801100a2137412c8a3502e609da088c00b00520e4c007848a81b70024033c18503a900462738051045a005408882c109d21b44014800f09ba156c2e682150e2a169c1c882831d263a5423f8e91002235d2028c00b18660eb421282908053014426e822d000a156c00580291c96096406d830b0aa2152c2a985a704ea115c11382d11952394403382090611036e725800b1c92037437c405189ce08b4141805080d3051406d81cb030a271a028c4dd09d217340288f5509d2001403484e709ba000406d81d9000205140e589cf13b60f0c0c941d980d20014273822d0141014627484dd07720764273822d0506083c36880690002051402882170396273c2528ba4842f047c1c38ba4841f0ee40f841d591fe075454384e7041e0054546420f841e086447f81d500522a1a107c20f151a2a3c10b81a517a2283a10bc21900122a3c111845b150611641078a8d042e089400a8a870af601a427484530591089610b8a8f1516083c546858b0432012c5448f25198e1b9a111c20f151a2a3c10b825500bd083e47f84e7150e07560d882230432083c0ea42238b0a1b9c78f9023141d086647f8005150e06c42008a8d0b0a1b9c35a8005150e1e64545421789ba2a1c50784e3151a16143738f1f204606c447f4213875a0a42107c18100110676467809111a905de0f28f53061504a60948176809b153c0268c6a82b3156c0ce414d829a056408f4085810a1afa106c0850d4d082e042843284130dbc51a4207988e075a101c0c905a20cc47b041eb820e07ac1254135826a1c5a0fcc1f9030205fc54841f9910e0614456419b8b0e))) (q (q (ReplayFast.packedGroup 6 0x2982032c00d15520a8c09c8b3300bf041c18e405388aa0082028ca0514d20a9c5bc404581322e8200ec01d018900ee00e8162806700741b54031803a3cf2014c01d03cd009e00e8ec0804300747794017803a169a00ac015000a003c00b849d00d2161402580a71a4600846f7892502ca2352011c4530019005e00a84dd002a003c0028023061606940348d730afe1b9c78f8027014e2f8400b88e8804f01a46b9857f014e008669180208047005400282fb014e003c0348e411ae615fc373868f000a012c3cf80330042041c6bc40218dce3c7c029802113ca098c4a440218dda16dc3738f1f00d2072c1f183c11ab20a240be401784c6233200ac0c3002e00540104017802e030c01380290dce3c7c3a48ecb004500a678c80ea802f00c41168029002e009c0618349032e01ea010c9e100423b2a018c0c3080600c401d89e100423ac201dc02701860a84189822d002e2e3a018c0c313ea30fc00440239e1e2782009c01300d9003601d8005008a00340118b4e801b00ec006804500621034498404989ca01b2018c049036200c400680450076102c2318b23062201b2018c045009201440184023881a00360118045007610040064059860a01b2022c069008a1614045821102810146002803a80470124011805102fe2a62028c03b090e03a4034808b0b163c6473a86e700a2120451e40518076348c0028b1c8093100401dc02303f21024011803b153201160118d2303a900ee0c28b490b0a011401d808a808b01442c286e7168e2d0c2848167007d00ee108803e806300ec5a74023808a012401180310b0a08b44c586e71e3e24ac711803e809308b40118031004e022c00280490b0a1b9c78f8d5506be292a024c98d12b23bec46b4045890e008c0188027008a012c1494045804600c40b8850d045a07ca011c409021a008c13d856f09ce13b4271806d018e011407e80491a6201cc496891d04ba23ca024c6d105fd0116457816104ba227a01dc50916b100c61168031028a26440118a5100762d3c0ab8005011635341358b58807700c40a289910a2206cc81181bd0c8500c64c88a51006200145a785110366408c321863d026e3f845ac81e91e02023421c403194a2353426e814b169d008e0118031007627c45a78463164608dc022822d1321011608385110366092c2e480451a120302022c305079100ee01180c303c5008e0118031000a3534116899113e22c8c01d808b09d2159c036810713e208dc4988f0f079206ac32186451e8e16dc2de84dd07d2051420d853103c20ce4264403b9036073a011c0270116157c2c5822d000a00ec61e8f1903e606ac01186e68077097c4a583cb13dd00c6200840909da01b401d89eb001208dc1e48305006100ee0c084ed00da227c435823707920c1427388ae8063139c5a1402391ae24bc00282631255005612780148043041c4f0401d8042007402c80450a72150413982d30af100860118021023a0494091810d17d5008608e815b170a04340104023803a01642ad8023007601240188b98809316842ad85590dc20d4c11686d1090a0e7407d403b803a071c02c8559007609e42038c6905d22e62011c059003a071c2ac806f004600ec13c812f1eda31a201dc03d0276077c2c24023803a01642ad8023185200c613c822d000d008e06a803b008a13540f68459003a01642fc824f0596156c2a0855902ba04647d58eef0c2a177c0c48077090e0cd4116840f090a03346318d9a803b016402284bd0ab615640118231037e3c8c0e184e500920b4c1438403003a017c066855b0ab212142c5803080bf31ec60e8c6d190631841d385ea8063156c00b807a803b0164169806d0ab606fc022855907760bd426a801d00620c6c05f83eb090a034406682a70186256c0d588f680930114272806d00b208c479181c30ab6008c0df853d0a7215646348ccd090a033478c86e71e3e012426d8cc505ea0cec5cc404980b2156c01181bf0ab231a4242815507e6334416784890091016602c802300bd01860ee800080bf0d3c2ac82830ab606fc6348485083e03440348df5019a0a9465f4059869e150402c821f043a09d202cc0231c7238bc1fc805f080601842ad81bf0dd201645e1812b02a62fca02cc4030ab60162030c55b037e0164634405f8ab606fc2ac805e808b01142ad855906a613ba022c0b1008a1564011855b037e017e07a8f770516048400340458046156c2ac8231037e011401381c3090a024c1378c64808b1564058855b004606fc022803d090a2e340928d04808b008c2ac855b037e03ec1bc8045171a31ec634806109de035c1698c83066a02ec6364045804602bc05880b90ab6033469080b1049e02bc022806500020acc02f4065815e14e42a0866080bf008c2ad80070abe03ec16581dd00ca017c161816d039a1884817806b055501960ee803b039a18947c386770bb216842ad855909de30bc19a8285065601e41978cf6808b156c01180fb06f215645c8806509de2eac5d9833501b2011404240bb82be021205cc5590ab606fc1438b9918d2000424280d1000e077406183b3124102c62ad8559080e13ba057c023015e2f1410e855b03ae007401680b1080e043c05c8b8d000e00845c240b9880e008c05c85850dce3c7c2ad85590252048c0928bea8173008c2ad8559090a00f40928bf28163) (ReplayFast.packedGroup 6 0xde01f8b6503162652014c04b006e06c4020803f001208e4014811510b90106284858f007219040b04039830e07540cf8dc0806f04ec01b8239005230e446a4037807e061c475402b815e32ea010c02b012e0082015c105039d00a60d990230c7a3f8411c80a4804300640d48029001e00640588029045a0a0c000800300560082016c509003500ae0e58041039201d2014c01b0cb2012c2b98029005e054401640298ae600640588029008600dc0e58569015a00ac6b88182805701a42b9812708f60032014c1ab005201740204029803202c42b48d590c7a19241008f0a804308b432c80a08033139479c83ad003213742718003005219640488205001a163c036829f026a0a44142809f015e12cc1818020803301b40148659003200ac04a8c09001a138c26e808900360234001831907862e4a014c205043e00a409a87170cb2138c024822d045e002c025803909ba022c4d580cb076e0e5c0ed801a80930814024823103dd01262718659009600e426e808b015e32ec00d4029811e081438b821f01ba0ada010cecf00fd0076253858f009612ec60f8691060a0024001897700cd006e010807900360614035401b8092006c014802100f20a8c00e800d00ee0b8402f40bb800a000a00ec04900ee006c014802100f20a8c09c805e8007000c00e408b8006022a027c003009d02e600183868143000c05040b58006070201cc003007102ce00182208163000c0a240af80061212056c00306e102a60018328814f000c23140a38006034a04fc0030151027600181f48137000c71040998006371a049c0031ad102460018d50811b000c3fc4089800620aa042c003143101fe0018a8080f3000c558407780062cf203ac003140901ae0018b6880d3000c4c340658006265a02bc003134901560018ab480a3000c5a04049800629a2021c00312bd010600189b8807b000c522403780062542017c00311f500b600188de8053000c5bc40278006249a010c22d000629a44d08021013a00740d990230c86166c59e80b503fa044c18280490289008600180211ad22cf453482390036371c77a4021800a000c1cd8a6900362de45b48021140a01442b381d1001a0f6c22980768043000c59e839b16d2006c05a802114d22de413c857b01ce0f9400684e90b2a0f6c229806d00ee024414f82fb0462395426e817702b2396c1e24021800600f4001800503022da200dc00314d2000c0108a05003613740a28b3d073615a44a1816f0396003417881828043055c00dc0030036000c00e84870081006e5b4800314d2000c734800d00522cf200ac00302ae0272001c0030029005e016801b005e01d2001c0030b0a1b9c78f80210096009c00b8e230356022411685850dce012c01b4017802e000c11685850dce3c7c010804b00d20d842c680370472137473d85850dca3adc37685b71312260c2af849b1a56145407c8c9c806f010c278400380d2005c01b8027000616143738f1f0086388c3738f1f1cf6075410889888087348c4ab850d148500de03485850dce00dc72084f0806f012c010c005002f01a401380171a46008459a8f1900421b9c78f80651301005e034801700420f8200bc22d002e3c643738f1f006e00846918a40806f024c73d8218802f029c0348037001a11242ca800b0e8601542298016806f317c01b8021045a0b6a01bcf190dce1a643478306804f00dc02b80271e321bc43738d23008607544928263045a235202bc069071100de69188f0804f009c2c286e71e3e001404d402788ce008603585850dce00dc0d28f1f0042264c0134037804200da013d023145d008602b80210b0a1b9c362807f0b32021468886b50b5a0bec013806d0c4606d417e8f1f03f6012c3cd823b00f1015e01085850dce01fc04286b5004e01b43118f4300ae1654034804b00a60754108892880ff0984010c05708a616542c286e71e3e1bc4042806900fe120459f8a43008600840ea40578b0a1b9c78f8099204606c4347802700da00344bb80691252161437380991e3e027c81181b100ae3384046409f8b0a1b9c78f8099204606c423540998b0a1b9c347802700da00344bb805700d2290c52385091e821c82046c4811249009e20385850dce1ad4042857d0132027c116828b014616b417d8ef7011a07dc01340a39e3e028a04cc085045a0262051c2a90daa404c056409980d2012c12184a706a1024e1088584811b085476f4085946e129c2c286e71e3e02143358e7b1a1902162c286e71e3e408c36a810712ad01ee199800c80f3028c36b406b8b0a1b9c3478f1f05ae113411440659c46290200ecb33020e1134035801d080601ea00ec01d00f200f200ec085080e01b400e8a61047201945548b710b1616545998ef5012211742298021013902165b08a61003a2dc400680e716650196530801d010a0b2c0328b70803b022c01e801d02fe2aa2045c403003a0f7a014c573024d00765b68a61003a00342218833038604e41da822f1335007641981c301660eb42b9859307b611ec0e987170052301400e8bb4810b0b2c16e8a610596021418e8131102e0f7a042c107166501ee46180fd166601ec2ca845114c2404c31e86451fc216ec40b817f02622aa438383b1004207fc4cd407b9186003453080bd166501e60c08b6080ef0c7480981310c7a175c1b2406b9932)) (q (ReplayFast.packedGroup 5 0x940014005805e003c005802d0036005400281950346072c2e68000800b0054025801900460024002402180120082012c00905a1000e1368002803300241ca401580122152008c5870005003600184ed000610240018401000600240868e15001a0cfc00880331d35004600184e70012003409d86a9072a06c4735400d8f52000c202811d07aa377c36e81531c29002600185870006004420080090302000c2768015001e0434006813a802b000c273800f002203f402280070072012c00c8015004a086a017c4e70005004600184ed0022041c017403380b203ca017c003001e0434006c0ab0006003c086802d005e34c4601856d0056003470883f10686016c0648e0300760182017ce5f010602047088e15016e007c019830d1c2500b6271800280470164072401b8802000a00ac00308121d22008c00309ce08b40df84010812043402281af1c05003e2048002801b34c40188e12801713b4001400583aa021c19f40038016001c001822d01320014025800d0169002e00180b9045a02b400281ab0015001600380030072001411680af0132003401b400b8096003421c803c8007000c00380550b160754006800b09fa172473d808480070614003809900160034001804100220122001c0070132002c006803d007e12ec0028eff000609340d8802e801b00340498015001b00340168002801b003c274804f009a008c00d850d00d2010c1938709001a1374058400d8a2a12f40068d2b17521164059838500f50136028804d008501460278005009a01a40738064809f001c02b804d8a1a006a024c10700a100f6083803c8083002c64c40398806100404e403780162c42019c33700d900c619d806c80570cf4036402980e201b2013c07300d900361ed800c8043150c026401d80c6083200cc10d0331005600780a88017005402580bb003206b4005844d00d1002e053804b001600ca00cc0190146029c025844d007a007404d814f0c3100762ca8053032d006602580a71cd211340284015889a009a003c021006e001c2fc829d0061001e01b81570876001c276801b0056000a003c575170e00e40368041001a007401b8575038a055c00c86590bf200542048587037e01f40148035000e37da00ac5f9006e055c00c865900290076020865908ad00560588003009e005400e403980322d2c01c804188f6337a01cc01916960eb40ab8575082e3e041c6801f00da13bc2048081033500de010800f001608f44d58212805300a45988a5f017a2302014c02905be00dc09d8937030e241a01bc0370072285c0c3887c807308e481186430b3600e44c28c3910c100e62e880391189) (ReplayFast.packedGroup 3 0x22001c00d802d0012003c005802f001a004c1f98015002e000405b8003010607da000c005049e0424186801f05b202046bb8d471afe34c4023806302d6038c08d85fb041606340c78001179235ba00bc0050042357c00180ce802b00140d281910042000c1864013801a003c00587750016004a006c005002e00240078133001e1abc698802f00161aa46af803502921d22004c00b00de045c004802700520034018802b005e005400986a91ea2399c0ee825900010056007800b07e6000c33d8109061a38f474e8e1105b206440b580e31cca069c00e4009801e0052001c0050192))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28841 : (runProg 6 (evenMask 217) (s28841,get4 s28841 0) p28841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h14 h16 h23 h26 h28 h30 h64 h75 h78 h84 h88 h90 h93 h106 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u24 := (R u88 Z1182 88)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u88 Z2911 88) 116) 120)
  have u118 := (R u120 (R u116 (R u88 Z2917 88) 116) 120)
  have u128 := (R u120 (R u116 (R u88 Z2922 88) 116) 120)
  have u104 := (R u120 (R u116 (R u88 Z2923 88) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s28841 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4570 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1095,(R Z5499 u117 117),Z1095,Z1095⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6131 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3428,Z7082,Z3428,Z3428⟩⟩,⟨⟨(R Z191 u84 84),(R Z4825 u93 93),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5606,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u107 Z2444 107),Z6392,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3689,(R Z7590 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u26 Z456 26),(R Z5119 u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1723,(R Z5715 u106 106),Z1723,Z1723⟩,⟨Z2740,(R Z6654 u104 104),Z2740,Z2740⟩,Z3878⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R Z5271 u106 106),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1928,Z5959,Z1928,Z1928⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6847 u28 28) u119 119),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4343⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4654,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1167 71),(R Z5524 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2316,(R Z6182 u75 75),Z2316,Z2316⟩,⟨Z3503,(R Z7153 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R Z294 u78 78),(R Z4861 u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1554,(R Z5634 u117 117),Z1554,Z1554⟩,⟨(R u121 Z2542 121),Z6440,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3741,(R (R Z7749 u28 28) u104 104),Z3741,Z3741⟩⟩,⟨⟨Z548,(R (R Z5151 u84 84) u106 106),Z548,Z548⟩,⟨Z1765,(R (R Z5764 u106 106) u117 117),Z1765,Z1765⟩,⟨(R (R Z2850 u23 23) u56 56),(R Z6721 u28 28),(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,Z3955⟩,⟨⟨(R u65 Z854 65),(R Z5308 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1981 7),Z5998,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3205 126),Z6887,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4716 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1277 121),(R (R Z5545 u93 93) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2356 62),(R (R Z6230 u75 75) u119 119),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3566,(R (R (R Z7252 u28 28) u75 75) u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z328 71),(R Z4890 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1601 u93 93),Z5661,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2632,(R Z6536 u28 28),Z2632,Z2632⟩,Z3789⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5185 u84 84),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u108 Z1846 108),(R Z5788 u106 106),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2953 121),(R Z6748 u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4142 u84 84)⟩,⟨⟨(R Z913 u84 84),Z5436,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2035,Z6040,Z2035,Z2035⟩,⟨Z3319,Z6923,Z3319,Z3319⟩,(R Z4431 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4780 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1364 u28 28),(R Z5575 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2423 u43 43),Z6350,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3614,(R Z7502 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z387,(R Z5072 u84 84),Z387,Z387⟩,⟨(R u1 Z1672 1),(R Z5689 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2695 116),Z6592,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3839⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5237 u106 106),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1894,Z5841,Z1894,Z1894⟩,⟨(R u57 Z3020 57),Z6798,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4200 u93 93)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5467 u106 106),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u121 Z2126 121),(R Z6084 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,Z7009,Z3357,Z3357⟩,(R Z4498 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4583 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1102 u24 24) u30 30),Z5508,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6140,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3452,(R Z7097 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4832,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1445 u84 84),(R Z5612 u106 106),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u16 Z2463 16),Z6404,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3696,(R (R Z7596 u28 28) u119 119),Z3696,Z3696⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5125 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1734,Z5731,Z1734,Z1734⟩,⟨(R u62 Z2777 62),(R Z6672 u119 119),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3882⟩,⟨⟨(R u16 Z783 16),(R Z5276 u106 106),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1937,Z5966,Z1937,Z1937⟩,⟨Z3124,Z6853,Z3124,Z3124⟩,(R Z4354 u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4667,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u120 (R u88 Z1217 88) 120),(R (R Z5528 u93 93) u117 117),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨Z2321,(R (R Z6194 u28 28) u75 75),Z2321,Z2321⟩,⟨Z3517,(R (R Z7178 u28 28) u75 75),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z306 7),(R Z4866 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1569,Z5641,Z1569,Z1569⟩,⟨Z2579,(R Z6456 u28 28),Z2579,Z2579⟩,⟨Z3757,(R (R (R Z7762 u28 28) u104 104) u119 119),Z3757,Z3757⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z5156 u84 84) u106 106),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1788,(R Z5769 u106 106),Z1788,Z1788⟩,⟨(R u57 Z2941 57),(R Z6731 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3997⟩,⟨⟨(R u26 Z873 26),(R Z5419 u93 93),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u7 Z1990 7),Z6008,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3211,Z6892,Z3211,Z3211⟩,(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4732,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5559 u93 93),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6244,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3572,(R Z7275 u75 75),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z332 71),(R Z4900 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1605 u93 93),(R Z5666 u106 106),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2637 u52 52),(R Z6546 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3806⟩,⟨⟨(R Z651 u93 93),(R Z5212 u106 106),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u108 Z1853 108),Z5821,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2957 121),(R Z6755 u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4160 u84 84)⟩,⟨⟨Z919,(R Z5444 u106 106),Z919,Z919⟩,⟨(R Z2053 u56 56),Z6052,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3324,(R Z6949 u28 28),Z3324,Z3324⟩,Z4446⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4803 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1372,(R (R Z5582 u93 93) u117 117),Z1372,Z1372⟩,⟨(R u107 Z2428 107),(R Z6362 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3620,(R Z7525 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5098 u84 84) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1678 1),Z5696,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6606,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3860⟩,⟨⟨(R u7 Z722 7),Z5250,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1899,(R Z5848 u117 117),Z1899,Z1899⟩,⟨(R u57 Z3033 57),Z6810,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4224⟩,⟨⟨Z1032,(R Z5472 u106 106),Z1032,Z1032⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z6100 u119 119),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨Z3375,(R (R Z7043 u28 28) u75 75),Z3375,Z3375⟩,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4623,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 Z1113 88),(R Z5513 u93 93),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z2295,Z6148,Z2295,Z2295⟩,⟨Z3469,(R Z7129 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4839 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1464,Z5625,Z1464,Z1464⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6418,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3710,(R Z7733 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z5131 u84 84),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1751,(R Z5739 u117 117),Z1751,Z1751⟩,⟨(R u62 Z2790 62),(R (R Z6688 u104 104) u119 119),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u1 Z823 1),Z5290,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1959,Z5978,Z1959,Z1959⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6862 u119 119),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4370 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4687,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R Z5534 u93 93),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2342,(R Z6202 u75 75),Z2342,Z2342⟩,⟨Z3524,(R Z7208 u75 75),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z319 71),(R Z4879 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1579 u23 23),(R Z5648 u117 117),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R Z2585 u58 58),Z6466,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3763,(R Z7803 u104 104),Z3763,Z3763⟩⟩,⟨⟨Z599,(R Z5170 u84 84),Z599,Z599⟩,⟨(R u107 Z1808 107),(R (R Z5775 u106 106) u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u57 Z2945 57),(R Z6738 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4019⟩,⟨⟨(R u26 Z879 26),(R Z5424 u93 93),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u7 Z1996 7),Z6020,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3232 u64 64),(R Z6896 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R Z4406 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4756 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1352,(R Z5564 u93 93),Z1352,Z1352⟩,⟨(R u126 Z2377 126),Z6260,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3591,(R Z7333 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z5060 u84 84),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u88 Z1634 88),Z5680,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u116 Z2647 116),(R Z6558 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3821⟩,⟨⟨(R u14 Z661 14),Z5220,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u116 Z1860 116),Z5827,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2961 121),(R Z6761 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4168 u84 84)⟩,⟨⟨(R Z943 u23 23),(R Z5454 u106 106),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨Z3333,(R Z6961 u28 28),Z3333,Z3333⟩,Z4461⟩⟩,⟨⟨⟨Z157,Z4812,Z157,Z157⟩,⟨(R Z1390 u75 75),Z5590,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u107 Z2433 107),Z6370,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3645,Z7539,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5105 u84 84) u93 93) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1700 65),(R Z5703 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2722,(R Z6626 u119 119),Z2722,Z2722⟩,Z3864⟩,⟨⟨(R u71 Z746 71),Z5256,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1920 u117 117),Z5862,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3055 121),Z6821,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4313 u93 93)⟩,⟨⟨(R Z1047 u23 23),Z5486,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6108,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3385,Z7054,Z3385,Z3385⟩,Z4527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4643,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1127 u118 118),(R Z5519 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2304,(R Z6168 u119 119),Z2304,Z2304⟩,⟨Z3489,(R (R Z7136 u28 28) u119 119),Z3489,Z3489⟩⟩,⟨⟨Z259,Z4847,Z259,Z259⟩,⟨(R Z1472 u30 30),Z5630,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2515 57),Z6428,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3735,(R Z7742 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R Z518 u43 43),(R Z5141 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1761,Z5752,Z1761,Z1761⟩,⟨Z2839,(R Z6714 u75 75),Z2839,Z2839⟩,Z3931⟩,⟨⟨(R u65 Z843 65),(R Z5299 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5990 u28 28),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u62 Z3191 62),(R Z6875 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4704,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5540 u93 93),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2347,(R Z6212 u75 75),Z2347,Z2347⟩,⟨Z3531,(R (R Z7222 u75 75) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z324 71),Z4884,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1589,Z5655,Z1589,Z1589⟩,⟨(R u116 Z2602 116),(R Z6476 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3780⟩,⟨⟨(R u14 Z609 14),(R Z5176 u84 84),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1822,(R Z5781 u106 106),Z1822,Z1822⟩,⟨(R u121 Z2949 121),Z6742,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4042⟩,⟨⟨Z897,(R Z5429 u93 93),Z897,Z897⟩,⟨(R u71 Z2021 71),Z6032,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3259 u119 119) u128 128),Z6918,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4764 u84 84) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1359,(R (R Z5568 u93 93) u117 117),Z1359,Z1359⟩,⟨Z2401,Z6272,Z2401,Z2401⟩,⟨Z3596,Z7370,Z3596,Z3596⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z5066 u84 84),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1659,Z5685,Z1659,Z1659⟩,⟨Z2659,Z6572,Z2659,Z2659⟩,Z3830⟩,⟨⟨Z705,(R Z5227 u93 93),Z705,Z705⟩,⟨Z1879,(R Z5833 u117 117),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6770,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R Z967 u84 84),(R Z5460 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2105 u43 43),Z6076,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3351,(R Z6993 u28 28),Z3351,Z3351⟩,Z4482⟩⟩,⟨⟨⟨Z164,(R (R Z4816 u93 93) u106 106),Z164,Z164⟩,⟨Z1426,(R Z5594 u117 117),Z1426,Z1426⟩,⟨(R u107 Z2438 107),Z6380,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3656,Z7549,Z3656,Z3656⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1706,(R Z5710 u106 106),Z1706,Z1706⟩,⟨Z2729,(R Z6636 u104 104),Z2729,Z2729⟩,Z3874⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R Z5264 u117 117),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1924,(R Z5871 u117 117),Z1924,Z1924⟩,⟨(R u121 Z3059 121),(R Z6841 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4328⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5492,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u107 Z2226 107),Z6120,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3422,Z7059,Z3422,Z3422⟩,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4571 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1098 u24 24) u30 30),Z5502,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6132 u28 28),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3430,(R Z7085 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z192 u84 84),Z4826,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5609 u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2446 107),(R Z6398 u119 119),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3690,(R Z7591 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R Z5120 u84 84),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1724,(R Z5716 u106 106),Z1724,Z1724⟩,⟨Z2741,(R Z6656 u104 104),Z2741,Z2741⟩,Z3879⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R Z5272 u106 106),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1930,Z5960,Z1930,Z1930⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6848,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4659 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1169 71),(R Z5525 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2318,(R Z6184 u75 75),Z2318,Z2318⟩,⟨Z3505,Z7155,Z3505,Z3505⟩⟩,⟨⟨(R Z295 u78 78),(R Z4862 u106 106),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1557,Z5636,Z1557,Z1557⟩,⟨(R u121 Z2548 121),(R Z6446 u119 119),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3750,(R Z7751 u28 28),Z3750,Z3750⟩⟩,⟨⟨(R u16 Z551 16),(R (R Z5152 u84 84) u106 106),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1768,(R Z5766 u106 106),Z1768,Z1768⟩,⟨(R u57 Z2938 57),Z6723,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z3979 u84 84)⟩,⟨⟨Z859,(R Z5309 u117 117),Z859,Z859⟩,⟨(R u7 Z1984 7),Z6002,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3206 126),Z6888,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4394 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4718 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5547 u93 93) u106 106) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R (R Z6232 u75 75) u119 119),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3568,(R Z7258 u75 75),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z329 71),Z4892,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1602 u93 93),Z5662,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2633,(R Z6538 u28 28),Z2633,Z2633⟩,Z3801⟩,⟨⟨(R Z647 u78 78),(R (R Z5188 u84 84) u117 117),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u116 Z1847 116),Z5817,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2954 121),(R Z6750 u75 75),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4150 u84 84) u106 106)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5438,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2041,Z6046,Z2041,Z2041⟩,⟨Z3321,Z6924,Z3321,Z3321⟩,(R Z4432 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4782,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1365 u28 28),(R (R Z5577 u93 93) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2425,Z6352,Z2425,Z2425⟩,⟨Z3615,(R Z7522 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5092 u84 84) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1674 1),Z5691,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6600 u119 119),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3854⟩,⟨⟨(R u7 Z716 7),Z5241,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1895,Z5842,Z1895,Z1895⟩,⟨(R u57 Z3022 57),Z6799,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4212⟩,⟨⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R Z5468 u106 106),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨Z2141,Z6090,Z2141,Z2141⟩,⟨Z3359,(R Z7011 u104 104),Z3359,Z3359⟩,(R Z4500 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4584 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u88 Z1103 88),(R Z5509 u93 93),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u108 Z2286 108),Z6142,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3454,Z7100,Z3454,Z3454⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4834 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5613 u106 106) u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u16 Z2469 16),(R Z6410 u28 28),(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3703,Z7605,Z3703,Z3703⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5127 u84 84),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1735,Z5732,Z1735,Z1735⟩,⟨(R u62 Z2780 62),(R Z6678 u104 104),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3885⟩,⟨⟨Z811,Z5285,Z811,Z811⟩,⟨Z1950,Z5968,Z1950,Z1950⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6857,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4355 u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4668,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1222 88),(R Z5530 u93 93),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2323,(R (R Z6196 u28 28) u75 75),Z2323,Z2323⟩,⟨Z3519,(R Z7182 u75 75),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z315 7),(R Z4867 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1574 u23 23),Z5642,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6460,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3759,Z7769,Z3759,Z3759⟩⟩,⟨⟨(R u108 Z588 108),(R Z5165 u84 84),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1790 u43 43),(R (R Z5770 u106 106) u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2942 57),Z6732,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4002⟩,⟨⟨(R u26 Z875 26),(R Z5420 u93 93),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u7 Z1992 7),(R Z6010 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3228,Z6893,Z3228,Z3228⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4751 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5560 u93 93),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u62 Z2365 62),Z6248,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3575,Z7307,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z333 71),Z4903,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1606,(R Z5667 u106 106),Z1606,Z1606⟩,⟨(R Z2638 u52 52),(R Z6548 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3809⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z5214,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R u116 Z1854 116),Z5822,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2958 121),(R Z6756 u75 75),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4162 u84 84)⟩,⟨⟨Z926,Z5446,Z926,Z926⟩,⟨(R Z2054 u56 56),Z6056,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3325,Z6952,Z3325,Z3325⟩,Z4450⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4805,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1376,(R (R Z5583 u93 93) u117 117),Z1376,Z1376⟩,⟨Z2430,(R Z6364 u28 28),Z2430,Z2430⟩,⟨Z3632,(R (R Z7526 u28 28) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5102 u84 84) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1689 65),Z5697,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2706 116),(R Z6610 u104 104),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3861⟩,⟨⟨(R u7 Z723 7),Z5252,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1902,Z5852,Z1902,Z1902⟩,⟨(R u121 Z3045 121),(R Z6813 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4227⟩,⟨⟨Z1041,Z5481,Z1041,Z1041⟩,⟨(R Z2161 u58 58),(R Z6102 u75 75),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3380,(R Z7046 u75 75),Z3380,Z3380⟩,(R Z4515 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4624,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u88 Z1114 88),(R Z5514 u93 93),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2299,(R Z6150 u104 104),Z2299,Z2299⟩,⟨Z3470,(R Z7130 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4842,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1469 u30 30),Z5626,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2507,Z6420,Z2507,Z2507⟩,⟨Z3713,(R Z7735 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z5132 u84 84),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1757,Z5741,Z1757,Z1757⟩,⟨(R u62 Z2792 62),(R Z6706 u119 119),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3914⟩,⟨⟨(R u1 Z828 1),Z5292,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1968,Z5980,Z1968,Z1968⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6863,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4688,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5535 u93 93),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2344,(R Z6204 u75 75),Z2344,Z2344⟩,⟨Z3525,(R (R Z7210 u75 75) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z320 71),Z4881,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1585,(R Z5649 u117 117),Z1585,Z1585⟩,⟨(R (R Z2586 u52 52) u58 58),Z6468,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3775,(R Z7822 u119 119),Z3775,Z3775⟩⟩,⟨⟨(R u14 Z603 14),(R Z5171 u84 84),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1814,(R Z5777 u106 106),Z1814,Z1814⟩,⟨(R u57 Z2946 57),Z6739,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4023⟩,⟨⟨(R u26 Z882 26),(R Z5425 u93 93),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1997 7),(R Z6026 u119 119),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3233 u64 64),Z6898,(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4758 u84 84) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1353,(R Z5565 u93 93),Z1353,Z1353⟩,⟨(R u126 Z2382 126),Z6264,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3593,(R Z7355 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z338 7),(R Z5062 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u88 Z1637 88),Z5681,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u116 Z2648 116),(R Z6560 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3823⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z5221,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5828 u117 117),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u121 Z2962 121),Z6765,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4170 u84 84)⟩,⟨⟨Z958,Z5457,Z958,Z958⟩,⟨(R u57 Z2089 57),Z6070,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3337,Z6964,Z3337,Z3337⟩,Z4462⟩⟩,⟨⟨⟨Z161,(R Z4813 u93 93),Z161,Z161⟩,⟨(R Z1391 u75 75),Z5591,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u107 Z2434 107),Z6374,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3647,(R Z7541 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5107 u84 84) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1701 65),(R Z5704 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2723,(R Z6628 u119 119),Z2723,Z2723⟩,Z3866⟩,⟨⟨(R u71 Z751 71),(R Z5258 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1921 u117 117),(R Z5864 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6824 u104 104),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R Z4315 u93 93)⟩,⟨⟨(R Z1049 u23 23),Z5487,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6114,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3386,Z7055,Z3386,Z3386⟩,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5520 u93 93),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2308,(R Z6172 u75 75),Z2308,Z2308⟩,⟨Z3498,Z7145,Z3498,Z3498⟩⟩,⟨⟨(R u14 Z267 14),(R Z4849 u106 106),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u126 Z1541 126),Z5631,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2518 57),(R Z6430 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3737,(R (R Z7743 u28 28) u104 104),Z3737,Z3737⟩⟩,⟨⟨(R Z519 u43 43),(R Z5142 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1762 u106 106),(R Z5761 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2842,Z6715,Z2842,Z2842⟩,(R Z3935 u106 106)⟩,⟨⟨(R u65 Z849 65),Z5301,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1975 u118 118),(R Z5992 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z6877 u104 104) u119 119),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,(R (R Z4381 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4707,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5541 u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2348,(R (R Z6214 u75 75) u104 104),Z2348,Z2348⟩,⟨Z3534,(R (R Z7248 u28 28) u75 75),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z325 71),(R Z4885 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1597,Z5657,Z1597,Z1597⟩,⟨(R Z2611 u118 118),Z6484,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3782⟩,⟨⟨Z615,(R Z5177 u84 84),Z615,Z615⟩,⟨Z1825,(R Z5782 u106 106),Z1825,Z1825⟩,⟨(R u121 Z2950 121),(R Z6743 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4123 u84 84)⟩,⟨⟨Z909,(R Z5430 u93 93),Z909,Z909⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z6034 u75 75),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R Z3260 u128 128),Z6919,(R Z3260 u128 128),(R Z3260 u128 128)⟩,(R Z4419 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4766 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1360,(R Z5570 u93 93),Z1360,Z1360⟩,⟨Z2404,(R Z6276 u104 104),Z2404,Z2404⟩,⟨Z3609,(R Z7372 u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z361 71),(R Z5067 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1663 1),Z5686,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2665 u119 119),Z6576,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3833⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5229 u93 93),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1885,(R Z5834 u117 117),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6771,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4182 u84 84)⟩,⟨⟨(R Z968 u84 84),Z5462,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6078,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3352,(R Z6994 u28 28),Z3352,Z3352⟩,Z4486⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4820 u93 93),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1427,Z5596,Z1427,Z1427⟩,⟨(R u107 Z2439 107),(R Z6382 u104 104),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3663,(R Z7568 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z5113 u84 84) u93 93),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1712,(R Z5711 u106 106),Z1712,Z1712⟩,⟨Z2731,Z6644,Z2731,Z2731⟩,Z3875⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z5266,(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1925,Z5954,Z1925,Z1925⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6842 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4331 u106 106)⟩,⟨⟨Z1076,Z5493,Z1076,Z1076⟩,⟨(R u107 Z2232 107),Z6122,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3424,Z7060,Z3424,Z3424⟩,(R Z4559 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4572 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5504 u117 117),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6136,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3443,Z7088,Z3443,Z3443⟩⟩,⟨⟨Z194,(R Z4828 u106 106),Z194,Z194⟩,⟨(R Z1443 u90 90),(R Z5610 u106 106),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2451,(R Z6400 u119 119),Z2451,Z2451⟩,⟨Z3691,(R (R Z7592 u28 28) u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u14 Z458 14),(R Z5121 u84 84),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1726,(R Z5728 u117 117),Z1726,Z1726⟩,⟨Z2744,Z6664,Z2744,Z2744⟩,Z3880⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R (R Z5273 u106 106) u117 117),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1931,(R Z5962 u75 75),Z1931,Z1931⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6849,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,Z4347⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4660 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1172 71),(R Z5526 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2319,(R Z6186 u75 75),Z2319,Z2319⟩,⟨Z3506,(R Z7164 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z296,(R Z4863 u106 106),Z296,Z296⟩,⟨Z1560,Z5637,Z1560,Z1560⟩,⟨(R Z2556 u117 117),(R Z6448 u119 119),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3754,(R (R Z7753 u28 28) u119 119),Z3754,Z3754⟩⟩,⟨⟨(R u16 Z557 16),(R (R (R Z5153 u84 84) u106 106) u117 117),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1771,(R Z5767 u106 106),Z1771,Z1771⟩,⟨(R u57 Z2939 57),(R Z6726 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3992⟩,⟨⟨Z864,Z5312,Z864,Z864⟩,⟨(R u7 Z1986 7),Z6004,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3209 126),Z6889,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4719 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1296 26),(R (R Z5549 u93 93) u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u62 Z2360 62),Z6238,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3569,(R Z7265 u75 75),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z330 71),(R Z4894 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1603 u93 93),(R Z5664 u106 106),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2634 u52 52),(R Z6542 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3803⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5189 u84 84) u117 117),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1848,Z5818,Z1848,Z1848⟩,⟨(R u121 Z2955 121),(R Z6751 u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4151 u84 84) u106 106)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5439 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2048,Z6048,Z2048,Z2048⟩,⟨Z3322,Z6925,Z3322,Z3322⟩,Z4439⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4799 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1368,(R Z5579 u93 93),Z1368,Z1368⟩,⟨(R Z2426 u43 43),Z6354,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3616,(R Z7523 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z392 1),(R Z5094 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1675 1),Z5693,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6602,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3858⟩,⟨⟨(R u7 Z719 7),Z5247,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1897,(R Z5843 u117 117),Z1897,Z1897⟩,⟨(R u57 Z3029 57),(R Z6801 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4215 u106 106)⟩,⟨⟨Z1023,(R (R Z5469 u106 106) u117 117),Z1023,Z1023⟩,⟨Z2145,Z6092,Z2145,Z2145⟩,⟨Z3372,(R Z7037 u75 75),Z3372,Z3372⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4587 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u88 Z1104 88),(R Z5510 u93 93),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨(R u108 Z2287 108),Z6144,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3456,(R Z7102 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4836,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1459,(R Z5615 u106 106),Z1459,Z1459⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6412 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3707,Z7615,Z3707,Z3707⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R (R Z5128 u84 84) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨Z1739,Z5736,Z1739,Z1739⟩,⟨(R u62 Z2781 62),(R Z6680 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3886⟩,⟨⟨(R u1 Z814 1),Z5286,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1955,Z5974,Z1955,Z1955⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6858 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4671,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R Z5531 u93 93),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2334,(R Z6198 u75 75),Z2334,Z2334⟩,⟨Z3521,(R (R Z7183 u75 75) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4876,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R Z1577 u23 23),Z5645,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6462,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3760,(R Z7771 u104 104),Z3760,Z3760⟩⟩,⟨⟨(R u108 Z592 108),(R Z5166 u84 84),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R Z1791 u43 43),(R Z5772 u106 106),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2943 57),Z6734,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4010 u106 106)⟩,⟨⟨Z877,(R (R Z5421 u93 93) u106 106),Z877,Z877⟩,⟨(R u7 Z1993 7),(R Z6012 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3229,Z6894,Z3229,Z3229⟩,(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4754 u84 84) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5561 u93 93),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6254 u28 28),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3579,(R Z7310 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z334,(R Z5058 u84 84),Z334,Z334⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z5668 u106 106) u117 117),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2642 116),(R (R Z6550 u28 28) u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3818⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z5216,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5824 u117 117),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u121 Z2959 121),(R Z6757 u75 75),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4163 u84 84)⟩,⟨⟨(R Z938 u23 23),Z5448,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z2055 u56 56),(R Z6062 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3326,Z6953,Z3326,Z3326⟩,Z4452⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4806,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1388 u75 75),(R Z5586 u93 93),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2431,Z6366,Z2431,Z2431⟩,⟨Z3642,(R (R Z7530 u28 28) u119 119),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5103 u84 84) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1692 65),(R Z5698 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6612 u104 104),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3862⟩,⟨⟨(R u7 Z725 7),Z5253,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1918 u117 117),(R Z5858 u117 117),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6815,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4240 u117 117)⟩,⟨⟨(R Z1044 u23 23),Z5483,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z6104 u75 75),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨Z3382,(R (R Z7048 u75 75) u104 104),Z3382,Z3382⟩,(R Z4516 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4630,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1116 88),(R Z5516 u93 93),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z2300,Z6160,Z2300,Z2300⟩,⟨Z3471,(R (R Z7132 u28 28) u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4843,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1470 u30 30),Z5627,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2509 57),Z6424,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3715,(R (R Z7736 u28 28) u104 104),Z3715,Z3715⟩⟩,⟨⟨Z514,(R Z5136 u84 84),Z514,Z514⟩,⟨(R Z1759 u106 106),Z5746,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2836,(R Z6708 u119 119),Z2836,Z2836⟩,Z3915⟩,⟨⟨(R u1 Z830 1),(R Z5294 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5982,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6866,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨Z35,Z4691,Z35,Z35⟩,⟨Z1235,(R Z5537 u93 93),Z1235,Z1235⟩,⟨Z2345,(R Z6206 u75 75),Z2345,Z2345⟩,⟨Z3528,(R (R Z7217 u28 28) u75 75),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z321 71),Z4882,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1586,Z5652,Z1586,Z1586⟩,⟨(R u116 Z2589 116),Z6472,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3776⟩,⟨⟨(R u14 Z605 14),(R Z5172 u84 84),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1818,(R Z5778 u106 106),Z1818,Z1818⟩,⟨(R u57 Z2947 57),Z6740,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4026⟩,⟨⟨(R u26 Z884 26),(R Z5426 u93 93),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u71 Z2016 71),(R Z6028 u119 119),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3234 u64 64),(R Z6900 u119 119),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4761 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1355,(R Z5566 u93 93),Z1355,Z1355⟩,⟨(R u126 Z2388 126),Z6266,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3594,(R Z7356 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z5063 u84 84) u106 106),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u88 Z1643 88),Z5682,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u116 Z2649 116),(R (R Z6566 u28 28) u119 119),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3824⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R Z5223 u93 93),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1871,Z5830,Z1871,Z1871⟩,⟨(R u121 Z2963 121),Z6766,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4174 u84 84) u117 117)⟩,⟨⟨(R Z964 u84 84),Z5458,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2093 57),Z6072,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3339,(R Z6966 u104 104),Z3339,Z3339⟩,Z4464⟩⟩,⟨⟨⟨Z162,(R Z4814 u93 93),Z162,Z162⟩,⟨(R Z1392 u75 75),Z5592,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2435,Z6376,Z2435,Z2435⟩,⟨Z3649,Z7546,Z3649,Z3649⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z5108 u84 84) u93 93),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u65 Z1703 65),Z5707,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2725,Z6632,Z2725,Z2725⟩,Z3868⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z5260,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R Z1922 u117 117),(R Z5865 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z3057 121),(R Z6839 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4316 u93 93)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5488,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6116,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3388,Z7056,Z3388,Z3388⟩,(R Z4540 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4646,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5521 u93 93),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2310,(R Z6178 u75 75),Z2310,Z2310⟩,⟨Z3500,(R Z7147 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z270,Z4857,Z270,Z270⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),Z5632,(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u121 Z2535 121),(R Z6432 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3738,(R Z7745 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z546,(R (R Z5149 u84 84) u106 106),Z546,Z546⟩,⟨(R Z1763 u106 106),(R Z5762 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2848 u23 23) u56 56),Z6718,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,Z3943⟩,⟨⟨(R u65 Z851 65),Z5302,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5994,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u126 Z3198 126),(R Z6884 u75 75),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4383 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4714 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1248 57),(R (R Z5543 u93 93) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2351 62),(R (R Z6216 u75 75) u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3563,(R (R Z7249 u28 28) u75 75),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z326 71),Z4887,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1598,Z5658,Z1598,Z1598⟩,⟨Z2613,(R Z6492 u119 119),Z2613,Z2613⟩,Z3783⟩,⟨⟨Z625,(R Z5181 u84 84),Z625,Z625⟩,⟨Z1831,(R (R Z5784 u106 106) u117 117),Z1831,Z1831⟩,⟨(R u121 Z2951 121),Z6745,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5433 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2031,(R Z6036 u75 75),Z2031,Z2031⟩,⟨Z3317,Z6920,Z3317,Z3317⟩,Z4422⟩⟩,⟨⟨⟨Z87,Z4777,Z87,Z87⟩,⟨Z1361,(R Z5571 u93 93),Z1361,Z1361⟩,⟨Z2415,Z6284,Z2415,Z2415⟩,⟨Z3610,(R Z7378 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R Z5069 u84 84) u117 117),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u1 Z1666 1),Z5687,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6580,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3835⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z5231 u93 93) u117 117),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1888,Z5837,Z1888,Z1888⟩,⟨Z3018,Z6772,Z3018,Z3018⟩,(R Z4184 u84 84)⟩,⟨⟨Z973,Z5463,Z973,Z973⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6080,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3353,(R Z6995 u28 28),Z3353,Z3353⟩,Z4490⟩⟩,⟨⟨⟨Z189,(R (R Z4822 u93 93) u117 117),Z189,Z189⟩,⟨Z1430,(R Z5598 u106 106),Z1430,Z1430⟩,⟨(R u107 Z2440 107),(R Z6384 u104 104),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3668,(R Z7588 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R (R Z5114 u84 84) u93 93),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1715,(R Z5712 u106 106),Z1715,Z1715⟩,⟨Z2732,(R Z6650 u119 119),Z2732,Z2732⟩,Z3876⟩,⟨⟨(R u16 (R u14 Z769 14) 16),(R Z5269 u106 106),(R u16 (R u14 Z769 14) 16),(R u16 (R u14 Z769 14) 16)⟩,⟨Z1926,Z5956,Z1926,Z1926⟩,⟨Z3071,(R (R Z6843 u28 28) u104 104),Z3071,Z3071⟩,(R Z4332 u106 106)⟩,⟨⟨Z1082,(R Z5495 u117 117),Z1082,Z1082⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6124,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3425,Z7061,Z3425,Z3425⟩,(R Z4560 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4576 u106 106) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1101 u30 30),(R Z5505 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6138,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3451,(R Z7090 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4830,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5611 u106 106),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2454,Z6402,Z2454,Z2454⟩,⟨Z3694,(R Z7594 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R (R Z5123 u84 84) u117 117),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1729,Z5730,Z1729,Z1729⟩,⟨Z2745,(R Z6670 u119 119),Z2745,Z2745⟩,Z3881⟩,⟨⟨(R u16 Z777 16),(R Z5275 u106 106),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1934,(R Z5964 u75 75),Z1934,Z1934⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z6851 u104 104),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,(R Z4353 u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4666,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u120 (R u88 Z1212 88) 120),(R Z5527 u93 93),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨Z2320,(R Z6188 u75 75),Z2320,Z2320⟩,⟨Z3512,(R Z7174 u75 75),Z3512,Z3512⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4864 u106 106) u117 117),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1566,(R Z5639 u117 117),Z1566,Z1566⟩,⟨Z2560,(R Z6454 u28 28),Z2560,Z2560⟩,⟨Z3756,(R (R Z7754 u28 28) u104 104),Z3756,Z3756⟩⟩,⟨⟨Z586,(R (R Z5155 u84 84) u106 106),Z586,Z586⟩,⟨(R Z1787 u43 43),(R Z5768 u106 106),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2940 57),(R Z6730 u119 119),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z3995 u93 93)⟩,⟨⟨(R u26 Z866 26),(R Z5418 u93 93),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u7 Z1987 7),Z6006,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z6891 u28 28),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4720 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5550 u93 93) u106 106),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2362 62),Z6240,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3570,(R (R Z7267 u75 75) u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z331 71),(R Z4899 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1604,(R Z5665 u106 106),Z1604,Z1604⟩,⟨(R Z2635 u52 52),(R Z6544 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3805⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z5211,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5819 u117 117),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u121 Z2956 121),(R (R Z6754 u28 28) u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4152 u84 84) u106 106)⟩,⟨⟨Z917,Z5441,Z917,Z917⟩,⟨Z2052,Z6050,Z2052,Z2052⟩,⟨Z3323,(R Z6927 u104 104),Z3323,Z3323⟩,Z4440⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4800,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1369,(R Z5580 u93 93),Z1369,Z1369⟩,⟨(R Z2427 u43 43),Z6356,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3619,(R Z7524 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z396 1),(R Z5096 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u1 Z1677 1),(R Z5694 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6604,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3859⟩,⟨⟨(R u7 Z720 7),(R Z5248 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1898,Z5845,Z1898,Z1898⟩,⟨(R u57 Z3031 57),(R Z6808 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4216 u106 106)⟩,⟨⟨Z1028,(R Z5471 u106 106),Z1028,Z1028⟩,⟨(R (R Z2157 u44 44) u58 58),(R Z6098 u119 119),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨Z3373,(R Z7039 u75 75),Z3373,Z3373⟩,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4588 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 Z1105 88),(R (R Z5511 u93 93) u106 106),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u108 (R Z2294 u106 106) 108),Z6146,(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3458,(R Z7128 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4837,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1461,(R Z5616 u106 106),Z1461,Z1461⟩,⟨(R u108 Z2481 108),Z6416,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3708,(R Z7646 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5130 u84 84),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1744,Z5737,Z1744,Z1744⟩,⟨(R u62 Z2789 62),(R (R Z6686 u104 104) u119 119),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3895⟩,⟨⟨(R u1 Z817 1),(R Z5288 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1957,Z5976,Z1957,Z1957⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6860,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4679 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u120 (R u88 Z1224 88) 120),(R (R Z5532 u93 93) u106 106),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2336,(R Z6200 u75 75),Z2336,Z2336⟩,⟨Z3522,(R (R Z7205 u28 28) u75 75),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z318 71),Z4877,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1578 u23 23),Z5646,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6464,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3762,(R Z7777 u104 104),Z3762,Z3762⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R (R Z5168 u84 84) u117 117),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨(R u107 Z1796 107),(R Z5773 u106 106),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u57 Z2944 57),Z6735,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4011 u106 106)⟩,⟨⟨(R u26 Z878 26),(R Z5423 u93 93),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u7 Z1995 7),Z6018,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3231,Z6895,Z3231,Z3231⟩,(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4755 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1341,(R (R Z5562 u93 93) u117 117),Z1341,Z1341⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6256 u28 28),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3589,(R Z7322 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5059 u84 84) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1633,(R Z5670 u106 106),Z1633,Z1633⟩,⟨(R u116 Z2643 116),(R (R Z6552 u28 28) u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3820⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R Z5218 u117 117),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨(R u108 Z1859 108),Z5826,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2960 121),(R (R Z6759 u75 75) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4166 u84 84)⟩,⟨⟨(R Z940 u23 23),Z5452,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z2056 u56 56),(R Z6064 u28 28),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3328,(R Z6954 u104 104),Z3328,Z3328⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨Z141,(R Z4809 u117 117),Z141,Z141⟩,⟨Z1389,(R Z5588 u106 106),Z1389,Z1389⟩,⟨(R u107 Z2432 107),Z6368,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3644,Z7532,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5104 u84 84) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1698 65),Z5700,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6618,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3863⟩,⟨⟨(R u71 Z745 71),(R Z5254 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1919,(R Z5859 u117 117),Z1919,Z1919⟩,⟨(R u121 Z3048 121),(R Z6819 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4248⟩,⟨⟨(R Z1046 u23 23),(R Z5484 u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6106,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3384,(R Z7050 u75 75),Z3384,Z3384⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4636 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1119,(R (R Z5517 u93 93) u117 117),Z1119,Z1119⟩,⟨Z2302,(R Z6166 u119 119),Z2302,Z2302⟩,⟨Z3472,(R Z7134 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z247,(R Z4845 u117 117),Z247,Z247⟩,⟨(R Z1471 u30 30),(R Z5628 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2512 57),Z6426,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3733,(R Z7741 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z5138 u84 84) u106 106),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1760 u106 106),(R Z5748 u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2837,Z6713,Z2837,Z2837⟩,(R Z3918 u93 93)⟩,⟨⟨(R u65 Z840 65),Z5296,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5984,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u62 Z3181 62),(R Z6869 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4702,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5538 u93 93) u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2346,(R Z6208 u75 75),Z2346,Z2346⟩,⟨Z3530,(R Z7220 u75 75),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z322 71),Z4883,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1588,(R Z5653 u106 106),Z1588,Z1588⟩,⟨(R u116 Z2590 116),(R Z6474 u104 104),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3778⟩,⟨⟨(R u14 Z606 14),(R (R Z5174 u84 84) u117 117),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1819,(R (R Z5779 u106 106) u117 117),Z1819,Z1819⟩,⟨(R (R u57 Z2948 57) u58 58),Z6741,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,Z4027⟩,⟨⟨Z887,(R (R Z5427 u93 93) u117 117),Z887,Z887⟩,⟨(R u71 Z2018 71),Z6030,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z6901 u75 75),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4762 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1358,(R Z5567 u93 93),Z1358,Z1358⟩,⟨(R (R Z2396 u78 78) u106 106),Z6268,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3595,(R (R Z7357 u28 28) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z341 7),(R Z5065 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5683 u117 117),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2655,(R (R Z6568 u28 28) u119 119),Z2655,Z2655⟩,Z3825⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5225 u93 93) u106 106),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1876,Z5831,Z1876,Z1876⟩,⟨(R u121 Z2964 121),(R Z6769 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4175 u84 84) u117 117)⟩,⟨⟨(R Z966 u84 84),Z5459,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2100 57),Z6074,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3341,(R Z6972 u28 28),Z3341,Z3341⟩,(R Z4474 u106 106)⟩⟩,⟨⟨⟨Z163,(R Z4815 u93 93),Z163,Z163⟩,⟨(R Z1393 u75 75),Z5593,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2437,Z6378,Z2437,Z2437⟩,⟨Z3651,(R Z7547 u104 104),Z3651,Z3651⟩⟩,⟨⟨Z440,(R (R Z5109 u84 84) u93 93),Z440,Z440⟩,⟨(R u65 Z1704 65),(R Z5709 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2726,(R Z6634 u104 104),Z2726,Z2726⟩,Z3873⟩,⟨⟨(R u16 (R u14 Z759 14) 16),Z5262,(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨(R Z1923 u117 117),Z5868,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6840 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4322⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5490 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6118,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3390,(R Z7058 u28 28),Z3390,Z3390⟩,Z4545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4650,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R Z5522 u93 93) u106 106),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2313,(R Z6180 u75 75),Z2313,Z2313⟩,⟨Z3501,Z7152,Z3501,Z3501⟩⟩,⟨⟨Z292,(R Z4860 u106 106),Z292,Z292⟩,⟨Z1553,Z5633,Z1553,Z1553⟩,⟨(R u121 Z2541 121),Z6438,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3739,(R Z7748 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u16 Z547 16),(R (R Z5150 u84 84) u106 106),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R Z1764 u106 106),(R Z5763 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2849 u23 23) u56 56),Z6719,(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,Z3947⟩,⟨⟨(R u65 Z853 65),Z5305,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1977,Z5996,Z1977,Z1977⟩,⟨(R u126 Z3199 126),Z6885,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4384 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4715 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1276 121),(R (R Z5544 u93 93) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2354 62),(R Z6224 u75 75),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3564,(R (R Z7250 u28 28) u75 75),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z327 71),Z4888,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1600 u93 93),(R Z5659 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2629,(R Z6534 u28 28),Z2629,Z2629⟩,Z3784⟩,⟨⟨Z638,(R Z5182 u84 84),Z638,Z638⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5785 u106 106) u117 117),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z2952 121),(R Z6747 u119 119),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4138 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5435,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2032,Z6038,Z2032,Z2032⟩,⟨Z3318,(R Z6922 u28 28),Z3318,Z3318⟩,(R Z4429 u106 106)⟩⟩,⟨⟨⟨Z88,Z4778,Z88,Z88⟩,⟨(R Z1363 u28 28),(R (R Z5573 u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2417,(R Z6292 u119 119),Z2417,Z2417⟩,⟨Z3613,(R Z7491 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z5071 u84 84),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u1 Z1668 1),Z5688,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2694 116),(R Z6584 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3837⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5233 u93 93),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1893,(R Z5839 u117 117),Z1893,Z1893⟩,⟨(R u57 Z3019 57),(R Z6796 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4196⟩,⟨⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R Z5466 u106 106),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6082 u104 104),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3355,(R (R Z6996 u28 28) u104 104),Z3355,Z3355⟩,Z4494⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4824 u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1439,Z5601,Z1439,Z1439⟩,⟨Z2441,Z6390,Z2441,Z2441⟩,⟨Z3675,(R Z7589 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z5117 u84 84) u106 106),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1718,(R (R Z5713 u106 106) u117 117),Z1718,Z1718⟩,⟨Z2735,(R Z6652 u119 119),Z2735,Z2735⟩,Z3877⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z5270 u106 106),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1927,Z5958,Z1927,Z1927⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z6845 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,Z4340⟩,⟨⟨Z1086,Z5498,Z1086,Z1086⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6130 u28 28),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3427,(R Z7063 u104 104),Z3427,Z3427⟩,(R Z4564 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28841 ok28841)
