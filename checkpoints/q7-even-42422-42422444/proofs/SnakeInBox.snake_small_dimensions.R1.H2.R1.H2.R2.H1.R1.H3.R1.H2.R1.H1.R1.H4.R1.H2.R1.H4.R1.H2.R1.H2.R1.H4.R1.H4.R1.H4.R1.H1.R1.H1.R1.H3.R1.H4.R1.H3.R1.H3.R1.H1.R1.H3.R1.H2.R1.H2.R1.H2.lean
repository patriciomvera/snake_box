import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s44210 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227973) (lf 8781532967083465801750) (lf 155653)) (node (lf 53328528777241) (lf 8412580072309605793816) (lf 53328528777241) (lf 53328528777241)) (node (lf 15369543875) (lf 8855446061760190873654) (lf 15369543875) (lf 15369543875)) (node (lf 1062977070777794724) (lf 5460866824533992112136) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1206988890464952324) (lf 3375481) (lf 1044939578160955428) (lf 1206988890464952324)) (node (lf 125906229502117) (lf 8855256896282189807644) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893198019) (lf 1026930673317609544) (lf 13893198019) (lf 13893198019)) (node (lf 62129856897103) (lf 7305649318299359805448) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 15944596496403) (lf 94567060553772) (lf 15944596496403) (lf 15944596496403)) (node (lf 7583670289) (lf 9150404810258172526636) (lf 7583670289) (lf 7583670289)) (node (lf 1728595) (lf 1130491476527284232) (lf 1728595) (lf 1728595)) (node (lf 25233924214) (lf 7231799293808627335180) (lf 25233924214) (lf 25233924214))) (node (node (lf 1946378259) (lf 136348770959450) (lf 1946378259) (lf 1946378259)) (node (lf 4228210715) (lf 8265042163909842763828) (lf 4228210715) (lf 4228210715)) (node (lf 191321466421276) (lf 1130493677161185312) (lf 191321466421276) (lf 191321466421276)) (node (lf 3277077) (lf 8191102047635353419796) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3342667) (lf 6272631660065350516762) (lf 1204363)) (node (lf 123708011454621) (lf 9150548914451132366872) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687883331) (lf 8486403099391829803072) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805324288199) (lf 5682263782215928414216) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1433745) (lf 3539327) (lf 7453376409769309945894) (lf 1433745)) (node (lf 127005875364007) (lf 8855337961075482624028) (lf 127005875364007) (lf 127005875364007)) (node (lf 129756332327052) (lf 1008923971389489238) (lf 129756332327052) (lf 129756332327052)) (node (lf 202317723713616) (lf 7674611221371986198536) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 12147925125) (lf 1116991672695062580) (lf 12147925125) (lf 12147925125)) (node (lf 12148170915) (lf 963864884297777196) (lf 12148170915) (lf 12148170915)) (node (lf 47834326425623) (lf 1130493675819008012) (lf 47834326425623) (lf 47834326425623)) (node (lf 210014640652382) (lf 7674566187574735667212) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1946378253) (lf 1117024658043895920) (lf 1946378253) (lf 1946378253)) (node (lf 35738356211743) (lf 98963160776756) (lf 35738356211743) (lf 35738356211743)) (node (lf 123160269275294) (lf 1130514568150859812) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211553) (lf 8781541973183208931348) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 7231871362397781671968) (lf 4630683653)) (node (lf 6644097059) (lf 1080947480969691160) (lf 6644097059) (lf 6644097059)) (node (lf 1646665) (lf 1116998268757950528) (lf 1646665) (lf 1646665)) (node (lf 15638257893) (lf 6124994647185017716744) (lf 15638257893) (lf 15638257893))) (node (node (lf 5435957261) (lf 83571944275992) (lf 1044943977952362558) (lf 5435957261)) (node (lf 783720904639398026) (lf 8486511165991677591580) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 1117015860944044122) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 7674737322161552801800) (lf 811059) (lf 811059))) (node (node (lf 118209782210711) (lf 105562176700480) (lf 118209782210711) (lf 118209782210711)) (node (lf 846776247694688404) (lf 9150593961442522431532) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14430036119) (lf 1130496974890811412) (lf 14430036119) (lf 14430036119)) (node (lf 3252619) (lf 6051207677487115059220) (lf 3252619) (lf 3252619))) (node (node (lf 846763051944411276) (lf 7895981166252251250712) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575585) (lf 1116991671688314932) (lf 12953575585) (lf 12953575585)) (node (lf 141302345375905) (lf 1130512369530224682) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260715) (lf 6272613643467817746454) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122313) (lf 3457387) (lf 7674737335355692335136) (lf 1122313)) (node (lf 55528894275589) (lf 7896017197248293535772) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912455598217) (lf 8265105225299742343240) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076604459) (lf 1044919785072312328) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3422724115) (lf 1026906486007955484) (lf 8191291226307494019142) (lf 3422724115)) (node (lf 103915460010125) (lf 7896017206044386557996) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716465226540187664) (lf 1117015860944126048) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121147495) (lf 5903624713299868942348) (lf 8121147495) (lf 8121147495))) (node (node (lf 84122774184073) (lf 1117002667811340360) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 8412535051706494795828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2039961) (lf 1130517865746268182) (lf 2039961) (lf 2039961)) (node (lf 3260681) (lf 6272613642368306118676) (lf 3260681) (lf 3260681))) (node (node (lf 14966595743) (lf 8855247886883911794712) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 8855337975369133785142) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 1130534361507938372) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 7674593214670058078230) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 1044943975268007958) (lf 548883)) (node (lf 53330676293657) (lf 900803494398197784) (lf 53330676293657) (lf 53330676293657)) (node (lf 15369576645) (lf 8855464076158700388406) (lf 15369576645) (lf 15369576645)) (node (lf 56631493189671) (lf 6051162634893771505672) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10537279629) (lf 3473785) (lf 1044943976207532068) (lf 10537279629)) (node (lf 1368103) (lf 864776896402423836) (lf 1368103) (lf 1368103)) (node (lf 14027415693) (lf 8855473093253559795784) (lf 14027415693) (lf 14027415693)) (node (lf 7449960527) (lf 8781388844198808289288) (lf 7449960527) (lf 7449960527))) (node (node (lf 83417800140907063963435012) (lf 819754097288069172) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 167133283975184) (lf 8265006130714777223212) (lf 167133283975184) (lf 167133283975184)) (node (lf 12470404365078690807826) (lf 1130507969201946632) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2040055) (lf 1044917586317459468) (lf 2040055) (lf 2040055))) (node (node (lf 10404368998033204142098) (lf 1080987064931844192) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 172626681348122) (lf 8855337974269622157364) (lf 172626681348122) (lf 172626681348122)) (node (lf 6510338135) (lf 1130511269347491872) (lf 6510338135) (lf 6510338135)) (node (lf 3277079) (lf 7305766418486741418004) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3342673) (lf 7305658335394219212826) (lf 1597587)) (node (lf 8264866511433774596240) (lf 1080947480969560088) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12027736550504451858498) (lf 963875879414054976) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 135805726941383) (lf 6272559592575707807752) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695883) (lf 774702708119928856) (lf 8781541983078813581350) (lf 1695883)) (node (lf 15637733541) (lf 8412679153700431380508) (lf 15637733541) (lf 15637733541)) (node (lf 6376005711) (lf 1026938369899003990) (lf 6376005711) (lf 6376005711)) (node (lf 141303419363537) (lf 7305766411889671651336) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 47830433718291) (lf 100064886997046) (lf 47830433718291) (lf 47830433718291)) (node (lf 819754100241744018) (lf 963864885371519020) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 65426780905495) (lf 1130511268005314572) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249018097) (lf 7231871351402665394188) (lf 17249018097) (lf 17249018097))) (node (node (lf 88521223397517) (lf 6715317487938654404632) (lf 88521223397517) (lf 88521223397517)) (node (lf 516127) (lf 8486511179185817124916) (lf 516127) (lf 516127)) (node (lf 6510338129) (lf 1130534359360454692) (lf 6510338129) (lf 6510338129)) (node (lf 3195173) (lf 1044949472692011028) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3391845) (lf 1044926383752790048) (lf 13221568645)) (node (lf 15235063971) (lf 7084324429206577840156) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 9150593972437638709312) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016103) (lf 7305586267904576503816) (lf 16712016103) (lf 16712016103))) (node (node (lf 270353) (lf 774704906874748956) (lf 1071984267414585406) (lf 270353)) (node (lf 95668988559498) (lf 8486529180390187106332) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040714439) (lf 126450951569498) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 7674755336560062316552) (lf 2023651) (lf 2023651))) (node (node (lf 7896026205551489900678) (lf 105562176831552) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 34638307581975) (lf 9150611975841031946284) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761481) (lf 1130517865612050452) (lf 1761481) (lf 1761481)) (node (lf 3318163) (lf 7231799298206673846292) (lf 3318163) (lf 3318163))) (node (node (lf 2214846487) (lf 8486276976612030644248) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620231151776) (lf 864791190053584950) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7181475939) (lf 138004279935018) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 7674566193072293806102) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740205143287027277828) (lf 3309935) (lf 7674755349754201849888) (lf 9740205143287027277828)) (node (lf 11611185315) (lf 8486313007608072929308) (lf 11611185315) (lf 11611185315)) (node (lf 15638077641) (lf 8855401035659521736776) (lf 15638077641) (lf 15638077641)) (node (lf 1630361895557480490) (lf 7010483398720960593928) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5570224147) (lf 1116978478823964700) (lf 8191291228506517274698) (lf 5570224147)) (node (lf 1062952877763674252) (lf 8486313016404165951532) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16174948559) (lf 9150621013826612281444) (lf 16174948559) (lf 16174948559)) (node (lf 974935) (lf 7231790286609372577804) (lf 974935) (lf 974935))) (node (node (lf 10268893321) (lf 1026938371845161046) (lf 10268893321) (lf 10268893321)) (node (lf 12953510041) (lf 9150404814656219037748) (lf 12953510041) (lf 12953510041)) (node (lf 1117015867253129368) (lf 1130491477735243802) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3244301) (lf 7674566191972782178324) (lf 3244301) (lf 3244301))) (node (node (lf 12819095703) (lf 7896026202248525037592) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 8412679167994082541622) (lf 15235342531) (lf 15235342531)) (node (lf 1603336999258325028) (lf 138004280164422) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359035) (lf 7305676347593705472022) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 1044957169407737878) (lf 1138821)) (node (lf 87046201075363972919787536) (lf 900803495471939608) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1613957) (lf 9150620988537844842550) (lf 1613957) (lf 1613957)) (node (lf 13208400242012121219142) (lf 7231754255613330292744) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 11611119757) (lf 3219847) (lf 7305766428382346068006) (lf 11611119757)) (node (lf 161635054829607) (lf 864776897476165660) (lf 161635054829607) (lf 161635054829607)) (node (lf 15906513093) (lf 1008923970718351446) (lf 15906513093) (lf 15906513093)) (node (lf 132507192058031) (lf 7305658325498614562824) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339626131) (lf 98965106933812) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 9150449846254446313516) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 1130517864806744072) (lf 14430134467) (lf 14430134467)) (node (lf 2105595) (lf 6272586616372495335436) (lf 2105595) (lf 2105595))) (node (node (lf 85772310036618) (lf 1080989264223535204) (lf 85772310036618) (lf 85772310036618)) (node (lf 12685058221) (lf 8412679166894570913844) (lf 12685058221) (lf 12685058221)) (node (lf 6376087631) (lf 1130525562998865952) (lf 6376087631) (lf 6376087631)) (node (lf 3490073) (lf 7674728321559367811092) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3424599) (lf 7453376403172240179226) (lf 872488965)) (node (lf 8265006124671490523280) (lf 1008889886529028120) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 127007486173379) (lf 963875880487796800) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870068535266394278) (lf 7453151213295266594824) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1433759) (lf 864774700399067160) (lf 1044939578563608618) (lf 1433759)) (node (lf 1908901) (lf 9150548916650155622428) (lf 1908901) (lf 1908901)) (node (lf 7449731147) (lf 8855473100950141190230) (lf 7449731147) (lf 7449731147)) (node (lf 1153054011731837160) (lf 1044939576281907208) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 47832446984211) (lf 100064618692662) (lf 47832446984211) (lf 47832446984211)) (node (lf 169328347856916) (lf 1035922479141044268) (lf 169328347856916) (lf 169328347856916)) (node (lf 12618104422856248573974) (lf 1130525561656688652) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17248952513) (lf 1044928581433901068) (lf 17248952513) (lf 17248952513))) (node (node (lf 103914386186381) (lf 702645110793535512) (lf 103914386186381) (lf 103914386186381)) (node (lf 105565935550622) (lf 8486529193584326639668) (lf 105565935550622) (lf 105565935550622)) (node (lf 1585320401457250336) (lf 1130512369261789222) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211559) (lf 1071984264596013076) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3359079) (lf 1044939577892519968) (lf 11074183301)) (node (lf 12013887651) (lf 8264916049926136627228) (lf 12013887651) (lf 12013887651)) (node (lf 1477224663142137864) (lf 9150611986836148224064) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16175145189) (lf 1044917586049024008) (lf 16175145189) (lf 16175145189))) (node (node (lf 10805715085) (lf 819740903148535836) (lf 8781541999571487998020) (lf 10805715085)) (node (lf 24741897609229) (lf 8855473069064303984668) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 136347495776346) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056403) (lf 8191291192222633558024) (lf 2056403) (lf 2056403))) (node (node (lf 13745439023113) (lf 1116998270033264704) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512780695877238806) (lf 1080958476085968940) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711950551) (lf 1130491477466808342) (lf 16711950551) (lf 16711950551)) (node (lf 3449251) (lf 8191029990041315360788) (lf 3449251) (lf 3449251))) (node (node (lf 4228112411) (lf 7084360455804573614104) (lf 4228112411) (lf 4228112411)) (node (lf 5570601027) (lf 864791191127326774) (lf 5570601027) (lf 5570601027)) (node (lf 6913024067) (lf 1130514569895690302) (lf 6913024067) (lf 6913024067)) (node (lf 3309873) (lf 7231862349700968775702) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7379382255801213173892) (lf 3441009) (lf 6272640672762163413028) (lf 7379382255801213173892)) (node (lf 125906229436579) (lf 7084369465202851627036) (lf 125906229436579) (lf 125906229436579)) (node (lf 8560226109437932765320) (lf 109958277054536) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941733) (lf 7674566185375712411656) (lf 1941733) (lf 1941733))) (node (node (lf 12013707411) (lf 900814492534374444) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 7084369473998944649260) (lf 12819226795) (lf 12819226795)) (node (lf 14027399313) (lf 1080990361923174502) (lf 14027399313) (lf 14027399313)) (node (lf 7986667575) (lf 8191020978444014092300) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268876937) (lf 1117010364392734806) (lf 10268876937) (lf 10268876937)) (node (lf 1581237) (lf 8265006135112823734324) (lf 1581237) (lf 1581237)) (node (lf 6107586635) (lf 1130507970409906202) (lf 6107586635) (lf 6107586635)) (node (lf 3211535) (lf 6272631656766815633428) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 8486322012608304431128) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 1008906378532306998) (lf 1613893) (lf 1613893)) (node (lf 125909316706469) (lf 138004280197194) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522875) (lf 7305766419586253045782) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3195211) (lf 6272613645666841002010) (lf 1138823)) (node (lf 106113677893785) (lf 8265105198911463276568) (lf 106113677893785) (lf 106113677893785)) (node (lf 56629748359235) (lf 7896107289032050409536) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108608643271) (lf 8190984947447971807240) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 148439304486928) (lf 3408255) (lf 7674728331454972461094) (lf 148439304486928)) (node (lf 12282355879) (lf 900805693421453340) (lf 12282355879) (lf 12282355879)) (node (lf 129756332376260) (lf 1080981565830021206) (lf 129756332376260) (lf 129756332376260)) (node (lf 1080995317645164718) (lf 1044926382142177288) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10268876933) (lf 1035926879402246196) (lf 10268876933) (lf 10268876933)) (node (lf 450611) (lf 8412616112101741101100) (lf 450611) (lf 450611)) (node (lf 14094467220) (lf 1130484879725854732) (lf 14094467220) (lf 14094467220)) (node (lf 2105533) (lf 6272613637970259607564) (lf 2105533) (lf 2105533))) (node (node (lf 18143888236557) (lf 1117019160754192486) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 9150548929844295155764) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 1130496975964553252) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244315) (lf 7453376399873705295892) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409392645) (lf 3277149) (lf 7010501426313609642016) (lf 1409392645)) (node (lf 3422855203) (lf 1026904285038542872) (lf 3422855203) (lf 3422855203)) (node (lf 8486430125394151096454) (lf 1026926274868363328) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 8781316786604770230280) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187857) (lf 83572212580376) (lf 7305793463174249873470) (lf 1187857)) (node (lf 1400875) (lf 85769021243420) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 9150666042126304673878) (lf 14027448523) (lf 14027448523)) (node (lf 1153054011597586640) (lf 8191237149027105013768) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10256777044239291973655) (lf 1116992772475125814) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12148170901) (lf 8412724198492798189612) (lf 12148170901) (lf 12148170901)) (node (lf 14967038151) (lf 1130488178797658132) (lf 14967038151) (lf 14967038151)) (node (lf 3187075) (lf 7674737324360576057356) (lf 3187075) (lf 3187075))) (node (node (lf 103914386137229) (lf 702645111867277336) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 1035926877456089140) (lf 1581121) (lf 1581121)) (node (lf 123710025113761) (lf 138004279902246) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326247) (lf 7305604289999667413014) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122439) (lf 3506535) (lf 8191237162221244547104) (lf 1122439)) (node (lf 29140078338083) (lf 9150359765465805717532) (lf 29140078338083) (lf 29140078338083)) (node (lf 128107132035271) (lf 1080969471202246720) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145161) (lf 7231817306008113594376) (lf 16175145161) (lf 16175145161))) (node (node (lf 14027071633) (lf 963856091493089308) (lf 1071984267817238596) (lf 14027071633)) (node (lf 95119232770189) (lf 9150666010240467468316) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750363153) (lf 8855464099248444571744) (lf 53331750363153) (lf 53331750363153)) (node (lf 1728691) (lf 8781650052977196253192) (lf 1728691) (lf 1728691))) (node (node (lf 1261021641035644936) (lf 1026930675263766600) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16577454263) (lf 7379517383576880857140) (lf 16577454263) (lf 16577454263)) (node (lf 2040033) (lf 1130507970141470742) (lf 2040033) (lf 2040033)) (node (lf 3383707) (lf 7305604288900155785236) (lf 3383707) (lf 3383707))) (node (node (lf 6375858207) (lf 8264952076524132401176) (lf 6375858207) (lf 6375858207)) (node (lf 6644359235) (lf 900819987072614454) (lf 6644359235) (lf 6644359235)) (node (lf 15369789603) (lf 1130534361105285182) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 1044925283570057238) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1663115) (lf 3391859) (lf 7305676355290286866468) (lf 1663115)) (node (lf 12148056197) (lf 8264961085922410414108) (lf 12148056197) (lf 12148056197)) (node (lf 1486237360290619458) (lf 8486511190180933402696) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 62129856929895) (lf 6125057697579801018376) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161207443) (lf 1008900883859898412) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 8264961094718503436332) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353737) (lf 1130480481410842632) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577781943) (lf 5903633720499123699724) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805780617) (lf 126453166162010) (lf 10805780617) (lf 10805780617)) (node (lf 2040001) (lf 8855301945472603127860) (lf 2040001) (lf 2040001)) (node (lf 52232909840411) (lf 1130517866014703642) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 7231871355800711905300) (lf 3326223) (lf 3326223))) (node (node (lf 53328528793625) (lf 7379562404179991855128) (lf 53328528793625) (lf 53328528793625)) (node (lf 13490495683) (lf 1116992771199811638) (lf 13490495683) (lf 13490495683)) (node (lf 1062977070778040516) (lf 1130534362313244752) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3440961) (lf 7453367393773962166294) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 286725) (lf 3293509) (lf 7453376400973216923670) (lf 286725)) (node (lf 53330676293661) (lf 8486367048604578218008) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646789) (lf 9150593966940080570422) (lf 1646789) (lf 1646789)) (node (lf 1892455) (lf 5534653800828964536328) (lf 1892455) (lf 1892455))) (node (node (lf 1206988891270283277) (lf 3408249) (lf 7305793448880598712356) (lf 1206988891270283277)) (node (lf 125905692565637) (lf 9150404801462079504412) (lf 125905692565637) (lf 125905692565637)) (node (lf 113263322349706) (lf 8855464086054305038408) (lf 113263322349706) (lf 113263322349706)) (node (lf 7584211023) (lf 7453223270889304653832) (lf 7584211023) (lf 7584211023))) (node (node (lf 29138736029715) (lf 94567328989228) (lf 29138736029715) (lf 29138736029715)) (node (lf 7583834129) (lf 7379562415175108132908) (lf 7583834129) (lf 7583834129)) (node (lf 6107619411) (lf 1130493675550572552) (lf 6107619411) (lf 6107619411)) (node (lf 25233924214) (lf 7305586270103599759372) (lf 25233924214) (lf 25233924214))) (node (node (lf 6107144219) (lf 1026943869403299936) (lf 6107144219) (lf 6107144219)) (node (lf 172627486720042) (lf 8412616116499787612212) (lf 172627486720042) (lf 172627486720042)) (node (lf 1826911) (lf 1130494776672829472) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 8781397857995132813332) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3178833) (lf 7305649328194964455450) (lf 1335435)) (node (lf 123708011454617) (lf 1008889885857890328) (lf 123708011454617) (lf 123708011454617)) (node (lf 56630687948871) (lf 900825485704495168) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 5903624711100845686792) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695889) (lf 702645113813434392) (lf 7674737338654227218470) (lf 1695889)) (node (lf 8486322024707295297670) (lf 9150485866255372320796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 8855446079352376918102) (lf 1695823) (lf 1695823)) (node (lf 132507192107241) (lf 8191120055436793167880) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6641530511650192507012) (lf 1116991672963498036) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170899) (lf 8265105209906579554348) (lf 12148170899) (lf 12148170899)) (node (lf 65427317907527) (lf 1130494775330652172) (lf 65427317907527) (lf 65427317907527)) (node (lf 210014640652350) (lf 8191075021639542636556) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 18143888187405) (lf 1117024658312331376) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592311) (lf 1080962874132348980) (lf 4362592311) (lf 4362592311)) (node (lf 1008928926440472734) (lf 1130517866685792292) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244321) (lf 7674755343157132083220) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 7305658338692754096160) (lf 4630814725)) (node (lf 11208532131) (lf 1116976278525526040) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 8412724209487914467392) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905372803303) (lf 6272568599774962565128) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2214731785) (lf 83572212711448) (lf 1044946176975650878) (lf 2214731785)) (node (lf 783720904639398026) (lf 1008892085552283676) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 125351439925338) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 8191246156226359771144) (lf 679987) (lf 679987))) (node (node (lf 6715326495144419672198) (lf 1008911878707740736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 8486529189186280128556) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 1130507970007253012) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260675) (lf 6124994653782087483412) (lf 3260675) (lf 3260675))) (node (node (lf 846764701413179532) (lf 774702704831594520) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 17248559295) (lf 9150666023434607001652) (lf 17248559295) (lf 17248559295)) (node (lf 1153045214564843680) (lf 1130514568553513002) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3309867) (lf 7010483406417541988374) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852209157) (lf 3539307) (lf 8191246169420499304480) (lf 40133852209157)) (node (lf 10773132750418740527108) (lf 810733700873879580) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15638012101) (lf 8412679177889687191624) (lf 15638012101) (lf 15638012101)) (node (lf 1630363545429098570) (lf 6051252706886319079432) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5570207763) (lf 1035913685262712860) (lf 1044949476047454278) (lf 5570207763)) (node (lf 846771849111306380) (lf 810742496966901804) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396716473473078771728) (lf 9150666047623862812768) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8121147479) (lf 6124985642184786214924) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893333) (lf 1117002668079775816) (lf 10268893333) (lf 10268893333)) (node (lf 12953510069) (lf 8486322028001467220020) (lf 12953510069) (lf 12953510069)) (node (lf 16711950537) (lf 1130525562327777302) (lf 16711950537) (lf 16711950537)) (node (lf 3293449) (lf 7231844334202947633172) (lf 3293449) (lf 3293449))) (node (node (lf 10671579287) (lf 9150395792063801491480) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 9150485880549023481910) (lf 15235326147) (lf 15235326147)) (node (lf 55531981545509) (lf 1130514570432561222) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424567) (lf 8191102048734865047574) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548899) (lf 3293511) (lf 7674755344256643710998) (lf 548899)) (node (lf 87045020344130017658339344) (lf 8265042148516679974936) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13490495621) (lf 9150611981338590085174) (lf 13490495621) (lf 13490495621)) (node (lf 65428391780391) (lf 6124949611188743929864) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 11611021453) (lf 3506553) (lf 8781541981979301953572) (lf 11611021453)) (node (lf 56628540137507) (lf 8265006121918684200988) (lf 56628540137507) (lf 56628540137507)) (node (lf 15906463941) (lf 1080973869248757832) (lf 15906463941) (lf 15906463941)) (node (lf 7449927759) (lf 6272640657369000624136) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182728842672787832836) (lf 819754097556504628) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1369155863667114000) (lf 8412580083304722071596) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 1761491) (lf 1130511267736879112) (lf 1761491) (lf 1761491)) (node (lf 17249018089) (lf 8781325796003048243212) (lf 17249018089) (lf 17249018089))) (node (node (lf 87421711769747) (lf 1117015861950873696) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953559221) (lf 9150485879449511854132) (lf 12953559221) (lf 12953559221)) (node (lf 6510338127) (lf 1130512368859136032) (lf 6510338127) (lf 6510338127)) (node (lf 3293463) (lf 7674701299961603538964) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597603) (lf 3162451) (lf 7010528444612839030810) (lf 1597603)) (node (lf 8265006124671624773784) (lf 1116976278525394968) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12027736550504854519879) (lf 8265105220901695832128) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 131407143297191) (lf 7010429355525432049672) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302663) (lf 810731504870522904) (lf 8191291208715307974694) (lf 1302663)) (node (lf 1368201) (lf 8486466129995403804700) (lf 1368201) (lf 1368201)) (node (lf 7449747535) (lf 8855464093750886432854) (lf 7449747535) (lf 7449747535)) (node (lf 132507057856721) (lf 7453340364479616499720) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 30238650343447) (lf 1008906381149601846) (lf 30238650343447) (lf 30238650343447)) (node (lf 1482805) (lf 9150548925446248644652) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672326) (lf 1130512367516958732) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249018081) (lf 7305658327697637818380) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914654638235) (lf 7084252369413516525592) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691372719) (lf 1008905279691817012) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510338081) (lf 1130496976098770982) (lf 6510338081) (lf 6510338081)) (node (lf 3227941) (lf 8781587009179482718228) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3424613) (lf 7305676353091263610912) (lf 10000375941)) (node (lf 11476983971) (lf 7379472334386467536924) (lf 11476983971) (lf 11476983971)) (node (lf 1477224663142154308) (lf 8486529200181396406336) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 15638257865) (lf 7453160220494521352200) (lf 15638257865) (lf 15638257865))) (node (node (lf 5436088337) (lf 774704907143184412) (lf 7674737355146901635140) (lf 5436088337)) (node (lf 1417261) (lf 1026906484061798428) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1080990361923141722) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 8191264170624869285896) (lf 2023635) (lf 2023635))) (node (node (lf 7896026205551422750854) (lf 105562445267008) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424633159703) (lf 1035922479409578028) (lf 65424633159703) (lf 65424633159703)) (node (lf 2040023) (lf 1130525562193559572) (lf 2040023) (lf 2040023)) (node (lf 3326211) (lf 7305586274501646270484) (lf 3326211) (lf 3326211))) (node (node (lf 4228128799) (lf 774702705905336344) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 8265006136212335362102) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 1130534359763107882) (lf 6778806339) (lf 6778806339)) (node (lf 3211569) (lf 8191075027137100775446) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1188989885118226436) (lf 3342703) (lf 1044949473497317408) (lf 1188989885118226436)) (node (lf 12148056227) (lf 810733701947621404) (lf 12148056227) (lf 12148056227)) (node (lf 14027399305) (lf 9150548940839411433544) (lf 14027399305) (lf 14027399305)) (node (lf 16175177957) (lf 7231844327605877866504) (lf 16175177957) (lf 16175177957))) (node (node (lf 5570256915) (lf 810742499986800684) (lf 1044957173300052048) (lf 5570256915)) (node (lf 8707709974640019669132) (lf 810742498040643628) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573321) (lf 1080989262411546724) (lf 123709085573321) (lf 123709085573321)) (node (lf 974903) (lf 7305577262904345001996) (lf 974903) (lf 974903))) (node (node (lf 10268893321) (lf 1035945571099918422) (lf 10268893321) (lf 10268893321)) (node (lf 16711688375) (lf 7379562419573154644020) (lf 16711688375) (lf 16711688375)) (node (lf 6376087635) (lf 1130493676758532122) (lf 6376087635) (lf 6376087635)) (node (lf 3260685) (lf 8191075026037589147668) (lf 3260685) (lf 3260685))) (node (node (lf 14966579351) (lf 819738701105381400) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 8486466144289054965814) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 1130534361642156102) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391803) (lf 7453250300183650320406) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 1071984264730230806) (lf 1204357)) (node (lf 106113677910173) (lf 8855337958876459368472) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369543813) (lf 1080963973644107830) (lf 15369543813) (lf 15369543813)) (node (lf 13208400242012121219110) (lf 7305541231908302716936) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 6346382602072256233604) (lf 3416479) (lf 7674701309857208188966) (lf 6346382602072256233604)) (node (lf 1324114369164140578) (lf 8855301932278463594524) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14027366541) (lf 1026938369496268886) (lf 14027366541) (lf 14027366541)) (node (lf 131957436235982) (lf 7453232278088559411208) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10537312403) (lf 98965375369268) (lf 10537312403) (lf 10537312403)) (node (lf 3691421747) (lf 7896107278036934131756) (lf 3691421747) (lf 3691421747)) (node (lf 1728709) (lf 1130525561388253192) (lf 1728709) (lf 1728709)) (node (lf 2056429) (lf 7305604284502109274124) (lf 2056429) (lf 2056429))) (node (node (lf 86871821664394) (lf 1117018060974129252) (lf 86871821664394) (lf 86871821664394)) (node (lf 12685058205) (lf 8486466143189543338036) (lf 12685058205) (lf 12685058205)) (node (lf 6376087583) (lf 138004279853088) (lf 6376087583) (lf 6376087583)) (node (lf 3522841) (lf 8191237155624174780436) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 7674737332057157451802) (lf 1409359877)) (node (lf 1335331) (lf 8855446045267516456984) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 8855401031261475225664) (lf 127008023044291) (lf 127008023044291)) (node (lf 8781695141208057757862) (lf 7674512142180183867400) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695903) (lf 900803497418096664) (lf 8781505956480817807402) (lf 1695903)) (node (lf 15637717129) (lf 1008892084881145884) (lf 15637717129) (lf 15637717129)) (node (lf 6375989319) (lf 9150621006130030886998) (lf 6375989319) (lf 6375989319)) (node (lf 1085498367919587536) (lf 7305793433487435923464) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 47832447049751) (lf 100064887128118) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387137825643986964) (lf 94565114265644) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967038163) (lf 138004279689228) (lf 14967038163) (lf 14967038163)) (node (lf 17248821441) (lf 7305766414088694906892) (lf 17248821441) (lf 17248821441))) (node (node (lf 88521223348365) (lf 8264843990133075312664) (lf 88521223348365) (lf 88521223348365)) (node (lf 105565935485086) (lf 1026919678201331764) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101321425) (lf 1130514568285077542) (lf 15101321425) (lf 15101321425)) (node (lf 3227943) (lf 5903651740395191353366) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3408231) (lf 7305793446681575456800) (lf 13221666949)) (node (lf 15235113123) (lf 8486276978811053899804) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614661) (lf 1035933474525855808) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712016101) (lf 8781325793804024987656) (lf 16712016101) (lf 16712016101))) (node (node (lf 14026940557) (lf 819740903416971292) (lf 1044946177378304068) (lf 14026940557)) (node (lf 3020201997) (lf 9150620974244193681436) (lf 3020201997) (lf 3020201997)) (node (lf 62127843434569) (lf 1117024657037197402) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056371) (lf 1044949471886704648) (lf 2056371) (lf 2056371))) (node (node (lf 18143619768329) (lf 963880280480464968) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282388631) (lf 1116987273641803820) (lf 12282388631) (lf 12282388631)) (node (lf 15101255833) (lf 1130493676490096662) (lf 15101255833) (lf 15101255833)) (node (lf 3482023) (lf 1044917586854330388) (lf 3482023) (lf 3482023))) (node (node (lf 6375596059) (lf 7379508360984463310872) (lf 6375596059) (lf 6375596059)) (node (lf 6644342851) (lf 8855301946572114755638) (lf 6644342851) (lf 6644342851)) (node (lf 7181459523) (lf 1130517868430622782) (lf 7181459523) (lf 7181459523)) (node (lf 3326257) (lf 7305649325995941199894) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1155211) (lf 3457393) (lf 7231871364596804927524) (lf 1155211)) (node (lf 12148121765) (lf 7379517370382741323804) (lf 12148121765) (lf 12148121765)) (node (lf 1663051) (lf 1080973869248626760) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 8191075019440519381000) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 963864887317676076) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 7379517379178834346028) (lf 16040452267) (lf 16040452267)) (node (lf 16175079633) (lf 1117019159479009382) (lf 16175079633) (lf 16175079633)) (node (lf 16712130791) (lf 1044916486805815308) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876937) (lf 123154362794074) (lf 10268876937) (lf 10268876937)) (node (lf 1482905) (lf 8412580087702768582708) (lf 1482905) (lf 1482905)) (node (lf 6107586587) (lf 1130511268944838682) (lf 6107586587) (lf 6107586587)) (node (lf 3244303) (lf 7305649324896429572116) (lf 3244303) (lf 3244303))) (node (node (lf 18144022470681) (lf 819738702179123224) (lf 18144022470681) (lf 18144022470681)) (node (lf 55530236715075) (lf 1026920777310224438) (lf 55530236715075) (lf 55530236715075)) (node (lf 130307766132933) (lf 1130534361910591562) (lf 130307766132933) (lf 130307766132933)) (node (lf 3350935) (lf 8191210135125922136086) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 7231844337501482516506) (lf 1204359)) (node (lf 123705863938201) (lf 8412679151501408124952) (lf 123705863938201) (lf 123705863938201)) (node (lf 47834058006599) (lf 900825484630753344) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608643239) (lf 1044912088490803208) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1187979) (lf 3441023) (lf 8191237165519779430438) (lf 1187979)) (node (lf 15503581351) (lf 8265042150715703230492) (lf 15503581351) (lf 15503581351)) (node (lf 114362766885004) (lf 1117010363385856086) (lf 114362766885004) (lf 114362766885004)) (node (lf 131407076245678) (lf 7231889363602151653384) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12147957909) (lf 98965107064884) (lf 12147957909) (lf 12147957909)) (node (lf 3691405347) (lf 900814490588217388) (lf 3691405347) (lf 3691405347)) (node (lf 1761367) (lf 1130485979237498892) (lf 1761367) (lf 1761367)) (node (lf 1941693) (lf 7231844329804901122060) (lf 1941693) (lf 1941693))) (node (node (lf 2214830107) (lf 131950455947370) (lf 2214830107) (lf 2214830107)) (node (lf 4362592311) (lf 1008905279020679220) (lf 4362592311) (lf 4362592311)) (node (lf 123160269340878) (lf 1130507971080994852) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277083) (lf 7674737328758622568468) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483134469) (lf 3211615) (lf 7231862355198526914592) (lf 2483134469)) (node (lf 6644080675) (lf 9150611964845915668504) (lf 6644080675) (lf 6644080675)) (node (lf 8486466154191170060422) (lf 1035933474257322048) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404901) (lf 5682272789415183171592) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1140957193) (lf 1008889888475185176) (lf 7674728344649111994430) (lf 1140957193)) (node (lf 7181017131) (lf 1080949679992815644) (lf 7181017131) (lf 7181017131)) (node (lf 14027448519) (lf 1026943867054456922) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 1044942874816839688) (lf 974947) (lf 974947))) (node (node (lf 10256777044239291965458) (lf 900825487650652224) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12685058213) (lf 8486511174787770613804) (lf 12685058213) (lf 12685058213)) (node (lf 16577716439) (lf 1130491477332590612) (lf 16577716439) (lf 16577716439)) (node (lf 3195139) (lf 1044943974596919308) (lf 3195139) (lf 3195139))) (node (node (lf 720662262378037388) (lf 9150287705672744402968) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362592289) (lf 8855473082258443518004) (lf 4362592289) (lf 4362592289)) (node (lf 17248821457) (lf 1130534359494672422) (lf 17248821457) (lf 17248821457)) (node (lf 3162411) (lf 7674539171474529533974) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1237127) (lf 3539303) (lf 1044942876427452448) (lf 1237127)) (node (lf 55528894275619) (lf 6715425576528734748700) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912455614601) (lf 1116998268758081600) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712016073) (lf 7305604282303086018568) (lf 16712016073) (lf 16712016073))) (node (node (lf 1204243) (lf 85771235835932) (lf 7674755370644922777670) (lf 1204243)) (node (lf 130303739125925) (lf 6715425585324827770924) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843385361) (lf 9150612004428334268512) (lf 62127843385361) (lf 62127843385361)) (node (lf 1126035161941164210) (lf 1071984263790706696) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1261025489527685128) (lf 1035937874518523976) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12282290327) (lf 7896026217641687826484) (lf 12282290327) (lf 12282290327)) (node (lf 1843353) (lf 1130511268676403222) (lf 1843353) (lf 1843353)) (node (lf 3178761) (lf 8191048004439824875540) (lf 3178761) (lf 3178761))) (node (node (lf 10805829787) (lf 8412526029114077249560) (lf 10805829787) (lf 10805829787)) (node (lf 5570650179) (lf 8265042165009354391606) (lf 5570650179) (lf 5570650179)) (node (lf 15504007363) (lf 1130512371275055172) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 7010510428015306260502) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1155085) (lf 3424627) (lf 1044928583044513828) (lf 1155085)) (node (lf 15369412773) (lf 8412535038512355262492) (lf 15369412773) (lf 15369412773)) (node (lf 1486246156383641666) (lf 1008916274808094792) (lf 1486246156383641666) (lf 1486246156383641666)) (node (lf 7584211051) (lf 6272631650169745866760) (lf 7584211051) (lf 7584211051))) (node (node (lf 14161240211) (lf 1026915282100977708) (lf 14161240211) (lf 14161240211)) (node (lf 1071961176664260774) (lf 8412535047308448284716) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123709085524113) (lf 1130484879457419272) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577650871) (lf 6051207673089068548108) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319065) (lf 9060565082) (lf 1319065) (lf 1319065)) (node (lf 2039961) (lf 9150449850652492824628) (lf 2039961) (lf 2039961)) (node (lf 794715) (lf 1130525562596212762) (lf 794715) (lf 794715)) (node (lf 3178773) (lf 7305658332095684329492) (lf 3178773) (lf 3178773))) (node (node (lf 53330676293663) (lf 7896071238244798824472) (lf 53330676293663) (lf 53330676293663)) (node (lf 125907571876035) (lf 8412724203990356328502) (lf 125907571876035) (lf 125907571876035)) (node (lf 1062977070778040484) (lf 138004280361054) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3522881) (lf 7674728322658879438870) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 7674737329858134196246) (lf 548869)) (node (lf 35736342700049) (lf 864774698452910104) (lf 35736342700049) (lf 35736342700049)) (node (lf 15369576645) (lf 8486529194683838267446) (lf 15369576645) (lf 15369576645)) (node (lf 61029808365639) (lf 5682227753418909384712) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 9731940485) (lf 3424633) (lf 7674728330355460833316) (lf 9731940485)) (node (lf 125906229436549) (lf 7379562406379015110684) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027415749) (lf 9150611991234194735176) (lf 14027415749) (lf 14027415749)) (node (lf 7449960551) (lf 7674584199774221926408) (lf 7449960551) (lf 7449960551))) (node (node (lf 29139004465171) (lf 1116987274648551468) (lf 29139004465171) (lf 29139004465171)) (node (lf 167130062749712) (lf 7896071249239915102252) (lf 167130062749712) (lf 167130062749712)) (node (lf 5839151171) (lf 1130494775062216712) (lf 5839151171) (lf 5839151171)) (node (lf 25233924214) (lf 7674521151578461880332) (lf 25233924214) (lf 25233924214))) (node (node (lf 6107160603) (lf 1035951068658057312) (lf 6107160603) (lf 6107160603)) (node (lf 172627486720026) (lf 8486403092794760036404) (lf 172627486720026) (lf 172627486720026)) (node (lf 53332690034775) (lf 1130496975696117792) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211543) (lf 7010528441314304147476) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3211601) (lf 6272640667264605274138) (lf 1597579)) (node (lf 123708011454609) (lf 1026904284635807768) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027664488512367419458) (lf 8855337980866691924032) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 131407143526599) (lf 6051198663690790535176) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302667) (lf 702645114081869848) (lf 8191246172719034187814) (lf 1302667)) (node (lf 1368229) (lf 963856088204754972) (lf 1368229) (lf 1368229)) (node (lf 5436465227) (lf 9150593984532266614870) (lf 5436465227) (lf 5436465227)) (node (lf 141303419363561) (lf 1044928581165465608) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1237015) (lf 900819990092513334) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 8412679162496524402732) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1130496974353940492) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640521278) (lf 1044923083875680268) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 2214830101) (lf 6346382606463792283672) (lf 2214830101) (lf 2214830101)) (node (lf 4362592287) (lf 1116991671688183860) (lf 4362592287) (lf 4362592287)) (node (lf 122609909481630) (lf 1130525563267301412) (lf 122609909481630) (lf 122609909481630)) (node (lf 3277089) (lf 8781559987581718446100) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 7674593220167616217120) (lf 9463472261)) (node (lf 11476967587) (lf 9150666008041444212760) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 8486511185782886891584) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 7010438362724686807048) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 139273) (lf 1080947482513244184) (lf 1044949475510583358) (lf 139273)) (node (lf 95669055742090) (lf 8855446047466539712540) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040714443) (lf 1080989262411497562) (lf 16040714443) (lf 16040714443)) (node (lf 1666396739890462770) (lf 1044943974328483848) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7895918115861830975622) (lf 1026926277485690944) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307680295) (lf 1026915280154820652) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798001593970114710) (lf 1130512368053829652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3285391) (lf 6272568606372032331796) (lf 3285391) (lf 3285391))) (node (node (lf 1302559) (lf 8264916047727113371672) (lf 1302559) (lf 1302559)) (node (lf 12953559201) (lf 7379562420672666271798) (lf 12953559201) (lf 12953559201)) (node (lf 1859683) (lf 1130517867088445482) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 7231844335302459260950) (lf 3440941) (lf 3440941)))) (node (node (node (lf 40133852274697) (lf 3244399) (lf 1044943975939096608) (lf 40133852274697)) (node (lf 10773348923200854310916) (lf 8264952078723155656732) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490495625) (lf 8486466154184659615816) (lf 13490495625) (lf 13490495625)) (node (lf 1630363545429098538) (lf 6125039683181291503624) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1812127763) (lf 85771235967004) (lf 1044957172628963398) (lf 1812127763)) (node (lf 1062952877763674276) (lf 8264952087519248678956) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 101553901350691461298454544) (lf 1035953265735155812) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147447) (lf 6272559594774731063308) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520954929289) (lf 117656804606038) (lf 88520954929289) (lf 88520954929289)) (node (lf 1499317) (lf 819754095341912116) (lf 1499317) (lf 1499317)) (node (lf 16711950489) (lf 138004279771158) (lf 16711950489) (lf 16711950489)) (node (lf 3178765) (lf 7305631310497920057364) (lf 3178765) (lf 3178765))) (node (node (lf 12819095707) (lf 7084369463003828371480) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 963870381855916086) (lf 13624729795) (lf 13624729795)) (node (lf 195719848542276) (lf 1130517868967493702) (lf 195719848542276) (lf 195719848542276)) (node (lf 3506487) (lf 1044926383081701398) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1161964990027153412) (lf 3342663) (lf 8191291199919214952470) (lf 1161964990027153412)) (node (lf 87046200935750735069642768) (lf 8412616101106624823320) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907571875973) (lf 1035927976967716918) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808136231) (lf 6272523563778688778248) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10537246853) (lf 3539321) (lf 8191291207615796346916) (lf 10537246853)) (node (lf 161631833481250) (lf 8412580074508629049372) (lf 161631833481250) (lf 161631833481250)) (node (lf 13624713357) (lf 1117002666804592712) (lf 13624713357) (lf 13624713357)) (node (lf 13503521126143666995278) (lf 7010510420318724866056) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10182836931262867980292) (lf 900818890580885556) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 167133284139024) (lf 864785693569187884) (lf 167133284139024) (lf 167133284139024)) (node (lf 1728707) (lf 1130512367248523272) (lf 1728707) (lf 1728707)) (node (lf 2105593) (lf 5903651734897633214476) (lf 2105593) (lf 2105593))) (node (node (lf 711654513434574986) (lf 1117015862219309152) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953559213) (lf 963869282344288308) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 1130514567882424352) (lf 6510338079) (lf 6510338079)) (node (lf 3408153) (lf 7305793440084505690132) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7305676349792728727578) (lf 7158066364012550996100)) (node (lf 8265006124671624773776) (lf 8412724187497681911832) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12027736550504854511682) (lf 8412679173491640680512) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 135805189808295) (lf 7231790284410349322248) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433735) (lf 819738704125280280) (lf 7305766430581369323562) (lf 1433735)) (node (lf 1908903) (lf 963856089278496796) (lf 1908903) (lf 1908903)) (node (lf 5302214727) (lf 9150611998930776129622) (lf 5302214727) (lf 5302214727)) (node (lf 141303419314385) (lf 7674701293364533772296) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 47830836387863) (lf 1008906381418037302) (lf 47830836387863) (lf 47830836387863)) (node (lf 29140480991253) (lf 1008900880974168108) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248672278) (lf 1130514566540247052) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018049) (lf 1044926382410612748) (lf 17249018049) (lf 17249018049))) (node (node (lf 86322065875085) (lf 7379400274593406222360) (lf 86322065875085) (lf 86322065875085)) (node (lf 864796144030826654) (lf 8855446060660679245876) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332689952801) (lf 1130507971215212582) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309861) (lf 1044957169273520148) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3457381) (lf 1044928582776078368) (lf 11074117765)) (node (lf 12013854883) (lf 7895981168451274506268) (lf 12013854883) (lf 12013854883)) (node (lf 1477220814650114056) (lf 1026926275271098432) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 136905372803301) (lf 7674521149379438624776) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 663569) (lf 810733703893778460) (lf 8191246189211708604484) (lf 663569)) (node (lf 3020251173) (lf 9150611967044938924060) (lf 3020251173) (lf 3020251173)) (node (lf 8781650092566125297862) (lf 1117019159478976602) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023603) (lf 1044946173351772168) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 1080969472745799744) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578662) (lf 8855473077860397006892) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761433) (lf 1130534358286712852) (lf 1761433) (lf 1761433)) (node (lf 3350935) (lf 7453160227091591118868) (lf 3350935) (lf 3350935))) (node (node (lf 6375612447) (lf 9150359763266782461976) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 8412580088802280210486) (lf 4765294659) (lf 4765294659)) (node (lf 6778806307) (lf 1130511271360757822) (lf 6778806307) (lf 6778806307)) (node (lf 3244337) (lf 1044923084546768918) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1188989885655154697) (lf 3375473) (lf 1044957170078826528) (lf 1188989885655154697)) (node (lf 15369281699) (lf 8855247889082935050268) (lf 15369281699) (lf 15369281699)) (node (lf 128107132035209) (lf 1008916274136957000) (lf 128107132035209) (lf 128107132035209)) (node (lf 1974509) (lf 7305631303900850290696) (lf 1974509) (lf 1974509))) (node (node (lf 10134659219) (lf 810742500255236140) (lf 1071984269562069086) (lf 10134659219)) (node (lf 1062952877763625100) (lf 8855247897879028072492) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101206729) (lf 1117018059967381604) (lf 15101206729) (lf 15101206729)) (node (lf 7986798679) (lf 7453151215494289850380) (lf 7986798679) (lf 7986798679))) (node (node (lf 88520954912905) (lf 1035945571368353878) (lf 88520954912905) (lf 88520954912905)) (node (lf 1499289) (lf 7896071253637961613364) (lf 1499289) (lf 1499289)) (node (lf 6376087627) (lf 1130494776270176282) (lf 6376087627) (lf 6376087627)) (node (lf 3293453) (lf 1044923084412551188) (lf 3293453) (lf 3293453))) (node (node (lf 14966841503) (lf 8264961083723387158552) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 963870382929657910) (lf 15235375299) (lf 15235375299)) (node (lf 195719848296484) (lf 1130517869235929162) (lf 195719848296484) (lf 195719848296484)) (node (lf 3440955) (lf 8191120063133374562326) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3490121) (lf 6051252716781923729434) (lf 1335429)) (node (lf 123705863954589) (lf 9150485864056349065240) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630279) (lf 1116992771199942710) (lf 1630279) (lf 1630279)) (node (lf 13208400238163494748198) (lf 7453115184498247565320) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 253969) (lf 3359103) (lf 1044939578295173158) (lf 253969)) (node (lf 12282290339) (lf 9150449837458353291292) (lf 12282290339) (lf 12282290339)) (node (lf 15906513037) (lf 1035945568885227606) (lf 15906513037) (lf 15906513037)) (node (lf 131957436235950) (lf 7674593206973476683784) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 12147925139) (lf 1008905281637974068) (lf 12147925139) (lf 12147925139)) (node (lf 434227) (lf 900814489514475564) (lf 434227) (lf 434227)) (node (lf 1728661) (lf 138004279656456) (lf 1728661) (lf 1728661)) (node (lf 2056381) (lf 6051252709085342334988) (lf 2056381) (lf 2056381))) (node (node (lf 1286173) (lf 1080990363466727526) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 963869283418030132) (lf 12684992669) (lf 12684992669)) (node (lf 6376054863) (lf 1130534359092019232) (lf 6376054863) (lf 6376054863)) (node (lf 3162395) (lf 1044942875622146068) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483101701) (lf 3178845) (lf 8191246166121964421146) (lf 2483101701)) (node (lf 2617548835) (lf 9150593950447406153752) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 9150548936441364922432) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076843046387410583718) (lf 8191020976244990836744) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695919) (lf 963853892201398296) (lf 1044942877098541098) (lf 1695919)) (node (lf 1908873) (lf 1026906483659063324) (lf 1908873) (lf 1908873)) (node (lf 7449731143) (lf 1080981565830152278) (lf 7449731143) (lf 7449731143)) (node (lf 1153054011731837136) (lf 7453367386077380771848) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10256632915856673923090) (lf 1080963975187660854) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 169328347742228) (lf 1080958476085837868) (lf 169328347742228) (lf 169328347742228)) (node (lf 14430134471) (lf 1130534357749841932) (lf 14430134471) (lf 14430134471)) (node (lf 1157561459784024256) (lf 1044939576550342668) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 103914654638229) (lf 8412417942723020161048) (lf 103914654638229) (lf 103914654638229)) (node (lf 864796144030826654) (lf 8855464075059188760628) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 17248821471) (lf 1130517866820010022) (lf 17248821471) (lf 17248821471)) (node (lf 3260711) (lf 6272586621870053474326) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3424615) (lf 7453367399271520305184) (lf 13221798021)) (node (lf 8338730055520019054755) (lf 774704904928591900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512069) (lf 8855473088855513284672) (lf 13490512069) (lf 13490512069)) (node (lf 15638241481) (lf 5903651732698609958920) (lf 15638241481) (lf 15638241481))) (node (node (lf 10805715081) (lf 900805696441352220) (lf 8191291225207982391364) (lf 10805715081)) (node (lf 1351104630041640972) (lf 1080949679992946716) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62128917192783) (lf 8486529217773582450784) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859795) (lf 8781587002582412951560) (lf 1859795) (lf 1859795))) (node (node (lf 18143619751945) (lf 109960223211592) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819292327) (lf 9150666019036560490540) (lf 12819292327) (lf 12819292327)) (node (lf 16711868617) (lf 1130494776001740822) (lf 16711868617) (lf 16711868617)) (node (lf 3514795) (lf 8781325800401094754324) (lf 3514795) (lf 3514795))) (node (node (lf 4228112407) (lf 7896017195049270280216) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 9150449851752004452406) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 1130525565012131902) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 7674584207470803320854) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1269899) (lf 3482023) (lf 7305658340891777351716) (lf 1269899)) (node (lf 11611185285) (lf 7896026204447548293148) (lf 11611185285) (lf 11611185285)) (node (lf 58829979639883) (lf 1117002666804461640) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941677) (lf 1044923083607244808) (lf 1941677) (lf 1941677))) (node (node (lf 10403111059) (lf 94567328858156) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 7896026213243641315372) (lf 12819226791) (lf 12819226791)) (node (lf 15101206673) (lf 9150666050922397696102) (lf 15101206673) (lf 15101206673)) (node (lf 16712130775) (lf 8781316788803793485836) (lf 16712130775) (lf 16712130775))) (node (node (lf 1253525) (lf 123154631229530) (lf 1253525) (lf 1253525)) (node (lf 2039989) (lf 8486367063997741006900) (lf 2039989) (lf 2039989)) (node (lf 6107521051) (lf 1130512368456482842) (lf 6107521051) (lf 6107521051)) (node (lf 3260687) (lf 7674584206371291693076) (lf 3260687) (lf 3260687))) (node (node (lf 53328528793629) (lf 8855256894083166552088) (lf 53328528793629) (lf 53328528793629)) (node (lf 55530236715013) (lf 100062672404534) (lf 55530236715013) (lf 55530236715013)) (node (lf 128108474179749) (lf 1130525566220091472) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375425) (lf 1044939577221431318) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3260747) (lf 7305631313796454940698) (lf 1335431)) (node (lf 106113677893777) (lf 8486466127796380549144) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630151028807) (lf 8265042170506912530496) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407277777095) (lf 8781280757807751200776) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187975) (lf 3473791) (lf 1044942876830105638) (lf 1187975)) (node (lf 15503646887) (lf 8412616103305648078876) (lf 15503646887) (lf 15503646887)) (node (lf 129756332376204) (lf 8412724221582542372950) (lf 129756332376204) (lf 129756332376204)) (node (lf 1974385) (lf 7305676339897124077576) (lf 1974385) (lf 1974385))) (node (node (lf 10537312389) (lf 98965375500340) (lf 10537312389) (lf 10537312389)) (node (lf 417811) (lf 8855337969871575646252) (lf 417811) (lf 417811)) (node (lf 52232641470535) (lf 1130488178260787212) (lf 52232641470535) (lf 52232641470535)) (node (lf 140754267504828) (lf 7305631306099873546252) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 15944730714125) (lf 136348502524010) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592287) (lf 1026919677798596660) (lf 4362592287) (lf 4362592287)) (node (lf 1008928926440472734) (lf 1130511269615927332) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293467) (lf 8191246162823429537812) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630618117) (lf 3277151) (lf 7305649331493499338784) (lf 4630618117)) (node (lf 2886000675) (lf 1035911484293300248) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489772093574) (lf 105560230543424) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835916005) (lf 5903633718300100444168) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214731789) (lf 1026904286984699928) (lf 1044942878440718398) (lf 2214731789)) (node (lf 7181000739) (lf 1116978477548650524) (lf 7181000739) (lf 7181000739)) (node (lf 14966989007) (lf 123152416637018) (lf 14966989007) (lf 14966989007)) (node (lf 974899) (lf 8781532959386884407304) (lf 974899) (lf 974899))) (node (node (lf 118208171548823) (lf 963875882433953856) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058197) (lf 1008900881645305900) (lf 12685058197) (lf 12685058197)) (node (lf 14967038103) (lf 1130493676355878932) (lf 14967038103) (lf 14967038103)) (node (lf 3219847) (lf 5682272796012252938260) (lf 3219847) (lf 3219847))) (node (node (lf 846764701413228692) (lf 6641602569237720039448) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 175926223028256) (lf 9150620987438333214772) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101206689) (lf 1130507971483648042) (lf 15101206689) (lf 15101206689)) (node (lf 3195179) (lf 6051252714582900473878) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1368199) (lf 3391851) (lf 8781532972581023940640) (lf 1368199)) (node (lf 29140078338053) (lf 7084360458003596869660) (lf 29140078338053) (lf 29140078338053)) (node (lf 15638012103) (lf 9150666030031676768320) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063176) (lf 7674539163777948139528) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1543675923) (lf 1008892087498440732) (lf 8191264204709729747014) (lf 1543675923)) (node (lf 103915460059277) (lf 7084360466799689891884) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192721) (lf 9150621011627589025888) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023543) (lf 5534689831825006821388) (lf 2023543) (lf 2023543))) (node (node (lf 1261025489527668744) (lf 109960223342664) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 16577388695) (lf 819754094268170292) (lf 16577388695) (lf 16577388695)) (node (lf 2040009) (lf 1130512368188047382) (lf 2040009) (lf 2040009)) (node (lf 3211529) (lf 6051252713483388846100) (lf 3211529) (lf 3211529))) (node (node (lf 10805829783) (lf 8486313005409049673752) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 8412616117599299239990) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 1130517868833275972) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 7231871356900223533078) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9887652997286160605188) (lf 3539315) (lf 7305766427282834440228) (lf 9887652997286160605188)) (node (lf 15369281669) (lf 8486322014807327686684) (lf 15369281669) (lf 15369281669)) (node (lf 1486246157188972619) (lf 8855446071655795523656) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 62129856929871) (lf 7010501413119470108680) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7748434236364146507923) (lf 1026915282369413164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362444817) (lf 8486322023603420708908) (lf 4362444817) (lf 4362444817)) (node (lf 132506252353681) (lf 1130485978969063432) (lf 132506252353681) (lf 132506252353681)) (node (lf 1117028512710705334) (lf 6124994649384040972300) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1269787) (lf 9329000538) (lf 1269787) (lf 1269787)) (node (lf 1116998272919437464) (lf 7896107282434980642868) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 745501) (lf 138004279803930) (lf 745501) (lf 745501)) (node (lf 3195157) (lf 7453232284685629177876) (lf 3195157) (lf 3195157))) (node (node (lf 18143888220177) (lf 864774697379168280) (lf 18143888220177) (lf 18143888220177)) (node (lf 1614019) (lf 8486511180285328752694) (lf 1614019) (lf 1614019)) (node (lf 1044961022799544484) (lf 1130534363252768862) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3547567) (lf 8191237156723686408214) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286739) (lf 3211591) (lf 8191246163922941165590) (lf 286739)) (node (lf 53328528744465) (lf 9150449835259330035736) (lf 53328528744465) (lf 53328528744465)) (node (lf 13490495621) (lf 1026920777712959542) (lf 13490495621) (lf 13490495621)) (node (lf 61029808365607) (lf 5903588682303826657288) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 95118293082253) (lf 3449251) (lf 7674737337554715590692) (lf 95118293082253)) (node (lf 8412526040113556504708) (lf 7896071240443822080028) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906513099) (lf 1035937872572366920) (lf 15906513099) (lf 15906513099)) (node (lf 61030076833871) (lf 1044925282630533128) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 29139004497941) (lf 1116987274916986924) (lf 29139004497941) (lf 29139004497941)) (node (lf 167133284139052) (lf 864785692495446060) (lf 167133284139052) (lf 167133284139052)) (node (lf 5839151123) (lf 1130496974085505032) (lf 5839151123) (lf 5839151123)) (node (lf 3080313) (lf 8191029985643268849676) (lf 3080313) (lf 3080313))) (node (node (lf 6107127827) (lf 123154362876000) (lf 6107127827) (lf 6107127827)) (node (lf 172627486654490) (lf 900818888634728500) (lf 172627486654490) (lf 172627486654490)) (node (lf 6510338139) (lf 1130507970812559392) (lf 6510338139) (lf 6510338139)) (node (lf 3227927) (lf 7231889370199221420052) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3244369) (lf 7231871359099246788634) (lf 1335443)) (node (lf 7084274890716363292816) (lf 83569997987864) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12027736546106405347394) (lf 9150485886046581620800) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 127008828350631) (lf 6124985639985762959368) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433739) (lf 774702707851493400) (lf 1044943976341749798) (lf 1433739)) (node (lf 11208532105) (lf 8265105201110486532124) (lf 11208532105) (lf 11208532105)) (node (lf 5436465223) (lf 8486529212276024311894) (lf 5436465223) (lf 5436465223)) (node (lf 132507192074449) (lf 7231979435594699227144) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 30238247673875) (lf 963870384875814966) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282388627) (lf 8486466138791496826924) (lf 12282388627) (lf 12282388627)) (node (lf 65427317907479) (lf 1130507969470382092) (lf 65427317907479) (lf 65427317907479)) (node (lf 210014103650366) (lf 6272640659568023879692) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 88521223397525) (lf 6641530511643681980440) (lf 88521223397525) (lf 88521223397525)) (node (lf 516151) (lf 8412724202890844700724) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 138004279885860) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 8191291198819703324692) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3375461) (lf 8191102054232423186464) (lf 10000343173)) (node (lf 12013838499) (lf 6715389547731715719196) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 1008911876761583680) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175145191) (lf 7231799291609604079624) (lf 16175145191) (lf 16175145191))) (node (node (lf 5435957257) (lf 1116976279532273688) (lf 1044957172092092478) (lf 5435957257)) (node (lf 94569476931722) (lf 9150593952646429409308) (lf 94569476931722) (lf 94569476931722)) (node (lf 14966972615) (lf 1117018059967332442) (lf 14966972615) (lf 14966972615)) (node (lf 2056439) (lf 8781541966586139164680) (lf 2056439) (lf 2056439))) (node (node (lf 7896026202252887867526) (lf 1035933476472012864) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 30239992635415) (lf 8855464070661142249516) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843415) (lf 1130514567077117972) (lf 1843415) (lf 1843415)) (node (lf 3293443) (lf 7010438369321756573716) (lf 3293443) (lf 3293443))) (node (node (lf 2214846491) (lf 8412490000317058220056) (lf 2214846491) (lf 2214846491)) (node (lf 17248559265) (lf 7896071254737473241142) (lf 17248559265) (lf 17248559265)) (node (lf 6913040483) (lf 1130525563669954602) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 7305631311597431685142) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1188963496839159812) (lf 3285391) (lf 8781541979780278698016) (lf 1188963496839159812)) (node (lf 10773348927598900822020) (lf 8412526031313100505116) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128106595131529) (lf 963880278534307912) (lf 128106595131529) (lf 128106595131529)) (node (lf 1630363545428901930) (lf 6272613635771236352008) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3422740499) (lf 1116978478555529244) (lf 1071984267951456326) (lf 3422740499)) (node (lf 1062944631225090188) (lf 8412526040109193527340) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206735) (lf 8855473108646722584676) (lf 15101206735) (lf 15101206735)) (node (lf 974951) (lf 7010429357724455305228) (lf 974951) (lf 974951))) (node (node (lf 10805780631) (lf 1008923973335646294) (lf 10805780631) (lf 10805780631)) (node (lf 1581239) (lf 8855256909476329340980) (lf 1581239) (lf 1581239)) (node (lf 16711753881) (lf 1130534358420930582) (lf 16711753881) (lf 16711753881)) (node (lf 3195149) (lf 7453205263087864905748) (lf 3195149) (lf 3195149))) (node (node (lf 14966579355) (lf 7379517368183718068248) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 8265105215404137693238) (lf 14161600707) (lf 14161600707)) (node (lf 195719848542244) (lf 1130525565549002822) (lf 195719848542244) (lf 195719848542244)) (node (lf 3522871) (lf 7231889371298733047830) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 1044949472826228758) (lf 1106053)) (node (lf 87046201075363972919820304) (lf 8486403077401597247512) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1876165) (lf 8855473083357955145782) (lf 1876165) (lf 1876165)) (node (lf 65427854647335) (lf 7010393326728413020168) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 11610988677) (lf 3187075) (lf 1044949473765752868) (lf 11610988677)) (node (lf 161635054706722) (lf 8486367050803601473564) (lf 161635054706722) (lf 161635054706722)) (node (lf 15906463885) (lf 9150666034429723279432) (lf 15906463885) (lf 15906463885)) (node (lf 132507192058063) (lf 7231871349203642138632) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10268876947) (lf 963869285364187188) (lf 10268876947) (lf 10268876947)) (node (lf 1369155863667114000) (lf 8855301941074556616748) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 1728659) (lf 1130514566271811592) (lf 1728659) (lf 1728659)) (node (lf 2040041) (lf 6051225687487578062860) (lf 2040041) (lf 2040041))) (node (node (lf 86871888846986) (lf 1080989263955099748) (lf 86871888846986) (lf 86871888846986)) (node (lf 12953559197) (lf 8265105214304626065460) (lf 12953559197) (lf 12953559197)) (node (lf 6376087639) (lf 1130517866417356832) (lf 6376087639) (lf 6376087639)) (node (lf 3424537) (lf 7453367392674450538516) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3408215) (lf 7305793443383040573466) (lf 1089541)) (node (lf 8265006124671624741008) (lf 8486511163792654336024) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 127007083520195) (lf 8486466149786613104704) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266394310) (lf 7305577260705321746440) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695879) (lf 819738704393715736) (lf 7453340383171314171946) (lf 1695879)) (node (lf 1351817) (lf 8855401011470265925660) (lf 1351817) (lf 1351817)) (node (lf 6375989323) (lf 1035945569153761366) (lf 6375989323) (lf 6375989323)) (node (lf 9445818464107210014928) (lf 8191210127429340741640) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 47832447000599) (lf 1035927978913873974) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347856932) (lf 1026915279752085548) (lf 169328347856932) (lf 169328347856932)) (node (lf 12618104419007622332438) (lf 1130517865075179532) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248952545) (lf 7010528436916257636364) (lf 17248952545) (lf 17248952545))) (node (node (lf 103914386186389) (lf 7895909108658213191704) (lf 103914386186389) (lf 103914386186389)) (node (lf 105565935550638) (lf 9150593965840568942644) (lf 105565935550638) (lf 105565935550638)) (node (lf 6510223393) (lf 1130511269750145062) (lf 6510223393) (lf 6510223393)) (node (lf 3162407) (lf 8781650059574266019860) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3539301) (lf 7305766425083811184672) (lf 13221601413)) (node (lf 15235080355) (lf 774704903854850076) (lf 15235080355) (lf 15235080355)) (node (lf 1477224663142154248) (lf 8855464081656258527296) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 132506789388489) (lf 8191029983444245594120) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9731940489) (lf 810733704162213916) (lf 1044943978355015748) (lf 9731940489)) (node (lf 3020251149) (lf 1035913683316555804) (lf 3020251149) (lf 3020251149)) (node (lf 1712209) (lf 131948912394330) (lf 1712209) (lf 1712209)) (node (lf 2056419) (lf 8781559980984648679432) (lf 2056419) (lf 2056419))) (node (node (lf 18143619768341) (lf 1116998269764829248) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512784544503578646) (lf 9150620983040286703660) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101255881) (lf 1130488178931875862) (lf 15101255881) (lf 15101255881)) (node (lf 3416479) (lf 7674521155976508391444) (lf 3416479) (lf 3416479))) (node (node (lf 2080595991) (lf 6715425574329711493144) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 8486367065097252634678) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 1130512370872401982) (lf 7181492323) (lf 7181492323)) (node (lf 3260721) (lf 6272631657866327261206) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13490004101) (lf 3408241) (lf 8781650066171335786528) (lf 13490004101)) (node (lf 125905692565667) (lf 9150395794262824747036) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012041) (lf 1026930672914874440) (lf 15638012041) (lf 15638012041)) (node (lf 16175177901) (lf 7453205256490795139080) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 819749699509993516) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 9150395803058917769260) (lf 11745452199) (lf 11745452199)) (node (lf 16174948553) (lf 9150666049822886068324) (lf 16174948553) (lf 16174948553)) (node (lf 7986798647) (lf 7674512144379207122956) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780629) (lf 1080981567373705302) (lf 10805780629) (lf 10805780629)) (node (lf 2039991) (lf 864790090541957172) (lf 2039991) (lf 2039991)) (node (lf 6376087579) (lf 1130496975293464602) (lf 6376087579) (lf 6376087579)) (node (lf 3162383) (lf 8781370836397368541204) (lf 3162383) (lf 3162383))) (node (node (lf 8191210140627843104918) (lf 8412535036313332006936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8338874188302428700867) (lf 9150548930943806783542) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474425541) (lf 1130525565817438282) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473723) (lf 7231979443291280621590) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 6125039693076896153626) (lf 1597573)) (node (lf 123708011454623) (lf 963853889181499416) (lf 123708011454623) (lf 123708011454623)) (node (lf 47833655337027) (lf 9150666024534118629430) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407277777123) (lf 7674476113383164837896) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 647185) (lf 3383707) (lf 7305793449980110340134) (lf 647185)) (node (lf 15503515811) (lf 7896107269240841109532) (lf 15503515811) (lf 15503515811)) (node (lf 15906414733) (lf 117654858448982) (lf 15906414733) (lf 15906414733)) (node (lf 131957436039342) (lf 8191102041038283653128) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 10537345173) (lf 1008905281906409524) (lf 10537345173) (lf 10537345173)) (node (lf 3557187603) (lf 8265042159511796252716) (lf 3557187603) (lf 3557187603)) (node (lf 1613973) (lf 1130534357481406472) (lf 1613973) (lf 1613973)) (node (lf 2105581) (lf 6125039685380314759180) (lf 2105581) (lf 2105581))) (node (node (lf 18143888236565) (lf 1117019160485757030) (lf 18143888236565) (lf 18143888236565)) (node (lf 864795044384964764) (lf 8855401024664405458996) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6376054815) (lf 1130494776941264932) (lf 6376054815) (lf 6376054815)) (node (lf 3195163) (lf 8781532965983954173972) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630585349) (lf 3195229) (lf 6125057710773940551712) (lf 4630585349)) (node (lf 2885984291) (lf 8486529178191163850776) (lf 2885984291) (lf 2885984291)) (node (lf 7896134315035445444742) (lf 1008911876090445888) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266164902) (lf 1044916486537379848) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600842271574581133446) (lf 83571944144920) (lf 1044943976610185258) (lf 7600842271574581133446)) (node (lf 127554490237064) (lf 1035913683048022044) (lf 127554490237064) (lf 127554490237064)) (node (lf 7449862223) (lf 1117010363385987158) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011731804368) (lf 7674728314962298044424) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10256777031044749778962) (lf 1116992772206690358) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12148170917) (lf 1116987273641672748) (lf 12148170917) (lf 12148170917)) (node (lf 14430134423) (lf 1130485979774369812) (lf 14430134423) (lf 14430134423)) (node (lf 3162371) (lf 7674728317161321299980) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638221) (lf 8486204919017992585240) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015575691422) (lf 9150611980239078457396) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321377) (lf 1130525563401519142) (lf 15101321377) (lf 15101321377)) (node (lf 3309863) (lf 7231817313704694988822) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7231862348606289805445) (lf 3457383) (lf 7674728328156437577760) (lf 7231862348606289805445)) (node (lf 1351717) (lf 8855211860285916020764) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 9150620994035402981440) (lf 14027399367) (lf 14027399367)) (node (lf 16712081641) (lf 6125012661583527231496) (lf 16712081641) (lf 16712081641))) (node (node (lf 14026940553) (lf 963856091224653852) (lf 1044949475913236548) (lf 14026940553)) (node (lf 103915460059301) (lf 1116978477548781596) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192777) (lf 1026943867457142880) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859763) (lf 1044957168468213768) (lf 1859763) (lf 1859763))) (node (node (lf 1261025489527685140) (lf 1008916276754251848) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12819292311) (lf 7084369478396991160372) (lf 12819292311) (lf 12819292311)) (node (lf 1843401) (lf 1130496975025029142) (lf 1843401) (lf 1843401)) (node (lf 3547567) (lf 6272586620770541846548) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 810731501850624024) (lf 6375596055) (lf 6375596055)) (node (lf 5570617411) (lf 7896107283534492270646) (lf 5570617411) (lf 5570617411)) (node (lf 15369789635) (lf 138004280098878) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 8191093041535610290198) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1400971) (lf 3359091) (lf 7010528450110397169700) (lf 1400971)) (node (lf 15369347237) (lf 819740900128636956) (lf 15369347237) (lf 15369347237)) (node (lf 58829979607107) (lf 8412724213885960978504) (lf 58829979607107) (lf 58829979607107)) (node (lf 1957999) (lf 8781370829800298774536) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 1008900883591462956) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 819749696221659180) (lf 16040452263) (lf 16040452263)) (node (lf 16174948497) (lf 1117024657037197418) (lf 16174948497) (lf 16174948497)) (node (lf 16577781975) (lf 5682272791614206427148) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780617) (lf 126452897726554) (lf 10805780617) (lf 10805780617)) (node (lf 1581209) (lf 864790091615698996) (lf 1581209) (lf 1581209)) (node (lf 52232909905947) (lf 1130514567479771162) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 6272640663966070390804) (lf 3293455) (lf 3293455))) (node (node (lf 35736342749209) (lf 9150404799263056248856) (lf 35736342749209) (lf 35736342749209)) (node (lf 1459205866317692932) (lf 1080963973643976758) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 130307497435301) (lf 138004280246352) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408193) (lf 7305793441184017317910) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3293515) (lf 8191075029336124031002) (lf 1597575)) (node (lf 123705863938193) (lf 963853890255241240) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687899719) (lf 8412616123096857378880) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777063) (lf 5534689829625983565832) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1302673) (lf 3506559) (lf 8781532975879558823974) (lf 1302673)) (node (lf 127005875298467) (lf 900805694495195164) (lf 127005875298467) (lf 127005875298467)) (node (lf 129755929673868) (lf 8486511197877514797142) (lf 129755929673868) (lf 129755929673868)) (node (lf 7584211025) (lf 7453250292487068925960) (lf 7584211025) (lf 7584211025))) (node (node (lf 12147990677) (lf 1080962875676033076) (lf 12147990677) (lf 12147990677)) (node (lf 12282405043) (lf 9150485875051465343020) (lf 12282405043) (lf 12282405043)) (node (lf 52232641470487) (lf 1130491476795719692) (lf 52232641470487) (lf 52232641470487)) (node (lf 7449862207) (lf 7453205258689818394636) (lf 7449862207) (lf 7449862207))) (node (node (lf 1946378261) (lf 136348770959466) (lf 1946378261) (lf 1946378261)) (node (lf 532543) (lf 1035926877187555380) (lf 532543) (lf 532543)) (node (lf 123160269340830) (lf 1130512369127571492) (lf 123160269340830) (lf 123160269340830)) (node (lf 3178785) (lf 1044943975133790228) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 7674584212968361459744) (lf 2483200005)) (node (lf 3422871587) (lf 9150620972045170425880) (lf 3422871587) (lf 3422871587)) (node (lf 8486466157489704943750) (lf 1080969471202115648) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608659657) (lf 6051207670890045292552) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 139277) (lf 1035911486239457304) (lf 7674737351848366751806) (lf 139277)) (node (lf 1342130966025822242) (lf 8412724189696705167388) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 16040730831) (lf 1080987063388209242) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 7453376393276635529224) (lf 811091) (lf 811091))) (node (node (lf 118209782145171) (lf 963875882702389312) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148056213) (lf 8855446056262632734764) (lf 12148056213) (lf 12148056213)) (node (lf 16577650887) (lf 1130494775867523092) (lf 16577650887) (lf 16577650887)) (node (lf 3227907) (lf 5903633724897170210836) (lf 3227907) (lf 3227907))) (node (node (lf 846764701413228684) (lf 7379472332187444281368) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953575613) (lf 1080962874132480052) (lf 12953575613) (lf 12953575613)) (node (lf 17248821409) (lf 1130511270018580522) (lf 17248821409) (lf 17248821409)) (node (lf 3244331) (lf 6125039690877872898070) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1630343) (lf 3441003) (lf 7453376406470775062560) (lf 1630343)) (node (lf 55528894341157) (lf 7379508363183486566428) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512009) (lf 963880277460566088) (lf 13490512009) (lf 13490512009)) (node (lf 61030076801067) (lf 8191047997842755108872) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1812111379) (lf 1008892087766876188) (lf 1044946177512521798) (lf 1812111379)) (node (lf 130303739125901) (lf 7379508371979579588652) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396644407632502259728) (lf 1080987063388291168) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 991351) (lf 5682263784414951669772) (lf 991351) (lf 991351))) (node (node (lf 88520954929301) (lf 1080973870792310856) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642742935) (lf 8264961099116549947444) (lf 105015642742935) (lf 105015642742935)) (node (lf 1646745) (lf 1130514567211335702) (lf 1646745) (lf 1646745)) (node (lf 3227913) (lf 6125039689778361270292) (lf 3227913) (lf 3227913))) (node (node (lf 12819112095) (lf 810731502924365848) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 8486403093894271664182) (lf 13624713411) (lf 13624713411)) (node (lf 1035953273856082082) (lf 1130525565414785092) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359031) (lf 7305658333195195957270) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1206980094371930116) (lf 3252619) (lf 7674701308757696561188) (lf 1206980094371930116)) (node (lf 99517413499013) (lf 819740901202378780) (lf 99517413499013) (lf 99517413499013)) (node (lf 12175328519692063694914) (lf 9150593976835685220424) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211047) (lf 7231862342004387381256) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220629) (lf 1035922481355735084) (lf 1220629) (lf 1220629)) (node (lf 7583834157) (lf 819749697295401004) (lf 7583834157) (lf 7583834157)) (node (lf 8855446076609906933904) (lf 1130488177992351752) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2039929) (lf 6272568601973985820684) (lf 2039929) (lf 2039929))) (node (node (lf 2080612379) (lf 136348502523994) (lf 2080612379) (lf 2080612379)) (node (lf 4228276267) (lf 900818887560986676) (lf 4228276267) (lf 4228276267)) (node (lf 794653) (lf 1130534358689366042) (lf 794653) (lf 794653)) (node (lf 3227925) (lf 7674593213570546450452) (lf 3227925) (lf 3227925))) (node (node (lf 35736342732825) (lf 8265006119719660945432) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369543875) (lf 1008906379203444790) (lf 15369543875) (lf 15369543875)) (node (lf 1062975421309026468) (lf 138004683096174) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3178821) (lf 1044942875756363798) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p44210 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeca8cad1b91b9646541668da9059e34d40268073239a36548d882af1a2e478c0ca8093013e21cc0c7834306ae0d546bf8d671b76039411e91d2a3c703248d891e303da07a40f28dfd1ace35fc8c7815323cb039404c876f0ee21dcc39c873d0e821e7c3cb8787041a06242c28136a3c70edc1d9835706aa0ee46b38dbb02a608f43a251e183ca440a8e6d1952372372c05080a701620bd46dd823d059a0b3c6d48d35009a024c0ca91cd075e0ee41e08d9523ba477e1578d16a3bb1d140a6815502a635346b391db81da050a3a2c0c92362082c3cf87a30f4a1ce43a087450ede1ebc3af87cf01320a3c0368067061a180c20e84d3006e37ac6fc84531bc1473605080a72372372c8ca82cd1b520b3c69a804d01260bd46dd823d06860d5c6b382af1a2e47646ca81a9036647328ecc28d0f5e1ce43ad80c52362474c0a991d78002019a8e9c153026a0a348e8c78910ce1ed28e6cd7f01ca073c6a682af1a2e054401980c5238b04d48e0c06723531e0c8d3c88f0eb5466e448877ca32b469c8ca919b075e0d5c8d3919523360ebc8d491b91b960e646b391cd06de1ba459b8723220243f28cac8f523521b44363809f03da07a40f281df1bfa359c6bf80e5232a37cc89f91c0a3370ee48d388f52352474405080b5233a466c6fc8d95223237f48c791a5017e031469a8d17008a44aa8e0cdeb0a8a149459051bb878236528dcc0772371469e8dd83b9238a47048d491a71bfa474c8ea51a7a3760ee48e291c12352469c8eac357076d469e8c780a7234e35fc8d28579233a02fc8e78df2a37746ec8e251cf9bf2122469a51c5a38246a46b391c51bfa473c1d980b505e216946e5851b239b47348c3c0db01ca461a8e7d1c51bfa47048d483b9239e474e05080a7016a466c8ce8d95223237e28e7d1c123a144b603c912ca38b359c8e091a9231e163c8e285791afe01d40c991b901b6372c8e683b9239e47461b383b6a39f01d40c791a9014202d48cd91a51b2a02fc0d48d34a39b0ebc1d9834305ea04ec6dd91cb8f1608f48e4c28d238f1d243db51c58b0e163c2c191c10e221b443638df300f244fc2a28b230ade35fc0c781930052120c05a84b90766470e11085c2a3831c5438886d10d8e027c05281ed03d207940ef8dfd1afe36542c785870af2464c6f9913f0a8a293459181bf0912170a8dfc89910bb224c42e51bd8f6e02643a48776a3770d5c1d751b985e20b128dbd1191bf946a68d88d95235235fc0e78d67236b0d5c8d9c3c1075d46a68d88d95038a025403a818f034e06540d48d4d1a6a00e403e87670e7a1f2c0e2809523520ecc1dc8304a36307140e381c91afe359c8d7c075234d46ae11e828ca353071405380b5235237f42d091ab075e46bc6bf819301ea359c0e485b71b2946be0e791ad86ae359a8d5c1c5235635fc0e38d95044206140bf8a4ea357063c0c9822101ea36540e48d66a353075c0e98d671afe469e07a8192a34b0c148d1c09923431f248cfc88f0edd467606683050f921ce43b78099094a129c8c6519b81920c143e487cf0e721d143b787a50132463c6fe85a10b4e083c0ca9193031e35fa8ccc5f9232f0ac42ff51959afe36548c9918f0e2a15e45278189037e1e5c3cd873d0e8a1dc440e847901320f3c0658de1092637e28c9c195032e06646a68d352323012c049518f896612bc8c6cdeb227e37ca439c09f01420eda3a9c75310e5462e20785f8a3131b3c363829d0c61461e8818d7ea2c3133c24c510380ea064a1d8c6df22050ebe1d880b1075d1f9e17c869b01660eca3abc7570fcd093e8b087e8849b093412786daa2ab0e3c8aa518585120d328c1c89522d9460636f917b112b1d6444a517f811212828bec6e10e0145ee36f8724a2bb45743f45179862a45de382833122eb220c3ebc8930fad1d663ac88810e0945ce376841f0a5545c607f8330a2df1b7c382516d8dd61c928b5c209077945a63ac87f50779459e1de834f22cb1fd43efc8970fbd1f6608b81bc8ea31f641de87510ff1458e44a9161912e1f528afc313066121ee097834e8f2321ec36247558eaa1e428aec8971101456e3a887e3069d20b644b882ca2b3221c3ec5157804e00a42ef5155843a02240df51538de24546097852ca29f1b3c887514d85de0b0a8a5c671081e12628a4c3f7001a1ffc4478736a28f1c843508895112e21b28a2c885110e21028a1c6eb22830e8c1a642d785e20b0a160c24505ae0b0289fc07909820f94241513d861244ee3d79139911e1f2289bc38d0e3905b602c80d502da01c289ac8670f1144ce30c86210db544c612382490db544be02f84c1086d44b62618482a257016406c8179225311ac0385127899602da892c0d503ba0594114512381aa01640bc846500e108c688c911a845708c404f822aa24316e425e84fea23f201488ec88f104517062e0871ca237343c2bc8d128b3f1ccc38e44538976017c22983dd0871166e2cf80b30b3544660f085b9097a168288bc05901ae118403851158976116c21b5113872a1c72888c6d1221f0e3c38e510d85e60b12885c7030bce4426441910791262122882c6d109f719d438e44eb89d613ec05b51038e061c8c880c88121ff225c44a50fd8dc61c1287dc6e50e0943e6286850f005943de38290f58d7a0cba879c67d013143c618c839b070543be12582ef0545) (q (ReplayFast.packedGroup 6 0x36ac6e08d07096a031494684891b860f54213880510161ce43a4875b0f6e01ac001828ea52707a48d78d6f00b60edc05b8343097a0a446e392918f66074c3a0928f8ee60262946c7130e221ad4943528b83d24a2617891d4a50f488c6b78dc11b8a341c25a869f19960614940c0990ede1dcc39c87410eb62024912d22500d549ae22082f50d8e1b3c31c81e9235e461c389871124d649fc23586b5250233c4665868908ca49e41788d6f1b8236fc0c283cd0132109c3b9928590fe202293cc1e9235e0ecc1db83b906860c343e487390ede1ebc04c829124f14a0e16c82c4a5031a7c2378df6a4ff1104235927b8d8e1b3c31c87130e221ad493b927b24da1ebc3d987390e821f243b9927d0d3e37946bc8df5096a074c04c527d99e20aec184527b9b6a35b46db84ab0d3e074c678809905761ddc9168308a4ef49dc255869f19e2332c15d83090f921ce43b787af013249b493cc1851ad949de6da8de524da12d493b526b85ea49aa93bc7b70e92202c213842b07aa146c6f684c30b4949ae066804500e649bc935846b1b8a36d41789275851e49ce11982c8a4e346d46c8526f819249ac93691b51b0549b611e828ea4d7033406480970f6e1d24405926b236a362a935c441084e0f342358d8f22463772934c3d5084d499e30683d5085949962a0843ca4c719842bc847ca4c30f54292842ca4bf1834213525d804e0b222a1c5430b49496e0248070a4b3036492bc5bd045d49461ea847aa32716dc2d042f585ea464c8fec1c523fd2d465a6868516a1464e8c3925123260bd48e982f5054a0d5415583af076e0ee40f681e923fa495468f8d1b1a42485467c5255859e02fc8d251fd896212dc25a91fd24a744fc6f35251a32647e48dc9210a49f1e1c09a524d81b603948f08d6ea49735d489f8d76a493019c0008134a45f0334255922e86170c2c04c5231a46212ac688524780fa0c14922c767248722443e55193854a464a920d239013148d691a8098a47f21fc3c3523d98b21a1462a523b8e261c4432286b0a4731e1c91bc87f0ee548d63ba9233a26a04d2918d2231a2248be04c869f06171ddc185922d8e921f42915c2a91af948a69138d7b03ae353a913c1cf03a6358a912c005084d488e06680c51a2148861ff85f8a3270bd48c991b0a43b4874166921f9ade073c6ab521d9aa6073c6b5521b80e606cc8c85219903211ea90bc88f0f05464e38a871305ea01cc90682e5230e027c0e281ed03d207940ef91931aa635ac6c08da5019212dc90b91e502a60aac681521780e606540cb8093009634f290ac0350186054c909c067241f02648cfd19f0eb5464e8c382f500e648348c99211046e077c0f281ed038a1c5438982e500ba1b3c36382cd241e0d541d782a307720ab4182862f0f9244fc39c87bb057e19848fe520f819203349078d8f09123632908c2ad1b91483e258866116660afc3de873d0ee202640648d690af236428c9c02723c200ac00a87150e260bd4039920d05ca461c3888295052e0ebc43983b70772024c05981c503da07a40ef819509060ab4358919323fa19849078b510cfe2d2a907c2cd1b4d464e8c98d569b3b367468184451b3d47f66d08d8d1bde0b3406484b72349464e6c28d6f1b8e370c06480e5096e15e48f551878e2a1c4c8c991fd00e6461c8f982f505ca483612582c8a417180c21651f3a30e36a46dd823523260b2c38a871323e602540e282e505e20edc1d9920986860ee49015207a2760c128f9d1871b5236ec11a919305961c5438982e505e247cc8ec80c923a636528f9c2f123fa01cc164801d23e6128c8c780b703da37f28ecc099234a1dcc1dc8741075e1ecc1a1828ca30f47f48c982cb05b2372c8c381c503da077c6fe8d95231e032404c87730e821ecc8ec8dbb234a47768d583b906860eba8ecd187038a464c0f68dfd231e077c6ca80c901321dbc39c87c905960c148ddc3b9236f0d541d75187a30e0bd48d8c355076d461e8c3819523e646c46ca83c1236705ec11351b1a3fa464c1578d17018a0b646e58dbb047a461c0ca91951afe0b2c8d891d9075e0ee4182919d0f9237e439c849309121cdc6f08df3006e0f3c0c0800ca34f469c3d751ada33a46946fc918f236d461e8d6814d23fa47746ca91df1afe46cc1a1919305b2372c8dd87390f061ebc8d58dbb06be359c8c39205839e04d28ddd1ad029a0abc68b80c523ba36543ad8067006605bc6a651ada3660d0c8fe9193055e345c06291dd1b2a0b646e591f323760ecc11382f5036636ec6a691ab00661ebc39c875b00ce05448d651bba3ba46ea8efc1a9232946ce8ee91b31b2947768ef91fd23260b646e591ff05ea36ec11e80ad23b20ebc1dc91dca3b347f48c982d91b9608f41a191d92359480e182913b0519480644787aea3ff0edc1b383b2a3fb47e48c951fb91221e5a8fcc7150e260ba4176807705e247d28f9d1930e2a1c4c04d80a123e60ba48fbc2ed23eb091416451f38116464a8f8c88f100947be25381d301321dbc3b987390e82208c40484df0b0a10928f6c8910ee147ae0c487970e7a47a63b88098903b1e6c433881ca3c71e7c10651c9a3921dda8e6c099233e1e7a8cac075031d464e8dc8dcb232a006400d8059013a02ac05691031a2e474c6bf8d952326478a8cad1cd23a646528f3c7390eb6019a8e9c1df0782) (ReplayFast.packedGroup 6 0xebc1dc867f060d182e0b391870c1a181c30581650cc212c438a87130e22074c2bc867f199e1ac435a86570ca219642678cd1198631c491b80c50e9e1d24599474f859a179c424874f101e113a91bc23d23b20b34885416583d246bc0b3918705ea36ac6b7860d1b8244fc0b581651b86371c25881d30af202643b787710ee61ce439e87410f9220643d99237051a49461a183af077219fc18652378c1a370489f8dc3096225e20bfc04d0125059e0f491af230e0bd40b3913f02d605fc9458dab1b8e35bc6e184b702ca07a40b58dc703a648dc04c91a50ee60ee43a083af0f660d0c148416580b602e406480cd018a02fc6c28dc51a0e0594692523783d205ac6e3857903a646bc1659237013202e406680c5017e37146838d25159e116c0b052378ee21dcc39e874110321ecc1478979801611e20bfc1e902ce05ac8d7918705ea05fc2c68661243235b44bc8db6a43308f49368b31857e1ec444887bc92f3461c17a816703d205fc2c6866105721c5438986cf0d8e15e46648b330c621d2615882e48b1b07a40b5913f235e016c6bb8db31bde074c11e84b723b202e406480cd018a02fc6c68ded1a1e34b40b2c1650463011422d807082ff05ac89f91af05960b34167817f0d3e0bfc18082311aee36cc6f781d324da12dc8de43aba46e1eca118c4b10cc208c41d5858d0e821ecc9368d97056236e22c6c0730ee602640e9858d039a164c6b58d79197a35a461e804d01a6088404942319a6236dc6fa926d09261ec46ef873d079e48620bfc16b235e05fc25886610d1a21943a087b3046249b46db42318e261c443a486b10c8e08c46644749999e08c693685791ad905fe0b5913f1b6637bc93684b70f661d0443282bb0d1905ae263854282cf07a48d7918705ea1c4c38886cf0d8e18e40b5816702fe1d2411886b509120aec94b8cc90d1a21943a087b324da35b42ba8db28e930b3434f8301057633243a48683091225e404c818515a335ac529c2b11af925e63b887730e7a1d0440c87b324da36c49288db28e9336d46f28d7924da12d493487b284630aec678417f82ce05ac17a86c70d9e18e40f491af230e1c4c388817f1ada08f493687af0f621ce439e87c90f7a0afc3308d7709121ad46bc80cd0d3e49f20bfc71302d605fc0b382f50d8e1b3c31c91870e2208c435a87490d3e36d411e926d0f621cf43de867b057d1d260488ad0846305ac0bf81670e920bd436386cf0c7207a48d7918701a6122452989791b6608f493687b10e7a1ef415f867b15a205841184a538e2a1c4c15c82e50e221a7435882b3046225e63308575199108c66d98d0f24da07d6062913c82ff059c0b5874905ea1b1c367863903d246bc8c387130e222cc45a58b4d057a198434486b501a612246d98d77030a060c8ec8a53019203140b082311b19059e0b582f50d8e1b3c31c81e9235e461c38a87130e2247e40b381bf12f249e416780bf16622d2c5a68a53057a1ad40c1817f1ada35a459d81f523b149e66918d1d1a3e49b406481c7237925e625184ab096e12d46958de51bce0b3c2d0817f89e62d320b3c74903d2461c0bf8167095612dc25a8de52232379a0bfd1af0172033406280bf1a5e33e40b085bd2249059e8fc816b05ea1b1c367863903d246bc8c381670142028c1d9817f044a0b3c2d083aa82cf47e40b5874905ea1b1c367863903d246bc8c387130e22059c35a927b169a0b3c6958d1d1a5e1a7c2238ad102c233e20b3c1e9235e44641d582cf02ce05fa1d5cd231a3a34c4948926c82ff2cc45a5867b24f105ae17a86c70d9e18e40f491af230e05ac9458dab1ade370468384b5018a05fc692803124de111c2228dc51b7e12146e183ab01b244640b392931b8e15e44bc43ab9a4a35bc93f8d8482cf07a48d7805b0e2a059c2de822f04520eac8ed81c0a4ff071c0cc926b813201fc92dc76f111e1d920bfc16b2516341c6e0928d088e11146e284931b7d05ae0f492890e920bd436386cf0c7207a48d791870e2a1c4c3888dab1ade370425a816b01ae05840bf8ad10d620acc1728d99046a0a3c3d787390f922b3c69280bf05a60c22567c073008a024a0bfc7150e26372415982e51b3208d414787b30e821dcc0bf867b159d05fe0bf818301320c045984ad19996060c568416180b61c548da807102ca05840de51b58e2a011402381c082d7461c6e084b50e920bd436386cf0c72016c38987110d6a3714066869f1996322493c8443014236fc0b5925a8e930bd436386cf0c7207a48d791870e2a1c4c38884410e9247e48dc926b1a4a36ac6b78dc1017e12d49378d0708d61ad46e2869f1996060c56891b5037d49be018922500d60a3c3ad800b0e722014213526b83d246bc3a491f908820bd436386cf0c72461c935926f24fe13bc94c82cf169b2d2c33d8b4ca533348c6958cf924da12d4912526f818a02fc67c806f24dd49ae93d80cd017e34ba3a4c44105ea1b1c367863903d246bc8c3926b251a1d24911927a8e93122494b8749019203146808cff1a1e08c43308cc8a52f12c425a8de28e931d246d88d751bc649b433087b3199249a63a08185251d1d2694b926d0f6e48943a48d0f101649a294bcd6d1b6619841ea8cc9084e061494ac80d0e9b02643a68778a44b1ebc3db87390e921d6c4059224a51b0bd494586c70d9e18e40f491af230e))) (q (ReplayFast.packedGroup 6 0x1a7c184927d059646e468348658f5e1ce43b2875b00f200d49128067088e11140a988651b1e37748e983df016a120a432c489090a34a439ec2d30101182e6af8d5319fa357411a80c5096a18341479225088e11146b084851ab5163617a8165060e49a443282b90d8e0ebc1a187150e261b3c8928079227e18e439e8db90c160ac48e982e51b2e02d41668483169600a42c691e11ad91cf617a86c70d9e461c1839269075e0d0c0b28865224a44fc31c82b9047a46ac3d8873d0f7a0afc16682cf243e182c15a82b103be34846cf8d0323be12d4062921d24a1487e38987110d624aa417f8de90c1a33c2892cdb3047a46ac3d8873d0f7a449415f4865a30e4a744328dc31b6601dc17882c50592474c1d982cb046636340e281ed01924a4a432c3af0686461c36786c700f244fc31c92a7016a0bc42418dab1b8200a425a860d23c2314c148921f0f661d043b9886501320c0c34652a7a27e01e436886c7076602cc0f684830a8a00ac16492a71b554a766af8d5700f20bc416483b3005602cc2415269860e0594934929d1abe355c03c92b0a53b49a4183816505ea461c36786c7253a01e489f8639255636ac958c2f1059200ac2418367255f02cc1db52aba27e01e4952836707824aac05a82f1090637046c283cb096a183406481c9181a28f409792ada52a10b2955d13f00f21b4436383b7016607b4241854500560b24953cdc11b8e18342928caea53b370c6d9807705e20b1416491d3059608cc6c68367019207241db81ed2527476425b8deea4d30c1c0b282f5230e0f043058db91aca364c0e48df10192494489f84b51bd1477689f92688c170c1c0b2918705ea47746d98d551b0644fc30584b51b61477615a924d05620c1c0b2918723ba0b346a98da1254e44fc0e48d9f096a4942926c0c9018a3402183d2930192031418383c125390c1e9498307249a08f48c3866109621c4c38883af06860dbc8d587b10f661cf43a087bd10ca0afc16682fd0602316c62c868d0dbe1ac4328860722163132949d187249a19849498307096249440e281c9039e477416682cf254e4aac1588d6b23be3482955cd3323be35f2954cc530cfe48f2953cd93056236028eec23d057e1eec3de87390e7a1f243d891dd06094a961bb836d075d494604c876f0ee61ce43a087c90f6649b492891aaa5430cbc94fd1750e054936949918709624a7c8dc924d1b0a4a8468382b51b914a860e49215254149368c3816509620c1c949929f254e4a948dc924d03be474c1e080a1016a0ebc1a1836d044e065495491df1a4a0b4c95052a9a43e35bc04c87710ee61cf43a087970f0e062409d85790a3616946e352a7a37202e406480cd018a02fc6c28dc51a0e34940ef83c100b205dc022807109da08ba952d1b9254e072490f92a51b094a9e8ec823525434a846cc52a5a372079488180ef1a8246540ca83c123be0ebc6928343007201f43b287670e721cf43d787cb05224a8e33f8308a53f1c54389929f05ca4a861588dc8a53f47e403982cb25260c1c8c384b105e20b248e980270466478494c91d90192031494ecd0125370ad46c952998392073c6b45293860e461c25881652526355c03b82f1058a0b248e982cb004e08cc6a891e10192353c0e391d8a527198411e8d65056a0ac467e8d53018a0b3490c82bf0cfe1ef4921d24306114a461668d2082db011c0b6528d982619fc606528b8066019a183d18705ea05941838dab0cc2355438a87132516360c1e083af06da0dbc1b28db9056a0ac468282e51b2e0b345a989cb15d61b7c0a89178a517461c17a81651aaa12c4944cdb90c17072415a82b11a0a48546cb43079aaa12c403b82f1058a0b24013826923c2365c6b681cf23a6360c90a8d05056a36e20b2c1e9251205920b3cdb30c1a378a0b2c16703d246bc8c382f502ca182c42483071b661a142c6527ba48a020293cc8910ecd468e8d183088b1b0bd43a491871b7219fc2c64749819a02fc6da84891a4516368c382f5227e36c425a87130e22163418487c90e721d245998ccf23f2499624486b48b1b0b341588d96860f461c17a81e9235e059c305884902ca0c1c89f858d224b37c416682b11b410c1e8c3860d047a378c8929265057e1eec3de87390e7a1f243d891ab06860ebc1dc8307060a1a7c05f92699bca122469552658d0a461a892d1870c1a37a43898711059a0b3c6cf8d2b0566122435a8de5244612ac34f8685199e49a40c2873901321f243b9830d0e820ee43d983af068646aa424cd6d1aee183489f8d748c1705940f491af05ea461c330860b1ada35f442482cd056235aa424c1e9235e35f411e82bf0f761ef439c873d0f921ec48d58343075e0ee418280c5056a33fa305d18702ca07a40b382f50732182c8d78661224a36dc0b58db10c0a19842ba87150e26212412b82cd05ca2cca892c4b10c06016c389871103a615e433f8ccf0d621ad432c91251b6212ec932512598e20f5420f847f10321cf43b8883b0132166405c80c9018a169c6c18d0502c244923a4c76f0f760afc11b81851b2e026415980c51a09182e8c381650cc2059c1cc86070c161d241668575109149a63b79237830a0262424c7130e2219fc66786b10cae19446688cc30bce45ec407d0ff108d1d3e695816b1a611d2611e8661057e1eec3de87390e7a1f243d891ab0686) (q (ReplayFast.packedGroup 6 0x349c9648d4301ba0a9c96ac315065d04261bf831d0fd2225c3ea831902124b5296dc2a525b30b346cd410986864b6416592bd1b7a0b3408452cda3ba374295ec0752599042603a82cb1b360cbc1578d090212349c1678dbd048a0b1a084c0c5259646bc6ac92c91a8603740a8928b257a042296cd2c325af07941db52d586320d0c1bf831d0fd2225c3ea82cb1ae246e496183af076e35bc0f481df1a9e35a49528371259e33fc1668153065e277a1bfc3a706fd4b3616382c5004e4b1e058910286ff0c743f4889711020e7c1bf4a5384660b1a1bfc37f06ce0dbc8b78c5a86ff2f441bc916f18290c7618e837f07120c6418a839f258e2ddc1b28bd086ff0dfc52992cc86ff0e9c1bf52d3865e4a9e3ee87fd111a43ea1bfd1af06fe0e6436986c7073e4a9c12b82a506c22f449638379182a0cbc94fc6df253d4a9e953836506e22f42953d1af254e2d945e88379182a1b7c16692a0a5a3076c8ef52a78da61b3c363871306c20d9c1b782ad053a2ddc62d85fb18a61b7c626825f0b8e442a18ec385070e0c7418c8315054f4a9c15392c519fe4b3e15792cd859a35aa153c2cb1ae234248d78d59059e349c0678acf259206a46a18d87029e46bc6ac80cf159e06a46c381c92592350c09a87830f12223c433877b0f6a04248d5803f1b5a0a9c6cd52a7a54e35c403a91af1ab24b3c6c381db0326477c0778d271a8602ec0a892cca59f46bc6ac80c302a64b328d7c1e3235d4b3696582cb00ce1d74448877d02120b3c693410980ea4b246a18109032a063c0c8809f0026024a964c07525914b2e03a80310066349c6a192c981de06b40c852a7a5864b1496383b3038a07a40f681df1a9e35ec6b480c302a604d43c18789111e219c3ad8775013212cc25784a9254e35da963c36706e22d92962d2c303ca47fa961c2f902c94b0618c83a70709486e068921a9a33054c0a88d3b23be346295fc2f9097e1a9c34b52bd8efa22443ae4759862a0e143ac87e8a57735bc3308d76a237446c67f45938946131425f84cb0b2646940668df51bda15e46bc4593830a164c6bd52b9966e163c59552b78d9e1b1c34d86970c8e18d295ac4bf016d4ace6d5828d046a37241598d98861f0f5400642318e221c4c118816505f2474c8ea91ff016607140f6869b0d2e1a7432386b9099e4acc155829d0c5649341d783b9061e1f3443f875f249a4ad46c88d8b0966468a95ad1a31bf612cc2578d0d254e378a959c6cf0d8e360c6db8635019244fc8d184af1b65163625984af0b1947560f491d4a3fb033c56751d981de47828c8c09f014a4642118d2a5256601648fe816505f2474c14491b90d9e1b1c8ff91d9056a027c05980bf019a032434d8d1f1b1e08c431a4d3d9a7a053c6a952b3a3fa059417c91d3237249348ec52b1876e0da41d951d985f20a2436786c723fe02cc0f6869b0d2e1a743238635082a47648d1929d095e371a1abc05b03d20d5a955c6950d361a74251830aa3b30be411e91d909461a6c34b86030d3a44f493651fd82ca0be48fe435786ae050a690c3151a414a6694c8d4f038e3542919d2330eea1ed404c868b05254a4615f809923da1ef2694cd2925223492953d13f23ba3574018815300cd4a766e1913f1b814a4e03b82f1058a0b24165823323b14a261dc830ca4fb4774937c03100fd49a604c9251875646aa90fc87f0f6548766ab8d411a0e44960a881349b4f031405f8cf89a530b4c1678d988e931e8c3a0c87f0ebd1ce6687913f1a19196e3308db28b1b36cc89f8db0860f026491c813a82cb0bd48c38165060e16346d98d550e9201e489f8db1096a196c1d783430e72360c0ef91d3016a120c01491e11ada073c07280990ee61d043c3813b169b146c29285a51b6d1ce625a92888cb7163417a83071b66461c0b2913f1b6212d46aa83c12512360a305c0cd013116362c68307230e0bd438987110d9e1b1c30582b10d6218c46f882af0562095c1cc913f1a521ce432d8b4d23f209cc244886519962eec34491a3062a0614690c32f049e0e125a8c8970fd1219634f8df68cb7196c15d8dc88e7318346f4460b8b1a0c1c17a91870e261c4436786c70c161ac43188da70e261c546f8865b05ca1ce433c8dc9059a2d3239ccb51059a372232dc07905e20b240158483016647fa305d2a50b1a0c1c0b29187056a182c89f8d5f1b42343c11a80c5006a196c4328d2106120c1433c83b9051e1ebc39c875b00ce054c6c681df24b134863e487cd0e721d043d7875f051a019c1a18153075e0f046c64865818a37b434f83090f921ce43d78685051d196e16582cd2372370a305c2b5060e05948c382f50e261c4436786c70c72182c4328da11b3e340c69484b50c1a348435a8da30d3e111c64492250caa196c147829119ce33d4120834b221534866818d9f091212146908d9d24dd21968c38165060e182c95282f5046a21946878167252e378c0628035051e1ebc9128739088e1d6c6f6806702a636340ef83c124b121968c38165060e182c2c686851a5201e411a82f50d8e1b3c31c92a50e260a3c3d787390eb62194686803500ce054c0a88d8b1a8a077c8e983c1014202d4113822f090606cc2de83df094134a606280bf2446122467c4865a30e12d43d787390f921d944328d290912121467c8d0b05a600f40404d29a30e1c4c38886b51a22) (ReplayFast.packedGroup 6 0x4b7e05980b10c3e1a6a939c1db03ce46bc0e292fb25be35446b180c3260202643b9887f0f6602c405291ab051a49cc6ab52df83b6018492692fb03b6079c8d781c5014a471490681531a7636440778191032a4c343db883f25bd4c3605880a523560a34985d2731b094716924883f0f6e0a340038003238949263b1878b24914c2625b918e87570eac14853079b1a44fc6c552ff838a02940a981350416036c97f52fba5f64c0e8d781e71ac64c040ed8d510186071405280990ede223c3b293031a3600c4983920d1a6e03bc0c8819500fd4c1e8d793031a3600c40f38d632602076c6a880c3260b071490951e7a3ce1dba981d1af03ce358c98081db1aa2030c0e280990ede223c3ad92c91a6e00cc0aa8066a60312bc2598d5f227e357297dc1db03ca0d249658d870186054c033875b0eba223c448876f0f061d9c97d52ff832a064297dc1e503b6361c0a980c303ce37540e292fb1a86037409b85251b9e44fc6e892fd895e026297dc1e503b6361c06181e71baa071405280ef0322065404c84af095212cc93e8dd0a3db003404c91ed0e751f0e41f87c2a3eb01dc8fa52f79a82371c07692f6a5f34bd46bf52f780b607ac29e8144a5eb0e046e5480190fe2002979c24505d14bc60768356a5df1fcc406525ba4b6026288ec4df223a1dba968c0c30176360c9688d22a5db01dc177520d82a24832975c74904154ba605d807d00d24b9e3a08768a5c3039409a489f913e026296fc7770eda026425484af096649f46c652c5892637d2921c8990fd7224c3f5522f818607241058135247e1e8a3e0c8670f81063e38a8075031e440c07781c300f646bc68c8d37241b05546a851cd907e1db28cfc8850ff11d363a6882885df092c17782c8a2d320fc3a3513d888e02648cf80689a3b4734107489f90ce1dd23f4d1690fd1221644388848f7b1ddc04c47bb9ae246bc6ac45939066211444f4161829e0cc2084c315066102e6084913d0b2602e48d781611ab21eec6c381c91a3a02c405981e71baa1ef46de82c9005609142418d9b1ba212bc90a8b31966234223dec0c90f7a376434b869b0d3a180c8d19219096636b43158dce8f7b12dc3de4d1da35e05846ac87bb1b0e07242c987150326063c00d802901de070c68e8dbd241a48bc6ec87bd094612c42418dd08f7b032404c87711122375c3de82ad057e08f46d6522f9b0e356436387110da248ac25f84cb0992374c6ea85c31b9e15142d68525194148ae3888713016e1a5c34d80d30c8e1ae2906cdbd019202d490682f71b5a486411e8603057e1a4c3de869d2485483617d9139855a375a68ec09125792cc615a8dd68f77164c0b091af1ab2076c0c9818f23be009c01480ef032a349c6a180bf007201f43b387651122223c3b887cb0f762cc416480b505e6120c1848dd91ba21a7c2588dd3013244640eb8dd4966336f415f823d046e36b41528d9a92971c5438883b90792076c0c9818f23be03bc0ca8d271a8602fc01c924692630b246de4161a35e164c38a86cf0d8e1c44389816125be4b741e481db0326063c8ef802704420ba417682c9054a0ac405a82f30c62168435883a717ea2ffc946858721d905862c987150da61b1c389836105324834152836705ca13aa05cd13d1ae2058405c890387724b7205cc109227a35c40b092df0e2a1c4c05c8d6f12620b946b682af047a33fc15f80c50f7644e418240b98e221c5489e8d7102c24b741e480b902120bcc4818d7e82c302e4058913d1ae2042436986c706860a646b6836102c20bcc6bf894b1ad2072c1dd80c9234a1c7c25a8d7b02d635d24a5cd7f073e240e1d4871f1af644649178d7889d70e7c58641619ade08f459891aa817344f46b881090e2a1c444818d6d02c202e41e4836709d5240e6b88593241a24c4481839f06ce2c32481c7150e26240a498cd710e2a1c4c96f8903a4560b9205cc1090b2644f438a8711051205841dc83c906ce02e22c9c7150e2601dc03982e9120513ae0ee81e1042e353c6bd834917ea161c5ff40b9a27a35c408484eb12622fd497187af111e1f2418280b9019a02dc6bc8593223216466bf871f1af513ae89e83a71ae105862c88d69258a44f4970805b1ada35c408492dd06da252c05c80c5019a02fc113822f19fe35e468e816100e613aa4a5d2dd06860e7c4a583050f9a21fc3d992e3a3560a349398d6e8b234b1489e92e11ada35c408481cb0776032461e8305234a0e9c3e684a30b2221fc6bd87b302d60a4495b868b1afd4b1689e92e1258a07746b452e19ae21b4c363836125b94b160e2913d1ae2042436986c70776032461e92dd234a0d842c881eb1af544f608492c302ca4b149708d6d25c60ebc1d987e7068602cc0ef86030d2e35a4148869d019244f2971c109258a4b840b283b925c54b963d9828ca5c74b0c8ff91d3016607140f68d69256e35ec064913f1aee12bc8d252e1846247e403992c30e2a1c4c90682a505c94b7e1d38afea5bb0e9c1cf8bd0a5a7095c96952cf90fe1d7c03352a58e221c4c27986b486ff0c3434e8692863b1a7434a42a78dd216243924109854e4b0c16591b902120c743f488970faa47fc95291d323aa07140f281ed1ad2353c6b78d7b259e33fc0a989f3144e0d942c889df242a4b52153c10906fe35c48d78d5905964af46de831d0fd2225c3ea82cd059e)))) (q (q (ReplayFast.packedGroup 6 0x21e436252ff8ed60a8c05891d3075e0d0c972c0e525ca363425781c500c24c343db883f0eee4c3a972c1c5016602c4052913f0906362c0158525059204ec8e58d84a58b3754937d1d31b21473603e9191a39a1eda3dac34903c203940e2926f1b1646446c785b30b36146c09d878910ce1ed4986519183c2071406384a7232149be0f081c5227e14e46c6859b08ea16cc6c780c7232302643b9887f0f664c326dccd7b03c235a23e7c87f25c91dae15180b11b06474c6d6839f0546360c0f08db70b1a02c40e280b3014a1dac6dd86970d3a1f3c6d582c50596031418547d1874e2f223e7c2a31b0602c48e98dad04860e046b6476b8546360c0f08db70162474c3a2c71f1b590a8e3b581ed05461d1405980b102ca1a6c34b8db91b6e07c409286c70e221b4495f861d0c8a36d42e18db10a8a16b4292844718c11d160a980c30fa21e8c3d2887f10ce1d7c3d987750f9e019c0a98031000600bc06181c5016602c48c8830d01320a3c0ca869d0d021a5c3a247d182a6030c0e2820b032a1f443c18789111e219c3ad87c90eea1ed4033802f000600c48c8c1c50166027c05880a5060a0c3404c828f05961a7434080930d2e34d23e8c1c50186054c1058195042249bc0f6824325fe03940cc9191026e1f343e8858910fe20fc698875f0eee019c0368099006e13449628ddea5ff35ac6bd8589026e036c06e8d3900a20cfc0ba8122a4df054c0618243038a02c405292d10eb61d7c447887f0f061e8c3e682110416464418282cb059a0b146b75191832a07b40e280e5032e066409b85891a62352c18282cb23211dae0e2926f249e49bc12182a302a6030c6b68dad01ca1dac9178d23032a065c69f9191260a4c6a937c2430546054c061926f1ada36b43b58d2325fe06540cb8d3f23224c141218d6d1b5a4c6e1c08daaa60b0b2c16c8d97006a0c1403393038e821f3297fc2431ada0a8c0a980c3038a02c4052820b0f4a0e044338dab0f9e0b14939c2cb06091dae1218d6d0546054c06181c5016202940cc820b0f4a0e044338dab0ed60b14165803100f949be0f887150e2249bc1e492fea4df0d2449880c3038a027c052926f2606374c982802f006200dc6938dcd01260b2c2468dd1094a4692151c153018607141dc82a306860ebc939834924de24c49818dd3260a00c401b8d271b9a12346e884a5241e01b2982c2431ae203940a980c3038a02cc05580a500d21d6c44787370f06003409b83cb0a36120c6e883cf07aa37346e78455086d4c0e93782431ae203940f8812503de054c06181c50166029498180690eb6223c39b8783001a04dc1e5851b0906166c6e885a726094c0e01880372606349a982c2431ae2030c0e280690eb61d7c447887f0e6e1e8c006820d079e4c846e6493181620294119823d126149be0f88125048607bc98d8dd324de37342228dcf0a724c1298dc44726364c7e29c8dcea4df090c6b880e503e204940f781530186071498f81370f06223c3b29321092649bc69353218332124c693531f8a364c162d9859aa5ff090c1a183af069235c407281f1024a07bc0a980c3038a0654982820d0f4621fc3af878725fe04dc28d859b26364c762d98dd2a637110405980ab088e11246e78dcd07ba10da982c71503e2090c0df8343075e0d246b880e5024a07bc0a981c50b4e166c28d81370f06223c3ad92ff0a72373c22284471b9a124c6e953038926373297fc153018601b2970c51b0b4e166a939c3b905460d0c1d783a31b590a8e0a980c3048607141518d6d25c21e24433877524e60262968c03500cd49ce2c68db703da0eec6d6524f82a6030c8e2520d8c061a6a151c153018607148e2424383ce49cc12192d11b6d090e05980b105464c4c97682432606076c0e2920d1b0a030c0a980990ee64bfc43f8001249d4bfe98181db25da36140a980c323cd483698181db235e0714052930525fe48340a992e91a7600c4077809903221dbc0ca888f0eca0b3c03e52ffa60a090c98181c525fe000491a530583b6018492652ff83b601849269304a5d3347c9648d3a8547090c98181db03ce07940e28dd51b22030c15180990ede1dcc447887f0f3e1e1c1dd92fe85474bb40f38dc72606076c6c881530166029498d8def227e120c6f3802907be129c0c88ddf1bea065401b8445091234c416792e884874c0c93981db03ce071405980b1015602941a182431b6e364497680c302a6371c1528da5006a08dc90a80670eb6223c4028737263637bc89f84831bce00ac1e583df054600346ef860302621114214531b816602c425684b11bce37f498cc62b0d35090e12192d0a62f0eec8d252d1a4e64c542c6930303b6360c0a992d126094c5601880331a464b2469f4243816602c41219313896e12cc8c7869b0c564b7c6f442438486202443f877303b60714030930fa49a02626cec3bb0619090e9818243261e0a9405980a500c2368489f84831b3e0f2c1ef85251b3a1092905c0b3016202ac0528dd1227e120c6e7802b0796149490582a2a61f4c0c0ed81c5242a0ab46c94243a5da4c0c0be80b903b6071412186611b0a0a9490a8d9884870d0c981930f0486180c93093110c560a946cf5311854a36a2121c0b3016202ac151869b048636a2987d30303b6071405980b1261e1a6c30192610c5648546c5530fa42a365297dc445084d) (q (ReplayFast.packedGroup 6 0x35fa3afc03500ce1d7c43f87cd061236741668dbc9ab705fc97682431ab6366c6b583811b31356e154817e92631dbc04c474582fe356c0f582a51b4907a64988745059e1c44389817f25be1ae405980b10d3618ac34e81c51bd207a469984ad091237c28c7c4891ba1356e0a982a51aa51d160bf92df0e8924c6388871302fe4b7c35c80b301621a6c315869d25da071438a8d5b05d212244988dc1236e370a498c7110e2605fc96f86b90e2a4bb46ad82e9091202cc058869b0c561ed434e8243038a46ec0f68931231e0eec6ba8d77095a0c2a8ddc17f016602c434d862b038a379c6f791b7895a468a8c7c3811261356e0bf80b301621a6c0f887150e2208c41e4893107760e9c14e8af0926305fc96f8dd68f6b05fc05980b126261a740bf92ed038a1ed4152809923461dbc44787c91b3a4b646de47b582fe07148db83b921e602623a2d2ed1b9107a604c876f111e1f246ce830d2376375a0bfc1c5016602c43da817f03d207743a286970d3a24c46c18dad1b6e1634061918e926302c43a2817f03ba1ed405289311ab6364406183bb264208cc11e82c91b8d495616482332359494e11e91aca49712bc259924a9ab702cc05887450d36180c0bf81dd038a356c8d080c5235a12bc2599306a34302c40528233047a4c8a6adc0c3126202cc05887450d2e1a740e28d5b231f02641dd90f3a3420c326adc0b1014a12bc25983bb264208cc11e82c9253924c605980b10e8a1a6c301817f03ba07a43da81c51b0e24c46ea80c3235a1ffe25784b31ba244fc6e74745818a05fc0ee81e90f6a090c0e280b30162029438a87110e8a36ec6bf8dd91bfa463c04c877310fe1ecc3ff8dcb059200ac11984831be615e41468343073e0f243e847ff84860e046bf4745818a05fc0f487b504861d146db8dd51af61ffc9854d2ba4a637ba449d2fb1bbd1ffe0e280b3016202ac05282c9005608cc12284831b4a37bc01a84b1235a0264301860d0ede379c44788928e8b03140bf81e90ffe1d1469581e90e3e24c2695c4b7038a02643b7888f0f9207a48d6871f016202946de82c505964a8a3ffc7110e2a05fc0f481dd079212dc12181c50ffe35b46b88d69047a0eec92a48938eb64c6a3ffc4b7018a071404c877310fe1ecc4048771112220643cb876f111e1d940bf81dd03d202cc05287ff227e120c1e5889307be133c2448d5b21e636e4695819924f943ce6d78d23006e066403f4db98c1a49b26adcd831b16362430692fa91270294059817f03d2077425b81c501321dc4448879710321ffc24183cb227e1dcc43f88091126360c6c78d8b088e497a449c17f03ba07a425b81c501321dc4448879710321ffc89f876f111e208c38f8dd31b9e16b422384de8fff12dc0e287ff0e3e37442bc86611ab51ffe1c08d8682ff1ed40bf81c5016202946aa8d631b724c043ff8d57059200ac8798d67112602cc05586030c1a35746b2845d087143ce0bf87b51ac602cc0588d55260236e40e290f2a35b46f414747ff82fe1ed46b193011aaa36e40e280b301621ffc6b390f38d36180c449c28f0f6e20fc44947ff82fe35543da8d632602090c6a781c501621ffc6af85790cc21c7c6ac91d31aa2030c04c877111221e5c40c8d5b88fe00240cd81888fff02cc052913f090635741e583df0c1a356c01b8445084e201444787ff07ed1ed60bf81eb03da35640f08d51077605fc0f58d551b7207b40f086d30d8e0d843da828f1b7235440618d59038a1c5438883c925ba4c846b3868724a936e605880a5046608f41648d568f6b05fc0f581ed1ab207846a880c30da61b1c1b081c5016602c438a87110f6e1ebc41f888f0eee1f241e4830d25ba1a7487986971acd1dae38f8dca842f07143db883f0f1604ec2c4858f0fa2085c5f842a3896212d4983417f85461dac97f817f0692049436986c707320d846dc80c5258a46b43da92e51bf91ed61a48db907321c5438881e107921f443da8bd0a5cb4b94985c3811b8d4b960e280b30162029416482c500560b2c24191a5096237ba8d6c349018a4b146dc8243038a02c405292e50e3e46b497c92e385960b12962c0b301621a6c34b86030d3a44ee89d82909b73090c05980b1014a36e497187af111e1f2438f8d7f0d2e1a74062830c82ff4c2c1518d870ed624c40589305258a4bfc0bf93251bb2031499053259262071425b9255818a02643b78773111e21fc3e487b3061a0a3c34e86790c064aa20bfc931038a027c05880a5042603149908dd9096e469416582c51b7a49541668d2702fe366a990c0b301621a6c34b86030d3a0a3c89dd13b06194c2e05882a325fe1dac8e980b30162029406293211b2a1a6c34b86030d3a0c343e6887f0f660a3c936930aa6470b246c253218cee059297fc2a3048602c41cf930525fe35c48e98d68a60b07840f68d86a5ff02c409282a3073e4b141dc876b0da61b1c97f83611262071405980b101564c146e980c7095202643b787710ee6223c448887f0eb620643d9828f0c061a6c6ec860d1b9e44fc6e8857908f20f2c002931b8872110403553059b0e24c41dc931b051e1edc41f880b264237442579304a64302cc052913f0906373c1e58525096610b298dc0b301621b44301869b1bb218346eb8dcf08a605ec2de870f04560df4987c11f0a314c160e288938eee031404c48799126) (ReplayFast.packedGroup 6 0x74404c877310fe20243d99271259a370493a82f324194b3626585a50a3607440b58da51b5648ac6ab4da58e221c4c17986970d3618746d286b8a4eb36c46e0807705e649d2938c17f0996169428d85a11b320f5421684250c06111c34d82f324c716cc6e24d99882a370c9548d98a45703946efc349060d07a60f4856f245644fc6f38ddf24c60e046ea92cd244e071c93852cd9bfa4b3425a823d250318348d652638176031c9315209829a05226efc1e90ade37f4915913f1bce12d403c8dc705de36dc30680c5241237540e88ddf227e4a046f34ddfa27e379c22284471bbe12146fa52cd85ea36da904c17f00ee0bbc17891b91b6e0b241db83b3059608cc90452bf859e4a8a8c3c447230e19e42705187888e10ac2c284de9bb3461c6ec42439bd6090c6f052a380620202937c71f1be537a66f48696a45715bc2ba8deea3df12941ea91d5888e109a8c7d1ab0f5e48946f8c88f0c061f246f886949b4b01dc164801d1b4937a603c92d89b4b1c543898077058a0b2405b824525bd0c3e21280690a3605340a241e9830a060c0c38da503d237a405682f9061e37526f4cd6302fe37a46ea83b707660d0c1dc8d5b24dd37c634e830c9bd30e041878dc7003a006416441e9830606140f48de9099e37c417c82f3231e36f43ff80bb00620b3c92d807c9be337a425f817f0d2e37c489cc079090613dc00f80b69be337a425f86970d4e15e46f84de983d21c4c6f48079098a120c1e583df094201ec8ea82f9231e47bc89c51d58e2637a403c84c509060f7c250801f02fe48aa8ddc2cd046137a60f485791b4a061c0c1817f2376374417c83b707660d0c1dc8d5b23a636320f4c579070237a400e8019003e02b405782c903d136960c3818500b6475418792a31ba90c3e0bf87150e260e046e3807705de0bcc16292db059236dc6f78233048a369401a830f1bea12fc972430f818e12948d680990c061dc434d889109921cec1878de6a3ab016c6f491d5254644e28eac05b1bd2060c0c2817f082a12cc8ea84cf257e4b348c752bf897e1b3c36382f9257e0edc34d835f0c6947562bc805b1bd21c4c97b8079098a120c1e583df094201ec8ea82f923de463a8eac57925ee01e42628483079647bc8ea8dd2a5ef4a8c6e851c9a392026296cc4f7016d4a8e17c91d49bd315e40c2817f0e2a1c4c1c092a31bd201dc17782f3058a0b24119824525b6378c96c84bb25cb02dc96fc0d305d94b6e03b82f3059200ac2628482a5b3378c6f68db30992031c254869b2577180c8d652a38702060c0c2841509664a8c95d84cf2552497c966c0bb006249aa95dc4b30af205fc3898d9900f2131424183cb07be128406891ef016e0bcc6e24d999b8637b403b82f3018e3662951c4b3082a4a8c26792a91b0a497c061803124fd4aa625f86cf0d8e01dc17782f30d2e1a6c3538634a54712cc2bc8713254601e4262848300560f2c1ef84a100f647bc92f82f3059147be063844723dd4a8e6c68dc31bda030c03b82f31b330b2422382451b42026401a8d9882ff03140bf52979bfa14946b3527d9b7a1dae3b58dc6a4c734c42448df4a31f37546e98d270af2463a92fcdc71a4a37142bc84891b8548be89f8dd10cc211f2905c779013146ee6b185791abd46de94e84b11b9544e66e78dd5227e15e46e84de9a53a15e46e34d9b813236663b7888f1b271d6c0354d89888e054403447b582a204da3afc153026d18ae05c92bb1afd13ae330847e848700dc222806a83d3120c6e141c5904613820bfc17f038a02cc05880a509d61a6c96f86030c561d7c0f481dd03c21ed404c877310fe20241218dfb1aca49842928df1085a0f2c2414243848605fc9768d7511270e046e047b59bd212cc6fd41e989d605fc96f81e91b251d7e275817f25be07a46c984eb02fe4b7c0ef8dd689d705fc97682f503d2090c27592f9048605fc0f482f525da13ac0e28d990f6a19843af80990ee621fc404875f0166029438f8685112607846c6913f0906362c1e583df084e11146c44893816602946f7913f0906379c1e583df11251d7e15184b70ebd366605c83810f6b36140f0871f1b8d1d7e25a81e11a5513ae97681c5260a361c6b88dd91b7a37540ee87ff1ab2026407287711122206493181c50ffe02643b9887f10123744905913f0686373c292830683d305fc05980b103d21a5c17a84eb077644e2275c1e902fe02cc058869705ea1c4438a81f1079213ac3af92ed0486366497c81c50f6936660e28dd90f6b1a0c8d2475f82fe4bb43af82ff016602c434b817f25da090c3da92dd25f20a7495447b5816602c434b817f25da19ec6e582cd262113ae388871503e205fc05980b103d21a5c17a83c925da090c27587b5187e316415d8dcb1ade36f438f818703060e9c6e381eb1aae356e0a9922e8f6b4bb41dd875fa5b636f2275c17f25da02cc05881e90d2e0bd4388871503e20f2412181c50e261d7c1dd84eb1ae201ec0cc81bf05d2295a3afc30b18b21a2497c8dd889d70eec6ec84eb095612c425a92cc89d707148d141e983e205fc97687150e221c4c3da81e905ea1ac41e484eb05520b923a2d2971bd612b46f944eb8d3a090c0bf92ed038a1d7c0a6815302aa356c6cc84eb059a1d126ccd2f71aad356e6ea81eb1ab11d7e34e817f25da1d7c6ad44eb87760e04275830b0d12))) (q (ReplayFast.packedGroup 6 0x4c9626280b5088e02643b791d5111e180c41186950d3a1382988d311264a4c9c994c71f26154c9e6e984bb1b9d4c966f28df9097637aa6f2c4bf09923792991d2371b854c7e29c8dc0a63b0f54275522f9b9e48bc6ec523787aa11e2904c1d103a637528eac77310fe20248f791d503d237421d5c3ab0131473e251817f0b4216cc6f2513b9bea1c7c6fc4807900e44e6448881882cf111c0b3511d895212946954ddd8a820512215c0990ede223c3ad806b000646b2214cdb70e3e36ea0b3c415084a10ac1e583d52636059c6f941e983a20f541c08d98830b0314214818503d205fc90485a10b4a16cc29c8de490170be40bf91fe885348244058ddd05ea10a26eec4cf12071c4438991ce9017202c0b28428901b026491c813690174824267818508521f4e0bf87110e260be41d983b70d2e1a6c1dc83430d3a1ae4301861d227636c2214c18503d205fc90485a512064c7a0c2c1e902fe48242d08903030a10a43e982f526391f4e0f4817f0b421c4438982f70d2e1a6c30f85b30d7110a60c29209120607a42148dd9096a4c1c404887f0ee602640e381650ef110a60c281e902fe48242d08903101a12b4214844525c24c7403c848305f20f7c34b91391bb910a69048185101a12b40f4817f0b4a146c2d0890302fa1c54389842905f20bcc6e98dd11b7a122488c8d2705d206fc6c384ed03320b3c5254429882a05fc36786c70d2e1a6c34e86030c6a1a9c6e9880b076610a41dc87d2901b061420a81e902fe48242d2851b0b42240c36786c7263a0be41d986970d360ee434e86030c6a1a9c405842d0fa7203418687f30fa5202e1e583d5263637b23bccdd32232361a0c2c1e902fe48242d085a70b4a146c48184a7088e06144058dd90d3e139441487f30ef248da405c2f72645061622384a703d205fc90485a10b4e169428d8903100a37640c2911d0131201622384a726460be41798dbd1b5a08f4402842507960f5498d8dd0900b2014405888f107e208c3db84e5051e1a74301869286bf0d7c1db5323894e1a5c34d869d223f180c88f5307896a10540bf85a50a36168498383cb07aa4c6c0b392e108554c6e03c8482a60f12d40bf85a50a361684216860d260d447e215911f09c9447625a911ca4ef208c26f5209920607a426384cb241205946e75209920607a426584bd241205946e95209920607a426584c324120bd42ba8dd0a41307a426584bd0e221c4c35a89031bb24c6c22384c3098e128c0be86cf0d8e18e493b9209246d49de0bf816724ed48263b9887f10121dbc4478823088e0f54212851b0b361a7c904531b83d2132c481931b25da0bd46de531b83d2132c25e87110e261ad422389031bb2131c25180b5015205f436786c70c724a1c16282cb030a4c6634f91a2a50f01846d5860d250d367e01883d500fe1da43b3887f112220244128d9e920703144815311897a131c6f249038702240a982c7110e26133c255918d239f0bdc8e78696a5ff0bdc98c522b83a248aa970c4470b6637b293dc44724c71a7c27052098b4e13928eec16724a5473e34d861f0d71376e25e84cb1bf1367e223842525c2137a481c1d103d2240c2398079227e130c241802b07be367c6d792db058e0b2c8e7918d1bb612ac01b91dd24f64c428e7d13f096a129c6f091cf048600dc97380809b5f01e4261848307be05fc2d08473073205f438a8711253a36fc25384451b8a122488c84ed1a4a06fc6c283c903320eec5424d9f82fe130c2d2851b00f2120c1ef83cb003e44fc90482ef25b602643b78773111e21fc3ad8809048636bc6cf8db09b5f109421684450c1a36ba904c4c300f2120c1e58473253a4a54931490383d205fc9388903260a1d12481c90303a207a40bf80990ede1dcc447887f1046202490492ed1b864bfc9828dc0a5ff4bb41ea9263097a371434f844709ca4b84212526382fe16942d0851b084a111c9315209920607440f4817f1ab6482498985751bc605ac26392ff1abd4c4e0bf93051b61367e03b877310fe1ecc3b7888f0f921d6c0bf931105960b1c0138233048a0a346cf834306924b446ae814d02854c46182830907761a7c6c591191bc9482603b81d101321dcc43f87b310121dbc447875b02fe10549888db302ce0a3c14882330016000c1a18349059210b40338d5f015a146c904531181321dcc43f880902fe0f5492a8d97016a16942d0851b084a111c983c5b31b69365e03b877111221cec3b7888f0eb60b2411982451b2e00d4006806b01be111469f85171b5d49561ea807701321dcc43f880902fe1834216851b0b4a02d492a5305898e4c0629c85a49ab7074404c877310fe20240bf8dc31b56356c6e0816b098e4bfc6ab4d5b82fe0f54306842d23de146c6e284bd0b49240e0f49271073205fc36986c71b9637cc03b82ef1b764c043a284a508ea05ac6fc83611ace446448180e5069236540c18d5aa603372c03b82ef1b7607440bf80990ede1dcc447887f0eb620249418deb02d6131c6b392ff8b4a03941a492fb8a360c1a941c17f07aa4a0c2238df9097a4bde2d985a0a50701dc0bf842500d6146c01880350b4a34d46d480b5250549c6265927125da0bdc972c69b0c3e3722938c17f09961694938853925b14b7e1a491c4a5b34b346f18dc1094a4aa46f252cd882a12b42538dc3255237b2938c17f0996) (q (ReplayFast.packedGroup 6 0x20240b38dbb1b56090c98391b0848702d425c8d9707aa36ca0b3c06d03d211f404c876f111e1f2488f86c70d9e105431c818502ce06140368543082a02643b8889110321dbc447875b0486121491b8df286bf0b241af82c48a871b1c36784150c721c443898db50d6a37e40b3c60d02ce332a0f4c06d08fa07a46f285430ef20e046d6823d25761a4c3538dd686ff02643b9887f0f661dbc44787c923564aec1d1837e8ef301b423e854301321dbc44787c903d237946da8dd3047a4aec88f86928a8701b423e81e91bca05fc2a18dcf1b4a36f22a1c06d08fa07a46f280990ede1dcc447887f0f921ecc8ea929d1b56447c04c8771112220640368de5030a1a4c266c979257511f60e881c70ef248220f4c1e908fa02648c7877310fe1ecc3b7888f0f9212fc93686030d261a74353830d08ff0e7c6eb447d80da36d46e9823d03a2379c1668da3056237da0f4c415030a11f425f92a91b7a074404c847f0ee211144488dbf103212140f484791b3111f60368db51b8a374c03b82f305920b140e8835f84660b2c6f3406d899e01b425184a70956129488e918d260a1f4c1af913f1ba20e04938435f8956129c252918d223a373c6f192db070236ba036c47d02ca133c388871308fa1ad4036818502fe13341af92ed1126150c38f930b07024c7c2d2454388fa0d7c976818500da133c38887130d6a4bd4449435f899a133c388871308fa1ad4036818502fe0d7c52981d1039e150c9044a5388fa133c38887130d6a01b40c28de11bb236b4449869f1be201dc30191a3235a0b2c5294de181321dbc44787c91bc21a7c4024de188fa02643b7888f0eb6061403684cf0e221c4c35a835f00be13348c68dbb000a01ac22084491bc20f7421b8d598a3615049158d66800b02643b88891103206140028478899b133c388871308fa1ad403681851ab24bb426688939bb2373c6de869f227e489a266d2ed08fa01b444984c70999356626787110e2611f435a806d030a0d7c2639209030a01b423e84cf0e221c4c35a835f227e02d40548d591bb2374434f8ccf2346198416582c51b7935660c2806d08fa133c38887130d6a0d7c26380b50152356416482c504660b2c6f38428a3631c7c6db4de781321dcc43f87b3234a0e8c1464d5988fa1336985871f25e90d7e36786c706be37aa23ec06d099e05fc23e82f9076e0d543e9817f05f20edc1a184cb099236c46f381d3252602649288dc088fb01b4267847d25da240c26488931b9d11f6036817f099a11f40e881cf2412373c2a1c5431ab111f603684cd030a05fc8d88dcf1b5a44fc6d28dd11b7a026411e87712576224434988190d3a468c15d847ca3630e0438884cf0e2646c435c806d01321dcc43f87b3099a47546e0847f00be1874220844908720f746df51d582fe0bcc6d2869b0c0649d28d8c38100da133434986030d2e0bcc04c877310fe1ecc93a861d1b91133605a84cb099248246e780990ede1dcc447887f0f921ecc26686030d2a447e34e8805873e0c32266cdb124da49d2036c4cf030a1b3c36387110e26105426686b500da0bd48f9835f8c7237c20b3c67b199101b626787110e26133435a835f088e06140bf806d03a248246ec85a50b421a7c6f8851b0b4e447a036c4cd088e02643b7888f104646c4266806d25da02643b7888f10460d7c223817f0702372c34f84e50e3e169c2d08dc680db133c3888713099a1ad41af8415030a1b3c363863900da480c04c406d882a1b1c3678639099e1c4438986b5088e05fc3b78773111e21fc3ad88090f66059c28d85a51be24a5c02d851b02fe36ec94b806b00da000c0a6828d06860522266c35f088e133c0c287110e2619dc266839905f21a5c34d86b90c8a190c1d88c74899b133c1af890302fe13340e892090b4a168428d85a7100913361af844702fe133404c876f0ee6223c43f875b10121ecc1c08dad085646ac035806d0c060d0c002814d0d361094056851b025e05246ac44cd86be111c04c847f25b60bcc90691d488ff02643b9887f0f661dbc44787c90eb636ac6de842b00d6180c0018693051a1a741cd830c86bf133c0c287110e2611fc976835f05ea1ad426681d1241237646de84c30d3e489e6e88661199d13360c2847f25da0d7c17a844701321dbc3b9888f10fe208c40484cd070246c69318dd8899b133c38887130d6a36f46e5869f199e1c7c3428dc723de130c6e1435f88fe02d40bf84cb099a48241af9226899b11fc05a817f23624c9223fc415099e061436786c70e221c4c23f86b50c721334901c1d11bb237c634f8ccf0d0a332a266c47f02ca11fc26682b9088e37c48c7c3811b5937c60be842b0c1a4be46ec44cd8e261c5405a80a902fa133c223847f1be20b14164824505da0b2c20a80990ede1dcc447887f0eb6208c404918f099a4c649418df2a31f111c20a848d09c21a7c1214df1882a1b1c36786390e221c4c35a92871b9511fe05a844702fe132c23f81d3241236dc1d983b707720d0c6f8918f1b8d37c605a80a905920b1411982cb240511fe6f8817f016a4c941db834307660ee426280990ee621fc3d9847f235636ca23fc0990ee621fc4048771112220640c283d523de11fc30182bb255537c66f89324863b180c18e4df1816a02a4223817f07660ee46f89327858a0b2c8d24df19b5602642158df10edd) (ReplayFast.packedGroup 6 0x352c98a8d551a7e36dc0a8858d2425352e0c284e106fe01d48d7817f232a03140c9801b01de357417980290fa235146b18d4b1b31358e34987110e2610e422e84570d71352e11e8603257649b425787b71ac6352c41f834902a249226aec17f0e221c4c34d8697016e369435c861d1b6234dc6a2cd5d1b2e35126d2c7151b5d1f466a08d971aad0dfe002817f1aea35b4980800502fe35d46d28d6f047a03140e28d7b24960dfa270c18502fe1c542708075232a064c00d80ef0fa2240c17b80b71b5f036406981c28fa3061427091af1a6e031403a817f032603bc3e882f30c3e36b66d98d999abe351c6cbc34902a2471269bc00502fe07540e581c52326354230fc3d5095a01d40bf819301de036c8d780990ede1dc43b9888f112221fc3ad873b0f0e1ecc30f8d37169b355469f8b4d0f6934de03a817f032603bc06d91af047a00340198d37069246aa30fc07502fe064c07791af1a82196c6ab44e1830a00146bb84e105ee1a6c30f8d7c89c300140bf87150da61b1c3888d6d09c216942d0853d0b66153c2db8d4f06c235e41e48d690692111c1dd8bc489c300146b687d105e635bc11e84ad018a071404c91ad0ede35f4301888f0d26208c34e86a71af2111c27047d1882a4ada0c2c00502fe02a425184bf099613243e881c51b2e46bc0c980ef030a35746a2803302a2484a6c4c7d11a82355c6e280331b110616054817f1b2e064c07791af000a132c0e284bf0fa2128c04c876f111e1d6c6a481851abe196c6a34d498fa2358432d8d48830b128c00284cb038a12fc3e880b50309365e00284cb038a12fc3e884c9094602d46bb8d79030a35d26adc783111e1dec0854d599ace372c6dd81d50692472c40c4d2b8e3e34aa697c07502fe064c07780db235e001405c84b10cc236ac6a08d5702a20d2409a878910ce1dd404c80c3017636148ef8d24912700140e2807502fe064c07780db235e37f440c93090f12219c3ba88930131332e1d389e6999301d40bf819301b646bc00281c51ace4a5c6dd8349060e224e06180bb14a518ae002862a900b02d40548005017205fc25e8ddb098635e46f681930cc2009c1648dc488a7128c00280b9100a02643b9887f0f0e20643308db31abe114c6a348199ace35342298dba900b128c0308dab1aae0d2404c9239243901b605a80a902fe064c01382c901de036c8d7800501722014261806d0fff07546b38d5f06bf19846ab406d818e128c00280b900da1ffc04c877310fe1e1c1af860d1ace3534229c349224901b606384a3016a02a40368df31b66114c6af88191a8d20168d786c7082a1b3c31c80b5015205fc0c98027059203bc06d9195032a111c06384a3000a02e436881c50a8a224c402927d01321dbc44787651046138426f85ad0576020c4bc867914a736548ef8d3492f3162464a4893800a07146fe8dc71b6e358c6a58819847a0d240a89232900b111c0638005017202643b78773111e21fc411880909be461c2c28d671bbe36ea3ffcdcb0c1a36aa2c8c0050b211f4e29287b48fa300140bf80c30176031c6c78d2f23be35e23bcc5250f6a352232dc0330c47054403344eb884a13368f8875a88a700140bf8d771b8649740c941c583aa07646b191af1af50616223806d0132180c3b78695111e1a740e2406da52a47ba002c0c5000a05944058005800a128c0bf806d030a1ffc6ea93011b9d06161c0818480db01b40c28005094605fc259838125ee3752036c18500da0e046e9435b873e1f420c2c005094601b40c2817f0e2a1b4c363871106b64c242298459096a12c48db807705de34ac88c91cf07920a8c89f816b06c2374423ec3bb0fa111660bf92f71bf9114e002930900da37e46fa84b50962473c89f8dec86b700140bf81671b7a0d6c94e8473095e49c46e3435b89664b346d78dc682cf128c96d8da525b10016002816702c907a689f863882cf202c002c06d030a11f404c8771112220640b3800503d20e0491741e9800a059c036847d01321dc444888190ede223c3b2818503d2374c6ec931d1ba2122495f8d2683d30e04002c16700da00149768dbd1b8a07a49888dc106b6372402e84590c4610f21adcdcb263e4ca20f4c1e9000a4bb40368dc51b7a059c6e5847d030a05fc38a871106b60e7c3e883c922324ca21add2ed06860d6c93e8d570b4a039497d41e9800a4bb40368dc508fa02643b888911032061425c932282cf01b400282f702ce0e046e984bf0d36187c6eb416785ee4bb46e284bf25c90016036847d030a07a404c87710ee6224443f88190f66059c00283811ba6373c6d68dd9227e374493684eb0c060f3c2298dcc86bf196c6dd400582ce01b423e80990ee2224440c8185000a374c6e78dad227e37441af84531b9a0f3c23c435f81321dc44488819099900160b381e9000a36ec98991b0800b059c036847d03d202643b7888f0f921de41af8543015a02d430180050cfe2012002c0990ede223c3ad918d1bd6001403584411ab210f23bcc16703d2372c94e84731ab64ca22a1c07701321dbc44787c9235a08cc1cf9273058d0d7e03b835e82cf01b423e81e901321dcc43f87b302ce0e046d68db91bb1059e36381e90d9e105431c806d08fa06140b38dad1b7a376403b860d199246b4119867b04870b1c16591a282cf061403681e90a8611f404c877310fe))))) (q (q (q (ReplayFast.packedGroup 6 0x16f41144001817e06540c482af000234a403e460b830a12fc97b82428b2307446928d85033202fc1dd820f841e2a4454487a508ea227a2c6c7750131090e388871507920dfc121838100f61c4438a83c9099e07446c28dc724be032423e84af01320d0c3b9887f0f664aca121c715037e0e046928d851b8e06641dd8579151106161bf8185048513e61578d2884870dfc02c87150e220f2412180cf008a13e426585a10b4a154e2a9854f00e113e61c0845889c3120c6c78df501924bf2241c4a50c15116638885c31b0a371c6e283a9877615e42d68c3686ff00141c08d0686bf02f493f430f800a345c38f8d1284871c4c24e41c5a4b602020c7c23505190616389849d09320114891417f8c6a1a52017c00507023422002c005005e0592036c8670f0100be4058005800a05fc0178d710f7601d48d78193018a00a406d80ef00da374489f84831b9e128c26284b9098637646ea81d706bd01b6002802f0f7635c403a817f032603bc6a18151232a065406292cb25161d74448876700da07246c391df00fe349a036c02f000a1eec6b8807502fe064c0778d4302a20314945875b111e1e0c3b780db013204dc25184af0a3616946ea402f800a05fc017806d00ba07140c2913f00f211cc002817f031e46346ba81930052120c2618d2a831f01e40bf8243031e064c062802901b603bc24184a30972130c187835f81321dbc3b9888f10fe208c3c3927b1ac21de46fa430f9ace35346fc803302a244f20c7c00502fe353c6bf80c5096a02643b9887f1012063c98d83cb07be35cc22284250a3614942d28d7a848700140bf91af1afe031425a80990ede1dcc447887f0eb620240c7931b00520f2c1ef8d73006e111418741c580ba131417b8de9120501b6017800502fe01b40c2c1c50986169429e8d3680db00bc89f8079000a05fc0368d751b6203148d7819301de3512036c02f030a01e40bf8243032600a4241806d0972130c89d4243830a11cc0028d7f1ada212425a80c5031e4c6c1ef8d73088a10aa0c7c4c30b21061689f800502fe131496d931b00520f7c8818d731aea35b46b78037088a0314035875b111e1dbc3d7809924da129c3018d790d261a9c6be402f800a02e40c2802f25da18ac8d787ff030a00bc976862b00ea05fc0c980ef018a46bc0c782431bc6357c6a3803302a2479c04c84a326124c046f74243830a00bc976862b00ea05fc0c980ef018a46bc121809909461d1425784b1260237f2121c00501724bb41af876f111e1d6c12186610cb63502121c76f111e1d6c32d8d4c805f063c0c2800502fe1c4c01791af048607540e581c51aa244648ef849c848706140c7802f00ea05fc0c980ef018a46bc6d68185031e00bc03a91af018a05fc0c9802701b603bc1d4824306fe12bc25884a508b237e21bfd2bd00ea05fc0c980ef01b603148d780990ede1dcc447887f0eb61e1c40c837f262a35543118d3e86ff02643b9887f0f661dbc44787c90eca0b2c00280b9061219e48d68291000608d41a480811aa60b6468d424380ea05fc0c980ef01b646bc6978d58805f00140bf8d7f0c5635dc6ba8d6d096200bc0ea81c502d6353a017c0c500ee001405c80990ede1dcc447887f0eb61f243d9802f1a9e0d241d5828d0cf208cc121402f818a01dc002817f005e009c07682c7059234e416580a125160c24182814d02aa1a7c1dc8d6924ae35e2017c05f00ee00141bf92d100ce35ac0178037048a00b41ee8d7286ff05fc02f814d1bb9063e0c2800501720dfc976862b235e03143ff862b00ea05fc0c980ef235e10543a284e1031e357c6a3803302a202643b7888f0eb601a422392e1100a16820c7c07502fe064c06d91af000a02e41af80990ee621fc3c384f90b4a168428d85b7031e04da27cc0990ede223c3cf875b000a02e48d7835f00ea05fc0c980ef232a065425e88051b12367c3308d1914a60eec10544e18c5601d40bf819301de036c8d784150e8a001405c84e101321dcc43f878706be13e433092970f6a353227ccd410fa6371a1afc35f1acd13866af8d471bde0544229c52510190dfe0c2800506fe46bc22981c51a6e01b44024453830a0dfc03a817f032603bc06d80270da61b1c8d78361018a10543a283a908a616942d085b70a9e16cc2a9818f1996111c9708df91b6a49546974453830a0dfc03a91af018a05fc0c9802701b603bc1d484150e8a02643b9887f0f0e2d340c2837f018a10543a28453257a0b2c66491a50c1a0e6c1d5445386fe01d48d780c502fe064c01380db01de0ea420a87450c3e1dac8ee8892875302d4164845286ff10543a280051afe35b41d4860d000a03148d6823515a10616002817f030a13841bf805d12060bdc97f8d7500ea46540c980b701de36921bfc4e1030a0dfc8d78d37030a13841bf8075235e05fc062819301de036c2c685a50a3613e46aa8d3f1b66054409b87830f12223c433875b0eea352404c44f9830a05fc2c685a109c20dfc03a91af018a064c00d80ef00521c4438987d10d26351421c84f90cb21ae23e8c18502fe16342d2851b09c20dfc03a91af232a03140c9801b01de357417980db0c061f44936823d0f6e4aec41f87630f1635246af83490275352636986c706c2001405c87150e22129423a8d4906b644641e4458d830a13841bf8075235e05fc062819301de) (q (ReplayFast.packedGroup 6 0xb2c44792bd159e1e7c0ca82328547032409e83bb1a52469206dc21700ea064c06d80ef0546360c6c08d3b069208d401f828d05df00348b487b6854701d40c980ef232a06540ea91af01920eec04c91a50ede0b2c44792bd0f3e08ce105814f1a7a0b346a04217a35e35446a981cb01920eec8d282cb059a4af46ab420f82fa02e48d78075000a1c5436986c70e22342467e821703aa0f249268d01041e0eec95e82ef05960d848d2847508f9085e0ed9195034e06548ef91af000a33f46d38cf919f6075401c821700fa1d9c44887710906026468884af2232344a10bc00505960b3c95e8d06841f46bc002924d19fa34040ea83bb041e33ec06e814f042e079c68984af01321dbc3b9888f10fe1e7c3c38211026a04dc1a1858506b5085e00291af19fa46540ca820b0f461e9443f88670f0e1dd409b80990a36128c25785a51a25083e0028d070e2a1c4c96480ef19f20ba488182cf160e079c2b68d1283df03740a78134830b00fc006417f80b244a2000c005000205fc1558cfe82ff0004002817f07020004976921082ff0aac684416b800a34520b4c07722190006000800519fe059e15a8d7c805f012488b4001800200145984001800a0744000802f02d6078488c81671a1e37cc6f684ab019a1a7c04c876f111e1f24411928902ee035402c8227045e46d42d3818482cf0744000802f02d6446438887130d6a059c0b484b1073e1b3c363817f056a18c4432923c830b01c422084e482cf1c4438991190d6a074436786c70772059c258817f056a18c44328367074e303c342928c82ff00149118d1101321a7c8794167877244640f080051a2e37e406a82af094a03346d48167234a34d416582cd159e372c11081ef0b4105ae0008169061e0ad438f8dfa82d3001468b82b51bfd059e6d480bf05a64692017c00103a21c5436986c70e220f2401780a50162059c6f98d8d077603249378def03d60d8496e83810d1219ec6e192e30615059e017816903d61b4c36383610e221c541e4816a805f1c4438a83c900020744002802f1a1e37cc6c683bb019206149378def02ce0114067846d0946085a0b3cd8d01921c5469681bf027a066405a8a910b421a242d38d1c805f1c4438a83c900020744002802f02d205fc0b38d011b2a0114067846d054601dc05a84bd058a363c16580cd263105ae2ba835a82cf00141dd816b1a0a0114067846d1b761b3c36387110e2612f426386b51b6a18e40b3416b81920eec0e8820f096205ac02280cf08da085e03b80b5264d05ae0e880c9096202643b9887f10120eec00282170b4a146c9158cfd02d6499c686421780ee001405a84bd058a0b2c918420f877607440028d17008a033c23681ef80ee02d46ed82c5059646720bfc58303a21c540df813d016a16842d285a70a3605fc6c18d950546347c05f809924561dcc6a8887f02d620249338d8a82ff07441dd80c902fe348c0cc820e82ff074410781991a6a12c491580991a361dcc3a7887f07aa1834404842c82d300040bf830f253610a4067804500b21c4438a83c90da61b1c1dd81ef0aea11f461e83610cf61a140b48c3f187648ec03841ef819207446fe93090af2026423e8773068621fc3d982af051a08d46d4417f8e221c541e481bf02fe365438f8d9082ff0eec0bf871f1a6206642ba8a8882ff37f469a857903322a2209ec0770e2a1c4c8fb82c4805f1c4438a83c900021b3c363871305f600bc1bf8059027a01cc06780b7097a131c35a86390702372c6c28dc50776059e34f923c827b1c4438a83c9037e0e046c28d25077606642c8857b151100be1c08458800304f4389800100ee0bcc164802f0466005436986c70e2202cc0ee869b0d2e0d84301860b03c207740028d051a2633f41cf828f01ca0d2410b413d8e261c54000807705e60b14164824505da00bc068801d057207440b380b7097e04f415a82f300ee0b1416580051a0a488c2a1831d234504f626484bf0d9e1b1c38887130d7205fa017c00105e601dc1648233058a0b2c15c81d1005e36cc6c683bb019246949908166805f1c44389800100ee0bcc16282c9046600ac00e82cb0d9e1b1c1d480b30d361a5c017813d0c8e1ae431a8539222904f60028d051a0249341dd9320805f027c388802b003a00540e886cf0d8e1c4c0f7802f0c8e1ae431a845b222a04f4038402f800a344c257802e87531c4c38a807705e60b14164824505da08cc00e82cb057207440b383a9099602dc067802e87531c4438a83c903a200bc06780b7097e170c2708db51b060ea46db44e183a213843b9887f0f661c44389828f0c061a54121c2b50d7100be0028d01249a4c5a000c185000202cc05886970d361b4c36387110e26090c0ee81e106c213e42a9802f008a182e323912b0d71154e0f081dd0c0636ac6e38d5701ca0d241cf8217052113e61c087150e260ba436986c706c200146838dab1b8e355c2bc834909f22bda121c001016602c434d8697048607ac1c08dab1b0a355c1dd80c906924b12121c7110e26191c12186b888b31c4438a83c904861162000c001030911b62d085a500b2154a0c2c3811b8500060c2860b0702036488c84bf03a2001436786c71a0e371c02c84af0af205dc000804500e2116c236863509de1a4a000c0051a0e05dc06c8d25017e02643b78771111e22443b287970002) (ReplayFast.packedGroup 6 0x7649474d55817e03247034d53846a098a6a8c1e50319353e37387229a9b03940e791e9251e0c1c39d921f08420a4a6a5c3bd0fee1fe43eb888521ed35262e4910a9a8f17b46a2d1090e05350e0ef8547045d35062e485ea9a7f1d4c4444d3d843e43ea69dc6710cb934e62e385cf180d204640887689a6f4b3c3b44d358ce217e2699d1c1026d34c61588ed29a5f1cec3ae4d2d80ce1d7493c92a29a570154016417981aa05e40384d29846e0b3415f4d27a48a0c22692c69f061934362608d0c9a473d4429c8f4a8273072492081389a3f1aec3904d1da2b21fe268dc2bb0cf642ca68cc3a72305345e04881c29a2b171c2f34d138e5a1c72688c67b0e45343e394884c9a1b0f9421c4d0b8bca1f1c42f4d098cd61ae2683c7b3065d3416441916e9a07193c2fc4d01881e146267fc6fb0a8933f639886b099f71cbc38e4cf986260e8c1a7438b87161c72665c40f0bfd33263f691590211199e33d866698770bc41d94b4d8e621c72598c3f10bc92bde08e851895a317642eb802c842b08542e1421fa33e0ef210ac21f042a02da567c11f0681294e18a838892971c04498c88510bd240e2e48668913f0bc496b489789621f02449c71b093113361ee8455086d109e21384cd00d522464488e4503b2393a448c1d503ae3aba447c1a300f9221e4438e6f01763c7a443c0c3017a385243fc675093d21f605180a10d2d21de0ea8349026921d605f878524f20202435c2ef051d18a604881be81e703cc25484b321b503ce87484a721b903c601480f101e6076c312c6250c521b6a434c5df0db50fa61f483e70db5219e0bd822e90cb12ec21c483383be20ca430c54900e1215e11a92d1234e0a3242ac75b09521f022dcc5b9045d21460b181228fff00c43ff484d8cda1c72425c1ed10951e86106807f24f21e82425c2f9224d1d263a4820c9093036c0c447ff8ffe019a422c3150705210e25d8436907f1ab4355871c907b1d6c1d4483987861c7241bc10b026e485c3bd48358f82478a3a1c20d10221e8a036c10b00da1d0a419c1b302de089a418c343060d20ae0ef83b290530d0c1d648218e8201aa1bfc5bf0e390b9e276837e85c70b9c38d82e2903313bc35c481785f20eca40ac1b70125204e1dc83ac90231dfc08543e38f6e0ef21f0c3e307c21b6a3b7c06723521dba405c2f9076920263ef87d4900b02fc01d82d3248d1ffe3ae927900fd0c2e02581b306151ff60e991e48eb31b943ac417f808e05fa3fdc1c924291fce257926083df07240f7475f83921d7a3f8c1c9249d1f8e002911a8f23221c3c847dd910e21523e9c88710611f4644388108f93221c3f1478f910e1e3a3e3c88710951cfe43f873e8f5721fc3d5477f90fe1dfa284c88f0a111f0644789308e6f223c39b47bb911e205a3dbc7fd0ff51ed63fe87f08f671ff43ee47938ffa1e4a3d7c84510851eb642288328f53211440a47a590ea21823cdc87510ad1e5e43a88128f2b21d44264773912e1dca3c4c89710a11e1e3f9886a8f071fcc4144781907e21a23bec83f0f591dc643387708ef3219c41e477790ce1e923a5c8910e951cee448873a8eeb22443d446c590fa1b123b9c8770d89160641a85808ee320e42c0474b906e1602284c82b0a1100363a5800c8e871d0c006473f8e7e003239dc73b00191cde39b800c88eb030c23a476f81ca48123b6d2c323fd1dae03b914c85af01dc16b42c180ee0b023b3c0d922410b2603b82c8858701dc16142c580ee0b12163c077058d10e602f84388287016c0a1414980b605220a5c05b029501c602c8070812701cc049414780b6051a0a2c05b0289063603a818c832301d40c8443b80be10ea21ec05f087910de02f84368e73001439c476582c64bc23a7c3e5225d1d1e02491228e8b0174877465b800a344a315c0051a21188e0028d0e8c3f0014686460b800a342a2cfc0051a0d16460028d048aa700146814543800a340227cc00519f913960028cfa89c3001467c44a3800a33fa241c0051a1111f624a871c887f032406f8155032e00cc21f44778ce21c7223ad2eb00cd057e0ee805b02be476a236c03308b3031421fd28b0eba22443be810a885321d43e343a9818a4a2a1bfc72f0d710d6e1e3871d0ce20dc4143430b81a201cc0498227061619d418ec38d05c90c3e39991368617034403980930452089c33a82e10b3d0bee1c882a38cea0b92119c733071a13ea10bc6750931083e0f085b70451076e02f843e83271f043cd41858fe620820bbc4ef0931036e4478794813302fc8d582cf2399000600091af000a02646878dd11abe0aac1578db31b420d2411a828d0f6e20fc3b680db03b6477c8ca8d2d032a02fc169803b00f9036e0008099000a343c1558db3055e368411a8dd1235e357c1a4828d0f5e223c3e4817d0172363406483bb060a0aec16592bd1b8502660be80b9235e01d438a86d30d8e1c4c107805905560ad415783610132076c8ef80d502ee46540c982ed034e004c95e834100e2359469480db077208844a581d5030a469425184af08ea16846db834915ed061605f8d3281b708bc2b1837c8133375c3888715079246bc36986c706c2083c0be80b906b611d423b821703aa036c058809f0466360c6c0834923424c343db883f0eee1d1c04c80bf25d203740c2423383aa46bc15192c901920eec04c91a50ede))) (q (ReplayFast.packedGroup 6 0x191c4718df58b8e1792454c8a90e0d37ce1a4923491931c74055809d00b2006c007838b078a0e341c78093031a23244668e231c02066471048cd919a381c0ce8e54919b068c0cb8e049193239c46688c90e0e103c44188e1220e08ee12f85ec801b08ec1ec803f001a4bbc2164df1815e02ac2d14811902201fa6d3c70f1b4d377e6ef892a929b250c26b894c9b6b1d440844da78a96369a6d8c0591c6d369e6d88db51b4e37c4097855d06de24926f8cdb51be1369e6da80ab06f202746d8814d045e369c05780ab00b6168c7e544278016000c2134df18aba254a6f7c5a31ce5369e2ae8da69b6b02ac6da80af0b46376a6f6c05b00b239426f5d00902a641926f4c0591ce9266e336899a9bcf19ac2fc4de588923fda6f1c66d1b9d378602f8de1088e11247c64de180be016471784431c59377e26b89349bbb04ac09391ec9bb7017c02c90e51baf111c76b4dd18ce61c726e7c8bb09ae23126e6c84f1a29372e98183089b8f0e641b04db78dce19fc8a34db5815e02ac6da8db69b8339340a78e329b6f36dc0a680ab013a36f46db855d1b8e1c3438780590cb637047688dc99b861c726e3c70f029a01646e28ed71b8337040a9906c9b8b02ac04e822f071e08a26e1c0af013a19b427f4dc180b640426dfc15102a63daa6ddc05b00b2393c6dd8e729b7b0de41174dbb829e38d26dcd0e50c1a43b26dbc70f1b6315846d84db58a96168a6d7cdaf0e3936ce3db88a09b63017402c837506f20dbc45588b1115a0c4c1d186eb0e4a22643eb8dad065d36be007801d0ce219d41434d17872a345a6d6c257056d36ae02d8da982a605547a94da792ae22cc104893a9b4b054c0aa8f4e8fcb1eb43f24da1917e22cc20f88b49b3f017c02e8d998baa18d247ac0af013a23d26cbd225051d36560e781d122cd209e8b283bc90431b5436c8254903708d414740cf89be20844134045808a033c0384801894a11e41fb8801103536462648438903f028c050869a8f031cfc3df82be8d1b02fc947447b88f61a343c0881e8277073c072813a9b1f075c3de4d8981a206a40494d858a221ade1f686da8d671acc38b86b68f0f198411e91ad051e48643dc83010f0e1a326c1c209043f087c3834d8182fa0e12112c22509ea170a6bfc8831af7441c2f24d758a161bec36d4d0b8b92179231fc5d50c7d341e33d85c91a16198a4c6c323022a0d0249cc113038524ce33c85cf0cc510361ca867501220ba21fdc3fb081a00b2494c3a3077921c63e38870923b17242f3884f9a0e213a47cc07300ee19cc14082ea8c7f18fc2fc48f58d4e13fa477d0ff0e4523b612f92d491d319dc39148cb84f617ea454c8830aeb1f5c084414b86f223a40a58d7f11de23d42ba88610af623e22bac37111da0ddc45483190aea232a485c66d1b1123962f388cf8f2a1f6a461c38d117301cc03b8d7a915f0c4c0838330914b01cc03a81c090c30e3c03980751b0515d608392a70661052e1bc88e91b0a052c2ba838f1ace0884430892d0af624a2430c371071e359c1e0886100e601dc45288b9115e0b4c77f83491e4d22be15688ae917301cc03b82d31e5d22be1698f30914b0dc41c78d670782218403b88a51b020ab483d48a585960044011838f06b6359a430c2bb059a24cc6bb891c8aeb0dc41bb82cb1b0a052c008802310c20f041e28575114a22bc166835b127122be0108011024601cc0c1838111720b3c77348a5878a0f04010801102460b2c03980770046229448588af020e3b94169835b1ee122960108011024601cc03b8075114a060c45c8ee505a6230a45cc8b9020e244a461c98d1f0a3dc41a482a51eed22967888fb520560d241699025054a40822bac07300ee01d446988cf063215d46c783891e221fb4169915925a915d603c807711b60e9c47282bb0aea42ba430c02106ee00441b8812306f223a40a588c311a622946ba88611b1f0aec4724d77a54e4b52430c8cf10c22366953810890c3229405480a5013601e4008807711b635dc7e0812f02a223644308e669aef053c0aa8feb1c8615e40388fed0a92155c2ce4d7580ee01d447282bb1f6a3d5c0a79018918700841bb801106e2048c0a5807300ea35dc15d8d751b1e0b3c77b8f0d029e230a6bac37706e2008400881231aee0aec6ba4d8f80e601d41678ede9b1b0e9c1d84d8b91061f5c96a4d8980f201cc279849c9b0f17242f34d7780ee35dc6c38199033a3d826c3cd7700e601dc77281971e31361605380a500f20edc0004d759aea23926c1c221037d360683b8fcf069241c24c6c98d1b020f047a34d819e7a3b740cc8f3e931b3d141c08f3c92471bc443d48e9924626344748183130126361c78d67044226342bd89809247248c6c0890700e601dc03a8939133e0aec1698f10927301cc03b80751e1e0b3c810492386e2248c49c831904ae4b543ea8b51071235fc48382bb133d3606039807705c5185e30b86da9ae70e446b94d7f8cea0e346bec07300ee0ba26bdc66f05d135e63d287ee9aef01cc03b80751e2240640d18f569aeb060c4be4d7384e60baa6b6c6e51ad935c63f587e09adf456c44d4d6d869e35ae3828757111935a637283190736459a6b3c07300ea06fa0a5c021014a050c2a6814a9ac71e4444d4d618d761afc295425184a2094c36d4d5f846a1cda6aec4b124cd3566072880c9aaf) (q (ReplayFast.packedGroup 6 0x23ac6d380af013a017402d801b001e3f44842907309fe20fc19e8f558fe2048c1a188fa9e9b11e489c87b09e8f15fc4734ef58c8e13fa09cc475001a04e402e805f0c6619dc22088eb1b4e02bc04e805b0a2e05d47a384451dca427486b84ff1b863cbc77a905a9e8f369c02e805f0c6619dc47580af013a016c87190a7201213fc6e18f2f20ca3bd6062815303924b7c1d888c6827311d40068ef502713d166e18f2e8273110402f90e31b8602bc04e84ff00b6402402e90a711d6369c0ba85690a363cbc83280c302a622fc463917d0dc2220487f917b0e421a2c09c4ef588ea003422088eb1b4e02bc04e805d00b611147728ef5213a435c0ba856909fe370c28d8f2f20b6030c0a98eed118e183420e813907613cbe3e58dc516993bd628b84749ddb22fc08b857f11c53b9628b8ffe88eb11d472f8fac9b5736ac0e4921292031f5c19a463780be3e7a319c6370d9218ca23ac00d0882369c02f84751f3623d47d08901018a3b94774c57b12fd3b9601a805f00b63d2c7cd870711161ebc2d88153039215fc968875b0eba225c93c8f9900fe1224775490180be3e1223ac00d088223ac222847b1f22103c23a888785623dd223ac03500b63d3c4758da710ce0ee4443847506e237e223ac70711161ebc2d88da5039215fc23a4887877203141658675071a0c1438e87cd078e1d047b48da500cd219e02e8f7f018a08d402d8f4f01561f2c7b48da503921fc496892df06861d6c7c5920110160a3c3068faa8f9702ac04e886688f702bc04e84ff11ea221c02e8f791f2e183425a869d015a00743e58f8f07aa11ec33082c91f0d1f2e02e8f79018a1a74056801d091220fc77487cb05863e1c167926d23224a8a443c69d090a124c41f89011dca3e9425a88869dcb12b4443c7cb110e3b8e0bd8dc48f9702ac04e82cb072a0e34116805b018a468c18487cb24f24a8c77081c91db92406055809d00ba016c00d8f431efa3b8c06284ad006224041658395071a07140c6822d039e072480b490180ba3e0c7be80ad003a0b0c7bb82cf0cc22402443c05b110e3d547b78fa51dea03140a981c9095a3cba443c05b00b212d477288871ece3d34776815303923cbe0188f2e9dcb183425a80ad00b600741ea847b0cc20b0c7a28ee51ec200c405d815303923cbe03387410d1923060dc8092801b003402f805b11823dc480348c1918200347a380af0156017c79785a31f393e161588f729e5f00344a68f2f02f60534055805f003603747b8906308da06540cb818d206920460d188109ee323046f84f139e2640740ce8f1c9e27068c0cb8f129eaf17246bf4f4782ea3cba79ec6c30d7a14aa797c8c1088226866d3856891832534224800d09ae017c02d88c1029a268479785171fee3cc60a990529e5f23ac6d380ab013a266e6e2822f078e11dc4cd4d23a17248ac81749a1918205344a68449001a135c47580ab013a017c02d8d231e4e371411783c71e5e054480489a11fed3cbe006894d1182016c6918f270156053404e822f078e371422484d711d6017c6f08f9f134326842f9871c9a4705540a98d229e4f017c02d8fc71e3305447b249a191d6369c055809d1b8a08bc1e3899b8e3a263e336899b1342263c2e48ddb9afe1c1a460c94d1bb615342248da7118e1c1c441910711813c462858d009e1f1b7c39048c18a16146420788bd0bca17244604ddb9b4e03fc0ba88c70e0e220c3eb857f1146047c08488aa82730d2409c494d801a016402f8e5f1d85247e02f805900b6392408f81b9035a1c7472d873101ca20c41be48e18cea0244250400d89ae23846d389a10886111c02d8059001a15340bd896f1e1e103c1bb837306da253448f89351bb60c4c6b683bb1c79376e47084d71b4e0db449a8377129a105c4d08707111a1edc44187d7088e017402c8ddb1cca0d241de4f0f815e02ac02c859d1d71376e0a684d7131e0ddc1b9836d129a247c49a8203062604c4198832f007e096c036400d9bb6135c4708443088e134426c8441001a373a786c3c1045d00366d389a10e0e222c3aa8f0d001a15a2786c05d00b601647208e4702b6103c0fc865d0562180c77b8e3e801b369c4d0870711161d544419107001a16bc0ae4eff8cba0ac43018e7f1def08d48d6400d8a16146c07f80dd0a32103c32e898f0bda1794301800c9bb7369c26b88e113421c1c44191070886111c47580ab013a01646ed8ded1d76145c71b840f131e3bdc6e7814f1bd208bc1e385e5119217244cd4ef7815e02ac773c54d0b4523864708ddb1cbf02bc05585a091c3111c26888e10d4a397a76fc39f22f5397e05780ad0156017402d8059003e00742d08e971c9e3b643068dff1cbe073c98d8ecb0f0e0b2475148e18886111c05780ab00b223842d08eb89d5f0efc1d94dff8156006c8814dfb815a02ac47f48e191d6238247fc3bf076923ee19e838f022e0df2475c0af015601642d0865a91c319b42218447099e369c0568059003a1c74470839507260b0c15886470ca21ad44758df90e0e220c8838dfb11fe37d447d4dfb85a60b3470681b70b5e399a6fcc9051242097c4c948eb80b2017473c867711d6220c44c8707132e183c39048eb80b200741ca80ad058639ec1c987d71bf24b544754df9859e38240db85af1cc537de3eb832e91c3369c2bf88e70e0e103c44188e1220e) (ReplayFast.packedGroup 6 0x34bc968447580be039c7ce85b308e9096602f8f591eca06ec12c8eea88eb04e40738637099e1104057809d09fe191c4c28da713161b84380888911021e5c416844b07e21464280850b22e6259a073c0e7088e11d47d48fad0b66397a23ac0e7088a04e422084750a760164272847a8a77111c055809d00ba016c7a78f7f0a7622ec0a98f69045e0f041b38f8b069224aa29dc88706ee219a23ac0e7088a111c02d854708ea16cc38785b71ed2030c6d2855b00ba3dfc02d8f4f116a231c299c41f0a4214a420d83d98e0222041eb83d888eb016c7d38f511f2616f47b58dbf08ea37fc7ad44758186124c778834b83321ffa12cc1991145039e07382590a8e369a12cc13900b238d4073854d0a3614cc29d854700b20174713805b1c3e139405588bb13161e3c7198db1094e11d40668ee70f7a38e491691c70696183c20c870111161d540ae82b11c4a096411a8943051a0eec1a1880b1c5509661dc836706e20c14495891504b209746ee434b8696261223ac05b00b2387c055809d03aa07247158f0d1c450d2e02c805d1c4e016c70f84e51dce0d2c71c83110c2d039e02c8e35088211d44d0805900ba389c02d8e1f0b6e388c0e485b31c6637846d884a70886032c38780e7083e148429483d900b21c3c02e8e27046a09041eb8e25108e22042fa85e90e02264a1ecc1c923590f5e120823f0ee5039e02c805d1c4e016c70f89711dce0ec41a4928f060e4a1400480e701d210b430786091be10d2e9479285085a00241ec83d7060e0d2c6f84ee78c1a4a3c942842d00120f641eb830706960d1c6f8c7010ee6220223ac55b00b237c471a4139815e02ac02c85a7001a04e46d388eb08ea38cc71a8ee70f1d37e602d80591c3e072402e8e2700be38bc47a8e39019212d43069295085a0024406478f888202bc04e8dc309fe016402e8e2700b6387c02f8e2f0ad2146c2858f2f0a32388c2428493039238c470084ad017a36c447a8e39252a357223ac5a711d6369c09c800d088202bc04e805f00ba016423a878f1d8213fc6e181750ad2146c7768df91e6e20fc7b88633117e08244a34f3780ba017c02c8e9100b63924056801b001e007419e812306fa0e540d783430586396c74e91cb027537e602c805f015e169c04e84411d8213fc0ba801b001e3cdc0918f67056220fc328844f1d020e543cb8df9111245f27b3c05f00b23b1279bc0af0b4e027422084ff00b2017c19e883f1d893bb600d800f0e620e2e38e838b071e048a23ac475027200340ba8d311e6e18347764d31888202bc04e80591ece13fc6988e849ecf11046d380591ece15a476d8ed31eeb23ac6d38dc31ee302bc056805d00b2006c007801d0d521c7419e8123072a23ec37d82b7050e367c34d4f6780b23d9c02c88f505623a2279bc05d00b23a641588e789ddb12d40ba8da7001a04e43c78475088202bc04e80591dda3cdc27f8f669ddb12d433b81751b4e003409c878f0882017c02e805b00b2394431981c90a2e15a47768ebb0a36081c1e692ac9e6f016479b8f6785623a1279bc8eb1b4e016c02c801b001e20fc19e8123037223ec1a182b1052238fc704921f03921a32420c707118d11d609c8da7001a11d43c7c5b110821e3c0ae88850e0e05d44634e1d82de3cba23ac4751c393ca62ea85fa9caf017402c85171d1d387602e825700b20ada23ac441015e027409c847509fe00344758da711ea05d441f833d00ba016400d800f02460e540d781b90ca2191c7948df900861c1c44187d71e6e107470e8e0b06be395a70ec05b00b218347298e1d03923d8606482d303893cde08489189e53047c1ca8df90f531c1c22886818f52222a23ac059001a397c76841f9a3d21ef48d6873b238e183c30480e701d20a343b98ddd11021c044634139801a110402e805b08ea04e428b81751ec21a042228f37018607e484c8ffb046a054c968875b24021fec20e828e83f300d44758da7015e027402e801b001e13fc47a883f067a048c0dc88fb035e0d0c0fc909f204e3ca425a835e83f308d4061805b0fe20a3442b9001238e07e425a87bc9e6f00d46d381750a2e23ac02e805b0036003c79b876f1b8623d441f8f2f067a41748208fc5024612d411a80c511f606bc1a18d4d20351dbe0ba80ab013a1dba79bc175015e02ac04e84ff0edf415c3e5822903660ee40ca88051e6d1a066d381750ad2146c05780ab013a017c340876f09fe41843e5822910eb06cc1dc8195100a3ce23b7c17511d6017c3b790610cda3cba3b7c0351b4e05d42b4851b11d6017c02d801b001e370c41f8f2f067a3f1c09181b911f606bc78e8343203a0b4c43a813a8d0300d44758da7015a017c02e805b0036003c00e80c30d023d9c41f833d024606540dc88fb072a06bc1a182c31ede3f7c81481530edd3dbe02f805b0fe23c0c04c8fe89ecf030c02f805b200a054c46392d10e0e1d6c32886471102485c45e88bf0ebe171c37080e701d21dca340c0c31b4e02bc04e805f00ba016c27f90a3200a08d40a988c725a22314383875b111248043a987fb051e1a043504f6188ea110409c800d1ec211141588f559b4e05d447580af013a017c02e805b0036003c7e9908720ea13fc6e1883f1e5e0cf47aa903c9ec311d422081750a2e04e400688eb015e02747b390851ec213fc6e18f2f20753d9e15881389ec3)))) (q (q (ReplayFast.packedGroup 6 0x149471ac0c50f8220343ad91d69c5702bc056801f2636474c0004deb8036003c1c88395024536fe306881a9ac3233c2f64d31818a017c02e90751e5600d4696c2d31a5926860ea92de93270714453812d11e506d60e48349239105be0b7801b001e0cf40da812291d7063472d48c18cde1c7231bc23505a618da3ffc09d001e230231bc1c5010210743b4921f051d0e2e1d68ea8848302b402c801d05960b0c09c8e09059a383209cc2cf05a639ea073c96f127a0bfc47940038272039c02c8241000616cc2de85bb1ce63b5c02d80591c9e07240ba865b0036003c06487ff0a2e3ae431b838a90171aac77647ff8e1e05d402c805d1d2e196c056801b001e007428b8eb90c6e1c7419e812306fa06541ca81b906863864161803d01323a8a31bc05900be3b0c056801d090e19d424a8ecb058638642568ea3007a11d616781c480070904073805908ea000c76884430a2e3ae2001c0e70272090423a84410b6e16d431b84430ab6395c25387ff0006202c28b88ea923f46ec2cf48eb80b6016400d800f0c163aec7238e6b0e3a1c3c0e480cb067a048c47d928f06861f3a405c4a700b6016428b8ebb1c8e39ac38781c90196202a3ffc05b00b21ffc28b8ebb1c8e39ac0e480cb0e1e21d62538059101719c43368efe8fff02b402c801d101605ac164870f0ffe167a405c80b0e3a1c3c3ff8867815a016400d800f003a0cf40918517072a0b0c74d480b80b2145c75d47ff847a129c05780ab00b6016400f801b019a1a9427c931b0c46440c94c83d503f11a96352823d00b6016400d800f0246145c38e8e47035e23ec72c87bd8686353231bc1390b6a039c12080ad00ba016400d800f003a18ac74a8ed302ea1c3c28b8eb70c6e1c7419e8123032a0e5447d81b905860d0c70b8ea1007a026231bc4750482016407381391da6145c75b83cd0a8e016c72685b71ce20724387817500ba3a54056801d0cea0b0c1588ea11d0a08f416680c9008607e420d88f288eb090402c805f02723b0c05780ab0a8e16921ecc3b31d51090609c805f00ba016c1208449088a151c2ad855907b2438485190050b6e418406181530392231c45a86e30e02220487f92df0e490f6602f805b0b6616f4803906302a6231c45a86e30e022204416852b0a0622da120c1390ab6039c09c84750b6616dc2da8637048200142a385590a2e22d446386e307b21c7419e917911550f6646386e30186017c02e805b0f7a432c7fd9099083e106c1ec47bd8dc6111c38088831102441c4168d610bca19c445e463780be145c299d053088e415a23ac4750a66111c28b853ba1aa16f482c453380be14ca23ac05f08ea14ce28b90cc88eb030c120805d00b6151c2ad85590a2e22d44638ffd0a66426a1ecc52107b1090628b805f00b6090422390cd1fee16dc7984241848243547fd85b702a6415a120c5b30b7a3ff40a990588273039c09c8da711d6262c120853b130a1b843808883220e11d422384450882016c28b817511761ef415886371ff642140a9876e8c6f02bc04e801b001e13fc41f8651067a260c48a81230b8e18dc2f447bd82ea145c057809d00b6435c77284ff1b86054c3c7cf2f20b511d609c82410a76261420f896701ce1104057809d00ba01643c785171d323aec0ba860d088611d476d478f8272369c4c5853b130a1b84380888b0eaa220c3eb824111d6039c22080af013a017402c8175117605640ae878f08861ef474a84ff107e0cf408489148f7b110c20e84191b4e18346988043046a072406481f88f1f369c4c589850dc21c0444090ff1cae183439046a5867a1c72307c0af013a3bd229dcda70882039c0ba856900be016c37b85151cbe151223aced31eea13fa120c53b01ce11d409c817511d6017c02d88bb0482260c307866b0ca23cbc6f5460f91761104057809d09fe1a94057809d088213fc45d80ab00be016c2248ff702a619c482984a1036608a2120c8bb00ca369c4c58441015e02ac04e805f00ba016c30784ff13121c1c44191070d4a112426990971fee17940a985c70482414c8d6822f03aa0f0485c46a58156027402f805b200a438c0a982b120c23d541148875045d183e45d88eb0882017c02d860f2012433c0a9844920ca3d14871460f9b4e262c4758647130a1b84380888121fe19b4776860f128518de12f8617872a23da307c39f0e4914ee07384750272369c475844100be016c02c8e4902ea22ec2b4851b1d8a14ec307866d1e5e3bb47368f3712860724102883f0e3a07fc76084a10d4a237476384ab123d183e02f80591d8a0174748805b1c92262c22080af013a13fc4c4865d1d82136c269860305621c1c740888b046a46b43aa81c902b914ee02f80591316110476280af013a194427f89891d821c1c44486710f360ac432085ff130a171434f86e10c2111d628b80e78c1e039c02f80591c5e11d47cd8f9f1bc2016c7a584e5027202ac04e853b1176054c7b282b1045237141178f73032a0ee41e388050e3a125c775453b8272039c02f80591c5e11d47cd8f9f0e1e183c4c58449018e378402e8f7b029a153420789670a76260a307c0e700be016471784751f3611240638de10ab6016402f8e2f00b63d2c7ce85b71eca054c7cf870f00ba3dec4638547081e22d445e853b8dc61c044418881220e20b46b0852b0bd214142838035046a) (q (ReplayFast.packedGroup 6 0x17c02d801b001e05d4079900921c6075c6e1868d0b4e4194061815300ce1d743b087750eee08340ca81230a8e0cac19f8365116a4224456813104ce0fcc39d40f38e1e05d430780370892018c0018441056203cc3b786ab090e19c424a865d0c06017c02d80c5051e1ec490091c724f21d6c03387fb1fa61cf478147fb9b1e054c257905e8edf1c5c2c1805f00b6401483085c303ae054c2b488bb0a36162c71a40f38c1e1124031844100be1a34843860f0892016c031805f08821a3480280370006160c062866d1a76180c14787b1238e49e46c784af01e6123c39e8f388d1b16f46e1460f80c6001401880030882027402f805d00b63e347fb909702ea075c30790cb018e12a4867870f0d1a1dbc829816f0b7e1c743fd880b0cda46f4146828f0692180c85c865d078219cc6a180e69017017c02e880b212d1fee001803100c6017c30790cb219e12a4063805b1fee075c02e90970ff604bc8de828d101708d415890828ff700c4031805f00b63fdc001851f0a4e3e34307868d21961dbc82980050b7e05bc38e90cf0e1e12a40eb817500ba425c463870111020f5c336805f219e031c02e9097088246b4338878f8c0619723b7c05f219e1c3c8658f8d02ea016c7fb858303e2054c46385c30e661cbc45888c50d3e0eec1d8468d80be432c867870f0952031c0ba805b1fee11042b4851b0d1a14cc2d6815311751a3602f805d212e016c7fb80ab013a08bc11483c1034e348a307c05f0062018c7c68175000a000c2c184410c1e148c02f90ce8c1f00c4031805f00b63fdc2de905302a6133c7c68175219e112c387851d8f2e231c23dc8890e0d018e28e8065088e111400184b30062017402d80631ff6426486b81d70a4a1c3c158868c80c711ec28e84450062016c2de80631e92054c7b1406388f616ec2de84f30b4e14740328063029a111400280310006006c007860f0a4a1dbc38e833d1bd6151c3fd812311e60e3c17f893c8edf1114018847b0b7a14740a9905b0e1e017482080030a4a075c25984871b564152307c4b300ba016c7ee8fff1f8a073430784951e020ac431b8fd08c1f016c00d800f0e3a0cf46f581230ffe06bc780835f1f6d11ee28e814d088e111400280310006160c220805b08f6183c0a98ffb0a463ffa307c0ab013a183c3b79057210a05bc11783c7067e36ba307c0af013a13fc6e1878f0a4702bc04e84ff0e1e148c2b4451d800611040188445088e395c28e452380be016c38785150a8a202c41f86fb067a0df223dc0051f2211ec7ca451d896602bc04e805d00b63fec7a48fdd1ffe1c3c0ba88c70c1e13fc38385bd11023f1406181cd1192180c2a388b50a4614741eb91ac9193151c6d0460f82ea016c02e8fdd09e61a9c800860d0c1e22fa346d085046a357420c91ac8063145c01844db80b601640e681d71c79096602e80591d2a032c73240318006096425984db0d1a23240eb8525006236c47d485bd1c623db2018c00304b2136c34688c90a4a0fc4387803108a21e5c44488878e0e151c4b840318e1e000c12c84db0d1a232429281d7096601740188887092612347008f7e910f3bbc2de8e311dc100c625988c903ae149444385bd056202ec018898f1c63054c71a498f80ba3d7c31b8f5c9193016c7a784930b7a3b7479f81cd00b6016470f80bb00623d4c02e8f430c6e0ac47a0468d89b60164272825908820fc4001805b0d1a149470f8f4f08f63d4a346c4db00b213940018259096611041f8805d00b61a34464870f08f63d3c7bf81d7131e3bbc2468e019f4636ae1ea8d5d818a38d4947814d00c64a140fc899b885a001c1458306931f0164272844107e211ec443c0bb006201747bf8637110d2326346805909ca12cc057809d00b63ea47a98491092613fc0eb8ef3006202ec71a8dab029a3cbc7b6468d80b212cc02d8e331c3e121424981d71c62380471b805900ba389c47a8e391aba4a1434644db881e136a2fac05900ba389c11a805b1c3e075c8d6869d015e02b402c86030cfe1a6471c44db84b2111c02c8e370e1e000c02d8e1f0a4a075c02e8e27096611042fa88c90d3a136c32e860305623bdc71248c980b238dc387805b1c3e075c27287fb0cda232471180cb0e9b1d3427148c983e205ec7978547116a25c40ae8793111a1c1a3fdc9890a8e25ba2fac25900b2111c71b870f09ca0fc400180ab013a169c2d684d7131e388c0bd822f078e232212cc3f1000602ac04e805f00b2187c12c85171f363e7c38785f50b4e16b426b8f6502f6266a2fac05f00b238bc7cf870f00b63d2c0eb84a9018e01747bd8441251e482c3a087ab243e1e0c2fa84e30d3a197430182b1051e08d47b945f58bc217d47b98035046a4b4413387fb051a05341958f6506860d241be83c11f11396e3fd8f7292ff0aec87849738cfe1842386c05f00b61b543648544869719fc1d18d4e84b3000c12c851700be16f47b2805900be38bc02d8f4b02a6030c0eb85a70156124c775803106963d648ca81950f410d2e0a9834a84b311042488003015e027427f85170e1a153412c89670b1e25ca12cc0030a2e12442498259099e0fc42c3897f0e0e1a04225470d80be016c7a580591c5e187c7978f6502a622dc2c388ba84b3017c02d8f4b00b238bc30f870d0ac21c746ff8dc504b2054c7b2434b81860d2a72bc4b303ae) (ReplayFast.packedGroup 6 0x22fc4cb82071dcd1a8e05780ad0d35183e02f805906ff39ac73884431cd906d602f80591d8a05be75d84431da5039e001858300b6018c02c803112d205d40558099013a08bc1e08891045206cc0ca83b90562039c259816f036909062218e94836b385c2218e1082df02fc12091a481cf017c02c8e13100a3a0204cc0630062000c05680ab00be016c02c801d06fe02640da861f1d6639b47248e2f02f616f40b781d71d82039c2548e13007a03040e282cb059e0f661618e9c836b1104055805b00b2219c0da8e2d1c8e39ac0ba81d70b7a05bc75b80e70ab23aec70880c110e906d602c805b036a16f471e85251c4605d473a870f09b616ec43384b308820c2c38e82b108ea09046aa860e8617016402d8e3d09b612cc2c1871b092a1c342438d550c0639bc94a87f2836b0f342218867096602bc05680ab00b225a44cd8e711da605d40eb852502de039c70b81b525de10b4301860d1daa1a8c34c41b5817e482a073d21b05be0c2a04cc37f00c600c400180ad00be016400e80e71d6638bc0ba8ec50e1e06d4709803d07b20cf46f5876f032a23ec161834301323a721ecc05f00b23acc0da8e13007a02f430f81cd03e2160c1ec85bb05a21c721ecc5c30e2e12820dac17500b2017c02d8e490c3e07c42c180ad015611d423e85c31d821ccc25480cb05623a0411a81b507b111f62dd847c88eb37ac3ff42d1815a017c02c801d0cea121c1618ebf1d3a12bc23a40e78006039c2c181f10e2e170c24a8d3b00c601641688e1a9a77151c001858303e200c403180e70e2e170c1bf81cd015a016400e82b10cea125416186a505a214947068e09059a23ca691c1f100b2355490545f5896607c42c180af015a0164977842d0c06183438686991db5039e00188670062018c1bf85f50e3a16ec4cd852501cd266e02d80591c8e110c72640e78a8e00c4031800310ce0dfc2fa871d0b7625a4397873301cd25a602c8de11c65039e49e8175116a07fc46b88e101cd219e2c180af0156017c02d8059003e006c36886c709f24c6c88185450a4a1f8c4b247499a7e1a82168c559017a00c4031837f0006073435284b300b20b447168ebb02ea0ac473f8235007646b420c81f885a302f4001803100c60dfc0e686a50a4a12cc02c83cd007a0b441588e3702ea482c0fc92ef13350b4601e8443017a17d425981cd015a016400e87491da605ac74385bb0e3a19d41618ea505a207123a4c1cd0bea1a9429283cd088602f425981cd03e2160c22080af015a016490592ef085a180c306870d05da148c1698e851d121a9c34c470d8e261c5c2e1883f1a751a9602d80591c8e380c01e80bd1ca20ac431b8e3e8beb02b402d8059003a17d47238e1f1ca205d419e876f0e1e0ac46f58195037223ec71f82c31c060d0c02180991c8517d629280ad00b200742fa86a5056238dc70d81751bd6151c16188f3059e3a92352c05905c21ffc1588e368beb149425981cd0e1a1a943a485f5067a06e43b745f5839a016471280c90bea468a3a4c0ad00b2007416587ff1c4a0b0c1668e288e1b1c6c02c8e371d0e18040ba833d1bd6151c291890f04be25a2352c70f0e2a1c6438d8059019209043078e2d1c2239fc0ba886700761a92307c0ab00b2006c1e68523072a0e443b7818d1c4a388411a80431a9a37746ac45238a8e23ca1bfc0630062000c02f805d00b601647488e411c4e3a3c25981d70a4a05d42218e951d3216f42dd8e6501e637ac15885470ffe090447940f380b201742c8871d0562125473c8e0b00863d82031c0030b06110402f805d00b60014031860f089203cc7bd8fdf2146429c0ba85230b7a16ec821815306fe1c7415884951a610dfe0ba805d00be37ac15887ff114e41d41698f2a81e7183c01b8063000603cc1bf870d0b7a16ec69181cd0e911dbe00d800f0ab6048a3a4c0c30b76169c002805f00b6006c007876f1f3e402438e8175067a048c0ca87488edf030c2dd8005015a02ac02f805b1a863d2c38e81531aba0efc3b78f889abb1fc496f8343075a3e226a1c70f000a02b400d800f003a05d438e833d1bd6048c3ff819511f60b0c1a18f6e9a470014056805f0036003c00e8f6520ca05d4387871d067a37ac09187ff032a23ec78e82c306860264825470d86fe03cc03180050062000c2c18441015e027402f84ff0e1a348c7cf8e1d20c9348e02f86ad1eca263e0ba85228d5b02bc04e84ff0d5a02ac0bd822f0452148c464d1110a311c361bf844101e6183c01b806300060734061805f00b61c347a58f9f02a623d47d084b724251c36057809d09fe00142c1805f00b605d4291900902a622ec386854b101722d43fdc585116d1c360ba88bb00be016c2b48eed0a2a22c42a282030df6228c08f837c86ff03cc307844900c6001401880030b06110405680ab00be016c7cd900521c605d40eb870f05620dfc2b485150e1a15142ff86f70df619747768f2f076a418485f876f86921fc21bfc0c500b6017c8028005015a02ac0b790610b86054c3f8873325be0d0c1da90be82df05bc1bf474982a61aae3a4806685b733ec79740f38c1e1124031800308821aac079823d046a1dbc056805f003a42dc84482db05851dbe056805f003a0ac433a82c320f11aae02f805b1e963e6c7cf84870d1a3e647b284af0562396a079c60f006e112403180030882))) (q (ReplayFast.packedGroup 6 0xc055805f003606540cb843f031a40ca21fc01b032a02ac0018031089206340cb81550186017c02d8f131f7240bc0e4848d20621294186d20f075106c61ec88dc835f02ac00d81b10319018e05680ab00be016c03181c903963fc475780630392016c02f81cd200e16cc02d805f00b2187c22080af013a13fc41f900880c700c40018441015e02740d784ff00c60c3402f80590c3e20fc0aa80331e760f5e09692e707510c36057809d088213fc6e1848900be016430f871d107e1aa487381550186017c86f88971079018e22080af013a06bc27f80310006018c34e8155018600cc05680ab00be016c033875b0eba1d8c90b9279245a04b478181ef1b3a0c341a188131e650b8669b812c80c702bc04e8441035e13fc018800302aa030c019805f015a016c007801d0926122403180670eb61d743b0876323361ddc916820b087e0b84049839305860a1c32883d71fee037408543d78066017c02e805b214e402486f90b701ba0f5a21fc69d0186017c02e8059056e1a9c21f90a1112e42a221fc0c3015a0274007801d06120b2c04981b105860ee40aa80c300be0eec184844f087e408a227c0ad0156017c1668857105242b20d7c031000605540618033035e4b3c3d141af8b4e00c40018155018602ac02f801b041a06540d783d3831a3c4a1c5c5bb0e3906be249848900c6017c02c861f08f9018e04e8195001e024c0cb8155018600cc055805f00ba016c00d82dd05c206348189023205a40bc8148fb9079e4b4406e83470eb900c602f80590006016c72480dd0062018c736814f039204dc91f87a307160f4c76080c90b4e016402f805b1c9207240a7861f041a06bc0d1847d1c250f4e2d3805900be016c72481c901ba053c09b923f0f4602ac00d80cb089e08321c5c05900be016c72480030062018c73681c901ba053c09b923f0f461e2c916878508820e2c76080cb07b208340ca81a307a6384a1ecc5ad00190f4e065805900be016c72481c901ba053c09b878b245a44d41e984d30b190e2e02c805f1cda02bc04e84ff0d3a0e2c1ec80390082384c2498eb287b349e402c805f025a0f4c70943d7879e0d1a1e9c09d001e024c16580c9061104b60d1812c871749e402c805f00b6392473680dd00ba3a4407f80ad003a065468b82db1c26124c2448eb31d7e01041e783d9068f08f439d42db807204b605e807e80c7017c02c805b1c92037430f844102f6018c3e58dc5078e04b46e48ec0825b1f2c02c805f00b639241e08ea903aa01747488349019a0c1c0bd8dc500b2017c30f84d109a6262433682da80c7016402f805b1c92037403182210b7a16dc7608ec300b2017c02d8e4903ae12a402e8e91015a02ac066830706860d241c5406382f6017402f80591d22016c72480ab013a006c107822704523b0c1e085bd1d523b0406684a9245623aa01ec10b0efe1e62018c05900be018c76080310006016c724861f007a0534097814f025a39b42df85b71d8612a41a3871d0cea12a4066805d00be016474880ad003a4a3c90f91ab07b10d1e02e805f00b23a4405680ab013a00741e28227036e0e5470982c3018249a474e403d80b2017c0318ec10062016c724868108ea16dc76181d70a4e147c2548559118e00f402c805f1d82000c02d8e4901ba017474880410e0222041eb80cd251e48d439f834707a61dca23ac6810062156402c805f1cda231c3718003007a069423a46818ab600c223ac0030082016402f80631d82032c02d8e49039200c42d380dd0e8506be02c805f00b639240e480dd00ba3a4405680ab08ea08343d1923f03de21dc1a181ae88eb02ac02f80590036113e0ca819711d50ed60d187a080c73d9c02c805f006216f40318e6c85a302f440840638006016402f805b1c92053c267870f089e1e5c4448707118e0db402c805f0b663b0c38785bb00b639240e4805d1d22187c49b83491d5203246fd847d0e3a384c01c82d08063000c02c805f0c3e1104057809d0062018c26784ff1ece1c3c2278797111220fc383836d00ba017c02c8e9100b6392405680ab126e0d240d7c8ff1d51039e20785f901331b5428c406380b2017c7608003006205ec73680630b5a017402f80591d22016c72480ad01560db41bb83b512560d24754406380be016428d80af0156168c761403d8e021a0422640318a36016402f805b1c921104055809d0ad2369c0188ec1007a36f4736403d829e16b445d40318a36017c02c85691b4e016c724861f015e027427f8dc31e5e39b40a787fb1175000e220805f00b2000c2c1803100c60264073803d0c3e38bc4c78f66807b110402c86ad1d7611043568867096602bc04e8dc309fe017402d80590036003c1e68e371ca205d42928e1d03ae39d474c876f0d521c7419e84750246386c0d7803d06be39823b7c05f00ba01643198edb0c1a261445f842d250a081c94746ad90ce370c2c1805b00b21c3c356898f1c3e388c2928df9029a1c362b486a38a161462073c03100c606d44b480990006160c220805f00b601640ba870f01ce15a426d85150c1e151437b86a30e1a3b1c76084b7019616b44c2867f0e991c36018806312d206d40ba870f0882000c2c1805f00b602642b485150a8a1bdc35180e70c1e146c26d805d00b212cc4cd870d088616b47478ebd0c1a2612386c05d00b23a5476a860d130a) (q (ReplayFast.packedGroup 6 0x16400e80f31cde3a4c75a81c9079a0104064824124f21cec1a382351d3e3a0c16182cb05b2223c70a40f3815a02ac07983bf0ba1134602e80590e7613442fa823d046e39e22fac05d00b23a2c11a8e7a89a302b400e82dd058506a60e480c9101903ce01884d105ae082c0bd814d0006110434080f31b86127a079c4d102f601642d985bb0aca03cc0e481d71ce503ce38e84ad08820164279868d01e639d41858e7281e712b402e8059035203cc74c41a987aa12b402c81a91a46386429285f48d1b016473581a91c211a0606e847d088202bc04e84ff0d1a072406486808d1b016441f8e748d031104057809d09fe12b40558059101a146c292859d107e3b5a268c0ad01564ac400042418f0a13448f4420b80620b5c0bd860f019207240a6800301ba1a0410583d90b5a0842105c24102f6183c06481c9029a0374055805900361a3443b923f0f46082c0ca8197031a3972346c05902f6183c0a68ead039203742d6868d04151a0602c82d7006205ec30780c90392053400180ab00361a0422183d90d4e08340ca8197031a3962353c1c901ba16b2340c17b0c1e0eec02c86811d591a3602c801b032a065c6a88e5c8d030ee405680ab0ba30db41d645ad8f461e7c91f87c109a3106c09b424180ba01641208e8e88eb149476b42d782f6053401880030882111426885ad05ae124c82d800509260374057809d018a0ea43ad9217020a41642d984ff11ea122441f905d20aa06bc44b81cf20350b5e2d68003006605ec0a6805d05ae412478b82b1017634b481b42d78b5a134401880030ba20314220848502f6053406e80af013a0ea43ad9217020a020423a8f230d3a16cc27f408187521d7493c803305ae020223ac03301ba0ea43ad8763245a0c2416b8f251e3e0ac41ea8d5f1e290b5e16580dd07521d6c90b88770eba49e4019801b003a11d403f82cf032a067434082b120a20b5c8264681a072354480a45d18b5a00c42228003006605ec0a680dd20b63c6c23a82b1207516b60188003029a12aa268c031000605ec0a684a50957072406180dd07521d6c3a092170ebe106c94744a5888a111c01980dd00be0174299904520d6129479082b108ea40fa252c4a5056240fa252c05d208a00cc11a848d20d20f5469783a888eb08d405d92d10eb648046af8419051d112e2d881050afe356a107c5470ab622d20d4c039039204b405e925a826b149445a410583ae149409b40638ade0622018c44108ea000c01880630066017c02c861f00b611b4268870f056204140a88065200a3f4c09a8ff1041e06a4781420f80b6017c02e81511fbe05ec019809d05a60e040ca8107041e354c80387ab0952355a1c0c2d3046a201403e83b90ed21eac90f8d53051a0cac1a1837c8353016c02f844100b2187c236900502f606a416fc0ab013a003c11382290126125c18741a980b6017c02c861f015a00740d48fb903a20e047f4848d0586400c16582df094a46941dc843e826b016c02f805d1fbe016430f82b11fa608d40bd80ab013a0f0434082270686065414687b124f201f47818497087d01f6169807c820b00c400180630882017c02c861f08ea11b4268870f02f6112c082844100be016430f846d09a20ac4019805d00b63f7c06e805b00be01747ef80c700ce1d6c90b8135212207543e084a51a621234850413580b6017c02e8fdf07821a043e583430b6e04d40eb90a4820b031c46381f10066017c02d83a90eb61d743b1921724021dd491682b10b5a0d0c3728701111222343cd87b70d021a3411a828f020a3fc406e8d5f0ba218441de8d24820b480411a828f00be016c1a484ab0c2217442e38d5f04ca099c06f82d3020a3ee478181a9114512ae69284ab07421f02346c05f00b63f4c83e80dd10ed1a0605680ab07820eb22d6c05f00b622b442b828d06ce0d947e98007116222ac43b8d4a8897000c01880630882017c02c861f08ea11b4268870f02f6231c1f8805d2146112c062879711120ac438090870dca215a268c4d102a216b41e087cb0b6e054402f90e321ca031c1d481d710a916b6268805f00ba429c87190c1018e2682268c05f00b6402223ac0630062017c02c861f088211d4236845888eb018c00180ff08821c3c0bd870d00be018c23a80590c3e16fc26885278e3a0f1421f84a089a300c4001806308ea05ec26881510a4e0884451857d116d149e38d80630062000c23a870f02f613440a888c701ba00cc07f80ab013a089c0ca8707110220b408585190a8e1dec28086d9116a485c371852b03ae04d41a1837d05620d02268c05f00b63794802447580be016430f844108db02bc04e817b0d1a16f479784fe88b3433c22490e2887f02ac04e817b0f96089c2df83d3836e1c72031c00300be018c01880ab003610fc0ca83d3000600c4031805f087e065402d8fc701ba03fc793805d20860ea43ad921710ee413c3b1922d018a0274007809305960c141dc906500ba017c8218f2708b20ac481e4459815a02ac4148856887f017c02d8fc701ba03fc793846c80c7000c018803300be017402d815500c610fc22c81c903963f7c80283d9075240243ad875d0e1e48048cd810b000e03841468d6d1316156c46344598062000c0aa803300be016c23a900501ba116223ac0310006055406180330d560f662d383d8889f030c033443f80c6) (ReplayFast.packedGroup 6 0x4d2040c07b001a00c40018441010203cc082c0ff0d4503ce0828568810301ec006803100b20204463870f0aa205bc45a85b308e90206006807b0062000c07f844100be01742a388b51b42149429485190e021b2c36a88810c7243fc33b872080f7003400183f100f603cc3878081029e231c3d480f30e1e00340018081029e072406e84410066030c10881ab0ad1084604080c3000600cc079870f001a053c46383f101ba00c42208547041e368420b85290e02220c88380670c821d6c45e87370b9a17920d5c51b1a650206079870f001a000c018807b048206ac1f880810a3a1142040c003006201ec07982410356017401984a50926084410785b30a4a411c79180c5010108460018031001a01ec079824103561c3c108424183f203cc387807b08820034018800308da0ac4120803302a20964108c211228a210212cc1510066037402e85b7041e105c29290ab211a357c41e4241888207e4079846d0e1e01ec1f8800d006201642288797111209042db8ed10a4a221a120c46d0562016474280ab013a07146e287cb04521c741dc8195100a125c70b421181ba112c45d41ab80ba01640a88e651ce2124c70380391aaa084209cc05900ba39940fc838b0b6636ec0eb84b30a4a0c1c1a181aa81e701ec2208003027203cc0a881f90269082e98d849c83f301647158542835737ec1a48e68826b0164769846d1ce903ce006803101e615642a58105826a369a079c00d118e04e403d800301ba00c4220805f00b6144c07988bb0ad22104441888b0fd61ebc2d8858303ae04142bf857b0a8a1e1437d91fb115a0624960413980f60fc4006800301ba11040a781c90272169c0d585691082146c44481370f2e44d43b084510066113a0d5c1390b4e16ac6d341398006053c00688bb0ab2000c0a7800d1176231c079c00d0062110402f805d0a8e083c6d085250a5218cc33b80c1912a1c8203dc00300f60f64018814f048101ee01884a7088e1104006800301fe016403d80f3027237a4703870f0ad212347888e6f07aa0eec018844700b2017473280cd1bd21c3c253800d00060374220803f046a357c06081f910461a740eb894d09c504e63e58dc5038a0f04715805d00b21c7433684970ce2382c70d8e0f0e1e197406681d50692180c1d540f380f600c42238441001a000c02c80f31c5616fc2db81391c360b7c24b8221087d04e6253805d00b21c3c15881390cda125c2f9865d1c163864704860303ae08d406691ac82731c3c71584a70156027402e80590e3a0f14113843f072606ac7058e0906fa381401f8235019a1ef2079c44700b237a4079803f077503ce02c84471c0e123473783d5092e11046f4870f094e133c06e914b00b2150c06685a701821a7439784e30e3a209415884d08183016402e8e650cba180c15882d11cc501fe3d8828e80f700c42538447099e003400180dd015a007403d80390182082c03f8547027237a424e8675058603ca09cc5b7018201ec2538447099e02b402e8059003a127433a82c301e63a647668ea51bae0f541a381d723d103ce15880590272264a03fc0c1094e111c22080ab013a017402c800f003a096471587cb045237140e281950e3a19b46f182d70cea01fc1ad8769250a03cc387865d0ad2180c28d8367085a377c1ea812b1d2618dc74140f38182111c02e805901e50b5e060844700ba01642f985f701e73a640798e8684b301ec267849d0cda111c6f4805900ba39940608dcf042303cc1dd41c5878e1f2a079c2350e7a18dc3b4812b0f9d0036018800305ae03cc0e28211094e133c0bd800d04b2016402e817b1cca07240a680dd101a016402e80af0156146c2928e970ab6168a006c55b0019090606581c901ba16b40d2820c801b1534018800305ae03cc0e28211094e053406e824105b2003426c81d708a50b660bd82d70062016405780ab12ce14946f74241800600c416b80f3038a08441ec8967083e1494294803100060b5c07981c504220f646d3898b0196072425384cf07e2452c4c18ef71a8d08460bd814d00b2156c2a682111d92090473842d1846a21aa120c0dd095a02bc0558059035214942ce8ed0842305340bd855b0a9a084406e80af015601642498e151c0e12b40d485250b3a3862108c0dd00ba016401c821105a23992108c07b015e02ac02c82111cde12b46aa824103ae37ba120c211007201ec06e8059003648d4120834924f239a403f81951aa22332108c03901ba072405e821102590716079848d090a0b5c0bd80310006016416c8e711c0e129c6f480cd038a073c6ff8e54838b00e402c81c505a60eea16cc0f3091a121416b817b029a000c06e80310156016400d81c905b2385c06583d90b5a08340ca818d11990b660e4814d0006037401881a3017a0b6c108d279048103ce079820b803e02bc98d40f380620b5c105817b029a000c06e805d00b203cc16c84ad07aa08447478e6b1d4e07240648df28423037402e8059008208447328e751cd221dc3c2873b046a0eee1588e628423072402080dd015e02ac02e80590192174474683bb035216b428d852504223a5c2d3859c8ba303240e480dd00b24a3c91a873f069208d475882b11cf90b66220805d00b239bc7498eab039203241dd83491d9a16b410892350b4e12d447a8ece81e700c416b817b029a000c06e80ad00ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37b41588e3f0e3a201424b8e0280cf110402d805909f202bc04e807d088e019c02d805909f200347e48497038a1c72033c44100b6016427c80af013a019c03ec4ff08da20fc7e64067888e016c055809d1f92403c782817b05621f2c1148fd5077206544024003807201ec02d80050062000c07f844103e2019c019844702aa01f40e1808107ae3c12040c05b00b213e4057809d00be01746e184ff0e3a20fc3548f091fca404c31981a30c1a238a03ec441088a016c02c84f9015e027403e84ff092620fc7ff407d82aa030c223805b015e02ac006848d201612b41d4875b0f8207342d0900c80cf000c002805b00b201f470181a303e200e403d80ff088202bc04e81c30362393427f805900b613e4033407d80b2001402d803900f6000c03e8e4d07b202040d288dc81030164002805b00ba3904018807b007201f47268ded0e1e003427c83d91316032c25380af015a125c048871d11ee02044c4869f05fe394c4a183c30562391434c8e3f0396180c77b4081819607c434e874d09b6072c8c0407d80b2016c27c8441015e027427f8067907e394201cc07b000a00c40018441015e02ac02d80591dc600e41f884450082266c71e8e5111ea394c06484b500ce06bc2448e3b1c96037c0cb81c723d615e42d08e4e80cf016402d8e3d0102380a01cc07b1dc6016c02c80050062000c0338e3d1c8e01f47268493090a380c7258039095a02066ff835f1c7501f602c800500b6017472080310006129c6f683d901960ac471f803f046a01f470181af026a38ec1ca819711b901f61ec800303460b4c30b81b080cf3b8c02d80ff0066111c033900f05623f547e48da501864b443ad875d24f2480402d805d1fc208d4147841900fa3c140d78fbb01be357a03ec1a300f9019e019805b00b213e422080af013a13fc236869d0102124c0338fcd1df20ac405d8fbd05a6349c39e40678882016c24980330186055403382e11e11019e24982b111ea02540aa80c30066017402d80670eb61d749009279025a3bf46df8f0a812b0554019805b07ae3bea040c05b00b213e423680ad00ba3f147ee8fff02aa23d480083a90c1a1d6c900926d10363f9c1608fd080f70014018800300f602042228095006616cc2dd85bd0b4e016c02c84f90e3a11f42488fc51ffa3c040618155039a0ed204ac445006616cc2de80ad0156017402d80bd012a03cc0aa81cb039a40447f98fe305620efc1d68fd70686215a079c09500b602b4055805d00363f147df8fcd1f96124c38782b103a6076477c8fbd1f663f0c1df83ad031a0d0c0ca8857029a0e0205ec445006616cc2de805b00ba02f47e28fbf1f9a3f2c24984b31df202ec8f487c124f21dd43ad806705623ef411a82d300fa041c13140bd888a16cc02d80c302aa02f409c80f31ff904e602d84931e0e03ce259830c817b055406180330b4e068c355408180f616cc2de805b00b2001427c8031000638f472784db01020e2c07980bd1c0503ce259805b00b2124c0d78e47091238ec1e68e4b01be065c2bc8479103a062205ec05b00b2001403d80310b7a16cc72784db096638f40018039017a068c728805900b647a493c807d056238fa040c5bd0b66016c02c8e4f09b638f402e8e4109221254352407b80b60164002803100060174006807b1c9a39042538ded0e1e156c06680f30a8e125c33a82b11c0638fc01c82d3046a2414453808111e503ce02d800500b201ec72684f9006237b438780030ab6033402e8e41094e02ac04e801b056238fc11a80f30e3a04e418783950722089c0c6837d1c7a38ec2a38343032e071c1d5841f11ad04e6002807b0062003402d805909f239346f6870f0006156c02e8e41056238fc11a80f30e3a00fc06684a7026a380c1698905114e02042914135813a016c02c800f035e024c71d848d036e037c7258e3d07aa071c8f640f3819a129c02c805b00ba39042df872f0b6a393c26d92bb00b2016c02e8e41015e02b434c92811ca5020620f84170dc646b414787010f622204445873b105a1d54071815b039a14b203dc44100620014006805b000603fc0198447201e1c3c03d8fc91b4a030c2ad88c7000a016c018844700ba3f84807800300660ea43ad82b124023f5411a8857051e1b9420c86090e021cdc44180e301c221e203dc70f00b601747f082b10b7e3f5411a80c500f619b42f9865d092e180c782828f23221cf203dc0c500b601747f0817b00b213e4055809d0e3a0f14113843f032a0e04782400d80b6266c22284471ff50016018805f00f602042228447000a003407985330b6e04e429d40f380620204001815109550036018808100f6000c0a8800d01fe1104079400581020014220846d001a000c0408151006201ec07f8441026a03ce35180f2826b000c04081510062111403d85b3095604d209cc003010205440188525041d04d672b9058820b110c7684081800600c4006807b010203fc06e814f020a151c0b781f9015e016400f81350c1e16dc0d58443094e3ae40eb852502720f5498d8eb4835716dc02c8ed11d6e075c2598525079a04e60da8441027219b4338867512de1974479860306024ab209cc5bf0a4d04d60b781f90882016426785bd0b6639cc2928965026a0c2c6ff8e550af239bc2448d55027104160b78441020a15a20b7c1f908820164387816f099e) (q (ReplayFast.packedGroup 6 0x20b487f85030b1e14b439281251b8d37be374812f032237b62c9852c907b19b4277883c89b30a9c26c889a9a8314641f8884f909e35026f5d0f91bd30ff428c4de584d609e40164de38df20a742ed842f0c69378633684a088f71e5423d48ef91de1c1a40ec6e5103923be8848d8690db23bc43647798b1a1de42cc4ddf87462fc26eec08d038536be12f8dae9baf05f40de4dcf9b8a46fc3934d1f9a3e19926e4c19122c61ada2f5c25f0bd5285e2c38589142d0f5e1eb8dc58b9219926e1c57b17411f1612f87c505a936fe12f891c9b7b15ec5b74d1d9a3a0cc23c6c7d70f1936c626283eb263536be1898dcc9b5708244e14da181f2051a6cec47322c1365e23983f10931363e2c484748b0b140c2c291529b0b19ec2d64d7f8dce31923ecc17b0fb135760e688669a7f268469f917c9a0719ac6814d5b8baa17f23b4c66b0ed1356633586009aaf19ec3504d558ca2354e13e86009aa31bac3914d4d8b9e1a1433240678dd6019a6a5c3130dca0d32459c0031165351627b849c9a8715ec5154d3b8b9e19e43324d378dca1b8c5ad48eb91d6146214dc6350c5e0a6c34b4d338b12161c5c64d3183be06f2696c09b014a08bc6b34d27837a0704068822e8d4b1a9424f4d258dc61b945f34d2387de00b268cc67b1e1d32f610e83c899171be414e85d50c8218c24b7c5010d8625ba644c31325a5268633f86a0933718d431884c9086d264e338851c8e931d248b7498f81fe45da4b9c58f0e4125be8b885188f8b11b43e24969a3fa11c24a6c0051695252e20f82c092771b9c33f8589228d243612f89018dbe2402482d29f066924068b7910b11061b046fb48ff8286151247dd0d521c21114768482591f615fc41248fb997a15f456148f995fe22bc4e548f78afe29fa34ac5870d2923d61d182a691e715fc58b44db820e07fc26d48eb822e15a2471c6f90bba1b6a466ccc70af6336a460c58f0b0e329245ec8b5198215f456348b58af615fc55e48a7811a10442504897912e29942be8b9a912f15ec2bf8a62912b2fec2bd8bf290eb2a242bd8a8a8f8f163c64e45eba2b21f1c19988750bd522461f88518911f03fc8af48878bb209b42fd463b8cd6175431d85f8910b1bdc36d4877852e177412a487587e203fc28c486f91ca0cd2435c4c50d65219e0648ef690af0e8c87d8637110216ac87f916c90ab080c494484180a2146241ec7310d7120ce33780fa9063351468548298f1646fc41148258af62ae2411c6850dce1c8240ec3131be120668ac90f4902b034404948138b121c82402c41f100a1c12408c78911012016444879b0c2120062e386e122151ffe18986ef0ee51fee2e7868508591fce33b86b48f9f194435c47bd84be35da3d5c4f30b851ea627986ae8f43080c0ff89d88f3f097c57a479784be1ade189832e87d70fac35b478b8b9e1a14331476f8cee18ba227c1f1089d1dae25b91a289b70e8c26d47698baa18ec2fd47638972131435a43e387c622823b0c27705c91d7e00189568e9b12e427f4741840607fc516473d8dee18e2356c38d05d91aae0c18a9c88a7114c38246a7822600b2352d31b09721282186c30d15191a6610189b88d2b1624649469383fe18da346c41115ed1a0600189608c7f000c49d4637874634f2311c00312b9185e20185190abe048a307c183017117de0138029059202d498d45f583ca0eca2f9c17d14a51746395871c8b5b1bac1d187228b4303fc0be81c08af30fb498d455189e61cbc35a453b8b9e1b846f8424f849e2112294c39f22de457442245278dc2252c4994523a2c61c8a28ec4050c7d13c633f83b089c7036427f44db8ea2457a26cc8850e0d13466c2931a8957194c1af44a590ba11f643786a088eb1b9c33f872088db456419a44678cf61a1464444598cf61a145dd44539202220a228cce10b0e3342227c72f0b85112e058822e887f294c12792d4885b107c30844278cf603020b7c16f1915106632085fa880f19ec1d843d989e2101c25043d78f4a227439143bb8cfe353a1dac67f01810eb63f590f087530e7c6904381800624321afc2770c010d6e36f910a86af47d4176430d84022802185c00311a90c06325863285c3194430042df8412269a16dc67b1b190b661d392c105af490c39142d38cfe3632168c6c30661033e06380ce85871bac68c42c18dce25ca133c3cf100103c626480f082ff035c0bf418d899e063201dc03b0e7909663368818849703444194191874645b200fc19100524654059931b03ca000200dc0ad003602ac881805b00b213e425180e500be187c00f80af2636188c25688670cb6169428d81cf0002474c9268831076d09061c888f884530ad435942118cb211c2107c4c70a7213320fcc25f05a9072e0688814838b1b5c31a41b5818a06c2034d1a900d106c62138d96835f132c0d5c1ed0b41068e37d86f908750636223845882df19fc33d8c8682731b6c1f081358bba00b2060c6df018104b61ee884281f71cc435a40f384961daa05ec0fb220502ee26185a0812b03d41ab4081872a01f639788c080f71a4c05a869480cf19fc391889b0f921f741a686c10c2500e611a828d04ce1dd43d84031809e024a006c04908ce01c2002c6e10b8e35fc381400380b6016400284f900621104055809d00f600e400180671c7a05ec23681c50f9608a400683b9032a) (ReplayFast.packedGroup 6 0xe6445d836712861c146b5888d22ee1edc199c14f07790b4611c8985006a017c02e83130006255c32586330cee0ccc1a482d08667017411c898500be000c4ab864b0c6619dc3af83b113150b4616889430b5a389c8a14239806a0ccc11c892a86671d7c4c5836d11760d9c1b28915013a02ac1178333006a017402c88dd1b5a241246ec151029e39d2199c33312561d7c4c586e30006255c32a898306ca237448a4d2f862a1dca46ec75f13161c0c44191070b8e17941f885e991020d163eb831512de1dca199c035047304bc11c88ba85a300d41bb8367117604bc49542398006157c4ab40358006255c2af875f131608e41688d9f130a23743068035068a0ec201acd9f130a237421082390c120b44145875f1176262c371870111161d5444187d7220e000c4ab88790a02141c77580c50006255c02d80351a5e00cc01b83330bd224544c1865504f63f6201ac0351abe364a775c05b00b2056472880ff08c61462065c0c70196056a6cfc2d10ebe262c001895700be01743258633131319dc6c64987894e033a168c75f13161b8c38088890ea6220c42e87d70006255c02f805d12560b444c2864b1dd618cc37c8e93131219dc6cf85c506ca260c4c389151ad6442c4188e090d4221e4198803f0ae2099a6b5c75f1316017402d831106c20e641d848dd8ebe262c3718701110220b4444879b0006255c02f805b201214bc23486590d7e40144c4869f0c210b4649588bb0ebe262c3718701110220b444187d70156027402f805b00b20d941b38915045e23747248fc70a5e055416848dd92561d7c4c5823906ce250c3068453873e0ec218bc64b0c6908e611c875f13161b8c1b68373125635ac48a423980b6017428d80af015608e42ce8fe28473016c02f805d1fbe12cc28d875f131622ec2b4844100b239043718239006605547df87cb07823f6c0ec80c51b3508e602e805b1176017c7ef80591c8202ac04e8f430a2e3f741e68037047224541b8811f128608bc46e81ff1f7d08e645d805b00b20174720875f131602ac04e8d6b12560d9c4a1822f1f7e114c8bb820504720c5c697cd2f00d535ae1898d6b06a11d7e2ae875e9deb0c648a04ef39b8a095c778c2b905c93bbe3378cfc9ddb1b6c28a83409dd7017c02e800312ae1914319867707620e647738d8d12553b9e02f805d00b61be474986d706c11476335851c85df08d4177818e9dc3053c7704eab8c8e3aaa43fc09110fd378e3258de2907b196441e4d558cd63552772c733238512ae33984aa999719c4665403b817e00ea125c3c104953a363398e8c9dc744fc0004d95838e3652770c1c91cc124e6881808912713b7602380709daf17e444383fa9dab0e4427d4ed187221c72767c0d925693b2e1ca84fa9d93095c2f64ec1862a3afe08391769a3b347472948cb8baa232a75ec58722d93ad605880b30d2d02b63358651015a0e4c13d85fb0dae2b3a751c66b0e5e3a4627986b8815b3a743358651110e3a8c2078e9f0c0217e412b86d50dae1b2428c81131d6e00b402d80ab015a0ecc75a8e909d6f01cc03c849e90cb343443284989d6b0a941b04eb38af631fa0ddc07500e6026c05281ba9d5f0c541cf87509d571a443594ea38ca219ac398914f23153a8637c829d13353a7e2eb92209d3b19ac2098d549d370a5412a4e118dbe384274cc38f0442070a74ac1ed07653a4e37c86349d230e0434080031aee2492719c4131c653a3e45281171a593a362ec826f0bf538be34882c88897028422548c1918238bc6604e8b89961a6a741c51107dd04461c981c3037e04447414523873e148c96a4231846213821c3c2b902fa0e1a744c4010a1a1462743c2cd10893a0e03a802c9cc701e4731486b8e321ac2274c4e910d53a061cf83849cff000473ec91f0aa539ee3198e170e9d39e615d838283c7078c0a24231a37208c4167859e9cd30914163414383c603d40a14e5b803606fc0e180751cb603bc8ec80530002398e1ef802c9cc3037409b4e5f85e20b2272ece3915dd247e8dc891e9cb700ac013910323c202cc72cd31b00011d463a8832e89cf027c2734e578fd621e42bb83849c231ba47084e5585f21a6a0c5c18b037a077407e4cf98dd633e2729c39f077939364328d910d65202635b880919f1390e15d8e249c7f1be471a86da9c630e7c7184e3b87ba38da07cc0f90db538e615d8bc09c6f0c84191802c9c670e4c2008e329c6b0c94193802c8fcf1f9c0004e33823e38b2718c3a717a938be2c48c9a9c5b26341a08321005938ae281858f22e538a6048849c99ff0e7c1c14a17942e288c2c78a188283050467f4e278f92226a6fdc6df1bf5389696a839f049d06ee11781ba9c47362c8b74e21873e0eea043c087037d387e33d91469c3b097c4374e1b87460ec270cd1071a15385e37b86309ac335841974e1597a228140978c309c270a746e348f1800623c2707c2b91c1d38463738cb29c1f11cc3344e0d969e097c5de4e0b87ba10ea704c5c90cc5371e3748dc69c0b163c7024e07880e0e641e44e058a064542701c3f100091dc63b8858c885b19e42164e0196aa097c5e1447da20e11f26ffc6e91bda1c826fdc6e90dd62fba6fccdb30e4537de1d183e30b59139e05185a4889f160c22740b789ea139c05b4df38dee1b6c09ac5db026905de336840302ed37c62868de89b8f))) (q (ReplayFast.packedGroup 6 0x19c4300492f89e61262179c07705e63b3a490c3a7179d246e17982c8923312ec21e49158d8614ba488cdb31251243e17c86969213009c09148dd871e06fa463c01f094521460768850870b0c641c248c586220e1245bc10915d922c60f5814891572b044db8209151d21c64ec858913a920ee54d85871531203e2ea863d0bf5078e69381dd037903d607a81e2802705240a3809f002601c20edc4c107ca076a405c80b0412080c4d7480b93f6080454344198baa106203fc34700fd0c76337831c901348fc39f85051cc11f2e341858b0e41058e0b187af81da051a062c0c51b9601aa02ac055050d1c2637086850e4118166b187248b3316640c491fb107516c633d847d1b0d168e35088710bc914863cd889c88c3076425242f78e621da432886b90d62180425f869b103e0bdc15b83770092118403844b58776203c68a425d84ba4b52252c0cd09524692212c5c90f2a1e9477985e688431cc41e44301894a198a103c0551cc507be375880883631bac6b7916c81972f642bd8bda818712b41ea842480d3367c3fb401d8dc645e2007c01d006a017c02e805b08421c2487e888121fe003c2c482a701820e6433b806912120d8436b86391232208c48d4069801e00d421087091a0622ac2c490fd110220b406586c322a5003e3848421015e02ac2d18035040e06c4007814d02ea05ec1b688dd00d1003e2108709003a081c0d8803521fa220487f86ff015e02ac2d185690b1211d406180c1126a0df433b800e836300d437f80af0156168c0f7836706da1f2c2b4800300be017402c8589018219dc0d889471b5a22fa0f7c00311ba249449780c10cee06c2061d0fd110220b487f88830fae1b8c02f805d00b6162415380c1073219dc345836106220c043068db91222401c295846903aa141c87080c7246a0544198406999fa000c02e805b00b2162406080c31fc6411c74b80691f01030e02f805b0c1a244483190071f3a01a606181ef006601a2103c4210e1200d487e888121fe0c4c47a820701950c0602f805d00b642947f186050a421dca103c3771291032e21080350e1216240608677068643f444090ff00061bfc05780ab0b46017c02d80590ad20df406581b1117e11d4462800f8cb2003a0d8c05f00ba0c02065d0fd11021624060888b0f5e1d543ef86e3025e0d447279007121e12d40d880cb040e16c2384c0350af62592210c42112e2369c4a18034884300d400189570842202c38480349017202c21080af0156168c01a88b1122a24dc1b388b69177016c6dd88bb1ed6054c7a848bb82a205547e548b7829a00d4055809d00b608bc4a78dbb04123dac0a88fca916300d46d3836f11b9202e01a880b12862452405c42101fe007401a805f00ba016c6d389210dd21c2449b81090faa43fc1538721073219dc1b086d70c72265c411899c8e13248418986f5825e0e9c2b3c6e91ade0a9a210c421127a00d46d3856712cd108601a88c71016369a177c57f006904a66d98e52803b04a400e88b10dea1c24057851b0156168c6d388b7006a017c1779063041224f446342ef803a1f2a094c01d11621bd438480af0a3602ac2d18da7116e00d404e805d0d0204a42af88c7045e0824823412991621bd46d386810abe007445886f50e1202bc28d80ab0b46369c45b8921006a027402d8059118e08bc1048e731f9605444c5812f02520df47b588990df2145c3eb899720b20cd4210803705dd1c2645886f51b4e22ea37ac8b1006a1c2445d86f51287000c4a148bb917625c2384c8b1006a146c3848914927b157c34048b7806a253c6d386f50b1224f2458c0350af622c401a8003130622dc2af8954916f161c45b49839162260c37f801d029a0df24c1c6fb130525de18c8d80916322c41b68003116225dc2af892492ef25dc36e8705110243fc0c84977916200744a4c55f0c7d22c601a801d015e02ac04e805f00ba016411788b1000625244bb86fb127a168c6d64949803a1bfc1be80ab0df222c400e809d045e00d40608003015e02ac28d85a300be017402c8dad128e1a144a44dad8182082482390631ce612d448781b491630074458897b873e46024bbc01d0dfb1bfc1be401d803a00d437e805f00ba030433b89770c6615ec001864b12a925de060857b12ee1a144bd4d9f8fd60b42488c05f00b23b0c3068ed885a30c541c2401d922200d437e82d10dba1b2c001801d062a45dc07f8d9388061462468c57f11a135ae2d486a09a07157c1c04911806a15ec4884cfd8cee0302487c60d01811bf616880350dfa248448785891b4d262e36e87250e420d2430689370df2265a4c2c44521ad260e01a85890b0e25924b3c00300391bf6168803500061bf44abcda71287157400ec58912a5003e02c805d056e003c00e8cfd1dde19ac14346fd85a20d9c49b8377118e0c4c4b88937025e00d400189610dba017c02e89150dfa192c31986770e42226c3e483a7069d24ae2048d02922b16244b848dd8b12249a168c2d10dea22ee2a4868085a31bdc00182d10a92256a168c6fb05a2000c36e8549124a0c4c45d898f0d4522ee2a4875f87e2000c207800512b10b462a4838084731cc442640358006255c01a854912cd00d601a8239122a0d94495812f06e622ea11cc239130a0b4449586f9006a1d7c4c586e300be017400189570c9618cc773836d0cee) (q (ReplayFast.packedGroup 6 0x3d861cb8bbf0ee21a7c3958bc10e66114c5bb4ba188863d525cac3970ee21cac5e0873316ee2efc5ca8419177219fc2294b95872e1dc43998b771ec22efa1afc4050caa0d7a3b8c55917821dc45bb855b13be151c5ca83671e0a2d923b8cba10ab6277c2ac8397177e2f0436f870511121d4c35083030d061b7c382888d0f6e169c2a38b95073e3d64729918103ee163c3b84f65854a266a7aec67f0dce21b25d0c4cf072e2efc2e18547172a2e841108f5d16ee3d8617f8aea974329ac2be8ba09ebb19d447091130e8e196c2c78ba08d5f0e6c1c281971a790e5e35787ab03e215645e0839716ee183e1cf821e872f183c1cb85471729183e35782210f550e5e35787ab0c1e3d7476b83c5072d183e3078a6a9ebb156c4ef866d14d63d645bb830f0c1f183c5d04f5983fe43f48cf8e5299fb143478a8de88f571cbc3d546af89e615645e0866d0b061cbc7ac8cfd0d5d3d6e207863a9eb3151c5ca85570ab22f048b78881105a2e1c2c18ba10a0645cc3238bb89eab171c30847618ce60e343b045e98dc200141f8917d0bd2220a6e6c25f1b993d4e7a98cf50d0a33da7a9c67b0cfe33ca7a8c5cf0d0a184a7a7c91b05c511f633d847d1a1521b643686a08b4719fc2d14f4b87e2103c6858acc9e9304bc1a84a4b8512450a03fc23d00fd23ce525855911e53d1e8b2834c9a070c6443c4193865a3a0406f88451d02064c69445e784be441c3eb8d030bcd3d161cf916f230222342d58f438f6e394a7a0c39f054d3cde3988786865309341944e9585f207b479b8e95071e3cfe8ec81c29a47047428b8d229d2b0be474a4f3b87621a0279cc1c904193cde46e83b28a7b14f44584f339e2a177c8ab801502453cc639486b09ac30c546b04f2f880a24d278bc6e12541130e2618f169c77017c71d43e987d210da316c67b1b8913ae31684a709d508b604d80a5045935e615d8d3a88ab19946bc838285032b4414084549e570e441408e2c8f1b041c0ab878d22bd38be71b8e590db505ce0b98e2e9daf19b467d4d538a16143475043fb9dae221c56883fb1aa53c9e35b91630b593c96398866f0d713c8e1c88e2c9e43104428c4f1f83fe087a78ec39503793c6e38381570eaa222a78bc3df26353c56014801702453c4e56c810717853c3634f90ea9e03100c2b44ebf9b2615a20f3c1e722052b3e20184a080af102c02b4a17962e15ec58a45a38b8e168a4bbc51907e220c241bc3131d7d1f6633c86a08dbb4b0c1d944558ce617fa01ecf010dee1bcc36e86cd007a0c641d387d908aa03fc08f9179171d115636e86cb0a321154231916f0762220433b87df230a18ca3ecc3a7106e45bc44187d70fd64b545c783930ad225dc3ec4837832a095c0988b8f074e0c642b491811ada45e40a681d7007e037441b413187262b3a01ecf01032a1bdc18c83a71e0a285c8b78d6d2302220c09981310b1e1f5c3f583731736007416892d5031200fc01e4a17874e285c8c04f0b8192468a784c93725820afc0c9c19303113c1e1f8847310fd3c161d38319025e35b2781c2bb126d3b261f88ec89e031be437b8be70d963c041f88f049e031be47808bfb0dba3c0a782c51901fe047c00e8b5e9e0720c45ff4f018df21b743658d0101fe047c8bc8b5e84ff09fc09083409dff3d1c01a4deb9bd600b277ec499093e3bee06980929c5319d471444198ce609dc20c4ef9895207643e04b4d871e2d32779c0c9251d3b3e1d38ece8f0f0e3c1e44233846613fa316c447018d189e313862d0db50a4e00b8070826f0fa421c40f98526474409d40f789621e1a005c0f701f10026004800b026e47441474d2b87c234aa0f5c1eb0289031e063806a9de30b341844cc999920b424cbc50b132d3b663378d9e902345f44088ed89dd70e7c6284921873e0e9c5e6453f873e248229ac53f0a6a1b6a773c39f074e2bc276ec3a717953b662e3861487cf0f9c28c4ecf873e279275dcb5f15f2097c5fd4e9782c20ef2717c0d71db937de0ff8df69aff04245c04d738dd235fa4bac2091a39237e22384431d75221628588849173097c72140118022008c45c8286919719c446548db8ce238ba088d0fb22ba43c2012c07300ee35ca00cc01900e60094008802312ea3a5c08888db0af6237a74bc9130af6242c48b48df9216237a4bac57f0afa242c4ba4e7580e601d446e4e2f881e3ada45cc395117137e61c9811f1149244648881909bdb1b3436b862e9a3b0c5468e42f78cd60bda6e5c40f0c0136ee1558634838b1b340e24db9805600a41944db3853a19bc32382b706da011417682e30e321ae435880d71c5e00540384099881e02646654d07894212741f884731a0d21d643a857f0afa30da6d6c219022e345a137c5d904de332a6d3c2771995367e1c8827305c936461cf8df91ca536061cf806980d2394a6b7c4731c11358e0eb91ac847f08d411f832e9a071b0419742598cb2096226fc4a709bd2b0625480ce935f278c12f8a3a933b1be41b049978a8a15246c8498b862a0aec1c447898f121f521d6c3ad0fed260e77890f092cf17244b3870292e30fc44b7496791062204418896587e20d124abc64112ab17544a7c671231517ee33985fa9293073c0e381d31f95251e38d81be92871ba46f687248e8703740e48742927b39641ef8000926f0e9c18c838280771ec493c803a926b) (ReplayFast.packedGroup 6 0x1b84382888111061f5c88392d5062a095c04c86e1000625642e38773166225ba3afc00312c2188c2b4850b0ebe1462473c003062e256c7c189610dc21c1444187d702120e0218bc95d062e1a041ba8f828aab0dd42aa4317928215244ae85a7001e15fc18b837511ce047c6c94d6384e604c24cac5830181257602e805f12ba18cc33b83b1073e18fa4aec64b12ba1bfc31f839f1e75257600186030c8e25744af864b132925c616690f08c470db43114683872a0b92311c0030abe188c1bd89608c47157c6b186830abe000c49286230ca2017402c8c89056d188e18986e50006017402c89590e0635dc44182570fae0adc323895b0c4620c44b8853a8d07157c3418d6386e60e02341c0030abe2494372863f12be3e2c4ac870311021f7c87f88890ea61bfc02e80590626240412b825b06060adc32e86031f1a1a840c8868319f2358c8a14f8d8dca18fc381888121fe1a7c2d64f8b8abe000c4af863f1f1609dc17f88f09f17000c2af892506e60e0418986e522ee3e2607f8098862f1b54365805f00ba0c5a7c3c395012219d417645d1872a19cc2e84f8582fa3cc24c2c54913090d261a48d3c92bb19ec4ae4f838ab2152c00745639c7a11147e345558ac615540074f818cde3b424a0c557006918fe31f80350af6250231fc5570c7d0bbe2ab82ee930b155c0074087843a021a2f6c8910bd906360c68ed3130a438a46fcf53219106360c688df1d89039e33880e68cfb19dc79344d38cfa134c3504d33a192430c33090b097374bb417249319a6624c45cd4f61950a060c60d4f55957a163c5584f4f986a163c6204f4ba1f214627a1c6d51ec1379609281c91292075c80f4d8b8e06220c42e82cd0cc934ee69d8c2489fb13f435a4d3b991e14a45c44943813e02cc27f49318b1e2e3a403cd8b0e011e068be89311a7512b686c90b50cc2434a061c4ad100e030a39fc6d90a1a143c6f2813087c70f8c1dd43a98d9a1b5c3184031893a00c424c42e1812219d4352419384ae4b520c3c39505c22b347c0839114de0c541c68a951d1a2ac438c871b0596061c12c84f30d721ad455186470cee2b4c37685c7083e3d5442991070fae1fac43c832f0a0a141c4b7825b04c21cfc1f8839f0f7e342c15f8844830f0e541708acd1f020e3454a839114de3a3455882cb15b20ea412d82610dd20e7c7a1810912860fc47a788991142441c3f587b71e96179472d88450326172c0c387809e9f1ba46888ad69e870e7c3ea87d721fe2d443fb87230e4a34444228e530d0607347a74943873e1ba4084896f0ab626ec55e858f0e4a250c450814f1e851e261f4863887530e541c68a95072229bc7468ab125aa1f5487f86e9073e0ea4392856f15790b862078395072229bc7468ab10e36106413b835f05c22b4c665809915462b6437685c501fe2b5c0848789085901a60be80689f030e5445e4f479e8e0ef27bfc57d17453df62be8b9c9ef715fc4ec4e8d9d1a151c1ca854b11793de61cd87e91e613dce1cd916a9d1b3dcc74688a8953315ec54c4f778afa32ea7baca9b0afa31b27b9c547072a0e4444b4e8d8a8e0e441ca8897071a0e542a38e8d10e93d3e06492909d1b15347468bbf072a3d3c746857b13613d3e2bf8e8d8a8e0e547468a230afa26ca746c547072a03fc083850b0a323a342078abe9d1b0e542a380ff020e142c28c83f10e0e220c8838d0b15851f3e13b8d590d623a343e784931e9d3dc65158f6f8afa26ea7b6c26904ea00b27b5c39f074e29c27b3c57f14e13c6e0838f1a9ec303f409a48118dc22042789cf1314893d4684a921921613cc61cd838483270e7c0c94f2d8406394a794d0ff1a9d3c6e0ff8d1c85c74bb417146998d32311c56181ff14613bde12b83a885c309dc1704e9f8ca23a7a0c9ce5b1ca6071c0c94197832e394a74fc2771ab1396e1cf82d09c0b1b5c36686d30db20944976891b0c6114ae281858f0a55379e1d382a69b870e9c8b64cbd821e04640164bc18dce3d425dfc2090c1d2ee632b8f308f9f19ac3e748138dd2204a2dcc38f197907860f085b880c7074c03144ad895a48da1afc67506bd09fe1c8827e846347e4118492f8cda24ba235c66f0d5905ce2358172921f1b1c367807b0c6a132489f890f00012ece33782ec97571b8c4024b958e2a396a471c6e91c090f6619288e2844b1ccc1124085810a0f621f3c3dd07cd04b63a7812d09392e1e08e811302691a6634c820104122a4234cc69914092dde337911296cb0e6c1fd46a78ce2103c74f8de70daa176428c868d0d4d12ae20784aa95d704bc78d4a6b8a1615123b8c12f0ee1277e122891a8eeb1bcc79482a51b311dc61d383190acd1b0614f82548107020c6e18baa8b9b0c4443c43fb8632248a041c0830ab22f021d5c65507f50e9607f8dd68107020c2c19181073e0e9c5bb836716c90e5e3a782168637175466540838ee21cac5e086df0e662ddc1cb8bbf1ec2155c5c38b951766277c8b78d3f11062224440888d05fe0c0c88387530fbe1edc3508683074a47a43ba80830636450c8d68ef70b9a442a18dc6c10636442c2f283f504c5020e3958bc122de22343db83a517722d9414e8aeb0e662ddc38c871723d20eac93c8f6703fe29ac041809105da0ac47964f678e321c4438b8f66874b1ccc5bb81f7074a0ef24efc55b13bd3d9e1c585bf2089)))) (q (q (ReplayFast.packedGroup 6 0xe0c1a7834d039e039411e8d8d230212dc5988b89184a34f40b087fd81921ff2598d181070a1b94688856f16fe24347844ac183e23c724b5d16f11061fac5ac896b121a22a416881f115e603fc0be8f1c918b2cc446283a715822a848b788830fd62e1c1c24ac18dca1c048c0840711061fac560838497672a845c3c18318e52cc646288d095a30aec31648c586e22312560c56f18e12a6628c8ec906152316462811f07262584372870111061fac1c2817d037a07c431b91810ade306a462cbe106e225848b788830fd62f1408f839312d607c417f81bd15e605f44628d62950b1ccc1108786931f48646a54987874e0c6436f8e1b21f618dc4418881058607343f587df096e24dc1a680c924a5261633d842492f715bc16146ab8d5631ba4b5cbe3043e2f124b0c39f074e2f124afcbe3178a2f645eb858f12f525762bf8a9892b715fc5c045e98b8e17a24acc2bb1b89254e28584ea928315fc63f49278a0615bc2964925950a15fc60e48f194e615fc5ed48e788e6235e15d890291ab03f4790802c91a329cc2be8bd88e7f1cfc63f4463866e09e41358205000603f423148bf80e20ada253c6d90dae37a479084a691771b6c6d88513093107760ee8148844f028c059822691670c546df48ada2062372451c57b1835224e00786b690970fc440ec96f1039209e12f8d608f270e6c104882707f51e36346842c83c723bc04140af872a02ba086cc851906307c5ee810d1705050e0a181e28f131b546a9475f8daa1b643c447478e8e01140e141df814a02c405981e503be085424a89468ebb0794698475b98ee15ec637473f8afe2a8a001c0031e951a9e0018f428d03000c39f463f80063db2311c003197918260018b868b6f000c353459d8006348a2aac0031e55153e0018f228503000c14042158006085209ac003026913ae0018df2894f000c7174463800634aa103c003040d10b60018dea8857000c71f43cd80062b42179c00305e50eae00183aa8703000c7314349800638da18bc0031c6502de00180b68617000c71642ef800638d209cc0030271086e001884a805b000c0164205800643e20fbc1ff020e36d20dac2b90819056e33b8e0881b70c64798839b1ada36541de80e50336062406d858082af19dc6b7410d87361b9418a91770eb234f407f817d05fe07c478e8b1881db0dbc57940e18cda443a067c473125d02ae26780aa809f013c0e540c78436345a057c67501220baa055c4731125027604881c0812f19dc035c66f1771017e37b856880bb02445d9400b81da0512003c00b0289000e00383790005016e2e7842c80b30f341fb401b862a3c5a007c2571f0d000e00180591309000e00786810a8e156c02c8007000622cc1c0895300360d9c492401ba1fa22043ef86e30006001c3998313106e04bc49188d500360e643c3405986e2001a007c00700061a041b38371124a003c1c086e50a160c4c4c78003000e0d9c49286e506ee22cc1b88381106e235428c8059081e3e1c4ac87bd11e10166003800306ce24941b88c89070100de4ae8340806b047c5984033888a418200dc00703e208843c688d4800f0c2c31f83170c46001c45f86e10e0a220c3f582ef003602ac019839306ca22b42ab811f1f0a349a019c9850035001e00d85570c7e00d410480ab0c460274117800705de00dc02d803300be016478c8e6c806700d431f8209006e188c00782ef00b600cc00380ab013a08bc05785250b3a22ea019c033000e0c2c31f83650692249a01bc549003500ce00382ef0c46000c31f80ab013a017c02e8059040a00d41178209208639940a88f5f0066411428b9041006e0f34275851b00b7047c00740338156188c04e822f00ba006c2349048800f18fc035830b012e1b84382888b0eaa017402d8059000e390402f8fdf0c46000c055809d1f7e055c11792590066169c4c38fe0812f017402d8059000e390402f8fdf0c46000c055809d012e07dc7df888b045e49643aa85a71fc2055c2538033019d025e31f806b81c2006a003c63f003603840da809702b6031c1778195000607dc441888b0fae1d540ab803300d61d6c3ae920123360a441478007046a1adc08641f7862e0c2c00d90fd0a9225aa0dac15b018e188c00180ab013a017c02d81f7040a08bc0da8fc6840b155c00d41f78c7e000c10281f70855056e063863f00360384185801b062e188c055809d00b601640ad8e3d0f2608bc446854f21fa25aa063c01b0c7e031c070c2091281031e18586e10e0a222c3aa8623000602ac04e805f00b6055c0ad8033018e3f1c11792590b6e169c2aa40c786161b84382888b0eaa055c0ad8609006603fc185870511020bbc0ca801b0c46000c055809d00b6155c4c2822f06563f3423484631f92146406385010eba1dcc8cd80e102190c2e00d830b0aae3ba401a4555a00a2b04803430b8aaa006a177c01b0a92006c2ab855d1dfe006c4c283650aae00d446882ef0c7e006c2ab80350c46235c451812f041235a2177c2ef0037188c001863f1166239c1b28375124a258400d86930615006e00188e706ea0c5c4ad862312be1d7c00d495f80060c5c4ad895f11cd1d7e08f85470ebd257e0018365124a18fc1ba896121f6220487f834b12bd2cc6098895d8db2146200dc39300363b5c2b448e7862e000c4ad83811f06239c07f800312c2) (q (ReplayFast.packedGroup 6 0xfea217c69f1c350fde09789151245098e3258dbb08e100ae01580859bf2364a015c3710abe155c1b2840300561c6c2a4870711021f7c441885d0fd6441c325832b10ea20947ca89a5112a361c12b898d006e048408a8135010a0c8414b825502d20adc22f8632810b0814042411591a615fc49640858086110409a8263005900ae3838883220e3e5432584030a921c1c44087df11061fac8838875104a269444a8d8704ae021401582970d4a47f415b40858e0e220c8838d8700863adc444875310ba110419580850242045428a883b026a098e1e5842f07de0fdc239880312061df415d82bd04c5021675b864b0a32000c03780850ede11c489f80308edf1b5436584cf08ae1dbc35049a59c663cc41cd8637033629341fd89a49f2b209468585049f27088474c80ef11b93e467138d109eef040c1a848138cf6204a2e9ca2d0afe26d2282c505157e15ec55a45058afe3dda1a8c7df025e0d4411a828f0f621cec2e985050ee53e3e33d8e1a96eb020c6c28b749f1b1c5c38c82e49b27047c3408d92850b047c01a82718a320a141384f8b99d6339c7c2c6851c353cbe13d8f2e9f0715f45fb4f61980215fc5404a9395022b5452b897f15253b46533857f174d3b3e2bd8d598afe2ad2562cac50afa32fa5cdc6cb0daa0a6a204c4091ab11f1e4908f6b1d9e38240ac815d03fe385234ac6950f8d116e33782731db22d6c976845b0c664aa43548ed096b72e6c15b4ae181062db4570897f16b525a63708f60881719b42778549080605dc25081db12d10fe620583f906913cde6bb8b708143028404f821d076e3cda4f6c1ff13d92bc6578825f17993e0620789349edb0e443378ed904e61d1417682b706e601127b0c6e30dca2faa5feca7d0afe2ff23e7c66f0f9d09c613882049ebf0a5c1024f4b8dfe0b0a7a1cc4f1e773024717c2cb1c5d3cae6758c09168e38cc6274f2389ce170a78ec0831e062bb278ccf811db23c5e96d80009dff011415b4bbf979a2fec5df89ee9dd32c2c15d8c4c9d93261c6214e918fd63a1e5858f031899215e5468857157d398e2bf8c429c8329ec2bf8bfa9c7f3ad41db4e3d89262e546da4e378faa1f7c8a14e2f874638bc8c04e358cee1ea2719c2bb022138be70d84b70c6e372e0e68f0a9b3303243bc468f8d1e10d4319499b8ce609dc6e543ff8bae0ffc69a43dd8baa36641ee899a9c5b15fc5d64df38afe28ba6f5c50f1afd0eae07381130755375e2ad88ea9b6b1ccc8874d7f84fa09b401648398bae176441d43bf877e20e2150c2a10d2d35be11385c29ad30e4c67d44cb8166132c8d985c2846308c40004d53873e2dc26a5c6f90d220a8431848ab915607fc1018a2e9a7b45bc44187eb073e3a1c7114d318afe299a695c57f15551f1e3e38cba9a4f1a3c21a862e9a47100c0014c6f808e1462435c71b10d520ee090883a8f531cbc33687a898db1cbc1c24c1b84361eaa5ecc47302ed2ece2bf8a869663310c2bf8a8c962b12ec1f44af78b1e3b7a504c6dd1cb125de36c82ef08162bda41dc11500591ff6546857d18710a7e14f8e928f7b044c00144d989b230b23a1c14f0e850436161896b05861d6c355810d0e620b0c5f183a7190a0dc45c58c8d150a1ef458f87970576093a3dec66f222602448fc475b98fe15ec63a46ab8d560b0e3ad87bd05861ff21c2c66d1d210b0e8b788830fd60b0c1d3838503060ddc5048f0518be151c2bf8b1485870b0c41d855b135a3c142a38a968ffb1d6c46847bd8eb604344b087bd0ffa25da58ac18318d925de8b79181110622343f587b7070a20ec0c18c1b1e5a31b23fec7bd12c245bc44187eb070a2ecc7b047bd94e62f1430781ff0406279c2ad8bda8eb71ff40868b3122de220487f80cb074e1d6c5ec8ebd12ee0e9c8b788830fd62dfc71187bd108a095c6378b1492ef0e9c8b7888121fe3af444186df18e217244bb8d0297b345bc36f888318f61724681897717b22e024bbc501023e25da598c7fd021a257c5984c6f85720c72598c221166246024afc39915091ff64b0895f18de1ff460e82c30b0e306a65ecdf90d011ff618c819521f6183c3fe8d6d110607c40a78bbf0fae1fac6bf8e810726047c6eb4c6f92be04342ad8bb313f23c142a38c1897b31f5c3f5879725aa24dc58b825705722ee633786828ffb0c6487d82c31c36183c6b68883096e1fac3fe8e8097670b0c30781f116612e1e1ca862892bf25845e2895f17b62efc26c89e70a9a2f5a4afc54712bd2cc62c187aa92d72a8c2be8c74918b0aec1eb47598ab628522b3c12f0acd04360868be30eb20ddc50a8319074e31d43f28c6b0a8e3aca3f2c12f0b1e06c23acc10d0d5731d4355857b0ab631fa355cc2717c628540e78c6b0a8e31fc10485871221073e1d388e30fca0fea086c10d118a073c35583a722de220c3f5838517660e9c8b788830fd60e143eb8319166215f40cf833116fd1aae5ac8a73115223c4083855b13cd073e5ee8b83074e1aac3ac410d832a2314086838f039e25ac1d38b3117121d64454890d02fa03fc04e8b1c96630e9c18c86e522de460444188810fd643fc3ef893725820d3c1a681d301ca08f4598496b96b22434480800f15e5073e1c78bdd17060e9c3ac88a902fa03fc0de82210eb504360ca88c512c204348b7888311021f5c3f590ff0fbe25ac3728319070a) (ReplayFast.packedGroup 6 0x308c6188c53189a385420f80050a6214bc1f885830a0207843d5921b0a311dbe4b487010ede220c3f58693147a272c51c897110011dbe44087df152226e45b28aac885f018422d89690e023d2c41f842f0d261dbc520442f91121e6c6188c53189a10bc62c483f95222b5417f8a5480c31bfc030837c903b29a423f8ac880c3018437f82810ad1202e41f849888032a9c4058636850319bc139839105da1cbc67d83af00023c6493240618dfe0df4030824184ee0a0420084130a2e0902140c391131a0a04090803680c31bfc030837c87f335dc1f885e3103901867a5845b0dfe25a438088890f360fe43a080610ad11d066048c05180e016c5f440619e961bfc32e89690e0222243cd8883220e01842f6cc0d18262fb4217c5c712950fe637f83f90ad10c362f68741061a310a1fccf4b08b60fe44b4870111121e6c2178927189626a6627805b1859249e7c78f3a885f2b2c51c869318990fe61398f4b08b61bfc32e89690e02220c883842f00c3342c1f88273072200dc09080610cea01c40b583f8898319e45d087d8885f0e444c681471e961bfc32e89690e0210bc6188c531c2a107c002900907e210f42608919042d10be1c8842f19e2290456a8cb5000a07fc1f88aeb121f03fc01b442f910243fc217834b147910be487812f1aca3b542dd842f201d243e44090ff069632ba3e7c6510f9d20263368d4480bb0e5402e44fd8e5e13f2043c38d010d14ae374852a8287050c142cdf905091026327840883c313cc6f040d981b207822cec5150b391dd607488088b33074c2cc45558c7a1dd2120c2410aa920de37288368b6f236c2db428184820a0202dc6ed00b523e6883890d0b92342c57a83f111ef1b8c1a248cb8a1e1462340c70711021f7c4868681161922464bf89bc910b220c42e91070b92342c425cd8710770fc412b878c8f8f064c7c347a1807e0c4c7bb478d815e383c43f468193962bfc5b28b288b970fcc2e585e48bdb2a344da8209157d129e253857f13d9129e53c820913510b7e3d082df14c911fe38388830fae441c2e4884b1a15118e47c8a5488b7006437e43179efa299a15ec6411ab509fe53f8aad11ea2b0a0a1cdf9062d022e365875e80330dcc00c40618cea022c1764017802e014e04780530d4900968608eb1088a42f200cc371003201841b283af0a161bdc1c88273131a19d4012847f06460bec13f813512a63b8c22d406180c2191c00c83650cea009420c864b04e611fc1918391131a19d4176808f026a0bec7c3839106821b7c37f8703110621743f582b9075e19d430185690a2e118c363838b093211cc15e814312063d0a15ec667057a27cc5f68a7f1eb22f42231c3410a2a116c776874f00010c8e36c832288b71b6c78b8638880f4c6c24c42c38e2e367a030c3710032018416143f98a8e0e2c24c874f03190b0e23f8675004a0e4413983f906ca106437f82c3131a0ebc22d803702420ce409a84630a16101c27544638a2a15a42318e7b00020e2c24c447f84e64bb417d446390fa01c40b5838b0c4a063222dc675004a09cc1fe84110a2e153a203c90f1c2d0fe6337838996b6098e02282ec8287118c609406186e200641b2839104e6152420c86ff075e1b7c2018037006a03fc2ab81430e6a3b6422d817725da0adc359847300c219dc3808883111621743aa87c70761050e1c88273131a19d40128403006e048409a8ed50d8e00040b5913f02e6098a015c3af0e6a0fe476a401980321904465401986ca0dcc1b88019005602963238c6c80330294015832b00321bfc0a1811f0d023afa0a1c0a50dfe15a4015866d080613bc0bb84a123fa44fc10840a5865600ac0a180198136029411780188287101c08f850b0726050c0158647075e1bdc3838883220e1fac1c486d71a4e129a1c4c131055e17b40b58388880f00ac32383af0a16180c19187071106441c3f58af9107622141fcc47f10e900ae1b9836506e200ac36f87031106441c301878d1e560fe46fc811f0d0214641f88d0b080e304a1fcc6df0e06220c3f58a930afa0fe23c6c02b0dbe1c0c44187eb0a8e1e342bd83f88f1b2cfc66f8f0318010c866fc811f02621a044c683210f190fe66678c3f17ee38cc59a4115806a0fe4098402b86ca0dcc0158603022917b612b833f0bd91dbe1d182ff14aa3c7c4e5411586e2045215ec3a7258246042b78a271e0a325a08ac2bd022a118e36f84078e02220441688830fd6261c9608c311c2a249c61e43498afe311a15ed16f11062174203867b12422564773402b8a8e00aa08ac76f15fd00ae2a6802b0dfe04343018371069237e443a82bd02290d2601586ff021a1c1c44187eb220e0dc41d7850b0dee22441c9811f0a32050c1a48001227e130c2a24349823e0dc428586f71bd20d24231883b11092246383888310ba1fac88383af0a16180c1918af910762214000882510ea11cc2e482bd11ee19a241dc5c50bb617742f2883b11212be672089871d0d24b636c8de906910af6372870111021f7c444875311061fac41281110c6e3cc477a84d3057a071c18191ac922b29ec2be8bf291ef0aec469ca470afe2be2231cdf906920e2608f8df90262118c0be889506320e221a4c32110763c841a4477d91ee2ffa191c32106460ce47908de900590e261c48f311dd11dbe17f8bd08d3f0e7c2034471874e))) (q (ReplayFast.packedGroup 6 0xae37287011106441c03080190dfe342c1f881fd0a8e152401584010dca1c0444187eb04e60e44337898288031b9403084010a8e2cc44a2894a88031c040308547080100ae32e802a8803220c8838d0b07e207f443a415d82ca00020acc57f134d04063728584818b152403040858ca23db2030c06102b204040308085018a29fc2bf855717fd03160808085180e116c60689690e02220c883815d018a020a0aece0303f903166038681001e3452042c10100c2021406285571c81031604286fd08020404030845b0aae25a43808883220e361c42e8bfd018a234c17f82cd120611cc0bb8f60818b0e4416589690e02220c8838d0b07e2361c02182570882222c3aa885d1112129c01b867501fe0bec21282b90cf2240c062847302ba05dc4fa45ed94b615fc5af4585910a1c02298c5c90bd91006080806108b625a43808883220e27945e78bd1179a34e468584010a62155c5e5453187e207f47b344018e02220c8838bcd1b0e095c685885d16ae2bc42988ec114e10406080808580c21bfc042837c86a3224468586bf07e207f213dc971168907f665e930e83e70e6c6c1410180c204040acc6550dfe3cbc1be410180c204042ab887482030404030845b03e625a438088810fbe43fc2ab8b650d3215fc4e282ff02b228ca0f9c55703e615fc59182ff02b2328a0f9ca4d05fe2abc0acc6590815040637f845b00c2040413d837d06a210040ac8a8d0aae398a0acc273072211044b487011106441c6c38d0b07e2010c2ab8159135615fc4ff41598e0222243cd868711161d54440882d0b0a243c0978aeb02b207cc0fe8d9a8b0b2a2c2c28a8888032a1c2ab857f18550d4620089690e0222343db88810fbe43fc44187eb0aae2d941a8869991ea26ca343c5cf0d0e108c308440192d2155c380888d0f6e220c3f5840106a315fc06dc57d01b509ee030845b12d21c04440882d04f61a645028351188e161461e469986a21a4e34c863686a3155c030427b955a15fc2ab8ca08203018422d89690e0222043ef827b06a204043b78a8f0afe1d021a8c9690e0222041a887f3103a11fc2bf855717510d465558b93106e2872080c45b12d21c04441910711021f7c13d8061072209cc349871f151e280c6258d871a16010c3a380ff02020d0418883508e8f2bac10087418aae311238fc45b12d21c04441910711021f7c13d869304e60e4403089a91a160fc401b80ff0aae22ac5758df3136d1a4e6178aab0d2628721fbc57f193d09ee49a8c5280c3018437f827b1e96050c1be427b84f61bfc1fb837c8bdb20ec685453187e21e321fbc06108b625a438088890f36220c88386ff197a047c1c981430a320fc470585690e8e0fdc2988d0b17d21e843a0453191121e6c5f68c07083e1c7c2f643f7980a342c606427b80c209ec1fb853116d6308c6bb88d908fe095c07f8099183d14c637f845b00c227cc13d83f712d21c0429888051e9602b42e787ff15be0bfc5c4480592d21c0444187d71636020c4868d7722be20e464045318a62321a1fbc1431e9509ee030845b12d209ec1fb86fd0e02220c8838cbd023e050c28c83f11a16312c61685cf124d09ee37f827b06f91afe23f8ae084f709ec35f89f300c2116c4b4870111061fac88388890dfe32f408f8393028614641f88e0b0ad2342c3a388050f4222464bf8b24900b1e6c402805b1f15201659282ff19551afe13d89f300c2116c4b487010dfe1afc40280ad100a1c0444187d7112226e635b883922bd224644090ff1371201638088810fbe220c3f589f10fe611fc5b288908fe728dc3f98bb08d7f22043ef8883220e32f408f81430a320fc468589a884f727cc030845b12d21c0444087df0dfe0df437f8cbd023e0e4c28c83f11c1615a43a3893502861afc13d87a1883e1c7e30f8ed684f70014654414384f6050a35fc00519d60bfc5a24531970a283c3d08c6487ef25a43808881105a1f7c5028e151862314c20f83f70a5e14c435f871f100927ce03086ff131a0df24f8cb9308fe329a4f6c2771f0d26e65ba8bba8f43220c3eb88810d6e1e848af49a9946e2d9465349a59126020a4c6cdf912970c8c6b14935995e2d9451e40618dfe01841be48e78ca224d241fcd7711b220e612b8f888fff103c3ff48018ca23a8a3ffc8830fae22044b787fe8fe735dc3d088d880c301840adc27b02af332c46d88390131018637f856900c2116c4b4815b100220fc3978157178a2f345e78bc70b92201433b853f89e619b435a415792d21c0440088e711062174883853f1e96173c397815717d213cc33687f31755055e68583f10e5e13cc336892f02ae1ad229fc9f10a7e3c7a473c9690e02220c42e8a4714fa29ec00284f30cda0fc44738498907f25a438088890ea61e6c44191071e961d04685883f12962f3c2608bd2929725a438088890f361d4c44191071a1615f44a584c117ed252e57e82ff181d20fe5408a7500b629f2400ca7f13e62f44217c1ff0c1d056e030845b085e20fc40089690e02220c74889690e02220c8838d0b07e2172442e8d030a021464090866d03c224bc049847302b613f241fc9690e0222243cd8f4b100220fc4d485cf0e0222243a9879b1106441c68584c11866249e3428804907f0b6c62a480192d21dbe38088810fbe220c3f589a4885f018422d89690e022204416842f0ede) (q (ReplayFast.packedGroup 6 0x32ca343cc17025e32e2270c0191c6106661d78483118e150c27081991ed5017e379805e8cc301ec7a990ec84f709ec52246378af6338a30fcad90afa334a240c48107dd17b62bd8ccc8b0b2a141e6816489b3145c191c3230681134e24685f705d1119e2698467088a112485f44d3a1763a9c22390b888ff11fc72844a78dd609c20efc1ed03bd11fe80784491ffd119e75484431d59097612e8ad682df119c0b743f99e962852082ceb9020a3b0a1a4c3a1095a11141a443cd85f238fa1d0cecd1d4a198476d439d867e14641f386cb0daa3d9421d4349a1ce437c33090b6857f18ac30584430c3d0a16656858f198d09fe65c858f19a509ee6fd82718cf621b2137c0b5255d09762be8cd081a7026446d840f0ce23a24352804d000609bc04980a301a64c6c8a54245a20e21746858d971c11065e36f867b1b15055e2c087bb08f10446337811082373e1c20688e11c5209142fb820682230a743238eff05d9031672d81970211006613880c500322ffc2bd8bf4810b19ec180401984e2021400c811b010a031438388830fae00640888119823229e42be8bf0823315fc2bd8a76821f236c04c8ccb021e04641e64111822e026412b81110af64b545af4111a5aa2d72042c01906e6044406280190e0e220c440808504f606540a6854d04ba055a13dc57b112a3aec477425d8fd61f5c13d8b6115f604244c5825d0576037c422810b073a0a1213dc8f916b9055e5e688f916ad044606280190e0e220c44091070fae044472085ed0b92342c0ab83f10a9a25bc6928d2e82231c1c44187d704f604420abc57f02ae1b8c13d854d14e909ee371854d1f0e34dc5f482571201055e2bd857f0e0e220c3eb8a77022316143e38b60818b044400c80c50237236c08d8156818b031404186e50e06220c3eb86b704ae0c4c8bb80ff013204460888019029a031413f8349010635dc372870311061fac13d86e50e06220c3f588810fbe0c4c8bb8d77007e243412d839b1e6243c477a834f1b2a0afc90c87bf0b8e1dd46974351874e0eea1a4c0c5003231341b980c504fe2c34486808284ff0444062835100320d2413f808306261b9438188830fd61abc8bb427f8a9a156c3728703110243fc13f43499522156c1a442838132103c137828300050d4606286e50e02220c3eb801906e62692039c07700e60baa0f9c5c9109620c2062c0c50a9a0062062c0c502230dcc00c40c58032156c08880c50032225c20788db0dfe045c2af88eb013237c46f54111907e0312080c2b90f01031e08b80c6818b09c406240db9efe29b2062c101018a044406d86e50e0622043ef88890ea61e6c44187eb00323cac448855f1e96134c17f805b15ce0c4c6bb86371dea04cc4334101818a044400c847f03e6157c34c40db8222031400c810101b62e9c69881171a2e07c431b40db818a044408084a70dca1c0c441888d0f6e1fac76780db157d04ce1d08133069d0406372870311061f5c41883f9020207ce7c781f2822300642ad8111018a0d4476886e50e06220c3eb915f09b22afc0d2863689b315fc42b435188fe225a11ec95b14bd044606280190ab61b9426c86930e06220c3f5888121fe441c1a886990222180c47a8ec8822300640a68e3315ce35dc372870311061f5c8af803f11021f7c18988890f361fac719839b1e6218dc0888ef5168635b46ca823d0a761a1c3ba8ef28d331b9438188830dfe172441883f11bae140468146938d3a38ba062c0c504e3156c00c4157881e09c40ab40c5818a21d2340c70111061f5c4dc44d98abe0062062c0190ab60312142c8490ef5031600c80c5022e13642078099050a095c79b44d9822e103c04c828504ae35dc6de40c58dca1c04441885d0fae441c26c8c430b92342c6c383f104ae00d43c680c489b31a0449084d88d031b9423f8d491062095c1f8857b006a2dba253c6e50e06220c120c7d7112507ce7168a6c828702646658121823a044c1e640618132332c08e811311b60f32015c8e1070238a200cc061005600645e88f450a8e2ffa00cc1f30dfa056c015814300321a0409088d305fe3d82090c6fd003200ac0a180610e0e220c883885d1c82234c3368d0b1b0e142c1f882cd0a32240c0908473093e126427b8092810b3904469890d0bd9006637e8241010a1bf4139801900c23a3437f86751b3e0bb43a285490cba3bfa042c7070056050c03086fd0d020064042822b110621748838ed905723a34337827305da390425385491a16240c7b6804507e211cc2a1880a8d033d9c5e5414380c2151c0a145b785761a146e2414380561bf40a181fd07e21c1c7ab8bbe83e7151c030402b80c2151c01586810d261a0401586e50e02220c883806103e61a64340802b0dca1c0444687b711061fac3eb8061010616dc35b46998d021b9438088830fd61a6408f8f310c6e05f4560469980561b9438088830fae2692340c02b00c2151c623857b187907ce28581430a8e1a0451c81f319ad1a060fe8df9023e0e4c34683fd153116de2a38971167a3dcc4e5402b8056056c37e408586be021222dc16119f1100632885b6818b2dc43cb8b0880571bf40158f85130d00ae030802b0a8e21d2015c6e500561c0444187eb220e07f41f88d0b1d0d00ae200802b131a031422d80190dfe197413983910cea0bec17687451dfd116e140830d0c6d) (ReplayFast.packedGroup 6 0x77e38b81de85530aa4171401b80362d2a08fc4b7023d08ee467823a85f30be41e442fb8a0634ba090c6d5024214620a2c8cb02890bae39985c30a8e139a173c3250d810b3e1108f9311590b0e7038ba285370fac43f428187c20a02147c66b0c9e0b9a0f5c1eb06c10a06898886884f71b5c353427981fe034a139c27317de1bb460842738dde1bc4659426b958a15fc2bd8aba848715ec59c422f9bfa1c72017c02f056d083e2fa882b037d08063aa8cec83fb36946e040938d4a012c77d80930932028c2bc41898dba00020adc7d91b3a149a095c4cf0489049e7c18a80804b0d940ad8371004a0dd42704025824e0dc40128281024e0dc41d78025025619b43978d69090613cc121412b86ea1bf40958a830afa2fe2095c1fd02560dd437e81270b4e080456b8a5903122b32100c1ff077a3de43fc81830f920fec2a38c9a83fb0dcc1ba86fd024e00944fb86eb14861d1433b86850f52191c51f412b824e00941b8828106e20dd437e8c5116222f5418c8127004a316c2e482bb08aa19dc3428c570c8e1ea2093c20106e20dd400c8e31004a0dcc0938ce11806336c51a86eb063206245a08ed9057224dc1eb87ed0fde1ed43f586890f921e9445087f712460d3c481916d077a04ac2b68d9883130c643758f0305761fb43f787b507ae1f243d288a105fa1a24491834f120645b4095856d0ef1049e100837106ea0064718802506e6049c13983910cde3b6417682b9012200640fe8209077a1fdc3f589370afe2a0a093c20106e20dd400c8e3106e6083c11781270af62fe2093c209077a1fd487f87f90f921fdc3f581950dd60c647bc8911126e3bd475e85ad069e365409381890f32487c936868508a108be1b8837506e600646a1420f803215fc56b89bb1506296410487e91e0508061b88375003231242bd8c4083fb26ec4fb83ad1e5906661cf8edc823f03942cc41159bbe30da01dc2010076082456340d1903e13f201dca0704022a52019c37f0a66112401940378cda13bc567402582b600942ab837106ea006471883af007600dc39a839109f6166c4608dd480771524012403786e20dd434b803704f209ac19f8d23004900de1b88375004a1a5c08a837100320dd401280358aae22f2012c37506e2130c1b9837506e2180c01282b5008a0abc1558019075e38c484a908100763cd2012c025131a00dc01a802507260dcc1ba83710332047c4528cbd0a8e00641d786ab1c62120c068832304d609e415283371cd222941fe842d0316052446a87410906180c312874f0d7e1c7c6c482ce823f047c0124199804a0e4c158832081a3124c24885c1038500de0fe8024806344fc43f402581a200c40128493033209cc1c8820f006e38141a0420f872209cc24882ea833300c4012849306e20dd437e80d1006a151c2de85b309220ebc718819907160cec15b80f30e8d00de28b802580620dc41ba83730dfa09ec01a80d10a8e00dc28c820f075e38c4012420f86720cfc1ba8371075e38c4241822e806f1b2c36a850d10862e6c25f862e80630dc41ba83730dfa09ec01a80d1006209cc1c880370a2e151c1a086cd0dae38141078ded053621f416184ca841f083c38b8b5a806f00c401a854701a20e5c0c64031806a1bf4068837306ea0dc413d80370a8e0ebc71887410e9e133410780a30e2e00c2107c20f1ade133201bc37106ea0dcc37e827b006a03442a3818d073a0a3c01b83e70e3210dc2638d6e851f00d42a380d106e20dd41b986fd04f606343a783af00020e7419c8515045d09ee1fc8c8f1546309c5f18c8d0cf637da117c627056d04c617f89cc81a300d41b9837506e20ac415681310dfa08bc1f8854701a2133c12e8e311bf6122c23e861e81a3151c6f8828f08220c2c2a7871b0e320f7c018849d01a23c8a117c3af1c62120c2a386ab0a3200dc2878719028e097413d861d08ce08bc2678dfb05f509ee36a86cb0ebe18e426382270976170a098c2b1006a0dc41ba837306720cf42a385170f5e0ebc35580191c62120c26c8467099e09ec6fd813085f709c417d4131875e006471884670b7a120c1c585bb099e121c76a813089b318643108eec85f71a1c522422f9fde39142228ff082630064117856305f604c456c81ff18b904c600c8271026215b4668422f80321a1c117827125720bfc62d448b99de09c467642fb9ff2400c2228e4a851f01dc17d8696845f1a1c098d1470cf6316c56b8c1503fe244201dc23500760a3a01ac375006a0dc426140498d3226ea01ac035056a0abc15586af026207f46fc81c5009238ea09cc0490a3100d61ba8371006a0ebc35780191c620dd41b887350726120c38e837300be32f46fc81fd023e180c34684d9125a3b54245849702720a9473481c3031608bc43e82cf9a660b3a38fceb11b524142357c37506e21aba01ac37506e20ac43578393006a3e1c34b84d8805f00bc35c44c380f600641d7871e87bf0f7c24284c31ade4c6a34bc019014e02a434b427b84f6290a167c2cf1ea11d5615d8b488e9b1d3424f471f9c621c7a2b1c5631f891d1e16792b9218d1d165218a3b118a273234bc69700ee0ebc4cf8907134638c468d47419d62431422390c08e3f197446f46fd86e2006235fca43148a346c4e64201840207fc62442cfa1620b3c79a46af803222f234cca350406281a349ccdd0b12))))) (q (q (q (ReplayFast.packedGroup 6 0x8843838881105a43fc441821900361a8c28c85010dbe441c01e83450b92361c43c832d1262109c185401b800a049c0d980ff04421c1c44090ff110600f42a4801b0942127c25c84e28037049c002822104321c1c441888121fe03fc01e850b0a92057c0d9811d0226052c10e87130036017c30484eb065236e4045843509fe4c6c24d408b8e7a29ac33b89948037049c00282210dfe1c1c441888121fe03fc01e85490bc23d2c28591070dbe01ec32e801b075a095c0458d0d073a12ec271408b82da063424382b701e60d2201ec7d7068a0dd409b82db11522b6a002c127071e00141bf803d07e2145c36f8e99037a1c0424b817d110636d470c80b880b3124471e403d800a151c093838f0aae02f473a803d011601646f8851907be000c06b86cb0daa3ad41cb408b8b0a36d202cc03d000a151c36f81270aae17847a58e750e26016404580d71b72001439981270ab603fc1c78557017a14543808883220e0eb46c382570c4e0adc03888730b7104de1ba88b681af10dc42184c71dc9022e73a860901fe156c1c78557017a1c044419107075a361c12b808b05c6121c0c682eb00e1022e14b81c50c6605a443b40598e26151c2ab82ad05622a148dc826f079a077c0458059226636e421b40598c1218e4366887705c6123c167403d800a151c093855b071e155c2f08f4b017a1bfc32e8059007a37c474c843b008a12540c640599b6a02840b5403d800a049c07f85470dbe1c044419107075a361c4af8127000a0e3c36f87011106441c01e855b0772016422840a181ae01c2002c005024e04dc05082c30e0e0fc444191071a16020c2f382d315fd02862a4854d071e02f439880a1109a01c413542c3800a1a8c07f870711060bd436f82c285eb0e643eb86df06ea0ec41d6867b116d04de09380050a9215341c780bd026e0fc417a8731014221340388b9502d60ac42468e7e85eb11ec01e41378dbe049c00285490a9a0e3c05e87011106441c00d81370e6202844268071123e0f2209bc005024e15242f08f4b0a9a0e3c05e86ff0cba0bd41378873026e01c427f816b031a14d46dc843885eb1b7c002870105ea1a8a09bc6c90dae1b3c137887309fe01c409b818c817b04746ee4005800a049c1c78421024e39d41c787071106220488390ff017a0cfc6ee83451b0e342c12b83f107be146400180b10db20b1443b43458106179c59e8b291bce2bfa19fc707000a1b7c17ac0ff05870eb444187d7024e0e3c1ba88b70cf60e4a05ec7071106441c44086df0772006c01e83f10bc60d141ba833e807b37d468583751695001637f8127071e02f401e80ff0dbe1c044419107000a0eb433687311a1644441f8883d11d500f63ae8f0107bd001637f86df0e02220c88380ff075a342c1f881271cea00146a4825705ea00f41e186df075a049c1c7857b22f20b0a17ac609023a044c1e691b908c60bd47af832986521b6a231c6310c72118c410820488c71174475400584de049c1c78e55000a1cc40b2884c800b049c1c78399017a1b7c3808451077200141f8846301fe1d741ef4463800a1b7c3808883220e016400d43df87be06f205ec6df024e0e3c08b875d037a0e6405e851907e21c0444187d70fd620c41b28082873b126c0d98518872f0a5c31c40598086171c4b488890ea61e6c44183ad072e19e426087d9073a18440668059060a48b4401439791021f7c44187d7116e179c1cb8b6707f62e5a228c8810fbe220c1fc89dd16c60fec5c943f98fd61f5c1b243df817a14621d6d17901050e7642e85e7059a3714041439790ba179c04189e11af22772179c2b11e4a0bcc77743939106441c68583f111121d4c42e8e090d4211cc26784990e2e0f2206bc0d722fd0e46363871c8037361c041890d00350cfe5748ae5067e2bb21bfc2210f5613cc336886101f62a1410d80891d290d9608483a505a10cfe8b7888121fe1b7c3e583b51a7e13c40ec84dd23490b4e8b788810fbe220c3f586df074e259c2f4898f108902563b28095037909ae323816a824f049c00c42238cee0912093c0250dbe0b4c41883f104460e348b788890cea261419f826b071a1ccc882851901fe049c46c80da867f45bc441910705a6361c12b8223071a19d442e88890e620c7421282b90cee240c239815d10990b4e012882501060b4c111838d22de220c3eb87330afa2fd48af819f017213ea169c223059645bc44087df11061fac53f833f15aa020c18986df074e24dc169921906990cfe41282230cea13cc419867706c9088e012833f044645bc44090ff11061fac3eb86df0afa0dd459985c910620fc41bf83a7258234440cf88b686ff0d1456d4375a2de220c3f59107121a020c2e48d87032e3c745b3433f844600948b7888121fe1b7c19f83a706ea29546888a5684470094111839106fe0d021c8c22306ea0d021bfd16f11061fac486857f01063c0c5af4375a2de220c3f5890d01063c0c52d42238cda13cc111867701f5088e279866d22de220c3eb80c1048a160c04187ab121a088c2314365a2de220c6c6824514fd0d061a0857b0afa29421a0cb2d0afe293a19fca47121a296a19ecd151e52211a19dc883111a1f5c3f587b701890ce614e85de866f060c463432186422e9a191c5e913910c865168abf115e2fea185cb9716ce45444f042e78bba0b9a171c1130b39) (q (ReplayFast.packedGroup 6 0x58c0518e0b08762464014814708fd058e0a6842103ba058c00990651f3e055476244218e1e402200ac01512110d1e0ad8082842f10845508347191e109c6128371042e109c612837117120d1c647916f11061f5c0c98427184a0dc45c48347191e10ae7c488a8884f0d1c647916f11061f5c0128b8925aa0ee41a384211542095c69d82b9059a02bc58e44218afa31ca1f4c2bb049f093c0844347868e15845094347868e156463e831507d2152c5f086f500110fa62ac8c7d06d6309410483e782520ea62a58008825304a47a04347804a2e2210bcc831712243458e82170603095c7114217812219d437f80af05721ab469d4009842e0ea460c834718c6002418082f704ae0f9c5eb86b70faa2d445898f0318cd0f9e1d4836718310c061d48c1900121cc41f440c3874e1152004c009075230646328c690cfe0c040618b1318ce173c18a82bb08aa0e9c1b58bd681870c04061800918ca31a433f83a918320d1c63183e70ba201ec1b58dd9074e2f5a1f3cc5f0af63182180c0c318d231ac0048c6522de220487f88890ea619fc1d88399075230641808a8518c1030e54b800918ca31a433f8d7307ce31ac8b780c318cd0f9e2ac83e687d30d1c3e78c6287cf15fc63040c38b9e220c444888110ba1e6c87f89330c221c842b680c2875300246b9834718c60c541cf83a90a461c8c12b889911421fac1e18cff152e0ae41668b130ce61a0a1d4c00918ca1a146334347868e0ea412f83e6875300246328d73068e0fa463483a916250fa61cf83150b8e0eec1f18f5d113222842d791070fae1fac43c83c30bca042472d80e307a215cc2848580875300246328347075231ac1b7866f00d62f5c33b8f270b5a095c44c88a10fd60f0c4c18395152d0ea61cf860f121a0ec48c080c9039a19fc3b543478bc230640ecc37901570d9c086400983b200241bc8c1880130764213834718c602ac33b86030012085e0128b7c801316b445087b711361f2444c87d707463c9c189915f19f20ef412d8261228605840e48ee101ba1e14004873a83b3085c63483a9059602ac33b8c6b0dbe0ec4060870303b222243a986a1073e129210bc3a9068e318c055867718ce0fa463586df042e0ec43818257110621746e282b9063a0e7c60c43e98c8602ac34883a918da31842bf8a97072a0244687813d827a10321d4c34718c602ac33b8b13004a2df412f83a917ae3c9c60c800506f231aa1d4cb13004a2df41a38c63121a0dbc635434785c610645898f5b18d20d1c635837905fe30621a3cbd7004a0c6c6448b7c85af3c0c1d382d6815700945be834718d602ac10b8c63191635dc5eb421791de319a055c34718d6319c0128b7d04ae0c6c631825f16261b7c8b78883111220c442e875307e219d410b864718d219ec35089850156382210bcc6b0636318c1f880d7053a1be48c4863307521d3c58a8216868f319c0128b7d0c060de460c842118c617241f48c690cf610ac130836f17ae0c4c37583a31b0a0f7c1eb889924da1f5c42e88790f62457c70483db01c60d1a215c379183200945be8f27084f0dbc5eb43e98842318c1bc802516fa01ac589825f07d110861bc8c190de61924633802516fa175420c8c8b0c622c4c5eb828906260e8c8a183df0fc231a43eb86b704ae097c3b48c6287d32c4c60c83e79c86319a1efc6eb1f220d321e6cb5904be2bca1e1c7b70f661ed406243ad873e309a1cec39f16d509ae1d38b00841f31dc1048c1e83d3035c37c801083c724040f1409b82e61ae2008c0d70bc21bfc33680110daa026c75b86090a31026e1f886ff0bc2035c00885c51bb500463238367053a352c0f48e930c62100c20883fd09923a843c4854d002210ac38a816b127a01141074011804a026c00888be83d3191c14e826b0da21b643c481e902ed09ae323829d1d2619b43468519022e09ac0b5845f014109ae3468647053a3a4c3368eb70db610ac13583e5125e0ff41f7843311d507a66d881e88727097c1c9422389e61cbc33682230d690e5e3998476872700945b443918576273219fc3e9162a0cfa149cf691ce205447e440a3887a10ec051829285870b0c21d437588ca000a1a4c9af13990036038800d18dd0d1661d82e8867f131c2e140bb8a223a0c05d854485a70b4c889410591f60414223844921990ca621884808617164c23a41db83b624647058498860326842d4847485d70bac2ec894e85eb1ba441185210ff50136026881485d70ffc31180e685c719042ea83ff1d410a1e2f7812080ab0a1c02a884085b711f4783830085a7166c32d42cf8016070a161cf1507cd0a5e52c8107139909c6708872484d7378c4bb42698b8e3872133c89911d104b63a7812d093d0866028828683bf15bc76f41c588b2020a02ec25700b905a605880b30d3504de28b81c2825709a413a87bd0c7d035e00c8005804a001205cc7310cda100c464408b8c721174318405f8cf63444138812b1131006e1338e08800b006c1f88127000a1b7c7c382571a8d006e09380050e0e220c42e87d710fe11cc2068f870572095c48192d501050016093838f0dfe0014110801b0cda1cc442683912222017c1e080010ec624f202fc66d0a3206cc0af80371bc2127c4759119227e29aa00dc127000a088400d83f10e0e220c8838d0b0106179c01ecb3d0af62cca00dc127000a) (ReplayFast.packedGroup 6 0x157c2ab815914660c2c516851d051e28ba185c55f0aae152450c86e30e02220c518815914660c2c51786450cda13bc12286770d650c2e2ab855f051f28c42a48a190dc61c04441885d02b228cc5ec878a82b3155c2af81591462152450c90fd110243fc3718441087a346468880cd895203341474179804a00420acc5490abe056450f86df0e02220487f88890ea60e6a0acc6df0e02220487f88130abe15ec51340a18afe26c2008c0a113c205644e9817913b200444ea88710dd2115404140118a9600420bcc5590023278c05089e100220d1c4ed4159814227842ae89e3002210144ed40c3861638aa050c0c302b2157424089d313b611f4050415993c600444ed8801081e18ec4ee916f110243fc0ac88710e12020a061c9a708a23dea050c44108a221c4336847f010612044ed80c31a1e1b442cd868d0cb605e40228b9501411206326845888ff278c056801113b50b0e161822b05be1c3c83244519002276c008845082b3276423e89db0a92152c056815888fb00442a589e280231bfc4f1801113a211ee1b38004802300444f143478e0e22243a9867112ae103c1a389dc880b264c4ee86e10e0222243a984050ce20d1a233c371010511962be8aa288c700945c540a98d0a020a053c0a701521a6a22fc39f16210e4e1c98c0a85b719ec33a82da88bb35e40414459929e103c46d812088ab135c70f41579062020a06dc15701b50f3e27a917e82af45bc441885d220e1b7c041819508aa2ed406b8d0b0b9207cc57682bb12b2240c22c8689079e1be414e8157175a3d141b38b7882af220444186df0b4e151c0ab8b970a0617346e34455a2de22243cd86df010611542ab854717122e5c3fd8957177511565d6857b174510f633d8748832f110476b84f30a8e24bc0f0874f008a0afa061c0c30cee1a144ee819713c607a421e41978c8621aa061c197134e15fc4ec80c313a20044228c55913c5065e38a8719071e3b2c4e889bd12b2218c3da897f05fe273c4f0836f032d030e04185c9071a26f40618367139d111e15d818687ab0e7c0c3419793c6065c4e880c10b060f542798ee5087b269c2be89d687ab27642c389d6832f114c4f14011877200641a1808313a21b7c8b7888311122204883885d0f3643fc22389db1b0e172400889dd0d0a2f0441186110f16063c25983d50ada3d32008c083087a26f48b78883220e274400c885d110243fc22389db1b0e17240cb89e100321be48b7888313a2217444090ff088e276c3238011134e15fc63689d8888f111c4ee8c8b0cee114a223c08310461e2c2b689d6887b0b2c8b7888121fe1b7c04189d1073e183c2298edf1a2207343448f0a88771b542f885188383163c61c40af872a02440e080ae8873095c407443796ca35c44bf40c385760c640614427804a048a203c3131c6e457a06cc0d90e621d9a16dc5c90122341c26782da87070aec33d838308aa1ed435d88a11a210e6e33d8d6b1a3107060e082b90be50d7e1cd8068844f22640f883f8838b19ec7c3840d04ae0ae431683d71032217a0c3c5c907ae1af422a41479f0e277c2064053873e01a201cc2771f02058c339913704ee043c01286530832014c006835f02c611dc7468187084e00e420f8c2717163c6c50a40398f9e014c6d38653083219cc2eb85ef04ee0d7c012816308ee21940a38f531d1a061c213800d0b8a17840e286ed0c22214c42c87d70f5a00e20a3c7cf1b4e17bc13b814680730094868908b056a0ab41be80431d8e42a41a187f1007225bc29741c58ce627b46d385d70bde07143e7835f0ca6014c20c8865044e3d4c03d9066844f089c2de8406884f2e6461a8f1b14410716329835f086e3a342b440538ce6014c746842680a7369c2eb86c90dae194c1af827713da1f3c20c81630ce6043c04c8569061e0094383888121fe006407f86df038a00943918399055a0d840298850838b22a40e244378ce6109e38e81638ce61b4436386cf0da61c5420c87cf04ee01ec0b1816500021234176428f9df249da034c06901fe04243ea8b51036a2112034c091072a345c0e081f100d109c6084883925a90036213800d18ae0cac1478e25057209c42068b4f057633ca147c32b001a315c1cf843b108a1ed43f587f7086e337421c800f169e383417f8ce919ea0a3c056443b84ae0ae41668b4f015e10e61958270886f003462b88a11e8232cc1cf916b0a9a28fa138c00d18ae0e7c5de8ad303ee0f0c51f88a10a9a09c42ad869288430e7c04884210fee1f5c3f581090b420b42210ce5303e218a47c3817d1ded03463988b76801b003421b8ad2801b1084006867313320344218c0ad0757193c1d540d186ce30441d38421001a19cc7a9807b1bb236d421c400d99d2003467985c906ce304418c8f530dd60e9c391889910ba21e4704857119990036210866f0e620e341b38c1109f61b441d385ed19ba155c2ad8c6d01a24a9400681690eda120a210c42115a610c40128bbd08422b4c5a78367182233cc2ad8a3f115e1f545a88f02884310e42108b4e887317b466e42d78dd60b5a21bc57d199910c62bf8cdc884f00945de442188420dc45de442199e60aec66684210fde1ed43d288a106fe33d47a986670ada347a210c31505760af64af838283bb1ba433d897282c717fc38986da828f0af403d40a3804a020a014c14d0882))) (q (ReplayFast.packedGroup 6 0x1272024c02d1a5a048a01dc03b009110fe1098786852f0a5c577423b84761e5a0b6c12f005d04e60128b9281ab05b406a813900e10f7e67e809287b700940ab41519f8a39ac0a88f628763361c04143ab8ca611621becd87004a097c0084287804a0df2017c02f142107162ea83aa805f009400883b113f20a1c0e286530bc205bc1d18313005e085c33d8d8507be3c9c44c82ff046a095c3eb89bf0bf6457c2e2803f00d900be0e285e1004a00440b783b113f20a1c32987290cd600bc33b86b0805f19ac1898f270b5a095c44d88e70f92292c01741c5850e0de414381c5135a15fc2ac8a0a838b27e41cf8025002207642208217038a10fa036c67b0746361418986eb113222843eb885d10f21edc8af866307b6038c1de81a500d91106220825713f20094008843f03b20a1c1b7806b13ce19dc1d186eb0b5a0f5c44c88a105721f5c3db8bb922be0ef40d289ac888327e421f802500220a1c220821706de01ac33e89e6888327e40128011050e19ec29186e9075110fe0ec8025002226fc12f83b11c8627e21d8c379050f05e414383b1042e10041438a1503b245bc2e480d706b624344448257137e0e543378111084a1a1450743b1850e28541d881d90b920d6c48682571f0e26fa1d8c287142a17848b7867b111222041d8875321fe0e641cd8a0b150a27e46c2816e850f28544d68287042e03368b7867b111215fc1d880c10ea603343504287935a28548b788830afe282c1118286886f0e9c6a8441982120042202c20902510b8e4c982e28653176c19443e78cda154214fc5dd053d0a0e46d828285d7236c175427392d209ca1dac0db17850c0633a84d282671bc409942c38ace1b0c6f74287900207620b1c71102c505be0ec820f06de0ed414385a706ce05bc180831a82df0b0c8b7888911021d4c87f821702de0ec42298f0f184203344d042878586258c1f38aa30ce211642078287232d0f9e10b83e702121f5487f8957001a0d9c7108c2687cf041c3ac43b58eb60d9c161821722de2224440875321fe255c0b780c10d4216a463c8e2118390b0e400836f015a103c47382571c461cfa107c1d9041e0b0a16fc38f1a250b0e22c88d0841f19443298641042e2f8c5ef916f076a22243a9820f14e645bc44487530cfe0ec41da89a10afe0332107c58313da2bcc17f89a1178a133c2d48ee517b5076616f82c303b2307c1078c850dbe1c0c71185290676095c15c82cd153a2ee458c420f83b2307c161820f070b195c3948384841f0dbc1078bdc85870f9c5ee82c306ce307a1f3c3431e96321420283a706863d2c64282c3183e0dc45c183130a9600242b3843685870b0c5ee810d0832083e63b820f087e0022107cc7707721534506820f07cd10fe3c984378ac2283220cc559021910162ac8c7685bf00945c142c39902085c33d845306de32120abc12d175e00a40808bad0e6202fc3e7847b174d04b61bc80288203020c05f8157017e10645d48101005202fc3b0836b05721e045d74101805202fc0968ba705862ebc20c876102022ea2161c0bf058604b65af812d171e1bc405f867505a70e9c02f412d8052001409640298106025c5d680bf00522ea420c8157974e0b6c44b412d8a962eba04bc097175e00a45d48897017e27b40f48ba6812f055c05f80291752025c1ca8d0f0d9e024433787290de6190c2a58931025a36ec1694097817e2dc42a58561171e0b7c37480971b21055e2ae80bf0a922e3c3748083080a2e9c2e48b71175e45bc0ab835b11060fc412b885d0f1a157c16f860e880b00a420243dd8e5200e2014c0bf07ba00a45d7916f111a1edc44090ff16e20b2c6a983b122f61a2c6e58e5287bb00a45d7916f110243fc21b42c389562e9a014c60316e202fc0148ba70aba2e044f6854b171e107c16140298aba00a45d68b8107ba10de6a983ba87bb171c33f88991136227488387dd0ea637d416084430d4100a61b7855d0cae152c5c08b8f083e2d7c3018028858715841614029805215844ec43ab8de618f41ee85fc817f020c05f8baf15ca0dbc1bc837b16be2dc400884370a962e3a05fc0bf17521b8457283ab175a1c0c441885d08b90eae44b86ff017e2ea437089170e06220c42e843107562e9a218c66b086102fe4ab8ba7017e225a204c3a7070510164ab8ba887572b942db8082817f45bc441885d017e2b940f48bad03a32b4404140bfa2de220c42e91070dbe07cc041404184be172418a82bb25aa10fc42787db0faa010421487a516a207e43328669108a02fc0ce84b103a249aa1c9c7310f9d0d1e1b68568864737d442390ff0776168c23a834b08c100a6097802886170e7c62e428f8caa11620accba5157a22bc5fc414b87262c0200ec55f003a15742ab80b99a8628d2050c57b146900762af801d02b20a3c2bd8a28803b157c00e840904ae24ac0128011120a03fc21d401d8142155c2af85d30616157c05085491436052c1b18011003a03fc05c430b8abe02842a48a1b051e1c1c44090ff1e8228020a5c019014215242af87310296286c32784ef1a11052e0a580a1051e155c2af86e30e02220c3eb85d30812095c2bd802500221adc4f5414b81420a3c2a4855f0032052c18589ef143643f48808de6861719ac1d540a1851e157c05084ef08061c1c441855f03d223840bc85e7064502862bd80a0851f) (q (ReplayFast.packedGroup 6 0x290c012801102ba3e1c4e680a1147601040af40a18142281c077815d071e1ccc23b86cf1995057e01280110142281c077815d1f0e290c1a4833507221f5418a8b51057905764dd80ef14860094008815d139a0e440af87db0faa10a43d28b511a9a262c00681a1063607e451d415f82be009420c415d8cea0284503838d137603bc399855702b9057e4dd80ef0142281c3998a43004a004407f80d3003a28ec02089cd071a19d40aec4fb1456098c19b413181223a62077c02500220c540508a070e6604c41c6910502ba03fc52180ef1476095c6a0415d948603bc51d85c904ae00944378010826303bc51d8a4304ae009400889cd02620cd43ed879506f904c601280ef139a28ec5218041002103be12b813102ba1f6c3ea842916a203bc0128011062a290c0508a07139a0e444c58e7905aa0e640ce8a851375057612b802525aa0042098c257004a004423680a1140e04c409fc38d02c60e5a098c9cd10be290c4008a451af204fa050c0a11ee20e540128421002102860988a451456057451d8801014105764e680250022097c7218a42826304c40ae8a3b148628ac2be82db13750576515813113da3dba0a0c0ff015d04fe4ab800c827b089c6c8413b84ee0ac4088412b883a108c0044111881e19c469a845907fe024a07cc71b092e04da07bc17b0b7e08aa077c0ff050503860128b6c817711ec05d40d98736020a05dc0bb121a00946de8028817700944868f4502ad0276012890d02ad021e39880e080a304240ab403b82de2e2a018ce8d0076027402886750a92151c01880d10a2e00ec0438075812201d2028c54d0a96005c14340318a9600ec2a680170a8e145c14386cf0d8e00c45c382e10426057c05d403b8a9610342a68017050e00ec0d681a702263a3444f83c90e2e008c02840758e9a2382028d2c7059100ee6f8803a809307f4149403b8076345c109850b0d1a024433a8075002e3a342068f870046227c01682f3009217dc00040498a923a3404886750046103410e82c90bee02d41198e28807715342a38e8d0cea024468b844b06ae1032011d2f305d9008601180210091005e1b3803b002e036402886fb0a160ac407c8017056201cc07786fb00a2005c15880f71d1a359c14d812a81ef00ec00b80d900a21bec28580f701f301cc14040f781de153400b80510df63a3428585470a323a3c22581b3025621fc09e83ea81df00ec2a6801701b2014437d850b01ca35d414080251e661462072c2b100e70abc0b5403b802e09d414e850b00a201cc37d80172262152c746867509f6039409f82af06c20efc07c81110a2e0ac42a3803b0d1e1cd201dc6fb00a204fc1b08675077e15342a3822b002e142c06c8d7505623a3427d85c52262095c2a583430e6a00ec72f80ef0cea180c165869d09a206ac24c86a901ee25246f28fb281ef04ec73b8e651cde03dc733413ba09207d4148411180a201cc6ba86fb0a163a3427d80e5053a04fc1b08675077e00842a585470a3209ec0f287350cea0d141d984931d5503e633a854d00a2044c0dd40e580e63a3433a80511afa254a01dc03b06b60c32039c01700e61b3c37d82a5056218d2039c0170686142c28d8415086610d489f8e5900e6151c28c81ab23b21504157922909f21ce432d84a3095e0394118824b249a0c1a039c0171cb244fc20a83430a36151c0d585170a820abc27c873909ca196c06e81d7095e08c42499223060d005e2a685490cea3a341c480f9002e3a3428580730e26146417683430222123400086dd02ca36cc75a41118e260b2c1dc82e505da4bb4022848d0b22154c000818f0782493490340738cea3a341728e8d00e603e40288d750c36142c1ec801702223c844a941118df604fc72f836081f33a34028801701b2152c28580f90cba19bc17282ed022214641b3848d00021f9c0b241118df6142c6ba82510bbe0f8428c40f9802e036402886fb1d1a142c33a8df101f235d42ef825105c903e6746871304c605aa00bc67501b2014437d850b01f235d409d8017049a0ce200bc0170df601441b080f91aea04ec746854701b2152c285871d077e1cd408882511f19044608885de827703e402886fb07d6145c012887f1e2903e600b8e8d04c6145c2a383430a36154c30584f9008603e41e582ed2592128c09d80e50f0a1cec11a82370b224bb42cf40f98a1603e40a0912d000207b43b641418df6142c2a28997227e057207cc4f90df60d0c28d86030282151489f800106aa47642c884a3046a03e20a0c6cf0df614e4896800106aa06bc31c4017802e024474682ec802f005c09f842681b33c440b185471d1a09dc2a585171ba20d9c473873480a30c7c192832703ce036433a8eb700a21534351802d02460f9443f40d98a9a079c06c8327063e142c02886a3024605045c341e780a23a3428b86751be235f417740d981b20146746850b0cea023c790805105d903663698e8d01b213ea0c6c32f076903662a38327064a3a341e3818d005a153406c8f8704550636747822c81b303641fe83c70a9a21fc11540d9864a15342a482af06a60c9c18f83110df6142c1c083e50a32152c2a280ff0b06036412b83670562063401781e7184e0eb45c58c7f04121d420f3c70722ea0cc41ce918082830c9c0f38141220506ee28585190a8e3a3404881bb1a2e10b40c592590602) (ReplayFast.packedGroup 6 0x1b9c09e8d91153616bc49d418f80361cb438c818e819b19fc37380cc831f27b40ec82db0842308a056c5c70cfe353c1f18f5d11362274064818f0b5e1f743dc82c10f06137a01dc0ad007605bc18a8dcc815b00940ce821700360bfc2a58009015a363c2ac8156815b226442e8d790159067601d801b004a0dbc5ac831500360dbc0128379178a0b2c03c81d9079a2d6419787d521fe152c2ac80091e822f6a01dc19d00760764012801b06f236bc5b5419d804a00ec0ec85c7033a02a401d81d9074616b419e8899059a1fac49b403b803601e410b82ff003601e410b803b0eae22841a8403b8036077401d820f005e0ea4189834312c2248a107c5610035077600d802506f22daa056c467184501b633a803b00da00945b58adf03ba0bfc10b406d80da02b20eec71b0e26343c00d406d8cea00ec0368b031166308a036c71300361c6c0368d0f042d01b633a82ff1636172433d81c315e60c4c03641c386de006a09ece2107862282066c39f027a3882036cd8507463c9c06688991142098412d87d70f6e3a5c03640cd9b0a389c67c40ad8ce2076201dc379003700ec01280ad019a076406b87071106441c0ee83b10106342c02187071106441c44090ff11121d4c42e85470012006c0e1821683bb00ec06681d91202095c1168f87041d006e685867b1aae077400d420f807603340ec86df121a1c1c44191071102083c58d422d8dbe1c1c4419107110208b41078a9e845b1b7c3838883220e22042be8c71041f342c2e48964819b00ec05680cd0bc220fc0b740cd9002085c0128083041e033452f420f804a020c4008217041e1ccc1c782211c0d083e01289ed15be200410b82ff16d502b611680ad068605bc01281570af62dfa056c22d03b200ec00c8371041e1b943818883111222043eb875321fe08d40568217107e036606c8100846b08f444780d2846335dc12b82f6845b00ec05d8a170076035c38388811106009400b80090dc6078c12b822d18f615fc7c38a9e845b217488381f31a1617244b2823c842b05040844203873e0d92086c55b002100ee01d84628157332c207827d04da1ef46bf403b862a0434551803b0156309c10b839f00d22c7c1c18c8c821b25040558c27075a07dc2ad80a0815725ac01d821706e22e2c18a80ab163e04342f08c8d081205ba086cb1f0076085c0ec825f25aa1f6c3d28ad1191902ae4f680aa807708b401d8b1f18ea00945c5810d10020e4c63f8c27042a2a8c0c182031b010856056810d98ea3acc0128b8b00762c7c63a810d184e0eb40348464821b00ec58f838d06d200bc39781d9191a00945c5803b163e19bc29f8677028e2a8c21281070fb6042201dcc7500760d9c086403b804a2e2c613803b03b2097c10a403b845a0d0c01285e1007508b663a810d821a200475942159c86323205bc0b7042a170c26283d3093908ae1bb80a0844f03248f6422599b609a40ab421d8ce2332c0878099081e0f7a077c6ff01dd086e1c7821d12724552109c38f1e7e2372077c0ef01b5029e761900702a6418a03cc66b0c9a1ca435c807908ae0ffc4aa8e4c80f3029c03c866b0c9a1ca435c84850cd6193444383dd1d3a08140888518814f19ac3948555081e355432685f90d620f7405381211df907f696a815683eb055c2bd8b9e827304e40fa8ca7032607f43d9888d04363e041098038843707d465382770325084e3858707001907f60c981f5194e0a0c07f810883eb084c50e81f5001a1c1c44187d7004a2e4c0c992d50212095c08381fc8427084c2ad8c9e842700945c981f5001a240412b81930afe07f67c38aaa83eb0dbc5f581fd185e00945c9819303ea327c06b800d06be2aac26d8565143907e62d68191096e0e8c18987b70f661d5c1de86b71aba450a0facbeb03fa30bc1d18025172607d40c88ebd12f107d60fe8c2f0326226445087d70f6e224c42a8aaa832704e40c98213194d064e5938193043628745938559044a07f461780251726327c0fc81f517d508960128b9303fa30bc400836f193e07e45f5421b964e15840c9c00d032604e2109cb27116632ba0fec379001a07f423d8ca683fb00340128b9303262c9c0fe813f193d07f600681fd194e084c5f582730d0204e2109c1fd194e00341098b2703260d8c5c9421393da34aa0fec00d0272169c05d8b27071a169c38388830fd602ec5938e2304ae0a8c7c382b91556294c0c18c9483f30c4c0fc832f06621e5c12b80ff0132329a0fcc2090fae1fdc49441f583ea0dac61741f585fe32c20c9c96d03ea1c1c44187d70287064c0a141f583ea20fc5f541f595560fdc4008cb106ce0bfc617418f8dce19fc2e387950f3634540c7861283cf25c435b41e5853a0db407a899c809b19c40418733087a346426785831dca170c026840f0d49070e8b7888306ce19b42a882230cee114c61141bb8df23a4c150862e836702847a781ff1ea906be3d5821b0a7d06b620882048357255c20788010ca23a7c1758459081615a20d3cb071b562cb20cec25f11ca1ada0c6cba3166a2434662417b84f20cd20b1c5371b41057e1f283ed0c7101be2b4806f06e905762be8ad681df0c540c640bd8ab6151c7728221071e1ccc11284ed06e20ed405e807101de070c46e80ff02fa0d9c66483a7182d03be24a910f04fe196a05cc6eb05b1028605c804181de)))) (q (q (ReplayFast.packedGroup 6 0x3c05c805b0e0e220c42e91070082009404181190a622e72007c0410172016c383888310ba441c36f800f199e07cc662400f80b6010405c811b1986003c480411b80b61c1c02080b911121d4c6ab84cf023504863f587d701d74b540848257028102e607581210172049c599805b0e0e220c8838b2f1a160fc42e481338fae22044b786df1a5d049e02d80d9121a0bfc61c40b98172016c38388830fae4b5409040b981720102090c0eb01b200945b782ff15c504661d88b9c81d703ac0128ba281d7016c19580eb031904368b7888121fe220c3f58e5b0a52183c76f845303a6032425b929080eb238403a89430435036601280d9021a2e7408c805b0082047e8b788a91c46220c07f82570fd602ba08cc0d9021a2cbc06c810d00b6330c8b788830fd63c0c1b38bf2821b11ec02d40eda2de220c3f588a9074a262a06cc0d901d7016c075804081b3010406c8025122610c45d140d980b645bc44090ff11121d4c020802501da018412b8e2301b103b602d8041004a0e3c39982211c0e020c075ce230173095c030407f8dd60e9c6e1801b25821c8c08f834e80b72604020807f19a6016c2188cc680b701040758bf901da310405c8b3706be016a076c0eb17f20e9c18c807f19a619b40208731222233442e480ed166e3c0c3f683710bd62e92076c7310cda0e3c38e809108d647e40a3848305663bba075c36718820e7c02080eb166e01a402d40eb80b6310412f8e4319a101fe03f8cc7081e010403f8cc71302048403f8cc70ce2466203fc04100fe2cdc05cc025174a0c54075407f85b6334202dc0251749010608c855b00b601fc08c8559008101fe383888d00fe016c05c80ed13fa0f0c4d840ed8ab6046205cc119004a043402dc11900b602e2065cbf300f22fda02dc05b024e01fc0768c4103fe032c0838d1c825b1b7c76040ed8dbe016c76080cb804a016c03f8b6f024e10bc5d2405b8232151c08c805b0b4e049c55e86df004a1c14441910714c6032c1718ab51202172c12d826122f21604081873680b7049c0968aa5157a2adc0658343083e04642d386df0e0a22243cd88830fae0094531805b156a204411f828d0e961ec202dc11910022aec02d8ab88197009453180ed019504b62a38118824f156408cc07f10ea049c2bf812d157a046453b854b154a1e4c1bd89b08233049c2bf8119025b3d14093c02502ae01fc61b8ab3073e0cec0fb870714461584660411986de2af2066cb33121a330a03fc36700fd02e62ab800880ff0de4066807f006a002203fc0b9019a0de408c8cc7004a01fc1c68cd10cea26143ed8159045501fe1bc80b9019a04646638b37004a2e9412f8bf90dd60c4c55e83a7096a179c6b08d210fc20fd41f981a1033e06041a6807f0f89046605c80cd06f200945fc8119014205643ea90ff12ae0d440064119819a0de408c855b198104660668379116903360658025019a046441f8896823329dc2bf8bf0819b032c01280cd14c603b641f8a76819b1b7c01280cd16ba3b042ad89ea819b032c012883f0a8e2e34782810c8197049c0128b9d17e62ad446c8107144a15fc2ad8cba81730de406580b919a6049c66240b98196033409380b91ab232ea05cc0b9019a032c0938bf3156a2364083855b1449033606580b906f22af45fc8cc701da03341bb80a1020e0e9c12782b9063a0ac463640ed86f22cdc5fc831301d736fc66840cd86f222f2065c3790196334c40088bc819702e4065883f17ed032e05c88010462046205cc02506f22e8c5d28127173a00944008896815b324c03c8c9880db335405d8b3a805f1a14017403b99ca19ec673402f8cfe33aa00dc6e9074e21ea004c01b0ab2070c00d83790012228c60e40098036032c01780091536009409684db0199002600d854b0196006c0178025025a0c4c0568195007601b400480eb0fae02e435b843903b103ae1d187e11132248c09981910192165441a40b98196006c0178025025a02b40f887d70fd61e5c58b8395040502b601780cb074600ec00d83bd0fee1fe43eb87c9004a04b418986b719f2450c12b8289015a152c0e281d8815b006c3cb8b17006215840b68008805f032c107802f041224442c480ed0011019e1048910807700ec63c8bdf003603b400485610ee200ba021c51f035100ee01d80ad004a070c5ac403b815a00ec036801b008601e410b867f06a202e444c88a1004a1fac3db8adf03ba394c13b898303360e5452f4043874e0c64056803b0dce006c0ec804301da0024012856115be00bc035812f0cee0d3c7138d4e8087171c1d3803b0dce085c33f8351096a019c05c88990516340c19183d101d6010c8a440ed8a96006a056c03b003602b4076807903b2158401783a90b8e0e9c18986e707f61f9409787e10eae06c43eb87eb1a0622842cb86b7115e141c6a7825b0d0a3c22076c0ad074e085c1a8889b0f92006c2a5800907f603362b0802e815b00ec0568217019a006c373836f0ac20de4035802f178a258433b8d911a9e07dc0f8889914e60e541fc40cd81da006a056c03b003604f457980ad160623cc036801b019a0b7a056c39f015a05ba066c01b0e2a03341b58b02827b19fc34e860300da006c09e818f072a1c7403d8dd906de006c1bc8960831f063c2ac801a831f25747ba413d80361cac396818f11e2005c00489250cfe) (q (ReplayFast.packedGroup 6 0x24343838b0511061b7c403802516da095c3f587d7042900865438025025a2db2005c55d0015007e3788f48803b1e7c5f4400b80161524007801d0aae007c0128021132609cc38088830fae022c06940218016155c00f80d7003a141200fc035003b155c147801d00161524007801f0af6300c0e78ca4803f035c8b78881105a15ec64e88e317f5002e2af8557001603fc010870711061f5c012801f001d002e20185190a1e1b6436a86d1004a002c67e803d0d4a003c75b802106ce155c06980370e0e220c3eb855d0e6a1c742bd804d00ae18fc16e8e9a806f100c01e84ef02ee1964046806f080600f432c808d004a002c01b84ef0a92005428a804b0c2e023c12c86b3123603c47c682af0421023e32c85490aba06ac01b8025081647f410c829d056d0236368871102d6026c28c406f8a3244fc36586d9042236c4114400b8aae1524201803d00421c1c44187eb0fae004475b802502ae01440fe80ff04ae14646f880af0d961b5436c86a5011a000c14a8255058a46e4058800b06c1015e01284030a9201440fe80ff04ae000c037808f00ad022e07f801e809b003c2bd8505013a0d02023c0250af608945a040419732041c55840218abe00842ab855d117900862ae85490aae0d9c01081771182003c239865909d24c6c6f1800d0af620a467040218aae157439a80a1080600f475b8549001e166c4608041011a011c4bb80210a32000c28086cb0da21b5414a83d3009a01ec45d864b08ae0a7a026c08b1ea63ebc837857b029e37fc65240218aae157439a85490b36230401e800f008206e438e865b02fe18dc23780211e1a37f2023c03d0aba378c6f8807b1ea606e411740418aba1524460859b007a100c56786a51bc611a4330403d807a157400786750aae19b431b857b16820d9c17f8c48807b19c42ab866d06ce00f405d800f0af6336417f8c42807b19d42ab80250e0e220444186710806152401e800f0af6055c59c8b230b9223da005c00b0289008675a807b02e2011c00580250556378c01082ef102e267200fc57b00a1006678a8e88800b033c0668041003e00940028cfd01a603fc00c840f0ce2095c13b89570dbe1c04441888911021f5c3a990ff01de0cd4041815b009a07d2067c005019a05d406940cd800a11641588041800a018400286ff003e0094004804108560ed2020c019019a010433d80d90105033636f870111121d4c44187d70132033406786a081b320fc3be40cf81fe135c02840cd8032010609f821c803f0014328899b000a194408880e6800b00640668041003e0ddc002916f019e151c440882d001e15f406c8aa911c626d206cc041003e03348b78883019e236407f87eb071e08840de817d2581033e0028afb122a0e3c11080ed180d03360028895001e45bc44187eb12f64b02065cdb5044203e200fc0cb000a007c1b880cd22de004444187d706410336002801f00222fec8b7888121fe153434a8dc28197047c02040ad806215a200fc01f01470884399838d02622e1c8ec83c8803f01040518675001e0c3c00f818302ce231a051c00514f62b2c189916f1106220487f87eb0dbe003c6c68dc3074e24dc32f8e56808300141b8800900822ed4051810109ae10f404140a386e201040028bb50e66028c1c782211c0e020a051c371000a0c5a02ec57d001d01061b8804100b700440ab404186e21cc40028b61131214fa008c57b001f003c2b080cd00b600440208bc913fa30a40128b6f0626003c2ac805b002201045e486f5186d01061bc800e80230094051800f00ba01045ce8079174600442ac810080230174066805b16ba00442d380ac808300940204067837e0e1c174404180ba010402d8b5c80830104033805d004a2e8c571808306321022020c06700ba01040128ba305b6020a056c3a300ba2e3449882c2812f19ec0414067815a05340338385001d019e007805d0772009404b854b00cd02b602e80a302f1019e2d3805d004a0044498806680bb0174051c561001d017606580cf015a028c02e8209001e0c4c37583a302323d1c2b382570512152c649855d0389032e06580cf8146017410480d9019d02b606780a3015a017410480d984be3aba056c0a300ba082406782cb001e032c18983a31252159c3fa854b21fe064c1dd80ac8197016c067800f05fe032a02ec0cf01b2003c02e8cbb00f20bfc65f40d980ba033c051825f0656003c020819503fa0c543ea90ff0fbe2d441b7807f17e1033e06780410062016c05180d90412045412b811902522f9208cc31307461d4208ac0411f0e033a06cc0cf00ba028c1dc80411922016c5f881150626248c12087e0819f01741dc8b2d034e03340948b20819b152c00740a38146270c51388b90146270c0078a2500f20bfc51440a380a6010202ec559001d016e1b7800f80b6017406680bb01461c1c44191071a160fc442e800f019e235a066c00f0082100402e80a30576016c06c8c39004a14a45ce405d8082033402d870711061f5c007805d0232009402d800f01b22e745b788011e8a00a208cc041019a028c02d87071106217488386df03e5033606c8b0700b6183c38380c9110243fc76f81cd001e1a7422980a30d12468a051c11b0232016c06680a28237003c020897d0861046606c8025187a01041ca80b98842020a02ec05d25a9003e02080b913da) (ReplayFast.packedGroup 6 0x3947c34003800e00bc0018ecb000a0b242898250800b002c002800308220ff403b82ef004e001c0638091072a00c401780b105320bc41b085bf059d001e013802f00060ff4208800b000a00dc177855b00520b1c07982c52372094c05880b5127a0d846ba80068053000c0138547005202c403783fd016a282401d866d19f60f9c2d2804e8053002c002800308220ff401b82ef004e00bc04e870711061f5c0378035007613cc03192d50212095c07f806d085a081404786db005201d4585408f804e1cbc336800307fa01bc38a818b03121d8c5044029813a000c1fe80370052177a036c72f0cda0a5417382550d9e0f9c0b48e8b016d018e279809d00de009401a807516e500ee04e806f006a00ec5a28b0b0d3e2d1a01dc09d011e00dc04e8707110621740378025006a0bfc5b98c4d1af200a46254037817e009a014c09d000610440178027001600141fe82ef001e0a74383888100de151c6e3806c804f027401a800f004e15ec66b4027813a00d4007802700de1c1c44187eb004a00dc2bd802919aa0c544c585730a7500de01b803100c6003a013c06f013a00d40078027006200ec2bd8c4319b20bfc59c403b801e009c05582570a9a002c002829d00060ff420886470d1e4c6c05688be805f00ec01783e7005e19b43638cfb0016001437c800307fa19dc0b48995009f13cc3978081121619b43d580b7009e02d4105403b8016001437d86ff068d00be00580050df6000c1fe81a30df202741a1800900de00d437f865d00f600bc873835906ba145c86490131f6203740ea803b0256107c6168cab06060c1a01dc00b000a1be437d81390a4a0302017c02f0075018e04e80350485000e38388830fae000c01286a301fe151c02888a9013a01bc01280351e8a2dca001c003006f003c013c09d006a01bc383888121fe220c3f580bb0af6015c6214003815e3e1c2ad800b000a002405f80370e5e19b427981e1032e0f3c45381b9036e000c28c81af0f56009c14a83250d9607aa01bc09d006a030c01b809d006a01bc585802500c62b9a01bc09d0016002401a80050e0e2204037802505fe2dcc01088a901fe146400780370d961b647098c4a81872d1c04e808e817f02740378035128a23f448582ff132102be12b80af001e151c38388830fae4b5405dc09d0e0e220487f806f004a00d45b98af7172102be03782570016001438388830fae009437f800f00520cd407f836d0e1902ae38388830fae009400881fc813b018404dc2b108b1023e0378025006a036c69e8c4e80df0d9c03740638e0e220c3eb888121fe1fac031406d806a34f4616406380c64b52026c04d01a100d603680d70e0e220c3eb87eb006a03ac04787071106441c2f283f1026601b2047c00f0afa1c1c44090ff11061fac2e4836700ae2a42036c0d70e0e220c88380250762095c42e8083006a172468583f10f1a11ec0078707110243fc2be8017013a2972014c57b005100d623d803480af396c76f856f001d00d602b8707110621740368035004a074406d4057921a00d602b803500222c2201ac057004a2b74383806d11022c3c0078547006a026c2e48b0c80af00940368707110243fc02b80db073e1b7c688808280af2404383888121fe220c3f580570b4e023c031c195073e183c454852905a23b7c06480df00c61e743e1922d1a521a7c778409b8dc60bea02bc06d0e0e220487f888301361f5c01286df073e3d14688802900ae07f204dcf45167d01b6036808f0b4e02ec04d8f451491026e036857f011d01b6682866d004a01b405d85e709e6020c122867707cd01b600580090cda07a4682910700da156c27988a701560fc40f0892f032e072c0dc87ab1be244b2036c02503d201b404d8adc80db1784007857b0bd201b2056c089101102ae685894c81373d1405f4075873e01d2047c08f0e0e220c44090ff0156026c12f87eb001e15f418a8a4903be3a02055c0250e0e220487f80ab001e15f42a3809c8157017452e409d95ee298204dc02503c5023e38388830fae02ec5288b09111a1edc3f58025018a055a03ac21f089e4602037c00b0009015e12d810c809b3e1c157804d000244fc005800900ae122424682be80af1c4421f838f0792000438980a300460ba42fb820705e601d2026c3c10122084a00dc8cd00ae023c0378c0b074e3144110838f009a0c541fc87e10ab6028400d85471959023e02e8acc80af013400783b91dd60c540478cad050a1ba439288990fd6015c67f408f8a8e2332046c0a31b5a012a045c00b0ad101be1b38c5080af0804628839f0afa2b34034804d804a2eda025c00b015900f61d38c14806f003c0e080c28043003c010857b006d00d601a8c2d004a2db401e8b0504be0c5448e8c30807b00f401a8c2d185615fc54382db186100f62ac8020806b008401a80378ab230aa01acbb3075600860128b6d186a22a40108c2d006a17246184035986a1b7c0128b6d0e0e220c0108c2d0fae441c01a832d10f225bc1f88d0b186100d661a80251c462db2010cc350e0e220c3eb802516da00d401089fb021e095c0bd4035986a00844fd893f006a00dc6164035986a00d444187eb0fae00945b6890d01d62c1201bc1171be2043c21d80aa806b1c1c61a4021804230b437f803480431c1c44187d7004224fc012814316d900d60708c350042))) (q (ReplayFast.packedGroup 6 0x138c05a84bb097e0264162865d006a00ca047c00b1286440c4a34063802e153403140718cda13dc038808f169a0a1a047c553013639f4241403b8a9a152c00c854b004a00e40188069071e002c00b80a10006142c047908f1b460ad411c8e85012a41fc06d803b062a027e48e801a812b0e3c1e0903f012a054c7ea408f871e1a3404d809f1ba6431404782390f1d027e04d80e5071e000c43980710c56006c11c84a701ad023e1c783b90142000c6e990c5055a08e415a90931d5a206c032921f0f9a023c182409b874e0392047c25f007501a600b80638a960a1a030c15700c601d202dc031003100e6034809b0a96018400c40178a9600e400b811d0031005e01c801708261a8a01cc0171e2200e408980188073153400b8025013a048a00bc0250a96151c001803901fe006c2e4801706ce1534050805b1c3a01d44ba806e8103006c01e80b1019e02a41ea40398072152c285851907e2151c0088003104e055a01cc54b002e151c03a850b0a320fc42a680a10006006c2e4803906ce01bc8b58d7b0fed01a62a5801880930ed406b8d60808b03ac01280bf00d20ed2009c0771c3a0ed2002c0ab150a0e640028ee5099e0d9c1c780130ab21ccc00d837f017a161423b8003094e03942d840138ab2028c00c40058b0600942ac80130e6602ac1c780a3150a006c1cc81ed0eda08e423b8003008a001c1f48004808b006c6e7872701b215d444c4041807600f201ac3a1011a12b2009c01306fe02aa009c0ad0aae00942ac80ff0a8e1ccc1bb80a1008a170c1b3804101ea004c0b18149001e146404f80b307e202941198d0100ae03bc00180350075010639980450b86133c2ac80ff06ee02842ab80250a8e020428c86cb0da21b5436c800f162a023c069804100920ad415586351b6e0032047c5190e66170c3688e99092a443a040c0450e6615642e18057003101062c780408093029c0248e4f029e39ca024c0ff011a05540a8404586ee151c02283671161011639980ff06ee156405085b30aae151c02285190d961b4436c833f015e012405b81510102023c73640b782aa053c723808f1c9102be399855701fe011428c86d10a8e1b64365833f06ee156405085b3056a02bc0a78fff201e023c80440afa0d6416c0479064808b03fc1bb85590aae02bc0228e99003102be1bb8559014202ac0658543029e13e2056c2210157156400c4035820e08ec01a40a5890a1f8a04cc6f70a1612f425d854d11fd00262268008812f105c004409388360022047c44300110236222800881031124004406580ca002203ec4d7001101e620f800880bb01e40d540598016035202bc22100b100de02e83b500ae19dc01b8711001e15ec29f815680af01741da804d0162015c001839f0032006c0da8186806f0b2c01b801880f70e2c470405d8036015c00182db0031015e4f680188077001400d82d7015e0ed417f8367016100e61b380e0806f00f404080288033017400c80bb0072029406640198032000c02e807b006e006c012803b062a36fc05b86750dd201f402f8035073e0d9c02b407b8a8e033201cc0cd0a8e002c004800d0072006a019c0d100f600ca01cc00f0afa037417a80368067197487340198ce20334005840f0a8e255c0ed855b004a006404682b10bfe026436782b50126103c338800b001203342a3830f007216ec2da80f7006603b4082408d881e19c4300813b01cd01f637582d280c708ec031406d8af601d2026c367009a0dc41c688c30e6219bc036807d06ee023443981650782306a046c0010ec633f472c406d809a0332014c66f0052019e0488031072a014c0ab80c3073e04a47a081f111321fac0334029809a009e00880c08037006c0138395005202b401280b8803701b401480ad00360bfc05540838b1e003a00dc02700da00a4056808f0862000c007839f0af6025c2a3808d0dd2163c3928899004a1f5c47680828007000c00d40478006011a020c003008102f600180bc81df000c14b40ed800606ca050c003014103ae001830a81cb000c0a540e18006117a06ec0031ea9036e001826a801b000c00640d98006397206bc0031c01034e0018f1281a3000c7a940cf800638e2066c0031179031600189508187000c5cc40c18006312205fc00318b902ee0018ad8816f000c52c40b180062dea057c00316d102b60018c5a8157000c67b409780063382047c003133d02360018cb680ff000c5ea407780062d5203ac003168101be0018b1080db000c5a940638006300a02bc0031529013e0018b2a807b000c577403b800629ba01bc003156100d60018a828053000c007815d011a003c001815d000600a41b3803c805300d41108028806b00a4001838f032a00940418b53006a006c12f83150b4e0fe496a8d210fc222643ea8b5106ee0d9c0508c1500fe15bc8b64035800600940418027005208844008cf706ce305401e86eb071e0c541fc87e1105e22641a683bb086e0a2400686770baa19043198e17082a32dc017c52b001d00a6001801119c1009e001825c800f000c5aa867b16a5001604b83b48007003c0028957001600243838881105a220c00180250af615f40038547004e29a47158a60804f1f5c1384007800a1c1c44187d7004a09c40ab40058e0e220487f88830fd6000c0378025006a1ff402b83168007001c20680070006) (q (ReplayFast.packedGroup 6 0x4c00c81b1025e005c01540138b060cac01786e90e4a226445087d70f6e0f0c0fe8051077a00fc06487430046005c29e8ff48017005c00080150035000e000800b002a005c001867700260e8c2d680350037004450c4013800600045f3857f028e29d2005c017002a0014000800b13d22f9c00e82091d5d002e00a8017000a00041d180131436002c64e40138746005c0008013113200d43eb87971381004e00a80170026172418986eb0c0606440fc86c50ad6003a009c00117da287c65083a3001700d475e800e8013002401280a880130024005860d0026006c00080210a06003a00dc5c706261b9c43c882f0002003c29580208027006c00485c706261a2c33f86e7074600dc67c804700721fdc43c851f000200ea005c0090626002c1d19143080e004c3f087d70d6e0694019400b8012002c2e383130d0a1b9c000802100f2185442d8757003e005c014401b9b5e002634280090062002433f8685004d00260048313005a006c8a1402d87460c4c34586e70c0e00f43f687eb22b21f243fb8cf9077a0584016403d8dce1a2c004860712e20c4c197811903de37243ea81cd05fa2d443b980e90a3e203410487790aee4b02016c3a306261fb43da87eb22b21e4445087f722be038c0c880430779006e3f087d70fd6079a004c6850cfe19dc0048027005a000c00d4027800a009a004c6770cfe1a14020803d07460c4c34586e7006e450c67c86070516183402381d700721fdc3fc87d710f21f4419886b701c600fc13287a70a92485c3e08d5f1cc201941e88008807300e41de404186261a14345867f0dce19dc0208044808f00e44884041800a0e8c00b80030082271a022c01707462904020c037124500f665a800500062c9201dcdaf0d0a19fc33b8cb500062ca201cc1c91e1500de3ab87c911421fe43928dcb077900d61898899113622843eb87c90f6e0cc41998cf88067171c019825b04c2032401a825f019200cc0e68313234616341a587770b56226444d820d0fae1f2422d4035839a0c4c37584b70b1616b444c889b0fae21e43e4915f19f2053c3ba87a31e7100ce2e383a306261bac6e4819103621814488825b04be098444c81c901921f5c8af81610eea1e8c3e6928f041a0c2426a8db6800f001c0cc400380d6000a018c007189900860038020805f001c1d7402d800e313a015c00713fd00a60038a04804f001c62c40238e1e000a00dc007161500660038bca802f158400140158ab2000a006c36f0005001e1bc8002800b000402e40038032027400c8003000e0052001c01b002e001c0188003000a000401280c30102036402086e9001a00d41eb4017800e008c0128017000a000405880c302ae03647a085891132226c3f587d31e7a33fa011c03706e6012a003c005000e008c19580030036009c01482db0089009e001800f117201b2003c0270046000c000839f0056013c374801b005a01dc0038d111b22017c44c81f10e360fe2016c3e70446099a015c00304be00e2013c003062a3e1c12b809e8047005c00280010042008c00283150002008400b800300de097c19787d5105a00ba011c121105e00ba00bc019002e00cc01186750656019c0028026804700f400c8033072a005c00280010016048433a8091018e014c3f0882f11320284062802108e21ba403c807f0e4a00341cc8023001e140c296812500561b440d6807a8057006420a8033072a19d404880230df21a34023842d005a00ac09a8517065200ec27982a90375011e00c800102260c9c0f280fc807b00cc0028019002e0004007858f00a6008201dc50d07fa176c1f7814702bd00e6721801a806700e400b8033000500e60028019002e0654001800101c201bc027803900ea156c050800b0dd2024c04b803b01061c9201dc89911421f5c3f587b725aa04241688e5304b600fc08181c7044d00e60948f41080a07ec06488990fae1fac96a810905a200fc06f800b0216024c3bf928e802f005c01280370079005e01280030596005c00080c3000a02c41cf800b008201e4006801b088e00d63238e34802f0014058839f0002030c00181570af604a4153800b019207ec44c8093012e482c42e818508f2005a018c005004a0e7c0584005800a0ddc000808a802f235c00d4015804a00da009c3130dd63d1a000c54b00b6151c2a6854b003200042a58017056201cc0098087050d004e012854d0a96000401c80030016142c02a8249048e00c41f886a3002a004c01d803500670c546df801a80270fc4000800b00260abc158862b1da614d404690e2806300e42a58003002e004403040018a96016c2a5800b000200c400b8039004a018c002803b006a000c285803307e2146407f8e1d0b92006a01dc07700fa01d201ac15700fa0ed2019c06100fa0122018c54d0a9600e403487310002133c00b850b0cda03ec35c80310c8e00641c7878702d20be41db40318e6201341e283c1109a0164018809b090500c642680590aa50006012854b003200ec2a580390016005c28580310a9a1a3403880630066004c02b8493090a00d4271826f00020f1c8874035871e04da009c0390a9600cc018800b002e151c351894301fe044c009808909fe003c04c80470019004e001849f08e6006c2e48085002500ce01880390016152c00b8491092a121c2a386a30036250c0b98113011e) (ReplayFast.packedGroup 2 0x68011000200540034001800200540054001800200940078021000a002400a800302ad0026000800f02720054012802117ce055c64e86eb0012353c6c8852311420f0c019400b8002003c0108be70dd600940ab8ca3001600d46888ca0801f00541ed8015002600bc011800f0b1e431a009c583062a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44210 : (runProg 6 (evenMask 217) (s44210,get4 s44210 0) p44210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h5 h23 h24 h28 h29 h30 h46 h52 h63 h64 h84 h92 h93 h102 h106 h108 h109 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u88 := (R u24 Z1182 24)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s44210 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,Z7271,(R u1 Z5 1)⟩,⟨Z771,Z4832,Z771,Z771⟩,⟨(R u106 Z1746 106),Z5491,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2612 u122 122),Z6713,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R (R Z270 u5 5) u38 38),Z3858,(R Z7537 u52 52),(R (R Z270 u5 5) u38 38)⟩,⟨Z908,Z4963,Z908,Z908⟩,⟨(R u102 Z1898 102),(R Z5694 u117 117),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2831,Z6799,Z2831,Z2831⟩⟩,⟨⟨Z441,(R Z4238 u117 117),Z441,Z441⟩,⟨(R u24 Z1198 24),Z5220,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2083,Z5972,Z2083,Z2083⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6909,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u29 Z605 29),(R Z4644 u109 109),(R u29 Z605 29),(R u29 Z605 29)⟩,⟨(R u29 Z1461 29),Z5356,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6296,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3417,Z7104,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,Z7308,(R u65 Z28 65)⟩,⟨Z800,Z4874,Z800,Z800⟩,⟨Z1779,Z5593,Z1779,Z1779⟩,⟨Z2647,Z6732,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z321 71),Z3886,Z7612,(R u71 Z321 71)⟩,⟨Z961,Z4999,Z961,Z961⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5798 u117 117),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6824,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u106 Z486 106),Z4306,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u121 Z1270 121),(R Z5277 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2204,Z6048,Z2204,Z2204⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6941,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u46 Z661 46),Z4722,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1559,(R (R Z5393 u109 109) u117 117),Z1559,Z1559⟩,⟨(R (R Z2451 u109 109) u127 127),Z6380,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3470,Z7157,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,Z7415,(R u1 Z44 1)⟩,⟨(R u1 Z827 1),(R Z4898 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1818,(R Z5630 u109 109),Z1818,Z1818⟩,⟨(R u84 Z2696 84),Z6751,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4034 u117 117),(R Z7780 u52 52),(R u7 Z338 7)⟩,⟨(R Z1070 u93 93),Z5037,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2016 71),(R Z5821 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z6864,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z538,(R Z4438 u109 109),Z538,Z538⟩,⟨(R Z1339 u122 122),Z5296,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u108 Z2224 108),Z6124,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3322,Z7039,Z3322,Z3322⟩⟩,⟨⟨(R Z703 u110 110),Z4775,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u92 Z1638 92),(R Z5413 u117 117),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2500,Z6468,Z2500,Z2500⟩,⟨Z3522,Z7190,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z141,Z3806,Z7469,Z141⟩,⟨Z884,Z4943,Z884,Z884⟩,⟨Z1857,Z5673,Z1857,Z1857⟩,⟨Z2735,(R Z6777 u52 52),Z2735,Z2735⟩⟩,⟨⟨(R u1 Z395 1),Z4098,Z7824,(R u1 Z395 1)⟩,⟨Z1119,Z5199,Z1119,Z1119⟩,⟨(R Z2053 u38 38),(R Z5848 u117 117),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z3020 57),Z6886,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z574,Z4506,Z574,Z574⟩,⟨Z1393,Z5321,Z1393,Z1393⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6216,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3355,Z7070,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z740 71),Z4796,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),Z5451,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z6628,Z2560,Z2560⟩,⟨Z3574,Z7222,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R Z7276 u52 52),(R u1 Z16 1)⟩,⟨Z777,(R Z4841 u109 109),Z777,Z777⟩,⟨(R u106 Z1752 106),Z5496,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2629,Z6717,Z2629,Z2629⟩⟩,⟨⟨(R u102 Z288 102),Z3862,(R Z7550 u52 52),(R u102 Z288 102)⟩,⟨Z917,(R Z4983 u109 109),Z917,Z917⟩,⟨(R u102 Z1954 102),Z5699,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z2839 63),Z6805,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z461,Z4254,Z461,Z461⟩,⟨(R u24 (R (R Z1205 u20 20) u23 23) 24),Z5240,(R u24 (R (R Z1205 u20 20) u23 23) 24),(R u24 (R (R Z1205 u20 20) u23 23) 24)⟩,⟨(R Z2105 u42 42),Z5996,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u108 (R u92 Z3107 92) 108),(R Z6915 u52 52),(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R Z621 u5 5),Z4662,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5360,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R u63 Z2407 63),Z6320,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3427,Z7138,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,Z7325,(R u65 Z32 65)⟩,⟨Z806,(R Z4880 u109 109),Z806,Z806⟩,⟨(R Z1789 u3 3),(R Z5617 u109 109),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2656,Z6736,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z326 71),Z3984,Z7617,(R u71 Z326 71)⟩,⟨(R u84 Z1000 84),Z5023,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1986 7),(R Z5803 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2912,Z6849,Z2912,Z2912⟩⟩,⟨⟨Z497,(R Z4340 u109 109),Z497,Z497⟩,⟨(R Z1282 u93 93),(R Z5281 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2209,Z6072,Z2209,Z2209⟩,⟨(R u126 Z3301 126),Z6963,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z680,Z4736,Z680,Z680⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5398,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u46 Z2456 46),Z6400,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3489,(R Z7165 u52 52),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R Z7421 u52 52),(R u65 Z65 65)⟩,⟨(R u65 Z847 65),Z4924,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,Z5636,Z1831,Z1831⟩,⟨(R u84 Z2701 84),Z6757,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),Z4054,(R Z7796 u52 52),(R u24 (R u7 Z342 7) 24)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5042,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2022 71),(R (R Z5828 u109 109) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),Z6869,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z544,(R Z4454 u117 117),Z544,Z544⟩,⟨Z1358,Z5301,Z1358,Z1358⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6152,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3326,Z7045,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z710 7),Z4779,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1656 u88 88),(R Z5435 u109 109),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u57 Z2512 57),(R Z6488 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,Z7197,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3824,Z7474,(R Z163 u3 3)⟩,⟨(R u84 Z891 84),Z4947,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u108 Z1861 108),Z5677,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6784,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z402 1),Z4116,Z7834,(R u1 Z402 1)⟩,⟨(R Z1126 u88 88),Z5203,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u102 Z2059 102),Z5855,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6893,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u92 Z580 92),Z4598,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u92 Z1426 92),Z5325,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u108 Z2293 108),Z6236,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3375,Z7077,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z748 71),Z4804,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z5475,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6648 u52 52),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3589,Z7231,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R Z7290 u52 52),(R u65 Z20 65)⟩,⟨Z783,(R Z4845 u117 117),Z783,Z783⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5501,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R Z2634 u52 52),Z6723,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u102 Z293 102),Z3868,Z7598,(R u102 Z293 102)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z4987 u117 117),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u102 Z1962 102),(R Z5789 u109 109),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2858,Z6811,Z2858,Z2858⟩⟩,⟨⟨Z472,(R Z4282 u109 109),Z472,Z472⟩,⟨Z1235,Z5245,Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z6012,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3195 126),Z6920,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4684,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u126 Z1544 126),Z5384,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u63 Z2415 63),Z6340,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3437,Z7147,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,Z7377,(R u1 Z36 1)⟩,⟨Z810,(R Z4885 u117 117),Z810,Z810⟩,⟨Z1803,(R Z5621 u117 117),Z1803,Z1803⟩,⟨Z2661,Z6742,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z330 71),Z3998,(R Z7658 u52 52),(R u71 Z330 71)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z5027,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u7 Z1993 7),Z5808,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2926 u88 88),(R Z6854 u52 52),(R Z2926 u88 88),(R Z2926 u88 88)⟩⟩,⟨⟨Z509,(R Z4354 u117 117),Z509,Z509⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5287 u109 109),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2214 u44 44),Z6092,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u126 Z3305 126),(R Z6980 u52 52),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z686,(R Z4743 u109 109),Z686,Z686⟩,⟨(R (R Z1602 u93 93) u127 127),Z5403,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6424,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3500,(R Z7172 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3784,(R Z7459 u52 52),(R u65 Z69 65)⟩,⟨(R u65 Z854 65),Z4930,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5641,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u84 Z2705 84),(R Z6762 u52 52),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u71 Z362 71),Z4062,Z7802,(R u71 Z362 71)⟩,⟨Z1082,Z5048,Z1082,Z1082⟩,⟨Z2035,(R (R Z5833 u109 109) u117 117),Z2035,Z2035⟩,⟨(R u121 Z2959 121),Z6875,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z548,Z4464,Z548,Z548⟩,⟨(R Z1365 u28 28),(R Z5307 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2274 108),Z6176,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3333,Z7050,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z719 7),Z4786,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1668 1),(R Z5439 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2521 57),Z6580,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3550,Z7207,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z189,Z3828,Z7489,Z189⟩,⟨Z899,Z4953,Z899,Z899⟩,⟨Z1867,(R (R Z5683 u109 109) u117 117),Z1867,Z1867⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6788,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4206,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),Z5209,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z2069 102),(R Z5863 u117 117),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u57 Z3034 57),Z6898,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u92 Z586 92),Z4614,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5345,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u46 Z2300 46),Z6260,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3384,Z7083,Z3384,Z3384⟩⟩,⟨⟨Z758,Z4808,Z758,Z758⟩,⟨Z1712,(R Z5481 u109 109),Z1712,Z1712⟩,⟨Z2596,(R Z6668 u52 52),Z2596,Z2596⟩,⟨Z3596,Z7258,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3663,Z7295,(R u65 Z24 65)⟩,⟨Z796,Z4869,Z796,Z796⟩,⟨Z1768,Z5589,Z1768,Z1768⟩,⟨Z2642,Z6728,Z2642,Z2642⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),Z3882,Z7607,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23)⟩,⟨(R u84 Z948 84),(R Z4994 u109 109),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5793 u109 109),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R Z2876 u127 127),(R Z6816 u52 52),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u106 Z481 106),Z4294,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5252,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6032,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u126 Z3203 126),Z6934,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z654,Z4704,Z654,Z654⟩,⟨Z1553,Z5388,Z1553,Z1553⟩,⟨Z2423,Z6356,Z2423,Z2423⟩,⟨Z3445,Z7152,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3746,Z7402,(R u1 Z40 1)⟩,⟨(R u1 Z819 1),(R Z4890 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1814,(R Z5626 u109 109),Z1814,Z1814⟩,⟨Z2665,Z6747,Z2665,Z2665⟩⟩,⟨⟨Z334,(R Z4020 u109 109),Z7769,Z334⟩,⟨Z1023,(R (R Z5032 u109 109) u117 117),Z1023,Z1023⟩,⟨(R u71 Z2007 71),Z5814,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2930 u88 88),Z6860,(R Z2930 u88 88),(R Z2930 u88 88)⟩⟩,⟨⟨(R Z518 u3 3),Z4364,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u92 Z1317 92),Z5292,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u108 Z2220 108),Z6108,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3318,Z7017,Z3318,Z3318⟩⟩,⟨⟨Z695,(R Z4747 u117 117),Z695,Z695⟩,⟨Z1606,(R Z5408 u117 117),Z1606,Z1606⟩,⟨Z2489,(R Z6444 u52 52),Z2489,Z2489⟩,⟨Z3506,Z7181,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3791,Z7465,(R u71 (R u65 Z115 65) 71)⟩,⟨Z869,Z4935,Z869,Z869⟩,⟨Z1850,(R Z5647 u117 117),Z1850,Z1850⟩,⟨(R u84 Z2711 84),Z6771,(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨(R u71 Z369 71),Z4088,(R Z7817 u52 52),(R u71 Z369 71)⟩,⟨Z1108,Z5054,Z1108,Z1108⟩,⟨Z2048,Z5840,Z2048,Z2048⟩,⟨(R u121 Z2963 121),Z6882,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4490,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u92 Z1374 92),Z5315,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6200,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3341,Z7061,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z725 7),Z4792,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1675 1),(R Z5446 u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2542 121),Z6600,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,(R Z7213 u52 52),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3835,Z7505,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z904 84),Z4959,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1893 u5 5) u38 38),Z5688,(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,⟨Z2826,Z6793,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z428 65),Z4228,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),Z5215,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2073,Z5956,Z2073,Z2073⟩,⟨(R u121 Z3059 121),Z6902,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u108 Z590 108),(R Z4632 u109 109),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5349,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2310,Z6276,Z2310,Z2310⟩,⟨Z3390,Z7099,Z3390,Z3390⟩⟩,⟨⟨Z765,Z4826,Z765,Z765⟩,⟨(R u106 Z1740 106),(R Z5486 u109 109),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2607 u122 122),Z6688,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3616,Z7266,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3639,Z7272,(R u1 Z6 1)⟩,⟨Z774,Z4833,Z774,Z774⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5492,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2613,Z6714,Z2613,Z2613⟩⟩,⟨⟨(R (R Z271 u5 5) u38 38),Z3859,Z7539,(R (R Z271 u5 5) u38 38)⟩,⟨Z909,Z4964,Z909,Z909⟩,⟨(R (R Z1923 u109 109) u117 117),Z5695,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u63 Z2833 63),Z6800,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z443,(R Z4240 u117 117),Z443,Z443⟩,⟨(R u24 Z1202 24),Z5235,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u57 Z2095 57),Z5976,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6910,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u29 Z609 29),Z4650,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z5357,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2401,Z6300,Z2401,Z2401⟩,⟨Z3422,Z7106,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,Z7313,(R u65 Z29 65)⟩,⟨Z803,(R Z4876 u109 109),Z803,Z803⟩,⟨Z1782,(R Z5594 u117 117),Z1782,Z1782⟩,⟨Z2649,Z6733,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z322 71),Z3974,Z7613,(R u71 Z322 71)⟩,⟨Z969,Z5000,Z969,Z969⟩,⟨Z1977,Z5799,Z1977,Z1977⟩,⟨Z2905,Z6826,Z2905,Z2905⟩⟩,⟨⟨Z487,Z4308,Z487,Z487⟩,⟨(R u121 Z1271 121),Z5278,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2206,Z6052,Z2206,Z2206⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6943,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z663,Z4724,Z663,Z663⟩,⟨(R u63 Z1560 63),(R Z5394 u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2452 u127 127),Z6384,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3471,Z7158,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,Z7416,(R u1 Z45 1)⟩,⟨(R u65 Z840 65),(R Z4899 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,Z5632,Z1819,Z1819⟩,⟨Z2697,Z6752,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z339 7),(R Z4036 u117 117),(R Z7785 u52 52),(R u7 Z339 7)⟩,⟨(R Z1072 u117 117),(R Z5038 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2018 71),(R (R Z5824 u109 109) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),Z6866,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z540,Z4442,Z540,Z540⟩,⟨Z1341,Z5298,Z1341,Z1341⟩,⟨Z2233,Z6136,Z2233,Z2233⟩,⟨Z3323,Z7040,Z3323,Z3323⟩⟩,⟨⟨(R Z704 u110 110),(R Z4776 u109 109),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u92 Z1639 92),Z5415,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R Z2504 u110 110),Z6472,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3524,Z7193,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z156,Z3809,Z7471,Z156⟩,⟨(R Z885 u20 20),(R Z4944 u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u108 Z1858 108),Z5674,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6779,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z396 1),Z4102,(R Z7825 u52 52),(R u1 Z396 1)⟩,⟨(R Z1123 u88 88),(R Z5200 u109 109),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2054 u38 38),Z5850,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u57 Z3021 57),Z6888,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u92 Z575 92),Z4508,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 Z1421 92),Z5322,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u108 Z2285 108),Z6224,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3357,Z7074,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z742 71),Z4797,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z5452,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2570,Z6632,Z2570,Z2570⟩,⟨Z3575,Z7224,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,Z7278,(R u1 Z17 1)⟩,⟨Z779,Z4842,Z779,Z779⟩,⟨(R u106 Z1753 106),Z5497,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2631,Z6718,Z2631,Z2631⟩⟩,⟨⟨(R u102 Z289 102),Z3863,Z7551,(R u102 Z289 102)⟩,⟨Z932,Z4984,Z932,Z932⟩,⟨(R u102 Z1956 102),(R Z5702 u117 117),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2842 63),Z6806,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z462 u42 42),Z4256,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u24 (R Z1206 u23 23) 24),Z5241,(R u24 (R Z1206 u23 23) 24),(R u24 (R Z1206 u23 23) 24)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6000,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u108 Z3114 108),Z6916,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z626,Z4666,Z626,Z626⟩,⟨(R u126 Z1539 126),Z5361,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u63 Z2409 63),Z6324,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3428,Z7140,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3697,Z7334,(R u65 Z33 65)⟩,⟨Z807,(R Z4881 u109 109),Z807,Z807⟩,⟨(R Z1790 u3 3),Z5618,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2658,Z6739,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z327 71),Z3986,Z7624,(R u71 Z327 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z5024,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u7 Z1987 7),Z5804,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2916,Z6850,Z2916,Z2916⟩⟩,⟨⟨Z499,Z4342,Z499,Z499⟩,⟨Z1288,Z5283,Z1288,Z1288⟩,⟨(R Z2210 u44 44),Z6076,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3302 126),Z6964,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z681,Z4738,Z681,Z681⟩,⟨Z1584,(R Z5399 u117 117),Z1584,Z1584⟩,⟨(R u46 Z2458 46),Z6404,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3491,Z7166,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,Z7427,(R u65 Z66 65)⟩,⟨(R u65 Z849 65),Z4925,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5638,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u84 Z2702 84),Z6758,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u7 Z343 7),Z4056,Z7798,(R u7 Z343 7)⟩,⟨Z1076,(R Z5043 u117 117),Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R Z5829 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),Z6871,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z545,(R Z4456 u117 117),Z545,Z545⟩,⟨Z1361,(R Z5303 u117 117),Z1361,Z1361⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6160,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3327,Z7046,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z713 7),(R Z4780 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z5436,Z1659,Z1659⟩,⟨(R u57 Z2515 57),Z6492,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3546,Z7199,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3825,(R Z7481 u52 52),(R (R Z164 u3 3) u20 20)⟩,⟨(R u84 Z892 84),(R Z4948 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u108 Z1862 108),Z5678,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u126 Z2809 126),Z6785,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4190,(R Z7846 u52 52),(R u1 Z405 1)⟩,⟨Z1127,(R Z5204 u117 117),Z1127,Z1127⟩,⟨Z2061,(R Z5857 u117 117),Z2061,Z2061⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6894,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u108 Z581 108),Z4602,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u92 Z1427 92),Z5340,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u46 Z2296 46),Z6240,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3376,Z7079,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z749 71),(R Z4805 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z5476,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6652,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3591,Z7232,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R Z7292 u52 52),(R u65 Z21 65)⟩,⟨Z787,Z4846,Z787,Z787⟩,⟨(R u106 Z1758 106),(R Z5503 u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2635 u52 52),Z6724,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z294,Z3875,Z7600,Z294⟩,⟨(R (R Z943 u3 3) u23 23),Z4988,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u102 Z1963 102),(R Z5790 u109 109),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6812,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4284 u109 109),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u57 Z1239 57),Z5249,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6020,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u126 Z3197 126),Z6925,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4686,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u126 Z1545 126),Z5385,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u63 Z2417 63),(R Z6344 u52 52),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3439,Z7149,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,Z7378,(R u1 Z37 1)⟩,⟨Z811,Z4886,Z811,Z811⟩,⟨Z1805,Z5622,Z1805,Z1805⟩,⟨Z2662,Z6743,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z331 71),Z4002,Z7659,(R u71 Z331 71)⟩,⟨(R u84 Z1012 84),(R Z5029 u109 109),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1995 7),Z5809,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2927 u88 88),Z6856,(R Z2927 u88 88),(R Z2927 u88 88)⟩⟩,⟨⟨Z512,(R Z4356 u117 117),Z512,Z512⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5288 u109 109) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2216 108),(R Z6096 u52 52),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u126 Z3306 126),Z7002,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z689,Z4744,Z689,Z689⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5404 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u108 Z2485 108),Z6428,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3501,Z7173,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3786,Z7461,(R u65 Z70 65)⟩,⟨(R u65 Z856 65),Z4932,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1845,(R Z5643 u117 117),Z1845,Z1845⟩,⟨(R u84 Z2707 84),Z6763,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z364 71),Z4064,(R Z7806 u52 52),(R u71 Z364 71)⟩,⟨(R u24 Z1088 24),Z5049,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2036,(R Z5835 u109 109),Z2036,Z2036⟩,⟨(R u121 Z2960 121),(R Z6876 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z551,Z4478,Z551,Z551⟩,⟨(R u92 Z1370 92),(R Z5308 u117 117),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u108 Z2275 108),Z6180,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3335,(R Z7051 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z720 7),Z4787,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1669 1),Z5440,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2524 57),Z6584,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3551,Z7208,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3829,Z7493,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z901 84),Z4954,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1871,(R Z5684 u109 109),Z1871,Z1871⟩,⟨(R u126 Z2816 126),Z6790,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4218,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),Z5210,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z2070 102),(R Z5864 u117 117),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z3046 121),(R Z6899 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4622 u109 109),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5346,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u46 Z2302 46),Z6264,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3385,Z7088,Z3385,Z3385⟩⟩,⟨⟨Z759,(R Z4809 u117 117),Z759,Z759⟩,⟨Z1715,(R Z5482 u109 109),Z1715,Z1715⟩,⟨Z2598,Z6672,Z2598,Z2598⟩,⟨Z3613,Z7262,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,Z7299,(R u65 Z25 65)⟩,⟨Z797,Z4870,Z797,Z797⟩,⟨Z1770,(R Z5590 u109 109),Z1770,Z1770⟩,⟨Z2643,(R Z6729 u52 52),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z318 71),Z3883,Z7609,(R u71 Z318 71)⟩,⟨(R u84 Z950 84),Z4995,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5794 u109 109),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6821,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4298 u117 117),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u57 Z1250 57),(R Z5254 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2189,Z6036,Z2189,Z2189⟩,⟨(R u126 Z3208 126),Z6938,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4710 u117 117),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u29 Z1554 29),(R Z5390 u109 109),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6368,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3446,Z7153,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3752,Z7403,(R u1 Z41 1)⟩,⟨(R u1 Z821 1),Z4892,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1815,(R Z5627 u109 109),Z1815,Z1815⟩,⟨Z2693,Z6748,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z335 7),Z4022,Z7771,(R u7 Z335 7)⟩,⟨(R u29 Z1032 29),(R Z5033 u109 109),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u71 Z2010 71),(R Z5817 u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),(R Z6861 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z519 u3 3),Z4422,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u92 Z1325 92),Z5293,(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u108 Z2221 108),Z6112,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3319,(R Z7020 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R Z700 u110 110),Z4749,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u24 Z1614 24),Z5409,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u108 Z2497 108),Z6448,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3517,Z7183,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3792,(R Z7466 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z873,Z4937,Z873,Z873⟩,⟨Z1851,(R Z5648 u117 117),Z1851,Z1851⟩,⟨(R u84 Z2712 84),Z6772,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z387,(R Z4092 u109 109),Z7818,Z387⟩,⟨Z1109,Z5193,Z1109,Z1109⟩,⟨Z2049,Z5841,Z2049,Z2049⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6883 u52 52),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4494,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u92 Z1375 92),Z5318,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6204,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3351,Z7065,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z733 71),Z4793,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1677 1),Z5447,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2547 121),Z6604,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,Z7218,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z247,Z3837,(R Z7510 u52 52),Z247⟩,⟨(R u84 Z905 84),Z4960,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1894 u5 5) u38 38),(R Z5689 u117 117),(R (R Z1894 u5 5) u38 38),(R (R Z1894 u5 5) u38 38)⟩,⟨(R u63 Z2827 63),Z6794,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4230,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1177 u88 88),Z5216,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2074,Z5960,Z2074,Z2074⟩,⟨(R u121 Z3060 121),Z6903,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u108 (R u92 Z591 92) 108),(R (R Z4634 u109 109) u117 117),(R u108 (R u92 Z591 92) 108),(R u108 (R u92 Z591 92) 108)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5350,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6284,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3412,Z7100,Z3412,Z3412⟩⟩,⟨⟨Z768,Z4829,Z768,Z768⟩,⟨Z1741,Z5488,Z1741,Z1741⟩,⟨(R Z2608 u122 122),(R Z6704 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3619,Z7267,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,Z7273,(R u1 Z7 1)⟩,⟨Z775,(R Z4834 u117 117),Z775,Z775⟩,⟨(R u102 Z1750 102),Z5494,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2625,Z6715,Z2625,Z2625⟩⟩,⟨⟨(R u102 Z286 102),Z3860,Z7541,(R u102 Z286 102)⟩,⟨Z910,Z4979,Z910,Z910⟩,⟨(R u102 Z1951 102),Z5696,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u63 Z2836 63),Z6801,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z446,Z4246,Z446,Z446⟩,⟨(R u24 (R (R Z1203 u20 20) u23 23) 24),Z5238,(R u24 (R (R Z1203 u20 20) u23 23) 24),(R u24 (R (R Z1203 u20 20) u23 23) 24)⟩,⟨(R u57 Z2097 57),Z5980,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6912,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u29 Z615 29),Z4654,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5358,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2402,Z6304,Z2402,Z2402⟩,⟨Z3424,Z7109,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,Z7320,(R u65 Z30 65)⟩,⟨Z804,(R Z4877 u109 109),Z804,Z804⟩,⟨(R Z1787 u3 3),Z5595,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2651,Z6734,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z324 71),Z3976,Z7615,(R u71 Z324 71)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5021 u109 109),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u7 Z1981 7),Z5800,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2909,(R Z6827 u52 52),Z2909,Z2909⟩⟩,⟨⟨Z493,Z4322,Z493,Z493⟩,⟨(R u121 Z1276 121),Z5279,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6056,Z2207,Z2207⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6944 u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u46 Z665 46),Z4734,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u63 Z1563 63),(R Z5395 u109 109),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6392,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3472,Z7162,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,Z7418,(R u65 Z62 65)⟩,⟨(R u65 Z843 65),Z4901,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,Z5633,Z1822,Z1822⟩,⟨Z2698,Z6755,Z2698,Z2698⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),Z4038,(R Z7789 u52 52),(R u24 (R u7 Z340 7) 24)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5039,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2019 71),(R Z5825 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6867 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z541,Z4448,Z541,Z541⟩,⟨Z1352,(R Z5299 u117 117),Z1352,Z1352⟩,⟨Z2241,Z6144,Z2241,Z2241⟩,⟨Z3324,Z7041,Z3324,Z3324⟩⟩,⟨⟨Z705,Z4777,Z705,Z705⟩,⟨(R u92 Z1644 92),Z5431,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2507,Z6476,Z2507,Z2507⟩,⟨Z3530,Z7194,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z159,Z3821,(R Z7472 u52 52),Z159⟩,⟨(R Z887 u20 20),Z4945,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u108 Z1859 108),Z5675,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6780,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4108 u117 117),(R Z7830 u52 52),(R u1 Z398 1)⟩,⟨(R Z1124 u88 88),Z5201,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2055,(R Z5853 u117 117),Z2055,Z2055⟩,⟨(R u57 Z3022 57),Z6889,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z577,(R Z4590 u109 109),Z577,Z577⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5323 u117 117),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u108 Z2287 108),(R Z6228 u52 52),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3372,Z7075,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z745 71),Z4800,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z5473 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6636,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3578,(R Z7225 u52 52),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3651,Z7284,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z780,Z4843,Z780,Z780⟩,⟨Z1754,(R Z5499 u117 117),Z1754,Z1754⟩,⟨Z2632,Z6719,Z2632,Z2632⟩⟩,⟨⟨(R u102 Z291 102),Z3864,Z7558,(R u102 Z291 102)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z4985,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u102 Z1957 102),(R Z5703 u117 117),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2848 u23 23),Z6809,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R Z465 u42 42),Z4266,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u24 (R (R Z1207 u20 20) u23 23) 24),(R Z5243 u117 117),(R u24 (R (R Z1207 u20 20) u23 23) 24),(R u24 (R (R Z1207 u20 20) u23 23) 24)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6004,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u108 (R u92 Z3116 92) 108),Z6917,(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R Z646 u93 93),Z4668,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u126 Z1541 126),(R Z5382 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u63 Z2411 63),Z6328,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3433,Z7145,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,Z7336,(R u65 Z34 65)⟩,⟨Z808,Z4883,Z808,Z808⟩,⟨(R Z1791 u3 3),Z5619,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2659,Z6740,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z328 71),Z3990,Z7653,(R u71 Z328 71)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z5025 u117 117),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u7 Z1990 7),Z5805,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2921,Z6851,Z2921,Z2921⟩⟩,⟨⟨Z500,Z4344,Z500,Z500⟩,⟨Z1296,(R Z5285 u109 109),Z1296,Z1296⟩,⟨(R Z2212 u44 44),Z6080,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3303 126),(R Z6969 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z683,Z4739,Z683,Z683⟩,⟨(R Z1600 u93 93),Z5400,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2463,Z6416,Z2463,Z2463⟩,⟨Z3495,(R Z7170 u52 52),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R Z7432 u52 52),(R u65 Z67 65)⟩,⟨(R u65 Z851 65),Z4928,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5639 u117 117),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2703,Z6759,Z2703,Z2703⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),Z4058,Z7800,(R u24 (R u7 Z344 7) 24)⟩,⟨(R u24 Z1077 24),Z5045,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2024,(R Z5830 u109 109),Z2024,Z2024⟩,⟨(R u121 Z2957 121),(R Z6872 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z546,Z4458,Z546,Z546⟩,⟨(R Z1363 u28 28),Z5304,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6168,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3328,Z7047,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z714 7),Z4782,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),Z5437,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2516 57),Z6572,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3547,(R Z7200 u52 52),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),Z3826,(R Z7486 u52 52),(R (R Z166 u3 3) u20 20)⟩,⟨(R u84 Z894 84),Z4949,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1863,(R Z5680 u109 109),Z1863,Z1863⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6786,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4192,(R Z7852 u52 52),(R u65 Z415 65)⟩,⟨(R Z1128 u88 88),Z5205,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u102 Z2067 102),(R Z5858 u117 117),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u57 Z3032 57),Z6895,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z583,Z4604,Z583,Z583⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5343,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u46 Z2297 46),Z6244,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3378,(R Z7080 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z751 71),Z4806,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R Z5477 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6656,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3593,Z7235,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3658,Z7293,(R u65 Z22 65)⟩,⟨Z788,Z4847,Z788,Z788⟩,⟨Z1765,(R Z5504 u117 117),Z1765,Z1765⟩,⟨(R Z2637 u52 52),Z6725,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3880,(R Z7603 u52 52),(R u7 Z304 7)⟩,⟨(R u84 Z945 84),Z4989,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1966 102),(R Z5791 u109 109),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6813,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u106 Z476 106),Z4286,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5250 u109 109),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6024 u52 52),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u126 Z3199 126),Z6932,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z652,Z4698,Z652,Z652⟩,⟨(R u126 Z1546 126),(R Z5386 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u63 Z2418 63),Z6348,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3441,(R Z7150 u52 52),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3742,Z7380,(R u1 Z38 1)⟩,⟨(R u1 Z814 1),Z4887,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,Z5623,Z1808,Z1808⟩,⟨Z2663,Z6745,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z332 71),Z4014,(R Z7665 u52 52),(R u71 Z332 71)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z5030 u109 109),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u7 Z1996 7),(R Z5811 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2928 u88 88),Z6857,(R Z2928 u88 88),(R Z2928 u88 88)⟩⟩,⟨⟨(R Z514 u3 3),Z4358,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5289 u109 109),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2217 108),Z6100,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3315 u127 127),(R Z7007 u52 52),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z690,Z4745,Z690,Z690⟩,⟨(R Z1604 u127 127),Z5405,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u108 Z2486 108),Z6432,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3503,Z7176,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3787,Z7462,(R u65 Z71 65)⟩,⟨Z859,(R Z4933 u117 117),Z859,Z859⟩,⟨(R u108 Z1846 108),Z5644,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u84 Z2708 84),Z6764,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u71 Z365 71),Z4074,Z7809,(R u71 Z365 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5051 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2038,Z5838,Z2038,Z2038⟩,⟨(R u121 Z2961 121),Z6877,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z557,(R Z4482 u109 109),Z557,Z557⟩,⟨(R u92 Z1372 92),Z5310,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u108 Z2276 108),Z6184,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3337,Z7052,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z722 7),Z4790,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z5441,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),Z6592,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,Z7210,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3830,Z7494,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z902 84),Z4957,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1885,(R Z5685 u109 109),Z1885,Z1885⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6791 u52 52),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4224 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),Z5213,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u102 Z2071 102),Z5866,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z3047 121),Z6900,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u108 (R u92 Z588 92) 108),(R Z4624 u109 109),(R u108 (R u92 Z588 92) 108),(R u108 (R u92 Z588 92) 108)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5347,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u46 Z2304 46),Z6268,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3386,Z7090,Z3386,Z3386⟩⟩,⟨⟨Z762,Z4810,Z762,Z762⟩,⟨Z1728,(R (R Z5484 u109 109) u117 117),Z1728,Z1728⟩,⟨Z2602,Z6680,Z2602,Z2602⟩,⟨Z3614,(R Z7263 u52 52),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3666,Z7300,(R u65 Z26 65)⟩,⟨Z798,Z4871,Z798,Z798⟩,⟨Z1771,Z5591,Z1771,Z1771⟩,⟨Z2645,Z6730,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z319 71),Z3884,(R Z7610 u52 52),(R u71 Z319 71)⟩,⟨(R u84 Z952 84),Z4996,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5796,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2878,Z6822,Z2878,Z2878⟩⟩,⟨⟨(R u106 Z484 106),(R Z4300 u117 117),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z5255,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2200,Z6040,Z2200,Z2200⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6939,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z657,(R Z4714 u117 117),Z657,Z657⟩,⟨(R u29 Z1556 29),(R Z5391 u109 109),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2449 u109 109),Z6372,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3447,Z7155,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3754,Z7404,(R u1 Z42 1)⟩,⟨(R u1 Z823 1),(R Z4894 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1816,(R (R Z5628 u109 109) u117 117),Z1816,Z1816⟩,⟨Z2694,Z6749,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z336 7),Z4026,(R Z7774 u52 52),(R u7 Z336 7)⟩,⟨(R u29 Z1041 29),(R Z5034 u109 109),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u71 Z2012 71),(R (R Z5819 u109 109) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2941 57),Z6862,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z526,Z4434,Z526,Z526⟩,⟨(R u92 Z1326 92),(R Z5294 u117 117),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u108 Z2222 108),Z6116,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3320,Z7037,Z3320,Z3320⟩⟩,⟨⟨(R Z701 u110 110),Z4768,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5410,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2498 108),Z6460,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3519,Z7188,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3803,Z7467,(R u71 (R u65 Z126 65) 71)⟩,⟨Z881,Z4939,Z881,Z881⟩,⟨(R u108 Z1852 108),Z5650,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2713,Z6774,Z2713,Z2713⟩⟩,⟨⟨(R u1 Z389 1),Z4094,Z7820,(R u1 Z389 1)⟩,⟨Z1110,Z5195,Z1110,Z1110⟩,⟨Z2050,Z5845,Z2050,Z2050⟩,⟨Z3018,Z6884,Z3018,Z3018⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4498 u117 117),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u92 Z1377 92),(R Z5319 u109 109),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6208,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3352,Z7068,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z736 71),Z4794,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),Z5448,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z6612,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,Z7219,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3841,Z7532,(R Z268 u5 5)⟩,⟨(R u84 Z906 84),Z4961,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1895 u5 5) u38 38),Z5690,(R (R Z1895 u5 5) u38 38),(R (R Z1895 u5 5) u38 38)⟩,⟨Z2828,Z6797,Z2828,Z2828⟩⟩,⟨⟨Z436,Z4232,Z436,Z436⟩,⟨(R u24 Z1196 24),Z5217,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2076,Z5964,Z2076,Z2076⟩,⟨(R Z3069 u127 127),Z6904,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z599,(R (R Z4636 u109 109) u117 117),Z599,Z599⟩,⟨(R u92 Z1443 92),Z5354,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6288 u52 52),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3413,Z7101,Z3413,Z3413⟩⟩,⟨⟨Z769,(R Z4830 u109 109),Z769,Z769⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5489,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R Z2610 u122 122),Z6708,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3620,Z7269,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3644,Z7275,(R u1 Z15 1)⟩,⟨Z776,Z4836,Z776,Z776⟩,⟨(R u102 Z1751 102),(R Z5495 u117 117),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2626,Z6716,Z2626,Z2626⟩⟩,⟨⟨Z287,Z3861,Z7547,Z287⟩,⟨Z915,Z4982,Z915,Z915⟩,⟨(R u102 Z1953 102),(R Z5698 u117 117),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2837,(R Z6804 u52 52),Z2837,Z2837⟩⟩,⟨⟨Z452,Z4248,Z452,Z452⟩,⟨(R u24 (R (R Z1204 u20 20) u23 23) 24),(R Z5239 u109 109),(R u24 (R (R Z1204 u20 20) u23 23) 24),(R u24 (R (R Z1204 u20 20) u23 23) 24)⟩,⟨(R u57 Z2099 57),Z5984,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6914,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u29 Z618 29),(R Z4658 u117 117),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5359 u117 117),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u63 Z2404 63),Z6316,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3425,Z7110,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,Z7324,(R u65 Z31 65)⟩,⟨Z805,(R (R Z4879 u109 109) u117 117),Z805,Z805⟩,⟨(R Z1788 u3 3),Z5596,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2655,Z6735,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z325 71),Z3982,(R Z7616 u52 52),(R u71 Z325 71)⟩,⟨(R u84 Z999 84),Z5022,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1984 7),Z5802,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2910,Z6848,Z2910,Z2910⟩⟩,⟨⟨Z496,Z4334,Z496,Z496⟩,⟨(R u121 Z1277 121),Z5280,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2208,Z6068,Z2208,Z2208⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6959,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z679,Z4735,Z679,Z679⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5397,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2454,(R Z6396 u52 52),Z2454,Z2454⟩,⟨Z3488,Z7164,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3775,Z7420,(R u65 Z63 65)⟩,⟨(R u65 Z845 65),Z4922,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,(R Z5634 u117 117),Z1825,Z1825⟩,⟨(R u84 Z2699 84),Z6756,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u7 Z341 7),Z4042,(R Z7794 u52 52),(R u7 Z341 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5040,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2021 71),(R Z5826 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2954 121),Z6868,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z543,Z4450,Z543,Z543⟩,⟨Z1355,Z5300,Z1355,Z1355⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6148,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3325,Z7044,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z707 7),Z4778,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u92 Z1651 92),Z5434,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u57 Z2509 57),Z6484,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,Z7195,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3823,Z7473,(R (R Z162 u3 3) u20 20)⟩,⟨(R Z888 u20 20),Z4946,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1860,(R Z5676 u117 117),Z1860,Z1860⟩,⟨(R (R Z2743 u54 54) u61 61),Z6781,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z401 1),Z4114,(R Z7832 u52 52),(R u1 Z401 1)⟩,⟨(R Z1125 u88 88),Z5202,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u102 Z2058 102),Z5854,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6892,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u108 Z579 108),Z4594,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5324,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u108 Z2288 108),Z6232,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3373,Z7076,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z746 71),Z4801,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),Z5474,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6644,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3579,Z7230,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R Z7285 u52 52),(R u65 Z19 65)⟩,⟨Z782,Z4844,Z782,Z782⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5500,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2633,Z6722,Z2633,Z2633⟩⟩,⟨⟨(R u102 Z292 102),Z3866,(R Z7559 u52 52),(R u102 Z292 102)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z4986,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u102 Z1960 102),Z5705,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2857,Z6810,Z2857,Z2857⟩⟩,⟨⟨(R u106 Z470 106),Z4278,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u24 (R Z1208 u20 20) 24),Z5244,(R u24 (R Z1208 u20 20) 24),(R u24 (R Z1208 u20 20) 24)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6008,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u108 (R u92 Z3117 92) 108),Z6918,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4682,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u126 Z1542 126),Z5383,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u63 Z2413 63),Z6332,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3434,Z7146,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3718,Z7370,Z35⟩,⟨Z809,Z4884,Z809,Z809⟩,⟨Z1794,Z5620,Z1794,Z1794⟩,⟨Z2660,Z6741,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z329 71),Z3992,Z7654,(R u71 Z329 71)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z5026,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u7 Z1992 7),(R Z5807 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2925,Z6853,Z2925,Z2925⟩⟩,⟨⟨Z503,Z4350,Z503,Z503⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5286 u109 109),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2213 u44 44),Z6084,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3304 126),Z6973,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z684,Z4742,Z684,Z684⟩,⟨(R (R Z1601 u93 93) u127 127),Z5401,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u46 Z2469 46),Z6420,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3498,Z7171,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,Z7454,(R u65 Z68 65)⟩,⟨(R u65 Z853 65),(R Z4929 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5640,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2704,Z6761,Z2704,Z2704⟩⟩,⟨⟨(R u71 Z361 71),Z4060,(R Z7801 u52 52),(R u71 Z361 71)⟩,⟨(R u24 Z1079 24),(R Z5047 u117 117),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2030,(R (R Z5832 u109 109) u117 117),Z2030,Z2030⟩,⟨(R u121 Z2958 121),Z6873,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z547,Z4462,Z547,Z547⟩,⟨(R Z1364 u28 28),Z5305,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2273 108),Z6172,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3331,Z7048,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z716 7),Z4784,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z5438,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z6576,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3548,Z7203,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3827,Z7487,(R u84 Z183 84)⟩,⟨Z897,Z4950,Z897,Z897⟩,⟨(R u108 Z1864 108),(R Z5681 u109 109),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u126 Z2813 126),Z6787,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4196,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),Z5206,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z2068 102),Z5860,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u57 Z3033 57),Z6896,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u92 Z584 92),Z4610,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5344 u109 109),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u46 Z2299 46),Z6248,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3382,Z7081,Z3382,Z3382⟩⟩,⟨⟨Z754,Z4807,Z754,Z754⟩,⟨Z1706,Z5479,Z1706,Z1706⟩,⟨Z2589,Z6664,Z2589,Z2589⟩,⟨Z3594,Z7257,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,Z7294,(R u65 Z23 65)⟩,⟨Z794,(R Z4868 u109 109),Z794,Z794⟩,⟨Z1767,Z5506,Z1767,Z1767⟩,⟨Z2640,Z6726,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z306 7),Z3881,Z7605,(R u7 Z306 7)⟩,⟨(R u84 Z947 84),Z4993,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u102 Z1969 102),(R (R Z5792 u109 109) u117 117),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6815,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u106 Z479 106),Z4288,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u57 Z1245 57),Z5251,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6028,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u126 Z3201 126),Z6933,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z653,Z4702,Z653,Z653⟩,⟨(R Z1547 u93 93),Z5387,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u63 Z2420 63),Z6352,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3443,Z7151,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3743,Z7398,(R u1 Z39 1)⟩,⟨(R u1 Z817 1),Z4889,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1813,(R Z5625 u109 109),Z1813,Z1813⟩,⟨Z2664,(R Z6746 u52 52),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z333 71),(R Z4018 u109 109),(R Z7671 u52 52),(R u71 Z333 71)⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z5031 u109 109),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R u7 Z1997 7),(R Z5812 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2929 u88 88),Z6858,(R Z2929 u88 88),(R Z2929 u88 88)⟩⟩,⟨⟨(R Z515 u3 3),Z4362,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u92 Z1316 92),(R Z5290 u109 109),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u108 Z2219 108),Z6104,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3317,Z7011,Z3317,Z3317⟩⟩,⟨⟨Z692,Z4746,Z692,Z692⟩,⟨(R (R Z1605 u93 93) u127 127),Z5406,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u108 Z2487 108),Z6440,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3505,Z7180,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z87,Z3789,Z7463,Z87⟩,⟨Z864,Z4934,Z864,Z864⟩,⟨(R u108 Z1849 108),Z5645,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u84 Z2710 84),Z6766,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u71 Z367 71),Z4086,(R Z7810 u52 52),(R u71 Z367 71)⟩,⟨Z1107,(R Z5052 u117 117),Z1107,Z1107⟩,⟨Z2047,(R Z5839 u117 117),Z2047,Z2047⟩,⟨(R u121 Z2962 121),(R Z6881 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4486,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u92 Z1373 92),Z5314,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6188,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3339,Z7056,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z723 7),(R Z4791 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1674 1),Z5445,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2541 121),(R Z6596 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,Z7212,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3833,Z7503,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z903 84),(R Z4958 u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1888,Z5687,Z1888,Z1888⟩,⟨Z2825,Z6792,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),Z4226,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),(R Z5214 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u102 Z2072 102),(R Z5869 u117 117),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z3058 121),Z6901,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u92 Z589 92),(R Z4630 u109 109),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5348 u117 117),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2308,Z6272,Z2308,Z2308⟩,⟨Z3388,Z7095,Z3388,Z3388⟩⟩,⟨⟨Z764,Z4811,Z764,Z764⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5485 u109 109),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2605,(R Z6684 u52 52),Z2605,Z2605⟩,⟨Z3615,Z7265,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3668,Z7304,(R u65 Z27 65)⟩,⟨Z799,(R Z4872 u117 117),Z799,Z799⟩,⟨Z1773,Z5592,Z1773,Z1773⟩,⟨Z2646,Z6731,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z320 71),Z3885,Z7611,(R u71 Z320 71)⟩,⟨Z958,(R Z4998 u117 117),Z958,Z958⟩,⟨(R (R u102 Z1975 102) u110 110),Z5797,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u24 Z2888 24),Z6823,(R u24 Z2888 24),(R u24 Z2888 24)⟩⟩,⟨⟨(R u106 Z485 106),Z4302,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u121 Z1265 121),Z5256,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2202,Z6044,Z2202,Z2202⟩,⟨(R u63 Z3231 63),Z6940,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4716 u117 117),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5392 u109 109),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6376,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3469,(R Z7156 u52 52),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,Z7406,(R u1 Z43 1)⟩,⟨(R u1 Z825 1),Z4896,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1817,(R Z5629 u109 109),Z1817,Z1817⟩,⟨Z2695,Z6750,Z2695,Z2695⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),Z4030,Z7777,(R u24 (R u7 Z337 7) 24)⟩,⟨(R (R Z1046 u5 5) u23 23),Z5036,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u71 Z2013 71),(R Z5820 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),Z6863,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z535,Z4436,Z535,Z535⟩,⟨(R u92 Z1328 92),Z5295,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u108 Z2223 108),Z6120,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3321,Z7038,Z3321,Z3321⟩⟩,⟨⟨(R Z702 u110 110),Z4772,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u92 Z1633 92),(R Z5412 u117 117),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u108 Z2499 108),Z6464,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3521,Z7189,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3805,Z7468,(R u71 (R u65 Z127 65) 71)⟩,⟨Z882,Z4940,Z882,Z882⟩,⟨(R u108 Z1853 108),(R Z5672 u109 109),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2732,Z6776,Z2732,Z2732⟩⟩,⟨⟨(R u1 Z392 1),Z4096,(R Z7821 u52 52),(R u1 Z392 1)⟩,⟨Z1112,Z5196,Z1112,Z1112⟩,⟨(R Z2052 u38 38),(R Z5847 u117 117),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6885,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z573,Z4502,Z573,Z573⟩,⟨Z1384,Z5320,Z1384,Z1384⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6212,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3353,Z7069,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z739 71),(R Z4795 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),Z5449,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2556 u117 117),Z6620,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3572,Z7220,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z3854,Z7534,(R (R Z269 u5 5) u38 38)⟩,⟨Z907,(R Z4962 u117 117),Z907,Z907⟩,⟨(R Z1897 u5 5),Z5691,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u63 Z2830 63),Z6798,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z440,Z4234,Z440,Z440⟩,⟨(R u24 Z1197 24),(R Z5218 u117 117),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2081,Z5968,Z2081,Z2081⟩,⟨Z3071,Z6905,Z3071,Z3071⟩⟩,⟨⟨(R u29 Z602 29),(R Z4642 u109 109),(R u29 Z602 29),(R u29 Z602 29)⟩,⟨(R u29 Z1458 29),(R Z5355 u109 109),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6292,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3415,Z7102,Z3415,Z3415⟩⟩,⟨⟨Z770,Z4831,Z770,Z770⟩,⟨(R u102 Z1744 102),(R Z5490 u117 117),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2611 u122 122),(R Z6712 u52 52),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3632,(R Z7270 u52 52),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44210 ok44210)
