import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s25470 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116557292945492) (lf 90117) (lf 90117)) (node (lf 26941055131661) (lf 1035922479409578028) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544200348022960848916) (lf 1071957875511640072) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3260681) (lf 972870984980430890) (lf 3260681) (lf 3260681))) (node (node (lf 1122438) (lf 126455380754476) (lf 1122438) (lf 1122438)) (node (lf 20669939732) (lf 1035953265466703944) (lf 20669939732) (lf 20669939732)) (node (lf 12913288357382309134366) (lf 7305766414088694906892) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3522869)) (node (node (lf 954848892909928580) (lf 1144000075715117084) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819292335) (lf 738671711003901972) (lf 12819292335) (lf 12819292335)) (node (lf 66527500738601) (lf 693636812966674454) (lf 66527500738601) (lf 66527500738601)) (lf 3457387)) (node (node (lf 2617548835) (lf 1026926274868150312) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 6124994647185017716744) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121147479) (lf 972886377069330464) (lf 8121147479) (lf 8121147479)) (lf 16644104312))) (node (node (node (lf 1138823) (lf 1026940568519524363) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 954863183674900534) (lf 130303739076749) (lf 130303739076749)) (node (lf 47834326425623) (lf 8191327221019652587528) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326229) (lf 107764488405060) (lf 3326229) (lf 3326229))) (node (node (lf 85771370446980) (lf 119859653066816) (lf 85771370446980) (lf 85771370446980)) (node (lf 135802102669479) (lf 8486484175180238897236) (lf 135802102669479) (lf 135802102669479)) (node (lf 15369789635) (lf 7969687075554907602964) (lf 15369789635) (lf 15369789635)) (lf 3293511)) (node (node (lf 10404368998033136959498) (lf 8412580074508629049372) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115557171377) (lf 1103489672254357546) (lf 106115557171377) (lf 106115557171377)) (node (lf 893029) (lf 792716004769005590) (lf 893029) (lf 893029)) (lf 3449251)) (node (node (lf 6778331173) (lf 136347495612456) (lf 6778331173) (lf 6778331173)) (node (lf 12101460469257547055112) (lf 7453178234893030866952) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 66528440295513) (lf 7453277329477995986980) (lf 66528440295513) (lf 66528440295513)) (lf 94560953106443))) (node (node (node (lf 1409392645) (lf 1144050653250650123) (lf 1409392645) (lf 1409392645)) (node (lf 7449468967) (lf 954868679756546112) (lf 7449468967) (lf 7449468967)) (node (lf 104576584825608357357961290) (lf 7453151215494289850380) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522845) (lf 7969885260326791331908) (lf 3522845) (lf 3522845))) (node (node (lf 1140957193) (lf 139652204838996) (lf 1140957193) (lf 1140957193)) (node (lf 12685041819) (lf 1144034160575987798) (lf 12685041819) (lf 12685041819)) (node (lf 1099008066820260004) (lf 828753600833699860) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490133)) (node (node (lf 86322065875085) (lf 85769021210652) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 1103512763877933126) (lf 15235326147) (lf 15235326147)) (node (lf 1958125) (lf 765696601867157530) (lf 1958125) (lf 1958125)) (lf 3441023)) (node (node (lf 56628540203047) (lf 9150404810258172526636) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495254456089526284) (lf 7969732104954111623176) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 2007277) (lf 891802893152731172) (lf 2007277) (lf 2007277)) (lf 94567060389932))) (node (node (node (lf 1105927) (lf 12214255656) (lf 1105927) (lf 1105927)) (node (lf 11215841098488869093392) (lf 1116998268758081600) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6241869909) (lf 747674506507845644) (lf 6241869909) (lf 6241869909)) (node (lf 3326251) (lf 1071967769371410506) (lf 3326251) (lf 3326251))) (node (node (lf 10403111059) (lf 15435907174) (lf 10403111059) (lf 10403111059)) (node (lf 12684992669) (lf 9372063008604333998182) (lf 12684992669) (lf 12684992669)) (node (lf 135805726941351) (lf 7453367392674450538516) (lf 135805726941351) (lf 135805726941351)) (lf 3342687)) (node (node (lf 6375596059) (lf 9372062967922403770396) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 630578721601978376) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023669) (lf 90166933094432) (lf 2023669) (lf 2023669)) (lf 14228185172)) (node (node (lf 26940786663433) (lf 954857686116761644) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916739) (lf 7453250292487068925960) (lf 14295916739) (lf 14295916739)) (node (lf 140204243271870) (lf 7305793449980110340134) (lf 140204243271870) (lf 140204243271870)) (lf 981890277923356683)))) (node (node (node (node (lf 155659) (lf 1026937272601968724) (lf 155659) (lf 155659)) (node (lf 11068532859376786292772) (lf 9372062976718496792620) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 117112149942421) (lf 7305793433487435923464) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 7969876242132420296752) (lf 3195149) (lf 3195149))) (node (node (lf 352267) (lf 12214403126) (lf 352267) (lf 352267)) (node (lf 30239992635415) (lf 126450951569480) (lf 30239992635415) (lf 30239992635415)) (node (lf 17114587295) (lf 8191246158425383026700) (lf 17114587295) (lf 17114587295)) (lf 3244351)) (node (node (lf 10256777031044682629126) (lf 774704903586414620) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 17114325151) (lf 134703462531104) (lf 17114325151) (lf 17114325151)) (node (lf 13282196222757233557544) (lf 82470351667222) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3285391)) (node (node (lf 11476967587) (lf 125351037042728) (lf 11476967587) (lf 11476967587)) (node (lf 126457193447558) (lf 7231799291609604079624) (lf 126457193447558) (lf 126457193447558)) (node (lf 8523800631) (lf 118754235842592) (lf 8523800631) (lf 8523800631)) (lf 85771235426332))) (node (node (node (lf 1204363) (lf 1144034160575987723) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486540) (lf 1116992771199778870) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511432038939215151174) (lf 1071931485487693832) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277079) (lf 1071965575314260038) (lf 3277079) (lf 3277079))) (node (node (lf 253969) (lf 14630469704) (lf 253969) (lf 253969)) (node (lf 9076653869361651925142) (lf 1026937270387376212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1035953273856082082) (lf 765693303332274196) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3457353)) (node (node (lf 120407060603027) (lf 1026906483658915868) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115624272048) (lf 108864000188486) (lf 106115624272048) (lf 106115624272048)) (node (lf 1941677) (lf 101165136936982) (lf 1941677) (lf 1941677)) (lf 3187075)) (node (node (lf 125905692565637) (lf 1117012562409111592) (lf 125905692565637) (lf 125905692565637)) (node (lf 7181295691) (lf 792708304429383688) (lf 7181295691) (lf 7181295691)) (node (lf 206716307046488) (lf 882806693040783396) (lf 206716307046488) (lf 206716307046488)) (lf 119852807553035))) (node (node (node (lf 4630683653) (lf 100066027552796) (lf 4630683653) (lf 4630683653)) (node (lf 12819243183) (lf 954868679890862144) (lf 12819243183) (lf 12819243183)) (node (lf 104576584825607806998102042) (lf 8781316788803793485836) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277089) (lf 972885278631592004) (lf 3277089) (lf 3277089))) (node (node (lf 3288473609) (lf 868438) (lf 3288473609) (lf 3288473609)) (node (lf 12819194011) (lf 126450951569494) (lf 12819194011) (lf 12819194011)) (node (lf 1892455) (lf 7305676346494193844244) (lf 1892455) (lf 1892455)) (lf 3178841)) (node (node (lf 990878240020267148) (lf 8486484144393913319452) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161633475) (lf 5534653800828964536328) (lf 14161633475) (lf 14161633475)) (node (lf 15973843120) (lf 7305649328194964455450) (lf 15973843120) (lf 15973843120)) (lf 1105931)) (node (node (lf 88859811120685952352403462) (lf 954857684640268332) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 6494001586253917896712) (lf 6375989323) (lf 6375989323)) (node (lf 1810621) (lf 828759099599880230) (lf 1810621) (lf 1810621)) (lf 1035922479140667399))) (node (node (node (lf 581639) (lf 14630469672) (lf 581639) (lf 581639)) (node (lf 12953460911) (lf 1035944469373550664) (lf 12953460911) (lf 12953460911)) (node (lf 6241820701) (lf 999876089398689804) (lf 6241820701) (lf 6241820701)) (lf 3457325)) (node (node (lf 14161240211) (lf 17046683754) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956079) (lf 134702523547656) (lf 69823350956079) (lf 69823350956079)) (node (lf 1108016365720846502) (lf 7969885233938512265236) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424613)) (node (node (lf 10671579287) (lf 94563771711528) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276495052932) (lf 6051198663690790535176) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023651) (lf 909820588183601184) (lf 2023651) (lf 2023651)) (lf 704523)) (node (node (lf 57727649128485) (lf 94565114232876) (lf 57727649128485) (lf 57727649128485)) (node (lf 981901281160872082) (lf 828759097586614280) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3195139) (lf 7969885243834116915238) (lf 3195139) (lf 3195139)) (lf 1116998270033264704)))) (node (node (node (node (lf 548883) (lf 119856096297046) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 981884780365283382) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002018649834406084) (lf 882780300735184904) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162383) (lf 972874283515314224) (lf 3162383) (lf 3162383))) (node (node (lf 1400971) (lf 125356540198966) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503578646) (lf 139646433312840) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827033) (lf 828744804740546580) (lf 1827033) (lf 1827033)) (lf 3440961)) (node (node (lf 86871553228934) (lf 9150359765465805717532) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 1103490771363348516) (lf 1581121) (lf 1581121)) (node (lf 109412288176133265261609002) (lf 7010501420816051503126) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3359091)) (node (node (lf 12013854883) (lf 116554004594728) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745223) (lf 8191029983444245594120) (lf 57730333745223) (lf 57730333745223)) (node (lf 17114800375) (lf 7305658340891777351716) (lf 17114800375) (lf 17114800375)) (lf 85767678558219))) (node (node (node (lf 1597587) (lf 1117018059967332363) (lf 1597587) (lf 1597587)) (node (lf 3288719403) (lf 9150566945342316298294) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882121) (lf 6051198665889813790732) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244315) (lf 118759604682840) (lf 3244315) (lf 3244315))) (node (node (lf 647199) (lf 16643981384) (lf 647199) (lf 647199)) (node (lf 136902151184567) (lf 9371981933915436531796) (lf 136902151184567) (lf 136902151184567)) (node (lf 57731139018789) (lf 81370840039444) (lf 57731139018789) (lf 57731139018789)) (lf 3440973)) (node (node (lf 8043492070650799079562) (lf 8043735265026314502172) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 1103492972534120516) (lf 5033730115) (lf 5033730115)) (node (lf 69826438324271) (lf 7453376400973216923670) (lf 69826438324271) (lf 69826438324271)) (lf 3416479)) (node (node (lf 125355399856260) (lf 1144040757645852712) (lf 125355399856260) (lf 125355399856260)) (node (lf 119860392116362) (lf 972852292208558088) (lf 119860392116362) (lf 119860392116362)) (node (lf 1121531563521802424) (lf 101166076461092) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 126453166161960))) (node (node (node (lf 11074084997) (lf 10469687324) (lf 11074084997) (lf 11074084997)) (node (lf 16040452267) (lf 954868681233039424) (lf 16040452267) (lf 16040452267)) (node (lf 122610245066955) (lf 675616916899020812) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227943) (lf 8781560015069509140550) (lf 3227943) (lf 3227943))) (node (node (lf 1812111379) (lf 126458467762266) (lf 1812111379) (lf 1812111379)) (node (lf 104466222497946) (lf 1026940568922259546) (lf 104466222497946) (lf 104466222497946)) (node (lf 61029808136231) (lf 891813891221798932) (lf 61029808136231) (lf 61029808136231)) (lf 3391835)) (node (node (lf 990895282651824268) (lf 8486529180390187106332) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4899512387) (lf 6272523563778688778248) (lf 4899512387) (lf 4899512387)) (node (lf 974899) (lf 972878684917268506) (lf 974899) (lf 974899)) (lf 1105960)) (node (node (lf 819750800901554310) (lf 1035922479140896812) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449862223) (lf 7453232278088559411208) (lf 7449862223) (lf 7449862223)) (node (lf 69826438225983) (lf 855785095410728998) (lf 69826438225983) (lf 69826438225983)) (lf 1116987273641295883))) (node (node (node (lf 1630343) (lf 16643981352) (lf 1630343) (lf 1630343)) (node (lf 450611) (lf 119852807929928) (lf 450611) (lf 450611)) (node (lf 14832853149) (lf 7453223273088327909388) (lf 14832853149) (lf 14832853149)) (lf 3211569)) (node (node (lf 5704491029) (lf 85766739132444) (lf 5704491029) (lf 5704491029)) (node (lf 12953575607) (lf 134699302060040) (lf 12953575607) (lf 12953575607)) (node (lf 9076870067985174806694) (lf 8191264177221939052564) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359079)) (node (node (lf 14966579351) (lf 94565113888808) (lf 14966579351) (lf 14966579351)) (node (lf 47833655337027) (lf 7305577260705321746440) (lf 47833655337027) (lf 47833655337027)) (node (lf 1859763) (lf 118759604551712) (lf 1859763) (lf 1859763)) (lf 15301927012)) (node (node (lf 10994466657705893576714) (lf 8486484153190006341676) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 51132995624981) (lf 792708308187611144) (lf 51132995624981) (lf 51132995624981)) (node (lf 3293443) (lf 972868785957175334) (lf 3293443) (lf 3293443)) (lf 116557561364552)))) (node (node (node (node (lf 1138821) (lf 136348502523990) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 954863182332723254) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834291348) (lf 891787499989942280) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326223) (lf 104465953521726) (lf 3326223) (lf 3326223))) (node (node (lf 3020136461) (lf 139650191573046) (lf 3020136461) (lf 3020136461)) (node (lf 101717107957911) (lf 1035944469373567060) (lf 101717107957911) (lf 101717107957911)) (node (lf 6913040483) (lf 6125012668180596998164) (lf 6913040483) (lf 6913040483)) (lf 3162439)) (node (node (lf 1269787) (lf 8412535038512355262492) (lf 1269787) (lf 1269787)) (node (lf 175926222913568) (lf 134702523793446) (lf 175926222913568) (lf 175926222913568)) (node (lf 1941613) (lf 828753600967917590) (lf 1941613) (lf 1941613)) (lf 3252619)) (node (node (lf 2751766563) (lf 116555346772008) (lf 2751766563) (lf 2751766563)) (node (lf 48933166948361) (lf 6125012661583527231496) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114783927) (lf 828755800930730020) (lf 17114783927) (lf 17114783927)) (lf 1035913685531148316))) (node (node (node (lf 872488965) (lf 1117019160754192486) (lf 872488965) (lf 872488965)) (node (lf 3154468903) (lf 9371981917422762115126) (lf 3154468903) (lf 3154468903)) (node (lf 16711885013) (lf 828743704692031500) (lf 16711885013) (lf 16711885013)) (node (lf 3391773) (lf 7969876249829001691198) (lf 3391773) (lf 3391773))) (node (node (lf 1302663) (lf 125358553464916) (lf 1302663) (lf 1302663)) (node (lf 16644513974) (lf 1026940568519524438) (lf 16644513974) (lf 16644513974)) (node (lf 13134568224772871192612) (lf 7231862348601457147924) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3375445)) (node (node (lf 15944730714125) (lf 9150539909450900865052) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644359235) (lf 1103512763743715396) (lf 6644359235) (lf 6644359235)) (node (lf 17114718439) (lf 909809595080851478) (lf 17114718439) (lf 17114718439)) (lf 3539325)) (node (node (lf 30239724216359) (lf 819749695953223724) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241738821) (lf 6493992579054663139336) (lf 6241738821) (lf 6241738821)) (node (lf 1007707) (lf 8191210142822503530532) (lf 1007707) (lf 1007707)) (lf 139646432772107))) (node (node (node (lf 13221601413) (lf 10469851164) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 1116998268757917760) (lf 1450033) (lf 1450033)) (node (lf 999920078253867162) (lf 7305604284502109274124) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162411) (lf 999907975907491910) (lf 3162411) (lf 3162411))) (node (node (lf 3422740499) (lf 126459138850916) (lf 3422740499) (lf 3422740499)) (node (lf 1548461) (lf 9372063002007264231514) (lf 1548461) (lf 1548461)) (node (lf 131407143526599) (lf 7305766418486741418004) (lf 131407143526599) (lf 131407143526599)) (lf 3539291)) (node (node (lf 4228128799) (lf 1035913683316555804) (lf 4228128799) (lf 4228128799)) (node (lf 55531042054213) (lf 7305541231908302716936) (lf 55531042054213) (lf 55531042054213)) (node (lf 811091) (lf 101166075904032) (lf 811091) (lf 811091)) (lf 12214919222)) (node (node (lf 8486322024707295297670) (lf 954857684774584364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5704933443) (lf 8781397851398063046664) (lf 5704933443) (lf 5704933443)) (node (lf 140204310388959) (lf 972878685722574886) (lf 140204310388959) (lf 140204310388959)) (lf 1026920777309929483))) (node (node (node (lf 79791760605864921497911300) (lf 116559775957036) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12282388627) (lf 1026940568519524424) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 891813890684928012) (lf 1826911) (lf 1826911)) (lf 3391797)) (node (node (lf 85771907383428) (lf 1026906483658653724) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691372703) (lf 1103466580496564236) (lf 106115691372703) (lf 106115691372703)) (node (lf 66527500755017) (lf 999880488116797460) (lf 66527500755017) (lf 66527500755017)) (lf 3342697)) (node (node (lf 1297054836638056464) (lf 954863182198259752) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 56630687899719) (lf 666607518621007880) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007269) (lf 891820483057057824) (lf 2007269) (lf 2007269)) (lf 15435874315)) (node (node (lf 11611234467) (lf 8486529189186280128556) (lf 11611234467) (lf 11611234467)) (node (lf 51132995510293) (lf 909828288926007304) (lf 51132995510293) (lf 51132995510293)) (node (lf 3383707) (lf 101166479114282) (lf 3383707) (lf 3383707)) (lf 119856096297032))))) (node (node (node (node (node (lf 155653) (lf 116554004594699) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 9150620983040286703660) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544200349672429617172) (lf 7231979435594699227144) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3293449) (lf 909828291610361904) (lf 3293449) (lf 3293449))) (node (node (lf 1138699) (lf 11543593004) (lf 1138699) (lf 1138699)) (node (lf 169328146415636) (lf 125351439925320) (lf 169328146415636) (lf 169328146415636)) (node (lf 105785658223678075989245982) (lf 7305793435686459179020) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3359031)) (node (node (lf 116558702747780) (lf 6715389547731715719196) (lf 116558702747780) (lf 116558702747780)) (node (lf 12819292319) (lf 1103489670912180246) (lf 12819292319) (lf 12819292319)) (node (lf 57731139051561) (lf 738672804677025814) (lf 57731139051561) (lf 57731139051561)) (lf 3506539)) (node (node (lf 2885984291) (lf 116553870278696) (lf 2885984291) (lf 2885984291)) (node (lf 13356253318) (lf 6272568599774962565128) (lf 13356253318) (lf 13356253318)) (node (lf 8121147447) (lf 999907975236206624) (lf 8121147447) (lf 8121147447)) (lf 16643981323))) (node (node (node (lf 1204359) (lf 119853881704459) (lf 1204359) (lf 1204359)) (node (lf 6936768500368374268044) (lf 9150539923744552026166) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232641372183) (lf 972852293282758664) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 909835988728627270) (lf 3162391) (lf 3162391))) (node (node (lf 94567463469188) (lf 125357211287616) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015642841255) (lf 981901274113589332) (lf 105015642841255) (lf 105015642841255)) (node (lf 15369789603) (lf 693635713455046676) (lf 15369789603) (lf 15369789603)) (lf 3342663)) (node (node (lf 10671595675) (lf 954848888547246108) (lf 10671595675) (lf 10671595675)) (node (lf 869299194305118384) (lf 134701583761450) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693613) (lf 891813891356016662) (lf 7315693613) (lf 7315693613)) (lf 3473785)) (node (node (lf 6778363941) (lf 1026940568519524392) (lf 6778363941) (lf 6778363941)) (node (lf 12101532535098123517960) (lf 7969687068957837836296) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1693419988264484952) (lf 7969786163542802956324) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 94567328481320))) (node (node (node (lf 2483134469) (lf 1144050654123114616) (lf 2483134469) (lf 2483134469)) (node (lf 7449600047) (lf 105558888218688) (lf 7449600047) (lf 7449600047)) (node (lf 104576584825608357357961242) (lf 7969660049559096819724) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178785) (lf 8191246189211708604484) (lf 3178785) (lf 3178785))) (node (node (lf 2214731789) (lf 14630469718) (lf 2214731789) (lf 2214731789)) (node (lf 12684976283) (lf 125351439925334) (lf 12684976283) (lf 12684976283)) (node (lf 1099004218327990436) (lf 7305658332095684329492) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539285)) (node (node (lf 103914386186389) (lf 1116978477548617756) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624729795) (lf 134704670769240) (lf 13624729795) (lf 13624729795)) (node (lf 16040960177) (lf 891797393312579610) (lf 16040960177) (lf 16040960177)) (lf 3473791)) (node (node (lf 88858040197222780681601030) (lf 9371765739143089799212) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124504285399777292) (lf 8191093033839028895752) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 2007229) (lf 972867686445547556) (lf 2007229) (lf 2007229)) (lf 981879282806915083))) (node (node (node (lf 73735) (lf 589864) (lf 73735) (lf 73735)) (node (lf 11215908654132681342992) (lf 116554004594760) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 761947) (lf 765688905285763084) (lf 761947) (lf 761947)) (node (lf 3375405) (lf 999917871512141912) (lf 3375405) (lf 3375405))) (node (node (lf 12013723795) (lf 136354877866086) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 1144050653250650218) (lf 1564735) (lf 1564735)) (node (lf 131407143297191) (lf 7969876226739257507860) (lf 131407143297191) (lf 131407143297191)) (lf 3514795)) (node (node (lf 4228112407) (lf 819749693805658152) (lf 4228112407) (lf 4228112407)) (node (lf 125358554259650) (lf 5534689829625983565832) (lf 125358554259650) (lf 125358554259650)) (node (lf 2007267) (lf 101166210138144) (lf 2007267) (lf 2007267)) (lf 14227767307)) (node (node (lf 57727649128487) (lf 9150539918246993887276) (lf 57727649128487) (lf 57727649128487)) (node (lf 14295916691) (lf 7969759126551875895304) (lf 14295916691) (lf 14295916691)) (node (lf 140204243140798) (lf 7969876236634862157862) (lf 140204243140798) (lf 140204243140798)) (lf 1026926274868150283)))) (node (node (node (node (lf 286731) (lf 116555346771979) (lf 286731) (lf 286731)) (node (lf 11068532857727317475340) (lf 7822284278442500816950) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510599237781) (lf 7453367386077380771848) (lf 121510599237781) (lf 121510599237781)) (node (lf 3244301) (lf 882802290967740464) (lf 3244301) (lf 3244301))) (node (node (lf 614411) (lf 116560447045686) (lf 614411) (lf 614411)) (node (lf 34638307581975) (lf 1117019159478976584) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202699612319) (lf 891789699013197836) (lf 140202699612319) (lf 140202699612319)) (lf 3309887)) (node (node (lf 10256777044239291965446) (lf 8412490002516081475612) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 140200551833775) (lf 1103473179177041956) (lf 140200551833775) (lf 140200551833775)) (node (lf 59930564976683) (lf 6125057705276382412822) (lf 59930564976683) (lf 59930564976683)) (lf 3309935)) (node (node (lf 12013838499) (lf 126450682888232) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 7305586267904576503816) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798679) (lf 122052770775072) (lf 7986798679) (lf 7986798679)) (lf 774704900767711243))) (node (node (node (lf 1335435) (lf 1035953267949748324) (lf 1335435) (lf 1335435)) (node (lf 8707709974640019669132) (lf 1144014369366655030) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1777753) (lf 5534689831825006821388) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 972888582535184458) (lf 3293463) (lf 3293463))) (node (node (lf 385041) (lf 15301640264) (lf 385041) (lf 385041)) (node (lf 9076626847213796245654) (lf 9150611997831264501844) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1876069) (lf 101165002129428) (lf 1876069) (lf 1876069)) (lf 3490121)) (node (node (lf 14698127515) (lf 1035913683047874588) (lf 14698127515) (lf 14698127515)) (node (lf 106115490054320) (lf 16443179112) (lf 106115490054320) (lf 106115490054320)) (node (lf 15906676909) (lf 7305766419586253045782) (lf 15906676909) (lf 15906676909)) (lf 3219847)) (node (node (lf 94569074278532) (lf 1035953265466703912) (lf 94569074278532) (lf 94569074278532)) (node (lf 7181393995) (lf 882780298318970888) (lf 7181393995) (lf 7181393995)) (node (lf 136905775325369) (lf 891813892295540772) (lf 136905775325369) (lf 136905775325369)) (lf 125351036780555))) (node (node (node (lf 4630814725) (lf 105563585773596) (lf 4630814725) (lf 4630814725)) (node (lf 16040468655) (lf 8043735284817523802176) (lf 16040468655) (lf 16040468655)) (node (lf 122610379350171) (lf 675616912067182604) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293473) (lf 8781623064364780814404) (lf 3293473) (lf 3293473))) (node (node (lf 3288604689) (lf 16643981398) (lf 3288604689) (lf 3288604689)) (node (lf 12013887643) (lf 1144040757645852758) (lf 12013887643) (lf 12013887643)) (node (lf 61029942616135) (lf 765693307493105684) (lf 61029942616135) (lf 61029942616135)) (lf 3227993)) (node (node (lf 990895282651873428) (lf 981870487788011548) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15235375299) (lf 5682227753418909384712) (lf 15235375299) (lf 15235375299)) (node (lf 1007735) (lf 828753601236353050) (lf 1007735) (lf 1007735)) (lf 10470088732)) (node (node (lf 100617059360931) (lf 94563771940908) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449731147) (lf 828753600028393480) (lf 7449731147) (lf 7449731147)) (node (lf 134156258083004) (lf 7305703377987562766374) (lf 134156258083004) (lf 134156258083004)) (lf 1035922481624170540))) (node (node (node (lf 1122439) (lf 15301640232) (lf 1122439) (lf 1122439)) (node (lf 12953460909) (lf 116555346772040) (lf 12953460909) (lf 12953460909)) (node (lf 761885) (lf 6272631652368769122316) (lf 761885) (lf 761885)) (lf 3506477)) (node (node (lf 7748434236364146507923) (lf 139654620758136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956063) (lf 1103489669972656136) (lf 69823350956063) (lf 69823350956063)) (node (lf 1071983720075411622) (lf 8191246162823429537812) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3457381)) (node (node (lf 12819095707) (lf 981879282806915112) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276495052932) (lf 6124985639985762959368) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023635) (lf 891809487940616224) (lf 2023635) (lf 2023635)) (lf 1138774)) (node (node (lf 57727112224777) (lf 1116987273641639980) (lf 57727112224777) (lf 57727112224777)) (node (lf 1744981) (lf 7305703361494888349704) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 891803992664358950) (lf 3227907) (lf 3227907)) (lf 1144019866924613643)))) (node (node (node (node (lf 548899) (lf 125353654517846) (lf 548899) (lf 548899)) (node (lf 103915460059301) (lf 1026920777310076982) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002018649834406036) (lf 7453376393276635529224) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244303) (lf 891817192172601406) (lf 3244303) (lf 3244303))) (node (node (lf 1663115) (lf 126456051843126) (lf 1663115) (lf 1663115)) (node (lf 11437512780695877238806) (lf 1144050653250650184) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810649) (lf 7305586274501646270484) (lf 1810649) (lf 1810649)) (lf 3522881)) (node (node (lf 100065692762246) (lf 9371720694350722990108) (lf 100065692762246) (lf 100065692762246)) (node (lf 35738356162593) (lf 1103492970386636836) (lf 35738356162593) (lf 35738356162593)) (node (lf 109412288176133265261412394) (lf 7305649325995941199894) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3391859)) (node (node (lf 15235080355) (lf 981901273039798312) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 675614717875765256) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712130791) (lf 7453232293481722200100) (lf 16712130791) (lf 16712130791)) (lf 981870486713761803))) (node (node (node (lf 1597603) (lf 1117018061242564708) (lf 1597603) (lf 1597603)) (node (lf 3288719399) (lf 8486529194683838267446) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865737) (lf 6124985642184786214924) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277083) (lf 1071975470918910040) (lf 3277083) (lf 3277083))) (node (node (lf 81605370723245044590002182) (lf 17046683720) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12886417590) (lf 1117009263874359380) (lf 12886417590) (lf 12886417590)) (node (lf 13134568226422340206660) (lf 1071938082556870676) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3457357)) (node (node (lf 1286173) (lf 8412670146501176623132) (lf 1286173) (lf 1286173)) (node (lf 5570601027) (lf 1103500669115629636) (lf 5570601027) (lf 5570601027)) (node (lf 13503516619794991923246) (lf 7969885235038023893014) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3441021)) (node (node (lf 1026915284114751620) (lf 136347495776296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13624688778) (lf 74773770272776) (lf 13624688778) (lf 13624688778)) (node (lf 136905573990584) (lf 1071957877390688292) (lf 136905573990584) (lf 136905573990584)) (lf 136348502523944))) (node (node (node (lf 13221568645) (lf 119857237147676) (lf 13221568645) (lf 13221568645)) (node (lf 12819226791) (lf 9371900858127027437632) (lf 12819226791) (lf 12819226791)) (node (lf 122610245066907) (lf 6125012663782550487052) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 8191327255104513048646) (lf 3260711) (lf 3260711))) (node (node (lf 3422724115) (lf 14630600794) (lf 3422724115) (lf 3422724115)) (node (lf 103366039781530) (lf 9150621008329054142554) (lf 103366039781530) (lf 103366039781530)) (node (lf 108203214782563847118798918) (lf 909828289731313684) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440987)) (node (node (lf 1302559) (lf 1026906484061798428) (lf 1302559) (lf 1302559)) (node (lf 6778560579) (lf 6493884492663606050824) (lf 6778560579) (lf 6778560579)) (node (lf 1007715) (lf 101165405372442) (lf 1007715) (lf 1007715)) (lf 1138728)) (node (node (lf 1035923583015338118) (lf 94565114118188) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 7969741112153366380552) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902529118) (lf 882806693175001126) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 1116987274916986924))) (node (node (node (lf 1122313) (lf 17046683688) (lf 1122313) (lf 1122313)) (node (lf 417811) (lf 125351037157448) (lf 417811) (lf 417811)) (node (lf 1810645) (lf 828753600296828940) (lf 1810645) (lf 1810645)) (lf 3244337)) (node (node (lf 10182981046450943836164) (lf 954848888546983964) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953575599) (lf 74775045931016) (lf 12953575599) (lf 12953575599)) (node (lf 66527500755045) (lf 909808495569223700) (lf 66527500755045) (lf 66527500755045)) (lf 3424615)) (node (node (lf 14966841503) (lf 1116987273641295912) (lf 14966841503) (lf 14966841503)) (node (lf 56629748359235) (lf 7453151213295266594824) (lf 56629748359235) (lf 56629748359235)) (node (lf 1728691) (lf 122058139484192) (lf 1728691) (lf 1728691)) (lf 15301640203)) (node (node (lf 90068884478223274941366282) (lf 981879283881033772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51133264076869) (lf 855785093397463048) (lf 51133264076869) (lf 51133264076869)) (node (lf 3318163) (lf 999890383721447462) (lf 3318163) (lf 3318163)) (lf 9060401224)))) (node (node (node (node (lf 1204357) (lf 136347495612427) (lf 1204357) (lf 1204357)) (node (lf 103915728511117) (lf 8043735279319965663286) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232775721031) (lf 8781541966586139164680) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195157) (lf 891820490707484740) (lf 3195157) (lf 3195157))) (node (node (lf 80999653353768227677749252) (lf 12885491776) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015777091751) (lf 116555346788436) (lf 105015777091751) (lf 105015777091751)) (node (lf 7181475939) (lf 6272586620770541846548) (lf 7181475939) (lf 7181475939)) (lf 3211591)) (node (node (lf 10404098780955983101962) (lf 8486322014807327686684) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691421881) (lf 1103490771497566246) (lf 106115691421881) (lf 106115691421881)) (node (lf 7315742821) (lf 7305658333195195957270) (lf 7315742821) (lf 7315742821)) (lf 3375481)) (node (node (lf 6778298403) (lf 1144030862041055272) (lf 6778298403) (lf 6778298403)) (node (lf 57729259970569) (lf 6272586614173472079880) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781943) (lf 7453250307880231714852) (lf 16577781943) (lf 16577781943)) (lf 85769020735499))) (node (node (node (lf 1409359877) (lf 136347495776267) (lf 1409359877) (lf 1409359877)) (node (lf 4228243499) (lf 1116992771199942710) (lf 4228243499) (lf 4228243499)) (node (lf 16644776148) (lf 7010429357724455305228) (lf 16644776148) (lf 16644776148)) (node (lf 3440925) (lf 7969885257028256448574) (lf 3440925) (lf 3440925))) (node (node (lf 1433735) (lf 126458065109076) (lf 1433735) (lf 1433735)) (node (lf 16644571321) (lf 1035947767908483158) (lf 16644571321) (lf 16644571321)) (node (lf 13134568226422339960868) (lf 7305649324896429572116) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3391829)) (node (node (lf 18143888187405) (lf 9371900838335818137628) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 1103500669249847366) (lf 13356277955) (lf 13356277955)) (node (lf 16040911023) (lf 972859989864153110) (lf 16040911023) (lf 16040911023)) (lf 3359103)) (node (node (lf 56628540153895) (lf 8043600165833586163756) (lf 56628540153895) (lf 56628540153895)) (node (lf 5033730061) (lf 828752500516749320) (lf 5033730061) (lf 5033730061)) (node (lf 1007709) (lf 855774096133701668) (lf 1007709) (lf 1007709)) (lf 864785690750451723))) (node (node (node (lf 11074183301) (lf 136349911810076) (lf 11074183301) (lf 11074183301)) (node (lf 35737416605737) (lf 8486484164185122619456) (lf 35737416605737) (lf 35737416605737)) (node (lf 999920078253801626) (lf 7453178237092054122508) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195179) (lf 1071965570348154950) (lf 3195179) (lf 3195179))) (node (node (lf 10134659219) (lf 15301689444) (lf 10134659219) (lf 10134659219)) (node (lf 1548445) (lf 1117018059967381604) (lf 1548445) (lf 1548445)) (node (lf 131407143526567) (lf 7453340371076686266388) (lf 131407143526567) (lf 131407143526567)) (lf 3162463)) (node (node (lf 6375612447) (lf 9371981903129110954012) (lf 6375612447) (lf 6375612447)) (node (lf 6778691653) (lf 7453115184498247565320) (lf 6778691653) (lf 6778691653)) (node (lf 811059) (lf 891802890870751264) (lf 811059) (lf 811059)) (lf 1105992)) (node (node (lf 26940786663461) (lf 8043735273822407524396) (lf 26940786663461) (lf 26940786663461)) (node (lf 5704933395) (lf 6494019600652427411464) (lf 5704933395) (lf 5704933395)) (node (lf 140204310257855) (lf 999900283486847014) (lf 140204310257855) (lf 140204310257855)) (lf 1116992771199516683))) (node (node (node (lf 9740205152083120300038) (lf 11543429164) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1466531) (lf 1035947767908483144) (lf 1466531) (lf 1466531)) (node (lf 69825364451415) (lf 909828289194442764) (lf 69825364451415) (lf 69825364451415)) (lf 3424565)) (node (node (lf 954848892909928580) (lf 1035913683047612444) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200686117047) (lf 1103472078054785036) (lf 140200686117047) (lf 140200686117047)) (node (lf 66527500754985) (lf 828747003898052630) (lf 66527500754985) (lf 66527500754985)) (lf 3359083)) (node (node (lf 10625612834976808796176) (lf 1026920777309929512) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98530627489893313900199942) (lf 5682272789415183171592) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007253) (lf 972885277557686304) (lf 2007253) (lf 2007253)) (lf 15436177510)) (node (node (lf 783720904639398026) (lf 1026915280154820652) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12544200349672429731908) (lf 972878683709308936) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3178761) (lf 7969876238833885413418) (lf 3178761) (lf 3178761)) (lf 7114129419))))) (node (node (node (node (node (lf 286725) (lf 981901273039798283) (lf 286725) (lf 286725)) (node (lf 26941055082509) (lf 1116987273641803820) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530437) (lf 7453340364479616499720) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326217) (lf 972878686393663536) (lf 3326217) (lf 3326217))) (node (node (lf 106507) (lf 136350985551916) (lf 106507) (lf 106507)) (node (lf 20669825044) (lf 1117018059967332424) (lf 20669825044) (lf 20669825044)) (node (lf 17114587355) (lf 882782499758440460) (lf 17114587355) (lf 17114587355)) (lf 3408183)) (node (node (lf 1237015) (lf 774704902646890524) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 1103490770423824406) (lf 17114325175) (lf 17114325175)) (node (lf 66527500509225) (lf 101165136347158) (lf 66527500509225) (lf 66527500509225)) (lf 3539307)) (node (node (lf 2886000675) (lf 5771952168) (lf 2886000675) (lf 2886000675)) (node (lf 126457193447558) (lf 6493929528659879837704) (lf 126457193447558) (lf 126457193447558)) (node (lf 8523800679) (lf 108858631045152) (lf 8523800679) (lf 8523800679)) (lf 17046757502))) (node (node (node (lf 1335431) (lf 1117012562409111563) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488486564) (lf 9371900852629469298742) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 65427317907479) (lf 8781623031379431981064) (lf 65427317907479) (lf 65427317907479)) (node (lf 3211543) (lf 972886383511928902) (lf 3211543) (lf 3211543))) (node (node (lf 94568470126730) (lf 14227767368) (lf 94568470126730) (lf 94568470126730)) (node (lf 7010591510958326464662) (lf 9150566961834990714964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504007363) (lf 8781343814799604269076) (lf 15504007363) (lf 15504007363)) (lf 3375433)) (node (node (lf 120407194837147) (lf 85767678918684) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115624304824) (lf 134703329247300) (lf 106115624304824) (lf 106115624304824)) (node (lf 892973) (lf 972878684648833046) (lf 892973) (lf 892973)) (lf 3506553)) (node (node (lf 6778298373) (lf 1035947767908483112) (lf 6778298373) (lf 6778298373)) (node (lf 1663051) (lf 8191047997842755108872) (lf 1663051) (lf 1663051)) (node (lf 206716307161192) (lf 792723701350400036) (lf 206716307161192) (lf 206716307161192)) (lf 9328721960))) (node (node (node (lf 4630618117) (lf 10469310492) (lf 4630618117) (lf 4630618117)) (node (lf 11879702699) (lf 1026926274868215872) (lf 11879702699) (lf 11879702699)) (node (lf 104576584825608357357895706) (lf 8191020978444014092300) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211553) (lf 891820485338775620) (lf 3211553) (lf 3211553))) (node (node (lf 3288473613) (lf 15301640278) (lf 3288473613) (lf 3288473613)) (node (lf 12819259563) (lf 1117018059967332438) (lf 12819259563) (lf 12819259563)) (node (lf 9003074083391570215076) (lf 7453232284685629177876) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359063)) (node (node (lf 103914386186381) (lf 1144000075715493916) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161600707) (lf 134706147213416) (lf 14161600707) (lf 14161600707)) (node (lf 1958065) (lf 909811792090497050) (lf 1958065) (lf 1958065)) (lf 3506559)) (node (node (lf 88859811084653856798556166) (lf 864785691287486508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495254456089477132) (lf 738665112659066888) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 1941725) (lf 999889284209819684) (lf 1941725) (lf 1941725)) (lf 1026915279751708683))) (node (node (node (lf 188423) (lf 14227767336) (lf 188423) (lf 188423)) (node (lf 11215908654132681310224) (lf 981901273039798344) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6241869853) (lf 891789696731185164) (lf 6241869853) (lf 6241869853)) (node (lf 3391789) (lf 1071975465952804952) (lf 3391789) (lf 3391789))) (node (node (lf 14161207443) (lf 139653412798566) (lf 14161207443) (lf 14161207443)) (node (lf 35738356211759) (lf 1103463281693196296) (lf 35738356211759) (lf 35738356211759)) (node (lf 135805189808295) (lf 882786897804951572) (lf 135805189808295) (lf 135805189808295)) (lf 3375461)) (node (node (lf 6375596055) (lf 94562832187432) (lf 6375596055) (lf 6375596055)) (node (lf 116561454579844) (lf 5682263782215928414216) (lf 116561454579844) (lf 116561454579844)) (node (lf 2007251) (lf 891803990382395424) (lf 2007251) (lf 2007251)) (lf 14228217940)) (node (node (lf 57727112241161) (lf 9371900847131911159852) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698569923) (lf 8191120055436793167880) (lf 14698569923) (lf 14698569923)) (node (lf 140203706269886) (lf 882796793409601574) (lf 140203706269886) (lf 140203706269886)) (lf 105560230330379)))) (node (node (node (node (lf 548875) (lf 1117009263874179083) (lf 548875) (lf 548875)) (node (lf 11068532859376786243596) (lf 954863182198407222) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311307415701) (lf 7969876220142187741192) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260685) (lf 7969885249331675054128) (lf 3260685) (lf 3260685))) (node (node (lf 1155211) (lf 12214517814) (lf 1155211) (lf 1155211)) (node (lf 65424633159703) (lf 1144040757645852744) (lf 65424633159703) (lf 65424633159703)) (node (lf 139652943790238) (lf 909804097522712588) (lf 139652943790238) (lf 139652943790238)) (lf 3350935)) (node (node (lf 84023517546408279781031942) (lf 8486276978811053899804) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200551833759) (lf 1103475378200330276) (lf 140200551833759) (lf 140200551833759)) (node (lf 61030076604459) (lf 6493992586751244533782) (lf 61030076604459) (lf 61030076604459)) (lf 3342703)) (node (node (lf 15235063971) (lf 7114129448) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 7453160220494521352200) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798647) (lf 6494001601647080685604) (lf 7986798647) (lf 7986798647)) (lf 864776894657298443))) (node (node (node (lf 1597579) (lf 125351439925259) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488437388) (lf 8412697182392592056374) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106603593) (lf 5682263784414951669772) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326231) (lf 111063023288394) (lf 3326231) (lf 3326231))) (node (node (lf 647185) (lf 15435874376) (lf 647185) (lf 647185)) (node (lf 9076653869361651826838) (lf 9371972926716181774420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 59930162520101) (lf 891794094777696276) (lf 59930162520101) (lf 59930162520101)) (lf 3195211)) (node (node (lf 14698143899) (lf 1116978477548503068) (lf 14698143899) (lf 14698143899)) (node (lf 1597507) (lf 1103489673596534846) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 7969876227838769135638) (lf 1957999) (lf 1957999)) (lf 3375485)) (node (node (lf 125355869642914) (lf 125351439925288) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979639883) (lf 891787497707929608) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905708437720) (lf 909828290805055524) (lf 136905708437720) (lf 136905708437720)) (lf 125353654517800))) (node (node (node (lf 9463472261) (lf 10469572636) (lf 9463472261) (lf 9463472261)) (node (lf 11745452199) (lf 8412670166292385923136) (lf 11745452199) (lf 11745452199)) (node (lf 121510733439179) (lf 828744804203675660) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162407) (lf 999906876395864132) (lf 3162407) (lf 3162407))) (node (node (lf 1204243) (lf 17046683734) (lf 1204243) (lf 1204243)) (node (lf 104466222563498) (lf 136347495776342) (lf 104466222563498) (lf 104466222563498)) (node (lf 61029942616103) (lf 7305703368091958116372) (lf 61029942616103) (lf 61029942616103)) (lf 3277145)) (node (node (lf 990895282651873420) (lf 9150566931048665137180) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8338874188302428700867) (lf 630578716770140168) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 974947) (lf 7305658335394219212826) (lf 974947) (lf 974947)) (lf 10469212171)) (node (node (lf 127005875298467) (lf 981879282807144492) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 7231871349203642138632) (lf 6375989319) (lf 6375989319)) (node (lf 2089087) (lf 7969786164642314584102) (lf 2089087) (lf 2089087)) (lf 94565113888779))) (node (node (node (lf 1237127) (lf 15435874344) (lf 1237127) (lf 1237127)) (node (lf 105564995961004) (lf 1117009263874179144) (lf 105564995961004) (lf 105564995961004)) (node (lf 1810651) (lf 828752500785184780) (lf 1810651) (lf 1810651)) (lf 3522861)) (node (node (lf 1220629) (lf 774704900767809564) (lf 1220629) (lf 1220629)) (node (lf 11732417495893667069982) (lf 1103490769484300296) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1108012517094375590) (lf 891794097059708948) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506533)) (node (node (lf 14966579355) (lf 1026915279751708712) (lf 14966579355) (lf 14966579355)) (node (lf 125358554259588) (lf 828743704423596040) (lf 125358554259588) (lf 125358554259588)) (node (lf 2023603) (lf 108863999754272) (lf 2023603) (lf 2023603)) (lf 14630469639)) (node (node (lf 57727649128457) (lf 1144008871808516140) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933972369429) (lf 7969786148149640167432) (lf 48933972369429) (lf 48933972369429)) (node (lf 3252619) (lf 909818391173873702) (lf 3252619) (lf 3252619)) (lf 116553870278663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726550) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 100062672257078) (lf 95119232770189) (lf 95119232770189)) (node (lf 9002984002601856041108) (lf 7969885227341442498568) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260687) (lf 909831590682116158) (lf 3260687) (lf 3260687))) (node (node (lf 1155085) (lf 12214681654) (lf 1155085) (lf 1155085)) (node (lf 105015777091763) (lf 981901273039814740) (lf 105015777091763) (lf 105015777091763)) (node (lf 14899970264) (lf 8191029990041315360788) (lf 14899970264) (lf 14899970264)) (lf 3547567)) (node (node (lf 100066162565254) (lf 819740898920677404) (lf 100066162565254) (lf 100066162565254)) (node (lf 175926223028272) (lf 134701181108260) (lf 175926223028272) (lf 175926223028272)) (node (lf 109412288167125515646877738) (lf 738672809240461334) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3424627)) (node (node (lf 15235113123) (lf 1026937269984591912) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 8781325793804024987656) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712130743) (lf 7969741127546529169444) (lf 16712130743) (lf 16712130743)) (lf 1026906483658555403))) (node (node (node (lf 7158066364012550996100) (lf 1144039658134208523) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228259887) (lf 1026920777712959542) (lf 4228259887) (lf 4228259887)) (node (lf 1549287205854937160) (lf 6272559594774731063308) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3293467) (lf 122058139566174) (lf 3293467) (lf 3293467))) (node (node (lf 1302667) (lf 14227783764) (lf 1302667) (lf 1302667)) (node (lf 136352328261814) (lf 1144030862041235540) (lf 136352328261814) (lf 136352328261814)) (node (lf 13134568226422340206628) (lf 6125057704176870785044) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3490125)) (node (node (lf 18143888236565) (lf 8486457122796149047324) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 1103503967650562116) (lf 5033746499) (lf 5033746499)) (node (lf 13503584176538449985582) (lf 8191246163922941165590) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3473789)) (node (node (lf 125355869642884) (lf 819749695013699628) (lf 125355869642884) (lf 125355869642884)) (node (lf 14631395466) (lf 6125057697579801018376) (lf 14631395466) (lf 14631395466)) (node (lf 1040507) (lf 7305766427282834440228) (lf 1040507) (lf 1040507)) (lf 136347495235595))) (node (node (node (lf 10000375941) (lf 125354795368476) (lf 10000375941) (lf 10000375941)) (node (lf 16040452263) (lf 1026926274868330560) (lf 16040452263) (lf 16040452263)) (node (lf 122610245001371) (lf 6272586616372495335436) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 972886378143219782) (lf 3309863) (lf 3309863))) (node (node (lf 5570207763) (lf 136354072559706) (lf 5570207763) (lf 5570207763)) (node (lf 104465551409306) (lf 1117012562409242714) (lf 104465551409306) (lf 104465551409306)) (node (lf 108203214782563847118798886) (lf 999900282278887444) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473755)) (node (node (lf 2214846491) (lf 9150611967044938924060) (lf 2214846491) (lf 2214846491)) (node (lf 5704851525) (lf 7010393326728413020168) (lf 5704851525) (lf 5704851525)) (node (lf 1007699) (lf 7969876230037792391194) (lf 1007699) (lf 1007699)) (lf 11543830572)) (node (node (lf 1035927981061849222) (lf 1116987273641525292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839167571) (lf 8191102041038283653128) (lf 5839167571) (lf 5839167571)) (node (lf 14093884496544902529086) (lf 891813892429758502) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 954863185889493046))) (node (node (node (lf 9740061023700435124228) (lf 100067101294636) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1499315) (lf 7114244168) (lf 1499315) (lf 1499315)) (node (lf 1810589) (lf 7305658327697637818380) (lf 1810589) (lf 1810589)) (lf 3309873)) (node (node (lf 117108525670547) (lf 85767678656540) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953575583) (lf 1103463281961631756) (lf 12953575583) (lf 12953575583)) (node (lf 57731273498697) (lf 8781559987581718446100) (lf 57731273498697) (lf 57731273498697)) (lf 3457383)) (node (node (lf 999903581552459926) (lf 1144008871808172072) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 47834058006599) (lf 7969660047360073564168) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108019663920054450) (lf 12348882976) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 15301959780)) (node (node (lf 10994736874783114616842) (lf 9150566939844758159404) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 51133264076821) (lf 882806691161735176) (lf 51133264076821) (lf 51133264076821)) (node (lf 3514795) (lf 909828291207708714) (lf 3514795) (lf 3514795)) (lf 9328836680)))) (node (node (node (node (lf 1335429) (lf 136348770959446) (lf 1335429) (lf 1335429)) (node (lf 130304007577741) (lf 8412670160794827784246) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775720983) (lf 8191264170624869285896) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227925) (lf 909834889216999492) (lf 3227925) (lf 3227925))) (node (node (lf 95118293049477) (lf 116561118134336) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091735) (lf 1117009263874195540) (lf 105015777091735) (lf 105015777091735)) (node (lf 7181492323) (lf 7305604288900155785236) (lf 7181492323) (lf 7181492323)) (lf 3227975)) (node (node (lf 85232590831888008332066826) (lf 819740901202378780) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691421873) (lf 134701315325990) (lf 106115691421873) (lf 106115691421873)) (node (lf 893035) (lf 747680008495218710) (lf 893035) (lf 893035)) (lf 3408249)) (node (node (lf 3020234789) (lf 119852807929896) (lf 3020234789) (lf 3020234789)) (node (lf 57730333745161) (lf 6493947543058389352456) (lf 57730333745161) (lf 57730333745161)) (node (lf 1144050661371723958) (lf 828759099465662500) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 1116978477548142603))) (node (node (node (lf 2483101701) (lf 136348770959466) (lf 2483101701) (lf 2483101701)) (node (lf 7449468971) (lf 1144014369366818870) (lf 7449468971) (lf 7449468971)) (node (lf 1794139) (lf 7231790286609372577804) (lf 1794139) (lf 1794139)) (node (lf 3473693) (lf 891817186803892286) (lf 3473693) (lf 3473693))) (node (node (lf 1433759) (lf 14227947604) (lf 1433759) (lf 1433759)) (node (lf 12819341483) (lf 119853881704534) (lf 12819341483) (lf 12819341483)) (node (lf 125909316706469) (lf 7453223277486374420500) (lf 125909316706469) (lf 125909316706469)) (lf 3424597)) (node (node (lf 51129505521677) (lf 981870486714236956) (lf 51129505521677) (lf 51129505521677)) (node (lf 13624713411) (lf 134703462809670) (lf 13624713411) (lf 13624713411)) (node (lf 17114718383) (lf 999881587628425238) (lf 17114718383) (lf 17114718383)) (lf 3383707)) (node (node (lf 30239724199971) (lf 8412535047308448284716) (lf 30239724199971) (lf 30239724199971)) (node (lf 6241738765) (lf 7305649318299359805448) (lf 6241738765) (lf 6241738765)) (node (lf 893021) (lf 882795693897973796) (lf 893021) (lf 893021)) (lf 954857684640038923))) (node (node (node (lf 13221666949) (lf 139648446742556) (lf 13221666949) (lf 13221666949)) (node (lf 26941055115281) (lf 9150566950839874437184) (lf 26941055115281) (lf 26941055115281)) (node (lf 990912328639266970) (lf 7969687071156861091852) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244331) (lf 972888577166475338) (lf 3244331) (lf 3244331))) (node (node (lf 10403094675) (lf 136354743648356) (lf 10403094675) (lf 10403094675)) (node (lf 12953559213) (lf 1144039658134257764) (lf 12953559213) (lf 12953559213)) (node (lf 127008828350631) (lf 855765300040679444) (lf 127008828350631) (lf 127008828350631)) (lf 3244383)) (node (node (lf 2080595991) (lf 1116978477548781596) (lf 2080595991) (lf 2080595991)) (node (lf 97926681115941660810297348) (lf 7969624018563054534664) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 679987) (lf 909817289648668704) (lf 679987) (lf 679987)) (lf 589835)) (node (node (lf 22542605918217) (lf 8412670155297269645356) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107619411) (lf 828755799051681800) (lf 6107619411) (lf 6107619411)) (node (lf 140203773386943) (lf 101166210678822) (lf 140203773386943) (lf 140203773386943)) (lf 1116992772475125814))) (node (node (node (lf 9195012228) (lf 119858310889516) (lf 9195012228) (lf 9195012228)) (node (lf 1466515) (lf 119853881704520) (lf 1466515) (lf 1466515)) (node (lf 12913148743045081579550) (lf 101164465848332) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3473717)) (node (node (lf 116558702747794) (lf 85769020833820) (lf 116558702747794) (lf 116558702747794)) (node (lf 140200686117039) (lf 1103489670241091596) (lf 140200686117039) (lf 140200686117039)) (node (lf 57731273269289) (lf 7305604289999667413014) (lf 57731273269289) (lf 57731273269289)) (lf 3391851)) (node (node (lf 1297071879269629968) (lf 1144014369366392872) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 98531217785703672605851654) (lf 675614713043927048) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523817079) (lf 107759119400992) (lf 8523817079) (lf 8523817079)) (lf 868363)) (node (node (lf 1417261) (lf 9150611975841031946284) (lf 1417261) (lf 1417261)) (node (lf 12544200349672429731860) (lf 999900281473581064) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3211529) (lf 891806191687614506) (lf 3211529) (lf 3211529)) (lf 136348502523976))))) (node (node (node (node (node (lf 548869) (lf 1026937269984591883) (lf 548869) (lf 548869)) (node (lf 11068262641749675245580) (lf 1144008871808679980) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 119311307530389) (lf 7969849198544423469064) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178765) (lf 101166881767472) (lf 3178765) (lf 3178765))) (node (node (lf 221195) (lf 105565330604086) (lf 221195) (lf 221195)) (node (lf 1499191) (lf 1144039658134208584) (lf 1499191) (lf 1499191)) (node (lf 14967070879) (lf 7453376395475658784780) (lf 14967070879) (lf 14967070879)) (lf 3522871)) (node (node (lf 10256632915856606773254) (lf 7822194192156302082076) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 17114325167) (lf 1103489671180615706) (lf 17114325167) (lf 17114325167)) (node (lf 13282196222757368004648) (lf 891795194289324054) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3162479)) (node (node (lf 11208532131) (lf 119852807815208) (lf 11208532131) (lf 11208532131)) (node (lf 15436669062) (lf 828744803935240200) (lf 15436669062) (lf 15436669062)) (node (lf 8523800663) (lf 111057654333472) (lf 8523800663) (lf 8523800663)) (lf 17046683659))) (node (node (node (lf 1597575) (lf 1117012563684425818) (lf 1597575) (lf 1597575)) (node (lf 8707655931444491223180) (lf 981884780365398070) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 65426780905495) (lf 999873891047030792) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227927) (lf 108864000032838) (lf 3227927) (lf 3227927))) (node (node (lf 139275) (lf 704584) (lf 139275) (lf 139275)) (node (lf 9076653869361651925158) (lf 8486529211176512684116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504007331) (lf 747678904554356756) (lf 15504007331) (lf 15504007331)) (lf 3408201)) (node (node (lf 10537361555) (lf 981870486714122268) (lf 10537361555) (lf 10537361555)) (node (lf 106115624304816) (lf 134703463465030) (lf 106115624304816) (lf 106115624304816)) (node (lf 1941733) (lf 999900282413105174) (lf 1941733) (lf 1941733)) (lf 3539321)) (node (node (lf 125905692565667) (lf 119853881704488) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107553867) (lf 693629116385280008) (lf 6107553867) (lf 6107553867)) (node (lf 206716307161176) (lf 855785095276511268) (lf 206716307161176) (lf 206716307161176)) (lf 9060401192))) (node (node (node (lf 2483200005) (lf 94568469331996) (lf 2483200005) (lf 2483200005)) (node (lf 11879702695) (lf 105560230395968) (lf 11879702695) (lf 11879702695)) (node (lf 104576584816600607743361050) (lf 666609717644263436) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244321) (lf 8191327254005001420868) (lf 3244321) (lf 3244321))) (node (node (lf 2214731785) (lf 15435874390) (lf 2214731785) (lf 2214731785)) (node (lf 12819259547) (lf 1144039658134208598) (lf 12819259547) (lf 12819259547)) (node (lf 1099008066820014244) (lf 8781397857995132813332) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3424599)) (node (node (lf 846763051944411276) (lf 8412697168098940895260) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235342531) (lf 5460866824533992112136) (lf 15235342531) (lf 15235342531)) (node (lf 1941681) (lf 7231862351899992031258) (lf 1941681) (lf 1941681)) (lf 3539327)) (node (node (lf 88859811120685952419553286) (lf 7822284272944942678060) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302214727) (lf 6272640657369000624136) (lf 5302214727) (lf 5302214727)) (node (lf 1941693) (lf 828755801064947750) (lf 1941693) (lf 1941693)) (lf 1026915282369413164))) (node (node (node (lf 319495) (lf 704552) (lf 319495) (lf 319495)) (node (lf 11879702701) (lf 1026937269984591944) (lf 11879702701) (lf 11879702701)) (node (lf 761941) (lf 909804095509102604) (lf 761941) (lf 761941)) (lf 3440941)) (node (node (lf 12013756563) (lf 16643981418) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956087) (lf 1103464381204840456) (lf 69823350956087) (lf 69823350956087)) (node (lf 1108016365720846534) (lf 7453376399873705295892) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3391845)) (node (node (lf 6375858207) (lf 954857684640038952) (lf 6375858207) (lf 6375858207)) (node (lf 125357547602052) (lf 666607513789169672) (lf 125357547602052) (lf 125357547602052)) (node (lf 2007219) (lf 891806189405683744) (lf 2007219) (lf 2007219)) (lf 1106006)) (node (node (lf 26940786647049) (lf 981879282807259180) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698569875) (lf 765686710423339016) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 7453376409769309945894) (lf 3187075) (lf 3187075)) (lf 1116998268757737483)))) (node (node (node (node (lf 286739) (lf 119855827861590) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 100061330079798) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510330671253) (lf 8191237149027105013768) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293453) (lf 891809490222497840) (lf 3293453) (lf 3293453))) (node (node (lf 1269899) (lf 119858981978166) (lf 1269899) (lf 1269899)) (node (lf 11437512784544503578662) (lf 136347495776328) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827037) (lf 999876090070286348) (lf 1827037) (lf 1827037)) (lf 3408193)) (node (node (lf 819742003734659206) (lf 774704904928591900) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9371810785588483047582) (lf 1103489671851704356) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 109412288176133265261609034) (lf 828752501456273430) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3482023)) (node (node (lf 11476983971) (lf 139646433034280) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 7969669054559328321544) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986667575) (lf 828753601907441700) (lf 7986667575) (lf 7986667575)) (lf 85771235688476))) (node (node (node (lf 1335443) (lf 1117018060974129252) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 981884781439172662) (lf 1433647) (lf 1433647)) (node (lf 66526426882133) (lf 666609712812425228) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195163) (lf 1071967774337515594) (lf 3195163) (lf 3195163))) (node (node (lf 253963) (lf 868424) (lf 253963) (lf 253963)) (node (lf 9076653868811560468630) (lf 1035944469642133588) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 59930430971973) (lf 909808493555613716) (lf 59930430971973) (lf 59930430971973)) (lf 3391821)) (node (node (lf 14698111123) (lf 954848888681562140) (lf 14698111123) (lf 14698111123)) (node (lf 4765294659) (lf 1103490773510832196) (lf 4765294659) (lf 4765294659)) (node (lf 69826438324327) (lf 882787997316579350) (lf 69826438324327) (lf 69826438324327)) (lf 3391869)) (node (node (lf 1026915284114751620) (lf 1144039658134208552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 909801896485847048) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905708437688) (lf 972878685588357156) (lf 136905708437688) (lf 136905708437688)) (lf 126452897726504))) (node (node (node (lf 10000343173) (lf 116558702215196) (lf 10000343173) (lf 10000343173)) (node (lf 12819226795) (lf 8486457142587358347328) (lf 12819226795) (lf 12819226795)) (node (lf 121510733373595) (lf 7305586270103599759372) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211559) (lf 909835983359918150) (lf 3211559) (lf 3211559))) (node (node (lf 1543675923) (lf 125358956118106) (lf 1543675923) (lf 1543675923)) (node (lf 104466222563482) (lf 139646433312854) (lf 104466222563482) (lf 104466222563482)) (node (lf 57731273252903) (lf 882806691967041556) (lf 57731273252903) (lf 57731273252903)) (lf 3359067)) (node (node (lf 8117414155484147122316) (lf 9371927859933582409756) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 6051162634893771505672) (lf 1613893) (lf 1613893)) (node (lf 974931) (lf 7305703371390492999706) (lf 974931) (lf 974931)) (lf 10470121500)) (node (node (lf 127005875364007) (lf 1026915279751938092) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731143) (lf 7305658325498614562824) (lf 7449731143) (lf 7449731143)) (node (lf 69826975096895) (lf 792724800862027814) (lf 69826975096895) (lf 69826975096895)) (lf 1116987274648551468))) (node (node (node (lf 1368199) (lf 868392) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 1144030862041055304) (lf 1466419) (lf 1466419)) (node (lf 14832853205) (lf 7305649320498383061004) (lf 14832853205) (lf 14832853205)) (lf 3178801)) (node (node (lf 1946329107) (lf 819740897712603164) (lf 1946329107) (lf 1946329107)) (node (lf 96114251527134608588390430) (lf 1103500665089097736) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1108016365720617126) (lf 7969903248337021779988) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539301)) (node (node (lf 12819095703) (lf 1035922479140667432) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 7231790284410349322248) (lf 1630279) (lf 1630279)) (node (lf 1859795) (lf 111063023042592) (lf 1859795) (lf 1859795)) (lf 14630871130)) (node (node (lf 1400875) (lf 8412697176895033917484) (lf 1400875) (lf 1400875)) (node (lf 51132995625029) (lf 8191147077034557440008) (lf 51132995625029) (lf 51132995625029)) (node (lf 3260675) (lf 8781559997477323096102) (lf 3260675) (lf 3260675)) (lf 116553870278667)))) (node (node (node (node (lf 1106053) (lf 7114244107) (lf 1106053) (lf 1106053)) (node (lf 103915728511141) (lf 1144014369366540342) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002017000365523092) (lf 8191246156226359771144) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293455) (lf 972881985465417790) (lf 3293455) (lf 3293455))) (node (node (lf 1946263557) (lf 136351656640566) (lf 1946263557) (lf 1946263557)) (node (lf 101717107957927) (lf 1026937269984608340) (lf 101717107957927) (lf 101717107957927)) (node (lf 1859683) (lf 675621314945531924) (lf 1859683) (lf 1859683)) (lf 3342661)) (node (node (lf 819742003734659206) (lf 7822239228152575868956) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926223028256) (lf 1103512761596231716) (lf 175926223028256) (lf 175926223028256)) (node (lf 109412288176132714901618730) (lf 6494001593950499291158) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3506547)) (node (node (lf 1351717) (lf 1035944469373550632) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 693629111553441800) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114783975) (lf 747687705076613156) (lf 17114783975) (lf 17114783975)) (lf 1026906486276390940))) (node (node (node (lf 1089541) (lf 126453166194790) (lf 1089541) (lf 1089541)) (node (lf 7449485359) (lf 9371972910223507357750) (lf 7449485359) (lf 7449485359)) (node (lf 1549304248486510664) (lf 6493920523659648335884) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3375389) (lf 130854232637544) (lf 3375389) (lf 3375389))) (node (node (lf 1433739) (lf 119860995244116) (lf 1433739) (lf 1433739)) (node (lf 136352328261814) (lf 9372062998708729348180) (lf 136352328261814) (lf 136352328261814)) (node (lf 13134550210374361710628) (lf 6493992585651732906004) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3539277)) (node (node (lf 18143888236557) (lf 954848890023739420) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570617411) (lf 134703328591940) (lf 5570617411) (lf 5570617411)) (node (lf 13503584176538181550126) (lf 891795196571336726) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3506557)) (node (node (lf 1368103) (lf 7822239236948668891180) (lf 1368103) (lf 1368103)) (node (lf 119860392116362) (lf 6272631650169745866760) (lf 119860392116362) (lf 119860392116362)) (node (lf 1007723) (lf 7453340379872779288612) (lf 1007723) (lf 1007723)) (lf 136348770959400))) (node (node (node (lf 11074117765) (lf 126454307012636) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 105560230510656) (lf 16040583343) (lf 16040583343)) (node (lf 999920078253867210) (lf 7231817308207136849932) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326247) (lf 8781623065464292442182) (lf 3326247) (lf 3326247))) (node (node (lf 1812127763) (lf 139652607492186) (lf 1812127763) (lf 1812127763)) (node (lf 1581245) (lf 1144034160576118874) (lf 1581245) (lf 1581245)) (node (lf 108203214755541699262988326) (lf 101165002719252) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3490139)) (node (node (lf 2214846487) (lf 9371972895929856196636) (lf 2214846487) (lf 2214846487)) (node (lf 6778593349) (lf 7231754255613330292744) (lf 6778593349) (lf 6778593349)) (node (lf 1007667) (lf 972862188887408666) (lf 1007667) (lf 1007667)) (lf 11543085067)) (node (node (lf 1035927981531652230) (lf 1144008871808401452) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6107603027) (lf 747672311913824264) (lf 6107603027) (lf 6107603027)) (node (lf 14093884496544902398014) (lf 909828290939273254) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 981884780365135883))) (node (node (node (lf 9740205138888510980100) (lf 11543314476) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282388643) (lf 139646433149000) (lf 12282388643) (lf 12282388643)) (node (lf 14832803997) (lf 7305703363693911605260) (lf 14832803997) (lf 14832803997)) (lf 3375413)) (node (node (lf 117108525670533) (lf 981870486713860124) (lf 117108525670533) (lf 117108525670533)) (node (lf 17114341567) (lf 666609718919331852) (lf 17114341567) (lf 17114341567)) (node (lf 57731273498665) (lf 972858890352525332) (lf 57731273498665) (lf 57731273498665)) (lf 3309929)) (node (node (lf 10625612834976808796176) (lf 100060390408232) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630151028807) (lf 8191020976244990836744) (lf 56630151028807) (lf 56630151028807)) (node (lf 2040053) (lf 891817184522125344) (lf 2040053) (lf 2040053)) (lf 15436144742)) (node (node (lf 11745468587) (lf 9371927868729675431980) (lf 11745468587) (lf 11745468587)) (node (lf 48933972254741) (lf 891813890416492552) (lf 48933972254741) (lf 48933972254741)) (node (lf 3547567) (lf 972878685991010346) (lf 3547567) (lf 3547567)) (lf 119852807815179)))) (node (node (node (node (lf 1597573) (lf 139646433148935) (lf 1597573) (lf 1597573)) (node (lf 103915460010125) (lf 8486457137089800208438) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106488855) (lf 909801898499457032) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277077) (lf 972885284000301124) (lf 3277077) (lf 3277077))) (node (node (lf 774704907278172292) (lf 12885606464) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101717107859607) (lf 8412697198885266473044) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504023779) (lf 7453178241490100633620) (lf 15504023779) (lf 15504023779)) (lf 3260743)) (node (node (lf 10404368998033204142090) (lf 7822284264148849655836) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 106115691389105) (lf 1103512761730449446) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315742765) (lf 7305703369191469744150) (lf 7315742765) (lf 7315742765)) (lf 3424633)) (node (node (lf 55528357437477) (lf 125351037157416) (lf 55528357437477) (lf 55528357437477)) (node (lf 12101532535098123534404) (lf 7305604282303086018568) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 2039929) (lf 7305703376888051138596) (lf 2039929) (lf 2039929)) (lf 1116978478823964700))) (node (node (node (lf 4630585349) (lf 139646433312779) (lf 4630585349) (lf 4630585349)) (node (lf 4228243495) (lf 9372062982216054931510) (lf 4228243495) (lf 4228243495)) (node (lf 52232909840411) (lf 7305577262904345001996) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490077) (lf 972881980096708670) (lf 3490077) (lf 3490077))) (node (node (lf 95668115947654) (lf 136353669906516) (lf 95668115947654) (lf 95668115947654)) (node (lf 12819341467) (lf 1117012562409111638) (lf 12819341467) (lf 12819341467)) (node (lf 1099008066820260036) (lf 738671709728833556) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3473749)) (node (node (lf 10478164980977407000588) (lf 1026906483659030556) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14161584323) (lf 108859906392134) (lf 14161584323) (lf 14161584323)) (node (lf 139654017630382) (lf 747682203089240090) (lf 139654017630382) (lf 139654017630382)) (lf 3408255)) (node (node (lf 56628003266595) (lf 819749697295401004) (lf 56628003266595) (lf 56628003266595)) (node (lf 1495254456089526340) (lf 7453223270889304653832) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 208915397443676) (lf 7969885242734605287460) (lf 208915397443676) (lf 208915397443676)) (lf 954857688331354156))) (node (node (node (lf 13221798021) (lf 11543085096) (lf 13221798021) (lf 13221798021)) (node (lf 91880723694654925561987088) (lf 9371972915721065496640) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1810525) (lf 8781343810401557757964) (lf 1810525) (lf 1810525)) (node (lf 3309867) (lf 999910174930747466) (lf 3309867) (lf 3309867))) (node (node (lf 14161191059) (lf 139653278580836) (lf 14161191059) (lf 14161191059)) (node (lf 12953559197) (lf 1117019159479009382) (lf 12953559197) (lf 12953559197)) (node (lf 135805726941383) (lf 7305793440084505690132) (lf 135805726941383) (lf 135805726941383)) (lf 3318163)) (node (node (lf 4228112411) (lf 1144000075715657756) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 8190984947447971807240) (lf 125908377182403) (lf 125908377182403)) (node (lf 13651140118577370775602) (lf 999889283538255904) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 1138760)) (node (node (lf 57727112241189) (lf 8486457131592242069548) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698586323) (lf 7305676339897124077576) (lf 14698586323) (lf 14698586323)) (node (lf 140204243271902) (lf 1071957877524906022) (lf 140204243271902) (lf 140204243271902)) (lf 954868679756480523))) (node (node (node (lf 9195012228) (lf 125355869110316) (lf 9195012228) (lf 9195012228)) (node (lf 20669939748) (lf 1117012562409111624) (lf 20669939748) (lf 20669939748)) (node (lf 12913288357382577569822) (lf 1071957875780075532) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3506485)) (node (node (lf 116558232961156) (lf 1116978477548240924) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117023) (lf 1103490769752735756) (lf 140200686117023) (lf 140200686117023)) (node (lf 66527500738633) (lf 7969687076654419230742) (lf 66527500738633) (lf 66527500738633)) (lf 3441003)) (node (node (lf 1297071879269613584) (lf 105557948629032) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 98531217821735768226848774) (lf 6051207670890045292552) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121147495) (lf 909835981346619424) (lf 8121147495) (lf 8121147495)) (lf 1138794)) (node (node (lf 26941055131685) (lf 9371972904725949218860) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544182333624451366932) (lf 101164197412872) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227913) (lf 909820590197129258) (lf 3227913) (lf 3227913)) (lf 136348770959432))))))
set_option maxRecDepth 524288 in
private def p25470 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b8e0338ee29de3035c0328ef09ef705547bd4f2d80de3cb20cac09103293aae0488eaa898315e426041d180de07421d9c0930765076603781d883ab01bc0ea41d380de074a0ebc06f03ad07ee04881fa882715ec209411780da045a040c06b0101027e046809e814b0234052411180da044225fc579097d131e2bc84c6898715e426144c58af2131220cc57b083110562bd8414882315ec20844178af6105a2d7c5770b5d16c62bb85b09ce7023c7394131811e04c21c3c071070d3e0e2c985ac9f030d0c7464e6980de39a27bfc257017d3ce679c80749efb2dcc09c8b5a9ef7021c068813502353de633e86698e1e19a2741c0c91d05052616e8224828f05242e48146995f32bc09b8135188132be6338139195d3dde18982628bff17fc38c864702f10e2603883888d133c0434445cf8b9e169a79ec64d0d171b7c34546559e7a19527bac0cf020d3dce0d08e809ee316242fc4f5d84a214fa313c04d00fd187e028807e80fb009400e807c8c271c2430f40b380c602cc03186130e32189c7ae81069edf07f41304177862605da7b6c3ab130d3dae0448f129ed31a642fd4f678c5e1a6a7afc3351ebd071e0e380b29dc708e47714f658d361ab639586ac9dff024412280be8d3b02cc77f81088c2302cc30886130e521c642fd869d00ee001c1bd43b781260eda7b1c06f048e02fa775c28b1dd5185e1458f128a6f02cc30b86df0e1614da7adc0c9079a133c7ad46198c3202ca7b0c06302113d7e28683ae9ebb0a1c0e84f5b83da0e542f6c0630bd93d6630880b2836b06d40e247138e621c4c2af4f57867610341b24f5580b603e27a9c06303ba00f403a4f5184d60c9a7a7cf150ce53d3606381e104663baa7a5c7090c9205e27a4c063007e0e6c03b4f4786260992783c5d10a6d3bae031864d0dbe19540e1800f000a3baa326c0630c0618ac78341c78c9a071a7a2c1fd04d9197e36f865e9e87036c7a0411380da044a7a0c06d02e2044279fc0db021d1a8e34686a29e7b1b7c31a4f3b831206aa79ccf1702ed3bd60c38ef49e6f167c15c4f3580c6030404d80771e2a182a76fc06f1dbd07c604481f08633096c18c4f3380c6031c0ab8177020e3c04323438380e20cec1c1460f8cbe1b7c3074f31843209b2348c71f0d213cbe45e80f110b117c632f80150dbe17c2796c24703a13cae2d28f298b7e1c74398872e9e4f01b406d81128beb17d43604edf848e3b7a792c57d0b493c8e39f86d18e621b4238fc7210e3d3c8630b80b29e3f10ac24a46bb8e621aea78ec4991e3713cc740461b8c361cac2fe473b8e7627d2087c06d02de043a32cc7290cb13c660c284d10391194638c86509e2f191c78ac7190bfd045603681149d07019c0f08e829e2701940598eff02190ed604983b49e1709fc338cecb0b49028e04680a28cb7196c33882609d0700ec03a46098e561822337c66f04c117e62af85bf1d061c422ebc5f90bad3bf63278efb8e56196a326cefd0ca117ce0338f0a8bcf193432a85e70be617ec3508efa9e23184c05945ed8166184430985e70bda17ec34e8efb9df601e2787c7190d393c3632a86df0d413c2e0c281c49e130cd421183809e0f01d400181069e0b026c12f86090ce31cac3384f03809e01f230ac61501653c0638c86269dff189c77ec7190c25185630a8e93020d19d62f986749df7001c1be46238e52188a77cc065007a031c77bc0751dc302cc77085fa9deb094c779c06f05360742319c7090c65028604680a09de305740834eef8e521932329c6530c4518be395862e8d331ca434c4eed81661844329c5e70c8605e2314c6290e12194a775c10700ea3ba631187290bf53b9e3228ee58e56186a37ec5f30ca90a7639886fc821f0a7408741b58caa02cc2f98616835b06b400e81b49dc706140e1466f816619bc770c7290c213b7e0c381d09dbb103407f4edb8afa175473b85a29db3007c76bc03303553b56029807e8e7711ec4f545f98e7617e4396c72d0b7d3b4e43d843110ed1a1e29c85e08bef17dc34341938322064c2ba4ed187fa1b042d385f58bea1c92767c57d1d793b361408ecb8e3a19e639886789d931c742d34ec78b2a15dc15885ae9d8b162c1bc84289d8716542bb82b10b613b060c68034835f015c0d74ebf8b12175a341c73d0d053af62da85d69d771cec39e86769d1f0a0433dc5bf1d1e19ea38ac7150abd1af639086bc9d7316442f04eb78d721b3e39e86ce8b5b15dc2d64eb588521ae4362c73d0d893ace16782d104f607ea758c7210cf53abe13480be832b065412881fa9d5b0b7c2e54eab849a07ea754c5690ac610e42d64ea78b120b9c1474ea5885a3a8e1ea83fa9d43006c01883649d3f062c0c482d29d3b0bdc1674e9b81f200bc0d84e9985b20b4a74bc2dd0b953a5634f8e938e1218a2748c5bf0dd23a3e3908732831b062c0c685749d1b01c41c146db8e521b6a745c0db01f516ce2bb85b29d13123c2e543b181260cf41d8438580e20cec1c2407f80d601fa743c5bf062a1cbc398868e9d0b118c2dc83ab0a3a11042df86cf1d071cf43964e818b4a12d473fc71d0dcf1cc43734e7d8b72118c29282091cf716fc334870f0e6939e62dc84630756111a73bc71b1ceb1cf439d4e7381d204c2738c5830b4d39be1f083e3006939b62d38e6b8aa209fa734c18f049a0762733c379073d) (q (ReplayFast.packedGroup 6 0x17d62fa83fca10f0f5c805d00b0e21421681383faa10709340c781d2a1033d2483fcee9020d41f61239078a0f726541ab8982a0f3061c0e94f6581460b8405043af878e0cd41c08f65075d41de1e5833509a20e0283ac08b07921b8a839c0c501962d32838c5850ba941be12281faa0db39fc2d2506b893612e2834d05d017e023c16950679e5239c2739ce7306f53c8e79184428b630acc2d850638402418a832c05b01fd418e04d860f03e141860ae80d70235417e124826c9f1f01247c745358a1a14d282ec091049e02fa82dc3b11881186e1cc83f70c3601da82cc0cf01ae30b230dc61b01e5415e29480a28d3b019434e5055840206140f8505380be00d2828c183040607c2827c4a5209b166c2ba504b8462060c0ff81f2a0930f3c265837ca08f05a407081168c7b11ac04c83c50c7a04fa288c511208b0b8c0f782cca087171c2e2814aa0830bc413a82cca07f126425a503d8de21b9281dc4730b9540e62398410820716542d740fd8206006c07e50378c8204fa81ac6e90dfd40ce141855b097140c629385caa05f15dc816c2e106db14a42e5436386c6007c1b6502b8b5a15a4260502984e21a0413f50278d821cca812c46f07be104a811c51b1fd54086233835b0785112623d8448a03f0f7c20b45138e5a1bec289429184e20b9c148501d8d7a0fea80dc7170e02145219fc56f098212fc02f833f06c9406637d8662a02f11e476750158aba0a02768c42f1da1404e17182cea02311c47fd500f869e1042806c26f0501402e35e83fca01315f42d350078946128401a500587be115a801c267017d40062bc8fff85b2172a7fec6910bc93f8e2308fe29ff704ac22c46918a7a02fa18bc691062d3fe6078813e9fef19b41054ff5885e3f9a7f9c5bf0a96169a7f8cf290b453fbe35986d49fdb06240fd4feb811602247f24fe98e3e1bfa7f3cf290b4d176e2ed82ce9fcb126c28a4fe387ae111a31ec6b30c791a8603386a11e1e1bf4788800b03893f8604583cb0dc53f7e00d81aa9fbb01640504fdb866a0e54690c37d1ed201e2303c04100ca030c7ec872b0c46181a68fcd21072a347a7ecc13b01353f5e11a831305d93f562bc81b09fa700fc06481ed073601e27e8c23506263c8434582ec9f9f11d40a84fcd807e0e3c1be8e739ed201da704c38f07263822633ce73175e03046334e73818e030c5ad445388a639ca79cc31302b23ce27e5c1630516041a7e4c0590145137e0b7811089b3136426f85748437086c2e54fc788ee172a1a3c347068a15d27e2c34106c93f0e07f847702993f06170826c9f7f01b40b780be9f7b1c5401780f89f770c842e54fb982e2045a7dbc13702f13ed602a80a29f6717fc03b4fb18a8e172a7d7c49909713eb611e8f109f57005c0504fa980aa02827d3c2f5017d3e961248173017d3e8e0b98f7e9f430cbc1bd4f9f80be0d927cec16f00da3dfa7cdc4670b7d3e6611984cd0a650ab60b782ac9e8f3c5430e8f011e8e01da7abc05d1ead3e5e13f86790d1e0c52110c109002b3a4c00a421f8442087c2e54f9586760d927c9c5770b953e46211810c9f1f0fdc07946138c2600527c6c02503553e2e33a82649f1317742464f878bde19da113c04d0141088e11385c704453dd62ee8257061d3d8674884b89ebf015c0504f4b81363d2c3064f5b86760d9a7acc33b06d13d362ff80749e8f03cc216810886830d0419f85749e6b01d47748ef09e3304cc0504f0d84fe3c261478f078d0619da32dc23103fe060c32d81f29e0b013c03f4edb8466076c0628043040a3b6a156c0db02210a96152856d05593c0e786837c816701bc0594ef987a23c1a76dc0851e0906d603381b4838f019c0e345d78b6a175a75fc2331eb5179e03485e69d37055c77c473d846a3d1a39cc08b1ebd1cde0348f188e6b0f247844731810a3cd2397c05b1d351cae0ab8f748e5301c405f472182ae3d8238cc1571e991c5602d81aa8e1f16d476d470d8b6a3afa03cc06300f101d6031807480ef018c03b407b80c601ea28bc5b70a2d144e2db85128a2b16dc28a45118b6e1442287c5b70a1d11262dc8448888b16e422244418b72110208dc0870235070e03381c283e702240f9411d810e0472090c08702410df6034837c8137021404d437b80d20dea1c0c06907010dfe034837e823f021c08f41c980ce07220e2c06703890436032810c82130194084410b80ca042a083c065020d0ebe04583ae8ba716d42e944478b72111a221c5b9088517562da85d483eb02240fa470b80da3c0a384c7210e291bce39086f28d8f1c8436346e98e421ba2383c7310e5d1abe39886ae8ccb1cc433246398e6218e22f5c7190bd51b2e38c86ca8c3b1c6430e46e38e523d6234ac7290e0d1a4e34a86928d031a54340466d8d2a19b2320c6950c811b5e37186d68d831b8c36046b58dc61ad2355c6e30d5518fe371863e8e031c3c38046f58e1e1bd2359c70f0d651aa638786a88dd71c3c37545ef8e7a17ba37dc73d0df51bc639e86f08d1b1a3438646f98d1a1be2370c68d0dc11a5e34686968dbf1b7c38546f78dbe1bda366c7090d99192638486488bd31cac2f445bf8e7216fa399c7370b7d1cbe39785be8e2f1cd42df47118e6616fa2afc7170abd17be388855e802b17bc00a45eb8bd600522f4c5e900293ce606380631e713e160af823b05d9) (ReplayFast.packedGroup 6 0x133487745f3847217ca38ac2170e291d66337875922621d423acc66f073a0e641468e430f5e123c0388d851c8a2cf43e0912b0b9601b40388d3700de37ac3ac8aed051638f2576c31b105e435415b47c180da01c469b806f1bd60a1c38c8e0f00e22cf405d8023002e3ec41908fc101f11ece12c81e122351ebe0388e53073a3962337ce4300e201b4035866f17ee2e1c8a08bfa8cdf0a347218c2100e201bc0358027002e19bc3e08391072e2f3c604836722561ebc2a284eb183613343bb47af80d601c45768e8900de2f3c8a481e30f5e009416c87148f5f130481587b3093e13e43d747c18cde123c038806b0f822f9c8a6836d16b20e2c5ab4be780d6451c1b68b608f8301bc0358bd70cde01c4035914f1832451c8958e89010a01b4035806117262ecc20f815701861f042a28c2904820f3c26891448f8301ac0368b93083e2fc416c915317ce08043e051538176454601281faa29f01c4035914b98320e2c60851458d3a44fc008838097c730341c68c228cdf01ac2478aef06da2d74611848f229e0b64035848f229e171c5d88aef017619bc8a5826d229119be037806b17a601c460a80c3010a01b45c781570176009411981e30cde08040fd8be28cdf01848a2866ea29f01ac5778071182a172c611912b071a30321b6c0171eca0db4051514d80e201ac5778aed07162baa87cc1db21f14526038806b2291452e038806b1d120c848a4cbf117d60e445f65147804e005c2bd857906d1103e0138017081e0d92610c06b00e2305c6108391184d390e146807100d6390c2488c17184e0e3476e8c0ea28b0dd43e0512f825609d41674e43851a390c1cd838f222210e4215912e9c870a342488e429dbb10348884e4380e2008c00b91451dba390a8a2c395222210347265143804e005c1b245ff8bfe3d4a5facbff071a2fd219cc55105010a36146806b00e22dc46758ced073a1244674428d851a0e541c98cf7092233e2146c06b16ee01ac0368b63228212445ba428989a209047888f0f0702004419c83371e260a3414485a30bde1c6a8a0c41f0ecd44fe34f8f0f1d263c440048108a27b126c28d84b4a21b127c2604725a21a2f5a355c6ab0e4944ee16f82baa27312642595137847e3baa277c679050913ae277856909d544d601c8ef6a26744cc1ce83931c4d44ce71283951c61386e70d839b071e389a70dce1b072a3882898c07100de37540f28e269a8744c46a1813918c944c609d813518b144be3c087670b0216a438e871b0cf21b14140855d085140c62bc9030a25b15f42e9512b804e005c2938366a1ff165c87f5129804e0eca417c0bb01720c6c18747cf8f9e068c4174b978e3a2d9e33c827e969b2d345b38b47026e2d925a6d129169a04e45cb5129827604d45a551278346148c25d4d2180260014690510b85b6442a892c527097d42ee29190baa2470b74135832aa24316542d6511f9ea617ec0e086e29f2f09c47cb511d883e342a7e6c32f1f99446e038806f00d62f3c6e5cd9103ce372a88ccf8704fd445e0ed81dd17d94456852827ea2270724314810ca223008c00b80fea21f0b9c3868747862a1a4c3a3510d83b62fc2885c4710256052a884c1e31771441e17b910585ae0c9a881c7770eb60de43b3510183c207746ce50ff80e201bc29c84eea1fb01c403790fb893e13b26d5c07100d62fdc0ee8daaa113170c8444fd782b23f5a87cc2330369179e2f381c4a1ef07ec13a90f585b20b3a879c169022143c6197838b06f543be0c090ed8482071220ac01f004e00b40198e6f082918ce2cc85e08c1b064c0e8411b8402183408d8003001e418a306c6350c66197c30681f1000a026a875c43f0241418e1189062a1d3057406b810ca1430d2c2ba466184720722299c06909a207ce045850d030a07cc0e2825d8a66195a0f9c25d03e61984299c68d0a65097612e90a10a65439e2ba90e586960eca871c7170e02143a870c7010da9437e37d8676a1bb0444157504185ae410286dc85501e222e286cc74b01e21d8286bc71d0dce12ca86ac5910b59434e16b85caa1a314e42cb85dea19315fc2d146c38a4243221ffc3590d860ffc2ac855d097240ce85282808d871afc36186eb0d0240ca867c55b0505433624d84b2a12b153c2a89094a197166417d85e2a1930d5c27f84b2a18f15f42d150c58b8e17140a68fb59f6a052a861c49f097d0f1629280990e2e1acc1e250c18a46067c12d820ca17f2f2c6e9838f1ba942f66e38dd70a1a377a343c5970d0d42ee0cf84baa173024c047847108b542de2c885aea16b164c2d750b3816e42c601581d0a15f0d6c2afc55f0d820fea856c08d00520064047814f81fe053a631c46d18c542ae14086810e4e169a854c08d0032024401590a7836208aa852c6eb0cf9350616e808d012209ac6a050a384e20a02850c6df1e4140de81b85bea13f06740d187ac9953126c25a4c638126023c242845a98ab024462a8c63026e04e46544c6398aa02340488c35026a318a84ec2df1f85426e1d58440a133024c047846f211d1d963a780f10ec9425e1d58514a12b0ff4849c28121231a043614fc3811a00a400c808f1f86051a847c3df08b9423600c802b0355422e05a8029022d42267ea822a9a8314a41144c9b8e2e1bac2594c55811a02440478c551a8204ec64d4fdb878e3f6a2fbc5f70e4d))) (q (ReplayFast.packedGroup 6 0xdc421183750bd2376c0dec1bd0dc50876013801704371a941d8410782ca041a05dc3a103e601c41b68d6d081635ac05d82ed043a005c0508071161211d410d42ed802e028a05dc07100da341c067806f1aca00ec0308027002e319404280c101760bb4305809b03fa1e9c6ad8f53030217f42f48ee506a203cc6bc83eb06c90bb60388c65018201bc6b2803b0ea102ee0388c65018201b468380cf00de359401d80bb1a861dc46bb8163047e0a2c7e58eeb0c5607743458d5b05da0c4413681fd041e1d546b34771817601c418f82c91ace3d143aac06f00e235940c28239018207c432e87519e2a01d40f28d84881707cc038806d06da341c067806f1aca0e8474182330bf619643118fcb1aee102c3a88c651a860b2482a8d668ea307cc1d0836d00e2102c099806f1aca3a0c30186750466078406480171ede027a205c07100da341c067806f1aca3a0c2fe8ee5007603cc1f5914306aa35e20a2c017028a102a1b6c07100da1d440ab815502b233f469582bf0ea2055c036807102b634d458281f301da123c3aa836d02a21d2a3b0c1dd1b3d1d461d081f30ec2191c3b887511e2a031c01d807100de01b43d98d1b1636033c7a388011bd11ece3a880c71ea61ecc3a5847506d92006249836c8f6701c400b80251faa2c423b8c1f301da1dc47e787550e951dc61d081f3018e00ec3238f1500ea191430480710b8e170c2e487711fb207f489887770f4e1ecc88d8f531b3d1e9e00b8f8c8eef02ec7dd826c8ee301c40378c7503ca322a3b0c3a103e6031c05d807102f205f409d83110ea2350c3aa82d9057e3204189826d18ed1d5605c8133004601c40f983a10ea2350c098846d02761d548958c830736322a3aac07115fe172a3a8c1331f550e861d087668d4b40941b245cf808204e40794533804e005c239836488170b6404f43a180d601c40368b8b03e603b42058491182e109403580710922305c21583a10f0210e43b0807100d6009c00b836506aa30221d0c07100d63064037877109f20d3c3bb83a109d643fc35286a90a5a1e1473a87230b9e1752205c06b00e201b45c58c15083a10c42168c170f021d8424785ad0ad6104a146c56f082d0a262a284ea83e71d443aa807100d607cc5d6806b175601ac1c68bb283e71d443aa807100d607cc5fa8bf683e71e9c3a88533051a01c4035840b09260a245b88c1902b607cc5eb85ca83e702ec038806b00c200942a385290a8244a45f581fb1836304c1198bdf07a213340f942898a661d543a88493051a1e9c038806f10020a245b784cf084620542a084ea851314cc3a8840b0eaa124c146836d164e056c036806b17262d84061828890031d543a8853308162c9c2e5440b80d6008c00b857b01fe2b92144c0850a661d543a8828d084620041e687a7085601ac0308af116f22bcc20585cb10320a242a08c28900301ac21c8c1106aa20025b7c06d00d62e241c68b92964f2c9c035838d16de2f5e6df8d7b22212c9e0358b7905b636fa3d3c7510eaa01c4037806b179e2f341c68bd68ea301c403787a719c60e6c6f58ce3007e0e6c3d38533051a01c43a884931aaa056c6c08cd1164e172c6d58dbf8046005c07c4dab818e005c012813305c23d340d58daa9b03124c0388023002e2cf467685cb222203e46bdc439227535560388d849a670a2c38c440b8046005c205847501f51d46671839b0f4e01c43a881e10a8e383a671c0710eaa1e9c0378de119c634b60f287508ee313e427f87770ee233de29390c299c71d543d380711c89337e39185a88f4f0e541c7828d0eaa01b45ab8d2e8eab14cc146806d004e005c3aa8365081a1e9c1ca8b57192d1e9e0358027002e0d94206806d16c62de42118439103214143d34b7580da01ac0ad816516f9086e05d8fbb043609b23aacb750a663b742498071228e44ac2e58027002e3d941b28c3f087244ec3a5809905b21d52610c0b900462fc616d81308d571aac1cf4b75804e005c5ba836497cf1a041424b758a660a34038806d081a33446488b5788461d9a370c62d0dc21202299c533004e008c00b847508e60d945ba810116ad2dd60118017020201c40358b7516e20e6466f4b7587260e2c5b74b5780e201ac5ba8ce9071e338a417cecd0b491d661c8839718111c565ba839116f119be1ca839319ed14ce146840f88f2125218dc31b1c820e74722431b87320e6c72a42bd871e0e541c98e48851b0a34721866f06360e3c1c9840f057a0e3c1c9840f0f5e0e54724912b0b9601bc01287151b8636246f8803d03ba031c03a85fb1dde151473284d121dd103e207848f1c8d0af6721866f06361d641c9838f00de01b424a85331af6387c6968de31c12031c0ab871903c208cc77582871c7220bc2ee82bf057a392c6aa8dfb079e13440438b3b830a06d2299ce430cde0c6c1c98759092a0e54038806f00da44cc6c48df11a76384406381570e3207841198eeb050e38fc41784850bba0af41d88e651c0239741e7853295db08e482847c1a14a12ea3acc38f07261d643d7d14716651d661c98395071e172c8958e4886370a34721866f0f5e02e4038806f00da123c3ac8e251a6637a46c08b3b018e055c72a839b03ca390489585cb0f82383411987191dd60a1c71d831b1eea15223e0c071004a1c546df803d00e201bc6f481e500ea17ec77785451cae) (q (ReplayFast.packedGroup 6 0xc246934d3b8a023dca68fc3d51a3d34ae00f81b09a4f178c2b085ca9a370f5468d44d386f2134a690c49d0a5e145a68fc0f11a35159622c85651ffd346e2c08ed09a0b03c46824317862e39c2685ceb1050134163888eb1214533ee383871d1e49338e2db901a997b16d4383871d218d320e2019091050931de128854898eb16442f14c6b87aa407437f4c5d8b6e146c62e4c5fa02a0ff262ec49b203531660789036989b16d4614c57d1fcd309679485a8984316047f345138b6e144a60bc0c71e99046e11a811a878b11ac1e24c0781863d2a0dec4f303792ff62e0908897eb03148314777818e05e231ec5250c7906562b881948b9f146c3bb406b811a01aa18dc0d10b9d0af615e831a82c305848754bb380823f62224c3dd08912ec611d81f08e7b032c39e4739878e1ce239bc23d0e6d1cd603487348e6300e4398481588e22eca395c46f0e5506460c888148a6705b42994b6f8a3641aa5aec0e121e5032606490728e1b0b9c3864aff82e63dd23c5c2d71d39114e0b6845289e3029c28c8085011214a4293846b0f1613c45d88b5c89e3171c2e28b9517c60ed41d9845500660d2c1a184f08f170214044879b0f162bfc3ca466b9d3e06ba053c0a70cd6021404585290a4e2dbc0d68c7096df149c2948b6e97db0cf420b4be3876a2f5e1d983491ff519ae33580a7010a0224294852716bb06b45b78c6a8cd714a42fc866b17ae09441d9834316b92f5e0fd803307652d762db8519011602242758b5d0ef12d5e2e285df0bca15ac16484588f4f13442f340a79762029a057c559088d029e29485270146015c02680a50266029c00080af011602243d38d9b17c22d5c7a68d688f4f028c02a8057009a007405285f903f6093c1228b6f0266022c6d08bbf197a364c6db81e10f4e35725d9c12b08b52ec62948bab81462e5600f83b29723171c2e28b8f82562e1e22c857305a52dbe5b78b57834206743e2466b8a32022c042808916ae149c41681a3041619ac5bec6b507812dd612880be96df1eac0d187a096c3079c3d34b5d893a406a278c087010a17e40fd824f04a2028c1678c5f18b2314c2b684d109e21de25abc5290f9920a62da85b910512c9e2b682cc9613068c105472b82561caa582c18703a12bfe7f581a31fee1c12579c275054d2bc61ef903895cf0bec3194ae589ee067c291903e95c3091c0eb4819805e006c0d846118c2200040068e72832b0b3c16a82d90329205614b81d4900315c427647b382ae44da3d7c0c90bcd1e9e01d8f388bcf34842f34661830a19823c2c05b02011e067168e370a1a37e23bbc35b20d51dc623984128ecf162c2c0858715c11d8623388b708ca213a3aac59b093e139a3a8ca6701e224a2035c06b1efd013e0278e8a8e97242c1ad89068e9311b4395c3df08b1129e25380348e430c3c16b82d28bf3063c75545c39b9607843b04427884e06740d0890a884f23b40d188f886e314a413642ed88ea40b210ec24703a507ce29084b2837b15fc24c90d70b49051613885f881771484740406d89a243b2030c06d028a018405d81bd07260e5469d41bd80da01ac5c78391172505160308145017607cc0de838f072a0bb42e3821c85db0bb4249806d0b9644ac69742ed80da451c581421d872a1244036821d05da056c69e42ed80da342210ec39500da34241ca821d00da005c7b28c50843b031c2e1803b092601b4037813b02f23d2c32381fd1e2a01d43bb87a7043a07840f38d0a843b01c40368d1e837b01b4035806101762b9c0de840b05da0dc45a4806d00d6018457380bb037a102c2488b9116ea2df40618b9305b201ac030806d00de2e0405d84cf079a1e9c5bf81df030217a40da8b85048215145ca41bda2562dba030c1f30e4202ec1ca838f084e018406784911afa031c0de821c8e43109c03080bb00d61d9c2488423181e0e3461346a588c20f5c1fd442780c210ac05d807100de009c00b836506ce10e43b391030f02108c21384eb21fa14b42cb87850c17174c73b85a68bd3060487c453388aa04c2205c4930b950e860d584c486e3021c042808900d60bb45a582c316a10bb600b8f64843b055c06782ed1e02191c0bc813b190906f60ab80c7002e06f410e82ed86da39320ded1470379087678086471e3205e2030c06101760e541c783931c9202ec0f9806116ae08741c9838f0f5e0e540de912b1d12362407682ed1842409416d90d885db03b40a3874b027604d462e421d81760e541c98e6280c301848a080ba80c302ec03083750ecd018603581f301da2ec4577806f17a602ec030828b180e308c1c68c0d037a2d7409d874b1f9e0afc0a340618e92055c0358aef019e018410e861501862d740de8be2843b01bc0358bd3046609045f6854518490516035806d028a2e1c05d91410ece2fec211849117f906f689580171eca14cc2e5414581760e540a280c71ae905160a280bb072a07cc038806f1bba3a0c703854509d6440a0a2c0711c3617ec31185fd03e600ec05d839301da01bc03680610e9205146b88d251bb208743958157019e38ac1e38335037a17a20a2d1472256180432481f300da124c24885cb05da3414693815b02f204ec09a8c4d028a33ea176c1f30e9217ec31180bb019e0bb46b9836d82ca0d46211810885db07cc06785fb0c4617f401d80bb00de0184390872b02ae) (ReplayFast.packedGroup 6 0x164c16982d10ae20bcc30684ec924309c47b8474b8b6e147438b87010e0e1cfc7c083a51ee6255c49089551dba15dc4a883b30b260d241a58e4b09ce24642968e0e8a2714741d2874b0a2536065c78d811ee93eae0d18e6d84e209fa6c0c5b70a3a3dcc6c08e6c9f1b0fdc5b74f75971e242c489857d1eea1c742d3842f12113dd63738e569ee70d6c28e87330e22317435a86e90786080c2e74b8f88e20b6c5c74c59802e02ec00b8c591a4e03c41d28f4b01323d4c56e8f6f8b6a2df65be87329ea7068c1ad8d0507860a0c35985570e2d3d361a490a09e97349c4fd8a0706b616d439986c108020f544f44be797ce16fa62cc0170176316278cc7170e023b7262ccc77002e316235bc0f107861ac435b86bd0c8210047fc83d30232116262cc51d01e216dc2df86811e3231642e4844f201a0b4a62ccf4b0b6e147404c8c59023211641a483b29e9703c42db851d0e2e1c0439986c10b7e1a041d28eab13fe27f476e8e6313f13d1e8728d769e3314741d28f190b6e1ccc35a83a51e8b02641e04f3983460a1278ccf190afa16dc28e80f11e3f1ccc36085bf0d023f9c14084330aba10041ad89ce9e3327fc772c51b1d553b7624e852f0a1d3aae1ad85138b6e144a5d5c35b077d0e862a4824704d9053e1d08b951756053a72ed0290b7d395e21385ce9aab0b5c13a82f1059d349e290852513f5053e16d812b029d31de00b83b3006615960fd824518ed0e8601883b281772e541d9803306960cf41d04017802e117c16c80bb1a4e355418389408177159416c801708be3e4c05d8eab08ce2e1c55682d908d624ec72b85670af20b3449982e31cba3c9475bc50111e539763938693062a096474f40bb8aca005c1d281ef05b2117c7c98467149e02ec5c3c46b12712ab6235891e949f11ac49b40bb88d6395c2bc89330936386c37f86e90d86248a00bc2d90aca02ec00b8f93089e0b4c2b8827b0766007c19e80a1045612fc0d8401785b2159405d8eb7170e005c5278ab5156616d42be8a531fce148472e8aa894a72ab454d4a4f8aca005c16c80bb1d563e041d28edd14a6395c2b085630af22934721852d0a5e139c5274edd8b6e0b641d28e570ace0b34171851d0e663a1c35a8259045202541e04ed184b21522739d0a50505005e16c856501763adc00b8b87964e0c244a0c0930766009c05f47f389e6432200bc0bb0aca005c3f9895d12be16d472b85791b36254c2908e6c8fe7159416c8eb7074a11b472b8b870ace15e409682cd01e21fcc56d8ae306b616d44a040178aca02ec1d280170b6e0b642368e570af2147439987170d6a1bac768895506b639ca768cf1f1cd9005e2db82d90176024c2368e57170e15e408c812d0a3a316404a8229002e400a3f9cdc3085e10cc3f990689b8742546e14eb784ce0ecc114801f01413aae1358e9f844a3a767af82289d1715f42c089449d0715742004e6d8b7e1ccc3838fe70d021b0438e854f0afa16a473683fb0962255a739c5cf0786065c04a822a9ccb14bc7214e639f0610ac62f40bb817639762bc8e569c033b2c2d14cb39c020eca652cca5196604dc6244e5788da3ffa729c3e7025e1162724c1a1207d3606217893e9ad70bdc69385e3089e1e2e2b6878a954f13cc2d249418a42144e39986b5077d02ee0f7856505b20e942898751128202ea519c35b037902ee8688a3318ba2a9c5598aaf093215fc27980bb03422662553cc5d06b61484553895d147603c48518d058cfe1a0436085bf0aaa1002553cc5d21a237ec62e8e49037a3602519d0d11466394c5544a3394662b145534a338b6e2b1428e89511a0a28ca671c35b152f14840de49418aee164463a8f93058a11348734751860a16642f1451383de3e042b282d9074a25042898c5d156a2a6c2908a970ea22ab62188a6a952f161c2da8fe70ea335ac5594513955a2aa454b8ac50b6a161c28e8aa70b7e338c2898681092e156c2968d7715563f9c14084310ea1250616c89411ad711b47c94ac58a3a35aa4a0c1ef0aca0e945628c5d128237ec571895d159a16d4078835b0a420f546bc494198ba25040788e4915c616d41ad85211c9b409c2014e49a12a169c38e8679202a39224a0c95d1282257c2c085b51c992b162b2846d1e3e394c2db8ac501e2255449f851d18412b162db8e57158a14741ea900a9caf16dc84a851d1fcd394e56d8ac31a3e254a726c5211fcd392e13a904e9c931aec1fe83fb01e239241ad89529c9316dc28e87068acb11c40958564964f2c9c2f14e4782321112722c27506060b3200bc017004a429a5cbc271172d390e2db849b0a36438a720c0931cde1044209833d01ea00d271fc58708f6175a5f6c093006a03e45f64e3d8856403a3fec0610ff90c5e17383169c7700c400f80fe9c7303b41404e2585c60a3a70dc51b1fc938462ae827e9c1f162417385d49c1b160c2d24d898b6e12742bf87131b11382636086ec815f1cb467186cf015d38061a5833d097d37ee217843314e937c61548dcb82d203840984dc38b4e36fe38e86790d76317a6dbc55d07f936ae5cb85a89b4316d467d4d9b885e25026c4c71d0b490ce638387110e3a3ac419c85a49b0303c44ac4d7b893e35da6bcd027080135de2c984e69ae703c442e4d6b893a338a277c4ef0e3935a61eb8fe31d6e0fea6b3c0f112953576078884a9aab)))) (q (q (ReplayFast.packedGroup 6 0x144e08c81ef05a5053e29785850ba505161eb9084812f09c43898ec8802f0ed41d280170a3217042e285290a4e025c0a290d10ea2144c2988685029e241c4998935122e24e40d1849b1d551a164f08aa9155e288455981a30b1a3c720a7c14f1d6e2aaa0a7c5b721a236e42358f4513be247c4db4145812e005c2948519074a053c0a28ab5149e16d449b8d9b13c1051600b8529029e025c0a2893b074a149c4998529120e068c28c849b12460d5c25c86e50dde1bec3408edd0a1e39b449a852d1e36245a2f8c423188905160a285b7002e14a404b85270a320e946c08aa70b6e3e0429385290b8e14641d289e513c611ac3838c5d1c862ab434281ef0a5a35dc2758f1b0ae206dc4db82cd04e2162471244f1a1b6428a1a5c19d1329051604b80170b6e14641d28aa70a3214a429381450b6e279423587070e3a31620a2c3a51b01025e00b85270a5217142e08519074a025c86885130a6205141a5895312ba28cc4ac434b98ee2b6c2788a04828b005c04b85310b8a1704289834b0be2149c1d281451e8e25520a2d12901260e947a381448a6317145f141458ea2434429385190a6205122f8d0d10a520e942f889111406119c5c881ef158917c689480930be243442948519074a119c1ad8c5d037a07bc5c7890c8be3149c294890b0a6317147728b910d222d5a289c59118ea0ecc872834908b20b1c2ba43d983de386a1a5c4690b6e005c04b85290a321c4475883d901e21d448518874812f005c29385290a320e940a780970696257c4a9890f0b6a068c23385128697149c2948519069513c62348d1086970d2c27880f108d235aa278c0f108d23d2a1a5c46915ba27ec04c8f6e812f0e942db809708ce3dcc1a543dba126100a1a5c0170a4e14a40a783db08ce14641a543db812e005c28c83d98132119c2db83a516f9025e04b80170a320e946da4097802e14a40a780970b6e149c28c89ff1216119c3888eb10e661b0407883d91cc627f21ecc0f108ce15f478f40978a4e13c42948519074a27e404b890d1cae244a04bc35b08ce14a42e28519074a03c435b80971ee20d6c23385b71c861c5c62e87330a6214bc37586c10f92173c200819b20a20f641ed85f09ee314a428c8f709eeb09d482082f10b2a0ac42fc82a69ee3119c2db87170dd6173c7a9c1a112e927e62db85270a5214644ff8f5313f1395e76e86ff0dd2395a7a9c4671e313d1e23385b71ee5053e2e2814e9e37166c7c08f709dcb04b418484590ad6178a743cfe90a1d399621590d4960309c42c685ee89a7127429784d295ef06844b34aad93ba39944ef4a4da14a0a121a5c427035a436c1a5492f834624765cb8e7087f3169c38e86e70cf22dbc1fc828486970a1434085bf01fa2c0205dc285050215742a884010962169200bc017074a0d2c868875115ee02ec48e892f120e24dc49a8917126614740d1849d1cda19f43758701096a143c279852d1272271e2c885de925f005c1a58af7017624743a883a5125e27845278a211a4e3b94554492f95ee24bc3a883a50a3a3a1c5568a4d138e282c772c1a3013209c4772867d04fd3a1e1d28e869d6f11ac75b4ee58d660f0275bc5b71c861c442968eb10bbe16445118fab13c53a1e28e85b71b7211ac721852d0bca0b8c7688e869d57163478d4db98a3a36062db89dd154f11ac6cd491f8b1a13cc795491d802e0d2c57b875121a22a9c48f890f12b22474693895306b6068c24c8271222a12e248fc3a50ea22bdc8688d810a3a43446da85b712a22554233891e9b6b119c7554d818a3a05142338ee4828b16dc4a8891908ce12742c682710e2205147f38eb107da0a0257bc47117c52a9e1a58751002e2a9c69380f108d20e9457b835b1a0a428c4df8d6b81323d4a57bcd27026627ec51a809921461a041d985bf0062007c04f810115ed31de078846918ed34461ad80990d6d31de6fd8dc2954f005c1a58751074a14742db84690b7e1ccc34086b51d5603c42348aa701320f0c1aa90a314252a9e85189bc925f0b5c6b5491f893a1c5c2c887010e97177c296850e889b15fc553434b802e02ec63b8b8f1a22005c22684671276241c527845f0b7a24cc24d81a30696410416b8f93122e24e42c48d808697005c63b8b8f089a119c68889071266068c49d8a4f08be16f47c0891f1b6a24e42bb8f93076600cc00f8349069606cc22c892f057e0b042ba85950e96245a6dac49b0afa360675b8e809a2311ac226474ba08e0b9c6888db9084636d2226cc77171e005c226874b1276241c6c080bb126536061d289370a3e16d438b87011dba24d438886e91f02126c0d18e43096a14b475b8f4712711d2e00b844d0e96278404c8ab5074a14947b7474b802e02ec2268017074a36043a583a50a3a16dc38b87011dba366c7c083a513ba278c4ef8e430b2614b47b8d0e509cd360628e874b1b023d162db8d9b8e661ad47a24d818a3a16dc383871d13ba31662be85a50a02259a3a5c5b70a3a1ccc35a8f4513c9113663b8b8f002e3164226895f121e1d2c05d89528e9716d429281a30a270d6c289895d0e661c4436086e90972156424c83fb12b210ac7c145138b6a1ccc38886c10dd212e42ac8d9b07f5113600b80bb002e31dc5c78c59074a360428e85b71f020e9428987170e021d2c82082d71ee6255c4aa8edd0aee3e4c4a8844d089e) (q (ReplayFast.packedGroup 6 0x39ac5114a2f8d0a2aca222c5b922360b6c8558445127228bc34289e0945f24e42dc849b07b226dc8a989d8888b42ac2dc911b05b616fc3408445145e0f5c3424a2f9f56288225cd11b102a12e47fb8aa51377406c55f44b9902a42ac25c89f3228226ec4ed89e7093609c42c783d5215d12e685584b9157a2a8c5178fab06b619fc3608ea28973068c88d85b709361c5c37584b906ae22a27f2c6910bbd24e61eb893892170f5c4854bd7860e3f94166481588ea12145eb88149c7f11ec71f49ed84e227b4833515785b60bdc7f4812322ad3fce517892f13e53f567f9868104fe068c8a091769ce7068c7398b6e9a7715f469d896696fb3abc19549ed88562df420949c393da0f744e14f6f8b6e118c7ea4db59b6a12d2253c4a5094d38fe1ee87331c7e1b5c1718f6f08853ce63888eb10dd23ce28bcc1a307e527ee23d89fa9e3f0d3c78f5177a0ce26fa610d16513d2349c61051758a36458a8adc51b0b72458c4dc8bed184227b24dcc5b91842419c4dc49fb8e3a1c6c3688e7513f6110a88cc51b033e456a66fccdf096938f64ed89bb13ce0f5404b43d38346148c88c83d30346160c138827f0cfa1a043758727097238f42d35173a22a2dba8b8c1a30e22451e3748eb1050a09fc076855b228e105a7c3c1a304e23e1a8b7c51921a5289e2c08583144d270e04b89c29b37146c6cd516d833e266a8b5c5f902463d2a8b4c6650d1d3e36291851b14093ce629181a31e723e347f55167a28227cc4dd851b20cd4596291916383463faa8b0c53921a23e942a44cdf8dd6337a8acc19f22b216a28adc50122b5025e2c1809687f31c2436943f387f20fcc1fa8026a2bf163c2af515d8a46146c4f0515b8b46456673f8ca8a2af3abc1934fef9c122dba1dfcfef077d3dce2db8f72a23309c488c4f238b0e0f7423d8f231d79403e16d802f201d3e1e2c78f871cd945562f786e51951454e3848710a29f163c1388f86a29b0acc85b4f5383463d4a4b5c1a112d51c26138858f0e1143ae8758be2a08f411c089802f04fa2f8a8a4c1a306ae2dba7b9c3ab1ee536de3888e8f0d7a36da8a3c34f097145163738b6e9d773aec73651438342450a3e4c5b70f91450e73690a5195145062dc85b713e544ee88a8ca8a26716e42db8ad0a1c306ec26a508fa1c2143a6b4c4770256423a289c3ab077d11161d585b90e5a3174289844487b30eac1ad86a51ad21afc08c870107b20b4a898c5910b61406e1ad901aa253068c887414586b6051288dc51d1a4d44461a38388888b1b3c37d8444a21f16dc74885cea1d7007401790eaa207052c0a6805501fd43f612a860ca1f312fc02f81aa8a6316dc29850f38b4e39dc2ea50ef8a5a11e44e350ed8766007c875c0ff0295439e51389e71cae2672871c55d1e8d11161d58e79088a156423c850f0a5a271a86cc05f1daf3b5c1b250d785360b32855c3051d55429e12d910e9fd30bdc7f4474b8b6a16dc571465d86aa3a922f5c4790e9507c60c185eb0cba07c2850c18920dd3fd62c08ff4a127149c88650898ada1782723c4791c8d41ce1a7906d8a4e131a835c5250a3a2782831c01d00660d9282ac54f210941362bc849f20993a062db8e809fd73fcc3408feb04fd40de23c814ea05b16e42db8aa2a053160c2bf8a1ea04f09c42c1828e9beb380c63d8df500862fd280ec25b06293b3e05a8ecea0370f54842475b80c21d6a6b4c4611ad1385e80682cc9c0b3a342754d71811e00ac5f14bfb9a4a37645fd8e051ae234cc70b4eb3a08e045c05e8eb2947315f42c1857f1471405608882a4a027028c0a8500f824e2f8a5f6c2db1cc6049c16d8e6317da048c088500d84f609f401a4fe985a20b3c048856d1fd11e2e3c58fd8a0170bdc1924ffb875623227fbc5b90b6e2b527f9c7271fe53fae2ab85511fcd3fa617b8eb305a23f9612885e097db09d4182859917da0aba7ecc2f70bc53f5639686cf1cf13f2e23190669f8314742928a068a231274297851120e13e5e28e852514093dc621584189d930f4c2ae8ec89edf046416747478e8e17527a5c2f104ea43727a3c19d04fd3d1608c8e789e3f0f4c2084f1d839a3c6e74684ec9d9f02f40b98eb29d9338e420b4eb7832e3c2a755c59504ea389616d8e249d0316d42dc8ad69cd70464731c275060a0b3a72bc19d1cd905162dc81449ca7127c2614e25859e0b3409181270bf24372395c72b0a96155c8554db99e4a2d9e740871d0ab62d9a6dac551222913be27785a89b37281c2918adc9b0314a47ff4adf8a4e32ca56dcadb140a2a3c56f8a3b0346148c27a8e6d214a40fa6bbc52318ed35ae29d84eb1a23091c2a44017802e0ed2685c9f51f5628c263bc1a31cb931660d181a112e52fb62fc82cc97c70b4c167824f03f52e4613890aa96fb03b4747497f89fe25fa5abc57d1589261e27f898692d7068c4b54ac58b022b02557ce7f0b452ab623783df0822409419e8aa780ba0d9a527c33d07651cae7f387110aa2342a013ca4d16dd005e00b872b07be11bc72983b30066009c00f8bec946709d418082cc9407032c2f446f38dfe1bcc26a49fd88de0f7c02f805b082d27ee7678119202527e62bb82750b2a15d24efc56d09d924e61ee89d8923f09d416a491385ce3e5a488c51b20da4332485c3dd15391f2674890cc8d6f1a04735468586b64212298c51f0e65) (ReplayFast.packedGroup 6 0xb6c07b8181059e0b34091812b02820d342fc82db208e12340a2857b08ea0b6c09980171f6201fc0d68445097224820c0c14508720adc16d84750af6172c7c681af218a048c09582c9061e092412b8253076a06041a6468588ea0b6c051814c8a630aec152434d8e962b54571868f15990c260d189eb13ea1a3c5044181826605040d685cf097206020d7c1450af611d416d85cb035e0c24298856d069914c623a857b05b6172c18490d51ae2403c1668a1f1d6617e41a6856b08220adc7d88ed517f50d362a085e0861315ec23a82db0b960c1489883090ae615b41628685069a2bfc1da874486130c2418384750af60b6c2e58d710a6244ac05f4745856e38cc7158df70a1a239a2a1c47505b6052a298c475060a0c2416d8d71060e10442b585b10ffa02fa1a6c5410bbd06be23a81450af60b6c2e5813308722fb482387fd056e1d142b9856d04f61a1468581fb0a621a1c2f082d115b607641c38543011e0ed41a681510c4e06bc22284b919a62fe47018e1516c235ba1a6c5710ae603dc206834d201914c63a2847505b60b1c0a58745061209ec2b68d0b03f605142bd843908ea2fb415b87fd05b6172c07b840d0366124409990d11fca177c0ec808d0fa6150c0d185308e8b051421c87fd0e8a0b6c6b88a0b09223ff2490cdad18f6380c70a8dd71ade0c4c76d474594160b6c0a284390ffa0c1c83445cf9b3236cc2868dac8303375c0c08df48a63363c6ce8c6d1b3236a40c2804517e912e61d5896a895b126c28744459776343c6c78d9d1b4e34cc6ac405788ea054402b83f388ea404a13ec47505b609f42b3856d0972172a1ecc4611ee509f684e82db05ee0b34193826922a2455a0a2c14507b209d4137827d0e8a349c7f98fd508c211120a2c3f30a360f6413a827d0e8a12b40d1814508ce459a256c4671fd50fce1ec827504fa0fcc3a2853113b50fce28d85b707e63f2c4db43f388c645d21ecc27d095a0f641f985cf1242119c88d8c4c9243366c56b892087e7457455a85cf088a31321ecc4ad05b609f44dc85cf13ca0f6428d89f70afa31344b583f293cb09f44dc851b0b6e27942308f3893cb09f425689b90b9e146c2db89e50afa45e461449e58a36068c7f58ac507e526e624d851b095a09f42e789b91a7627924dcc51b04fa26e40d184631fd526e624d851b0346337c27f8a649273118c6264531925e286a256c27d102a287c29889391fe616e423083d722ca26fc48e8097095a419a49cca1f102a146c49c84611372118428d85b71e7124e624d85b71c7a45940d18a2707e514c650f827d0a6227844978a208a63205450f827d0a6224e44ed4a1f8b320c14712453184fa205424d915d143e118c13e881522ba126c16d8a1f205a14c250fc9db0346337c48e84f314362a844f1c3050d0d24e616d89b7075639c438e86d1053a386c0f782d312723d12298d0670a621c4438b86d70e3e1c041d587f31c36287c0f790d11c8e0b4a4e0c1a31b56156c66f49bb860a18ca490d163140d242e2da85b7156911162318aa287f30b9c18a427d87f209f422246d38256440a25cc2f7064e150c2f044459f1a09d4137857309721d2c3a290ab12161b4c24d89bb07ae11145048921138126ee89489f49217278c63b8a2289731a147fb90ab137612e4369ca0515aa28ec1ad86d28973126c25c83d7088a27ac48589c0888b068c1ad844489732afc1ea84b893773fdc54e89e31566288c55283dd14a109f616d847504fa159c4dd9103058e28667d88326937709d42b689a7856616ba485c35b22bd1d1613e857308ea0b6c09590ed08b91c260d18af68da73eac84886a48d0b121480844459fde1a921fcc44522360fe43a582db0d0a173c85589bb12161d2c1ec8a2e8d0b1d2c16d8a9d156e173c8558e3f1549173e16d8475025643aa1fcd11b07f23dd48aa811902563a040d683630b9e1a1423083d70da60d6c47486a50d721b3c221847b11911b4e16d83d88d0b22f434289d914324504531468587ba1b4c23d846307ba1a12369c9e514de28944cd85030b1e4522342c4430e121b4a2e7d14f06b6173c4d38a7d0342292a2e7c68513ce068c2e790a521cd1a161ad83d508ce0fec35f86eb12d62dba1fcd11b05b645540958e8107f21a143a2814588c205123a2cab515361a3e2318e3e8d0b3a0455e868515450fe68aa812b1d02046416d911b0d1e0fe41ec89d908c6068c2df8f6f0d0238421fcd15502563a0408c82db228a454c1fc8eab05c6118c79143f988f60f741fc846308861b5c3a2870d0a6226da8a2c3dd22aa046416d83d922d91a3e88d868f152a279c0d18467221d1a3e740911b0d0a1a3a525c5031b791a161ea84670d091a3e4ed8a4b0346453c755899305c6096c532831506ae4514347516d93ca45b473c86d30dd22dbc1ab8a6ea2ab0b6c23a90ea9d9f0b6c0918ecea2a7118471f4ad795ae118455a51498936068c13891549f0f16e471f8a74888b20542228f872157118c2338aa49f0f205423184672156453a528c49b1f0d282e16d830902460b3a384c49b0dd21c244db914914190fe65288a0b149239e424d83f8a0370d5c80d514f9546276c50d8a652283068c13890af86ae45ca80dc5032175342e183853d0bc112e6518914f1a15111625c8445121616e488d82db145e126c38883d9121616e454e87091ede))) (q (q (ReplayFast.packedGroup 6 0x9540eb4b6796ce15346da4b6796ce16926d6c53909cd36ae7838e6c9b53127c8498cf71db2369e02f8f1b039a06aa2e9c57f0a5e174a6cdc56f21ca11726ccc28f0526058c0844d7184fa22126b7c6f50e851aae35585a29ab311ac6d04d3b85ba3d42517c05f145d349e29490d2981b10bc6069008927301cc34289389a1f13442668e268f5f08cc3d74ab58076034409a80c7023a2ad403b4cd3879a43c2654c091049a02fa63dc3c7066a0dea3bbc15b0eed31de07085328c3700ec30d4c6d82ca3e42353c6bb0d4d176e2b6856b0256404416d85da98b304ac611c2db059d308607890a2983311dc756440388d2100a2fac5f50b453056294826b0a91303638e86bb1d450a3614684c497f7138c4df44ad8a3612b25fac51b219901ae0b9806a9767030c5d941a78a56069a5f6c067223d2fa61218ef88c2b019430a4bd782b23f422ffc0c70bfd2e4e032913e96df055c51340fb80ba3a8407d4b618b22177c12b8c7495ef1254239847501f92b8e29391610d0d1976233865c95b701741b240e78bc209445eb82d101ce04c217ec2ff05fa02fa56cc2d720152b5e82082f1041e0c9a56ac05900ba051a569c08f01261172503c2bd181a281c6114acb8ad615b40754ac589420d7c25f411b818a046a50dca1b098d2ade2b8856905512ad631785fc956713842ba4aa585be3f3a550c59b09d9069e25181a709812a760a8814d01ba4192549c52720011d9e2518a4a8d1f1d9c3474181830210bc2198a4295233b9c0794a8d811e02441694a2f812628ba53ec0b704d926c628284f91361294e2938cf721b24432528c0bd04d9292e29384c094930b7c2e7418b8ae2062c87c4a3f805e3f7a51ecabf07562b3251dc05f097d28be19e8034945300243714a27819e0422511c26b0459287e15c912294370d9425084c089bf0aac26f82a69433149c2bc8a1585b6173a508c2570a7d0a462c48290941706bc28f8da0940f0e3460a49f7857638c2094c47107ce04a40a04125824a11624e8c4fb13a127962cd82770ae9276e28e8ab493b3149410649c3951a13ec4c747fd8ffa2eec8808d8e936f0aac072857484ef09dc4e147fd936e1ff24e1c279006927065c98423183126fe12a81d2937315f4879460b8afa182a3a2c4790e8926de0f381db1795261e5ff89399c0e07846ee492f87ba11ec762492188ee39bc01a80f508251ff66e4910117d1184603486108f9f017407f474b88ea3e4a342c6851b9207945f4474588e2115a3a0cebb1c1d1b0e15d90148d1f15fc565468583c607b45e545cf88ea172a25cc2f31f4d0fce45b842f11850f4e1f283b2828b051445f434d886227a2184c43311690ade2c183d284fb09f4219842f139509f64ec8431139106be6fd8a52830329042188a48828b22c421688ca804f11d416d81450af6009c8b78181035e0adc13e834d0afa0c241f98a15137e13fc13d43f3925e220a184c57d0b4e1c7437382cb12720c221a6ce81069a28f45038a9106ae09c40d184ff0f8209fa1a6c49b069a28ac1f98a16869b126c49789c313ed0ade23a857b05b60d342e5418188ea05142bd82db004e06040d7c2f1143106060138475028a15ec16d85cb04fa06bc862812b030106be13e8439035e09bc47388b10b9e22120d7c05711ce06bc25c88b1110a173c2ae8271056e28a22e7c1a3215d12e65048a3f22822a4a0d7c9f51462450453f4027835e09d41378027028a15ec23a82db0b96446c1a684b91fe6118c7ea44b9897213fc2d48e7f05950d3609590c4835f051488d8027069a06ba1f9c58109fe2abc36141af80ae3a041f985a90e3a06bc3838463138227ca2a1c46314f906be2d4871d0dce126c65481a3035e1b0c49c89cc87e7015c16d84ff07e62a4453e84631f0d0fce02b854308c60fca2a1c501130d1506231871089730c2423183f322ca274a1f9cc4d22b50d361f98027028a287c02b834d0b521c7437382cb1fe616e42318c2087e7009c27f834d943e17340a28057004e0c2423185b922b63082184c9cd125e2842165c49b0d850ade23d8e8484f7068c6dc41af8d86275a013c14508ea009c0d7857304de15b413d82750826104407680f7069e16c40d982b71b5e1f3c7208e2b05960c240d18a0486130eac73989f4859704ac22e41af835e051402b8027030311d424a8ecf0919015e16d83df02562f8c0198180804f06bc0a2847505b610e47c6874b00ae09d40138543023204ac1a6849b06120fcc1668e2503de15ac2cd8417228e0d3c37f874122e614542ae82cb0a220eac569444588c62352165cf6f15b1009e02b827505b605140d784390e963e3423a80ed080e0b2c095834d09360c241f982cd03de451c01386ff0a2a0ee438843f385b6051421c805704ea0b2c09183010ffa41a2165c2db04ea0b3c5f1830306020094834418188ea05061d9845c80af11d40a2857b05b6172c0d784390e963e3402b857304de050420b834f030231648b98a0515aa118c8b841818256410a0a0c05704f6051421c82b705b611d42bd85cb035e03dc0d988e702821a1409182cb091a316400b85410b9d0506095868480af051421c82b705b6411c0d7874b1f1a11d40a0854302560c241a68181059a17e40a883f300ae189c00e906f088906060958123056e0b241878257076a06b42e74141828a10e415b81af1f1a) (ReplayFast.packedGroup 6 0x1e5c3434b9f8122023c16c82d097070b5c16847978f2e42dc41e809301222f745fc85390a1a30025a8c091011e2e6c5c18be50f4b1cd47b38160819302343d280c916a51e9606280c317511e5e29c80b700563bcc275420596a22edc1028bda86d71e943cb836b10792bb605a848c8f5b02dc05a8091011e0a6c390436b8126304c419836b0ffe0d5c6044797811e2e7c0468b59016e0064048802b0f5a3b1c0d88bbd15da088c1b8822b175a0b8409b879703421e22576c08d16b202445ef820314fa1e8c0f48bea8f5b132405b802b03a22f3c00c8df501222f7c0ef87ad1dfa17ca3d6c09117be02345768b588f4b385c3d684f709ea1e923d6c0b7003200ac70187ac86d700b400c836b075642644134e25983613345e74e178f6202dc00c802b1c07074c5e781df1beb06c45de4def81222f7c0498c131836143441e8d7b106d37b616f90309bcf16dc28e846b0e0d2abe5578bf49b9f16f464ac501192936ee44580f11091365e2908b668ce3160c3388e6c8ab7156c13f4d578d321b226a7c12b1aa935367b48c7a9933148c64c4d498bf601d24aac5790aee03c44aa4d378932326a3e4c51b0f9134a62bc857b1eb134060d188dc99ff214407888b499fb16348704cf98a4e2d942a44ccd9b5e2b842a44ca79bba34a41458e188de309c42c681bb1e8e13543788676994303742994c9d8af60b847e34451833e44f21a4c34908a20eda4dbc2a7055605bc4db81109933068c5b3480986de202264bc2a303a132560d08b668e4b32543928bc4992b32540f081dd1b4932566cb81e71b9d314e019802b004a007416d8e1684bf0e8c0f3825e974735846cb8d15178a34cc6dd427b8afa148c13d4b7b8af611bc2e54b65938e3e9475c4a91809a028a4dec05d0821202675183d51d691efe1ee909a8f4f04ec09a8c528e930f3c3d34715818201e236dc2fd0bc507ce1ab81f28d5711a4383466f887216b22fbc5f71bda393c2688e608bef17dc6f384cb1bdd17de26784cd1ca112062408c3e88ff11fc6194481995a04dc64e447f993204dc653447d834206744de44258f7e068c40443e3a16202fa1d1c03d1c790dd61d588588637075c0e982a10325025604a8e2484c711cc869409588e60254206849500ba15ec2e38fb1064e05cc179912b0a4e02fc016836682ff00e404d417b81ae042208fc2df02990366322862f1ef502560618ed501b20254552811f00820fac1888df504c60c6c428817f10b6191c322861d0c1203cc04d80d3109a05ec422431b862211cc1f584391d8612545d18df716f605540688a9084c70fac18880c3023e37d40208ed5012a2a9406c847310a205fc32386451e2a18743048e1100ea03cc18d809b01a605ec42d84391d8612545d183831bee33f20bdc4310b0214142d18ecb1e8d047e06c8095154a21340618ed5012a2a9406c8311069e047c5ae8ba3085610e4248826306ea05ec1f186470c862d8c5bb8f0f0db60f342118481128611f42be843d0b4e0ec43918b730d521cd427c83a287c7098c428839516ba0e0c1decd01192d098e5ae8383069e2dc46498ceb0072055c60b885110b6141421286aa823f0e0c0618ed5012a2a9406c831108e6098c0aa817b0c8a190c31786090db6047c5b88039013614941f184950e9233ac21584390762339c1e483bc87c70f8c8308c92823f0c4406180d91daa098c0aa817b0c8a18bc08f85f701ae047421e83b108fe124433787148bef17dc5b1411f8622030c06c8ed504c605540bd86450c5e0f8c3a483b1023e11fe23f839516ee10fc5b9447f99f210fc67943e388e612440b8841307c604421dec43f077a2534626847e84c70e0c72340d9826604dc09d8e0304c60e0c5b280d9174632841c98c9c81b32d9470182630706355c09b813b08e615ec21584390922390409d8b5d01b20dd60ad8157192903665ae8383027603641ba8c95079a324a1bace7300720e0c09d80c3062205f43238f1500ea0dd4465850519f20f34676437586ea34040f68ccc81b32d7401c838301860c4406c8cff02fa191c78a80751a020e540f68cd1063e3332680ccf9084633b206ccb5d07060b8c18880d919ff324c2fbc395192d036601c8063018602140be88cb0c8e190c78a8f010dc601d4084810b0a0a06e406c85830b4617dc1474b659c06098c76a8d57026e04ec5b28061011e12e25d1c4731c7d098e6ab8ed5026e380c18884730af6103424a81731ce60b5c86982f3065644ac131808f017d192e1ce83931a6d098e79f912b02e6030c67f815702fa191c3258f150cea098c1c18ba284c72e741318b9b012202fa12fcf4f04bd2e8e5d1803900ea353c6a481e11dea353267fccff16f60e746804e73863a3ec26abcd5705ae0c92723cb651c8332741ca8ca29c7f125422984129aaf15ec2398e3322092e9e1b3803101f12e8e5d1839307222e9a5d1cba3072a355a6a4cb9f1a92353c01c8e3d83ce01d267ecb7b19fe0e4c67e4e3386423ec2715c41f0869098e100823104c538962398e158af6434a708c03900ed380e239857b21a614a404c88769bf702644424df782e204526fac0cf02ae04ec0208a91952205f26dcc18f049a07426dac1d7017a0452009c6a106fa00360068013036936ce0f58b6a9b3301940338292829314a40a4401585263664032801488b311b424284589b5f)) (q (ReplayFast.packedGroup 6 0x263a0cac72503d2065414441e98e4a07a40f581df17910c3e00e803306d106ce0788e831d1d02ee24f85390b2e0c3c27340938ade15ac6d6402181260234047802108c61fe418f814708d61e3a010c093004200a400c8505017606cc07c40bb811a023c0a3846b0f11024e0148019017642641f1813301f2024c3b783ab0efd024e049808d011e32bc1b88d450276316a1f1c74f03670b6c7e140bb811a00a400c808f01fe051c3a78019005203fc1f1808d011e051c3b2802118aa0dc43ba877f0b6e142c38387331d1e1c4438e86c104e23ac405d87d5050a06cc21243e3803200a407f808d011e051c3b2877f0e9e0dc462a8527016e023404785b70a1a142c3998ca51d1e1c44360855d04e23ac414281972126131c29f834f0802045c3ea4371812602340478caf193d0c7e84c8029003203fa18ec3ab0a3a423c220430f870633da147c02d00520fa2010c021005a3a32111c1d109d105862b6857109cd032601c85090e2a031637c860480430314064875302c2165401085af0366024404782230536247a0b0c16100420aca111c0b7003200ac13681ab0329058605a80b70042024404790b7061e16bc2b682d48043008405a80b71d8e0f8c00c80910056023c5db82f70e4215b42d7831f02c206ac3a9819583ca07b40f58d8c82c3023400c80910056088c34d81b0819303143db81eb03da079405b8019012200ac04780c902c2247c0d9826d0356363414d8d9c82c303143db81e503d6032405b80b50042006401583e3056a24e46c7837104da06c41478483173d03260478d55176e0bdc3ee82e3108609c42c48f0c818b03140648161032a149c18e448184ea2a3218ec091011e247c08b8a110a910b462678c1a8367024404781b2832b032405b8091011e065413681b384ea3a6209cc13918c10656064808f1aa9058606280c902c215143aa4161a1261a6c84640c9818a032405b80b500420f8c2418194819303240628161016e0064048802b011e09b42938bb7063a0b4c0d585710981058606481b30122023c0b08b9f05ee3a6418f872f0ada16bc41c4161818a14ac0d980b7051e269c2c881610a7e1cbc6f7428f811a02443ee88390f6e16340dd8271173e0b64171822b051e065c6d540c983660322102cd430901032606282d10d36032417b82048d370234048852b0d35081600c802b035608148a687d281931b7416880c5016e02d4046808f061e284439782d71bde03243d88fc303c61e645a98b9d026e2ea236ec2d1018a02dc01581d1090702dc05a8091011e43ec24185970e4108160468091040a1b745a781ff16a51b76100820317710b4636e80c5107a16dc3ee8091011e0b541688b9f0ae615c42e385c905b61f4c56984c10f3e147c413819708ca397236ec6dd18ea1dae24890d48dbb031405b86dd0a7e1cd629385488e5f02dc29f802b03b21cbc71246dd816e149c36e472f899e032236ec49f0b2613b4582910c8d370b6411444838ada20020cac4eb0122023c16a819513bd10fe61884b118790dae236845c818b03140d9c01900fd045e048808f060a247a062c117018a0dac05b8019012200ac04782751d3206cc21f84cf09061f1c84f81d31769120e1b584cf003200ac0d980c509ee02dc01581d30f46068c5da443f803200ac048808f04ea3a640d99041016e20ac3e581a303a61ec41368289a2122ed208bc0c506d6045c14480c9816e14fc05b802b03b2024c5e8809101922f642658836822f045c144c4cf0ef5045e3bd8029016a02dc01581d90512045c5c04289816e00ac0ec85cd05122f5421f841f09222f4a21fc7f509ea204a144c08f173205740498bd1066a0f1c0168019084610fc24186dd1e1e0dec1c683671799058605b802b03b202d401481610b2220e408b881d099e132c5c08bd9084617645ea41618ada02dc05a8091011e1c8416a40c9978e14345ec40c5816e02d4048808f0f2e0314064856d0b361c82064c72f05120584062879709920dac05b80b500320244015808f0d3615c439087351d8e16bc0d887ad1d3209b406487e908461daa3f4c0930106023c60e8ba517862f545f783c702ba17a239ac093104e20f440e84230756307234dc0c5016e00ac2768c9709da03143cb869a8e5f03143cb8093011e11b422e856b0ade15cc276869b8f5a16bc41987b70a061ffa144c79715d905860b080b5005204420b0c093171a02345a4802d00320a22062c79706d6024c046802d00321fa45ed908b02c203145a48b8d05130eec1b38b8882c32bb40498091011e11b422e857305a903165ed908b16aa132404680290122023c0628b5f174a2f9411d81610d363bec317905120c22f0c09981391eaa2dda0b0c093183a0cd41e3802d00320df41c68367181d03162c984c9012600b400c8091079a108c0628be1047605841c0832f181619bc1b44161811e024c5d0809117c202345ad869b1df618bc8289061177e04cc3978f7c818b1324046808f0e6a1a6c3178289018a2d2c06b8160851302440478b9b01ae2d42062c4c90e6a3c3c1e6816300d2020c047823b17ba3c440628b9d21660a225aac093180a02345aa8593005a006433783690776300a5eec0d70f491fa63f48bdb811e024448f47e98fd22edc15a47e98f2e210c048808f123e1f745ed8bb70fd12f6e1738bf2976f02440478b828f2f) (ReplayFast.packedGroup 6 0x2001c74f187500066178c2b168e001c0638001189201f40c38c31007a01d42fd86230166054c0b5802520b20422000cb47018e001c0a98175003a00240008003007a1854618823701661a3461b4009800e00740638153021601d4004907e8217018c0038153018e007479a8ef7185a090c0b58c3a800f02046238b47017a07ac6188c39160a0a7c14d800680fb02f40e98c4717f630fc0e882870992054c0ff8b47072a097c62283cd0ea630ac211807d1d2a042a12fc17102e6001e6158007185d07fe623807f1daa0144729843f10d507a62398416831f0a7c3cf4175879e0f2c05cc7a3187d01f6211837e803b0a1c05e81d11b72061c61a8c31011208f400e86f900fa2d1a00ec287017a074400e807f0167311c003cb47018e30ec0a980bd017202d457a80b31892063c0f481eb186230e40c38b0520fa13941508297050e132426d8c3f0aea0e540ba8c4502da30b482c8ef1210218b47498c3d0d4618043b7807707ce001c1be83c720b507a60c780b318922d1c0638c3b02a602f40318af503d20a1c76f8c31007a36bc0e88db900ea132427084e3186a3c540c98c3f0eea3f6c1e68c41069231120f4c0b318922d1c063815303fe30c401e8f3500ea30b42fd816d0c463114085842303d230fa0ffc0b318922d1c0638c3b09ca30fc1ca817500f631142fd816d0c463bc4616418f968e031c61d8153017a30dc11a831303da063c1438f8b0c99063e5a38c3b062608d40638b051862097c0fe81ff186a063c0fd40b3968e031c61d8153017a1ec40598c2d02da31142e884dd186e07b4177873d050e19cc5828f15074630c226ecb47018e02cc616816d188a0f443d88c3b02a602f405c80b500c62bd42f681eb186230e40c38b0502ea41f414382a1052e30fc26e857501d21dbc61e8f49210228a42fd45ed988a0f442f682871dbe30c474d8db9011230d22f6cc3b188a17441e8852d018e054c32686df17d213242f2907d0f723a6c61842ef818e0c4c0f68f3d05dd139605e84e320f105d60638153072a108c1e68611048608d462481058a8a30da059c7b102a62d1c0438105187e132c1e783950bda02cc0f5818718610416082811902ea021c3d88b4715ea1f1c019818718620e240f584e51d36064c1e5834918811f1e3d88b470166035e1e587a28167035c0438153017a02ca3d8c0bd168e02ac11e8243046e30d461d8c37031e05bc0b58c2b185a1a34618803d03d63cd43d6c28703a11a361818ede836b018c12084cd000b06d437180051a9107260388021017e41741178253049230d46198c37030a07240e286570d1a3e6428687a39f02310237cc173185e1be462245f180fe2d1a012c02b004a1e8c27185f08f4700cc0158025071217c62f88c3e8f3f074401781128f330e6c3cbc389067630f20e4c021099a3dfc624400f849a30d40448247186e019411786e30c8630bc189817c8017058c032828b00163c447898651001e0722005c0090016444a3c7c22f048e09246198c3b030a0a2c3c4c1c90c5243a23bfc23103fe09823bdc021188d1dd6044823b1e211dbe1a090528ecb2d746164755899e311a2f8cfa30be1113e12883b3076a00cc2278d8103f51d4e14f8c388e9f0a6c61c47379f0230fa397c08916751c960f18c468e4330ec39e8c2e8dbb11541da469b819630ba342c155185d18667758c2a8a6b187c618450b89a20cbc1e7838086e30b641b844259ae62302111c87901e2211a092c47102490846197904883d32fec2718033071106c636e850b084a07a42a285630ac2088c27385791d1a3e04019801f03622c3c589853504220eec57d4535962e15e42bd8b0d1f022c4c2868a8306b629aa111c1e90a8a15e42bb8267044641f40e98b15162e00cc1c48b1109961862111c42503d21514133826b0a6a3cc410786850712088c59b869b168a2c745918b3d050e0cbc1e7873709a23c0a111c5790aee088c30cca8b1316140454045358af215ec58a8b1716162c3c26681e513560d6c4cb450b84d615dc15d81e9165607ac431448390ca03c44224223844613342678b4084472c7c2658b1a843310bc53941e98e4207a42128b37165e0e540408aea83d31c842b185610aee099c135854503d20ad45928d29070a007411141e98e4a020439085790aee15140f482110432120c5908b0f15d62ce47c081eb166214344d684ff136507a6040872103d20e0c57541e9850e1c841c18f811d1a2bf4598850b03d21a12285c72504ce008439487211f7e05ac29a850b07063bc458341e9841e1c941ce82670a8a1c840f48383167107a62b085e10182021403180210e52054c2bc857b07961cbc30c868d06c62ccc5878b2d092207ac59a8be90ba207a2397c24307062cb2392c7210af215ec1b18b368e4315dc13582bb0dba0e6c59546f987a23a6a36ec26b010215dc15d8ae88d3715dc15a8b2a8d0b00cc00f8bfc8a6b15e42bd83631605142e1ce85770af607f429a850b090610ec5994535873a3a4c30086250c1215e42bb857b018200e404d8075026611ac281850503d62aac4aa8c828a1715e42bd836315f9120e02c8d28884b15e42bd836287d308f429a401180220dea1f1c3e31b6237740ee8bfe87c70f8c0f281df17750f8e6c781eb17950dc674c816b05990da63428986863f0e540644289831606b20f4c9af09ea))))) (q (q (q (ReplayFast.packedGroup 6 0xcec61f8395131900a60378c470002008405f4009986e311c01080cd0012008400084cd099e312461f824b0e5100260408b47001201bc6968c32801300840408b47000200240f28264801301840408b47000201b40148c3309d63bfc61a80090be63bbc2fd807b01022d1c1cd80b880530084014406d804201b4066c029186502a60c981d280db01846248081168e00041208eff186a00242f98eef0bf601b461f83cf00c901b60408b470f32020403d8b4680cb0e542f34061804203a2028c0511e7500a60008f62803b30ac0b18618801300245a3401380060422007c3952091001e000806f195230d430186750bf61a540318021017e3d8c12a8253186e312461d869b03da0f2c7f0800705d60fa2005cc2f168e002c007810480171dec00080b30015003e05680b100de30cc38c8d3303c201841438c3b00f62bfc30083110c9205f2005cc2f168e30dc0c7825504ae30cc6998c3a800700c40728c3f005230b400183cd078e01b46224003847203ac0328c3301ca30fc0098c2b0006038c0078115189213440058c3b0492093c61b8c350e4a17cc32b86a320ee142c62083b11879003e07580651866003c62280e5187e004c61580cd01521a6c61b81c9049609140868c49186a18ac268801c822b03ac0328c33002630ac00180cd04ae094461d8c3502c60a2c7b540e381d60194619800f188a00a461680131856000c06684551882022c07181151892095c61d81630c2d04560718029185a003c6228455188210f407580651866039461f80131856000c268800b075e30ec286824f1869038e075800f188a004c61580cd01521a6c61b81c9049609140868c49186a189435680e281d7003c62280e5187e004c615841f0229019611c824d186a02240018247186e1a6c0098c2b00ca094c61d81630dc6190c617831302c605f2071c029185a039461f843d08aa1ce4620406d9882008e22a83b6801f008c619800f04a608e2007c0231866038c61d80e5187e03340098c2b001e0594211800300da3c4a071c69b186e091c11c400f804630cc0e18c370d360a1c0098c2b02ca00bc00781d08047038c61b80e5187e008c62484d10472039461f8013185603341228249186a30ec14581c518d901b60148c2d0062022c0368c408047038c0118c3681c7004c615816501ca30fc2118003019a1a6c617869d0112038c61a400d89a21c9400640e3805230b40728c3f002630ac06682c918760a2c63686891fad01b609783b6801b1a8400683808053038c0368c490047008c01480e9800202ca071cc3704721a6c0368c4901d230cc0098c2b02ba039461f8003019a00c412b8251187630d414580e302420bba036c0e91866004c615815d010e039461f800309a20f3c11c8153186e1a6c03680eb168e0a2c1508c3a82a708e40728c3f01d230cc2688013185609141248c35187606143c7828b02a6107c10ecc45022b124462140eb81ca30fc1e78013185605740018087019a1852074c02f01d603a434d821d186d03a60758349005e03a41298247187630dc08a82ee81d303ac074434981ca30fc011802900020f3c6248255017d0bbe0098c2b010e01945eb8c2e81d7004c072811901d6095411c40eb95960584273856f01d50a86124824f186e30d434d81e10e5d09967b18c3284bf30ec82e8c348393004c6158023005200047d28c3b1ec60a2c61941c58c5219820e1c247005e1eb208ac28703a903960188e8c81c718d4345865f0c6219440c2828b1762070c12d8f84802700c4071825f0472004c6248255186603941288c350036092c61b81c51dc60a1c08a41c583c217c2072c2390026312412a8c3300ce0384616824b186e1a6c150808700060334018864f0ca218bc0908f1081c708e40098c4904aa30cc1288c35030a092c61b869b04ae30ec0708c2d01ca038c0018af50992136461f8c4703c6099432a81c4802708e40098c3701c2092412280e305a9004e0098c3318720a7c08a40138e4a004a036c69b09a217a429a4013806201b41e7801280db019c34d82a104720384616808700063c8433a86fd0e42093c61a818500da072461f42a181c21a1461641c980020724623426582be000c06680310e5e048609083c7087a0edc620425f871230fa11cc0230052063e00080be822b000408a40e9805e074a001c18f045e00bc0e8818f01d23124121800281d300a41178023031e00c400d802f15ea403407481d3036b136c55940e9806200a4011801b201a063c11780cd005e000407283e701d230ac1db8c2d188206d426484e3187e07fc3d28f89188907fe87a85f905a906d60ec853f060a43dc48f418f845e008c014802f000230cc1198239186e30d480181fa82eb044461541538482108c2688788821730ec0b18c2b02be1d92084c001022102ce12580be80fb031c03b401d8dfa1982000c00101022d1a009ce8d187d000662380010013031c617400180fa000461981e502a6007461f84cf072a004c11f8c3b00123ba403d401d9f02310404580011866079400e8c4500fa054c0da8c4901663d2405cc383187902ce0008c3300ce054c2fd90750466041203ec00118660794056801d188a00961e683c9017100760008c3302a605c40b98c2b226e30ea004c15302de05ac0b98c2b20b20d446224007846e0992000c001017a063c61c40018102) (q (ReplayFast.packedGroup 6 0x183e23c861082bb04bc0ae45df941e24946108a628ac312142ef43e59fb215842b582f70bca0b5c593878b08da113c22b41f9890a12520c1c75b171e40440fc83e48087010c10181830136183c5d845f58a9615542fa46a385be0caa1b4c54706d11a8617680a28d370bdc69d469589ee44e2347c2fb055d1a36237901e83bb077468b468b8cde10e42b587708d130b6c897468585c631620a3c14b1eca051a339c51d1e5515062dc85408cc31484795465f82b605e232dc0c71f65195e20687ce89db079c5e941618ae215b42b984ed21fa058232acd050502155c2ae8d788ca314b43a0464f88ee106208dc1370235193663e813b1ae9181e6428d7d0c0e34ba31ac09900010a0e11c80f1050518b6042808b18b518ae4b0894d08f6250a13cc58104f118a6239841886bb0fdc024835c87cf15d41f2c3e707ca00d21dfc9c1184d01e603c83bf00760002312c46901e22f9a037c06f05a9186e0488b74896f12640d084b68c330bdc30bc2d7059918567388e771c1d184600b83068c0b16d472e45f382b6059468445f188d6119c49145ed88d624a22f4ce371a1e37722f3c467170d174601d80c700e9156e06380c118c9154e17b80028a6f15b42b884e8873f10b475286a7073d07ce27a849903e512de27b84b68a6b0d642af450b925613ec47844e58062007c08044e389c614042828a4489c725fc4c044e18c8e3c0408644dd81e222da26dc8bf01e2216a26ace7520e113462b880a8847f08fc11d8dc689170aec0544455a1ca115a141d091050510a61ee847b085109e62c1857d145505ee0aa817a843b161410e407b84f201ea21fc1551569042601f81088807118c3df40278956009a1a8c3510d0d057e2348ff88237057c08d428b88e60a2a177c56305dd0fa60608e10829309ac0a443bf80721c521d7c41b19a50d262cf8348868f14a41a3430788de4012073c30701cd02be2dc80ae8747146c89d43818a42443a1bfc2dd15ad0df62918b0886a343fc8b043498afa1a3a1a3c2dd144505160e8814486270b5c7f441c189163b920dcc05b1d8105ee0618fb682bb03e407e805d15e104360ae817a80cf108c03381b9021a06ec0e08ef683731a8c5c98605037201d20bfc20102fd0c260b5905c84230e34108416782ce174429b42ef8ad215c488841d784a6075a175c52919390b262a48edf070613aa155c53915cd0a862c98d7b21f6443412a8b04851710e420942658dce125c25942618b32398c13a83051be1097e23a849484bb17942a28326849f13d424c85211d2207ca126c57b2075092627e81bb1bd5090624289c6847303c42014233810a018c0609134843b127429784d4840f02642358e7b041907460e8843106110746452842f114d03fe02e840d1d4203fa0e4c5950cdd02a615482ab04a602a20e3c4390b6507162c18f2a838706840c7c7170b7e1bac340818e8327148c0d186e70cf2063e2ad84b4830b3abc0014175825612320b1c15702f1054e1a38e8c824b055c60b4121a0f604841aa898882430d6c83d411590ae03c445d4051841e0142086c3cd08460e02056c4350d921b2c34c864706f602c4056817882170f3420d837b1aae10d2084c3990eee3c5c03e410581a2186a075c14d00aa052a074c7110aa612ca072cf5d14220b32003c2dd000d038e4c78501150d035e292852113dd0336243812480e30684038828481731b9c33c90cf096901ee6aa904105e2038484182ae80db2d5c2c0857f101e2aec408806d15c62ae2036c58100da325428d8abc80e3429425b406f97e20b32036c58113390196018801f01f1018676e849d0de500a65ae82a8804b118c28e83ab077e1efa00ec3df0afa409420b842b069e2aba006c2071ef209fa005c3dd13f5002624d8096800f14a45bd40058ae215a4153400385be0c9a000c00b000a30fc0388009000e30cc1198081168e078434d80630002000c6238021017e094461a8089001a3c443978f1509923f4c3cb400d8006001461f80710002311c01080bf04ae042a001c005187e004c0068c411892001461f800100e2000c085905d186a14340038c33001600241198081168e078412e85f280070034620808b000a30fc00580710012001c619823301022d1c0f0869b00020074397800304bd00760028c3f002713241c34003801600240038c33046602045a381e10d36000c0008029038d003600287368017001461f800b01ae3122005c025188a00240038c3304661a6c0408b4703c2004c00e8c3b000a30fc038877b1f4500160018001001602c4002400b800e30cc3aa8081168e00240f082330d3601946234005822200240038c33046602045a381e10d3630ac00284c9001a31246238065079a002a006c081168e00240038c33185608cc0f0869b0e920f3c006839308460872002c009000e30cc1198081168e078434d806300c2312426883cf0ef20012030cc2b0012001c6198081168e078462384cf072a1de43d78ebf0017002c6224029851605d2003c029049a30d412a8c4900121a6c0408b47188e07b40038c310cb61dfc286867318823c545278fd31879001e0048029188e02045a381ed045e01bc34d8003030e001c5178c3d1fa6180c33a826103fa3b641d94007830e00240408b4703da00a41268c3504aa312411780b700de000c620850d000e3f4c61e805f006a) (ReplayFast.packedGroup 6 0xc540ab8a0280f700144bd8505142501be002897709fe25ea002c81109f2166415385790b3e0084002806f0a56069c0d48ac500f609dc01a85db0aea209c25e848b01b607a203dc49f00422b1425f8f1b039a1d92037c00509f20c2c7f684f9054e149c4088599147e062c0dc830d060a01ba002c2a710220c0c52584f90a4e1eb418585990b3e0c1403d8004900315e425e8800837311bc1b384bd037111562b7848508a9089684182248d1f127c87d833b1e35001615d800489171664347848a86170c2c29e86328ecb0d7c3b2416f88d623ca054c5690ae215bc2bc80a901b6044405e816f000908960e9824704490c0e24f859b0042394c1b0835f1e3a0c0a3b2c49f06c20c0a27cc2a7102213e427d852708e6142c01081a70bb62b1413b904c8a17006c1b081b90f5913e61538a190a4e204423988330eca16d427c834f20da28fc0dc44f989f2142c1e289d112c906e65628579004212fc2b78569037120ce2938ac50b3633dc849849f1b4d20ae14c8fc487af0f5c1fd481189f60a9c293833f0af2127c725881089f3141427c896f078a23ea413c1d3137e3442002c4a303a60012274c51d15450f5e2ae83d707aa0a0c49e41cf8b3614ec0e784e89023149c8928f9f0981200620285748f5b008426384c106c21cf227dc7ad09f6141445647ad90c613e443647a5848e0c6a3b2c9b113850c362cc830d0ec917e628e83ab1e31139e2968632854f0a9c2fc84e68f3311b42e545f9854e13cc280886c89cf21ac27d88d885f3272c53a8985223229ca153c2a70b3609d41788d5505f2410208fcfb5023d0be617c85f90f9d0be60108c150a7602fc17c8d3a894b305429687ad13710e866aa9041025e17e46aa812d1e950d9e2bd83df0ae90c0e2bd85db0e910c062e3854885530c0418180be805309d401442a78b3e0d9c15d83a104ea14e4071842b0a5a26e4171859b054e0aa429c80e3085614b44dc82e316ba07fa1d0c80108e615ec2cd8563039e36042fc8811074239121b3c80106ce139c252853901c512964008367094a139c29687a508f211cc01085cd225a1cfc33c87990ae609bc71c84128f3315ec2cd81b507be12343798798894b166c78d84a51541139e2cd84e71d1a12961f0833b20710d9e239856f094a1fe41b39038902709d45798029805207fa10cc7f51026140410c4813930a10bc4c1456389d614dc274856302a520062cf8145087620021d0c5c70741038e071850509fe26ba408c021017d203e6f38541126120061b1859f0576387c09085010a0a22aa3fcc9bd08251fd628284ff086626520dcc1b9082d1fce466842f11811fc652a84ff14851fa60b980be895f16047f384af1819081e29282068fab09d41828751055e12245ae811105aa00bc87b47d388d2347a230c46908c2251a3e7cb5d055d1f2e2da85b715b91f1e23589148f7f11ac48247b188d6118c49347af84e23ada2ebc46314f1103e20785d68f5b0b8c69d47a588e6125210cc21914cd17162e285488f47293c183479f81e220ba220c441124500f601e81248f3309d40b8816d03fe0aba3cbcdcb055d07060e0877b0f1f1644337478b8a5209323c4c2fb1a751dfe2bd8c188ef722c44558521192a218a3bac4850c210ade24d82b68ee3148429289ce8edf0d3c0768f708ecb12242f1475b869e193a1f2caad1ad1025e1a78ec9012d07060e082d705ee2edc1f28c750eab122434a83268ea703c442643e583822b6417b868707ca0ae435cc3a30b323554865807b091204c21f2c2f7176e0b5c193826908760f9230cc56d0c311106496842f12490f9612f8489017d0e8e24283e48383070421590d50882299c53685210d7109062c08f2a838307042bb844114ce1afc22089830aee299c535849b07461214236824121a21d446c0852d14d228344e484f70de10e8e2208a67124629ac4c181a114ca0ed41d583a3139206b404c80a518e10e8e2208a670a421fc416c852906a229a44c181a10e9e13dc1d186e5228615743678a0d1cd639e20e0c44114ce29b43a9871f0e3a1fc435385210e0e15042f881c114c91d4e73887f3141a278c534474f89ee392230dc75b0c350f9e3ad83e683731d6c0dc43098eb60c22253c75b094d06163ad818481671d6c05947498eb6279239ec75b200d1b6e3ad86da8e731d6c57147378eb62d92397c75b19f10bf63ad82fc8d231d6c34844b98eb612e2394c75b12411c963ad8fe48e431d6c83442778eb609da38cc75b16f91c563ad905c8dfb1d6c80146f38eb63e8a36fc75b1f491a563ad8eae817f1d6c05f40358eb600d22edc75b1cdd16c6294835088831c542ed86fd01fa22ac1b1852101e211a41ad85b1060a1d443438485076a1b7c2208ce107aa1bcc34a84008b6303c423485910d4e16c42158e4c8e2b176c37e884c888329ec2208a888d2b382434a46fd8aee22ac73286bf85da009a2edc5db08ce22c442680f11a36229a312c5230c49176e35f847505b642b437e88b119c622b20e0c75b08ea12142ed81c11fc91bf63ad859721a2342c24480be8df312143a846f39eda263236fca75088229c2312c1a30c490f4e242845907a6116a365c6a71fcd1afe5428a8308ce14743538ff514e51ae664a898288830eac231835b07ae435421586a50d7e1ae438086cf095a43bc22046ad867e115a353c5b7115d))) (q (q (ReplayFast.packedGroup 6 0x66c21885411185066e2a088a8833315044294047808e00542c180090b4a1c746f380d590a210c442640478012005417585830b4a1c7433c90a3026609c4736871b0d06366402384550b6e22e41fa851d0389011e02385a50e3a0a742db849b204624440cd871301aa0ccc3098f8e802b005444a80150012160c2d1871d0cf221bc0cc8e571105066600a886f0332216400485830b461c7433c820d184222f2106c2d90af6005443780090b06168c38e8679027a236c295903a83330b8400485830b461c7433c813d11b615e429585ce827b06847364015801216dc00a888710c216a438e87270cca1a4c0cc88750a3e096c18c8c250526212409e819d04190a4e00a800910c2066443a8293143222420ccc009002a16a438e81991bce21220ccc01510c200240cc845511210a4e28f91588333126c28d81a119bd054601886d2812f189c7828150802b0fbc04b8009002a160c2d187230dea1c7433c8e6d032e424c2828e5710ee379c4868909093a13c200ac5270b06168c38d86830e461bd438e86790b6e09c473690a3032e011c84985550332150c08a849d03762c0414984d701aa0cdc21080148aab19e42a18845184221922a1c5790a7711cc7ff45059bce2112280cd5d113913c60dd837909ad00563b4801487df286404bc5830012168c38e8679012e0fbc27885830b461c7433c81b110fe395c43543ef87de025c00485830b461c7433c90a301da16dc28e8fe722160fe21f7c0970012160c2d1871d0cf209c417583ef1e8e21fa1f7c86b012f002404b80090b06168c38e86e7227a06841f78864812f140422f80968a03002428d85b718490fbe28d8e710e3616dc2c1827107de3f9a1f8c3f11b1110a60e08a6e830742e40c141818b0e10a20bfc0c102fd04a62b68180806300c409444ff810e18b2033c3cd00cd06ce23481b289f7018c77b40618a5e0182073c0bd01cd0c76231831c8703119c1c040978b521c7433c86e70b6e126c04b8bf489f310c44644459801230942fa902c830315cc0c0845887df126c48883ef0bdd138e2358463129512be235895281c711ac07143d188ce0f42252c46b08ce24da201c4790805122e13881e288ff11ac42a437586ea214a22ac57905d9103e16e85291d3a05221b8c6fd041e0dc200bc01708b505862b38160827311fc3d381391a7d0fe62338463153d0f5e2ee875487a311ac49a43c58a3a23f21a8ced520d90c8e15c8322862f11ac233893a8607119c235893282cf0f440b342f9a2ba277428f8aa88593119c235891682df119c0b742c788d6246215bc46b11f10a46235895084f3149428e8a008013002427d42779bce1c7210cc46d08a9078e23480f107b5024e295809280df167c50f400980de00240d8c52901270b64126406f8126002403781a7212633dc1b0834f0a4e008450c8005036211cc164853b0356061c347856b03c61ec43088487017d078e35389ec8363001435389b5078a24520d3c5250a3a274a037c0930d4e0024002877108e6069c10c842b0b4201bc1f288890362150c0f182b70bad078e23189cc836307040f18a87036229120f1c1c10d4e16fc0f1868103623eac4eb41b185ce103a0d3c00908e615ec01090d300de151c153406f80de024c3b886a7034e17b40d841a7812601bc28081a708d623c210cc00501261dc410c8027142639c438f81c1150e15f45c8854101da442c53c421981261dc410c858304ee169c38e85ed0a0223c46f3898c84ef160c3654219800a07043538a170f8e30a20f1c6a71aee27120d8c67b034e140472b89ce834f1a9c4c48d7712c901be0028093142614040374181890a0b1c2f14093801215ec04984731b01024e004809319ee069c5278527158a001467b909305923a34296834f0b3e008439c8a190a0a0ad40d8843107222ca40c041b1832e0d3c2828005043216d43058479060e060423d8868834f002423980930a4e38520c0c969078a23d2090ca3f0261038e2318946812713fc148407b9f922a92004c009000a008439c9093032e048403d8181012629045378a0d1306038c13881e31225024e2828092830300140d881a72012141438e867901c501ee00481212126065c67b80210e72149c002807b086610bc1648181141e194453b41e383c6094e33b86831d4d01ee004807b2126065c67b834f00421ce450c8579000a09e42d3871d0d76360422f846d07ad086648e897c8363247451241a7923a25e20c5c55507f5048617c807a81c739b450640938862264203dca530013002401083510b8207043fa84ff0a0a001403d89950b061a1c86885970a72158c1298479133e048430684671012024a004c219000a09e413b85290012038c5438a13094a29142d387270d26069a071c0e304ee00240d884c900f614140c541b1894a038a004c50109fe260c07182770606001427f850112ee14a413c85a70e3a19e418b80090c2a14b417681b10a91002627f86a70fe2291c1ea8008862f13fc00286a70bbe17c4257430384ee0be689180051e6d09de002827705f2284c4e78989033a24720c5c18b09c50be613b8290854f12e400142918a0a21aa13bc4ff0a021484013800504f21a9c4c182f911e211a47fa41b9804216c20d3c6150a5a3b441fc418ba0121c6c73a870d0c2a0f4417387270d261a0c38e86790f5639b41489027062e) (ReplayFast.packedGroup 6 0x9e60148278852700a413c827b1e4a1c7433c85251b42395c1fa4279845a21fa133c975193226ba0e2c6131e4a1c740e2819310bd08b62908c9483c745bc0e2c47f1b4106de4ba8fab135d05be86d81a3044505266e7816e8053424c01440a998c61214392409384ea1f3c1674029943205240e280930b3e0c2c2cc83050faa0aec01440938126089400481b7012615e405480d51b4102a623985250a3a36041a681a6812706dc29381c50292167c12680a9012606dc23985791b023f0400483490b461c8c37a81e31d0208b479541e3836e0d84239909904561cf452540a9857602a2049c1b7012605240e28009036e292c2b485790b3e11cc1338d9b16ba078a133c3490b461c6c36287230dea099c1168da084cf069c13c851d0a4a27a449789f2845b1174271422b825e11520f1c2bb03c5089646684311165062e0c5871d0b46152c82a418b8d76062a10ec6f90ec106de2bc8149036e08743b3830b03a6166413a82d9060a398c3a88d810896194210ec1b70a5605240048579043a242c1a485a504ea0b646c0879908be0c5c1d1421d843a10bc83681b70a560b641168fdd0456099c12c8767044a15e43cc814906920714004859f0b4a0e8c393869305260c5417190f71b9614c2149c51d14ad08760db82d920da00240a483490b461c742bc81b70a561e641498e810ec21aec1a7821d04ea0c5e27489db00162a6454a85f9153508b67ee822c843b1a947518239127906de2cf8145029200241f883c50b76117c25283d10ec216a437c871d0e461c6c18b829d0dea39d413a852f043a3b742e9870f036e0e9423c82e30bb6116c2b587ce878b00241f881491b4230941e285b70df223a21f8c51d0a4a220a149c5a905260f1622c8c250b7216dc6b3902c87473a041d1857d0afe0c5c4ad873b15610e8e2d282931e550d1e2f881a71e550b261bc85c30c1a2ef20f1c56f09a1071650c81c4823f11d416f811e838b078c13581e3038a0b24052800909650b2619082c8838b078c13581e3029241048379063098902a626180a903890b26293824c83c7052416b82f1064d035623580d4829305240f182df002908f615c8db083c7149c2bc85ce82931b4c004909303c640a40a482c9144216dc339414982921b4c0e84149802a08f40a481ef068e089c16e800921261b4c0f190290b461c7414e86790ece149c2bc90a31e5e14741d18997093a1e6428a83ab13250e8e13581d50b3e1c4a11ec00921261b4c0f190290b461c7433c8015074611ac11e43a38cf623ca11ec0090b4641ac38f83a283c7078c2178433047a283a0f1c6d3047a0b24849876703aa0054004859f03c609ac1a3822704721c4c477423981e208e20f1c6d3047a0b24849800920e6078a11cd0951b7e168a0f1c2390e3a168c2a8857f03c6246a11cc6790d7608e41fd88ef21c6240a11ed0930ece075400a823d0012160c2d2871d0cf209c441780f1078a395c1f8826b068e089c0ca43f18a3a243a11ec2710b06424c3698009047a12941e883f1105d08f63698015001208f462684410012160c2d1871d0cf2308435d87450dfa1a6c305474591ea197447844418b06168c38e86791842217211ec59f08661104004858304791cee078833887471c4481683a312151c4e15c87fc8dfb160c7008e56896741b42598c7c8da711cc00a86cb8a4e1a0e2bc90d2878711ac1e1467b920e395c48b4677833a19c20c5c18b0e0d19463cb90f48c5b420c86b45dba18e1c6c73a857d1b42176c25283d1206e115a30ac57d0b6a3cac309c5210a4a25b21f1c07f07c512a6015802d095118461d588d48c1b170c5e781db17d5182e48389090cba24122fac20922d240722f7cae1000517b62358463129907c61a981f08bbf08141ca8b4c8bb73fc42d18293894a119c38e871f0525175e18686908a2314842eb44a7894e22aa257c2910a2212ba2ebc52513fd170623990390ff23d6a0fdc0bd03f60b340b582d28b6322941ad88aa8b4f16e484345a18c7a25ca07dc40d01f513c604c89d8826f04dc02142bd940e0af43ac84f0833311ac0cc44c58a4e128c262425d85fa09722cbc73b1411158e2398e968aab2f3c1c58bcc899b155426684cf1c5115566ea84cb1bbd0b461688bcf09962f62276c4ed222e2f040f08da289db37342768d948a87225c44a88751132147c65e42d1899a0b4229acd8f18e6080c6e3450597a6378c1c78de8841f083c85044f9807600e4000417d818e05f2278c2bd2295135e72d8e4f0a1a37f2259c0951ae90f4e23683d2895b16dc24d8534873f0d541cf445d8f621174231846b129e24f42698948894f10c4462445d88c601b222ac3df008e0cf422e4421a09e129c3a444018b7a3b740a783a50e890fd62338a1c87df243c07889e081d3169438e871f0dce03a20fcc46d03f10cde2ac84008667189c5e54319893a14bc67e42938a3a203a146c529215108f6138879e841b0eac0f8d023095a386c11e81f0838b17242e3828c825304a42ba41418b6e126c2598f1f0bdd011e1ef8140802b011c00a819b89f222ba023c047002a22342188888808f160c00485a50e3a19e40cd80470b6e00542cf8d710a3e071410683f5214508360cd80150012011c2cf8d710b06169438e86791cae21920cdc0470b06005400485a50e3a1c7c33c842b1da6147c85180ed204a)) (q (ReplayFast.packedGroup 6 0x5ec6b14109808a34640998d630776375c3858bcb02121b746ed437b8e162f2a022c045083e0f3a022c13306f61a7c02283cf88b637521bdc1330c92058c6b14045865e0e2c0228b1906f631ec05883cf1bae377c6b18163180e191c7808545021a37246a58201089e371a129c27104a6428a25dc41b083e376c7a18d1889673fec46144af9e82376a240c3931a9a0fa223fc5451b9111be1c18dd488bb036c32b8dd300e642fc22dcf8108b30eec6eb4215842a3fb222ac13b0ca62dba225c3951bb910261cd8ddc880f0e746ee43e18a66352a1e2c15b05a712446ed41ef85b609d4095868905a60b8c0f7844a86c3164c21d43378d820cda1a5c5250e21099613281ac86731d4c45241db83b613b218dc0891f5909ee0f78e7c84ab16fc35b8f2a812709d43168092839b001413d41c5801236820c6c3050bc1041e0678106830b0acc2ca82ba82c315a42b88185156d00be2bc802f031a1b0c2ce40f785120b5207ac255063606d414b816081d301a404583c71e2103361a589dc81530024214859b003b0bac255911b01ea03dc0e685b701d2118c4b583df003a03340548f5281d303a40e28c24839b32541e240f78956446c5b340f585b603d407b84290af607342048338839b10a4255859f080e073400582eb0359073623b841107c203dc2bd82bb06c207347e18728880f3f0c07b8429080e03d42bd842104de10ac0768ecd0b510ce62408338885302e400a435b801233ea133c389057906ce1ad81b283cf118c13341dd83463eba008c6230d32108c1e6801106d9076e0ee81e70852076c306841f170110a65de841f16fd079e2e181e703c244720eec429083e34340ee8b848897096c2fa44418a8a1cda218c86310ee22cc44490a7113507ee0fd813117c510a63068d9e881f22cc4728379119904de06381368803340444243618ad60d821fdcdd5079a376a1fcc15702aa34945ae8d5087eb294424643f1910a03f426d80a50c6a216a18ec49d06390f5e2cd8da8829f161c0a78d6f09a50f160d18970850721941418844876f0d6c43243a38346068442f43a19e9a0eda1b0c56f0ae626da1a9c42d07aa162c2af433984ea1082192c3791b810c8e2b385ce852702f429f4291806634aa132c21f153902e62cf826504d602e40774265895609060d6800a843b40fc26a86e4841b160c3d780e281df002407181971b2d038e077800b0052167c1918005041a0c0c071846b0df224fc4a989570b023c9438d8e750c1e053c75e829105c6166c15d8812841b0c8c1328005041a090410e426581de00a43e586f922650876002820d1b4203bc0148ac7158616dc3968f2b0df6153419c420d8a3a146407780291586446c4a987d3037b0b641268aa8834b11b46c0414988f608b2094c19f041503be0a4832301de0c140d284630b321484002812900da18cc271820d0b4a14b424d83b91d0d06961918521000a00a42cf80e906ae1dea0a4c32301de087419180050a4203bc2e6829301d103be19182750a420014077846b08c605240d281bd041b138c0368910837b06f40028325000a257c4ac8f250b361c741328366834b0c8c0028c9906ae1efc2bd845f1b0103be1b08323000a14846d08c9916ce0bc407481a501da0d3c1a9868d1d023cac39685810df6251440f8acf158203bc1064361864600142908da1192a03a41ad899a8673153c2cc86f900da0eac2f58e84864b3a2c48841298af60f7c10c81288647002c00a40e981d215342a58c9a8603119c235884e85f70d5c2d842f18672152c2ab882e85970c0417b8326856f104c3fc8ba708210a4e2558292855f11bc22a404788de011a033c16500cd099e2db85f884bb023c05f41678486059a00ec46f0039078e135840e80c3161403041858f4a0aba005c00b03c6427412e82fb061a061212ec00b03c6167c133909d05be0f5c12e4267a13a099c17f82df05721c6212ed09d05be097213cc4730edd099e2f284890d2a0c0419141e38b3e078c005423d893a08b61ee831c83c70b5c17b86870d720ae419241c588561d6a0dbc4751a4d002e005859f024f448c15c80d385e234ea05cc2b90d45002e01481b701a6002c2888005193232544ba400b81a606dc0148127000a071488d82df000a09ec792871d0dce002c4b282cb12e1002e13d8f250e3a1b9c6e781a1017212ec076834f06ae1a340f489cd139615cc00541c584f614841168d5911d9049e06981b7000a00a4116823c81a700a446f81b70052034c2cd81270b3600142be85b522363cac1d080e2824f41046aa812722d5034e0db802910fe078c0e28005050e00a488d8f250e3639d438e829d0cf21c7c2be85b51e56034c4d58541134626b41ef840081a711dc16f8133062206747a382851ac2034c0768aa502962a445ae8bc51e6634520f1c029036e21fc0028f250e3639d438e829d0cf215f42da85251e560adc7a3826f05ae12ba0e2c005005207142928da11a9e0fe20e2c57d0b6a0c0c2928f2a836f00240f18029036e099c2cf82b904f207120dbc23d133625d44d7897d06b606dc1a6d0a5224d08f630985b51e4a1c7411e827b12ce0c5e2338706847b2654233861483c7167c0f181a10479078e0f18029146e19dc4ff429386b60d5c21441e38526167c0f182b904f30c5c35141e384f200a413d84730af6078a18bc5470efd) (ReplayFast.packedGroup 6 0x3e0118dd7001e0f1c6ea803f0706374a01fcddb05a6008c6eb800f078e37541e58ddf007e01146608041179600ec03e86010c9217ec32c80b107760ea41d38c73087e02346a5816d0c3602fc0598dc702863724099904b1ebe363a020c0231bae003c1e38dd50706374c011806b1bad00fe6ec838301be374a007c2d31bb2003c2038bcb06f60b4c6ec80df001f00fc6ef800f1ba205646ed80231bae022c0228cc100822f2c01d80c700fa02b4300823f0c92013c30d4041807e377c0078dd105a637646ed80231bae0114660804d0136010411a823f1b92186c028816d1b1e352c06881351daa37746e984b106623e3c1ae86970c41026e16980691baa37640228cc107063a346e9841507ee1fb2026c0cb08fd01066ed803f1bbe003c6e881590046375c045804519823c8437186750c86026c639808d009a01040998135013e352c0fe816d017e092c7bb8dc8808305640118dd701161b8c3218040813705640228cc102760106080847e807f003c6e881590046375c04580451982090c01f8dd3013631cc02080c301b20424056c0630159036601f8dd305a637641c18dd507223772056cee100f9026e01f8dd31bb62c647e48fdd05c214a4744403f8046375c04582d31bb2003c6e88159048600fc5e5806b8c4e028a01fc0630732031c770803e801f0b4c6ec8ddb0046375c0b987151b8e003c6e9806b1796018c1cc80c7007e3c541dd8c73011a1bcc6ef831b02aa055c6a58d1901c20aa47dc406b801e374c6ed80231bae026c6ef806b0145026e0078dd31bb605cc38a82d30046375c04d86df011a028e1dd8c728137371c0118dd70a1a14b40228cc11bb2374c1fb8ddd072e171420c8a6a801f04241698dd9001e0e4c237400f818e0114660803b1bb605cc38a807d0bfa18240518c730276026c29a800f1bb9028e2fd865902e61c546e38023011a3f2437987e903fa42f411781f480a7030c063833318e5008e0298f810045014e5ca8a4f1ba6014c63980a10266358c0228cc11bb2028c6a580d11f1e18740b440a380a631cc051813301f5028e36e8ddb1bb2358c1d9804519820cb419e83431ba637541fb838b083602b2029cd6300a6376c05186dd1a95028e6b181690c3a0412029c3a501b201146608dd90186056c09d817900a6191c6e98f0f014503665e580c11bae2f2c5278dd9008a330401d8dd3073201dc2fd869901470ebc085400f82120fa439885fb0d32028c6e485451bbe293c6eb800f1baa0cec7028384801f0cd400740a383fa017c1008f3b1b8d015608e8d628047358c6ea8b1900aa008c5e584911bb60364639804d01460bb4113402380aa37540228cc1018e04342fd86010d3219240118133027631cc07dcb950141008e0118dd31bba08446ef8545078a050c6e48941020203ea08ec4910239008e19e8023023b197c6ed410d818e0114660803b1baa112c03b4055808a33046a580d1026a055402a8bcb0076031c0a386470c8a3c543178077023a043485f414780aa2f2c06380451982352c0aa813502f101566a5804509260154639804d028e0282082c045198204d40688dd9020a3e3c5e580531ba505a60228cc10c623dea0a1c24b04ae37240808dd080a70cf4029821a820b011466080c7020a374c1c183b11baa10f41c9843e821b10f41d8410b9f023752080c0cb02ed036e06784230dc20db206ccd63010a0f3403480451982056c061813b1dda05e4117864712823c040b48d190846289a02ac0451982358c06c817a809f0114660817102da34646b18d4b026a058a022c04f1baa3a340278dd501b6015402283452072139206fc3971bb900fe01f807c809f036c6e980551bb201141c5804f07d611cc20880df0202346420f8e2b0d921a64311801118f604346ed83e11bad0406027847301b6015420880df07d6374c1978dd90716042c257404f81b6374c0228fa918e611640228fa918e60dbc02a8dd9009e346420f810107f6358c0a18ca11a95050e270817a809f01546ec80db1ba60e2c022804f17960fa42fd8699075e376c63b844e8203011402a8dd901b6374c1c5841f1f421a7c74986cd021a10dc6a580e301ba1e1207dc16b1ba1036e02a8dd9008a0e0c6ea8fdd18e6036c6eb8ed5179612ec24040db8706375402a8dd91daa2f2c1c980551daa2f2c0228fdd18e60e0c6ea805d1bb20fa42fd86010c46192436680fb07d6040406d80dd1a32352c20f810c81f701546ec80451c5610d468c841b01b6376c29983cf1a95015602a80fb1eae374a07dc0fb18e611647c0805481f701147d44055808a015407d8dd280ab358c2488ddb02b63c145e580c707f63754034838f007e01dc2fd86011e2a00443248d1902fa036c7938111055a1d741868dd11e220ba445940459632011463980550d41042676a8bca808b11746a581431ac6116c5e580451ba611d40bf8dd9081a04220bfc08f018204cc1c18dd507260fa42fe86010c1219240bc877702b2376c6e883090dbe371c0bf8dc888bb358c22d8bcb008a374c0bd86471e2a0fa407f84071bb1116e022837b9daa374a084d03106c5011602280c31ac501160228d191e0a04cc5e58d6302c6191c78a8f491bb901160228dd90266036c7a08ddb0e162f2c6b1815b02f2191c78a845d07d101160228d1902120dec227cd4b07320fa43008649079f)))) (q (q (ReplayFast.packedGroup 6 0x1e604d839500f20314284409b9afe0494698409998ce2ebc60e8b7318262d6c5c6815b012b108c22a409191ea24040a488f680b703f419c800101922dca00cc5270af200b425f85690b5a124c86985270af200b425f85690b5a124c6c08527098e28fc00c404d912a0eac44740198a4e15e401684c719ee12fc2b485af0b5a102c0268549094615c42938827134e06ac00c85d714220a4c86e404d8ad215bc10b8321147e294482f89a702220582016c5270af22854026808d0a4e32cc026802d09b6051404c402d80ee149c659805b175e2fe4016804d08e62b142858e8d0142304c5ad88b1071a302c04a82ba80b70134016805b0121026607e843b19dd02462f688b111ce2354475839b072a0e7428e85130d621b1c0c088ca80b700b42938cb3009a02ec02d88b107360e5470e83851c45016e015805b057500b60158091013e016c04f80910a4e32cc04d80990056397c02682b901a602940168c8c813f0aec048409b809a023204cc5270af2292415d40918a4e32cc0268e2d011b1844473404d80ee00ac29385790052002402681fd05da06a409382bb17fe35d471a815b011a3d7c01c8cd701fa03e412680dd042e084c04f403998fa00e46ba864d180d0236014804d0a4e15e40048127057632cc046820f042e1514126840b0f0206bc718408d805215e402682ed1ebe149c0938015011a06a40158549142233dc2cd80910b921254347843b080a0a8c0da40918a4e15e41268229058a3f12046c04d00560234891805ba1960ae2026c02b009a016c046c7510029016e0148527009a00ac04682f70c32178a026c0291432016c04d809114722864014819701321674026409980121d8405b87f3013206ba05bc0090b462e5c2a1404d805200ac2938473009a125425f82891001024604885270af2098c293849f011e33dc76b8028813702442938029011a4102048ca190052024402dc05b1f79024600a83d71432002401485270056026c04884951d0210ec02685a9097e1c8c38f834f0d5202dc0cc8c24816f14740d388c91cce2382048c5c9012227da04dc0090856036424a40998a3a3682048c5270af2102a047ca3b098101de30f8350805b18ac04c8596805715e4015848f1b0100ae015802d09223e0a016c08f0a4e00b41fa848d05261522016c76b0057023c016807708f200ac05d88e30122026c29e85d90bba235405d88e3016e0f74293857908c60c744d98a05033a096c06f844302320384068867c81c30674736827f112a09bc0ff87d481bf067429385790daa034633484f1142a257205bcf97147a2afc4d08acd13d60c7424e855d0a1e437c7a3409b805a023c03b83b5013628f415d8e2e813711e403b802d005602ec471809b093a08b453f89a913ea13f437889bb1461026e01580bb070e01dc016808f11c62a3c1bc82bb1c5102465308a5d047a2962015c08f07ea00ac2938549091a1bcc0b682932126023407b408f8122023c01680770a4e15e42478549091a05b4248811f014a3eec2d980ab18fd0246047848d02da00ac37985270526424c0468b82811f00ac24480e90d220b2a016c48f0d9600ac00a80df0a4e00a4046802b07ea152424686f302da03da015c0b50122023c246802b213a078c189402b816a123404d80bb003200ac05b8a7d035600b205bc2d90af2149c744409b816a1dac2464077813602d4246876b013602dc01580b5091a02ec0e9852d0122023c03b811705ee0ad400a87dd001e20e40dd87b6805b02dc01581d3005a3a3400c807f005220e440e87b705921ffa04dc52d01c2034407580f301f63d8c24680bb01be238c1c382b5013503ee24785791f620b6452840f38a4e15e4397848f09223ec4246902b042e2942075c5790a4e123c86940d18052149c2bc80d1042e3a22068c0eb14a200a429386df14320342075c0291db203ac67b805f0356061c70240eb84d200a41078009076a149c2bc907d091e02fc36f8fbb02e2329c1528781112903a6244869481c314b439a40df89120c2c05f40d988e6117c1128a0b04f90346046812101ed032e1df864b0726107472c40c387563312059c5850e8d02c665986ac815b11ac1a540ab9bf6216a051c2f52209027e70c8d531aea37e4703811b18f9026e26685e8811b06242b2407d88fa258c0d1897a80ef422416a403f874600fa039c1cb104d01ae234823880ab0534075905680a705cc0ba4051819e191c3228f150c3a3c04304807701e62dbc5d9865d2122395a027c009122101362b784bd082d0126861910d0542017c7ca404584b60b9c3a34041a07e1bbc340827f0aae063a01fc87f033a21aa011c47501c50046242856104ae178a007cd63007e374c0118dd7014600fc0268dd5001e189c85f400f80220114660803f1ba60124007815b0046375c02980e91e2a01dc020404d96323a3400f905701423d942e74011802201060408bca802300fc6e98409007e01cc02680ab008a33046e98049001e01dc300864900223754746834500aa07a40998338802301146608049015601dc2fd80231bae0f241b78fcd002234640208dc90a8a13346ee404d9796374c0228cc11bb20fdc1cc86291149010611a8231046e37446e38ddf01223e7201fc03f1daa2f2c6ee839508dd00fe01f8109001e056c0228cc10076196a01fc045198204cc09d8fdd18e5) (q (ReplayFast.packedGroup 6 0x11b429385ad0cde1244058402987be0cfa012ca19005200042368527005a12fc10c8a93094215bc67b802b004a16dc00483b308ae0d24248861f04ce0d1a016c02b001200a42cf8579000211b407e802d03fa049c10f8ed50576335c6ba8bff087605141fc8038805b00a402f8ed7005700a400089fd07be00ac0f4806501f204bc023402b8b3e00ac000802913fa0f7c84c85790a4e1e64157835f005a121c16b82c1025e0afc00a80350842061c017402d8f460002015c7750001009601580250002149c5628047002a00a44fe90990b3e15e43cc812d025e0afc01a81870d8500ae000846d0d9500960d78029032e15e4000846d094a00246c084ef1fd614941f7402189720aa400a40198a3a144a000c02b0a4e00b400c8001011e00dc010847308721252010c527005a000400c9063104e01242bc83b1011e01440128021069e01dc015803d009a00ec02c839513162a2453d81e5018501665bb842316c500ee1bc803a809b229c1ca8b7316d6133c04f4049805a00642938001011e418c01b8827005a00642938001011e01dc1d88049006e009401088a7072a12cc46384cf17a10126010804d06f200b400c85270002023c01b90631496012408a404d805a00642938001011e418c5258339009311d481781aa807701e445688a9114a22bc24e84cb08c61474116850f083631aa012c02106de149c000808f00320ec41a7802d00ee00ac2bc8037007a1a2c1b2832d009a0124028803b004a01e402c8e5e804b0de447088d1004a0eac02cc4231a7100ee01d88a680a33a8408981030b2a20aa01dc0690966231c46487691cbe361c60f8d3906ee14740ad803b018e033c34e80db00c206fc11040499d420ec46798cd70b563f1402482990225013600c802d0a4e00040478037007a1a2c750802106de0ec401584950b5a11d42ca8113008633cc024c3bd0965010e19c811506f233fa010c5270002023c00c83b1005a01dc0158021006e0e1c01e8e4f0d163a8403c84b3008616b472a85950226032a021c0190762008401685270002023c01b83871c9e00f467684b300f21a2c7138b3f069e15e42d58fc504de285408a8f2f0ec212741d58353116d00de2938579216a3e0c2c984390d1e3f1414b80488043149c000808f005a00642bc8021006e42d47c1859308721a3c19f80491d420a5c2104037804200b40008a4b0a4e0064015803d0d163a848318037092a43542d685c908ea15b40fd80e506e2152201bc02d0a4e0e1c01e803700321a2c7508043067e00045258197069e15e421585ab0aea09bc02683230672045427e8282809b0004293802d007a1a2c19f89f9005a0e1c01e868b006e006475080430b560b5c4d3404380ee149c000808f00320ec401685790b66040c7118d6d17ee044c063803b1a46102c7b28c790276058c0928051009900f600c802b01fe2bda01bc077005a149c1c38001011e00641d8802b0af21a2c6738b7119d6334419f8ea120c600dc0898c930966107467485ab081615d47b28a15058208141ba4037995a031c29385790b2a209c2ba8cc305320a540f28c930f663362000c019076200b42cf8077005615e424b85710ad21284251849f097a3aa41778fc50b5e2b6c750805900b600dc0888b5d021e044c05e8ad521ee31d414f8293007a0814031807500022dc465d8cd91992156c021407586720454797842509fa14bc048406389ae3cbc031403d807a018c19c811506f212ca031c00116f232c465f8ca319ba04dc665403d8a4e00f42678115000202545b48b4d013623ea01ec139007a0454495839516d500f626582d1198e0e5419c403780b600640168ea90af215c42b48fc500b200dc2d68ea109422b6c24f82ef097a128c2cf80770056149c0318075000200f404a8b7716c6108c04f84cf0131027e56483ab1575026e0ef8099904e2daa04ac52709560e5406481eb03ca209c65a403d80022dc46758cad192632ec1e4815b03d601e4119803d0266177c098816b08163364161823b199101d6293802b00ee00b4251849f003212f4177856909423aa456d85790ae23f1401b805900b6018c750859f095612cc03c8075012a0de447083ab11a102565ac8bad17162ef409d8157180e07f4101856517bd01d6045809500ea0e5404c809f03d600f4099813b09ba3cbc64483ad0135027e637813b024a07944138d908137055c1ca81eb0ba200f474d85fb0c0204cc2ef813b0c461924098816b1902041c172817c8133313c689813b03d6174478a8d350c8e197a03cc8a9075622ba03ac09500f2026c03a8d030132341a04dcd5f1b0602660f5831e80eb022c1e4842302ca356c0f584fb00ea08bc2fd86030c461bdc0838507050e2fb40ec8d6480f331a403c8c64812b156c06380c118d201e62118c4a80c712cc1df83bd00c6362c6478d3d1b8a04ec0ab85ff104e37ca031c5f300c6108c6458d851b8204ec01e819d180d018e6288d091a2a04ec2ff88271a39016e01685690b5e006475485790ae23f1402c80371d42128456d849f05de12f425183b10b3e01dc01585270956319c031805b19e6397c6c38e4f191a34e42f9809480c70164633811116ba043c0898ad509fe31d414f82930bee04546788b7319b633d4031816680b7319c04c809b00f204cc02d83951afe339c09d8c86813707940f588271b25) (ReplayFast.packedGroup 6 0x16c1e88115005e224c45d827106aa10b41ed405b80b2004c761802f060201741bc84fd20c6016c0ea824880bb020415e802e80b70e7c445404f83be36ca026cdf70929011e3488eb88027004c02c4033869a3eaa009cf83070e3b0c2d9888d118e16340dd801300b600cc453804d0102011a019c2e300650136761888d0026428c33e86eb118e0d3c25b80011189004e009885101da03c434588b4806739a40c8861680273e0c00988c6803f075c2f7401389920134009801f00fe3b0c01981d5114e0b7c2bb804f1bda0a447d88194809f007c03f8477057a00041b1404d8992229c1c4847500530b7c6f68097205e0af41b18aa70051011e282855507320e4c6f04045808e002a01ec063007a013446985b9008a002402785810cc1013e464803d8a360744022842b00121f241a7803d0c51013602680110fe6066c28e804503890136215902515e20abc06e805d01f2012e215802a808b0744022842b00560352022c46300c60024036806911a6013c2d2871d0dce10ac22f871b009a1b9c89e804b053a01143b68273077207c2034c46307e5018e00084a680b709c478490a2808b114402c403d81da0bc2016c0090b49006600c802d1106126c0178519095601641d18503096a1bb4360803d10f600bc32e8879087217047c18345071100f600c802d1106126c28c802f00b2140c1d184b50dda1b0425581ad10f6197443c84391f060c94440402d805e006443d802d11020e1c27a837900b212ac0d081ad1b8100b600c8577005e164c7c1866f0856220c43c851b07460ffc50a8222803315dc00c82ed08e612ac21c805a803315dc1768059095600bc00c836306ae14a40d08503005a36f47108217030a3e4c24985ac805b00bc28181a1095600641b1835701fa36f47108e0b19ca3d7c30f82b318220a1c0f08607053e379200cc02f00b2140c0d085770a520b743cc876106ae00b401e885910a644f437686b5003100b60168ec7111500f6078803583420a1403883370cfd00be457802f007a14a40318045038222cc29788ad1f0600d42bb840a808b00bc29680630ebe1cbc459852f115a33dc1c18d7a807b00f443b802f00b2018c255819f038222cc29788ad0b260114763888904e201cc8b9404580c600bc25581c1116614bc4568f83085621dc02c819f004e01a201ac02f0a5a018c2bb85c70b920b6400081c1116614bc4568593216a15247dd826d048e35ac29b8152805f00bc03185771b02117c16c80010a5222ac3cc80791c8500be00088ab038222cc02c806310ee00bc0228ec7111209c401a9173115a164c039c66f05f5011602c8001005e21dc455851b038222cc44d8045111201a40f788a900f2118c721406980b2226c12d86a7040e2132032c1a100b1018e458806500c61a9c0e088ab1166146c1ad40639432018a032c001116222ac6e7805880c7213445880090ebe018c45981c10e7222b42bf82770b49018e426800904ee3c92015c12b0055017e000805b856e15ac337405980be018c02d800110d610e47c1805910d9018e031805a80bf016c02f806388ce219202fc00100c621aa02dc05f00b621940328871085e219a032c00110d6016c1db88650a421954000886b0a42017c21590d510e616d4396805b10ca0fb47c185ad10da165424c8b0110c1016e000886b00b6018e4388063015221b427982eb007e365a031c87100020186077886a80b70004435805f08563e0c436886303e61b94367886708e6016c43783e510d2100c24a405b80be10ac02d405f80c2017c07680630d16120a031c0610aee000435f886a80c321c4000886b0a4231344398feb032e038c01f82eb10ca0edc0c58a97037221b202fc05f10e2000443580611f0621b4431824f03e6155c819406188720004435852110ca0edc32a405b800221ac02d8f8310d9017e000886b0a421caa02dc78f00b621ca02cc4ab08be119c235846310ca211443483df08720a2c57880ed069e40bc42f803f149a016202dc84508d616d41278862808b162402240598a460772028c57b0ac5013628d8140809316643ea4047800206b201ec001115500ee00081c080730014792400f83ae003a01bc51d212d00d627b8ae5207a0c62017c8ab033e21da016c3570a42140c0d087c1027900ae1578af08023318c242801118ea2d8405f816b07a5004600881f9090a10ec1838a4f0d19004640a8011090a11b42b5845700ca0eca008c011090a178c1e9816b04b900a603d864e804b085c2a4400195be000423685270052115c24280010a4e11b42bc8025003e2b1450d8d811db10096000846d0af236040008adf08da149c01484570056124403b8e8d14320094016802f057a0d9402f902b07e100be293802908ae11e42bc90d3086100b650c800108da149c0148adf08ae12441b5815d082500ae2938001005611b4341402b800211b42bc8d810a4e0004014802b21260a24826402b8a4e00040148a19004a11b4659845706d611e42488119005615a42ca84c1011e12fc471834f005a03b48128ed6805b00b401a863d12ba24b44b0802f128500d65028a0913aa27ac017c4fd029d00b62d088fe8057149c000846d00522b4c6598457090e02fc0398491005600b481c822b04ea0aec26f402d8056149c000846d00522b4c65980b106d6121c05f8073055204bc361402b8002))) (q (q (ReplayFast.packedGroup 6 0x12ac0d6896b005a00c401b80b505fe1b6c0b8844106520c9c15885c7010233345d18da4806f0bdc5db8046805b173401686868063140c27a89a4803f1dac255878f18ea42dc01882b3061a0a5414d830b0b2215dc00f81530a7213aa00fc5910aee02fc147801e8063173469d802d85ee235a015c439002500a601d88d6803b19bc0c281c68023147412a400b803a239c00088dd0a36004400588d50b72118c1d587170d660bac5d588be803b239c00088dd0a36004400588d50b72216c23287110d7a06cc0d888be8023239c00588d50b72221428f8445011a1c5c359801101560f02008c00b088a239c442851f11aa16e400088dd0802126c1ec802717ce3d8413c88be8017002c00888ea801700042da88dd0a42002c44282d9001a216c23587110d7a06cc3c588be801b0b64238812b00621e2c881400b91ba16d40d1800b050a03b446e81a30a4216d4473838108da22fc88583df228e02b442d400b8a421a047588f9b015a22fc42d857b00961afa003c19f0a46096c349866d062a4114104400380160034029871d0d5e000c01b880a80071abc373800b001a14840018009000e0c4400a808b010a1fec0f983570ef20f0c2cd801d0f350036005800300120034811400b80160004416400b80060024005800d8dfe1c7c028400b8006001c1888015001600343bc859b0b6e021c0458089005220d401c851d0e3a145436884970ab239e4410827506ce0c5c40340298006001c18880150b3600240458085011215e424f9093039e09d401483a11bfe085464640298a4e127c0478cf7212615e40018007062200542cd80090106022c044827506820f9c1d981891bfd00360458089093a147428a400b8002002c3bc80530e3a0a740018007062200540458089105a127418284e70a2d002e00180070622278c00a40078006001c0008009001a002c70687d8801b000c004802b000e003405c804d007200a441f402b8002000c006802b01721f642c18007005900ae015800a80530aac014400b8006001c01c8005000200340058834805706840d18003000e00e400687b90f121e82014c44d0ef10086002805080170aac01e90c90ef1001e006871d0002002c33280850112008400380290f8a446c024820a80530a7433280850112408c0144021853a18e40109023005500de04580850a424082015c0030172021c0428d4f0f36057c40540218006020c0438085100e057c3ca846708e2029c869856700423162005c71d0da20a74001802b001602e2015c087011220844168e790ab200da005c0030012002c14e902303260dfc3e6402986fa1f32005c00b00050036001801500021f8c015878d0006021c04587e5001a408c3dd86ff0e060bac38f86d70fbe00e47f1802880a7000c0048051807a16a2026d13d206a408a015c0030266000407787e2800700ac0018756809306743d5402b80020172001c7830006117c2bb8d8080071e0c2bb80a70a76021c04580510c7618dc75886cf00a61e0c0268591005615dc0018793100a03c485182d90fae039c1308e63060a1d4413a804908a6063402a84d901e90146001874d00a21d8a029cfe3088e0f74401404d8f0e014c0158829010e022c044804d0e061b5c02f800100b6119428e80ae80b700ac0458089104211ac62e404d8f0600ac02d805f0002013202fc0870116208c2248816809b021c04580892046348441087791fc6164c026405b80561e0c00180870116021404486d90dae1904000805b20463484410877908ca164c09f866f21b5016e0158823105a1194290873280a7000c02986d50e021e6c81180010f29014e01580030f26021c04584490f210136337880680571e0c2bb81a4800700ac00186630df6000402640038056014c3e880030fce0214000883121821ed2029c087010a016c095805315f20bb2029c02b0006016c41d80530e021d0c008884105b21f9c041809d030611e4243870d017e1f6c0fb8a3280b700ac412805b0daa1c0441d80538056408c029405b8056021c045881b07ba118c22340558b2a024a015c475205e015416d874b014e00ac0008087010a119c23183630f7a201c3f7880503460d5c0958d470cd6315a015c02b0002016c23183e51041016e25583e5010a02241be86670dd2118c3fb901b0f5100ae01584630f85015616d874b087211d4053805f08c6054440240038006004c21c8763002610ac02a805b0e99017e23380a680bb1df4006877280b70b7c23380a70e95015623480510c763ac435e80f118bd0146043808502bd000e02980031076408c381805b0fa20154028880c80b7408c382866d0a3601743da40038006016c3ce405d810a0224094405b88d6029a02ac0030f3a021c042863f02bd000e02a800308ea0b7c17a82f31a4e159c39040558fa220ec0068053800220c2006c0850112408c80c837c800734ec001825905be020c04280890fa21ed40ce800d04de0b3c30b8123048a02fa026c831204620ea014c7e100221faa00fc4a90ae9004e00f801308e6017a00fc01308e615dc16f801f00aa173a00fc01308e616cc2bb8e330aa60b7c2bb85b3002611cc12f8e3300a60c9a009c05900263b0c2bb805b05be427423a825f012e0134014814b02da02fc7c1800104d2007c1c3826503b500a6017805b08ea38ec746802880b73e0c1c380131d86) (ReplayFast.packedGroup 6 0x340f38998802b0074011807300161d044bc8275002a005e290800b0082087423180168057007401280271181009602c81a109ee119c290804080070b64001401f88ce0f54038806a80370074009400b80b2000429784c90b6a14b402688db03420e1c46480391b82002c22f8030801700040d68529004a007a001c00b0005004603d800f8056000a004c013001e016412d800900020674142867d0dd6004442a804b00ce42ea008c19d050a19f433484f0801f0024039805900c611a4007804b0069003e000806c8013120c03b8079033a3cbc28f85b70602063a001c0330002000c0898819003601d46da83e300b1000e03a8387005a00dc00480031b76045400880431c26003c0dd8482800702040168037001203f40138cab070e3344648805116da031c20784911fba335427c84230092231c4468253005e000a008c02d006e002407e8027008a10946dd82e70021002623a803d005a00dc02c805d00b600241b4400b80aa002a00cc01900150046008850080f71654005407380222272036c0111145018e008884a80c310ac2d6800a809f002c21591208093004444f403d85b6025a01bc439001500ce081800a805b16cc005401d80220074005402b80220aca009c0130047009c4cd85b500020c0445a848300462654027870917cd008e013899b00420f7423d8e851331004e180800b000201b445c88c10032012c01b401180460004009802b00e60042015c013035a00ac03080fd00b200b403c803d01022da2016c1ad0056018407e8063197d004e0058049035a00ac03080fd0562004c03e8ed5061e00b465f8dbb21b600cc111402d801601ec024802b00c203f402c82b100f200b40f68f2d196d01f6015806101fa016465c80791b7901ee015806101fa01645b480791789004e005806100920ac4009842b00fa00442458426802300ac008404980ea012201ac0670069013e4b3852313290126024802b00c603f4022404985be0cac23a8048805b013c0164079809601de00090da800b00146114075a16a002a037cf83001500c629080311a6d015e231800c80a301446674045808a335a028cb6d00ae3342022c045199e0e1466880511daa2db2022c045070e3342035c0732109018e01180610056120c00090db009605bc0d690db06c600c46de406188ea0b7c024909d054d00ae015800a80b710ec1b085ae806f16d401b402f86e600ba02bc38f005d01461ca802e809b13f4017404b8a0600ba022c38d005d00f61cd802e80730de4017400582560012018c357005d00b65b481e51969009e036800a804714a416e805b1a8209ac60a8e9f04a2028c05f402180420012006c00d0009001e0038038804311b4035401589ea00ba005c007001500266dc81d503ae314a003c001000e00540184007802a001c0178529004e254c004804d0379001e035845f0046065c003851d0059005e3428004802b00540258004802b00240108f250e3639d423a806b0256090400a80170d11008623a806b00a20024010802713fe012c002803d158e16042d187270d26011401386891a9e0b8c80e8a5e8097009c028805d0a321f2c231804b000d005e1719017002d0116120801480430004030804500020b6c01389ad0b6e008438f851d0e2215042338005132a1e2c13a8056808b01140378014808b011400a40278852009c0cb8062804f009c02f80e2804f009c255803080e70d540174071885a00ba02dc47500b501b686a85910922271c2a291070ea2269a00fc529003d016e02d8d2680d3016c35f405f80b60bb202ec05b1429012602d8fb0803f016c2e540118e120332003c0150482016c0db80b900921f2c00480e3032e19c451a82c70021001600388a1000a004c215801f005e10e444788b7118609c42c7846707aa234c256805e803f001476388a1000f001400f805f00d221f402e81a300b2096c489888f05b609d400386ef203600ba00fc8d7003e017a002c00511ae0144005400580e2002c00a800b000a073402f4005800a01a602d806c800b002c00089ef00421c743738005095625ac89e806880e3000402d805d08ea3604120800a80db0bb402ec05f00ba002c429801f11ae01b444780710a46068c235860480e3017400c800a80db017400581c900ba002c00f88d70b6a214c45b86250031019e1ac802e80bb019c077805c80c700146cb405d80ba0004239805b00c6038c2358197005a360406b406b80b63602034c9f3039a2b42033c00101de251c54f846101e2370c219802e80c703bc51680090419017e00088ce80bb00044a3405b8102018c02f85790af60d8c017805d00b5018e2bb857b0875017e2bb857b00be10ec577405f8aee15ec0a2405d873a0e6459b405b96660e6c5a140538b7a1d3c0d09114804f00f4013405180a2045c028830b061a02fa028c04900290136219806a80973ca401040498002090416e828d05fa34ea023c51d146900ee2db851d1b6d00b6002802c8073117c7c985e6806f068c0144031835a038a016c2550a96155c78540038006019a014c523031d007e014802d003e29f42204029805a228400f896b0b9a00a401884f5006e12ac0d68da5070e37041bc899d04b6279a018c037006200b400f84ab14b627c40d181ad134a096c6d240318b9a00a401880378b2216b424890d0805b007c2e680290b22)) (q (ReplayFast.packedGroup 3 0x1bc46d842b0075000e00e80010022000c002800d00be436c030801d0a52004c16c8021000e169c28e89528007000c0138001001a237a001c01d0266004c0788469001a16d400186790d761aac61082810aba0ff40278001008d000e00585850e7e175400284c9001e0b8c0014005801a000443f801d0012003400280270002237a002c0590002003c00a800d002e0b8c006803f10fe096c16d8275000a09ec1664017801602cc12d887e802b0004036800d803a12ac012802b0b6a003427b81a1002a0be40e1805304de005c00d4015803a009400985210056003427b85b500ae070a006c01d004a00ac01180150e12) (ReplayFast.packedGroup 2 0x10006009c004800b22361f2c00f88c48007000c002806f085601a4003400b80be0012004c00300de10ac00640038006002401380030016239402c80650b6a012c00c84670051003603480048017000c46c4009803a22ea003c01d11710016002801d00120062002c01d21b60c0c009800311b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25470 : (runProg 6 (evenMask 217) (s25470,get4 s25470 0) p25470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h38 h64 h76 h80 h84 h90 h93 h102 h104 h107 h112 h116 h117 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25470 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4554 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1079,(R Z5303 u117 117),Z1079,Z1079⟩,⟨(R Z2161 u58 58),(R Z6847 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3355,(R Z7683 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R Z4779 u12 12) u76 76),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5693 u100 100),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2426 u48 48),Z7002,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3570⟩,⟨⟨(R Z491 u90 90),(R Z4920 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1590 93),Z6115,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2681,(R Z7186 u116 116),Z2681,Z2681⟩,Z3806⟩,⟨⟨(R u1 Z814 1),(R Z5121 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,Z6751,Z1791,Z1791⟩,⟨(R u57 Z3021 57),(R Z7470 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4627,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1121,(R Z5469 u117 117),Z1121,Z1121⟩,⟨Z2204,Z6878,Z2204,Z2204⟩,⟨Z3420,(R (R Z7746 u28 28) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4830 u12 12) u76 76),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1376,Z5763,Z1376,Z1376⟩,⟨(R u121 Z2541 121),Z7064,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3649⟩,⟨⟨(R Z625 u29 29),Z4985,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1643,Z6462,Z1643,Z1643⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z7246 u116 116),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3861⟩,⟨⟨(R u26 Z879 26),(R (R Z5163 u84 84) u107 107),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1840 u40 40),Z6773,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z3079,Z7516,Z3079,Z3079⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4731,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1148 7),(R Z5588 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2316,Z6895,Z2316,Z2316⟩,⟨Z3458,Z7799,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4867 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u93 Z1479 93),(R Z5795 u107 107),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R Z2608 u116 116),(R Z7097 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3713⟩,⟨⟨Z683,(R (R Z5025 u107 107) u117 117),Z683,Z683⟩,⟨(R u65 Z1695 65),Z6650,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u104 Z2907 104) 120),(R Z7295 u80 80),(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,Z3883⟩,⟨⟨Z935,Z5220,Z935,Z935⟩,⟨(R (R u38 Z1948 38) u40 40),Z6802,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u126 Z3204 126),(R Z7550 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4753 u12 12) u76 76) u84 84),Z88,Z88⟩,⟨(R Z1205 u56 56),(R Z5648 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u62 Z2354 62),(R Z6933 u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3525,(R Z7842 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1546 126),Z5868,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2657,Z7146,Z2657,Z2657⟩,Z3757⟩,⟨⟨(R u7 Z720 7),Z5056,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,(R Z6729 u116 116),Z1758,Z1758⟩,⟨(R u121 Z2949 121),(R (R Z7409 u80 80) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨Z976,(R Z5273 u117 117),Z976,Z976⟩,⟨(R u121 Z2117 121),Z6823,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7605,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,Z4439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4568,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1098 u30 30),Z5312,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2171,Z6856,Z2171,Z2171⟩,⟨Z3373,Z7708,Z3373,Z3373⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1355,(R (R Z5698 u100 100) u117 117),Z1355,Z1355⟩,⟨(R u112 Z2437 112),Z7019,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3609⟩,⟨⟨(R Z515 u12 12),(R Z4928 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u93 Z1595 93),(R Z6322 u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2692 u56 56),(R (R Z7200 u80 80) u116 116),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3823⟩,⟨⟨(R u65 Z843 65),(R (R Z5132 u84 84) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6756,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u57 Z3031 57),(R (R Z7484 u80 80) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4647,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1126,(R Z5479 u107 107),Z1126,Z1126⟩,⟨Z2210,(R Z6883 u116 116),Z2210,Z2210⟩,⟨Z3427,(R Z7753 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1390,(R Z5775 u117 117),Z1390,Z1390⟩,⟨(R Z2556 u117 117),(R Z7070 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3656⟩,⟨⟨Z632,(R Z4996 u100 100),Z632,Z632⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6543 u28 28),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z7255 u28 28) u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3866⟩,⟨⟨Z909,(R Z5170 u84 84),Z909,Z909⟩,⟨(R u38 Z1874 38),(R Z6782 u80 80),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7523 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4736 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1163 71),(R Z5608 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2321,Z6900,Z2321,Z2321⟩,⟨Z3472,(R Z7813 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u93 Z1487 93),(R (R Z5807 u107 107) u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2613,Z7111,Z2613,Z2613⟩,Z3725⟩,⟨⟨(R Z700 u80 80),Z5031,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1703 65),Z6714,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7313,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨Z943,(R Z5248 u100 100),Z943,Z943⟩,⟨(R u7 Z1992 7),Z6807,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3209 126),(R Z7578 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4233⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1217 120),(R Z5667 u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u62 Z2367 62),(R Z6943 u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3531⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4900 u12 12) u76 76) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1562,(R Z5990 u28 28),Z1562,Z1562⟩,⟨(R Z2661 u116 116),Z7154,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3778⟩,⟨⟨(R u71 Z742 71),(R (R Z5064 u84 84) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1762 u100 100),Z6734,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2955 121),(R Z7428 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4015 u12 12) u76 76) u107 107)⟩,⟨⟨Z983,(R (R Z5281 u107 107) u117 117),Z983,Z983⟩,⟨(R Z2131 u107 107),(R Z6829 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3319,Z7614,Z3319,Z3319⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4592 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,(R Z5446 u100 100),Z1105,Z1105⟩,⟨Z2183,(R Z6861 u116 116),Z2183,Z2183⟩,⟨Z3382,(R Z7728 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4807 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1364 u28 28),(R (R Z5704 u100 100) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u112 (R u104 Z2485 104) 112),(R Z7043 u28 28),(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,Z3616⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4935,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1606,Z6374,Z1606,Z1606⟩,⟨Z2741,Z7206,Z2741,Z2741⟩,Z3833⟩,⟨⟨(R u65 Z851 65),(R (R Z5148 u84 84) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1826,Z6761,Z1826,Z1826⟩,⟨(R u121 Z3045 121),Z7494,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4687,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1132 7),Z5486,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2250,Z6887,Z2250,Z2250⟩,⟨Z3445,(R (R Z7764 u28 28) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1427,Z5782,Z1427,Z1427⟩,⟨Z2576,(R (R Z7080 u80 80) u116 116),Z2576,Z2576⟩,Z3674⟩,⟨⟨Z647,Z5013,Z647,Z647⟩,⟨(R u1 Z1666 1),Z6606,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2840,Z7272,Z2840,Z2840⟩,Z3875⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5186 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z6789 u80 80),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R Z3120 u128 128),(R (R Z7529 u28 28) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1171 71),(R Z5613 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2332,(R Z6915 u116 116),Z2332,Z2332⟩,⟨Z3501,Z7822,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4878 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5824 u117 117),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2632,(R Z7130 u28 28),Z2632,Z2632⟩,Z3735⟩,⟨⟨(R Z704 u80 80),Z5042,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u38 Z1713 38),Z6719,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u57 Z2941 57),(R Z7358 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z964 u84 84),(R Z5253 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1997 7),Z6812,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3231,(R Z7588 u28 28),Z3231,Z3231⟩,Z4247⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5672 u100 100) u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u126 Z2384 126),Z6953,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3546⟩,⟨⟨(R u26 Z459 26),(R (R Z4909 u84 84) u100 100),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u93 Z1580 93),(R Z6022 u116 116),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2665,Z7160,Z2665,Z2665⟩,Z3784⟩,⟨⟨(R u71 Z749 71),(R (R Z5069 u84 84) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1767,Z6741,Z1767,Z1767⟩,⟨(R u121 Z2962 121),(R (R Z7449 u28 28) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨(R Z1044 u29 29),Z5287,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2143,(R Z6837 u116 116),Z2143,Z2143⟩,⟨Z3325,(R Z7628 u116 116),Z3325,Z3325⟩,(R Z4476 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4614 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R Z5464 u107 107),Z1114,Z1114⟩,⟨Z2188,(R Z6867 u116 116),Z2188,Z2188⟩,⟨Z3390,(R (R Z7739 u28 28) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4812 u12 12) u76 76),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1370,(R Z5756 u107 107),Z1370,Z1370⟩,⟨(R u57 Z2509 57),Z7055,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3642⟩,⟨⟨Z599,Z4960,Z599,Z599⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6410 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2772,(R Z7217 u28 28),Z2772,Z2772⟩,Z3854⟩,⟨⟨(R u26 Z866 26),(R (R Z5153 u84 84) u117 117),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1833,Z6766,Z1833,Z1833⟩,⟨(R u121 Z3057 121),(R Z7502 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4104⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4704,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1141 7),Z5502,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u112 Z2280 112),(R Z6891 u28 28),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3452,Z7772,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4862 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5790 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2585 u58 58),Z7087,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3707⟩,⟨⟨Z657,Z5019,Z657,Z657⟩,⟨(R u1 Z1675 1),Z6626,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u120 Z2856 120),(R Z7281 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3879⟩,⟨⟨Z922,(R Z5213 u107 107),Z922,Z922⟩,⟨(R u38 Z1929 38),Z6795,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7536,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,(R Z5623 u107 107),Z1182,Z1182⟩,⟨(R Z2344 u125 125),Z6925,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3517,(R Z7830 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4889 u12 12) u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5837,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2651,Z7138,Z2651,Z2651⟩,Z3741⟩,⟨⟨(R u7 Z713 7),(R Z5047 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1726,Z6724,Z1726,Z1726⟩,⟨(R u57 Z2945 57),(R (R Z7401 u28 28) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨Z969,(R Z5268 u107 107),Z969,Z969⟩,⟨(R u57 Z2091 57),Z6817,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3254,(R Z7593 u28 28),Z3254,Z3254⟩,Z4347⟩⟩,⟨⟨⟨Z164,(R (R Z4774 u12 12) u76 76),Z164,Z164⟩,⟨(R u121 Z1277 121),(R Z5681 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,(R Z6994 u28 28),Z2401,Z2401⟩,Z3564⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4915 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1585,Z6038,Z1585,Z1585⟩,⟨Z2674,(R Z7170 u116 116),Z2674,Z2674⟩,Z3800⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5092 u84 84),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1773,(R Z6746 u116 116),Z1773,Z1773⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7461 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R u93 Z1054 93),Z5298,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2154,(R Z6842 u28 28),Z2154,Z2154⟩,⟨Z3341,(R (R Z7650 u28 28) u116 116),Z3341,Z3341⟩,(R Z4484 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4555 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1082,Z5305,Z1082,Z1082⟩,⟨(R Z2162 u58 58),Z6848,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3357,(R Z7691 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z194,(R (R (R Z4780 u12 12) u76 76) u117 117),Z194,Z194⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5694 u100 100) u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2427,Z7009,Z2427,Z2427⟩,Z3572⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4922,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u93 Z1591 93),Z6202,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2682,(R Z7188 u80 80),Z2682,Z2682⟩,Z3808⟩,⟨⟨(R u1 Z817 1),(R (R Z5128 u84 84) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6752,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z3022 57),(R Z7471 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4043 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4635 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1123,Z5471,Z1123,Z1123⟩,⟨Z2207,(R Z6879 u116 116),Z2207,Z2207⟩,⟨Z3422,(R Z7748 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4832 u12 12) u76 76),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1378,(R Z5764 u117 117),Z1378,Z1378⟩,⟨(R u121 Z2542 121),(R Z7066 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3651⟩,⟨⟨(R u93 Z628 93),(R Z4992 u100 100),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1654 u128 128),(R Z6486 u116 116),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u62 Z2790 62),(R Z7250 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3862⟩,⟨⟨(R u26 Z882 26),(R Z5166 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1844 u40 40),Z6775,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7518,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4732,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1149 7),(R (R Z5589 u100 100) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2318,Z6897,Z2318,Z2318⟩,⟨Z3469,Z7800,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u93 Z1481 93),(R (R Z5803 u107 107) u117 117),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2610 u116 116),Z7100,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3715⟩,⟨⟨Z684,(R Z5027 u107 107),Z684,Z684⟩,⟨(R u65 Z1698 65),(R Z6694 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2908 120),(R Z7300 u80 80),(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z3884⟩,⟨⟨Z938,Z5221,Z938,Z938⟩,⟨(R u38 Z1949 38),Z6803,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u126 Z3206 126),(R Z7562 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4223⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1206 u56 56),(R (R Z5663 u100 100) u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6934 u80 80),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3527,(R Z7849 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4896 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,(R Z5871 u117 117),Z1553,Z1553⟩,⟨Z2658,Z7148,Z2658,Z2658⟩,Z3763⟩,⟨⟨(R u7 Z722 7),(R Z5058 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6731,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u121 Z2951 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨Z977,Z5275,Z977,Z977⟩,⟨(R u121 Z2119 121),Z6825,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7608,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4575 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1101 u30 30),Z5433,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2175,Z6857,Z2175,Z2175⟩,⟨Z3375,(R Z7710 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4803 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1358,(R Z5700 u100 100),Z1358,Z1358⟩,⟨Z2443,(R Z7020 u116 116),Z2443,Z2443⟩,Z3611⟩,⟨⟨(R Z518 u12 12),Z4931,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1597,Z6350,Z1597,Z1597⟩,⟨Z2729,Z7202,Z2729,Z2729⟩,Z3824⟩,⟨⟨(R u65 Z845 65),(R (R Z5133 u84 84) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,Z6757,Z1820,Z1820⟩,⟨(R u57 Z3032 57),(R (R Z7486 u80 80) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4676,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1127,(R Z5480 u107 107),Z1127,Z1127⟩,⟨Z2242,Z6884,Z2242,Z2242⟩,⟨Z3428,(R Z7755 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1391,Z5777,Z1391,Z1391⟩,⟨Z2560,(R (R Z7072 u28 28) u80 80),Z2560,Z2560⟩,Z3658⟩,⟨⟨(R u93 Z635 93),(R Z4997 u100 100),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z6562 u28 28) u116 116),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u126 Z2816 126),Z7258,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3868⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5178 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1879 38),(R Z6785 u80 80),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z3107,(R Z7524 u28 28),Z3107,Z3107⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4738 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1165 71),Z5609,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2325,(R Z6902 u80 80),Z2325,Z2325⟩,⟨Z3473,Z7814,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1490 93),(R Z5810 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2619,(R Z7116 u116 116),Z2619,Z2619⟩,Z3727⟩,⟨⟨(R Z701 u80 80),(R Z5032 u117 117),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1704 65),Z6715,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2938 57),(R Z7322 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨Z954,(R (R Z5249 u100 100) u107 107),Z954,Z954⟩,⟨(R u7 Z1993 7),(R Z6808 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7581,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,Z4236⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u120 Z1223 120),(R (R Z5668 u100 100) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6947,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3533⟩,⟨⟨Z436,(R (R Z4903 u12 12) u76 76),Z436,Z436⟩,⟨Z1563,Z5998,Z1563,Z1563⟩,⟨(R Z2662 u116 116),Z7155,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3780⟩,⟨⟨(R u71 Z745 71),(R Z5065 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1763 u102 102),Z6735,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2956 121),(R Z7437 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4016 u12 12) u76 76) u107 107)⟩,⟨⟨Z986,(R Z5283 u107 107),Z986,Z986⟩,⟨Z2136,Z6832,Z2136,Z2136⟩,⟨Z3321,(R Z7616 u116 116),Z3321,Z3321⟩,Z4467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4600 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1107,(R Z5448 u100 100),Z1107,Z1107⟩,⟨Z2185,Z6863,Z2185,Z2185⟩,⟨Z3385,(R Z7734 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4808 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1365 u28 28),(R Z5707 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z7046,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3619⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4936,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1614,Z6378,Z1614,Z1614⟩,⟨Z2743,Z7208,Z2743,Z2743⟩,Z3835⟩,⟨⟨(R u65 Z853 65),(R Z5149 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,(R Z6762 u116 116),Z1827,Z1827⟩,⟨(R u121 Z3046 121),Z7495,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4091⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4688,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1135 7),Z5494,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2256,Z6888,Z2256,Z2256⟩,⟨Z3446,(R Z7765 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4848 u12 12) u76 76) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5784 u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2581 u58 58),(R Z7081 u80 80),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3675⟩,⟨⟨Z652,Z5015,Z652,Z652⟩,⟨(R u1 Z1668 1),Z6614,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2848 u56 56),Z7274,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3876⟩,⟨⟨(R Z915 u90 90),(R (R Z5188 u84 84) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R Z1920 u102 102) u103 103) u117 117),(R (R Z6791 u80 80) u116 116),(R (R (R Z1920 u102 102) u103 103) u117 117),(R (R (R Z1920 u102 102) u103 103) u117 117)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7530 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4743 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1172 71),Z5616,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2334,Z6919,Z2334,Z2334⟩,⟨Z3503,Z7827,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5830,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2634,(R Z7131 u28 28),Z2634,Z2634⟩,Z3737⟩,⟨⟨Z705,(R Z5043 u117 117),Z705,Z705⟩,⟨(R u38 Z1718 38),Z6720,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u57 Z2942 57),(R (R Z7360 u28 28) u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z966 u84 84),(R (R Z5254 u100 100) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2083,Z6814,Z2083,Z2083⟩,⟨(R Z3232 u64 64),(R Z7589 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4248⟩⟩,⟨⟨⟨Z141,(R (R (R Z4767 u12 12) u76 76) u84 84),Z141,Z141⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5674 u100 100) u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6961 u28 28),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3547⟩,⟨⟨(R Z462 u12 12),(R Z4911 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u93 Z1581 93),(R Z6023 u116 116),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2668,(R Z7161 u116 116),Z2668,Z2668⟩,Z3787⟩,⟨⟨(R u71 Z751 71),(R Z5071 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1768,Z6742,Z1768,Z1768⟩,⟨(R u121 Z2963 121),(R (R Z7450 u28 28) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4027 u12 12) u76 76)⟩,⟨⟨Z1046,(R Z5288 u117 117),Z1046,Z1046⟩,⟨Z2147,(R Z6839 u28 28),Z2147,Z2147⟩,⟨Z3326,(R Z7630 u116 116),Z3326,Z3326⟩,(R (R Z4478 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4615 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1116,Z5465,Z1116,Z1116⟩,⟨Z2194,Z6868,Z2194,Z2194⟩,⟨Z3413,(R Z7741 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z268,(R (R (R Z4826 u12 12) u76 76) u100 100),Z268,Z268⟩,⟨Z1372,(R (R Z5757 u107 107) u117 117),Z1372,Z1372⟩,⟨(R u57 Z2512 57),Z7056,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3644⟩,⟨⟨(R Z620 u29 29),Z4961,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1633,Z6422,Z1633,Z1633⟩,⟨(R u62 Z2777 62),Z7220,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3858⟩,⟨⟨(R u26 Z873 26),(R Z5156 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1834,Z6767,Z1834,Z1834⟩,⟨(R u121 Z3059 121),Z7506,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4715 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1143 7),(R Z5504 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6892,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3454,Z7778,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4863 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5791 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2586 u58 58),Z7088,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3708⟩,⟨⟨Z663,Z5020,Z663,Z663⟩,⟨(R u65 Z1689 65),Z6638,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2858 120),(R Z7288 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3880⟩,⟨⟨Z926,Z5214,Z926,Z926⟩,⟨(R u38 Z1931 38),(R Z6796 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u62 Z3182 62),(R Z7537 u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4749 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,Z5627,Z1193,Z1193⟩,⟨(R Z2345 u125 125),Z6926,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3519,(R Z7832 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5858 u117 117),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2652,Z7139,Z2652,Z2652⟩,Z3750⟩,⟨⟨(R u7 Z714 7),Z5050,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u38 Z1729 38),Z6725,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u57 Z2946 57),(R Z7404 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4002 u12 12) u76 76) u100 100)⟩,⟨⟨Z971,Z5269,Z971,Z971⟩,⟨(R u57 Z2093 57),Z6818,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3256,(R Z7594 u28 28),Z3256,Z3256⟩,Z4363⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4775 u12 12) u76 76) u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5682 u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2413,(R Z6995 u28 28),Z2413,Z2413⟩,Z3566⟩,⟨⟨(R Z488 u76 76),(R Z4916 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1586,Z6046,Z1586,Z1586⟩,⟨Z2675,(R Z7178 u28 28),Z2675,Z2675⟩,Z3801⟩,⟨⟨(R Z782 u48 48),(R Z5096 u84 84),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1787,Z6748,Z1787,Z1787⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7464 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4032 u12 12) u76 76)⟩,⟨⟨(R Z1072 u117 117),(R Z5299 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2157 u58 58),(R Z6844 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3351,Z7663,Z3351,Z3351⟩,(R (R Z4499 u100 100) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4559,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1088,(R Z5308 u117 117),Z1088,Z1088⟩,⟨Z2164,Z6850,Z2164,Z2164⟩,⟨Z3359,(R Z7693 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4782 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5696 u100 100),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u112 Z2430 112),(R Z7014 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3574⟩,⟨⟨Z493,(R Z4925 u100 100),Z493,Z493⟩,⟨(R u93 Z1592 93),Z6206,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2686,(R (R Z7192 u28 28) u80 80),Z2686,Z2686⟩,Z3809⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6753,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z3029 57),(R (R Z7472 u80 80) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4046 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4643,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1124,Z5472,Z1124,Z1124⟩,⟨Z2208,Z6880,Z2208,Z2208⟩,⟨Z3424,(R Z7750 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R (R Z4839 u12 12) u76 76) u100 100),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1388,Z5766,Z1388,Z1388⟩,⟨(R u121 Z2547 121),Z7067,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3652⟩,⟨⟨Z629,(R (R Z4993 u100 100) u107 107),Z629,Z629⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6538 u28 28),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7253 u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3863⟩,⟨⟨(R u26 Z884 26),(R Z5167 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1871,Z6776,Z1871,Z1871⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7520 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R Z4144 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1158 71),(R Z5592 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2319,Z6898,Z2319,Z2319⟩,⟨Z3470,(R Z7801 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1484 93),(R Z5805 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2611,Z7101,Z2611,Z2611⟩,Z3716⟩,⟨⟨Z686,(R Z5028 u107 107),Z686,Z686⟩,⟨(R u65 Z1700 65),(R Z6710 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z7301 u80 80),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z3885⟩,⟨⟨Z940,(R Z5235 u100 100),Z940,Z940⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z6804 u116 116),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u126 Z3207 126),(R Z7564 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4231⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1207 u56 56),(R Z5664 u100 100),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u62 Z2358 62),(R Z6939 u80 80),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3528,(R Z7851 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4897 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1558,Z5958,Z1558,Z1558⟩,⟨Z2659,(R Z7150 u116 116),Z2659,Z2659⟩,Z3775⟩,⟨⟨(R u7 Z723 7),(R (R Z5061 u84 84) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6732,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u121 Z2952 121),(R Z7416 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨Z980,Z5276,Z980,Z980⟩,⟨(R u121 Z2126 121),Z6826,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7610 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4583,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1102 u30 30),(R Z5444 u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2177,Z6859,Z2177,Z2177⟩,⟨Z3376,Z7714,Z3376,Z3376⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1361,(R Z5701 u100 100),Z1361,Z1361⟩,⟨(R (R Z2453 u103 103) u107 107),(R Z7025 u116 116),(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,Z3613⟩,⟨⟨Z519,Z4932,Z519,Z519⟩,⟨Z1598,Z6354,Z1598,Z1598⟩,⟨Z2735,Z7204,Z2735,Z2735⟩,Z3825⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,Z6758,Z1821,Z1821⟩,⟨(R u57 Z3033 57),Z7490,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4679 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1128,Z5482,Z1128,Z1128⟩,⟨Z2244,Z6885,Z2244,Z2244⟩,⟨Z3430,(R (R Z7757 u28 28) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1392,Z5778,Z1392,Z1392⟩,⟨Z2567,(R Z7075 u80 80),Z2567,Z2567⟩,Z3663⟩,⟨⟨(R u93 Z641 93),(R Z5000 u100 100),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1659,Z6570,Z1659,Z1659⟩,⟨Z2825,Z7268,Z2825,Z2825⟩,Z3873⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5179 u84 84) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1885,(R Z6786 u80 80),Z1885,Z1885⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7525 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1167 71),Z5611,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2326,(R Z6907 u28 28),Z2326,Z2326⟩,⟨Z3498,(R Z7815 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z387,(R (R (R Z4875 u12 12) u76 76) u107 107),Z387,Z387⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5812 u107 107) u117 117),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2620,Z7121,Z2620,Z2620⟩,Z3729⟩,⟨⟨(R Z702 u80 80),Z5034,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1706,(R Z6716 u80 80),Z1706,Z1706⟩,⟨(R u57 Z2939 57),Z7325,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨Z958,(R Z5250 u100 100),Z958,Z958⟩,⟨(R u7 Z1995 7),Z6810,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3211,Z7584,Z3211,Z3211⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5670 u100 100),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6949 u28 28),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3534⟩,⟨⟨Z440,(R Z4904 u84 84),Z440,Z440⟩,⟨(R Z1574 u29 29),Z6002,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2663 u116 116),(R Z7156 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3782⟩,⟨⟨(R u71 Z746 71),(R Z5067 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z6738 u28 28),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u121 Z2957 121),(R (R Z7446 u28 28) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4017 u12 12) u76 76)⟩,⟨⟨Z989,(R Z5284 u107 107),Z989,Z989⟩,⟨Z2140,Z6835,Z2140,Z2140⟩,⟨Z3322,(R Z7621 u116 116),Z3322,Z3322⟩,(R Z4473 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4602 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,(R (R Z5450 u100 100) u117 117),Z1108,Z1108⟩,⟨Z2186,Z6865,Z2186,Z2186⟩,⟨Z3386,(R Z7735 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z247,(R (R (R Z4809 u12 12) u76 76) u117 117),Z247,Z247⟩,⟨Z1368,(R Z5753 u107 107),Z1368,Z1368⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z7050,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,Z3620⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4954 u100 100),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6394 u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2744,(R Z7213 u116 116),Z2744,Z2744⟩,Z3837⟩,⟨⟨(R u65 Z856 65),(R Z5151 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,Z6763,Z1828,Z1828⟩,⟨(R u121 Z3048 121),Z7497,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4691,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1137 7),(R Z5495 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6889,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3447,(R (R Z7766 u28 28) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4859 u12 12) u76 76) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5785 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2582 u58 58),Z7082,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3677⟩,⟨⟨Z653,Z5016,Z653,Z653⟩,⟨(R u1 Z1672 1),Z6618,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2849 u56 56),Z7275,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3877⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5210 u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R Z1921 u102 102) u103 103) u117 117),Z6793,(R (R (R Z1921 u102 102) u103 103) u117 117),(R (R (R Z1921 u102 102) u103 103) u117 117)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7532,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4745 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1174 71),(R Z5619 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2336,Z6920,Z2336,Z2336⟩,⟨Z3505,(R Z7828 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4881 u12 12) u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5833 u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2635,(R Z7134 u28 28),Z2635,Z2635⟩,Z3738⟩,⟨⟨(R u7 Z707 7),Z5045,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u38 Z1723 38),Z6722,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u57 Z2943 57),Z7373,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z3982 u12 12) u76 76)⟩,⟨⟨(R Z967 u84 84),(R Z5256 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2086 57),Z6815,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3233 u64 64),(R Z7590 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4332⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4769 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6964,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3550⟩,⟨⟨Z473,(R (R Z4912 u84 84) u107 107),Z473,Z473⟩,⟨(R u93 Z1582 93),Z6030,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2669,Z7162,Z2669,Z2669⟩,Z3789⟩,⟨⟨(R Z754 u80 80),(R Z5072 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1770,Z6744,Z1770,Z1770⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R (R Z7451 u28 28) u80 80) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨(R Z1047 u29 29),Z5290,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2149,(R Z6840 u28 28),Z2149,Z2149⟩,⟨Z3337,(R Z7646 u28 28),Z3337,Z3337⟩,(R (R Z4480 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4616 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1118,Z5467,Z1118,Z1118⟩,⟨Z2196,Z6871,Z2196,Z2196⟩,⟨Z3415,(R Z7742 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z290,(R (R Z4828 u12 12) u76 76),Z290,Z290⟩,⟨Z1373,(R Z5759 u107 107),Z1373,Z1373⟩,⟨(R u57 Z2518 57),Z7061,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3645⟩,⟨⟨Z621,(R Z4962 u117 117),Z621,Z621⟩,⟨Z1634,(R Z6442 u116 116),Z1634,Z1634⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z7225 u116 116),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3859⟩,⟨⟨(R u26 Z875 26),(R (R Z5157 u84 84) u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1838,Z6768,Z1838,Z1838⟩,⟨(R Z3069 u107 107),(R Z7512 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩,Z4115⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4716 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1145 7),(R Z5505 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2295,Z6893,Z2295,Z2295⟩,⟨Z3455,(R Z7780 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1475 93),(R (R Z5792 u107 107) u117 117),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2596,Z7089,Z2596,Z2596⟩,Z3710⟩,⟨⟨Z667,(R Z5021 u107 107),Z667,Z667⟩,⟨(R u65 Z1692 65),(R Z6646 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2860 120),(R Z7290 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3881⟩,⟨⟨Z928,Z5216,Z928,Z928⟩,⟨(R u38 Z1933 38),Z6799,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u62 Z3191 62),(R Z7544 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4750 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1194,Z5630,Z1194,Z1194⟩,⟨(R Z2346 u125 125),Z6928,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3521,(R Z7838 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4892 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1541 126),(R Z5859 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2655,(R Z7143 u116 116),Z2655,Z2655⟩,Z3753⟩,⟨⟨(R u7 Z716 7),(R Z5052 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1736,Z6727,Z1736,Z1736⟩,⟨(R u57 Z2947 57),(R Z7405 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4003 u12 12) u76 76) u100 100)⟩,⟨⟨Z973,Z5271,Z973,Z973⟩,⟨(R u57 Z2095 57),(R Z6819 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3257,(R (R Z7595 u28 28) u116 116),Z3257,Z3257⟩,Z4364⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4776 u12 12) u76 76),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5683 u100 100) u117 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2423 u48 48),(R (R Z6999 u28 28) u116 116),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3568⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4917 u84 84) u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1588,Z6070,Z1588,Z1588⟩,⟨Z2676,Z7181,Z2676,Z2676⟩,Z3803⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z5101 u84 84),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1788,(R Z6749 u80 80),Z1788,Z1788⟩,⟨(R u57 Z3019 57),(R (R Z7466 u80 80) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4035 u12 12) u76 76) u117 117)⟩,⟨⟨Z1076,Z5301,Z1076,Z1076⟩,⟨(R Z2159 u58 58),(R Z6845 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3352,(R Z7671 u116 116),Z3352,Z3352⟩,(R Z4506 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4567,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1097 u30 30),(R Z5309 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2166,Z6852,Z2166,Z2166⟩,⟨Z3372,(R (R Z7695 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4800 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1341,(R Z5697 u100 100),Z1341,Z1341⟩,⟨(R u112 Z2431 112),Z7016,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3579⟩,⟨⟨(R Z514 u12 12),Z4927,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u93 Z1594 93),Z6262,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2688 u56 56),(R Z7195 u80 80),(R Z2688 u56 56),(R Z2688 u56 56)⟩,Z3818⟩,⟨⟨(R u65 Z840 65),(R (R Z5130 u84 84) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z6754 u28 28),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z3030 57),(R (R Z7477 u80 80) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4047 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1125,(R Z5473 u107 107),Z1125,Z1125⟩,⟨Z2209,(R Z6881 u116 116),Z2209,Z2209⟩,⟨Z3425,(R (R Z7752 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R (R Z4840 u12 12) u76 76) u100 100) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1389,Z5774,Z1389,Z1389⟩,⟨(R u121 Z2548 121),(R Z7069 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3653⟩,⟨⟨(R u93 Z631 93),(R Z4994 u100 100),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6542 u28 28),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7254 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3864⟩,⟨⟨Z897,(R (R Z5168 u84 84) u117 117),Z897,Z897⟩,⟨(R u38 Z1873 38),(R Z6777 u116 116),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7522 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4734 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1161 71),(R (R Z5594 u100 100) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2320,(R Z6899 u116 116),Z2320,Z2320⟩,⟨Z3471,Z7812,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u93 Z1485 93),(R Z5806 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2612 u116 116),Z7106,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3719⟩,⟨⟨(R Z699 u80 80),Z5030,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1701 65),Z6713,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z7312,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,Z3886⟩,⟨⟨Z942,Z5237,Z942,Z942⟩,⟨(R u7 Z1990 7),Z6806,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3208 126),(R Z7568 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4232⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1212 120),(R Z5666 u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6940 u80 80),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3530⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1560,Z5962,Z1560,Z1560⟩,⟨(R Z2660 u116 116),Z7152,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3776⟩,⟨⟨(R u7 Z725 7),(R Z5063 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6733 u80 80),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u121 Z2953 121),(R Z7427 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4014 u12 12) u76 76) u107 107)⟩,⟨⟨Z982,(R Z5277 u107 107),Z982,Z982⟩,⟨(R u121 Z2128 121),(R Z6827 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,Z7612,Z3318,Z3318⟩,Z4463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4590 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,(R (R Z5445 u100 100) u107 107),Z1103,Z1103⟩,⟨Z2180,Z6860,Z2180,Z2180⟩,⟨Z3378,(R Z7716 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4805 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1363 u28 28),(R (R Z5703 u100 100) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u112 (R u104 Z2482 104) 112),(R Z7034 u116 116),(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,Z3615⟩,⟨⟨(R Z540 u76 76),(R Z4933 u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1604,Z6370,Z1604,Z1604⟩,⟨Z2740,(R Z7205 u28 28),Z2740,Z2740⟩,Z3830⟩,⟨⟨(R u65 Z849 65),(R (R Z5137 u84 84) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z6760,Z1822,Z1822⟩,⟨(R u57 Z3034 57),(R Z7491 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4686,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,(R Z5484 u117 117),Z1129,Z1129⟩,⟨Z2245,(R Z6886 u80 80),Z2245,Z2245⟩,⟨Z3443,(R Z7758 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1393,(R Z5779 u117 117),Z1393,Z1393⟩,⟨Z2572,(R Z7076 u80 80),Z2572,Z2572⟩,Z3672⟩,⟨⟨(R u93 Z644 93),(R Z5012 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1663 1),Z6602,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2836,(R Z7270 u116 116),Z2836,Z2836⟩,Z3874⟩,⟨⟨(R Z913 u84 84),(R Z5182 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,(R Z6787 u80 80),Z1897,Z1897⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7527 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4741 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1169 71),Z5612,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2330,Z6910,Z2330,Z2330⟩,⟨Z3500,(R Z7821 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4877 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z5813 u107 107) u117 117),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2623,(R Z7129 u28 28),Z2623,Z2623⟩,Z3733⟩,⟨⟨Z703,Z5035,Z703,Z703⟩,⟨Z1712,Z6717,Z1712,Z1712⟩,⟨(R u57 Z2940 57),Z7346,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z961,(R Z5252 u100 100),Z961,Z961⟩,⟨(R u7 Z1996 7),Z6811,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3230,(R Z7586 u116 116),Z3230,Z3230⟩,Z4246⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1235,(R Z5671 u100 100),Z1235,Z1235⟩,⟨(R u126 Z2380 126),Z6952,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3545⟩,⟨⟨(R u26 Z446 26),(R Z4906 u84 84),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1578,Z6014,Z1578,Z1578⟩,⟨(R Z2664 u116 116),Z7159,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3783⟩,⟨⟨(R u71 Z748 71),(R Z5068 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z6740,Z1765,Z1765⟩,⟨(R u121 Z2961 121),(R (R Z7447 u28 28) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨Z1023,Z5286,Z1023,Z1023⟩,⟨Z2141,Z6836,Z2141,Z2141⟩,⟨Z3323,Z7622,Z3323,Z3323⟩,(R Z4475 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4607 u107 107) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1113,(R Z5453 u100 100),Z1113,Z1113⟩,⟨Z2187,Z6866,Z2187,Z2187⟩,⟨Z3388,(R Z7737 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u38 Z265 38),(R (R Z4811 u12 12) u76 76),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1369,(R Z5755 u107 107),Z1369,Z1369⟩,⟨Z2507,(R Z7051 u116 116),Z2507,Z2507⟩,Z3641⟩,⟨⟨(R Z545 u107 107),Z4956,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6398,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2745,Z7216,Z2745,Z2745⟩,Z3840⟩,⟨⟨Z864,(R Z5152 u84 84),Z864,Z864⟩,⟨Z1832,(R Z6764 u80 80),Z1832,Z1832⟩,⟨(R u121 Z3055 121),(R Z7499 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4100⟩⟩,⟨⟨⟨Z35,(R Z4696 u117 117),Z35,Z35⟩,⟨(R u7 Z1139 7),Z5498,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2267 u12 12) u48 48),Z6890,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3451,(R (R Z7768 u28 28) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4860 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5788,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2584 u58 58),Z7084,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3679⟩,⟨⟨Z654,(R Z5017 u117 117),Z654,Z654⟩,⟨(R u1 Z1674 1),(R Z6622 u116 116),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2850 u56 56),(R Z7276 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3878⟩,⟨⟨Z917,Z5212,Z917,Z917⟩,⟨(R (R Z1923 u103 103) u117 117),Z6794,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7533,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4746 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1175 71),(R (R Z5621 u107 107) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2342 u125 125),Z6924,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3506,Z7829,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4882 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5834 u117 117),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2637,(R (R Z7135 u28 28) u116 116),Z2637,Z2637⟩,Z3739⟩,⟨⟨(R u7 Z710 7),Z5046,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u38 Z1724 38),Z6723,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u57 Z2944 57),(R Z7393 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z3983 u12 12) u76 76)⟩,⟨⟨(R Z968 u84 84),(R Z5257 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2089 57),(R Z6816 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3234 u64 64),(R Z7591 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4339⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4772 u12 12) u76 76) u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u121 Z1276 121),(R (R Z5679 u100 100) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2393 126),Z6985,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3563⟩,⟨⟨Z484,(R Z4913 u84 84),Z484,Z484⟩,⟨(R u93 Z1583 93),Z6031,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2670,(R Z7168 u116 116),Z2670,Z2670⟩,Z3799⟩,⟨⟨(R Z779 u12 12),(R (R Z5090 u84 84) u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1771,Z6745,Z1771,Z1771⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7454 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R u93 Z1051 93),Z5291,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2151,(R Z6841 u28 28),Z2151,Z2151⟩,⟨Z3339,(R Z7648 u28 28),Z3339,Z3339⟩,(R Z4483 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4617 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1119,Z5468,Z1119,Z1119⟩,⟨Z2198,(R Z6872 u116 116),Z2198,Z2198⟩,⟨Z3417,(R Z7744 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4829 u12 12) u76 76) u107 107),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1375,Z5762,Z1375,Z1375⟩,⟨(R u121 Z2535 121),Z7062,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3647⟩,⟨⟨(R Z623 u29 29),Z4981,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1637,Z6446,Z1637,Z1637⟩,⟨(R u62 Z2781 62),Z7241,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3860⟩,⟨⟨Z877,(R (R Z5159 u84 84) u107 107),Z877,Z877⟩,⟨(R Z1839 u40 40),Z6772,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z3071,Z7515,Z3071,Z3071⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4719 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1146 7),Z5508,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2310,Z6894,Z2310,Z2310⟩,⟨Z3456,(R Z7792 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R (R Z4866 u12 12) u76 76),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u93 Z1476 93),(R Z5794 u107 107),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R Z2607 u116 116),(R Z7093 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3712⟩,⟨⟨(R Z677 u30 30),(R Z5023 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1694 65),(R Z6647 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2877 u103 103) u117 117),(R Z7294 u80 80),(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,Z3882⟩,⟨⟨Z930,(R Z5218 u117 117),Z930,Z930⟩,⟨(R (R u38 Z1945 38) u40 40),Z6800,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7548,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1203,Z5642,Z1203,Z1203⟩,⟨Z2348,Z6931,Z2348,Z2348⟩,⟨Z3524,(R Z7840 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4893 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1542 126),(R Z5864 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2656,Z7145,Z2656,Z2656⟩,Z3756⟩,⟨⟨(R u7 Z719 7),(R Z5053 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,Z6728,Z1746,Z1746⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7408 u80 80),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R (R (R Z4004 u12 12) u76 76) u100 100)⟩,⟨⟨Z974,Z5272,Z974,Z974⟩,⟨(R u121 Z2115 121),Z6822,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7596 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,Z4431⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z4778 u12 12) u76 76),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5685 u100 100),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2425 u48 48),(R Z7000 u28 28),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3569⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4919 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1589,Z6074,Z1589,Z1589⟩,⟨Z2680,Z7184,Z2680,Z2680⟩,Z3805⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R (R Z5115 u84 84) u100 100),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1790,Z6750,Z1790,Z1790⟩,⟨(R u57 Z3020 57),(R Z7468 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4036 u12 12) u76 76) u117 117)⟩,⟨⟨Z1077,Z5302,Z1077,Z1077⟩,⟨(R Z2160 u58 58),(R (R Z6846 u28 28) u116 116),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3353,(R Z7676 u116 116),Z3353,Z3353⟩,(R Z4508 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25470 ok25470)
