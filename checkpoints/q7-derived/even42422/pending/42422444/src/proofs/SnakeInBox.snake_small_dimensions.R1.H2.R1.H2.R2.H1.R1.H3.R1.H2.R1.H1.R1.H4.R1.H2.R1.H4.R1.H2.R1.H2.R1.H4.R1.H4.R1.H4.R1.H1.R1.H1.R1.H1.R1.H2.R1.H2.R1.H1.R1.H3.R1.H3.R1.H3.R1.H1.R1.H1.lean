import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s34447 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10470088732) (lf 90117) (lf 90117)) (node (lf 55528357437477) (lf 136350985551916) (lf 55528357437477) (lf 55528357437477)) (node (lf 16040730831) (lf 1130493675550572552) (lf 16040730831) (lf 16040730831)) (node (lf 2023669) (lf 6051252709085342334988) (lf 2023669) (lf 2023669))) (node (node (lf 95118293082253) (lf 954848888546983964) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 1008906378532044854) (lf 1433647) (lf 1433647)) (node (lf 66526426865737) (lf 134705744920602) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007229) (lf 7969849205141493235732) (lf 2007229) (lf 2007229))) (node (node (lf 10537312403) (lf 112160655638556) (lf 10537312403) (lf 10537312403)) (node (lf 34638576148527) (lf 1026932871938015290) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025212065) (lf 1130512370872401982) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227941) (lf 792723705108398112) (lf 3227941) (lf 3227941))) (node (node (lf 6936696433977169445004) (lf 981901273039798312) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15503777987) (lf 8412670172889455689804) (lf 15503777987) (lf 15503777987)) (node (lf 136904835916005) (lf 6051252706886319079432) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277145) (lf 7969930279830390702118) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335431) (lf 123151745187851) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 125351036928052) (lf 30239724216359) (lf 30239724216359)) (node (lf 123709085573325) (lf 137998104707084) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007157) (lf 127555161128972) (lf 2007157) (lf 2007157))) (node (node (lf 385055) (lf 864776894657495068) (lf 385055) (lf 385055)) (node (lf 864788446912544912) (lf 12214403126) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765696389844703002698) (lf 138000521789476) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326211) (lf 972862187813158934) (lf 3326211) (lf 3326211))) (node (node (lf 12416360585) (lf 8634103132980131954716) (lf 12416360585) (lf 12416360585)) (node (lf 106115691389105) (lf 15033172026) (lf 106115691389105) (lf 106115691389105)) (node (lf 9445746397715736690848) (lf 1130525565817438282) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3506485) (lf 936849888300892192) (lf 3506485) (lf 3506485))) (node (node (lf 6375858207) (lf 864785690750517292) (lf 6375858207) (lf 6375858207)) (node (lf 113813212455107) (lf 136353133035596) (lf 113813212455107) (lf 113813212455107)) (node (lf 893035) (lf 7969741112153366380552) (lf 893035) (lf 893035)) (node (lf 3391845) (lf 972891880533196880) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122437) (lf 1008911878707740736) (lf 1122437) (lf 1122437)) (node (lf 162730472685604) (lf 125351037042740) (lf 162730472685604) (lf 162730472685604)) (node (lf 1794259) (lf 1130488178797658132) (lf 1794259) (lf 1794259)) (node (lf 16577781943) (lf 891794094777614356) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957261) (lf 8412535038512355262492) (lf 5435957261) (lf 5435957261)) (node (lf 1387172460461588500) (lf 8634058111277509328950) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14832853197) (lf 1130512369261789222) (lf 14832853197) (lf 14832853197)) (node (lf 3260685) (lf 118759604551702) (lf 3260685) (lf 3260685))) (node (node (lf 50031738724379) (lf 112155286732840) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445602264933327044768) (lf 8265096213702441074752) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1876069) (lf 792710509358055432) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 891809494249029668) (lf 3440961) (lf 3440961))) (node (node (lf 10625756967207516209168) (lf 1053936877918699564) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 44535388921869) (lf 8486511200076538052698) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 7305766411889671651336) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 972891881070067792) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926016521) (lf 15033171979) (lf 40134926016521) (lf 40134926016521)) (node (lf 1351139264859242508) (lf 1026943867054456884) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 14967054547) (lf 138002668584982) (lf 14967054547) (lf 14967054547)) (node (lf 1007723) (lf 7969714097152671875092) (lf 1007723) (lf 1007723))) (node (node (lf 1812111379) (lf 8043645193033766928412) (lf 1812111379) (lf 1812111379)) (node (lf 12953526455) (lf 954868679756480570) (lf 12953526455) (lf 12953526455)) (node (lf 15101321423) (lf 118759067967576) (lf 15101321423) (lf 15101321423)) (node (lf 3277079) (lf 7969714100451206758426) (lf 3277079) (lf 3277079))) (node (node (lf 18143888187405) (lf 125351036928040) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369674947) (lf 9150620994035402981440) (lf 15369674947) (lf 15369674947)) (node (lf 128108608643271) (lf 8191020976244990836744) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391821) (lf 101166882275366) (lf 3391821) (lf 3391821))) (node (node (lf 2617548835) (lf 8633995055385167888428) (lf 2617548835) (lf 2617548835)) (node (lf 15906480269) (lf 9150639028225121796196) (lf 15906480269) (lf 15906480269)) (node (lf 202317522370640) (lf 6124985642184786214924) (lf 202317522370640) (lf 202317522370640)) (node (lf 3416479) (lf 7969930297422576746566) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 112155286634507) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 981884780365135924) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966972615) (lf 138001058430984) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 7305631306099873546252) (lf 2007219) (lf 2007219))) (node (node (lf 112710479093893) (lf 1053928081825529884) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450159) (lf 12214288438) (lf 1450159) (lf 1450159)) (node (lf 16711885013) (lf 138000521756704) (lf 16711885013) (lf 16711885013)) (node (lf 9445858999802391134396) (lf 8191246162823429537812) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 14295474325) (lf 116558702215196) (lf 14295474325) (lf 14295474325)) (node (lf 864796144030826654) (lf 981901273039798330) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345490641) (lf 972881980969123902) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260711) (lf 828753601639006240) (lf 3260711) (lf 3260711))) (node (node (lf 8117414155484147122316) (lf 14227767336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120453641) (lf 8634058123372137234508) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355080093924) (lf 7453205256490795139080) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473755) (lf 108864000622662) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597603) (lf 425995) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 918839882200645684) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912791199888) (lf 1130494775330652172) (lf 114912791199888) (lf 114912791199888)) (node (lf 958517) (lf 936849886958714892) (lf 958517) (lf 958517))) (node (node (lf 1433745) (lf 981870486713958428) (lf 1433745) (lf 1433745)) (node (lf 105564995960976) (lf 8633995060882726027318) (lf 105564995960976) (lf 105564995960976)) (node (lf 122610379350219) (lf 1130514568150859812) (lf 122610379350219) (lf 122610379350219)) (node (lf 3514795) (lf 972865486348091414) (lf 3514795) (lf 3514795))) (node (node (lf 14563942537) (lf 9150638988642703196188) (lf 14563942537) (lf 14563942537)) (node (lf 141300197744817) (lf 1053968763756265530) (lf 141300197744817) (lf 141300197744817)) (node (lf 7181475939) (lf 1130525566220091472) (lf 7181475939) (lf 7181475939)) (node (lf 3522871) (lf 7674701306558673305632) (lf 3522871) (lf 3522871))) (node (node (lf 12819095707) (lf 1035922479140732972) (lf 12819095707) (lf 12819095707)) (node (lf 129206375243971) (lf 119860995244116) (lf 129206375243971) (lf 129206375243971)) (node (lf 893029) (lf 891809492369981448) (lf 893029) (lf 893029)) (node (lf 3359079) (lf 130857454403694) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074183301) (lf 1053954470104891403) (lf 11074183301) (lf 11074183301)) (node (lf 15772016813) (lf 981896874993221684) (lf 15772016813) (lf 15772016813)) (node (lf 14698569875) (lf 1130507970007253012) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161204) (lf 6125012668180596998164) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 9731940489) (lf 864776894657544220) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 8486511180285328752694) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101304989) (lf 1130525563401519142) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 936857579513495574) (lf 3211535) (lf 3211535))) (node (node (lf 87421711769747) (lf 426024) (lf 87421711769747) (lf 87421711769747)) (node (lf 5570617411) (lf 116561118134336) (lf 5570617411) (lf 5570617411)) (node (lf 15638241507) (lf 7674476113383164837896) (lf 15638241507) (lf 15638241507)) (node (lf 3547567) (lf 999895885306118180) (lf 3547567) (lf 3547567))) (node (node (lf 12953329823) (lf 8412580083304722071596) (lf 12953329823) (lf 12953329823)) (node (lf 1495254455082893324) (lf 8634103167064992415834) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 7449927759) (lf 7674737322161552801800) (lf 7449927759) (lf 7449927759)) (node (lf 3252619) (lf 999917876880851032) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9731907717) (lf 15704342535) (lf 9731907717) (lf 9731907717)) (node (lf 11879686285) (lf 1035953265466703924) (lf 11879686285) (lf 11879686285)) (node (lf 16577667271) (lf 1130491477735243802) (lf 16577667271) (lf 16577667271)) (node (lf 2056411) (lf 7305658332095684329492) (lf 2056411) (lf 2056411))) (node (node (lf 14161191059) (lf 9150449837458353291292) (lf 14161191059) (lf 14161191059)) (node (lf 1414197357364863026) (lf 1035933474257109050) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 1008928926708908190) (lf 138004682637422) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244315) (lf 7969741122048971030554) (lf 3244315) (lf 3244315))) (node (node (lf 1279038238836817932) (lf 954868679756480552) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15369674885) (lf 1117004865827602504) (lf 15369674885) (lf 15369674885)) (node (lf 135805324288199) (lf 101164196741128) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178833) (lf 127555161341990) (lf 3178833) (lf 3178833))) (node (node (lf 12013838499) (lf 8634031084182186917932) (lf 12013838499) (lf 12013838499)) (node (lf 5436465223) (lf 136354877866086) (lf 5436465223) (lf 5436465223)) (node (lf 24696946768) (lf 7674512144379207122956) (lf 24696946768) (lf 24696946768)) (node (lf 3539325) (lf 1044953874094030918) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548883) (lf 94561490010123) (lf 548883) (lf 548883)) (node (lf 94569074278532) (lf 1053942375476805684) (lf 94569074278532) (lf 94569074278532)) (node (lf 1712209) (lf 1130514566271811592) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 7674584201973245181964) (lf 2023603) (lf 2023603))) (node (node (lf 918820095555379332) (lf 774704902646890524) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1433767) (lf 8265006136212335362102) (lf 1433767) (lf 1433767)) (node (lf 2040025) (lf 1103490771094913056) (lf 2040025) (lf 2040025)) (node (lf 141303889002688) (lf 8191327227616722354196) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10256632915856606773254) (lf 8634058096983858167836) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864796144030826654) (lf 1117009263874179130) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709890896033) (lf 1130534361105285182) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391789) (lf 891809493980594208) (lf 3391789) (lf 3391789))) (node (node (lf 2214846487) (lf 14630469672) (lf 2214846487) (lf 2214846487)) (node (lf 1477229061658451976) (lf 123158993305676) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 61030211084363) (lf 8781370829800298774536) (lf 61030211084363) (lf 61030211084363)) (node (lf 3244383) (lf 891817191635730494) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1409359877) (lf 12214255627) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 1026926274868150324) (lf 127005875298467) (lf 127005875298467)) (node (lf 1728595) (lf 1130512367516958732) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 7453376395475658784780) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 1116978477548339228) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 8412670160794827784246) (lf 3959857203) (lf 3959857203)) (node (lf 120410684874907) (lf 1130534359360454692) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 936839987327189014) (lf 3211529) (lf 3211529))) (node (node (lf 118757994430600) (lf 864785690750451752) (lf 118757994430600) (lf 118757994430600)) (node (lf 106115288670369) (lf 918839882200711232) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772459235) (lf 134705745477726) (lf 15772459235) (lf 15772459235)) (node (lf 3473723) (lf 1044943975939096608) (lf 3473723) (lf 3473723))) (node (node (lf 1318945) (lf 819749695013699628) (lf 1318945) (lf 1318945)) (node (lf 129207314768067) (lf 9150593983432754987092) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315693613) (lf 127555161096200) (lf 7315693613) (lf 7315693613)) (node (lf 3391851) (lf 127556101013566) (lf 3391851) (lf 3391851)))) (node (node (node (lf 73735) (lf 1117009264881107028) (lf 73735) (lf 73735)) (node (lf 128654538801314) (lf 13690830900) (lf 128654538801314) (lf 128654538801314)) (node (lf 1531287650685304852) (lf 137999715434518) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 141303956299961) (lf 7674539170375017906196) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10805715081) (lf 981870486714007580) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091751) (lf 8634103147273783115830) (lf 105015777091751) (lf 105015777091751)) (node (lf 8265136760400524181660) (lf 12349472891) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326223) (lf 972891874627551254) (lf 3326223) (lf 3326223))) (node (node (lf 981871590655615122) (lf 1008906378532012072) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1859779) (lf 119859653066816) (lf 1859779) (lf 1859779)) (node (lf 15906676901) (lf 6124985639985762959368) (lf 15906676901) (lf 15906676901)) (node (lf 3260743) (lf 936849888569327652) (lf 3260743) (lf 3260743))) (node (node (lf 15100813469) (lf 954857684640268332) (lf 15100813469) (lf 15100813469)) (node (lf 14832738507) (lf 128657491050586) (lf 14832738507) (lf 14832738507)) (node (lf 131407411994831) (lf 7674755336560062316552) (lf 131407411994831) (lf 131407411994831)) (node (lf 3449251) (lf 1044943977952362558) (lf 3449251) (lf 3449251)))) (node (node (node (lf 614411) (lf 16643981323) (lf 614411) (lf 614411)) (node (lf 12684992653) (lf 15435874356) (lf 12684992653) (lf 12684992653)) (node (lf 122060287918278) (lf 138001058578458) (lf 122060287918278) (lf 122060287918278)) (node (lf 2056429) (lf 127555161194516) (lf 2056429) (lf 2056429))) (node (node (lf 1220629) (lf 1008892084880998428) (lf 1220629) (lf 1220629)) (node (lf 12953559197) (lf 116553870278714) (lf 12953559197) (lf 12953559197)) (node (lf 53332689952801) (lf 138001998348358) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490077) (lf 855785094605422618) (lf 3490077) (lf 3490077))) (node (node (lf 103914654638235) (lf 1053947873035026472) (lf 103914654638235) (lf 103914654638235)) (node (lf 125358554235012) (lf 14630469704) (lf 125358554235012) (lf 125358554235012)) (node (lf 131407143297191) (lf 127552475807752) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375445) (lf 936849888703545382) (lf 3375445) (lf 3375445))) (node (node (lf 15235080355) (lf 119858310889516) (lf 15235080355) (lf 15235080355)) (node (lf 6375989323) (lf 137999850315814) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 6051225687487578062860) (lf 974899) (lf 974899)) (node (lf 123154362793995) (lf 1071984268622544976) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 1204357) (lf 1053936877918584843) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 112155286782004) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6510223433) (lf 134705744773128) (lf 6510223433) (lf 6510223433)) (node (lf 1859795) (lf 891809492638416908) (lf 1859795) (lf 1859795))) (node (node (lf 253969) (lf 9150359765465805717532) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 954863182198407222) (lf 16040452263) (lf 16040452263)) (node (lf 16711950553) (lf 134705744969760) (lf 16711950553) (lf 16711950553)) (node (lf 3227907) (lf 101165404733462) (lf 3227907) (lf 3227907))) (node (node (lf 10256632915856606773254) (lf 8486511165991677591580) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 175926223028256) (lf 1117012562409111610) (lf 175926223028256) (lf 175926223028256)) (node (lf 9445746397716005191888) (lf 134705745281094) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3375413) (lf 1071953479075741728) (lf 3375413) (lf 3375413))) (node (node (lf 4228112411) (lf 15301640232) (lf 4228112411) (lf 4228112411)) (node (lf 58829979623499) (lf 8634112166567665778764) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943819) (lf 792724803009429512) (lf 16040943819) (lf 16040943819)) (node (lf 3408225) (lf 972886382975057990) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483200005) (lf 116553870163979) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981061849222) (lf 112155286896692) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1745107) (lf 1130525561656688652) (lf 1745107) (lf 1745107)) (node (lf 16712130791) (lf 1044949472155140108) (lf 16712130791) (lf 16712130791))) (node (node (lf 927837191354318982) (lf 7527091322972686172188) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12282388627) (lf 116560447045686) (lf 12282388627) (lf 12282388627)) (node (lf 9224362949183415074970) (lf 101166210834470) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326217) (lf 15570698262) (lf 3326217) (lf 3326217))) (node (node (lf 972878685320413320) (lf 11543085096) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 7121298999747529801888) (lf 8265060184905422045248) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504007363) (lf 630578716099051528) (lf 15504007363) (lf 15504007363)) (node (lf 3309887) (lf 792724804888477732) (lf 3309887) (lf 3309887))) (node (node (lf 53330676293661) (lf 8412535047308448284716) (lf 53330676293661) (lf 53330676293661)) (node (lf 1053962173398221003) (lf 126458065109076) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15906726061) (lf 936849886690279432) (lf 15906726061) (lf 15906726061)) (node (lf 3285391) (lf 127556637884486) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122439) (lf 14630838362) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 14227767348) (lf 1417261) (lf 1417261)) (node (lf 14832836821) (lf 138001460477974) (lf 14832836821) (lf 14832836821)) (node (lf 9445854497302812360920) (lf 828750302298767380) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14027071633) (lf 1116978477548388380) (lf 14027071633) (lf 14027071633)) (node (lf 1107989974287311026) (lf 126456051843126) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1576312652513787934) (lf 138002266718282) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3293461) (lf 6125039693076896153626) (lf 3293461) (lf 3293461))) (node (node (lf 1286173) (lf 112155286781992) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 123158187999296) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 7305577260705321746440) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162443) (lf 7674737337554715590692) (lf 3162443) (lf 3162443))) (node (node (lf 15100813457) (lf 7822338316140471222316) (lf 15100813457) (lf 15100813457)) (node (lf 15906513101) (lf 126458870415456) (lf 15906513101) (lf 15906513101)) (node (lf 131407344681134) (lf 8191327221019652587528) (lf 131407344681134) (lf 131407344681134)) (node (lf 3187075) (lf 8781587032269226901566) (lf 3187075) (lf 3187075)))) (node (node (node (lf 81000833945388945089052676) (lf 85765799608348) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 100060390441014) (lf 103915728511117) (lf 103915728511117)) (node (lf 135254830104774) (lf 1130514567479771162) (lf 135254830104774) (lf 135254830104774)) (node (lf 2105565) (lf 936849887495585812) (lf 2105565) (lf 2105565))) (node (node (lf 46732801187861) (lf 8043699236229295472668) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356244535) (lf 589882) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457250336) (lf 118759604838488) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244321) (lf 999900282681540634) (lf 3244321) (lf 3244321))) (node (node (lf 88521223348365) (lf 954875276826345512) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027628456416746422278) (lf 15301640264) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 8781695141208057757862) (lf 7010456377123196321800) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490133) (lf 1071957877524906022) (lf 3490133) (lf 3490133))) (node (node (lf 29139809902627) (lf 9150611975841031946284) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449862223) (lf 134699301388296) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 7305604284502109274124) (lf 811091) (lf 811091)) (lf 85770967253020))))) (node (node (node (node (node (lf 155653) (lf 10469212171) (lf 155653) (lf 155653)) (node (lf 29139809902597) (lf 864791188308672564) (lf 29139809902597) (lf 29139809902597)) (node (lf 13893198023) (lf 1130494775062216712) (lf 13893198023) (lf 13893198023)) (node (lf 2056437) (lf 6125039685380314759180) (lf 2056437) (lf 2056437))) (node (node (lf 112710479126669) (lf 981870486713860124) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 1026920777309962294) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769417) (lf 1130534358689366042) (lf 66526963769417) (lf 66526963769417)) (node (lf 1941725) (lf 7453376399873705295892) (lf 1941725) (lf 1941725))) (node (node (lf 14295408787) (lf 8412670146501176623132) (lf 14295408787) (lf 14295408787)) (node (lf 96111964126363120197550110) (lf 1053954470104891450) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025179345) (lf 1130514569895690302) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309861) (lf 7305649331493499338784) (lf 3309861) (lf 3309861))) (node (node (lf 8117288054694580748428) (lf 1008922871206674472) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15503843527) (lf 8634031101774372962380) (lf 15503843527) (lf 15503843527)) (node (lf 136355080093924) (lf 792721504474497032) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359067) (lf 1044949473899970598) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597575) (lf 125351036878859) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 136347495383092) (lf 56628540153895) (lf 56628540153895)) (node (lf 123709085556881) (lf 1130488178260787212) (lf 123709085556881) (lf 123709085556881)) (node (lf 991349) (lf 1071953477733564428) (lf 991349) (lf 991349))) (node (node (lf 81605370723245044590002182) (lf 85766739230748) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995961004) (lf 7822338321638029361206) (lf 105564995961004) (lf 105564995961004)) (node (lf 12765696389844703002650) (lf 138001058660388) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3350935) (lf 127553683800086) (lf 3350935) (lf 3350935))) (node (node (lf 14563844233) (lf 9150611967044938924060) (lf 14563844233) (lf 14563844233)) (node (lf 106115691389089) (lf 1053967664244621370) (lf 106115691389089) (lf 106115691389089)) (node (lf 9445746396616225063072) (lf 1130534361910591562) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3522869) (lf 972878685319921696) (lf 3522869) (lf 3522869))) (node (node (lf 10805829787) (lf 94562832252972) (lf 10805829787) (lf 10805829787)) (node (lf 120410416455883) (lf 8265123246295321624660) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742821) (lf 1044926382142177288) (lf 7315742821) (lf 7315742821)) (node (lf 3424613) (lf 127557308907600) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000375941) (lf 12885426187) (lf 10000375941) (lf 10000375941)) (node (lf 162730472685576) (lf 136347495497780) (lf 162730472685576) (lf 162730472685576)) (node (lf 1728707) (lf 1130491477332590612) (lf 1728707) (lf 1728707)) (node (lf 2023607) (lf 936830091722407956) (lf 2023607) (lf 2023607))) (node (node (lf 2214731785) (lf 8633895967397272535068) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 9150566945342316298294) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 1130514568285077542) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 122058139484182) (lf 3293453) (lf 3293453))) (node (node (lf 50031738740763) (lf 119852807651368) (lf 50031738740763) (lf 50031738740763)) (node (lf 9445602263833815416992) (lf 8412670166292385923136) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1603345246266892386) (lf 828739306377019400) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3473729) (lf 909823892758544420) (lf 3473729) (lf 3473729))) (node (node (lf 10805829789) (lf 1116987273641410604) (lf 10805829789) (lf 10805829789)) (node (lf 59928551710733) (lf 8634085152666482901082) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960551) (lf 7969849198544423469064) (lf 7449960551) (lf 7449960551)) (node (lf 3539313) (lf 999913478834339920) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9740061023700435124228) (lf 15301640203) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1351139264859242508) (lf 1035951066443415604) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 14564352199) (lf 138003608223766) (lf 14564352199) (lf 14564352199)) (node (lf 1007707) (lf 7305649324896429572116) (lf 1007707) (lf 1007707))) (node (node (lf 1812127763) (lf 8265006121918684200988) (lf 1812127763) (lf 1812127763)) (node (lf 16711622839) (lf 981890277923356730) (lf 16711622839) (lf 16711622839)) (node (lf 15101321375) (lf 138003608895582) (lf 15101321375) (lf 15101321375)) (node (lf 3293463) (lf 792723704705744922) (lf 3293463) (lf 3293463))) (node (node (lf 10477894764999764770828) (lf 128649974464552) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15369674957) (lf 126456722931776) (lf 15369674957) (lf 15369674957)) (node (lf 135805726957799) (lf 693629111150755848) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457357) (lf 891809494383247398) (lf 3457357) (lf 3457357))) (node (node (lf 3422855203) (lf 9150503889449974857772) (lf 3422855203) (lf 3422855203)) (node (lf 8707854109071898132620) (lf 128658162139236) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 24696963180) (lf 828743704692031500) (lf 24696963180) (lf 24696963180)) (node (lf 3441021) (lf 8191291226307494019142) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 286731) (lf 123154362794024) (lf 286731) (lf 286731)) (node (lf 88255274378863047984037892) (lf 1008906378532012084) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040714439) (lf 1130507969201946632) (lf 16040714439) (lf 16040714439)) (node (lf 2056439) (lf 7453205258689818394636) (lf 2056439) (lf 2056439))) (node (node (lf 112711552835717) (lf 10469310492) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 864791188845625398) (lf 11879702695) (lf 11879702695)) (node (lf 1777877) (lf 138001058627616) (lf 1777877) (lf 1777877)) (node (lf 17249018081) (lf 1044943975133790228) (lf 17249018081) (lf 17249018081))) (node (node (lf 14295408773) (lf 8265123215508996046876) (lf 14295408773) (lf 14295408773)) (node (lf 105565935550638) (lf 1008922871206674490) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025113761) (lf 1130522266477199422) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309863) (lf 7305658338692754096160) (lf 3309863) (lf 3309863))) (node (node (lf 8117414157133615890572) (lf 1008926169741606952) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 48933166964745) (lf 119860458373196) (lf 48933166964745) (lf 48933166964745)) (node (lf 16644907238) (lf 7674566185375712411656) (lf 16644907238) (lf 16644907238)) (node (lf 3490139) (lf 114361558761552) (lf 3490139) (lf 3490139)))) (node (node (node (lf 873787397950718084) (lf 918834388602028086) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811084653856798556166) (lf 954868679756480564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1008921229322190992) (lf 138000521592844) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2040053) (lf 972878683977744396) (lf 2040053) (lf 2040053))) (node (node (lf 1695889) (lf 1008892084880834588) (lf 1695889) (lf 1695889)) (node (lf 105564995944592) (lf 112162400469046) (lf 105564995944592) (lf 105564995944592)) (node (lf 122610379350171) (lf 1130517866685792292) (lf 122610379350171) (lf 122610379350171)) (node (lf 3547567) (lf 96768029392918) (lf 3547567) (lf 3547567))) (node (node (lf 14564139169) (lf 128653330300956) (lf 14564139169) (lf 14564139169)) (node (lf 106115557171377) (lf 15435874362) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181492323) (lf 134705745363024) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 7969849211738563002400) (lf 3359035) (lf 3359035))) (node (node (lf 14966579355) (lf 1116987273641361452) (lf 14966579355) (lf 14966579355)) (node (lf 129207314784459) (lf 8412724220483030745172) (lf 129207314784459) (lf 129207314784459)) (node (lf 893005) (lf 909823890879496200) (lf 893005) (lf 893005)) (node (lf 3408231) (lf 891817192172601406) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1220741) (lf 13690830859) (lf 1220741) (lf 1220741)) (node (lf 15772000419) (lf 1008918473160097844) (lf 15772000419) (lf 15772000419)) (node (lf 1744981) (lf 1103490770289606676) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583256) (lf 828747003763834900) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10805715085) (lf 85766739279900) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 8634085132875273601078) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832804045) (lf 134705745018918) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 972886377069330454) (lf 3244303) (lf 3244303))) (node (node (lf 120407194837147) (lf 100060390408232) (lf 120407194837147) (lf 120407194837147)) (node (lf 1630403) (lf 8265123235300205346880) (lf 1630403) (lf 1630403)) (node (lf 15369789605) (lf 666607513118081032) (lf 15369789605) (lf 15369789605)) (node (lf 3162439) (lf 127555161325604) (lf 3162439) (lf 3162439))) (node (node (lf 15100813471) (lf 8633941012189639344172) (lf 15100813471) (lf 15100813471)) (node (lf 1495254455284244492) (lf 125358956118106) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 7449927727) (lf 7969885227341442498568) (lf 7449927727) (lf 7449927727)) (node (lf 3375481) (lf 127557845844056) (lf 3375481) (lf 3375481)))) (node (node (node (lf 79174032212100) (lf 15704580202) (lf 79174032212100) (lf 79174032212100)) (node (lf 15906250925) (lf 1053967664244621364) (lf 15906250925) (lf 15906250925)) (node (lf 14967005383) (lf 1130493676758532122) (lf 14967005383) (lf 14967005383)) (node (lf 1007725) (lf 7674593213570546450452) (lf 1007725) (lf 1007725))) (node (node (lf 12013756563) (lf 105563585773596) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 1053947873035026490) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843297) (lf 134702926594110) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 891809493577941018) (lf 3375389) (lf 3375389))) (node (node (lf 1279039888305586188) (lf 981890277923356712) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125358554316994) (lf 13690830920) (lf 125358554316994) (lf 125358554316994)) (node (lf 128108608413863) (lf 891787497707847688) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211601) (lf 855785095410728998) (lf 3211601) (lf 3211601))) (node (node (lf 15235063971) (lf 9150539918246993887276) (lf 15235063971) (lf 15235063971)) (node (lf 6376005711) (lf 136355146301546) (lf 6376005711) (lf 6376005711)) (node (lf 1007735) (lf 7969660049559096819724) (lf 1007735) (lf 1007735)) (node (lf 3383707) (lf 8191291228506517274698) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 819749699241558060) (lf 548899) (lf 548899)) (node (lf 125355869642914) (lf 12214255668) (lf 125355869642914) (lf 125355869642914)) (node (lf 53331750395977) (lf 1130517864806744072) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056419) (lf 828753600296828940) (lf 2056419) (lf 2056419))) (node (node (lf 918828891648401540) (lf 7527046286976412385308) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1564847) (lf 8486367065097252634678) (lf 1564847) (lf 1564847)) (node (lf 136904298930389) (lf 1130514567882424352) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162371) (lf 1044953870738587668) (lf 3162371) (lf 3162371))) (node (node (lf 1252017190627065862) (lf 9150566931048665137180) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 105015575691422) (lf 14227767354) (lf 105015575691422) (lf 105015575691422)) (node (lf 141302345441489) (lf 1130514570432561222) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440941) (lf 936845490254381088) (lf 3440941) (lf 3440941))) (node (node (lf 4228128799) (lf 15033172008) (lf 4228128799) (lf 4228128799)) (node (lf 1663051) (lf 8634103159368411021388) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609034) (lf 792723703497785352) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3277151) (lf 972881984928546878) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483101701) (lf 105562176487482) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 1035933474257109044) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107603027) (lf 1130514566540247052) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 1044943974596919308) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433759) (lf 10469408796) (lf 1433759) (lf 1433759)) (node (lf 3557187603) (lf 8486457137089800208438) (lf 3557187603) (lf 3557187603)) (node (lf 9224371956933029675210) (lf 138000521805862) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227913) (lf 108863462883350) (lf 3227913) (lf 3227913))) (node (node (lf 118759605141652) (lf 954857684640038952) (lf 118759605141652) (lf 118759605141652)) (node (lf 141300197695665) (lf 1026926274868215872) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789635) (lf 1130534363252768862) (lf 15369789635) (lf 15369789635)) (node (lf 3506491) (lf 7674755349754201849888) (lf 3506491) (lf 3506491))) (node (node (lf 53328528793629) (lf 7527091331768779194412) (lf 53328528793629) (lf 53328528793629)) (node (lf 8634058124478226456770) (lf 123159530176596) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7315497005) (lf 855785093397463048) (lf 7315497005) (lf 7315497005)) (node (lf 3441003) (lf 936857586492899398) (lf 3441003) (lf 3441003)))) (node (node (node (lf 188423) (lf 14227767303) (lf 188423) (lf 188423)) (node (lf 15704899756) (lf 1008922871206674484) (lf 15704899756) (lf 15704899756)) (node (lf 1531287650886656020) (lf 137999849668630) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 136905775456441) (lf 7969687075554907602964) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11879456905) (lf 1008892084880883740) (lf 11879456905) (lf 11879456905)) (node (lf 135802505339063) (lf 9150611981338590085174) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826911) (lf 16845832368) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 127557308121110) (lf 3178773) (lf 3178773))) (node (node (lf 119857371906203) (lf 12214255656) (lf 119857371906203) (lf 119857371906203)) (node (lf 13624729795) (lf 8412724209487914467392) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 792714907404632072) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293511) (lf 972878685588357156) (lf 3293511) (lf 3293511))) (node (node (lf 123705863938193) (lf 981879282807144492) (lf 123705863938193) (lf 123705863938193)) (node (lf 15906480331) (lf 136354072559706) (lf 15906480331) (lf 15906480331)) (node (lf 131407411994799) (lf 7969930263337716285448) (lf 131407411994799) (lf 131407411994799)) (node (lf 3473785) (lf 7969903271426765963326) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1155085) (lf 774704900767809564) (lf 1155085) (lf 1155085)) (node (lf 15906218125) (lf 15704342580) (lf 15906218125) (lf 15906218125)) (node (lf 135254830153938) (lf 1130507970409906202) (lf 135254830153938) (lf 135254830153938)) (node (lf 2056413) (lf 1071953478270435348) (lf 2056413) (lf 2056413))) (node (node (lf 29139004465171) (lf 1035913683047874588) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992669) (lf 119852807815226) (lf 12684992669) (lf 12684992669)) (node (lf 53332287299617) (lf 138002266783818) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522845) (lf 891813891624452122) (lf 3522845) (lf 3522845))) (node (node (lf 86322065875085) (lf 12885426216) (lf 86322065875085) (lf 86322065875085)) (node (lf 125358554316932) (lf 1053965465221333064) (lf 125358554316932) (lf 125358554316932)) (node (lf 135805189808295) (lf 5903651732698609958920) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391829) (lf 972878685722574886) (lf 3391829) (lf 3391829))) (node (node (lf 1466531) (lf 9150593961442522431532) (lf 1466531) (lf 1466531)) (node (lf 7449731147) (lf 16443572347) (lf 7449731147) (lf 7449731147)) (node (lf 1007715) (lf 6125012663782550487052) (lf 1007715) (lf 1007715)) (lf 85765396856843)))) (node (node (node (node (lf 1335429) (lf 11543085067) (lf 1335429) (lf 1335429)) (node (lf 125355869642884) (lf 116553870164020) (lf 125355869642884) (lf 125355869642884)) (node (lf 53331750363153) (lf 138004279656456) (lf 53331750363153) (lf 53331750363153)) (node (lf 1859763) (lf 909823891147931660) (lf 1859763) (lf 1859763))) (node (node (lf 385041) (lf 94568469331996) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 981884780365283382) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 1130534359092019232) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 855768595756695574) (lf 3252619) (lf 3252619))) (node (node (lf 10805747849) (lf 8634085118581622439964) (lf 10805747849) (lf 10805747849)) (node (lf 21475368992) (lf 14630469690) (lf 21475368992) (lf 21475368992)) (node (lf 8302034753247350751392) (lf 1130534361642156102) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3391797) (lf 855785095008075808) (lf 3391797) (lf 3391797))) (node (node (lf 6375596059) (lf 15704342568) (lf 6375596059) (lf 6375596059)) (node (lf 58829979639883) (lf 126457528238156) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772442827) (lf 828753600028393480) (lf 15772442827) (lf 15772442827)) (node (lf 3440993) (lf 999907980739330118) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9463472261) (lf 125351036928011) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652230) (lf 116553870278708) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698586323) (lf 134705744805900) (lf 14698586323) (lf 14698586323)) (node (lf 2040055) (lf 1044953870201716748) (lf 2040055) (lf 2040055))) (node (node (lf 1187857) (lf 7822239228152575868956) (lf 1187857) (lf 1187857)) (node (lf 100067571941522) (lf 8265123229802647207990) (lf 100067571941522) (lf 100067571941522)) (node (lf 9224371956382669815962) (lf 138001058676774) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178765) (lf 130853695766550) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 100059182432296) (lf 1269787) (lf 1269787)) (node (lf 9445602264933595545776) (lf 8633995066380284166208) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007331) (lf 5682227753418909384712) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 828753601907441700) (lf 3350935) (lf 3350935))) (node (node (lf 10625612834976808796176) (lf 100067101294636) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1053962173263995074) (lf 128657088397396) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 15906676941) (lf 972878683709308936) (lf 15906676941) (lf 15906676941)) (node (lf 3375473) (lf 936859785516154954) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1368199) (lf 14630469643) (lf 1368199) (lf 1368199)) (node (lf 59926403915789) (lf 1008926169741606964) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564368533) (lf 134703462531094) (lf 14564368533) (lf 14564368533)) (node (lf 9445854497302812229816) (lf 7010483405318030360596) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14027202705) (lf 10469457948) (lf 14027202705) (lf 14027202705)) (node (lf 1107986675685277862) (lf 128655075131446) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1576312102422429726) (lf 114361021456464) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3162391) (lf 828750302701420570) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236565) (lf 116553870164008) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 8634103152771341254720) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219110) (lf 7453151213295266594824) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195211) (lf 1044943976207532068) (lf 3195211) (lf 3195211))) (node (node (lf 15101075617) (lf 8265060173910305767468) (lf 15101075617) (lf 15101075617)) (node (lf 14027432077) (lf 128657893703776) (lf 14027432077) (lf 14027432077)) (node (lf 131407076245678) (lf 1044953869933281288) (lf 131407076245678) (lf 131407076245678)) (node (lf 3219847) (lf 8191327250706466537534) (lf 3219847) (lf 3219847)))) (node (node (node (lf 81000834017446539126980612) (lf 864776894657396764) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 918834384642457654) (lf 130304007577741) (lf 130304007577741)) (node (lf 1777753) (lf 1130517866014703642) (lf 1777753) (lf 1777753)) (node (lf 2105533) (lf 972878684514615316) (lf 2105533) (lf 2105533))) (node (node (lf 46732801122309) (lf 8412634117704157593628) (lf 46732801122309) (lf 46732801122309)) (node (lf 35738356244527) (lf 954875276826345530) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401054597152) (lf 16443572408) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277089) (lf 7969849208440028119066) (lf 3277089) (lf 3277089))) (node (node (lf 103914654638221) (lf 1008918473160097832) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217785703672605851654) (lf 15435874376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 7305604282303086018568) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539285) (lf 7674737338654227218470) (lf 3539285) (lf 3539285))) (node (node (lf 29140078338083) (lf 125355869110316) (lf 29140078338083) (lf 29140078338083)) (node (lf 14027448523) (lf 137997836271624) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 7453178237092054122508) (lf 811059) (lf 811059)) (lf 954848891969896476))))) (node (node (node (node (node (lf 286725) (lf 94560953106443) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 100060390408244) (lf 55528894308389) (lf 55528894308389)) (node (lf 14966972619) (lf 138000521560072) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 828750301761896460) (lf 2007267) (lf 2007267))) (node (node (lf 112711552868493) (lf 1008892084880736284) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 1053942375476838454) (lf 7449468967) (lf 7449468967)) (node (lf 1549291054346960968) (lf 1130493677161185312) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1941693) (lf 7674737328758622568468) (lf 1941693) (lf 1941693))) (node (node (lf 117108525670547) (lf 8486457122796149047324) (lf 117108525670547) (lf 117108525670547)) (node (lf 11732417495893667069982) (lf 1117004865827602490) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 141302345490649) (lf 936853183950094398) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162407) (lf 7674584212968361459744) (lf 3162407) (lf 3162407))) (node (node (lf 8117414157133615939732) (lf 1026937269984591912) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1035941177349128326) (lf 9150539935839179931724) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355080093924) (lf 828750301493461000) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391835) (lf 1044953871946547238) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335443) (lf 136348502523956) (lf 1335443) (lf 1335443)) (node (lf 30239724199971) (lf 475188) (lf 30239724199971) (lf 30239724199971)) (node (lf 123159329751244) (lf 1130491476795719692) (lf 123159329751244) (lf 123159329751244)) (node (lf 958565) (lf 855785093665898508) (lf 958565) (lf 958565))) (node (node (lf 1187975) (lf 918820090991247388) (lf 1187975) (lf 1187975)) (node (lf 97318457409680) (lf 8265060179407863906358) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765696389844702937114) (lf 1130507971080994852) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3449251) (lf 891800691847462934) (lf 3449251) (lf 3449251))) (node (node (lf 14564139157) (lf 125354795368476) (lf 14564139157) (lf 14564139157)) (node (lf 141300197744825) (lf 1117018059967332410) (lf 141300197744825) (lf 141300197744825)) (node (lf 1859683) (lf 1103500669920936016) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 999900283084193824) (lf 3359031) (lf 3359031))) (node (node (lf 12819112095) (lf 918828887084269612) (lf 12819112095) (lf 12819112095)) (node (lf 129206509478091) (lf 8412697198885266473044) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742797) (lf 101166882029576) (lf 7315742797) (lf 7315742797)) (node (lf 3457381) (lf 999917876343980120) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074117765) (lf 1105992) (lf 11074117765) (lf 11074117765)) (node (lf 162730472669192) (lf 589876) (lf 162730472669192) (lf 162730472669192)) (node (lf 1728659) (lf 1130494775867523092) (lf 1728659) (lf 1728659)) (node (lf 2039929) (lf 972858889278242836) (lf 2039929) (lf 2039929))) (node (node (lf 5435957257) (lf 9150404801462079504412) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 119858981978166) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305045) (lf 1130517866820010022) (lf 15101305045) (lf 15101305045)) (node (lf 3326221) (lf 15570763798) (lf 3326221) (lf 3326221))) (node (node (lf 85231410240267290920763402) (lf 123151745187880) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 8634031095177303195712) (lf 1597507) (lf 1597507)) (node (lf 13134604257418382426148) (lf 7305541231908302716936) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3506497) (lf 936845490522816548) (lf 3506497) (lf 3506497))) (node (node (lf 106113677910173) (lf 11543199788) (lf 106113677910173) (lf 106113677910173)) (node (lf 1495254455284244554) (lf 9150593986731289870426) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 7449960527) (lf 1044939576281907208) (lf 7449960527) (lf 7449960527)) (node (lf 3359091) (lf 127557308973136) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9740205138888510980100) (lf 1117019160485757030) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879686309) (lf 1117015860944044084) (lf 11879686309) (lf 11879686309)) (node (lf 14967054535) (lf 16443572246) (lf 14967054535) (lf 14967054535)) (node (lf 1007675) (lf 7674584206371291693076) (lf 1007675) (lf 1007675))) (node (node (lf 10403094675) (lf 8412580074508629049372) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 1008911876090232890) (lf 16711688377) (lf 16711688377)) (node (lf 14967070927) (lf 16443572400) (lf 14967070927) (lf 14967070927)) (node (lf 3326231) (lf 7969732114849716273178) (lf 3326231) (lf 3326231))) (node (node (lf 1279039888305635348) (lf 136347495383080) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14295867525) (lf 128655746220096) (lf 14295867525) (lf 14295867525)) (node (lf 131407277777095) (lf 720650709317632008) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490125) (lf 936845490657034278) (lf 3490125) (lf 3490125))) (node (node (lf 11208532131) (lf 112161729380396) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 136354743648356) (lf 1695823) (lf 1695823)) (node (lf 202317522370640) (lf 7010429357724455305228) (lf 202317522370640) (lf 202317522370640)) (node (lf 3473789) (lf 1044949476047454278) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548875) (lf 136348502523944) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 1026920777309929524) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040845519) (lf 1103490769484300296) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 7674566187574735667212) (lf 2023651) (lf 2023651))) (node (node (lf 112711552966797) (lf 774704901304713244) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 7527136373262611120182) (lf 12819243183) (lf 12819243183)) (node (lf 16711950553) (lf 855771898385514528) (lf 16711950553) (lf 16711950553)) (node (lf 17249018049) (lf 7969930269934786052116) (lf 17249018049) (lf 17249018049))) (node (node (lf 117108525670533) (lf 8412697168098940895260) (lf 117108525670533) (lf 117108525670533)) (node (lf 105565935550622) (lf 1026937269984591930) (lf 105565935550622) (lf 105565935550622)) (node (lf 141302345490593) (lf 1130525565012131902) (lf 141302345490593) (lf 141302345490593)) (node (lf 3457321) (lf 7674593220167616217120) (lf 3457321) (lf 3457321))) (node (node (lf 1302559) (lf 1035947767908483112) (lf 1302559) (lf 1302559)) (node (lf 48933703852041) (lf 8634085144969901506636) (lf 48933703852041) (lf 48933703852041)) (node (lf 16644907236) (lf 7969714090555602108424) (lf 16644907236) (lf 16644907236)) (node (lf 3539291) (lf 118759605272664) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1089541) (lf 1008906381149601846) (lf 1089541) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 981890277923356724) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 123159329751184) (lf 138001058463756) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007269) (lf 999900281742016524) (lf 2007269) (lf 2007269))) (node (node (lf 1302663) (lf 1026906483658752028) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 8043735279319965663286) (lf 1466419) (lf 1466419)) (node (lf 122610245066955) (lf 1130525563267301412) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 936838887815544854) (lf 3383707) (lf 3383707))) (node (node (lf 14564139145) (lf 136349911810076) (lf 14564139145) (lf 14564139145)) (node (lf 106115557171361) (lf 15704342586) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913024067) (lf 1130534362313244752) (lf 6913024067) (lf 6913024067)) (node (lf 3391803) (lf 8191210140623480274976) (lf 3391803) (lf 3391803))) (node (node (lf 14966841503) (lf 11543150636) (lf 14966841503) (lf 14966841503)) (node (lf 129206509461699) (lf 8486511196778003169364) (lf 129206509461699) (lf 129206509461699)) (node (lf 892973) (lf 936845488643768328) (lf 892973) (lf 892973)) (node (lf 3457383) (lf 936853188446388286) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1351813) (lf 981901276059746388) (lf 1351813) (lf 1351813)) (node (lf 15772016803) (lf 1026932871938015284) (lf 15772016803) (lf 15772016803)) (node (lf 1531287650886656082) (lf 137999044263958) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 206716307144792) (lf 7010456383720266088468) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 11879456909) (lf 918820090991296540) (lf 11879456909) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 9150593966940080570422) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832803997) (lf 127554489901094) (lf 14832803997) (lf 14832803997)) (node (lf 3260687) (lf 127556636950550) (lf 3260687) (lf 3260687))) (node (node (lf 120407060603027) (lf 918834384642424872) (lf 120407060603027) (lf 120407060603027)) (node (lf 1663171) (lf 8412697187890150195264) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 5682263782215928414216) (lf 15906709733) (lf 15906709733)) (node (lf 3211591) (lf 855785095276511268) (lf 3211591) (lf 3211591))) (node (node (lf 10805813393) (lf 105564659515436) (lf 10805813393) (lf 10805813393)) (node (lf 14027432139) (lf 9150621008329054142554) (lf 14027432139) (lf 14027432139)) (node (lf 61030076833839) (lf 8191246156226359771144) (lf 61030076833839) (lf 61030076833839)) (node (lf 3408249) (lf 7674737351848366751806) (lf 3408249) (lf 3408249)))) (node (node (node (lf 106507) (lf 15704342539) (lf 106507) (lf 106507)) (node (lf 12684992677) (lf 1117018059967332404) (lf 12684992677) (lf 12684992677)) (node (lf 16577716423) (lf 1130494776270176282) (lf 16577716423) (lf 16577716423)) (node (lf 208915397509228) (lf 891809493175287828) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 14161240211) (lf 918820090991411228) (lf 14161240211) (lf 14161240211)) (node (lf 1414197357163462682) (lf 1116998268757737530) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 53332690018385) (lf 104465953677374) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391773) (lf 972874286870757402) (lf 3391773) (lf 3391773))) (node (node (lf 88521223397525) (lf 1008911876090232872) (lf 88521223397525) (lf 88521223397525)) (node (lf 116561924341892) (lf 1053958868151468104) (lf 116561924341892) (lf 116561924341892)) (node (lf 127008828350631) (lf 936823494652641288) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244369) (lf 891813892429758502) (lf 3244369) (lf 3244369))) (node (node (lf 1368227) (lf 116559775957036) (lf 1368227) (lf 1368227)) (node (lf 7449747535) (lf 137999045009434) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 909804095509020684) (lf 974947) (lf 974947)) (node (lf 100064618266635) (lf 8191327260602071187536) (lf 100064618266635) (lf 100064618266635))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94561892663307) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 105557411708980) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436448841) (lf 1130522262853320712) (lf 5436448841) (lf 5436448841)) (node (lf 2056403) (lf 7674593209172499939340) (lf 2056403) (lf 2056403))) (node (node (lf 918828892453732493) (lf 8412490002516081475612) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1958063) (lf 105565330604086) (lf 1958063) (lf 1958063)) (node (lf 15101272277) (lf 1130517866417356832) (lf 15101272277) (lf 15101272277)) (node (lf 3187075) (lf 8781623037976501747732) (lf 3187075) (lf 3187075))) (node (node (lf 1252030384766599174) (lf 119857237147676) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1581121) (lf 1008926169741606970) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 1130517868967493702) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457325) (lf 972874287273410592) (lf 3457325) (lf 3457325))) (node (node (lf 6375612447) (lf 1035953265466703912) (lf 6375612447) (lf 6375612447)) (node (lf 50032947060803) (lf 9150611993433217990732) (lf 50032947060803) (lf 50032947060803)) (node (lf 13355992209000642732130) (lf 828752500516749320) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3318163) (lf 127556100948030) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 112155286781963) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 1116998268757737524) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5704933443) (lf 936825696159399948) (lf 5704933443) (lf 5704933443)) (node (lf 8121147447) (lf 7969903243938975268876) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695903) (lf 7084369465202851627036) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 8634031089679745056822) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029675162) (lf 101166210785318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260681) (lf 114361021104150) (lf 3260681) (lf 3260681))) (node (node (lf 118759605043336) (lf 1026915279751708712) (lf 118759605043336) (lf 118759605043336)) (node (lf 141300197695649) (lf 1053947873035092032) (lf 141300197695649) (lf 141300197695649)) (node (lf 15369789603) (lf 134706148212846) (lf 15369789603) (lf 15369789603)) (node (lf 3522875) (lf 1044949473497317408) (lf 3522875) (lf 3522875))) (node (node (lf 35736342732817) (lf 7822239236948668891180) (lf 35736342732817) (lf 35736342732817)) (node (lf 981897982156300482) (lf 8634103163766457532500) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15906726117) (lf 891813890416492552) (lf 15906726117) (lf 15906726117)) (node (lf 3457387) (lf 972886383511928902) (lf 3457387) (lf 3457387)))) (node (node (node (lf 319495) (lf 14228185172) (lf 319495) (lf 319495)) (node (lf 15704883362) (lf 1026937269984591924) (lf 15704883362) (lf 15704883362)) (node (lf 14832804051) (lf 16845766678) (lf 14832804051) (lf 14832804051)) (node (lf 141303956185273) (lf 6051252713483388846100) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14026940553) (lf 1026906483658801180) (lf 14026940553) (lf 14026940553)) (node (lf 855785096552530086) (lf 125356540198966) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 12913153249393756454942) (lf 138001461411902) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195157) (lf 127557845057558) (lf 3195157) (lf 3195157))) (node (node (lf 119857237680274) (lf 105557411708968) (lf 119857237680274) (lf 119857237680274)) (node (lf 14161600707) (lf 8634085138372831739968) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 828743704423596040) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 127555698196516) (lf 3342663) (lf 3342663))) (node (node (lf 123708011454621) (lf 1008900880974020652) (lf 123708011454621) (lf 123708011454621)) (node (lf 13758980237) (lf 8634103170363527299168) (lf 13758980237) (lf 13758980237)) (node (lf 131407344877774) (lf 1044949471886704648) (lf 131407344877774) (lf 131407344877774)) (node (lf 3506553) (lf 7969930293024530235454) (lf 3506553) (lf 3506553)))) (node (node (node (lf 42334217805837) (lf 85765396955164) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511141) (lf 16643981364) (lf 103915728511141) (lf 103915728511141)) (node (lf 135254427451590) (lf 1103490770692259866) (lf 135254427451590) (lf 135254427451590)) (node (lf 2056381) (lf 855785094202769428) (lf 2056381) (lf 2056381))) (node (node (lf 46732801122323) (lf 1116978477548503068) (lf 46732801122323) (lf 46732801122323)) (node (lf 105565801250972) (lf 123151745351738) (lf 105565801250972) (lf 105565801250972)) (node (lf 1585320401457315920) (lf 134704134553680) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178785) (lf 936849887898239002) (lf 3178785) (lf 3178785))) (node (node (lf 103914386186389) (lf 112155286896680) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630279) (lf 1117015860944044104) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 792718205939564552) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424597) (lf 999900283486847014) (lf 3424597) (lf 3424597))) (node (node (lf 1859747) (lf 123156845821996) (lf 1859747) (lf 1859747)) (node (lf 6375989319) (lf 1130480481410842632) (lf 6375989319) (lf 6375989319)) (node (lf 1007699) (lf 828747003226963980) (lf 1007699) (lf 1007699)) (lf 819740903148535836)))) (node (node (node (node (lf 1597573) (lf 112155286732811) (lf 1597573) (lf 1597573)) (node (lf 25841275035683) (lf 119852807700532) (lf 25841275035683) (lf 25841275035683)) (node (lf 5436416017) (lf 1130534357481406472) (lf 5436416017) (lf 5436416017)) (node (lf 1728691) (lf 936845488912203788) (lf 1728691) (lf 1728691))) (node (node (lf 385035) (lf 819740897712701468) (lf 385035) (lf 385035)) (node (lf 106114751783085) (lf 1008906378532159542) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909840411) (lf 1130494776941264932) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 891797393312530454) (lf 3260675) (lf 3260675))) (node (node (lf 12416458901) (lf 9150593952646429409308) (lf 12416458901) (lf 12416458901)) (node (lf 106115691421881) (lf 1026943867054456890) (lf 106115691421881) (lf 106115691421881)) (node (lf 9445746397716005191840) (lf 1130517869235929162) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3424565) (lf 891813892027105312) (lf 3424565) (lf 3424565))) (node (node (lf 4228112407) (lf 16643981352) (lf 4228112407) (lf 4228112407)) (node (lf 99739700883462732043010058) (lf 9150639015030982262860) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224444023324234498250) (lf 7305658325498614562824) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3490145) (lf 127556637818950) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000343173) (lf 1105978) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 119852807815220) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295916739) (lf 1130534357749841932) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 693635708220522516) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 8043600157037493141532) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461703204) (lf 8412697182392592056374) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101305051) (lf 1130507971215212582) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 108863999754262) (lf 3195149) (lf 3195149))) (node (node (lf 50029859676187) (lf 105557411659816) (lf 50029859676187) (lf 50029859676187)) (node (lf 9445602264933595545760) (lf 9150503900445091135552) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15772442819) (lf 5903588682303826657288) (lf 15772442819) (lf 15772442819)) (node (lf 3375425) (lf 101166882258980) (lf 3375425) (lf 3375425))) (node (node (lf 10625756950164884652048) (lf 918828887084318764) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1053962173398212802) (lf 136353669906516) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906676909) (lf 999900281473581064) (lf 15906676909) (lf 15906676909)) (node (lf 3408241) (lf 999910180299456586) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1630343) (lf 1117015861950873696) (lf 1630343) (lf 1630343)) (node (lf 164933992292388) (lf 1026940568519524404) (lf 164933992292388) (lf 164933992292388)) (node (lf 14832803989) (lf 138001997414422) (lf 14832803989) (lf 14832803989)) (node (lf 9187586568371679461560) (lf 7305631310497920057364) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1204243) (lf 864776895194464284) (lf 1204243) (lf 1204243)) (node (lf 1107989974287311014) (lf 136351656640566) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 15101321435) (lf 138002669371472) (lf 15101321435) (lf 15101321435)) (node (lf 3211543) (lf 7010483408616565243930) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236557) (lf 119852807700520) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295867587) (lf 9150611986836148224064) (lf 14295867587) (lf 14295867587)) (node (lf 13208400238163494748198) (lf 7674512142180183867400) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342667) (lf 7969930278730879074340) (lf 3342667) (lf 3342667))) (node (node (lf 8265006124671624773776) (lf 8412634126500250615852) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 130306155323533) (lf 136354475212896) (lf 130306155323533) (lf 130306155323533)) (node (lf 1076488969238724782) (lf 666609712141336588) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3375485) (lf 8781623061066245931070) (lf 3375485) (lf 3375485)))) (node (node (node (lf 81000834017453136398098442) (lf 85766739132444) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739076749) (lf 954863182198292534) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287332425) (lf 1130522264061280282) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007277) (lf 127555698065428) (lf 2007277) (lf 2007277))) (node (node (lf 10182836931262867980292) (lf 8633995046589074866204) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738356211759) (lf 981896874993221690) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025212121) (lf 138004682702958) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326241) (lf 1044949473094664218) (lf 3326241) (lf 3326241))) (node (node (lf 121506840682637) (lf 1053954470104891432) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736546106405347334) (lf 15704342600) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9076870068535266164902) (lf 7969687068957837836296) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178841) (lf 7969885243834116915238) (lf 3178841) (lf 3178841))) (node (node (lf 29140078370853) (lf 126455380754476) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027448519) (lf 1130488177992351752) (lf 14027448519) (lf 14027448519)) (node (lf 679987) (lf 7674539165976971395084) (lf 679987) (lf 679987)) (lf 1008892087498440732))))) (node (node (node (node (node (lf 548869) (lf 112159246352424) (lf 548869) (lf 548869)) (node (lf 55528088969221) (lf 918834384642424884) (lf 55528088969221) (lf 55528088969221)) (node (lf 16040714443) (lf 134702523547656) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 7010483400919983849484) (lf 2007251) (lf 2007251))) (node (node (lf 95118293049477) (lf 1026906483658653724) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 1116992771199549494) (lf 7449600047) (lf 7449600047)) (node (lf 15101272277) (lf 1130494776672829472) (lf 15101272277) (lf 15101272277)) (node (lf 1810621) (lf 7969885233938512265236) (lf 1810621) (lf 1810621))) (node (node (lf 10537312389) (lf 9150539909450900865052) (lf 10537312389) (lf 10537312389)) (node (lf 106115691372703) (lf 13690830906) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025179297) (lf 1130517868430622782) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227943) (lf 792724804620042272) (lf 3227943) (lf 3227943))) (node (node (lf 8117414157133615939724) (lf 1053958868151468072) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48933703852103) (lf 116561923440716) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638249700) (lf 7305631303900850290696) (lf 15638249700) (lf 15638249700)) (node (lf 3440987) (lf 104465954111550) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597587) (lf 1105972) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 105557948629044) (lf 56628540203047) (lf 56628540203047)) (node (lf 1008921229322190992) (lf 1130493675819008012) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958549) (lf 909828289194442764) (lf 958549) (lf 958549))) (node (node (lf 1302673) (lf 954848888547082268) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 8486421108292781178934) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765696388194831515674) (lf 1130512369127571492) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3482023) (lf 936836688792256534) (lf 3482023) (lf 3482023))) (node (node (lf 12416458889) (lf 126454307012636) (lf 12416458889) (lf 12416458889)) (node (lf 106115691323553) (lf 15301640250) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 972891876976427088) (lf 6913040483) (lf 6913040483)) (node (lf 3424567) (lf 127555698163744) (lf 3424567) (lf 3424567))) (node (node (lf 14966595743) (lf 1026915279751774252) (lf 14966595743) (lf 14966595743)) (node (lf 120410282221763) (lf 8486484175180238897236) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742765) (lf 855780695350951944) (lf 7315742765) (lf 7315742765)) (node (lf 3539301) (lf 127557845778520) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1155205) (lf 589835) (lf 1155205) (lf 1155205)) (node (lf 11745468579) (lf 954875276826345524) (lf 11745468579) (lf 11745468579)) (node (lf 14698569923) (lf 96766956363796) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583256) (lf 6051225691885624573972) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5436088337) (lf 100066027552796) (lf 5436088337) (lf 5436088337)) (node (lf 65425170161687) (lf 8412724203990356328502) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101305037) (lf 1130522264866586662) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 972881979022753814) (lf 3162383) (lf 3162383))) (node (node (lf 85232590831888008332066826) (lf 136347495333928) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 9150539929242110165056) (lf 5033746499) (lf 5033746499)) (node (lf 1603345246266892324) (lf 7453115184498247565320) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 3522881) (lf 972874287541846052) (lf 3522881) (lf 3522881))) (node (node (lf 123705863954589) (lf 864785691287486508) (lf 123705863954589) (lf 123705863954589)) (node (lf 12249124497688531386380) (lf 123159932829786) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449960495) (lf 8781505937789120135176) (lf 7449960495) (lf 7449960495)) (node (lf 3391859) (lf 1071971072872398928) (lf 3391859) (lf 3391859)))) (node (node (node (lf 79791760605864921497911300) (lf 15435874315) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12685025453) (lf 15033172020) (lf 12685025453) (lf 12685025453)) (node (lf 16577716441) (lf 138004682096662) (lf 16577716441) (lf 16577716441)) (node (lf 2056427) (lf 828753600833699860) (lf 2056427) (lf 2056427))) (node (node (lf 12013707411) (lf 8633941003393546321948) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 1026926274868150330) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967070879) (lf 15570698363) (lf 14967070879) (lf 14967070879)) (node (lf 3162395) (lf 828753601236353050) (lf 3162395) (lf 3162395))) (node (node (lf 1279039888305635340) (lf 475176) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15369609349) (lf 136352327729216) (lf 15369609349) (lf 15369609349)) (node (lf 131407277777063) (lf 96766150230024) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539277) (lf 972874287676063782) (lf 3539277) (lf 3539277))) (node (node (lf 1351843) (lf 8412670155297269645356) (lf 1351843) (lf 1351843)) (node (lf 5436465227) (lf 128658296356966) (lf 5436465227) (lf 5436465227)) (node (lf 24696963152) (lf 7305577262904345001996) (lf 24696963152) (lf 24696963152)) (node (lf 3506557) (lf 8191327255104513048646) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 286739) (lf 327691) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 1035927976698888244) (lf 125905692565637) (lf 125905692565637)) (node (lf 8781650092566125297862) (lf 1130512367248523272) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023635) (lf 7969714092754625363980) (lf 2023635) (lf 2023635))) (node (node (lf 774704907479523460) (lf 6715389547731715719196) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040468655) (lf 7822284278442500816950) (lf 16040468655) (lf 16040468655)) (node (lf 1843417) (lf 1130507970812559392) (lf 1843417) (lf 1843417)) (node (lf 17248821441) (lf 1044949472692011028) (lf 17248821441) (lf 17248821441))) (node (node (lf 954848892909928580) (lf 8486484144393913319452) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105565935485086) (lf 1053958868151468090) (lf 105565935485086) (lf 105565935485086)) (node (lf 123709890961617) (lf 134705745215550) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522857) (lf 101166882226208) (lf 3522857) (lf 3522857))) (node (node (lf 2214846491) (lf 1117012562409111592) (lf 2214846491) (lf 2214846491)) (node (lf 1477229061658452038) (lf 9150593979034708475980) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1925227) (lf 1044923083607244808) (lf 1925227) (lf 1925227)) (node (lf 3162463) (lf 15570763952) (lf 3162463) (lf 3162463)))) (node (node (node (lf 872488965) (lf 12214919222) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 1008911876090232884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123159329734800) (lf 1130507969470382092) (lf 123159329734800) (lf 123159329734800)) (node (lf 2007253) (lf 127555697999884) (lf 2007253) (lf 2007253))) (node (node (lf 1433735) (lf 1035913683047710748) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 8265096208204882935862) (lf 3691421747) (lf 3691421747)) (node (lf 122610245001371) (lf 134705745002532) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 101166210138134) (lf 3178761) (lf 3178761))) (node (node (lf 101165808386184) (lf 94561490010152) (lf 101165808386184) (lf 101165808386184)) (node (lf 106115557105825) (lf 16643981370) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504023779) (lf 1130534362850115672) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 7674737335355692335136) (lf 3440955) (lf 3440955))) (node (node (lf 999903581619609754) (lf 819749694074175532) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 129207314800843) (lf 8634085149367948017748) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315693645) (lf 972874285662797832) (lf 7315693645) (lf 7315693645)) (node (lf 3359083) (lf 972881985465417790) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1105927) (lf 1008922873824018516) (lf 1105927) (lf 1105927)) (node (lf 11678351522) (lf 1117004865827602484) (lf 11678351522) (lf 11678351522)) (node (lf 12544308436063486623764) (lf 137999446966294) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141303956300009) (lf 7305604288900155785236) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14026940557) (lf 954848888547131420) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 123157516910646) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832738461) (lf 1130534359494672422) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 936859778536783894) (lf 3293455) (lf 3293455))) (node (node (lf 86871888846994) (lf 954863182198259752) (lf 86871888846994) (lf 86871888846994)) (node (lf 1728707) (lf 9150566950839874437184) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 5903624711100845686792) (lf 15638241445) (lf 15638241445)) (node (lf 3227975) (lf 891813892295540772) (lf 3227975) (lf 3227975))) (node (node (lf 12953329821) (lf 918828887084433452) (lf 12953329821) (lf 12953329821)) (node (lf 114912724082829) (lf 126458467762266) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503516619794991923246) (lf 1044943974328483848) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3424633) (lf 7969885257028256448574) (lf 3424633) (lf 3424633)))) (node (node (node (lf 221195) (lf 16644104312) (lf 221195) (lf 221195)) (node (lf 11611185293) (lf 15301640244) (lf 11611185293) (lf 11611185293)) (node (lf 1108007568621060294) (lf 138000521707546) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2105595) (lf 936845489449074708) (lf 2105595) (lf 2105595))) (node (node (lf 945853788618653843) (lf 954848888547246108) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12953559213) (lf 12885426234) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018337) (lf 138001461477438) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440925) (lf 127555161243674) (lf 3440925) (lf 3440925))) (node (node (lf 88521223397517) (lf 1026926274868150312) (lf 88521223397517) (lf 88521223397517)) (node (lf 125358017364100) (lf 14227767368) (lf 125358017364100) (lf 125358017364100)) (node (lf 135805726941383) (lf 972852292208476168) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342673) (lf 909828290939273254) (lf 3342673) (lf 3342673))) (node (node (lf 12013854883) (lf 8265123224305089069100) (lf 12013854883) (lf 12013854883)) (node (lf 5302214727) (lf 134701181263908) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 936825693675896844) (lf 974931) (lf 974931)) (node (lf 112159246352395) (lf 1044953874765119568) (lf 112159246352395) (lf 112159246352395))))) (node (node (node (node (lf 1106053) (lf 918828887084204043) (lf 1106053) (lf 1106053)) (node (lf 125355399856260) (lf 4832313396) (lf 125355399856260) (lf 125355399856260)) (node (lf 6510223437) (lf 1130525561388253192) (lf 6510223437) (lf 6510223437)) (node (lf 2056371) (lf 101166882062348) (lf 2056371) (lf 2056371))) (node (node (lf 918828892453707908) (lf 8633850931400998748188) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819226791) (lf 918834384642572342) (lf 12819226791) (lf 12819226791)) (node (lf 16711885013) (lf 1130525562998865952) (lf 16711885013) (lf 16711885013)) (node (lf 3195139) (lf 1044957169273520148) (lf 3195139) (lf 3195139))) (node (node (lf 1252030385236402182) (lf 8412724189696705167388) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 21475369022) (lf 1026940568519524410) (lf 21475369022) (lf 21475369022)) (node (lf 141302345375905) (lf 1130525565549002822) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522861) (lf 127555161292832) (lf 3522861) (lf 3522861))) (node (node (lf 2080595991) (lf 1117018059967332392) (lf 2080595991) (lf 2080595991)) (node (lf 58829040083011) (lf 125358016593996) (lf 58829040083011) (lf 58829040083011)) (node (lf 13355992207901063921738) (lf 7305649318299359805448) (lf 13355992207901063921738) (lf 13355992207901063921738)) (node (lf 3342687) (lf 936857585956028486) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483134469) (lf 116557292929082) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 12885426228) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5704933395) (lf 1130517865075179532) (lf 5704933395) (lf 5704933395)) (node (lf 7986798647) (lf 7969930265536739541004) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695919) (lf 819740898920677404) (lf 1695919) (lf 1695919)) (node (lf 12282388643) (lf 9150539923744552026166) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029609626) (lf 134702523793446) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 118759067680790) (lf 3293449) (lf 3293449))) (node (node (lf 118759605141640) (lf 1116987273641295912) (lf 118759605141640) (lf 118759605141640)) (node (lf 141300197630113) (lf 12885491776) (lf 141300197630113) (lf 141300197630113)) (node (lf 15772475619) (lf 5460866824533992112136) (lf 15772475619) (lf 15772475619)) (node (lf 3244351) (lf 1044953871543894048) (lf 3244351) (lf 3244351))) (node (node (lf 53328528777233) (lf 8264961094718503436332) (lf 53328528777233) (lf 53328528777233)) (node (lf 1053955576194228418) (lf 125358553464916) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 15906726093) (lf 909828288926007304) (lf 15906726093) (lf 15906726093)) (node (lf 3162479) (lf 999907981276201030) (lf 3162479) (lf 3162479)))) (node (node (node (lf 581639) (lf 14227767307) (lf 581639) (lf 581639)) (node (lf 15704899746) (lf 1117009263874179124) (lf 15704899746) (lf 15704899746)) (node (lf 14295916693) (lf 16845832214) (lf 14295916693) (lf 14295916693)) (node (lf 136904835801273) (lf 6125039689778361270292) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11879587985) (lf 1053928081825677340) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925158) (lf 8634112154473037873206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913153249393756454942) (lf 138001998282822) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227925) (lf 6051252716781923729434) (lf 3227925) (lf 3227925))) (node (node (lf 119857371898002) (lf 4832313384) (lf 119857371898002) (lf 119857371898002)) (node (lf 15235342531) (lf 9150593972437638709312) (lf 15235342531) (lf 15235342531)) (node (lf 65428391780423) (lf 7010429355525432049672) (lf 65428391780423) (lf 65428391780423)) (node (lf 3457353) (lf 7305766427282834440228) (lf 3457353) (lf 3457353))) (node (node (lf 12953329809) (lf 11543314476) (lf 12953329809) (lf 12953329809)) (node (lf 14832771277) (lf 125359358771296) (lf 14832771277) (lf 14832771277)) (node (lf 131407344877742) (lf 8781587002582412951560) (lf 131407344877742) (lf 131407344877742)) (node (lf 3539321) (lf 8191291221909447508030) (lf 3539321) (lf 3539321)))) (node (node (node (lf 80999653353768227677749252) (lf 819740897712603164) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 864791188308705334) (lf 97318390243469) (lf 97318390243469)) (node (lf 135254830153926) (lf 1130512368456482842) (lf 135254830153926) (lf 135254830153926)) (node (lf 2105581) (lf 891813891221798932) (lf 2105581) (lf 2105581))) (node (node (lf 29139004465157) (lf 10469572636) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564735) (lf 125351037042746) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315872) (lf 138002669437008) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211553) (lf 972878684917268506) (lf 3211553) (lf 3211553))) (node (node (lf 121506572230797) (lf 589864) (lf 121506572230797) (lf 121506572230797)) (node (lf 56629748359235) (lf 15033172040) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870068535266394278) (lf 828747002958528520) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473749) (lf 127555698212902) (lf 3473749) (lf 3473749))) (node (node (lf 1351717) (lf 8486529189186280128556) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 1130484879457419272) (lf 7449731143) (lf 7449731143)) (node (lf 1007667) (lf 7010456379322219577356) (lf 1007667) (lf 1007667)) (lf 85765799510027)))) (node (node (node (node (lf 1204359) (lf 116553870114827) (lf 1204359) (lf 1204359)) (node (lf 30239321546787) (lf 123151745237044) (lf 30239321546787) (lf 30239321546787)) (node (lf 101553310987325458780586000) (lf 1130484879725854732) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9224480056518695862450) (lf 972874285931233292) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647179) (lf 85765799706652) (lf 647179) (lf 647179)) (node (lf 106114751766673) (lf 1116992771199664182) (lf 106114751766673) (lf 106114751766673)) (node (lf 50033349713947) (lf 96768030105636) (lf 50033349713947) (lf 50033349713947)) (node (lf 3318163) (lf 936833390257324054) (lf 3318163) (lf 3318163))) (node (node (lf 14563942549) (lf 123155772080156) (lf 14563942549) (lf 14563942549)) (node (lf 106115691421873) (lf 1117015860944044090) (lf 106115691421873) (lf 106115691421873)) (node (lf 9445746397716005126304) (lf 1130522267282505802) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3473717) (lf 909828290536620064) (lf 3473717) (lf 3473717))) (node (node (lf 6375596055) (lf 819749693805723692) (lf 6375596055) (lf 6375596055)) (node (lf 99740291179273090748661770) (lf 128656551526476) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 7674593206973476683784) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 972888581998313546) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 475147) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 123151745351732) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916691) (lf 137998641578004) (lf 14295916691) (lf 14295916691)) (node (lf 2023655) (lf 720657306387398676) (lf 2023655) (lf 2023655))) (node (node (lf 2214731789) (lf 8264961085922410414108) (lf 2214731789) (lf 2214731789)) (node (lf 1387172460461703188) (lf 8486484158687564480566) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14832853205) (lf 1103490771497566246) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 114361557975062) (lf 3244301) (lf 3244301))) (node (node (lf 50029725442067) (lf 4832264232) (lf 50029725442067) (lf 50029725442067)) (node (lf 9445602264933595480224) (lf 112163071557696) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15772442787) (lf 6124949611188743929864) (lf 15772442787) (lf 15772442787)) (node (lf 3408193) (lf 855780697230000164) (lf 3408193) (lf 3408193))) (node (node (lf 10625756967207516225552) (lf 1026915279751823404) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1679437) (lf 8412724223781565628506) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 127555697967112) (lf 15906480301) (lf 15906480301)) (node (lf 3457393) (lf 127556906319946) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1122313) (lf 15033491552) (lf 1122313) (lf 1122313)) (node (lf 164933992292364) (lf 14630469684) (lf 164933992292364) (lf 164933992292364)) (node (lf 9003002018649834406036) (lf 138002265882646) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056315) (lf 7674566191972782178324) (lf 2056315) (lf 2056315))) (node (node (lf 1543675923) (lf 7822284264148849655836) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161190) (lf 105557948629050) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123710025195679) (lf 118759067918424) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227927) (lf 7305631313796454940698) (lf 3227927) (lf 3227927))) (node (node (lf 15944730714125) (lf 123151745237032) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369609411) (lf 125357211287616) (lf 15369609411) (lf 15369609411)) (node (lf 131407277777123) (lf 7969660047360073564168) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375437) (lf 1044949473765752868) (lf 3375437) (lf 3375437))) (node (node (lf 1335331) (lf 8486421102795223040044) (lf 1335331) (lf 1335331)) (node (lf 14832738445) (lf 126459138850916) (lf 14832738445) (lf 14832738445)) (node (lf 7449976913) (lf 6051198665889813790732) (lf 7449976913) (lf 7449976913)) (node (lf 3391869) (lf 1071984267414585406) (lf 3391869) (lf 3391869)))) (node (node (node (lf 81000834017453136196747268) (lf 918820090991149084) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8707709976289488437388) (lf 981884780365168694) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526963769429) (lf 1130525562596212762) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007261) (lf 7305766418486741418004) (lf 2007261) (lf 2007261))) (node (node (lf 10182981046450943836164) (lf 9150503880653881835548) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738356211743) (lf 1008918473160097850) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025212113) (lf 891817187676307518) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195173) (lf 1044953871141240858) (lf 3195173) (lf 3195173))) (node (node (lf 103914386137229) (lf 13690830888) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027736546106338197510) (lf 16643981384) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 1044919785072312328) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227993) (lf 1044943976341749798) (lf 3227993) (lf 3227993))) (node (node (lf 24741763391493) (lf 128654404042796) (lf 24741763391493) (lf 24741763391493)) (node (lf 14966989007) (lf 1130491476527284232) (lf 14966989007) (lf 14966989007)) (node (lf 111830139851395718072385586) (lf 7969687071156861091852) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1116978478555529244))))))
set_option maxRecDepth 524288 in
private def p34447 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5cc0aa51618cce0a6c20085d8a2bf188c15886aca147029c06890a2a047408c5fe515d880202e28adc40d09d145668a88312a27f0fd41f8913e8ea703243a951578536455633385d8988703948614c1f9886455460f815b184545560b0815d1881310e6218c6902be309289dc6292275454e17282e30615454605a85d8a29f0c4c170830ea2770ac489d512da25a31340c78c4ea13b00ec84e5133a26600bc031514d8cd2199c1dc9133077e452e0178078a2931f2438351478df245163e486b2a287014c08951418cd2199c1f983f7227f330c8348cc0a27b014c08c513781ba038c89b513b857a421c17551398fd61caa89bd0c318d944d605a8312a26719a43339069077230c41e78d14a26318a415e912fa12e1922896c191032e31a2895c66715b5432e30b860b034a432c16d8312a253330c2ac8d12a24f1f6c35e500f8bfe19b480787c4a24b170c5e85123808a023a890c18f02ba028c03c90f98d8e1f6435d47538076023a34ac6750ce600ec01e8188802700bc34f806704561abc00986950e960dea382c3f307ee344a351c75501461a8c368469f8e0a1c2c34a869f0d5e1d4c87c511f8d96028a34dc0a30d8e1b2c34a869b0d5e1d3c87cd0f900cd44763e4874ea237015402b8cc0a233077c12b51178cea19bc30b860b05b60d0c1855115804a095a889c0550cce08a40ef91118526095a886c2c3221a0c2a887d0e3191144361918cd2a21719a433383f307ee442666c906919ad441e8348d16a20b437c85d510380c6000c0885101807e40c287fc3fb017143ee87d80a2a1fb1f2436f50fb8dbe1f24365411981461b2c34d86df023143e6003837aa1ef0a5c87750f598de065c62a42078fb21b6a101c205135907fe0ff82070406269a864c053219142c602980330186018c05190b10d5d43ce14b805b05a208d2878c667133543be33381ed04ad43b618a81baa1d70b4418550e980b200ec0354cfd99fa42ec1348ce8a17b42f438250e7832e0442872c29705b5438e0b790d0a1c31a5436d8112a1671f643824cfd987a42ec86f90d5193602fc859828d00da0964334866704ca095c6588025005200dc8618c8302ba01dc35d86950dce33f418780b5035a0ef46998c671a46038c24e814699fb42ec67e90df8cea19c4333827f0526436a86ec27f21b7079c12b50d98fb21d2a86bc7db0d9143560d2828d064e0c3a869c6f50379428e33a866f214543463348152a19f185c305805b05b642a2866c6950d5e018a865c1a506460c3a864c0e3218f028c36590c58d361b7c08950c3835241ba384c6e10f721c22860c11100c642fe36d90bd8fb21aba36ac7db0da933f61908cfca177199c10d50b98d3e1c2a85bd06908f11ec63f087b0a16b1c2c051869f0d9d086e14982528427084c00d821aa167064463350b18fb21b1a857c043011d42b6334866707ea0fc4855cd1b20d2348a854c0ad015e0c4a853c0a701520c4a852c1e504691efe2f186a78d4e1efa851c0a901a60d0c18750a1803a00a4108509f8082406a84ec0c900d51f763ee866ca0df19a40ab430d86ea11d2185c30d01660c2a394c483083241ba355c6ab0e511ab6175872b0d5a1f2c3245087a10e1caa0f8c62f0912196a0f7c1ef03e2187a354c6a90fa9426e3198646a13305040b2507da0fa1caa84bc7cd0e371f8438d46a58f9e1a943a08316a11719b427c908b0fbd42560f4802a8e7b1ab439e50938d5a1cf418c50918e7a1c963f58724a11f088c7c0508d8ee6422e3f08798a11318bc21c848b099a042422f471d8e3a0c643528740a10f1fac38c5085857e07ae33681eb0e39420e157822305911dd63e887748f071e0c3f586eaa1031e2c3cf8732a0ff1fac3c1507d8fd61f2a83dc1d50a4541e637790778fa21c7283ac2f10d1141ce149824ea0e30a44128506f8c8e41b627a842f8f9e1f443cd4425884a02ac217506b8032009c1b6426d83ce09b4127502986a640a2834c40306a60ef2833c0a7015613a2832c63b0cb9418e17786889b9f0e1c6e7506180ba18fc1c2505f8ea241763dc86e0a0b701742019059870a415e2b085690c3d41560d384e8a0a702c401550518b52413e3128547209b19b43d181eb8fa21f8a0f4c1e903d6187a238c63f08e201742018384a097199c60b9049880a0ef2823c63b0cb1411626383e2a087183430c8472a08318e432e478f8fb21e3a81fc0a5015a077281ec50b07fe10b281dc2a9207302cc0ee50378cce2cb281ac0592067034c035503180b201aa817c0d706620aa2816c41f0e961f643b4502b851e176a814c403076911de23b860f08e1145e33786730a45144628b85110d11409e28484ff0d1140961ff842d014e13a2811cc11093a305a810c47308e218fc80f5017869a405a80fc3fd203b01741a58384a037016406a806aa033069c28583ff09d1405e1e683fb0769405633683170fbe1f8439f5013899e0bcc34450118cc60e642d284a10cda1e0c807c7eb0fb940360f6824ea017188c324854520131f343d0c7e10f41401e12e90058cda1c543e087e4a007185430385bf2003131c3444fff8cc60e642534ffd81d203b40c24ffb8c46120c326464b8c4618d4325443d887a10fc01545c78b8a171c0514ff98b5a17a27fbc665056a0be4174423d83da0a4411e4ff58b560f12323c6230c8d3fce20a8419171d) (ReplayFast.packedGroup 6 0x14405991cd01461b243ed86970d8e1f6437a86af0d7604ec39580a70cd2018c10f839702aa05640dd8077062a30fe12c82a0872f068c62780b50cd2199c01380dd01ca0ef400a8c3f18be0e5c0b08078942306ac631914d0352316414181a3189e030c0c680510166473405186c70fb21bd43579163187e00c4031823f18a2284443551cd80da472e8de8c20a29b19a433383f107ea317c8348c5c813b068c0d480b300a219a433382c522ca323c06180630d5e1ac43ec87db0d8e1b6c35e914d013a33548b491bd04ae0964617802500ee05640aa514d83520634028914d1892037c089514d8352068c64780c3035634340c680b500a219a48b180e5185e0554036815901460fc41f583f5229a340a876ccd5058a3152508c159034606346288c4f21da28428e4c28d22d5436e87e86e8a1af005405190d70d2d328633390db19411ce618286670e6e1ce43e487950e0e1b3c11780a30aaa0fe4856828f0bb946b60f391aca38f02dc21651c5877a33628e1c73b0ea9470614091bca37f0c8415451bd8cce09a412951bb8cce0f948a08ccf23730a3c2ec51b7a1f2028a8dac04504de46ce0f38210a3631b240515167818602f46439167185144b60c690d1225946be301831aa35b199c1328254a357451c0dd50f383ca43ca8d4c051017a01dc03291a7a28a1afa8d2c0e30221468e0d490f1851a0c3a434d06f01ca062a395c66714e6199c596872b0292185c305865f22760bdc8cb82de8e5721a4878866703ee1cac0d1906f21c600948d18a7303fa27fa8d1c6750ce2199c8d0c27f233f0a2412b51978cce0b1a395c65f029221a402f91970cce2cb453982e317d60ac48cf87eb0e560bb28cfc6290e321f2c15f864d233b03c423d8130a32f185c305812f18860b62396c7e10e59462e02880c3032206ec0889175a1fa1be28b9c0a7055121a64348c6e97e3153c10b486990d245cc5f8512b81ae0aa2891c76f0d8b1cec3624c1f8d5e1f6436d811690d3307c4348c41024a31c260fcc1f0c161854146830f035a11ca60fd123183e45d2891cc7d0ce619bc33380db01ae31ec634852309e62f6a877cc6b17db033413b82a090d3052463882e117da21a48ba8c6f01ae307e14582a897db31bc5f68bf1a32e052463882e122e92fb663786750ce603c40c28c7102920b845f68c1f019a0a3413482a097db199c495486b819a09dc8914869a1aa31ba356c1db0a45180e3e78740858f07b41488256829319d489581b10ce62fb40a481850cce24ac62086030c2a29cc07c918b1775052687886ad206e2fb4895866715b60b1c5f880b3029243bc6294149858e2fc405380b30cde19d48bf917d05ee06c419f886b0ce619a40a48155031646746288869047e00ec5fd519d8cde19d48bf917d05ee06c419f918784ee0a920a4c0a7187e199c00c814910d224ac0b08c2104ee023a5f8c2c70cde19d48bf917d05ee06c419f886b0ce619a40a9906f0316009400c80cd2336314c8c3886998a208fc0358bfa858f19bc33a917f22fa0bdc0d8833f067a21ac16282c710d241bc0128bf123370a2c11a4bf1836219d4339866902a6062c333865f17e20b94539918717d632740fe89ff011a2e7c2d5912f8c92429633687cd0fc21f7a434c2c5036221ac33a86730cd2199c0598869031624ac0aa8025046a31140b08c2890d306ac05380b3058a19bc33a917f22fa0bdc0d8833f10d619a43338869125605540128019046a023c0488c4504ee3274539820501f22f8c1b18bba90d30b1433388690cea45fc8be866f05ee06c419e819302b24294622912f01be04b460180c3230b06ec86286f8a14b19bc33a917f22fa0bdc0d8833f10d6199c11d8a730c5221ac85282c5056a199c8c28be3040a0af412091998e3e1c363e0870ca30b180c309860b0ce218542a9856b08f144ae356917f22fa0bdc33a866f2256461419f8c4f058a321c8cbc28b21dd46165f686ad10d6461462081a320de30fc01282c5188a0a4411a51858d5a45fc8be8669230a1ab45f6917f22fa31c433986030cce18540e7892b025629cc22f919581f22eea8c9c60b0c2a11e28c8c0190076062c0aa4bed8d5a19a45f680e502aa41bc0b681ab0cea45fc8be866f05ee0cf43058615024a11ca897c60b0c2a11ca5f6c6ad22fe45f462680f118e20b945f6486b8cce21aa5f6c66715b62fb481b86ad0cce0ad41638a7317d644bc15f518f8cea19bc08d8121067946362ec8c668d531aa43bc50a585164292217c42f09ed1ab63569036a317122c22f4a118cea19cc05980a703462844150518986420c2a356c6670d5a2b6a8c3c66902ae054c33a8673004a00640728211142309dc0c547858fc21e12356c2b50cbe199c5088beb0c4618d43564a118cce28445b282e519de31c40d48313051a334a508c65f14220ad48c34a118cce197c50882b1230f1cf41755093a1261caa8c2c1a32307073c0a947cf8fa21f3a3b9c7e10ee5460631482b1057d45fe18a9171a2e240da8bec66722e22baa8bdc05522f3199c8bbd119045145d66368c730c2e182c3338c4d05be0b148b88a84a2e70c8463851718cce44ac17c8b648e7b0c5c39e872aa2df0ac415e516d9a060fcc68851698cce45a28b5c1a9062545a612a8253004a02cc83751678346438a8b1c66922c54596334802f006230bc624916381ca)) (q (ReplayFast.packedGroup 6 0x322c8df8c8886070c0c18a802d014e02cc62090cb1581310605380b3055233523e3c7e10f8e17fa181c315028a00b430b860b05ee0b7c1818c41014e02cc1548ce29883069c05380b315830aa4644483198fe069c6344303a2fe0b148e7828305ee0c5404e84d3035e0c0c41884d3013a063402886730cd2182c33886670c2a11cc23c906918f20fc41cc8aab1582028c89e86cb001e1f243838229045e43042aa901f07c52b0604e80b5014e031463d86e18a2a10b2181c2f7013a134c0d791cf151205040e188c6828b00b404e80b30cd2185c30586670c2a31b464390cb034e0b7c65e8cc9028a0c0c35ec669239e0be458d46b38cd22d42181c49d216e330a0a2c02d190e069c66480b3013a31b405a86690cce095c01483bd198612745a88cbb066232ca016c145060600b435986bd0586462465d46bd8d660514181802d226e027463680b3231605748de8c288d670c0c0a28cb3005b06b4061809d031a02d402886690cce1af4560802d0df21bec3e487b90d321acc36f86cd0dc2018c110821f18de338c03780e3014600541f8834523891b860c680510006044a016cac10d7a06b4061818d00a206fc0dd815918821b6c37087d90f721abc3668c4500c600b40178ce309e2029c61590c519b931160d680c3013a0634028822118de338c03784f101463374885916119d131060c680c3037e19bc35e82c3061619d40d88ac1068606b404e8051188a31fc2778c7d0226037c0928c40988b0634616c0e302252b0635e82c3018602740c68051231231c407191ad1946438443546bd813a1af46378c71064243ba35ec18d0186014407191a523161b6c0ac815d0fb243bc357886b227e0c8435e486b80a208fc01980628d7b30b44358ca286070514061809d031a014435e830318e6335407191a523161b6c0ac815d0fb2312461786af00ca21ac0198ca4860731140c686bd01860a0c002823f0c2e182c16f8145013a0c0c63791ad18d50c0e0c680c30506001411f81b1016a02cc02886750cd219bc333806f01c646948c586e10dbe1ee43e490ef0d9a1cdc19f80a3060617640a08cb10b8b171456046bd828a1af4622514b816a02cc8aa4c45988a30a40599176988b0274636806f028a030c0c680b30cce05740dd86fb0f721b041298259005e01da35ec09d0186063402882c518e6038c35e815923091af6162914a828b0c5435e82c3061605141628c45229731248a5802f006630bc652886b21d9452e04e8c7301c6030c0c6805100ca438687086ae9a1702cc3339118989306c404e81af1a1631246834d0b87120e3468084651a15312604e8c7301c601bc061818d016a029c02881130db61f6435d86f5189206f42758427077e0f6c8a58c2e9893029c0ad815d189230bc02190c587b60242622c6750ce606c404e818705860c2c8b190ec828b0c5435e82c3061602740c6805118da32f403780e305f232ec6228159028a43143744c45813a31b40d880a70ce619bc46d815b02ba06e46228c291642010c092809107b6148a35ec315018602740c680a70166014435e90ef18da01bc8d286db0dc21f643dc86bb0d9a459c0519187193a00cc65982a1238209648b28c28a37709bc0475187813a31b403783150186029c0598cb310d60a84614825922f300bc8b25167a37632ca877c09d014e02cc87782a918dd43be0c690ef018601448d286db0fb21abc5088c2b227e00bc11f8062a2cb057403b4cb1a35a32c289fc0b319411af635e86750ce606c404e818721df01440c690ef234a1b6c3ec86af227e08fc0598ca122c702cc8de513f818602cc0288063006646f465050ef813a02cc8de8c6ea1830274059823f21de31ba35ec6750ce606c404e818702b2030c0c680b500a219a43338c6d00de038c8d286e10dbe1ee43e486cd0dd205140a386bd19860f541dc46bd80de063430b860b093a33240d682df197a45fc17d839b0145027605a80b30cd2199c04e90c10d7a465c8b3916322d2095c12c8025005205541de8159198601c46599187237a1ee461486c100ed1af604e81ab0d7a465c66446bd813a068c0d4818d016a02cc02886690cce465c8b38cbd190e44fc8b1916904ae0964012802902aa0ef40ac8cc300e245943ed86bd00ee30a48bbd1bd1965459636486f701460bf40dd5163805e00c46149163188944fe3348667227d430604e919718a5307e1a683bc872f0c54154409d834606ac0d4818d0166014404e8397189e316463180c30506453460f91cd01461b2c3e48707218208fc881d1ad18a1307e62a839783460e5c60f80c31911307e1cb80b3183e08fc6504c1f813a063460f8283000943060599178800b014488187950e1608a4007800521810e5e04e818d016601443338397183e0a0c8b291030f2a1c2c8bb510380a21adc3719102a2cb068c05980c3017a46f461250ad87f242b260fc09d0352068c0c6805122ca323c0618c1f00c50e5e05980a7072e0aa28e7c6691589461e370818d0e73014408b4397834608fc8c3809d0356063405a80b300a2199c18a8397050646b465691bd04ae309c0ef806d0e7132168d68c84a30f029c05980c3017a32148c38c24872f06a48e7409d83520e5c162809d047e33548e7d1ad1949284605380b305510e5e0d490ed1422308401781ab18c645340d48c590506068c62780c3031a) (q (ReplayFast.packedGroup 6 0x30e468883f70cd21b3c01684e909d601bc028834706f21d2c3a787d90f921da4365841f073240dc678c14301460a041429102872b1b3c204839519ae00b405b8ccf0d9e102467883958d9e0ffc1ca8cdd005a02dc66786cf07fe0e54683830f064233da8b2d0f719a9458e36587c90e9e43be1c48051068e0de21cad1970d9e10341ca8ccf1a22101420483e50c26182c2bf8c27028642de59585591965309e6138c25850a32ca1cad197199e1b3c2068d11080a10241ff86130c1615fc85b90ef22c6325c6678c2f072a43540c78c24a2c719cc338807307820f8c58350b787ca01bc0a1814122c642dc64b8395999e1b3c2068d11080a0f941ca8c28a2c7333c367840d1a2210141f28cc3072b0a141ca50b7805e0d1c1e080790d7e1f243a790b6999f1b3c66780c3017a031461b913ea2ab0ffc2048d14a29b016c14580b8a27f19a4644901919b930de3348c372032325c6124c37992e30da61ecc9718792ca61ba86130c16199c5948cc4985b01446168c668e170664037870a9a3f0e2c1c48d1f0a06347289bc0ab016e0a92877d129165543b61ff840d1a5942de02890ec999f1b3c3348667199e101460f4ccf8d9e00b46568ccf216e171c1f9805d19b20a2469750b7a32e42da876c38906f142de667828703320e540cc828700de014405186cb0f921b7c85b90cb80a230b462950b7850e014405186cb0f921b7c17b90ab80a243b408b8c54984f33640378c271965331e66385031989309e1a3805101461b2c3e4874f22990e56037805101461b3c0168667051246b464b825304ae096401081df184e34bc1ca8d129a5f19cc334866f081213a405c846501b6035c29143958d921f6c34b86c70fb21aec0378051194e30c40198394984f01bc02880a30d921f6c34b86c70fb21aec61380332156330c61483471a5d42ae0288559047e0c0a613c6c90fb61a5c36387d90d7601bc0288ca9184e0d1c0178d2fa26e01da667c6cf195a0bdc33486170c16199c6919197199e34bc1f3839b1a5a0b7c633901922fe038c1628c9b150a05048c54d2fa32e333c17b8145033201bc3858c669a4300b433483471a420e2c1c48d2f1a5a0ffc28184e89a4301441bc4d178d8e1f643579197199e21ac6584cad881a31fa002c2c5000931c61418cb298a332146384c398cce46e2385c0e3058a44f2367d0b7219634cc33386690e1641a468b83f700de31443678d0d033230e2628d0cb0e1643bc1448ce29873338c333866920d2345c016828918a242ac1c48d288e17432c38580bd19c6325c61c4b298afe15645944c97851246f2385d0b7219634cc69083f3227e3434367c06f005a014433391970526332412b8313050a077c0f382c3195a08fc114870b0f2a1b3c051818f19c6435464b513fa19642dc69983f300de06640288287014644fc671514d8ab20dfa89fc6c90fb61a5c36387d90d76432c03780510cce0a248de825304ae30e412c81df005e0e568708077072a44de09f8014a2670f541dd5107a156435464a4cf19a020c3c1908cf0a20700b465e9103061d42ae334866707f6036c85583bca197199c33490cb20d2464a881c3211975344667e8d10a1df00b433380bb017a031412b802101720fec66e91bd186d4386017807aa197432c24e828919b1433605582a8a197127486580bd19b246f461950cba16e127469190ad033601bc0288667232e095c66181e7050a32a4051823f00664334363437b87ce01441a3838906f543162aa85d698a30144333919704ae33240f3828318a232b2860c0bd185542de14a86670bb242d63058615081611e2652c66704ae008433a86710cce094c12b80b903ce3292855c0230171342e14d85d8994b033c13f4c8b8cce0a5412b80290cd2101c1de4c7180a2199c68e9197052a03146384c85880231fe3338c7d852a1762638c2570712330c0f3828319523146051823f00661b2c8a280668da31b440514c4d98ce0fcc62f4c498f921a62622c6690cce42aa620c05102252b0605380b3054900b68cb802c8e6f0dd48c9469b80a21a6a382c6a306f91b0e8348d208b8f1c1468d83ef1a450c1636380a2828b051414282871979051666782831a2102768838d20805b0514016809d031a02cc0288667189a314c631806f1a16453412b802903ce314411f914b18ce0a141828303017a472c62a4305816a02b42aa8559070a3172181d0b5045505160168c53028a08fc8818c54828b00b462981ad18b2069c62786170c160b7c05a80b30cce05148bf86bd231a342c04e8c4d00de0a0c061818d016a0144181870b0f2a1b3c35b80a307360fb41fb913318bd0c0e141822905f2259a0a2c02d18a6342c04e8c4d00de06b462c8283034e313c061818d016a02cc02886690cce0c0c11585550bba3154633855918ba41a462f83f301461b1c3ec86bb02890c0e028802d035a316404e8c4d034e313c061806f0c2e182c16f818d016a02cc33a866f0cce1c2c3ca86cf06060cfc8be85c723190c0e016870b0f2a1b0c0a2c09d189a01bc0d38c4f018602cc3338253237a09648bc8c20805b00b40a2830315820b1430b860b05ee0b7c6208283031a02cc8bd87070f921cdc1824c41847e31046428c88988308fc16280b3194231041988a94988346b46514ac1805a2b046478cef19aa0cc46204ac1816600b486580a70166) (ReplayFast.packedGroup 6 0x50c01686690c2e182c3338199072a0f9434d84e9187213ac36186c720d20b7c62686bd0d9e450416285c48d9f19a46968c2d20321b6c64d87d9220d1b1e33485c7202e3452361c66906ea0fdc2e390171a591a6e33486670d3642b469983f707e61b0c649469b87ca30e21cac199022601bc02883950d3630e40a280a30d961f2436f90cb072a044c34d819900de014401681431872051405186c70fb21bd433484e909d6185c305870b18c2406416f8c4f0d7a06fa34dc1430cd2184c30583ff0812103487691550d9e33121cac113028600b433483950d36331406d88590d891a6e0cc806f00a2044c1ca8c39028a028c36687b90f261a6c02e802d165234a406d86c4965306640a184da8d37050c33486130c1615fc649875b1a2d0e560cc811300de01441ca814501461b1c3ec86af0d3632541fe8cc5235a21ac655469b833201bc02880a30d9a1ee43c981430c26182c1ba857f194e050c334869b0eb715645e7469b833201bc0288d1701450e5605b8199022601bc02884070802102c68e8cc51a2a0d1c14180a30d961f243a7837f06f7199c86241138d360e5465e811300de01441bd8c39028a2ca23aac6690c26182c1ba86cf8ab215fc5e7437b828601bc204840d080a34046888d030ab20d1c367837a8d931f6c3ad4395872a1a6e1f283e907da0f9c61c8c44872b044c208802d0ce619a4337839509d230e40a2869b00ba119466785228d8b0a2405c469b987201bc0cc805101461b2c3e4874f068a33043858c5c868b01441c48344872b0664089806f00a210242068405028a028c36587c90e9e0e5466090ef19850e56037819900a2028c36487db0eb61b1c3ec86bb080a102405b81430cce0e541c48c511a250e56037819900a2028c36487db0eb61b1c3ec86af081a10242028143072a344c614875507390e56037819900a2028c36587c90e9e345c2ac91ad0d360dec11f8ca88227050c03780510cd2199c1ca8c2f013a331c6868d01033641a46818c39028a028c36486cb0fb61f243ad86df0d8a00440898c58813b19a433383eb07ce0272663c199185e0e540a1806f005a014461c814501461b343dc8793192601746638cc909ae13c46438ccf8512035c05c4cc780de066402880a30d9a1ee43c98143199d324e33486130c16199c68d857f224a2f3a617c395028601bc02886690cce02dc1f28c931a1a34040cd90690816340c0a280a30d8e1b243ec87db0d761d6c36280070cce325c1298c2f04b20f0403d4c93872a01440a18c9307ca01bc0cc814501461b343dc8793198e06641f28ccf8e16136c6314cc783320f94653c4db199132560a18669198246b4653823f1321324e0cc83e5016e01bc33384070816344c660828301461b1c36487d90fb61aec3ad8c5198520e740038c9704a630c412c807a98530f0464b8c308eab01440038067047e46b4653439580de01441f48389072a30e40a28c291a1a066c3aa4c29872a30e40a2838907d201bc02881990eab028c36587c90e9e0d12382cc9718510d161ba837906fa0d141a391032252348a1cac38907d201bc02883951a1a32f40cd87551a2205142ac87048eab02dc1f4814300de199c2038d03068e1b3c862837a8d9f1d343ed875b0d8b0e741e08c97185d0e561f4806f00a206641ca814501461b2c3e4874f0d8e1f64357838907d20ece0288c92872b101c0cc80b707120fa403780510cce0e54051828318a20d1c64b825306f230a412c875507821b14870439580a21b2c3e4874f06f20664037834718a1050e01686cf199e050c05d80c3018a0ecc89f828d21aa0c3c64a832107fe40da0a1d197072a19a43678143198e337480c90b7222d441e37a81bea16f0a4c016914e998f050c647c02d216d050e64785c10286333c33486671a02331c834916c991f333c6478d10a19f455c6884395a32e10440a186690d9e00b41ca84e9199e19cc3378c8f1a220fb466390b7184a335c232852300de04ec87a8c5501c6443489e4cc7828a331a85bc6170c16347e146830f062633c619082da998f333c0378051165331640718197218d050e6678b2922ca050a649c065000e0de20a1c14316520e5466786cf00de01446478d1107ee331c612874f0f921b2c051818f227d0ece33483b2991f0e5463f43b39a0e406464741439652333c8b2838907d22ca433486cf005a0e5427484eb199e01bc0288c7f1a22309464981430146458c1d94c938c160dd4309857f216d30de243836c9653465c1ca8ccf0d9e01bc0168051187234441fb8cf1219e331c3a787c90d96028c0c78b29186e324c647828d220d30de334901921aa341a594cccf072a30e468883f700de00b467890cf00a21b3c663874f0f921b2c051813d0286063c3a587d90d7604ec33a86730cd2199c61b8073005e01e41cc8b2911ae40640c34cc787ee0dd4334802d09d201446638345068e440c8948d1f06f9440e33486670779433e1408285028a0c3c662832101b640de86780b8998f0fdc334802d09d201441bc837f071615646634cf1999e0e5461c8d11206e440c02883950d9e19a401684e909d6333c1ba8c391a220e2481b83b307ee182c309857f00de33c4595510386ea19a43339129077a00a48cf43b387ee0dd433486670d8e1b2c3ec87c90ed21d3c20f837906fa0efc1a283b3225140de1c48ccf072a)))) (q (q (ReplayFast.packedGroup 6 0x38c36745c5819243a21cacc71002630146598c890b8a016484e8c2b017e1a7a129c6750ce2199c86e8252868b004c1ca914b068a1b1c60843458ce219d40a28667052a094c12b81e704fe0e540658021017210341a24395828a33640a28667052a454433886750cce0a54129825703ce09fc0108013072a103405c80c918090e5600986730cd219bc6028c8919c6032424e80b90802147c1ca8cdc8d8f049c6794345802630141a28ce28d3f1c2c62a440f8d9a028a1a2c49d024e19d430b860b0cde0b5c19d8112828b004c30586670c2a0d14059818d028a31cc63c8bfd18da01c402a82832296320c8d68c9704a6095c1f98c6b1846096400d8037081e050c05f883118d2134c2e3c12908e5103e0098bfd0782406c63d4145868a02cc0098667028a1a7c6054145868a02cc0098667028a1a7c6084145881e05141a280b30cea19cc30b860b0cce0b7c36381a7235a325c12b81870b8e01bc00986690cce300c5fd8c1d17fe30045fa8055058a0fcc01b815d017e230c890839911791b1e30b860b05be0d14059866704ae171c009866918062fec81182c51589103e8a583458026199c1448257068a171c5fe43458cce0a2412b8013068a171c605434580de1b1c333828904ae00841298259192e46b40cc840f0e0a1b6c1a2472b8042006c035434580260d14608470581b60ff405c46db8cce0a2434fc2570b8f008400d9032868b004c60e83f3180601541a2440f8d8e0514333828904ae008464b86170c16171c16f91930d8a103c6618c5f1a3a30cc060870a881f19c43398c9707c646b4144866704a6096412b802100de066434f860b0c2615fc2e3911b03be103c36d872b0e0a331464e83c1018200dc65d9121024e321a395c6710ce60f8c1628c61184231741e0855917351b6e64b86db0e6e1c143958cc48db719a433386db157d1cde2ac8d1518621cae1e08aaa8db72b5c1cc8aa6881f01bc6338d2d187a32c468d80e3081d1a7e2e3911b002630441a2869f0d8b036c1ff80b88d3f182c309857f002619a46018c1d181e408c3ad440f868e00dc1e080c100f6005462486be868b004c6018c1318022fd41418037078203040a1d1b700f501860098bff018e304a009d197002500b68d18cf12391004e016801305261b6a016c061191e004e016801319a900b68cb8013005a067462a402d80261a7c2078345028a004c03085c500e219a4016815701ba050c02880a30d961f2436f805118aa1ace3678cb28d3f004c0308669005a055c012860b06ea185435987370d3e13a2359c6670d3702dc12b406180c231ba1a2c34518fd0c0e2838474828700b4061910f2181004e00982890d65004e8cb801300c200b433486670d8a050c83483bd18ee009c0ab41438d8a1b1c0a28013005a050c144869a82870184395802d00a231dc6418c6d18f2017403883f3235a325c1448d2f18d6308c0a181e1047e02f42e183028d8b004c334802d0e6e13a41ba860b0c2a1a7e24784748d3719d433986690d89004e03080130d3e02dc01686690cce1cdc34d8c7b07fa31da34fc0b700c200b4334866707fe1a6c63d4013a32e004c34f81430d8e05143a5469f816e02c40168d2f0d3d1d2e05b802d0cd2199c34d80c507ca02dc03080510cd2199c63b906918f246b464b825300e231ac6118259014600cc1e090f900f5004e05b86c7005a19a4333869b00251b6e3338669005a1a6a367c2c50221004e8cb806119060a1c1c480c507ca31b42ac806100a246b464b8c6b184608fc00946c78cce0a3c1a285d88d8b43440ab801f01ca02e406680d703151b0e86c86ae8d7b100461c46b380c200b433486670d3631ca34fc061005a19a43338c770d3744540ab4143833a0684631409d8f861d243a3831a80c3050c3348991013a050c334806116e10d1620690b482271af4359409d813a044c1a285c5a21633a204ec09d0226050c0168cdd0b8a1a6c34f8cd707fa0a4c652469fa1ee32cc67486690c26182c1ba85590afe263411f829319411a6e2e282f7013a044c66e85c10802433a2e2c11300de014466a8199068a33a414380a30d961f2436f919719aa06648558cb2868b02740898c8519b902761a283e907da0f9c04e8cad1889103e334866722110d160898345081e43dc361806f0276014465985c521ea028a2e2c02d00a2199c36587c90e0e0a4c12b83131942077c161823f0451103e089834500de014466a8ce903320a1c8cb80a319661b2c3e486df21550d161a28c7f0226102c66b43458226050c33486130c160dd42e2834521ee33f42bf875b19650d168cb81130b8a103c0378051028a0d14051819919a90d1636587c90e9e0d122e2cc7f081f465c1c481130d361b0c20781991a22335405b8051196632842e28559047e1a7a207c1130d36103c361c145184a33f2207c6710cea044c33380b708221a6c129825703ce09fc014837500de014405186cb0f921d3c361840f184e348469146c38cd2199c899469b880e0e2405b811300a232cc66c8ca1068e00cc11f80670d5e1f643a583788b8b00b405b8313058632cc650823f2225044e8cb802d0c2e182c68f8112872b13c45e3411382260e5468380db028600b42e28c390d36340402e86c48d3734443aa8cbc8b8b044c1ca8d07197a050c33486130c160ff42008d010afe1d6c68843958226) (ReplayFast.packedGroup 6 0x424418b4ad787ea2b5a642c20721a531fe06d842898f7142c0ee4c7189961a22362c28d035a1b12637c4f3083d31ae026836c98d306f403c8c67a24e1bda631cc0106e1318636b86be98bf0ac41744c5d9822018a62cc4cb08bd315e017806298ab0af438d8c538e7e0c5a628c4f303791c268a18709045d313e8a1869da0ba1a72626c3fd084d060e0658182989315542c54325864a1a22608cc110d5d31161a5836c988300a41b74c3da2ea450a61cc30521a530c6281842c985f05640874c2da286436c0a34bfd97fa1b4a615c021042130a60f48218984f45140334c2588164072611c3dd012530860cb80e3228530763b4841e983716dc3444c178a9e0dc260ac71920fe1282609c0770d7e45140314c11840e1f42607c0cf07b6024a605c34b06e1302635f90fd2285301633687470631300e26381dc98030d445ffc34f0c3d2afe03190bf157d09f6022827d07c2024a5fec20722852fee3f1879d09e92fde06c842697eb1d943f14b29886611320c1c42d030610a216ec64305bd0b5616a861105b92b5e0cd90c8828701b40a147eb8c6a457a3f4c05d20b11f9e0c890b088e311c423947e586a6416a26dc3f909b51c2e141870a8fc301b48d447df8c56411a3edc62b20c91f6606b903a8eab06443aa470580ba1c123e8c19118811f2603690e08f83199489d47b9809208423dbc38d1b9d1ed6334904a80cf0144033406380a2018a032c05100c9165e33085968b2b19842ca45938cc2164a252c6630949128633184a084530154114407b80da01ea03fc06d00fd051e037814680ef01b403b439f80e20e7a1bcc05706f10dfe02b837e86fb015c1be422d80aa08b2117c055045d08ae02a822a822b014c08a411780a6045a088c05302210e76038839c80f301b403c407d80da01f23d7c4171fe90afe31482be858318a416044538c4e114a228c62708a1113e313844e857b18a415e46498c461922174c66505d1129e33184a68947198c25142ed8cca0bb2175c66505d51936311864c889b189c22645478c4a151a2a1c6250a85151631285448e4f1f4439347a38fa21e8a3cfc7e10fbd1d863f087608e231f8438846ed8fc21bb234cc7c90d311dfe3e4877e8e031f2438046d78f921b5a182c7d906091a4e3ec86928eb31f643db47498fb21d623a3c7490e8d1cd63a487348e471d2439147178e921c5a387c7490e1d1bce3a486f28f3b1e7c3ce478b8f3e1e2a3bcc79f0ef11d963cf87648de31e7c37847ad8f821ed23d4c7c10f591d8e3e087628eaf1f043ab47a58f821e922ffc7eb0bfd1e5e3f587ae8f2b1fac3d4473b8e761e5a3b7c73b0edd1c0e3ca87028f031ee43c046fb8f721bea34bc7db0d2d1bfe3ed86fe8cdb1fa433647e38fce19b23efc7df0cd91f163f2866c8d431f8c33645ff8f8a17fa00ac6a100291a7634e80148d331a6400a46978d2e0052349c69300290e56061805107292afe071805321cd2a9e02d919a931b18a48b741f18c7607c2418c62b20811f0e06c903c8aa718b42a9423580b608d211cc05b047108de02d82368477016c11d46598c56196222fc62f08bd12d633484b4896f19a425b44b98cd212e2259c66909650e1602e83848b3b199c2ce465d8c56197232dc62b0cb512ee33484ba805b0e4c0164793807e40d211ec05b04791d760098c1c8e2b004c60b470780263052373c01318251b7e0098c108d9f004c60746cd8026300a365c01318011af60098bfa8d67004c5fb469f80262fd22e3c01317f90e6e0098c1a872b46ac031437b84b208421a0c53d00550ce638f818d8f821c520c1c3dd0a2106060c18687030105260cc814922ea06ea0a4c19900aa1a7a089c363021d028e33c8687067501ae1a0867b067100b603086170c1600b40308113214e42a4146831321761c1c00d807121aa06340d691ad192e0964035801301462fea089c6170c16044c16d41458e761d72089c061051a0c848b9830e8147004c5fe8bff204630045fa80e3006e057405f8077028e1aec3ec86e680c3044c6798061022633ba030d197028a04ec30b860b02260b640a4866f00c219d419d80a30eb619a40d190e30ce619c430a86bd0d9a0f8c80c85c6822701841ca80a3a32e018466a806119b2051430b860b05be19bc33a8061067e044c638813b02920dec038839b18aa067436580a701761acc05146cb828a01843ad86cf20611ace1bd866902ae03740ce86cb0f921b7c359475b802630123aac0df022101868cb80608e9f0334154474b85c20aa239bc1ab0d8901860a2866900c2068c0ab80250e0f199c8cf46cd8d9a044a35ec6bd18ad1b6e0098c0880c305140308013181619d433986690cce325c1448257004a05540c5812119dd01860a286170c160b7c03080d30cea19cc3348667192e0a2412b802502aa062c8c782a88d9f00f433a86730cd24642366c39915551af61628cba86f7014c02a8c5280c304ec0a480130cd2300c6088bff17f60154141807103260b140308c1d07e645a48d68c9704b230045fa80bf006e050c1cc8ac480c301c402a80130cce0a3c35e8c1300c20f9c05186cb0f921c1c1bd9119045d0dee147837a828b465c0a246c783ca085a1a2c0a30d9a1ee43c984d4828b0d140a28c6e868b0d140a28cd4868b05141a2839519a5127e24f900e872b004c0938c04868b05141a283948d3f)) (q (ReplayFast.packedGroup 6 0x318603c8c6101fd1fbe02c806d00e21fbc6a183d51b6d48e602c8dbe9ae301646b84d8f80b2363a8e4c5b1239148de35790d906f148d601180170a9a0dc2919c5bd0d11376602e80591bb20e247f35231889a16a484e422790d61abc113830498ab0abc62a522f8e3648b639f831aa457017402d8f62a453017402d8059070e0e346ce522780b63d92912c23f1b5d43068609223a3520af2910c63b243f017421c8474a43b325c7d2521b892243e405880ad00ba13a431d844108e9486618a92108433005c01085bb0b7e0862862c2f32189485e38d82bea42b037c8635213899a133c1b65211815e0294154520f89861a22906d1852301482e02d80591baa3e0c11f8f5ea413016c7b04f3d847e3cf2903c52f0af5481600b8021042d480e05880a508590ece35a875107120eca900c5990b3615d28ffd091063147f60f082850455309e20f8c270ed947ee2058384a3f30f548fbc34d076947d60f7823486b7110c1ad861ea3e702941a6804b00550e8e26083a30a4130b60cb80e302b630b28f8cd1f0c9947be0ba90bca3db0bcc0c38cc923d703940ab51e9838e47723c1c05903b604c20b3c78302cd479e21c91e58c86187a831c68f20c5478e2948542a3c3190c8ed51df8bde17c48c351dd8992147a8edc44109660dcc23c51d98be219228ebc1a521c509b6298826d0b3942ae2a9804d215547562d9807523a71f143b183caa3a3190c237505ba0ee1e8c82d82bea39f19e433b83a507c52fd65fa87ae8b27170c2958592a39b011c04b51938c52464a8e5c1f70c521a8483b82bca39308042a351c5882a17828e0d0ed09ed46f6246916ca373076c1a151b783b60cf272cc4cf07c5392e2d6879e9bc73964725815d1bc530f661e81bea35b0afc8d5c7230fae191a8d4c7a50e3d469615782bea33f07f48cdc2af2261416626290589bbf39540ae8ddea32707ac4c651918f9a463e38d898ca31b18d4897c623225d38fe24385229a5f188c23f87e30d421de46974e3d8866113a6eece3d1bba057471f5187889e0afc8c2c7230ef545fe26984a28abf157c30f517d8f7e1f128bdc2e522d9455e3e287a50a853b76297861e9cb7345c2ca45e58f8a1a9c2f24e078cca1e7a6fbc66522ad37966f28df6859718d41654de59bca396c0af8e069bef37dc76e4e4d8e46393286ec34721b91aae3e6877308990b2e16586470d561f5a8bcc2b1210945de22084b8a2eb00bc03291a70f9145ce219918122df1c843bc8450a2db18ec32d4dcf9b9e1a828b5d09d089945a63d0879f0be615128b3c63b09221a3432d4e4d8fae19226fbce4d02c237da6f2c15b02ba3792707c15f1c1d459614881ed046d458e0238092a2bf10e42398475081240728abc5a70fba455689c82e8a2a307cc0fa861ea297079411b5141a1620bcc048513f869e10e41b6513b80aa0784349513387e60d1c2ac837ea25301c41f88304a24b06a40a7512181ae069405c511b86620a8a88cc0d7222f069c05c511585120a92889c3fd0851443e1448265221b079c12743099e3a3e247d581a5051a0c9c18450c18b524302885c433094540262a390090c9144262948544a20f178c87dc6a70fa51b0e3618378a1f3017423b50f5805e0f0403c50ef88664042876c79d0fc543a606283e7218d439e00d80190575438e14980b8a1c313ac24250dd8d2e1ac2863c053218d436e0268bf0a1a7013401550d18a72190430f472b816e02ac395823686e7100c1b950cf832243ec08b42ab819a024a151c2ab01520a8a865d0770e814316267808d031543062938544a17f1a3434450bd81ca053a85dc5af079109b614a826ca16f1224832449389264192215c0cf08550dce1a9838486d70dac00e8372a16b1f1435385e8a163033c04950ad808e0f54855c34d06d942a61578723057942763bc87e2a0cb12fc21d845ea0b717ec2a150598872121c22f504b8b561a82823c64308f11eb63e287ad0b2d410621c845ea07b0eac659503b8e5e41dc8c050378c860b62819c5310b39408e26083ab0965406e37887e2a033190c2458472a01f14d40154ff58f0e373e3ba844e9a670a4c1874d2f8f9e113c2f78646878f105c2d583c69a5b14d4299802a9a5317c43234d2388fe1132690c4410969347e301831883a7121c28e41c783a6071c05c4d1d8212117a68dc0f902d1345e3d687c49a2b19b42f586469a271f74688c2b122720bb23c4c7630f11343615882ec9a0f079c1284cf380e233ca681d0a50c8d3406037806d0372059a679c5290b2d33c621984a699df0a4c8b54ce9819602e2671c0190421337626084b899b3011c0484cd78092085a63dc0d918f5334e01a8053017e334c3aa8cd5840e1aea669c16100ed333e29b859c999313240c546c38d860192663c4bd098e054400c8090998b00ec048452189ca1104259451b8a4219e428d4c6780ee319c0de4cc381a633060209030997b067416281109967110425e84dd096532c607281a302da053a656c14f02a603b42594cab854a32a605b8428868314fc1a04357899a1a221aac35706aa187a653c51508493296600836c993b05f464e8ca1866e0cbc3444c9d82f6144415482ab016e02342154c9b87fa0e12611c27b18450a9e18f82a68453078443590bd0451325e06d82a8992b0fac1824c938a9e1632647c32b0d1132268d38078990f) (q (ReplayFast.packedGroup 6 0x1ac489387c900f209647cdc15905e938b6284805d1fce3edc1c68fe31c5a047428e4509815e01743478fed24be142464b8f9aa4bf01749088f97071a3e627f6c68f015e0e241c58fed0a1248769088fa09fdb48747f6470b854e3a24432805d00b21c2c91a925f24ba1a3c9088da8a4bf48d492f925924b6016434792111b5d497e91a8059070e497434792111b59497692c925b823a148a92cc023002e1174928c4c706d948d602e80591b6a36ec1c38db88e173a2415390f900b2142c09b80b1014a1c2c2144e97829e35ea6d5c4dd202d1ee61958c968227007c00b80210f72335c17981128e173a2415390f907b2119c3858dab015e029415480591b6136ae02c8fe9204e0cac6d8470b88ce0f641ed83cd1d12219415390f90a1602b402e805b00b23a5c7f49027063a0cac8f78da71b5236646c18d671b5635046ba83ef017e1c2a7f4c0591fd21d6a914c2ef04fd48160c881be9e4b39348d24e9790ca119c1ec8e89054e43e41e68e97204e3c941b191aba4a248842c14f25815e007c00b8021021e0bcc1274e97815e02b418780609c5b008c00b83d708ba0db227ec3d908510a9e744886500b238b4153850309f90a9e716886500b20a9c27ec1251b790a9e4328e891c5a3a5c05780a500b6016428384fd0a0a3c9409284950db6366c6b48c071b0a3ef434492051aee038c8d582831b66369413382a6a3570164011801706da0efc3f780c71ad206441f490c6a0db02bc05282a49fd302c402d80590046440c7f2c02d0dbd3c96716805920da219274bce2d1d2e2192716c0131d122194230805b0046005c71685030a0e13f42828f250186049424a83711f7a18b43449205185e3afc77a8f7101c63f1460b8d571ea130be00b80c300ba016c00f83891d7a3ee47b68191182e3d3c43586b50df630bc0de4fcda35646027dec023002e0dc42dd836c9e4b01740928e919e420e2478e4e2d9c5a049408f8f249c5b017471681251f6d38b61c48fcd0a1e144c24380c30026016c0278023002e0dc41b6862d0b760efc1e683db0d1204949028ef91eea3b0c7de8e2d01c6065c7484fcd824a3f0a76fc23f1ea13a5e02e8059024a36d2747c5f1057d3a26230885e9ccb1f3438d91a49bb30b147e64d5180ba016c7be92291ef5312e7f2838d1fd12196230886500ba01646ac8d511d0a0e346258dd900ba01646ac8e8b00b639a460b8edf1cc5312e432805d00b235646a88e851d160e3474380c518963a24720805b1cd21acc2308023002e141c27e85051cba064424a8c17246a0dc473186890a8200cc0f0823f10d61ac435a86ff0df6082c0de81bf04b2056418a82f49abb017402c8d59071a3a1c0118017186d354602e88651d1235449014865816202944328389071635747498e8f18623a5a6aec86508c23574901838924b24154732525980b639ac76fc23f10153576432838b07123572748c3ef1ac3057476f4d5d9aba123c7484d5da0b2016c26e8d511c8639ac7468c170a0e39949218e5f1ca2030c0718d57982221aa6a8c0590a06142c098486588c201646b088650fe2016c6a88d4b1aaa02bc056804f1aa6480c6ae83e9070e357c0958d4f018e49148678d5705860c4a432c05910ca46fe24781309aa7016402d8d51015e02941418d57237e354a432c5070a16357c1c38d5c88c30164275841908c2219492bd2031ab9494e3a8911d20ba447c004914290cb13ac23084190162029402e805910ca10b46e452498a52168c2a2486588c202c4052842d10c9375e29785529ba71864306847490cb106490d80b1015e016c02c8d9f2492374c241925310ca15642ed8dd6a493016420c906d824a36e27f0c0af014a16342de82a4901b12bc274446188c2492409284191fc20e2c836880ca49f149c2a14f5d85060012406cfe10716493c9248419243602c4052805b004210b47c092551eba08fc40652558a9e335a7f0d21b1fc2120c4374fe188323f82929c48308fa2144928c63f243d3f8605880a500ba3f82927c419249e49427f0c42d1fc1494605880a500ba10b47f2524f87164924230841901620294092842d1fdd492620c80b1014a4924926c42d1d1d15f638d82c08af315f43068578a493106405880a500ba49242168e84a497132c820524988320e2c901924924361632924c05b1cd6486c2a78e65047e2034836d06d0c99119e01180170c5e18b41b84461883202c40528461085a39e2230c461023e106405880a508ce017420c80b1014a0e2c92447159f960e2c7dc446180b2118409b4467885a3f02230c4190e2a016c011801f002e0084245920319ea3f0c7b88ebf1e423f142338461018606441b88c170a923d4430f886b0d5e081c08b82c30575305e0118017182d482679e9208a49310b47d95205803e005c0ba810ea0ab153c90242158a9e09dc10a4edf80da00bc03c86bf0d76451487e830500c608840884c6182c231826fccdf91dbe057c7044df982c2056c6fc4dd9816201642458dd90262419482a52478756167213cc279054149161628283219d1a8e351837e989331241bf439d868e0e72864c1972191490e056801f02ad490605780ad247f0c741884715816202b402c866909d21c526b9c7cd1a9b1c6c15e4d3d9a76353c69b815d1a9934ee69d8d3d02be35ca69dc16102b634ea91ec2090b62151a91dc54d06dd) (ReplayFast.packedGroup 6 0xccc13c4bed8a1e13ac02c805d1ad6064460686cf037a30bc0b088131a89023e275805900ba35ac0c880df228643f437c86e50e76303436780ad014a007c00b80c7037a30bc0ac816102b635146bd8091011e054466385bf09361a242828dcd07d61352426c05900ba35ac0028db5065a361c0c880df228643f437c92031b92031c20c81bd02b205846a2805900ba029400b808f04d236a219ac161066920de052801723751fee01a8335817e01e2196c05d00b205ec0958dca82f702b40528023002e11ec0bd844b08fa12041b687fb17da0cb426381dd05ca2172196cfbd00b2017460686cf065a1a2419a903f0a1a43e2196c05900ba02b400f832d18c23a5c02c805d1ad6037c8a186dd224e008c00b836d077e029441b8d4504e2023a41bc03502be01fc12c82f48ff705ec2258023002e0db42678fbd00ba016460686cf191e36a20bdc05900ba11ec07880ad003e32f45fe8d4502f635ec0a8816f026105ee02c805d01e232f45fe8d4508f6029400b817b01221fec925884d028220da3fdd24b0ff52fb602c919c82f7016402e8d6b01be065c8a186dd0daa2ff46a2847b01e2056407f80391b2e05ec098417d899a41020bdc0a504fa016402e8c0d0d9e02bc0be817b0d120cd45f68da897fb016402e8d6b01be490c6bd819717fa31a265ec47b00ba419423b84dd2436213e427848310a131a601a815f01fd318602c805d1ad602b400f81971af605c40a74c378046005c2629250985f016402e8d6b0322037c02d8d9d015e02b40278c2f037a1be487e8755197a0b0c91f8dc0985f02b402e8059003e05640ad8e96905700d405f8c609027144c34483dd816202941ee84288fcf135439d86e48d6730dc21340059026008c00b8005044f122c1b64005844e204c0928813091e001226ccfe1191d001626c80590d6600143f383f5044e119c4098c2f18d2480c721819f105637a41ef83e1191e39ba415c0590d66119c90186571cde3f844158c8fa4220cce1998c8e9057016c7358e43077e02b4027801f099e130409581511cbe20ac7284c69816202949264c2f80b2495a26cc0050fce0fd4113881300b20e2426c84f10256353a26cc059185e107426c4c2f80da01c469b83d51ab5136602c8d531a96067c02784d90da11f9e1138813000a01746178c691d0a106402e80591ab23a2c6aa86571c82067c1f580c500b639a402787e71a4a447c8a2858d0a9e393a3f3c05d00b235647458d5507d6390402d8e690046005c6b08e5d1bce0dbc6ae854f0fe2398c11f87e69bcf017472080591ab235540cf80c500b639a4269804f098238cc6f383d51d0612cc894843b0d5e305c727c86b1cc538ce02e8e4100b235646aa819f07d60314027806d081e1bec0df92191cd9358624d805d00b235646aa8e41033e0fac062804f1ac20d12716c73b09a93586052805d002e01b4038806f1bce3a0c727816f07aa02426aac05b00ba39a41418e6d1cfe0c849084d258162017403680711bce47e47414c69844e049440946a98d521932617c2271026001490181250a1e017428a8023002e397461b805900ba356472080c3033e016c73484eb09a602b402783bf079a0f6c7418de707e200bc4158e4f195a0564634482b818620aa113c22710262afe247920290cb145490142279026017402c822708b6355473b83891cf1089e02c8813000a016c027886507ea2afc73c8db91d7e3dc40cf8fc5182e047c7a88f21006608fc06180630d5e436410381170fa20024008822706fd2afe002886500b2204c1c48d55023e3614278848f10bd136639d84d890cb204c002805d1cee3ecc08f8f1d09e2016402e8db5185e3c72415c0e31ac1204e00284d321f11fd63249097057d1ee63478689065a1472385c05d246a1426284838b0dff0e247e045099f6a11861c68fb2854f016408982a7070e3752089c38b02250a9e02c8dda82270e247f74005815e219474482a70e16142400283890716496408984611f8240bc29144618716496423385090026016427e86890fea04dc05787b882271c2c002838b0712219474482a70a12044c92d8fc082270a9c385800507163e9c74482a70e1600141c581131d6e219474482a70e1600141c587f508c202b402d8023002e00847b38f1524aa030c0c88f47006608fc0f0886b0d621ad437f86fb037a06fc18a8f9b04b2082c8f785411dda0dbc0ae83db1c3d1fd6285811d1f911d2e2d8820909ff0b0413ad1a90a8d044e23385090226004c27e868882270e2c1c480131fde3494344854d23563ef2002c8651d120a9c385850900ba0014089838d24ba3eca089c05d24ba3ed2002ce8910ca0a9c3858e2d0a16016409b870b1d1221941538e2d0a1613fc2848013014a01740118017157e3cc47668d19018606443a584fd0d12044c1b69141021238cc00292411fa1001602e8ecd0322030c02d8f7f05060b14002882b0fea08fc7ce80751eb609d4409411380ba3b3402d8f7f24823f441418005047e044c7ad44fd8162029427e474b80ba3e7405780a50e953f9e11f82289fc7190c8af4abf814a02c421483bf1d122194153870b1c5a142c27f85090042119c92a83d907b6004c34480ad00ba016c7f1831d065647bc7c88f631d663c4470c8f411dd60b14061802f047e2afa7f1c05d00b648447b18f111c323d04061802f10d6))))) (q (q (q (ReplayFast.packedGroup 6 0x11dc197836d20ca13a219bc08f04320e1c19b8005000230dc27e85090d16148c02c80af205e36b2284c05901e204c40e890590ffe214407c882489fb086400280f10902416442a4337800a0864078832d865a202c05880a5084e0cbe925921b109e11f4240885c865b03c44094219800a03c402c813100020164057902f1b5d085618d84fb0f3a1d1208cc60f0c3a0b7a000c00500b2005c01081192472369400080350072350c10a8d9480030cbc1df800100b204640028d6901be0cb43858db9011e369410c86dd224e30ac91c805b1b36301c36d80af014a013c2458fbd182e36540f08697068e36dc1e883d51942350c0608c3f00f50cbe02c8119000a35a406f832d0e16369410c86dd0daa30ac91c8c070db6008c00b836d06de112c22c854d0a9e32846ca803901fe056424a903e8003086436e86d5023201640028d6901be01b400087ef1a860efc62d427b877e0db210ccc2b023201641968db90e1600146b480df022236f4283841910bd060e0c88c090669046608c80c3017a023c1c480590db608647c58e1703063c3a10cc119018602f4047838b0162029410c8429085a0f6c70285151c55086602e808f0712046405e8e2901863a4467a80590db6086210fc0a50046005c1b7809318b6150412c86d90e06082a10ec023002e0f7c63a4219815e029400b82a9054a073c19b832f04f602441ef86888233023c1c4805b043204647b88fc510d641547a84119800a00c410c806300b21b6c08c821d20aa482210ec4fd08ce02c405780a5192e10a421682a507ae418a08cc0b1014a017401180170e2a04647df83cd0d6504660478219000a016c7bb8f8f10d63d5476280df00ba1c540188063009e01c41f7834702321b744328f270eaa06446068221223d0466762805b1eee02bc052804f0d2e087c10e811904ca06440ce82a11e4e0c9c7d84219811e0e240028031016202bc052805d00421abc3588749224e086438a8fc51856145421383bf079a0f6c7df8e2f07de0d1c1cf807b0b1e096412842198d620cb410c8005011e0e2475f80df0daa449c01880ad0046007c00b87ed06da316c2258e2901fe31a40ac85088fdb02b400f83bf07aa38a403c815902be14260a78ef48433001404783891d7e037c02d8f710e161ac436a86af0062008c00b8fbb00e20d1c89d8f51182e153c225845906de03fc0ac883704320f8a196cc2f18550c260c8822981be450a088c19f2285023e02e82291f72142402e8229011e016c7b6832d002e00844328fb3018a0444357886b17e23d3a088c229011e001402e8ebd01be0cb428488651f66031441685071f6e067c1f587ed05ee06c4103811105860c223f6c05d1d7a016c7b6804f05aa3eac14182c50fda0462416c22900ba0cb475e850910ca3ecc23d805b1eda486c20c885d10820bdc16282d51059210602e8f8903623eac19391f11081201e301864c8a13023c02e8229065a300c2844229865a023c00280f10162029402e8023002e201c6488f99071a3e5c7ce8cbf00ba016436781831c3202f402d8f63077e08a4358886b20aa3d02114c0bd00ba3acc02d8f630062007c893807920aa05640af8bed1e823bac6308229224a0b147c84c5b814a008c00b809106da056462d4cbf884e41641b6418388ce02c4052801703060f6c8a04c9182560cb2617c8651807480c405c50b21f1201e19892108daf06747ae4395815a02942678c02865b023c002805d00b60e5478e8f0b1e220cb4836827b0dae09dc781823f014a005c048805d1922016436780b1191e201c26484271016104c79746d7a0da09ec02e8c9100b21b3c1ef8c8e865b017475280df00b63c2c0188023002e382405e8c2f0dae1afc03b807904b20efc1968f0310d61ac436a8cbe8daf30bc02e8e09017a3a9406f805b1e1600c48a286d710d603fc781844b182e3cc2617c05d015a007c0ac814f1bf10f762d4866c872b01741ee8c2f072a331c0c88eb2998f01747cb808f000a030c0188419037a1be48a286d700c62fb402e8f9d1d66305c06f8c5b889603fa1cacc2b1a6e1064047838d198e30bc00280c3006203c405780a50046005c62d80df03220e5419081bd0df20a8436b90c5197f03fc225836c872b00140478c2f1a6e0f746638cbf071a316c06f9219072932fe02e80590d9e016c01180171aa232fc6a28f7e98b7017402c86cf0046005c62d8ecb1d9a351632b921309b10e56061803100ba06448c581bb072a0b1437c823f1fa21b5c7ab80ff0896305a69bcc2f07ba023c002805d00b63ecc7bd8ec901be484418a83211bb2462a692c4cd06d9331e61783dd000a03c402c8131011e0014663848f0ff9331e02e8ec900b63dec0618017004230444358f5904ca0842608c0df182130be00f8159015a00140a78c2e997b008c00b84c118eb11641b64c6180ba007c14191251f2130be0ad815900ba016436780a5002e31d46fc8ef301220f7c1f08c8f1dd51ff620c87fc985700140788059025d0f7605880a507ba10b2606d0fd01be1d5410f869897fb037c3e84bed80ba48ac426c23f1e81204e02c813087bb00140788059237d0cb600b8c2a84f302bc0528333054105ee6598150811f017402c86cf000a02bc0528c0d1b6a35ac06f817b1b960cb46c38191228643f437c884d011e37242878bed017e35146d4881307ba) (ReplayFast.packedGroup 6 0x29ca412c5a90b4229aa40cc0c5184d205e26491ec902702fc63347eb8cca1faa1d9c0c50765203606181bc9017122c7f145dd8b521772136c68504d9202631791e689b70a3489041a18342136a3f0c02f0fc102960d580a4900b06ac1bd4335806a0cd22c9c5a10b251ffe0d38c7a8ffb033c611475580a61d523e4c0bd0f911ed600987b48da701bc333866900e231e48348c77232e31b46458c830c26182c36947fb8cd20554013866702a602d41de81a900c11fc62da90328fdf122491047ed8d1646f23dbc2e522cd1ece148900c8f0701bc6864767881a1c5e14a80b88da715642bf88668d27105c27a42619052167c34986d30b7216d4038806d04c20f22369c6d310d909863b3871700da206c13088628e93123c38ac1db0a39098610482608e1703c416046d983aa4772369c59f0da61b64679870a8e27079411a470b903616f443146d98b3e19843148d168da71984314806d200a097a349c6930b76212a349c8630b3e1b4c34985b90b7e212467985290f661e8c2ee88088da7167c036820904c21ace38990770e2e18a415e85f70cd91a4e2cf88170b6e206467985290f661e8c40285dd840a15122ebd0210a311756145823a8a2b009400c82168a2716a42a1450f8a6216d42a945098bd243ec32644fd8c3a0b6a26cc1ad09d1119e2d085ab0b522e4a1f0c5ad13d10cde19b8e0f1dc10f5e262845e87a72dec2e18b7c87531904297857486ef034c1544113822637543db8dda8227044c62540ff805e03fa196c0c919890a9e21d84b4844f06ac85e421f81820fb40a1421d8c3e300410cc53b0055060e2b291fa828b07b483840ff817a304a058c84d1ec50296202880c811f16dc29e83a90b39005600a808f111a081444a408f83fa0804456401590e6221c1048874800b175405b85d6800300140478015000202941c58389043e3b42052c05901e235bc1c3832d1ad9000602c80150002023c24780ff014a04ac6b240a581620294216838902563a9a07fc48f00b2005435e8001011e00140c180310712119c11380ff028a480c769865704310516260924307ae132c1df805b1d623b4c6f78e9f07a2305c036833501c23b3c0a28eac81ff089c10e80b1014a10b4233838900b21af41f080fe844f119c1c480590d7a02c40528023002e109c769836d0cae116410cc4d91d69060e0d88183091e005400280f10162029402c8023002e086469c8161044e109c6b6836d0ffa11640c54227800a005402c82191a7205840d88183091e03c405880a5044a1ff42168d6c844b133c0c5421980b200545fc86bd000208746b8865709b2359a0c1c001091e0054047818300b200540008d670d0e1a0434280590d7a323a0c1c6870d021a1402c86bd0712480c07fcc8f1d69013e218844c804303c482c401584320014000808f00b2008c00b812b0042089c07f801500e6013c61b8459197a0db492184cf1a761ff20a2c6bb068e44ea027c005011e08640008021044e03fc00a80730822122c011801706da3ef41f14015800208640108227054e119c02d8059002a34fc6d1821d0cae13646cc40158432123c047800500020864010822701fe0fa4095847b01be013c2458491002a0644063841922861fc442e90fd248a1be40df86a50c990056011801706da0efc1f480df016202bc02c804f1b12363c0388347182e360401c81e1002a470c0a2913306fe0e7c6c885550b1e177207fc12b01be016c02c804f0046005c1bb806d006a2afc6e88d9f1b160fbc1a3819102c202fc0c183bf06da112c07f92150da6081c34982250ea90e5687684fa830700d406f818286ef2afc153846700b2352410e8dad1baa195c26c42278432008c00b8227004602c4881846700020f441e98c8f04320084000812b00b2360c1ea83bf004201641bb8d4086f712bc0a843778322001406f816118121fea197c6070c0211e213cc50f04f10a9e05780ad229e018213cc5130d1108ae0c88c3c8043008410fcabf043100860478389000a004c10c80010256016c23382a7043e00841158f830cae0e52115c0c30712119c11582790cae3044009886b065d09e606183890062037c9058c5c84570e242338013014a415413e8fa304ee09e2010c3890456008482a8e38804305840618031002e00845fe86dd224e0dec03b422b871200c406f805b09fa0ddc7c1822b1ebd13f6061838900b638546ab8e1086ef195c1c4846700260ddc1cac4d9244d0dde32b838908ce00c400980df04560cbe26c8f44843f0e24233803101be016c7868f35043e383482a822b1e09087e10f90551e09087e02d8f0d0062004c11f81e1043e0f846478f128457078411f806d017a21ac3578207216644ec8a18377014208aa153c005011e000410c8389006204ac06f805b009e008c00b82a71e1a3cd422c821d182e0db47068f0507a201b405e886b03c2437479942a7811e0e2410c800501be116410e87d10046005c1b683bf018600c402d86dd20ba449c35a833500c6385471c823f182e384210cc005011e03c410c838b07120a9c197878324390cbe00280f100b20cbc098433782c2056c6ff432f90160a9e04782190716119c0028389002600040788059243604c490182a7066e0cbc26c8fa0866f0cc47d0432f815a0294011801703ba0e546924219800a03c410c8337016202b402e8023002e)) (q (ReplayFast.packedGroup 6 0x111415c861e820b133421e802b020a117a82dc18b0312070c0ab5033947640ca82acd9508ee110c1c250498c860b6a81fcb13131a296255bc08d1cb11eb631487ac9487290c55b503396fe2ef423e8bdca01f074428d4f3d9ec23cf46d2500d85763002804cab916263fdc5a44fff8992331a7f6c5ab15f532f607380e90c3d07360e68cbc9fcf06941874fe3898612ca540c2b1055e2a02056c0ad061e0b5240bc1c70172020440b4fe1889212d27edc48114b13f5e27184789f9316ac85a4fbf8b5629427dec5ab225d3ede20391f6983f16e433384c920c50e868228c1f074241227d8c63f0aed09d613a82bc9f3702a405383109f3319845dd44238362398a210c423084202e27cbc2af1aaa11ec7a0845e9eff11fc52c4e798cc239e2727ce4f0a89086629c82189ec71dc42274d138c4a344a7add22324913d6635087a320ee17ee15e85fb0a8930a60268c289eaf189480a4f4fa0fe442a044c08904493d060788e7e9b5f08246d74f35a3521772799c489208136be6d789ac9b5312246d490409c8316847204f3188320272795c2051e553cbe0fe89949e5b0b8c32d4dd18cc23742795cd8723524422794cf290631027604e85e89793198c3308bc89e53432c15f4f118a5618dc2e182230ab53c3e1cc83c49e1b13b41e24f0b88e611d420484e89e0b10541e24f038d4e1d0a779c4311a913b868d985529dbb105c2f447bb8f2a1eea769c67706853b4623f91c09d9f19845f54ecd880a0eda765c6610f3d3b261578e7e9d7f079c1284777889a1d8c3bb4ebd82760602759c77316513ac600d802906d92f0e331866117853ab62f78d969b3b18b46ce4c6d890631b2734c6611cd1345668a8723057a17dc2f88d029d4f17dc15e4a658b5a383251dca3b1766120c5b743e18b420f82521cacd08fa2a7a51dc47f09022dda355c6ab0c9920de41b8a4314ca11f452b48379d4e20dc2418a3a9d4f28fc2408a529d4b2abc2408a9c9d3f18d43198ad89d2f105c20c8a388b2b14ac2e185948bc3105c2f04e9194d6187a424c62310913a3e7478fd709e63cb2747c4ef09da3ca2745cf2b1faa13c47ed4e8980e243a2742c1cd031603240984e8385063f9a73fc629210934563eb8d1484a30a241284e798fba41fc7ff4bfb882e2fea72fc5a11cbd213e42784a28cbb160432e49e18b4227826e6c1091b9939de0028fc69cdb07f415e4e6b8c6a1922734c66317a139960fe8d869aab18d46aa4dc98cc6372266dccdb2169398e3cf922c9cbf16b44ff49e18b5616b44f04e5d8c6a2b6a1ddc34d0775302660485eb0bee46b26a6d00b0f9a17ec6a64e51841216b4804923d1c9f17c49114e43837213da720c9ff0b622f8a71cc6290dde1bcc83b866d0bee0afa719c6410a76187a70cc209040a24da70bc6610d4130263118c089c1f104c27a4e0d8c46340a301c1b90c0538268328dff869a37e6025836e9bdf03c48d24de983fa264a604cd550d4217c46044da981e236a49244de78c7e08726bdc6291af5376e314879e8d4b1a943244dd98b621e7a6eac20518a924c610482051261374682691e29b9b073c0c54d2f81f234ba6dec7231b79372e02683709b9310cc6cb4dc1a0ee36f62f882bc8793057c1e4416b80ea05aa6dbc47f158d26160fe89849b5f081449c45ff855e18dc2ff4a0f8c66283a6d6c55306ce403a6d4d1a905811f7e24887de9b4711048e84d9d8c863b726cbc62722d5353e6a7864a9b2b190c2394d9183620c6a6c7c6330c91362e23f8d549b1308246c3c2af057936066b98bd69af742a43364d7388fe35c607c88509adb06e46024d6988fe21468ef88509acb17f42284d61819e02426aec3fb076d356e39087230ef219b42fa84509ab303e46abc84f08a135563148d029aa742742294d5186a6100c1db4d4f855e35ca6a5c52f1a9318fc30f4d45a3020afc1578a82950b0abc5424d43816a0c426a0d05b0d41308e1778c229a7f188c3128a6c9a7732c428e48458002211269cc1411a1934de012802704ae02dc1de4c7b816602d463d4d2583520c3a691c0f12301345e09d8d0c9a2716a44244cf5804a055a679c1b10631331e315868b0d113316221802a997f46bc3234cbd838602e2648c7cd0ee6348a237c63f08dd31d631f857e8f8f198429586330f8e31d2647c665191718a48bc4c83880e0a5463d41f583ea079c2a94c7b84ae00a41de4b7388fe12045b948518c8e1f3438d877310a131e606c842c98ef35cc3264c758f9a1922636c7cd0c9931a63cf86a10f9a41dc747864898cf16042978c3e8a4f149c630c5a922ad317607c82c098b742742284c4b88320e5261fc6390ae930f683b82c08afb15f43e64c2f81f230ba61bc4450c3d30be0dc922f2349180e18d86030c9130ae00e8216984f0a7c13f4c238c5642fa60bcd0d210e2632609c5c3177121962d08864982339943254c0d9a3e192a604d077057d301e311862714ad300e0d180b897fb17ec1764bf9a0ee46925f8c053219d2fb623e847f11e92e4e31d861e957f0a241544a6b8c7e162a44ad07905811fe600087f8911b114c8c282c08a5318942944873883217a2433c1b902c9219620c90b490bb039408745298cc2168c2944851889e213e2fe82be8f5b199468945298a521eb2426c5a917c12126852864c908318d4509483788fa11fc521482d8cc2) (q (ReplayFast.packedGroup 6 0x6444354cd786960174025802b0d7a4952435d14301c6171c92a47b3898a1a3c0d8905908b614746d58522829307a466b40b1817e1ecc8d980b11d563cfc77181491e7102c605f80b11b4e35d46b381491b3102c601b927700c621ac058838b1ecd0cae178818685cb4544127422b880a12bc8fb41d3880a47da000c00120b105ee24d8150800349a4000845b02f60c740e9417b898a1a3c0d8845b0a3a0564113862f24e605ec05f926902ba171c000804b062a13ac34483d9045606440df86f921fa0f640d683ff022e0b0c18980a9085108ae6b1834b24763a8a000d2690002416422d81d3836204da000c1b10d1e13140e9905902b2089c0ac868f036218bc262927302f649a40ae85c707fe0cac19f804b08ae0bbc342850300020c542758d7f05ca0d84727822b1d36338c2a98d771d3b14bc80f4e9b8d0a171c01585350aa607a48308eea845713ac18a926902b205740bd92730a0618bc262868f0b8e0ffc1958d7f05ca393c1b0804b0002152474e822b20c232f474d4e9da4d205640ae927302f6140c31784c50d1e171c1ff832b1afe0b9472783610096000406e8e9b8056057493481590b8e18bc92a8eea9c9f3bb41c58d749aef037411542e580960dbc1a582e51dd616346bb4d7f8d1e18bc262927324d205640ae85c707fe0cac1b182e50b1a3bba6bbceff071635fa115c0bf0456358e6b18ea107163a72195c32b18fd171e3fd85c698ff1a241ec8c7e82f7416422d815d017e49a4275844b02f635dc6b18ea124ee393c35a4d7783621a3c6bb86851d36416419f815901ca449274dd05908b649cc6bb83d9098a1a3c0d8851d1af30ffc63f417b8362416422d815924d20c54275844b1af20394262868f0a3a20140d5817a9af306440ae80bf1af2426a727c781090935de34784c5017e49a40ae81b120b2116c28e81590c5e089c2e38689062a13ac2258d7724ee1ad437d8781037e064c0c88e9b090a05647274e9b863a3a6a6bbc68f098a02fc934815d0362416422d851d02b218bc11385c70d120c54275844b1afa35dc0c98d79837e1be43bf84849aef35e418e8d76a4ef00bc032509b817e35f4750802f0322426c0df5275814e02d42145273836249c63478e3f898a38fa935c01924d549be15a82eaa4db06ac0a7526b804e0dba806c029004e4032934c1b10d1e131424a9267a13e148a932c15d006e01e2747c2f30b723ffa745c68b0a4531460638c5098df3a3c74542918a5e16042a941ed83da0a4411a469d870e31ba166c2cd24ca014c34e4e7b87563372727c16102ba39ec1138ef69a9b35342f68e4e9a9b353432452218d164882932c2c9059a06748a15263880a0ed2930c61d0c2211ca0e4c1c9060e01aa92fc3b1096549762228474a4b70b840e7806a88570f3c2155081a102128a92cc5a10b5625f292bc1a3029d4956236846b22a1494e2b5901ca4a3067c114414787de0d1c1bc40e181c2063c0a3480d89de0654406524d866a33543aa52498b3231f2920d2410e7d0a9e25f82a697eb16ac5fa524585f2451a68ec4cd1a39490e2cc83b6a4831cb48a3523f81f246928a3c2b105d5426e8a38064885f120c217909aa1f743ec3245239856a0be41645235895216721d9c3e90765488631d92208db31a3c36c4c838b32320a8ddc4bd23753f862618fe0a3bf16f48ef4d3f8c5234fa90dc63d0d160b8c90d4c9d819e3272915c05324a51b0e1d9838920ba1f4400880030d85432603790c8a44f48bc8c04dd98c4a37626a9c6271aa545a63129168a4470a7c14e80b8a443123432c521d81f2460290dc4990cb54866025836ca42703648ae5079a0f246021ebc49507ad347e68f8648975f0a3c88c4715892a1c525b6cb7316da120c5d74b9d8b4216ac5ce521184fe0a7412b4c278102309a905c7b30afd3d766be8ee51df63ba4750823f1eb9482623a910908e5480e84290968193032404951f195ea12e27f1c4c31fc547be3218474a1ab435403051ed891e374a8f3c2f103aa33228f2c43308a1478e0d6830e9fc73f8c25c8521035602e254cc6410af5290e54c8a42887f10ec21f8156a3bf14d4106855283eb07d412b50eda1da2d9a8e8cf6b047e36ca5ffc64317fd46fe5298b2914b546f626e91bb02e214728ddc4dd1a4146ae49f84831289467626e851ca32f19943308b2ca317198c3328b1a986f18fc61b51798cf6062a67accf5049d45ae0ab8186a29f19a48a7516785f2284a8a7d08522813f860a68fe0a28311048f248698d1221a40c3513b8512093a770c5310aa601347704fe98352055a671c02519c5310e7f481870316430c0728c430096018457ac34d00552bc65788af509022c2a578c47f15e1430e01480250cd2055c86180b52267440c0304ea586b20ed254ccea509062a6238ec71d0579301e3148c06a093412481b9121852e08da884c409070943b659782f915b9414e2618449029a414c874cecd0971414e2618fe3096a0edc0a69052953f052c25a4a9995322a7423f8a9ea1bb16cc4bf50cf8c82421430f50cb92a6259c17c8972a17f07f460b424183fa0902578c48315e142a60fe898ca14b06b423b509d8152029c18750978c8630da770c5311dc1340e3118e9f1a05421615b9084815b016c05780ac981f011c60747c78c461f1a842c2b90055109e1ff8426a0e3104c27d506d8c86) (ReplayFast.packedGroup 6 0x4b8e3149014a01717cc80552e185e60612825c5f10bda2f1c8258bcb14be3cd64c882051e6a0af2879c443070211d284dc67b0d0e426a825c5eb0c462dc452f92e309022ea4970836320ee412c5c55097859e08c48798de1212e0e5a972c5a91d554b8e2f7864d0f9a1c6c3b992e1089a2ea2970d05901e2460458d52df898a148a96ec5eb10914b6e2b58372a22f101488b433b8cee1a1419d4fa98bbe3ea296cc5a917ad33f62df84288f67199c3d98cfca5af122c82052d581f2483422945958b421652969c1eb1cc94b4608090c4a59f08144c94ab78b7e2ada966c3d5077545e6178833ea16319e48bc4d5d879e42c400e8d5c992b031c64a52cb808e2bd2381c0cd04d244521d2c3a50d6f16dc6674235815208d21bec3fb06f9019e11f81e10066019c10587030d6d4ab60f782368e5740c439592ac801f0a2400752c987d206441c392c9001a4a92964c387032244f2370c0d908021b82963c34b03054b1621484c708594b0e2dc827ea2530654894514981b64522960c56d0ae6187a88fc3ed050e447a8aec41f077e40a426ac49b09a94526147915ca27b48ac1bc400b8506002a86dc56520391c268a8825686fb0f3421442c58dca470c1be422f83ca436a007c2650549002e0ce8053058a002c88f913d2292003c117400b8012002c38452bf8ad61cac1c250d380b2034c05c43979802434a0dfc397037d42f6055903080cf031403343f787ee0df21acc40506b10c0e18184788abf158c2af4de385e602040c54d1d88be347485e46bd8d7a378a95ec1fd14dd2d8e5b18b2b05f22b6295dcad516be0be4593446388d2118c30f52b9939a26ec17c89c4a56f192c56a52b594024ace4fa847f13d94ac65a388e901f228d281bd085206d2a7e2618a9ea55f1afc87e83088d8f18b436352ad803a0e1208bc191022d45d605e9174a557010c08752a98096043a953c62b05ce33ea952d0c7245600441bc52a38396146a7fac1cb0a3912ae0d584ab02a512862198ff509414a86075814ea53f2ae458982f9169125be49e893112dd4a7631d84890cb112a63328af887a30f4425481d2a537006c01483709acb03e46b28e7e9cf3169473c5299837242626a4c4391a9141f607c8e7e928f192c83e8ff6866f0cdc4a352978c46398a809c5bf20253b5e11a85769cab16b480a4e4780ea0f2a6efcddf1c8d38067008ed702be395294ac665252706e47315291a23a051a701c15f1c054a3e21c848708e94a360ae81bca517116c1b84dad8b7636b2944c37319360f8a943c029004e0aea795c5a31e553376013844719ba49b42595285819a0242940c6610b423832159c2b301e60afa939c62322f949562d485e29a9b30646a68d2aa34f469c3e452138712484c68c4d4d87123462191d25524e6049c91d8c19006249543158d4d24e64a0463280df250a34ac06280650d5e081c89281151a1e0b0c19182e6a50b180423d860708e611d42048c78a503353492a847b0c02181c23a8473081249cc093923b18320e3463c8d2aa29b45342bb527d81be0452116c1e1047e08b2939c62d0c56163467d4d4d8c5a18bc9408bb724fa4a049428d4d250249ca942c62d0c5e4a141028bb6a50b18bc4c45281a4fa49540e8862d01f24a04941c925040a222a940d25503a249f407c862d0a8e24928cdc635233549fe6608134a4fb18ac53a862f24f729642408a44a4ab11ec0789255026149e623f8a668f8308143e052738c5618bc5de52698186019292ac47b0c5a180431786070082302c23a523b8c5a18ac2c65239840a151e2d485470f4e1c8c75390509a9b16a46a6522983aa1472909c04d203140b68168146a4070f6c66c512da24e01e2892c19d045143ee06b827ea137072c271851c9ba3168c6e84d1f8c6a347a80cc62d0c5e302a79fc5af23a53ce632082de9dff16347d84241a33209021dec7950e310d5e31782f306ad0d661ac84ad07793bbe66e8eeb844e12ca620c01b18813b6e02590409d5708146a64ea38b7a48a2750c6630d413a6e2de85529cc310542f44e57a40600aa5d7c40d175d393e2068405199d39266d88f69047e3d2a6b5c05100a6015c6b54df5887247ba6f9c62f0cd212fc3444deb82c200d405f80770b660cd2064c03b01913786899834d00c1366621c90189a17012c82c47b3881a342a35ecd990d7a1eca6d5c295242536660b087b29aff05840ad8df29aef0a5412b4d758c6e088c91c4d679fee0be439e4d638a32036428e4c7f8c4e1e7a435c86b1bc1251e6f58e5302ba3982435ce4902ba395a3d9ce0502b637d235ec15f1db50b4e4cb8947041224da0e0c1fd040229b2058d0fb0bd1000e0198064800306c482c8001017e49a4039831509d6070437c86f721fa449c3d98cd705a6000c058910500c102c616984c50c5e418c3478689036202fc934800120b20c5427581c10df243f437b912710d6335c22d851d228a089c001804b026e0c7405840038d1e131422d852301b618bc28e83ff08520efc03c80030d7a0ccc09b46bda25a450c35e42d390d606c482c84c50d1e116c28e86850c5e148c1ff867118fe0cfc1a1845707b20ffc21480a9035a0c4c169847499af416422d84571a3921ae262868f0362416422d851d09ba138c18a84eb000202fc0e086f921fa49a431791eb020606c4039832b06960174025802b19ae)))) (q (q (ReplayFast.packedGroup 6 0x3ad47378e1d249a3c4a47dc4410d0e12cc823835300ba19d434288fb1b3a375c107908491f71a1c8f0484d94e619343e6871b057a08144cd44f784da0bcc3438a850b5613da412ca61115a06e451844f7888212cc6ca849108f613dc1d585a9172a23ec5c08d71149913de24782cb8b5216845ea429784da110417986871a42365423d9047027612cc32182ef0d0219d417b91a31a4a06a414b92a1029e0b6c8a0802500320b2c8ed87e50a6e2094248812d042e392427b91470e5e1f3c326884d0b46265a27bc9610b46258a165c6810d0e348417981a92542450429791e084db09b423d8a8505e60bbc7668a8f1e520b2c17c88c7253e03e4428849115b90b2e136848f09ee2a3c1798a8505961c4e5d981b912110b2e27b8f29151e0bcc542826d1d9a11ec24d8491059603e40dc885117b90b2e158892d118e2144165864b185a1c4a27bc2f3150a09b47668f2905622a3c23d84410d0e0c6439f87450e361cb43ce82bf228e04ec8dd84b509a613dc5d980f9123d3ca65098a8f05e62a141368ecd08f60be47948c0d116606e42478a669e5309b42488a74951f0bbc5478a369ddf41e499b4a8f85de09b42488b6705de09b41798a851d9a11ec77788b51ae22a3a777c63526563f32766ca2508f612445898ecd01f2236a766c851165d351646d8b131ae62cba46bc5a111ae29ca136cd4505de0bcc2d58ecd04d911c623884b284db110434086750d0a2cfc1d185a116ca14c41d590231cf609b43f893230a1e139c9b04ecd85e616ac54286870d0a351498f8ecd09ba139c27284410d0219d42d08f291ddd4d86950855ea6bf1684495531f88824c7c259535d8b4229ca53cca7922eb11f410ac41904293ca629883ab1cf6167413693232542157c2874f1b874e32cc26e84709a8b2a142d582f305de351246bc8d701f22c3a777ca7317b624ac5968adb17760abc0dc80f905f23ca2766cb87120229445838aab01f20abc17c82bf0e321c6c89c873f248a0c6409d81b923762e426a2c5a90b422e5c5af8441176e24945938a6f15aa2f8c07c8e7b1a8a04ec38c913924892a16220868705e63b349ae8a851e663bac1d585a91a7716845f14a858cea1a0434382f326ba0e9c542844125ae4d5c6fa8eeb1c660dca542c2ef05ce4d7434382ef05e616ac766867b1dde0eac18583a704b2122c96b8d3b08e20f3407883d5044e3c6c95d85a314e62df45ed8beb1cba120c8d68fcd15093c6e7d78fad1c4a3bc49af8f1b023636cc1c69174a6bf13cc0ae89170b46246a777c4411dde4b5a9aececd26b716ac2d48b96a6b318ec23a4ecd88821a1c179836106c6122c96b93571dd611c41258ecca6af4b5c9aac845267d11c62208470a6a7110431d8f33253a12241b08eeb0b0211c488484749c1f383c48f53519ae2232292bd275029d147e8dd84dd24ae147a6c0d08d26712f865db8d8112492f564908a7317aa2f846b98bb4a69f1fa423a4d3ba376137469d5305a60a12e29a6c0eb02a94cfe081810b00554a360c7928ca59316b42f14d49898a4cfa66ec0c725911ce60c887388b4f18bc6a443a7874e337212ec5a704b9499605f9264a0a700948294c2785e2309a8dec4c923790e761f7839c8e2b1a3c38a52298d1e48a2747c6671d1d49de05e92769beb122c6fa442b87f610aa924c407249103860ad80e083930b840e452e982f24ba2975c16d25d5480e06792029fc711047f1521185de484268ac6291a29356e3138d5aa0a700648294c438cea310a8dec67b2379450633491409faf190c7eb4e33856e38ca9a5c7e704511c5e2ce840b0e2d032e0658cd8a12b012484a528d817e4a329a4c3d5215a4224196534785164462683c047069a0f541b743298352438a18fc31f06521a222ccc2950b32341a27ec60f09f94d1631185438f8a1e7c3d287cd0c9217b42a14f2d83720852633c4892635125e24b8f2c8e271f34396926e853318e463392071bae0a6438945e18b561782883d1070c9141ee264907aa4531324914533f892a4cfa9a1c48116514d062d686a0a46718b4919533f8872175a99ec48f08ed1c562628714a67716b412e533981f2114a8f8c61d056e053c8f8533781f2059299ac523213e04c2999cbd3028224b2998cbe90b862faa997c0eb24ad4cb631f8474a6572d2407c88eaa65316a447253279fc60ebc05c8a9f89ce2a7a802c075200a098a992c5370a76095a991c59d052a176a945c04b25154c8621d848709ba32cc98fc34d08e14c769438354a55b0b6416d82972559373e3138dcea63710e4820804b06de0d2c23a5319a1220b228bdc68d22f54c5e20b8fc8a62b06e404e5313a16a1e7c279922ca0a308148285311840a3d62987c44120453d663148f588bf716c410487a10e3617ea986cb4726170b8c984c49122d91b0e1f486c2a60f06440de4275856209d2432c66110c9453e3168367229d4c160a78155035612ca981c02500523ac46d68370a603011c63152ff85f22cda97ec1870086061297dc049008a062297cc6a10be6150a662c0e919894bde270851b07fa11da97ac62908324bce2d490b4a5e307bc01552ef8b5e16945f14eeb9dd645da80dd01b21314bb607281509ac3010c6b052eb81ca068c0a852e9819602460218090a48f11ec4244f0789be2a7a780c5b7248d360e7808d83047e3c1a973c6651c19) (ReplayFast.packedGroup 6 0x5740c7928d10261be401a802f21fa308472281211add318e2858c62876f0edc4754c63891e3aa461086dd224e4cd40908d8d0f920efc62bd06b2551312e32190e5206d2e3e17982ef091e19ec6a4850b20b2089c5c781211dee123c82c867b1a92142c5c78121240638ac33d90590242123c6a4850b09d62f567608c2121fa1be49468f22971f10e43408675026e2f545c74c2d817a315a5eac43900ba11b41a59151267d2e3e9ac8df505cd2e1621c85a70ac24cb2427c1650dde1bac83b907f109d1e662b0901c8baf10e481042979c7a05043b8877922721f5469482ea84db483471e40238046123c33d86870046137422085d680470bbc1798023052e09b43218799171e18c45ea8a67170a2c825eac2ef17aa30b451b4bd58d0e0bbc179844100460a5c13686430f322e3c5ea8c05185b09b432182ef05e61a1c01182970c621e645c78b8515120abc96b80f10fe92e1633282b1170a4b9a602d16714492f56311830b180a22cc5ea8a36980b30b45778c05152930b6311830b17aa236c4638c058cca3e5a5eac1b91ada33b4646811d25ad2e3e4968bdd14ea2d9c5978add037218a45c7484d81e24b5a3ccc2ef05e6008c14b826d0c6218fc321879914ce247c5908bb31502199483e479991f6301c3cc86651a8a28923ccc79911d628dc6978b488f331e644598d8b12111e660dc8d03180a11fc94f426d852e0bbc179802308821a1c42684b509a62f5447d8c0704da299c4598a37144a29640dc86651da109b63cc891f164209b45d947999a8a1994616879f0f3234bc5a490331c8530b646d89090cca11fc7568d8a97ab1a1c426917708821a0433a92d70206042c422915115e92e3e33282f918092e1623d8f4120c92a16077821883df07bc16e484d85e621341138297150a28945908a411a892a1609d82ef00462a143d68a36950b008c542862305e619943cf8799109a089c2698b8514ce22cc721847b08fe419452c4b8580462a3e09d87ac950b0bcc426822709a604ec14b82ef004624b45ee8a7516ce2cbc0dc86290cca47043f1847b0de2419499b8bbc9483122c83248fb925a29d45978bbd04db1994136484d888211cc23d802311f619343e68a2908f60a5c179884d1642122c6a2484d80462132514c6231c0e289247dc2ef05e60a5c0118a7508f618a44968bdd16ce2cbc5bf81b90cca312a426c66510911f1e75589668f37454415d471385f249ba1dbc2f9118d0a5e14b83a38c76110426e848d08e50a5e179829700460bbc1d18a2505de0bcc0118297074619ec34383b716260e8c46d86998d3203e4374c5f71ab60afa34cc62908e31f8c3bc8d64874719ec34383b7074622cc332847114b2189c94a8a6688e328a45178a2b144e31fc3cc8627082611f46a984fb02c2474a1d1c3b7074510be46e847d11c50ede31d848926a64c6a1d1c6290cca4c2c3ef83a323261f7439288eb2506222c4638581074f35d449343a3856218a4332907d0cda39fc3a3932b0e264a7c18c42978cf61f7c17782f30046124414b42cb8c364ab214bc3a30d0e0e9c31d84410d0219d41658581089e139c1db8e7b074e113c78d84d3052e28dc533842f14822094798442f8c4a289494a88b2876f4a849a742978c52465c1db8297085d113e2208470885f2f5c5f1886516f10a5e14b892b11b64a0c1588f5a852f465c14b842f17b6264c5d982051b5110be31481b921164c4420c8976876f25cc9888b5e85971a1c1d183a70c7611041c28474852f18a407c87e31cfe1de42fe82b1089e2be423e8b2084db03e464540f58b422e0a011c29709ca1374179826d0c862a1422086870cf6008c422930b08ea03d48bb83530d32186c165826d0c861104011847505de0bcc542829701ea134c26e867b261616ac73d903314a2258421742cb876e453c165469986e619ec98584410d0219d48a08d9d0a6e0b2a07ac4e70c861a0433a92a1029e45041aa8019221214bc631402381ea008c14b84dd150a110424882f30d320b2a07ac0f5052e0bcc23d84dd09a62a142d582ef092210be5c788ff170a2cf45278d811c8503d6542829709ba008c23d85ab08820bcc21780f50d330bcc34383a707564c1400c8370885f258452840f581c2168c539884d05622cb2070cbe114dd02b62d18b9e80470a5c232868705e611ec26e84d304da2a142d5849b05de1a0433a8491015a04b46b5802311f62a3c07a80e10a5e21148a740f588820eac298906d260903863cd892b11b6222c48488b3123e23dc4938803056221447fd842f0f8e31dc01c80f50f9a10d40fc872d0d321ba40708d0c8f371e6c5a48d71146d1e6e5c08e430f361f3c32386331ff62dea5c0ca671ae22eca547c2ef05e62a1414b84dd09a629d44968a8f165e460407c8bbc951f1c843ce8bdd1c862d9a47dc8fb1741008e22082f30d0e00a40118027003a2bd498248fb94a219343e6877312024ce45c340ad950a0a5c26e84910d0e0bcc23d84e704da190c2d5844105de1a0433a80ad11f6186c9509177069a453c5288961160a23fc96a8b8492c32e444808d73170d23ee6ce92ac89ef1064796429789ee0a5c2208687096609b41798d21208e0d4c02e8d950c860b0c2d582ef04b223ec96d82d505be060c30d908525424cbc8a780b3014e49d41548125008e25842ef8e231d7639cc6698f1892c3)) (q (ReplayFast.packedGroup 6 0x9c633690b50e1e0e341214183964e18a44b382051b0e41dc51a86a0802f488431d8017015e11ec01186870cf61a1428c8d6308ee204c2398443171e259c5128c9b0306333c2c08b2d1e562c9a00fc5a118fd005e02d8359015e11ec01182f321f2134c00b87ef107a20bc42a880110b20be41334017815e11ec02d801f002e0bcc13880f1021e487c41e882f10de209c31882b50fe909c613880af08f6016409a427185de0b9c02dc643015e11ec343867b1026016c90f8d491bea1384138901f0a4604643f3427180b637d4057847b069641640818643243e342c21c86810cea38cc015413da13e04da02dc67b261602bc1798b250cf64c2c0578c8d0046235417780af08f6204c02d867b2616301c09e86650d0e1a1407c82710a32358c23b904308222e3c85a87170b422eea138c35911aa03e433d930b177a04f417780af08f6204c02d80f10cca138467681b103b24a5c2d08271177533b6057847b0d0e19ec99a4c4b975203e452f48d580460bcc33d930b027a02bc27588d509a62c946258ba917a6412c52f8e4d2439312e0a08c4b2302323693d8a7498971c64391907f0fae128c2f784330c922ef2592c9651259288e2d5890092cb242424088f691ab008c17988130cf64c2c09e8359015e11ec34386850a32358c28e90f908ee410c0d88b8f180e13ac46a89650cca297c38b935d2035259615882bf0e421bc484c8c4b17a5235691388b2827b19ec985813c8a4b414446a413d815e11ec01182f305de1a1c34086750cf614948c5813d0a4632346928965144618a469480f119da2c9410282c10e460f72694c0af08f61a1c33d813d26693496057847b0d0e19ec09e93350d0e02bc09e86750d020bcc23d867b0a460bbc2928c8d19da259c5128b27146a3aaa681ca1b0902285a676cced1a050076013801d021d340e32192a9088a41b474e847499db342c0818d2d18c1323623d805a827b1494057847b05de016c0ec813c960316a42d58b00946b16a45934271849202e209ec525146a138405c8249004628d4321852505e60bbc09e84e1017204643ff84d3180e3234343868504e20f8a646cb1b16262cb48778b06946b149432180af08f60bbc34386810cea19ec28c8d6321f24984821847707fa02e45ff8a351a660b7a51ac23319351496057847b21350d6633a82ef06b22fe42928c8b0cf61a0434382f3004602bc23d8a3520b203c45778b67057e1c84378871920fe23ac5a89099028206c428e84d3094617bc3fa4c8b855a0abc158880914ed31864048b4f2109312e82587f48a4b14941ac860d0cf64a3c6a4835122112d6e8848dd28a4b0d642928bf905de008c82c85370a5e462c0788c4b15ce2d6c15885a11cfd312e3148c6097f30bbc51b4b4f869637d251ad059087218ec9109359069611cc8848561170a32f4985879a92d31604250cb4320a225a21acc2ef16920bbc1798023015e0d645a8847b0d0e19ec28e81b10a3243e46b186810cea1a1440984a10c764884985847724c2410c1aa8b8f1936060c2c0859d146a23ac47d8ae715d629dc7958954946b189c5398dd11461128617782f3004602bc1ac8b5108f61a1c33d851d036212845a78aed146a4ac484c86ef20ee48725a7c48115be289c47dc14101f23bba3c3c5d3199d0d6605782ef0cf60d649858b4916ce120459b44a191d2120446e43598046134c17982ef06b1099e0a0843304cd0d6654a88eb15de28dc5a88b49265610cc0a084a317f21e1a133d08124dd066653b923f142904f61ac9069060502be17982ef0d0e19ec247881304ce146429184e103b204f4985805b11f602e40578aed142a04649a88ae08233342c82c8df5023a0d2c0cc40af85de0bcc011848f1026099c33d86870a32148c270813d00b623ec2508c6280bb4c3451a8b4f256209b202dc64300b601740578475061e046247dc8130cf61a1c24782670a32148c27081d9017204f424786870cf6099c29188130a32138401182f309424c2c0d8868504e209241d091af1896193447d4c4b8c9a2e723f3c1d90171128632181d9091e342c82c921f1bea04741a580b903334214625413d891e1a1c33d82670a46076428c84e109a6008c179881302a60bbc340867506161f9c91087ed023a049c82c813d094231dc7298d5f1d023914746806f033201440628c2121fa417488f83b31d2a436c7434c77944a236c07c8b128943128460682f91df63f547638dc3184241741d98fcf08d640741a585810fd2439c1b84c0d9426213e46380f9157112867298e81076e0be40a08ac4827b318c09e413f809a153c605413d82a62b844648833142a2b8c07c80b91ca6357c7228e8d09420a0409f813d1d111f9e33d88130616123c34385230362146426981530fce2bbc5448a25165e236c1578c0d0c6a46b40788c768fcf06c424787e7109e0be460693331df5213e0d8848f158a284c46381411df63bdc427811d18ef03e482c929e8fcf123c3f3811d20b2318e5a88a3716924cac13647e79dee3ebc1db814116a1099e133848f00460bcc40981530fce3bb25eac04d042d204e247909a8fcf19ec247868710263fd487c8d6309d6008c23b8b8f04ce3e947cf8eb7033612741f887e718412e3e87f824920d1204e2478813171e0bcc9014b8f84ce387a409c50b171e123c27582f30d0e19ec12c8bd518c6) (q (ReplayFast.packedGroup 6 0x2984292c5810fbd13de17782f30046005c0b2867b036a05040f884f70c7e11ec32c8581104a0f0c9858a0c83e3050433186750cf607c42928a670c4a16a494a45258c7e11ec32c8625145e11f42d48a2b0cda2e1439a82ad05d907c651b8541028219ec31f86870d0219d42928771087212247999359253a07c45c281490ad64d347728ee9047e04846be47718c4a198c27b8a53086648c239ec5a90d4114960a0867b128a06e41e1930b12750f0e17c90930e2506d601182ef0cf606d45718a2d12d619943ef858120a22d320dac67b02ca005c0118687036a4c2c3ef858107862c5455d898b177e0be46ea43c383720f0c58b8abd185e489c4268ba4878718a40dc85a9252a3cc457941b58cf6287452d866526161f7c504858105f229742d486251ad90596177802305e6059447088a9015e244c468867b11064c2c3ef88bd0b020be46ea890c82cb02bc00b82f30cf605940da930b123906d633d82f3015e19d43408165036a18a433187f9078623d420c92f5124614bc83690b510ca16ac49488ff06ce0d7c125802a88e30a2464b43c38cf64c2c0b242fb8d0e1a0433a82fa836b4c2c45841658cf60bbc1798017015e05940da88d3115622fc48e82f90fbe16044428dd5122d06d633d82ef05e602bc0b28663036a22c444f889d0fbe0be42c088ad0b523d5a0dac2f3015e06d446282f3015e19ec17781651ace23620dac67b05de0bcc05781650cc61f7c2c081b50cc60bcc2928d6720a223020dac87d25ea221a0b2c663114223a43ef858110f64ca498888e4815f0f0c0b281b5056202bc01191810e3244e4238864b0fea34e4825464ba3021c8c3eb8ffa88e3005c179891f02ca02bc0da91810e461f5c7fd83c382ca06d4057802305e61a1c3408675078611c439e8771104210e43fc864b116d20868c087210de24a645b8477182ca02bc0da847123021c8437883c30046208494c8770904302bc0b283c305e635a447747719ad22ea2238c165036a0ac433280af05de11c43b88e7e900f16a45a147718b522cca325cdf51b320bac1a58e33221111c617783c302ca06d41588665015e39fc23883630b562cc2238cd6916910f0e00b8b76836b0f0c0b28017036a008c58a8663015e11c458e85a30b560d8c57f45a38c4631a2238c5a926890f0e0b28017036a02bc5858af110a10a5e311847083df18d479241b5836a02bc0b28017052e2bc41798851119e06e40f74297836a059405782ef1ad22b820dac165015e0bbc0da82970786304453b43c3815e059433a868705de06d414b8c0910660f0c5748633235a322c96b810302160bac696853f15ce168c57543c38cea1a0434382ef036a20cc17dc4391c660bae96b8df506964cfa14bc48315bd06d617988db02ca02bc0dc81b503df0c6c65f873f0be2485a0dac48315f105965128807002e008c17982ef015e1a1c3428827145e07bc52d8a530866050441086650c8a188c22887710ef61de483f86f30faa1f8c67884a302ca05a41c983c309a60fc40398a4b07c60bec4178155036a20dc72941b5836a06c423d864b052e0bac6ee482f888a408423d864c85f706d40a092a9088a0394810847b024a192c14b8e9905d70bec5f841ef900e005c011882714b605041778a2f10be1a1c340867508724b5c081848b021607bc17587cd105e31847358a0a905f217c10c8d8f14c50bae396878524de0bac50585fd22fe36520f7c85f05ee0be40f78a0a904f008c52f82ef015e201c41381b917f107be08584390c8637d4630834b0c3607bc99f4827a1321bc43a2831b146d204e23f8e3c900f0bcc459418381a24402057c7ef002e02bc0c18f7f14cd060e3f78017015e0bcc0c18b811155060e17780af146e02bc179818311652006842802b0a7e20223f7c68710991aae2d48ab084e306e418d40af80460bcc35580af01f209c448a47e78b16143a057c68701e24b5c179890900461a1c07892d717521aac0578141056219343e6872d05d91aae32280170d0e03c496b903286b3490418c42678b422122057c0f10d0e4b5c51282f3015e008c13380f911a209c621986aa84cf0bcc34382ef00b602bc17988cf002e2c2c0c1c1b9100e0c6a057c0f10d0e11ec820801715e1016e07888c9142a03e496b8ae0802f008c17980af06b2005c02d82710fce03c482c87ef12ca03c482c826705f2060c3e68e6a84cf0be423d86870cf622cc52f8a590282099c93784d30e5a147439f8cf28fdf03c482c8a75177a03e449647e780b60d6413882f9056a005c01182f30fce29d415f871922724ccc93747e780b60d64138802305e61cf431a82f90c921f34396926f1166050452f473d85f20ad415f91550e3109c602d801704e22cbc31a8f2514490e9e219916e84e30bcc078905918ed016e02d82f3004609c200bc05b00460bcc00b8271951209c40789059181909c650988c7158a05048c08d110e31005e1ac802305e6005c17c82711166297c0a0873d24dd09c615a8271111626440a092450e5e41dc15f921d01e241644c4427185f248841388c55062e4a0c3a085810e4e0e9a138c2f918a6060e15a871b0e5a0afc93780f1028241646254017a44202bc01182f30d0a005c26984e123162c6c5128629055e060c2c08af91656259c11182710b5616845838b2d06c614c45898c77264610cc15f83931829) (ReplayFast.packedGroup 6 0x241c96b80f123021c6489c880b1fee231200bc19905e602bc0b488d90cca005c01181650c52016c48e81f112264c4c6e4426da0220e6478641f18046066417980af02d2244c2198017123a07c43bc8bed089907c6390816503320bcc057816911b20ac40a485a90b42248c49482bd03ee1f9a0b4c017015e008c0cc805b02ca05241368b1f0d0e07c45d8835901e205a21accbc5028212844058acc83e32f140a080f9243a1c8437881f084db02bc011819900b605940dc826d074e48bc1ac43a780b606e4917816500b60e9c0a080af033209b407c81b90292469415f8a87055a47943bd874706320bdc8b282dc874f059413680f900b606e4057802303324cdc37790770eea47941acd21d163109b61368359033202bc59743598292066402d81b9015e008c0b282b106b22f344c7880b158618dc11182f909ed0d6602d8141037202bc0cc81490786202c56e426d815e2ef40ccc05b02ca052434086750cf609b40cc83a7085e13bc1ac8b1289ef4c6418c43598cf60bbc0a4816500b619d4340826d03320e9c21784ef261606e40a0929f06b113be0dc88fb01f210cc8b780f9037246949858a78885f016c179867b02924c2c21788b710fa23cc27c88ca885f19ec985805b05e619d4340814904da10bc43c888110ee0be42778c52885f19ec985805b05e619d4340814904da10bc277873f118e0c5c17c88da89df066423e8eb3074d10be48288cf09f222ea1d3c05b00460bcc33d8149074e23444878883261613e445e43a7833219ec33a8681029209b402d8023074e2c245d38981037219ec98584f715590e9e0cc805b0372008c33d816501f24c2c9138c2f14fd0666011801705e619ec33a8681029209b402d816503322f0458a898b12162e8c90e87190e4a35d49858aba833319ec33a868104da2c8433d819912324c2c45f84f91109066633d814100ba2eb49858aaf248a1cbc4c187271ae9016e0b28149015e005c01182f305de1a0433a867b00b62b945a588e316ae09b45a0805da43a03e41d3405b80b6008c1778b5080b70bbc057819902922d8433181650c52016c2938b5c80b719ec33a868105de0bcc057814900b601740cc8aed02822d1c0b287ad0b560d8c59e41998292016c177867b0cea1a041368b4880bb23a413688de80b7005c17782f302ca016c23e8adf085e050447d921d09de3d3c38c405b85de0bcc01180af08961a1c33d805b26160174576405b80b6112c631405b9192016c0cc8215a30a38f20b2c2ef146e19ec33a868105e605240b2826d002e008c17782150a491aae0dc81410785085633d930b0429128e3318665143909b6248930b0c7610e49ac84a3201a442210ac6ab042a1cfc18d831703720be450542158e5a085452d8a0b02821c4a10ac1b904da085423e8a5884db28f40a0826c8d57287c50d81b922ea285a292c2f3113e052445781650cf621d4985889d09f30be46438d7489ef0be48ff8d7484db228c0dc826c894718ec21c82fb891211ca136ca17144e0f0c50241b58c4a37420b2c0af14e90526057814914ea0bbc057814916ce02bc0a48b2f015e008c0a48bd302ca008c00b80af029206d413682fb20f24a6217dc85f178a050425082fb159912868d290870e2509b60da8017015e008c0a4816504da2c7c58c8b11037248b4219877308a109b68c087210de207c40a08bd283e3219c5ee41b5815e05240b280f90fde2ef20b4d2d71761052634382ef002e05940da81f109ee19ec0a4847b0d0a008c0b4826d01e23ccc07c863f0cb216040a087ad04eb16a45db426d828214920b4c63f08f619642c081410562198c13691810e321c8483f86f1213205a4039827512da41445a9427588f6198c2778e7f2216128c25284310726201c6338473204a0f8a136c0f101f23ccc250414989ee07c40b281b50cc6005c01182f305de1a1c34086750cf613e40a480f101f23ccc4b487de8293052413a929d04da2d0213ac58112da2d4c10285a904e905260a0826d23021c6439091390de2451c84c82f7036606dc5a4849122da1f7c2c0863f08723ccc9ac8b85024205242b5934d1eb913e60da816509ee05040f8801709f21496292907910cd149633d87df0282198c2c086290cf64c2c8c0871920ee44e4389873d158d13e60da816509ee05040f880170d0e19ec07880f91e6613e498587df155e16044c182f90f822eaa27cc68701e23ccc0f8816501f206d427b81410cf606e427c858126161eb41e186aa89f319ec3ef44f783e205940da801705e60bbc343867b0d0a13dc29287450cc61f7c2c084f88e8b198c3ef8581037208544ab905115ed149602d8ae50cc62b7c20c86290a4a4bcc57345258b020a4494e81f7111a2b8227bc1f1036a198c31f82ef0cf611ec32c858109ee2b9c828895489ef19ec31f847b0cb216040f881b50cc6005c27b84f992be414458e44f78cf618fc23d86590b0207c40b281b50cea06e4331847b0c520c6c98987450b5216843ce8af7164611f420c8537161a13e42d384d324c107c60b281b50cc618fc00b82ef0cf607c450f8a1509ee11ec32c8581144218942d4931289ef28540dc8215142d07c60da8165028219ec00b82ef03e228fc51381b907864c2c50241f1836a059400b802305e60bbc33d81f109ee149451844f785de0bcc011801702ca06d40f8867b09ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ccc7cc882d247e24aa435c86b1afe380c76c4a0f8c6a283a5a3c66116e63e62564cbb908fe2f62559cac908fe2aca5a1c8b90b4a230a5a0cb3f05f22c1a59ecacf08fe2ae2599c66115b52cc626e8d4895172a2c8324b2d8b7e0e9a4c0c0cd06262602592c48b14b92c8e21c84bf096612e453f84e72541227e44f8b1f8bea113258ec44111dd2c5e8828de0820b0d840824b0d8cca19844e04b0985e648ca57fc08507c503d62d580f495ef0114024818a839b07340c54af5888a2b5a531c36114c5277e2d685ab13bd2bce264868f20e92bb62de9062945f32cc6a88a2e95cb16842d58b988d8b10f4572433d867a1474362852295d7152c3ba4ae98cc2266a573c0a919b10c9686e8938863b0c741924a638a5e0da4531423384661762572d35507ad29e653c806095c718b4333853120d92b863328b1295bf32f409a4ad78c864822542c8c910110b6632184391509079630d860d05b6079416c45338a660d62077c8c900561dd422287fb01dd07960f29120958702ac05a81dc957f348c5934abd897a1a220e2c2f11b99024e0e282f10986052c97e809306552a7e2208a9e955f12540ed92de951710ec25f8eea950b18bc30f867308bd29fe31786690876187a53ccfe5220929de76d802a94c718bc21e88e294c3199463b4a5d8996297422f835d26a929761b2843c8a7314ec29c4a5b998204c229cc6190a724d5422f4a3da6020f8a51acd0b06dd20063338800945f13746d14a2d8b664012515c2b905b528862d58ea0943f19845f14a1d888623ba50dc4cb25ad060626e8180942f131c2914a1587621672506c2f3141302342678186931f2de452285a91d5625da4c1c1ed1f61260634781d522f125ae4b58b7e92db1a3c8dc496b89522de455085a9231925a62e885d3017125564aa8a8b12aa4bfc56f495595f20be455044a78c4a455a0b3c167094d24ee0548ca8924702a481c491982ae0caa422d1a501e236448624095819a0252363c8450d8d1d9e4228766921f21146014787908a1e1a3a2c8450e891cf6422873c8e5f21143974775908a1dd2217c845085d0bae42282ea900321144004119908a0462486c845268d1c5e4228716921721148f84907908a4c9a194c84506512416422911691eb211498148f3908a331210cc845043123be4228de691d321149654397908a0e5a472c8452291238e42290ce91c3211469648db908a36aa46ac8452445234e4228bae839b21140e648d1908a3f8a465c84515e9041642281048843211421048c9908a421240bc845102d23164228dac843b211410e48c1908a475a457c845223122b642290e289b7211426d48ab908a33a20e3c845038d1b1642286c48e6f211439b40b9908a02e2015c845005510f6422843c8f571ec43d544238d4241dc8d280f10846431225bccad096d22a642280b524ea47a2451c4a9231922862548848913f365c2f78e0c911b16fc61148878a6e482a43ec47f109121ee319912e90f3275c7368a4490df162c2a94867908a1cf492f802a868321141a048658982306a42fc31b1e064b2242cc22319990c062dc86888593035c55f42b58d1e46da110c2b504420c0416448558c6a02c241ecf1702c23882419c49b076920be26e91da904f0bcc04688258b7e09fa410c2f30b7a3ffa04cc09900c9201e0ca81bc8ff3131428c47efa6623f7a3efc59d052a0b923ddcd5b057e17dc2fe8c5a892f18f424b45e39e221eec2f147c18b564712363c62f197a115c84a41e58a6a07942a9457387821f222b6c03d20610fe624792a28753377c700816102b637c211ed0f700c108de1f683f907e63faa02cc237030601041a58059206202ac090812d07520e12117c45f0ce64b0202cc22f047a010411b818300b242f41a582350ae6406421c848b0752040c97890f71bc10ea611a904124961a0c6eb836e846b0dc41b685bb1bad08be02090310696190c020901900b202ac842838505b208c42b683a88307016401f81e50d8e40c411a80a90156452c32081830ada0d2c84290970eea428c81b42118cca16ac8c941838fbe00fc0f28235206202a48a5822f0ace084412c87c10586060c2e28121025a3b5479b8e3b19a63a4a3efc1e5007e40c4054914b045e159c11a87df03063c9c01f821104b20b0c2e28ec519a638ba3efc03f206202a48a5822f0ace1f7c0918e7c8fbf00fc81880a9229608bc2b38fcb0f8300fc0f282350d8e016423d87868753428c3ba422f807e40c4054914b03ca08d411783a88f674a94006913c8f5b01b40388dfa895b12b42028ea4858b0b148a144ef89e213ba3c3c64308ea374c30a861d0ee901ee1f383c1083e448c03d477597fe395a3b8c06f15ad1d16334861f0e7b1124223802a8e5f186454243a983ca0ea410b472b807e085a393cc97016e0522377c5310a7f1e1c99145278f6601821efc3df19b114963328b2e89ef101c9214237a57e15ac014872b015208da277c3e7018e44a460e44a1814e02d421643b7876e236a217c53d0a7e4cfa1e1d1910c8d0e9e3178c7086b32d6c8214235846a40c2101c99303322f5a0f8cdaf1292066610082028303110423941698302062c2618fe882cb00c406180628293036c21640afa332091202dc05b172a16cc4fc405b8b6216bc4f14023857203ba00bc2f30d0e02bc0a4816500b606640b488d9002e) (ReplayFast.packedGroup 6 0x2852694c5c10fe12b9e9088ae704ad319e63389548e531f34396895312ce3fdc4b946938e521a4c3e08b768e532dac3948b909a4b1f343968ac516363fdc5a84d238d12062c0e8869096bb27b45c38b5d16dd25763478abc92af256c4ab934312b934768e88f4c9a23067c9a54cf38fe2093c05b91f6937b16b42d589bc8963325c2588ab69157108467488ab142d09de0939266808b011413b49d98b5a16ac4ec4ab390922acc89745938732164a397c61b0e5d1eae2d685a91269164e2c987ab1e210be617c901499db191c70687cd0cca17d43b9844d12b5278e2d685ab13c533a62109044928f4ba46b0852291bf23cc23948bb9176233c4a388de98c7012c2988eb120d623cc6314a15868228540154ccd881a4c8a4dfc5a90b5a26fa559c6330c6a2aca662ce09151532fe350889f0fdd32b624189da99570d7c0154c2586e630942ce4ca9981e14446644c958b5a16a44fc4c8d97b21472645cac318f1321e133800521da160a63fc0b71a8531c6334920e96b346344904b3596422d6417c8ace8307060c59a4c1398262eea634c5ad13d91fbe3318ba88b07160c3f7444f89ba113a633d0ed09024a7a14ac5b7052a167237fcff30dfd318e2da88cb0fbd2e562d585a91729306e3338c1a957b19a455e4b198cc6199458c4c61833e3be262dc5c317bd14861d7852098a7199459349dd8b5a16ac2d489dc98873a7c3244c1d84fe16e4384403d807a40d21aac35508e9301e612811297db0d2c51a4bb5976a2a5a250c4cf07b612848b54bd987fe10a22b0c56108c52f361a590609793199c29b8a1c907b20f47384a1d986e28740154bc386e647ec3f84b75804e0dc219fc419082a25ea0b4d0b102d20cfa37fcb69082e2dd2230c4610dfd2ed620b8a9c971b2e346cd4b8f898a418a37fcfb50dfe36ea5c6cf6d07123dc21d6c3ad0b390a5614a824e97073d9c9128f46969b012c1b84b4b9b423df41c48f80968b099475f429b853645625a1cf170002388259dc0db195511862308db9070e36d2230c38b08c10e9e2dd83a6966b36fc7e283891f712b2605b91349577190c558c48f03012aa633484c324652a6e4708a8493972dec4fe8b5d1735261e21d8bed069a12e210cd0d10432238a351c63315910d2602b83490d4525c62d58aa88bf316b489742678bf22b6c2fc86610b42099c424884595721204550426d89ba32cc2208c0684cf17e4133866120b203c42d085a31425008601085a284cf099c1368363108909b6136826784ce17e459e426d8bf242244b889cb04da0f265528483152d09b623d90650cc2188c2d287e3225e261c3b285ef04da22fc55d8399079239e2136c6610c4616943f18765090609b454d49cb8cc203c42d089878b46282c2418a0492e317e48448661109219342d28b430fae2a3455289638e8e09c2490cdb7156121162fc8bb48f432cf442445f9976217e453986350c921f3438d872d12c6272c73289708c0719243e687cf0f422e3a2fcc5f9108a2ec431a8a73055e180c1b187f5232a24aa301cbb114e60abc42285f90c6a19243fa87cd0e362cd430180f9130d180e49086350c921f3438d860314e52cd631a8a73055e1fd40788a1a8c072f3444445f9976221142fc86350c921f3438d8a73168a16ac31a86490f9a1c6c59d45f98bf218d432487cd0e362ec45ec45f99762211430188fd0bf22e32301c5ab166917e631a86030bf12cd642286350c921f3438d8b3516752d1647e923f17052cd659a86350bf219245d888450faa1e743228b4d231a198c2548bc3171224440dc848320e12cd64228bb108ce18d432487cd0e3629cc8d280f1166a2cee5a5918c966b18d432487cd0f421f3c520918d171e2f222fcc5f9108a2ec4473863514e60abc3fa80f101f241645a245f997622d54322884511ce2cec31a8a730c920abc6b987f50fa61f545a280f10eae1e742458b35090641c4209839103620b9c02f813888a317e42284845976218d460e86490f9a1f5c38d8747188621145394c4b88fe13ea621cbb1173e16ac8cb918c98473e648974c1d97622d9260ac417182316ac2f44c0d83ee466a604c48f196613746ae900e980f35442374c0393c246325a6c5bd002e2d32600c6450b152fe62e28cc304fd2fb621d90e9054d2f6682c8def14e52ed60da8ad4976319844e0c5a12319258e4b18bb11cca27024b1cff712c5261e5da8987179b08146c34bc58c462f062d08eca977f14bc2d34bb18c6a1a925d7d0c5175b0b2441342678cc2099a519c661231926861118a329263232c55b4201926225bc10089a0975701d420a83ca915302cc45445338a5e14ca432c66910c9175e24385d691eb17ac47a469d818e1a72361c0c30d8523161af88c4974f1a3c83d4aaf8d1e2aba1fcc4e307f12e9601390528f5b19cc621469580de1eb201dc69500321fec33a86730cd200ec01e905a974718a47034b998cc2396a5c7c62525f12e1631d8c6692170ae448542998b020a62483c441120d23d6335900a8037006c47a4b81832a325221fc43f1a3917fe31485fe8d3b0fa434e4b738cca464a5b0c5b51dc12b462d485a115a1270617c89c096bb10547fc4b5b838e06125abc61f1802115c90c4b1d8cd22c725a9d19710912d363488df28557075426491e701ca0caa049c0a7012509de13b82aa8d5b1a3c3564b4b8cc2)) (q (ReplayFast.packedGroup 6 0x3042172c4a912ea16ac38042b38c6a19243e986a700ce0b9422b85bd019e00cc1e5829f056621cc31a86490fa61a9c76e42b38c6a19243ea879d0f9a1c6c212844b0c5a16848d285ab12ea21fc4be84190566199c27d882b19b238dc1748e28879718d432487d30d4e0b94067806708ae16f401982ef04fe01cc42a83cb10e721cc4ba43cb8c6a19243e6876111420cfc1e548558faa1e743e6872d0e360abc8d285ab12ea21fc20c84fb12b2056c1764457819e188c4a8897b0c6a19243e6895f0b56381a172c0cf2356251449f894101ff104c04ac5ab0a11019e06782e50c46019c24184a9012a2a5c5da8fc8812b120c25480ff2319019e067842508ae0b94033809510aa24bc4db8aa5117e2a740fe841500ea3842497c47b0c6a19243e6871b1cca24bc4c3485584b61c54505833710a90b96067894b12660b944db89b3084a16ac4a1894e85cb033c17284571296122c4ab42e58c6a191c3e6871b12964694078859f00ce18b432289e1091644dc33385310a1e0a24832858b23ee16742b1843905c924ce4a584570b5a24ca4a5c0cf10c90ba622c833280cf115c067848b00ce252c4ab82e9130f261c24184a9231a26c24c3c9b70c6a3c948c680f10cc641944f742e9819e10940fe8c9f1e8a0ba4241918d17690ba664f82e9231a2a72174cc9f082a0ba24abc4251266253e4a788a10832349c424494f936e27544ed8d55082a349a4a5c4250c46219412d8cdb066f105474b8a3e80cf033c07f84570ea60da48e681ed09162e0c3268f8d2062049c09087cd0152029c832871b19ea26f419b90a900cd250e23d864d0fa61a9c43988a0926707f468a492f8b5616b44ed48658ea6228442488650bd63a5c05848659496105428447538b5616b44d247158b56292a22bc48b019e0c9421284570e02198c2f585f709521fd419f80f11a4e4194241898a8e0321248c689510906252a22bc325128a24fc636876110c9033e0198715155e0ffc21480db019e3a8c0198495155e49d422b84c5087e261c38044578066416424a868f0c8a143c22b858b16621594996470193c239a438087529177291420a8a509127212443ac66512cd21964a0892f127e2eac43a484f909e168a3f7c4811f321f068c68ab88ea7463455547019cd2463455084150c4646343e28763118e391c4dd42e9a31a2a9212dca4b090628e2105c7730ec2188c3cf85f5095211344f6890917562e1a0f0c9d90b5616b44499339134903fe2d585ad195a273a033c5ab112500ce2a0864504ce16d412d825901fe0efc1b182e703da005c5fc875305d20c2c6338f4d1ed636cc68e81e10066082c38086bf0f9238949018fad071a019a3a9c0170c5a40f4348886485d31914133825b01fe0b9c2da801717f207b41b383630c5a092c1858c0117920ab432687cd0ea61cb43b98d1d05d2255a3a9c7cd0ee603fc1b1929f1652349225bc3ab1e021304991840d016a12da35ed1a7185903fe12d82670a1e14c431686450d7a1d4c0f682e7061609647588c5720d6319c15d858b0cce18fc5e4861f0082011c2208d1d02aa39d47128ef11b66057c07f475384b6005c35e847b04ce143c322836906c2092c01583610b6a1fbc25f87c08d7b099c28785310cce18b432286bd08821d4c441ceb120d60aec748475384b6005c35e864504ce16d428785310cce18b41b483611be6092c01587530d211af632282e704ce096c441906b02aa14c42da801704960aec62b850f0cce18b42c5864d143a18fc3e680470c3e1dcc13f84310592113435e88ba9107099c12d801704961914287836906c200ac3f7c62d0cce14c42da87530872162c34885650d1211649964753a0b229ac65e421f850a087a12dc2670b6a143c29886670c5a300412d875307563c042b184410fbd1d4e0f6825b0546191417387531d6241ac3f78d5f1e7a01044658cb320651fbe133850f18021d4c8358eb103da096c151864505ce16d4333862d0fde3cf4660804101521cf450a856305c91fbe32687cd0ee60c946a9475384ce096c32285b506c212fc3a9847b05ea1f066f9844f0d211d4e32282e70546122c7c6425b854607b432282e704b60d8c3e08f3d19823e6c3a98c671f0d1d4e0f6864505ce0a8c12d83630f823cf466080d11f36029c3a98f8d0246356a3e0c8830fde25dc24089330f82253a441c6230c9a1f343e78773197e220c4a185ad12651f062d6918c84b73004133850f054607b432282e70aca1f0479e8cc1014e02ac8fb87f104b613a42b18041227e11e212dc2670a1e30040f6864505ce0a8c2b287c11e7a330405591f70fe2158c020825b08f644fc23a47c18c4625dc151897f1272222c668841523a9096e322826703da473415182e70c9a1f4c3e786a71aca3cf466080a70156076412d91f718ae41ac3f881510b821af43e0890084b71914173849504b5359631183251d4226426adc1531ab5250e59493391285220e4418b291101358e0fe919a9abf25dc6aec4811311356e35e83b71f0d354e44f89889a8b330406881329a8744bc3f7c7ef134712042544891912226c491f89a29a5f27642d685ab0902273a694c44d16b92c7e58f879e9803099c3d7cc010a1d17863d785e119f30e4c69447c18b561f04450425b8616473467c8f531c563ebc95c825b109115962b290290fe134b6040808712d2) (q (ReplayFast.packedGroup 6 0x49648974095906e1f343b991bf00ce02520dbc635036e1924058899300ce25fa0dbc013036e11ec1e585bd08ae099c61384f4820b0da408244578796004c26486670b7a18b483180b10c6a1ca432443cb879602c431a86490f9e35921e5c3cb232e300a1e5c013036e11ec8de80b10c6a19a4009862d0b6a19243e6871b1292469407881b71952074423d84dd0a3506de00984c90c5a06dc2de83cb08ae099c1dd9063184e018466086db06421d6a22bc1b70b7a18b400986350c8e02c43338af30e510f2e0db85bd0c5a004c17986350c8e02c44ae872883c3458c0548980836f18d432387cd0e3606dc8d280f120b218d4058832519d906de4a480b1836e0f2c0f0801308ae099c05885bd0c5a0eec61384a315e628ea27ad22917b22e9a251c06119821b6c8c4875a88af078405880130c8a096c1e58635231644bc2d58b8708fe2e421e5c6350c8e1f343b981e10c6a462c89785ab17162ca45c343c98f9a1dcc1e4806715fa2ca457d43c9962a2ca4585425b8b7a199c31684c920c6096a0f0c6350c4619243e781e1232e1a8419fc5a1067d0d262de853511c2021c908433f8b562e7a19bc5ab1605078600980b105e62aa40f085bd0c8a1a44174cc270567092448341e18026130c33485bd0c5a1914831825b04cd02c605881e11cd2300a058c0b10c6a467c15981e10c8a02c495a89e1161a3552159c01303c202c431a86490f9a1c6c13391a501e230248f341e18c8a004c0d980b10c6a19243e6871b1cca279431a86490f9a1c6c732806713e906ce2da86670c5a2bcc0f040b1836602c40dbd089002502c632280b10c6a0acc0db86490f9a1dcc41b86450a62143c333862d089a10c444142b38c8a004c12dc2e70a62143c0f685b50cce18b40f082f317f2162c8358eb105763cf414482c90e060aa46648b5723e6158c66741e185ce07b41518eb11e7a3304054824e816316d43338635002618b457980b1211206de5238a5300ce1922058c6670b6a004c3168af30c6a3efc32487cd0ee602c2033c7d30d4e1f343b085e0806717d4424401380ce004c0db81e115722ccc1108033052e284a019cb330442188c461889d117221dc019888f0d4244bc0fe8dc0806700cc31682ef0b7a257445e8433073222dc24087771e09078603381b70442004c32281e1156a19845218848844316844b841e183c206dc0338221141620b443e422181f235cc2d18661159507860db8067118622e445f85a108fe0cfa0dbc0670026188c31a86490f9e06dc07a8f990d4106de31a86490f9a1c6c0db8067247e082c0db86350c921f3438d923f0f9e019c31181e11c2e22220f0c1b70c6a19243e6871b247e00cc0f0868f0f9e0abc033862d0c4639b4519889705de16f455e8ea11221078631a80670026078407a8c2283c318d432487cd0e3606dc033923f03c2082e2d085ab11f907860db86350c921f3438d923f120206dc31a86490f9a1c6c91f87d30d4e1f3c03386231c2e305448d41b780ce06ce53985a10c6a20b489740ff8dd2168a067c0f922de48fa058d279113d019e03380b100261914521864d019e1f343b981b30b56212444f866514f9033e5058a0701fe2812058c0b10b6a004c03380330c5a033c177895d2316213c2d58aa3152e12040d9caa311724b5453d40cf908a19340f087cc8163284c033c6450a1e162c009906b18ae3ac42da8531006618b403380b105de2fe415d80cf03660bbc758866708f618fc5e4861f008e110413f84d10666328409c41b38c6a19243e687730a62199c31681b30c6a19243e6871b234a298489741b38b562e1c779844c819f19140338013106e143c2c58555019e22841748a66819f191441b86350c921f543ce87cb0e4a1f4c3ab87cd0ee61c542d58e97148e2504452881d14722864625838f09ea113411081b703660fd41a440b1802618d432487cd00ce02c438d820b256634bc73280ce8417004c0f0c77303c2082a058c645106e2192033c0130b6a00cc316806701620bbc4ae918b0c6a19243e6825b225e1c6c2d58b87247e1204476425ba31618d432487cd225e1dcc38d85ab170e48fc59488f8816300cc3478635002602c423d8d2f03b6350c25e919c819f44bc6ae84a8816318d432487cd0ee6004c0f086350c92082c3e640678c6a19243e685b5002600cc316862300ce0bbc4ae80b11a063efc70340b189463efc4244095948e2ca45244067802619243e680671a5e44bc7ed84a880cf1d4c1054013819e004c03383c90c4616ac5678483082e12a485a40678026033c0338b9109062daa033c5ab0c6a02c420a84a9225d004e1b481ed019e109412d82b30c9a1f343e987d50e361d5c3ce809500262a9454b88b9083229ec32583cb1319004e04a8067006607b4067825b0566004c19b42e988321422009cb6b0c9a1f3438d8d870fa61d5c2de84250c5a10641c7839106ea017c009823f1ee22d2c1748f64879713ec1c88161047e38549428f64866f02540678b90812b033c19b80950b560cfe450864d0fa61a9c20985e8812b2a7420a8094866f16ac12d83370952355219bc5ab0c6a0b9620a80b084b7033c12d8a071416281424180fe84b7033c31a82e504b60cdc2d580b085cb294417286350b56228420980b085cb033c5258715066e1422159c457019e0b94241833f0c9a0acc3e9894d0d4e) (ReplayFast.packedGroup 6 0x5161798aa88197199c14b8145055a019c32280b10d2219343ea879d0f9a1dcc39680330b7a14bc758906b00261904316801717f209fc55480cb2556011c0978255059e134c0ad81d6852f02c4009864115610516058852f04b6004a019c03301620514009424f8cd210ec4714033849e00ca0e9c481056900ce0e9803313c2465c311879f0d4244bc3de90770be22d74240887912ed074e19b803381623ac428780130c82191414b81392066074c01942978cce18b463140338c9a1f343e987730d4e00cc69441d393b21d4c192864d0f9a1c6c3b9844d0bfa39b40c0c5ab13c904e62da86410c5a123c0c08565267a1e1c72784e303a6010437780b903b204c2064c47723c60b72058c0b121121914064806701621ebc348813905e62aa451d864d0f9a1dcc734884915ca18cc07a8b29250216ac5c4413993c2465c42481390d46441a03dc0c100f5032632287af052e465c31189e10f8a44bc35380c88597188c15a8ae10f3d02c6058880b00250ad631181b30f9a191c2f58eac83671dcc58f40b1816206cc32287e7168e1a8c19f912e8367191400980b108f61f9c517833f03650a5e2de830710dd086e07c88dc83cb190c17440b18f5e02c407a935d15ca35c431985ab250223f20ebc98916922ecc48481b91b05056e2298c7705da056c6b889611c1e23da0adc9491166056c6c141c9a65628da0d9ce69225e18cc4938a71052e2ee209ccc1309020f4a064c633139502c696e8e0d0cc220b47cc8d711255024e11882de80d7186430982ca80cf02c4009806b00ce032414f8cc101250326058847b00d6019c09c8013019228ea09ccba71af248a2033c06b016211ec033801302720a7c66c8cc103660ad421c836115ad07161b48361153504e603380b1038a04e4035847b00262b040f241c5827201ac262868f016211ec0098b3b226e1fe4291890d064e0cc416a413981621914819801308ae01ae058847b002601ac0eb8139099a072408481cf087e4b8209cc0b108f6004c064c2e10212073c0e280c90271075e0098067016211ec03581c903ae07966fa833b1aa22a2a0ebc2e1079501ae058801300d616f4177827f03ae309c04390310125075e03580b1002616f4177827f065a06ca035c067002601ac10d925a80d7191400980670162188c0f28b6d106e4ad457882e1056237dc17b806b03ae33040d941e5802602c423d868f05c20b5c0ed8687027a148a058c4550162019c0098645092a13341a785bd053e33041b4836106920eec46481e509462efa0f2c62d0b160e6c19981e486930d841b4862d0cd22e9421d834911c60d0a086c4cd0032043482d41c5899a0712251c06106421b6a22bc2e10079115605880670026115c1a7829f19b2330424a82b58b7a14bc320862d06d20d844649211058e29fc1dd8fe522a2115415a4495869e02c414e80671d62095a1d4ccbd255107861d48de51a7a3a0c435403d83b60784247803d026d115e05880670c8a0d3c2de829d0b1607d2058c067002602c4297845705e20d3c2de827f010e171423c836111921d6c40444798c823ac41b6834b058e35dc2bf4457802602c42978067069e16f4177827f19b2011c065920308ae0d84464864114fe49c48338d9888af3ac457343cb83b6125409e8aae869f019c19b4255943a00ac30e838108f1051610d814504aa07cc79c43438b163a6a19dc4390916190c785433793c22d4a18fc3bb00c102c63228013063e02c42c582f1039e3b4c0f2431f80ce191418f85bd0b16477c573431f8c8a004c058858b03ca019c10d833a83cb07942a942ab83aa13241558918860f123c29942e9897a20ba16bc2e112d907860ed848f0265019e00986670a62078403342b5863e0ccc16b409388f6073c049425b8c5a45020d9c47b18ae0b8409a409385c204da033c0930a1e16d400986450162019c1778bf90b1606cc17481cf0aca41ac75885b5025e012c47988cb208e1fc472784d9056906ce009850f0c8a019c2c586410b6a0bbc5fc80b1012614c4333862d18ae06cc12d84d1194204ba12dc29f18ae19142c5866704b6110416a812f0ad6159c6509235208d096e18388ad12d20ebc2ce41b38126004c17785b50cce18b413f81b319b2011c8568679014e0db465287f1069e0d2c485915b208d019e758913b00cd028e2b387f080cf004c0338eb120e6496a033c0b11d62143c009864518ae1ebc05180672276096a15ac56705a9096e32085310c5a0ad48a0844103924a8425a846504b6221c0eb8968856b096c0eb927e84b741cc03540a381623ac489d8eb120e6028a049c093049f004c333853103c30da41b08a848127024c05885b50d1e199c3168af303660bbc62b8bf9056a0c9c09741b385de09fc065834281630b8400940938b6a199c3168af30d1e143c32280930d0e019c83591bb24ae147a049c5b50c5a2574322850f00cf162c7588cf30ba6093a009c013211202c4033822101262ccc3d040938026019c133862d0992024c0d985bd20c6309c1dd84a28367019c4f080b100ce2ccc42487ef1541024e009806704ce0bc43478aa9012618b44ae859f0cd202c4599854d03c2479c025912f0c623a7c806823480cf02c40d98b3d159e2aac033864c836702c400986450366096c4a941b3802602c432281b312a506de2d08336816306dc8cb80b10c6a)))) (q (q (ReplayFast.packedGroup 6 0xac579888d03e6162c58e8157094231ec72c48418b5e0d9c1798841218a2824072824b1955210633384cf0b7a18b4650854f104d16be0e785ae906f19e433b82f3010243ec6f147bb8c4e1eea374c7fb0dd1134631684d0905f0f3480b837d084a31041b5926b23e6124a415c0c318711fe62e6839e85a7084c65781c185a61fe40e08e1913551fe64cb81c113f11fbe81880ab214e37823f5c35f00251f7e31187de8cbb18e432e47df8cda36f489747d5892204ca3e3c58124410ce63b9871b1ab1090611182411cc909760fe825d067242a2049c61d0c1e024a3d0ca45131a2be2106c20f041a00aa100c20112de28c40fe89c88f3b11d423b844120cd1dde13f828906ed1d262c08e9a8e53279c4c28a548e2b013402391a08e0b11ac3f447018b6e12da377c0c922191ba60a08c728dbf0c2c03045ef8c5a17ba362c017029209fa1decf11077a4692351c46d08d607a2349c26504251a1e24887da8c9742249258cd885930b2428d4647816e4332301c01916e917be2dd90008bb710042ed45e18e0a15fa1facf6d07ea3dd227dc1b909f50d3e954834e8ba70b2413f45af86be4b442a245a385e616fc04684cf10d115961b0935481df18b41af83670a9203ba2a2d1df0056083c46245438c862324956453d86d210f228fc66909822232284c643145513fe1b086c489eb131417544d18cce16d457941998882066225ac4c107564c120ccc62d0a620662256c3630025128e21d880a892b133c2dd886888af249422b8a6e88f30d7c1b388c888af03e45db4455854616347a5443f8cca271221dc4391c660baa1e5cc5906dd0b7e17881cf05bd0d6629e835883330eac0cc43c98b6e408c1d5833a86b725a42bb42018a820802165c66705950d3e6a281348693069c78543018cce0c02047c08f00550cfe18791e31fe90cf6020837081130dc45a68088867733342ce4337811a0bcc2db84cf175a209c86281870492092c64b80e5055247cc72c432389863f84433430787b20f6c3d68af285ef0bdc6308e9885ef065c0cd8ec285d311fc4c442df820e0222014c02918550b5e3e986a7182906ae0d588a885ab084c010429782821faa127c08b06e1056e42681ee819716a412740a3912e35c44f440238046004c0ad8b968047056c00982970046032c16a82df01450b5616b8023852e0ba406585ab05aa096c07886430872122c6fa8d9914823c2c1a581a7035604c4011804110010b5616a815b0026008431189252576314c6b68bd685d30a5c2d580cb05bf4164078825a85af004c23342978b56004c0ad8925176e0a5c53742d5802600840ad8b5e856b005c17a415b856a16a40ad8a50859714dc47142b58b5e093e31186030bda17ac8ab413d8b52093a01ec1db091e04f401e86ad0d0e25b214bc0f904b7168c2f585f70fe9093e2d58a4c845f035421441e1804e2bd2064c5b50191075e334866720d24354030840909b219bc33984650cea0a348f183210679074e2d58bfa8333199c3ef414f89922d6a09cc6271e7d03fe317822e819302dc37740ad96b2212204ac4811ae1008601080950196004c05680ff133102b600980a31d564bbc05640a3972e287c5eb92ef014500860108095019203fe0da899a8193032c9728021812a032c0098b97143e4bbc010809500262e5c9778bb703a62de204ac0950272032c2d48eab1326224c2418976812b04e406580950192053c60f85a90f8e199475589891a260c8c07f414f812a032409c80cb0b52053a0adceab12fd053e0a7866505623aac445907d1311053e4b38c77040a13fa09cc01302722f5c9ad8b270cca028e05188488273004c065809526b62c9c33282b101922edc83e88491cfe24941918c1e825f16bc6ed40c98c5e0322065ca51002629bc2d78623144a19942a140c98cce16e45c740958026025406489dd1ca23aac49c40c9802602544a4819911ea2774311904d11ea15142f6912e812b02540098a6f133227ec0fe864505c216347aa40a389062de204ac0a300260252058d1a92479028e05881990026032447a8dd90f9a028a064c19911ea27748c689ba8163004c5378ad51ac627ea051c6491ca2210204ac939133239444a44067995e332c11f8c1880674a1c1ad402d8d1e1d22009c01300ce02c401980950c5a14bc1b48361049e16f405183bb11922efc00b806117f2427436d86df21d642240168cd921bd028e333824b14c50256058852f006616f40098095002e3ac48d0804708f1025605880330a5e019c74d8013012a11ec0658565049247bc23b861d095a028c06440cb8c8219145589032812b019c32280b10c9a14bc0198e9b0026032c2b280950c3a04bc14482a923de411c2479066825f19140098067016200cc32680cb012a18742978e9b0aca16f409782f304fe42b404087f10b8225a432687d50f3a1f4c35387cd0ee6411c7eb84d305961a4c2f785ab089a2e1a097c6450026019c05880330c9a032c04a861d1d6241ac954852f1d3615942de8017208e04e413f906719b102563e6872d0cce16f42978eb11d3619043168ca516ae011c09c80170d2202541e4827f24660ac416484d11d7a0bb2065c01300ce02c401980cb05120aa406b815b213a033405d80a71986191432687cd20d61904161801715621a4455492a9029e0b2c09782cf03c2288a0adc52f04b5) (ReplayFast.packedGroup 6 0x47e063802f24ee1ac435a91270df601e487a928d077e08aa084ccd5184103462c68f76800f089c7b680070246366c068811f1e123abc36184251ee1034600382271eda04246cd80d11ee212440b1811f1e11058e1ed8e13079a3dbc7bb83ef068e31246cd80bd005e0efc025874d224e01e40ac815d10ba3b9a068c2271eda034408f8007844e3db47b984d71b360d141df82a520ba0e147b880071e1204240b1842c800f0fa41c5869d0eda44748a2800706f10e161ed83cd1c260c4c7b74345844e3db41c5810900f648641a68f6f0626051c709875125d233640b986fb1e120564773880d031e3dd462884271ee10a9635a838b076649dc7b883db1c25089e0258109196e32ec60582272552009407382a50a5e30da152c34b070a2f0c34d42379d5e065c07480e7069632dc65d85490fd21f9465e83e507fa10247b78f711eea11a424e8c211ee61b942768e2c844f04240258c0b06960db4076816d9ec201ec88a401b8d82030c028806f077e01ec79d801b24ca4b1c7098f611ef20f6c85682a5046e0a04207416381ca05b4954410981e2112c1a28f7109163dcc75784d509ae366c0628227021204dc51f88f1036212143be8781040e1ad46109277000622540b1422789623db41a5845d068a3dc426b8d9b018a122c7b98eaf09aa32dc65d84f309da3c247ba82271dce308482e86b500063cec351935689af01ec2b644d580f60e342b68d9a896312c42458f73068a3dc41c38eaf09aa366c08d8f0909e62dda26ac3b30d8641747848c2125d63b9a258c48b1ee60d147b883e906ea01ec757847709ce139405c828119ba3c2408d8d9b018a4324773822782da089a216cee718423aba1a2c42500f60d147b683fd08590d161a2848b026e0fde6618f6086f73084773434589163dcc1ed83cd1c263dbc08d8d9b06270e2c1a383ef246e49da182c3c12059035e1df836a819b0fb41f58f7911a63dd203dc07b0ac102861f38f6e80f702ac03d80a9060a171c6cd802f01423dcc03d83130aee3dc427992690d621ad435c91270df61dbc9468ee7019a0efc1e080d6819b0c4c2bb8f710176029c19a8079083e399c1f3837a8143171c055807b015202847b680cd060b3c244578f60819b366c2bb80cd1ee108ae77380d784563dba068cf09019b1b0c75740a188ca01ee03d8f750aee3dc42788f0901ae3d8203dcf7501423db41a28e13060a3c2406880d7019a01ec7b740cd81a2366c01780d7019a15dc7b883eb062602ec1fb841f10321dac79e91270f9209642cc4305860a15a21fbc3bf09ed0c160ca85771ee20fac18980bb01560c143b68791083e0efc1e08f6f09aa47da182c313228a49da066c0570aee3dc41f5831301763de47b080d71e1203347b783470782107c277876d0ed60c1436487f8819b3de47b080d301ae015c0668f6101ae3c240ca85771ee20fac18980bb0156172c182876d0f22107c26b83bf093647da182c313223a0fda066cd9b1e1201b42bb8f7106262e043579276800f001c93440a18ac23dd41828569019a3dbc05085771ee20fac18980bb09621abc35c878f0ede4572258c31324ed03362bb8f7107d60c4c307876d228a3d8406680d30962384a307c3130aee3dc405d841f07821582182c3050ac3384c1a2c0cd1ec10c162bb8f711eea0fac18980bb00da3abc029819f060901ee6cd802f0aee3dc41f5831301520f0403d881904b2443479e4305860a0d143b4849b083e0efc1e08560862715dc7b883131ee60e342b4c5c71b350dee1bd8f6e86270c4c7bb4561a0523dba189c60f258e183c2bb8f71017602ac65b8cbb1ef20fb43088f75203a0d2c3cc85610ad23abc029819f0b8e366c7b080cd01ae384c784806d09e219d4733845b009632f418992a91ed60564143882a8ceb058464283088627029c05488c906251846232860f8aee2e342e3c0d31ec113de1a684f68aef036c7b0437b82b2057477380e506f512c693b8d9a89430eac37742c7811a0b1c1d586691e02092c30c861b0c0a18341248e7b0e6e0e5c60e44959a2e0622163c14d089239ea10fc5770af6102c63e41f58c7219620cdc5a1173104061b38101033617141cd419b873640c466180a904a504062a78667058e03b433a8669077e16f412c835f17f2171c36586cd00aa040413f869f1fca00dc1e68c830f6a1b9c3ae819b043d0406134875a81db18b4179808d01da431450480e50202404c0a284951fd202d46f0410181da43141798a0901ca040407690c505e6282407284a1104e2134413828905e603b450490c501ca07d43378845094218b4258870883eb19bc07690c505e62824072862d0c1e18441b381f5118a193c477858a8e6f133c55b873709652136508815683eb03b486282f314120394080c35f041903b631680ed0202199c2988845197a12840fa84cf05e6306c31d8690908b0d7c1b38841849600aa076c35f05e6133c08081f50c5a306c25080ed0d2107d608084cf0c5a0bcc60d8667011a16f428891cf0492071a076c2f3099e02340c481010cce18b4298884101da03ac5c941018942023426782f30b7a07d472c835f020206245d6820d029a34da080c35f020221020fac1d1094216f45d6854f18f202dc0fa4841894208345d645af98f641ba250c5af1082133c316808d05e616f40e790c51412039416f835f0f5a)) (q (ReplayFast.packedGroup 6 0x2847b640cd80f2000473380351ee23dcc7b783c1019a03761fb8d9a819b0e3415240799ee203040008e67006a01e46cd80111ede0f0487a82a50d7e2e3487e8465000e3dd203ccf710002399c0948f091d5e0334060803507820c2466a8078819b00447b740078002001c733402f805e01ec00080e2805f122c8564011869a00047338011014211947ba8eaf033e08a436e905d224e1ad493b8d9b008204a4784848b04f60cd2008c0111ee20f3401740118022366c24580dc802303040668f6d07d20004733803500ca1abc86c837900223abc1d9905d0002399c03d86c3224a04447848f6b1eea24141468f6081c70f5466c817d215903768568e13018203341a68f6d07d201041b683bf01ba3db4000807b1d5e11dc0998405120a0a043d9819d11823daa06ec0011cce04a47848eaf066a06440b186ba819b0d342088f6d0002399c1c38b8d1ee601049a4812909160db47098f09077e0cd49578eae814301ec06680a1023d033603d8f7501ba330406640dd880601ec06e90290936038c1be8f7081c70004733807b07d63abc688841b09e2104c0688f091c2605bc66c40dd88060efc1e683d51ee2384c06083eb1d5e034603680011cce01ec06f819f218e08a414086dd121e449c19a8f08819b366c05080011cce00c477380cd077e0f341ea8f711c260304757815f021201e2066c373069a01ec81491bb054e3484626836d06d61a0c7b8804d0522004c37f40a180f611947b9838d1ee2405c1e684af2376109a021c15902c2480c709402f87f6037200dcf730362000423d8132800f49447574001805e006c003807b00020f7c26384bd1c26010c7b680cd01423dbc80b83d11f6e3dc47ba851b07ea3de406092eb1dce0bdc757877101c6172c16240cd80863db40178f73070e0e2c0ba8f708087000422e801b00864aa2050c01b00f600041ef8e13000e12f427583ef068e02846cd8eaf02363c241bc8191017e0d143a8922b02ba417437d8ee7022e481497682fd03523daa050c01b00f600041ef8e13005e01161898f72800301147b880011eda00bc7b9909f1b360e2c0228f71213e366c00d92031c26012c93b86af0d6a081c3c080a10896043c072842c814300bc7b990e1000d01160008f6d005e3dcc00d807b07d20e1c022876d0ed245140668f6f0142384c93b8d9b02363abc784819102c502861ea8090808b00047b680a1008a00bc7b9838707d2001c27580d11b36031420f83bf243103460008f6d005e3dcc208800702363abc3568f0919ba0a041134045805e3dcc1c383e900f60d347b780cd0eda047c00384eb018a0114115841e819b00bc7b98387252102867b6802f1ee60e1c1f4801b000e13ac03d80a1069a0d747b78cd91c26030418240a188963db40178f73070e0fa400384eb090a1df43bf90d90eda051c7b7847709ba101493191f9077e384c060841e800300bc7b9801b000e13ac02180cd1b36046c954844b1d5e00047b8851b09aa12143be83f909ba081c976837a800303346cd804300364aa400380a11c26046c7848001196e32ec07385d707b20ad481340cd8086006c00380cd1ee21fb495480e706c60342073c3fd01bb01ec21440cd8142384c021834b005e001c06683bf07823dbc2279028819b00bc7b9838d24ee1ae43b786b50df602f400d800709d6107c1f583e71eea3dbc4028ee71ec24a340668f08814300bc7b9801b00f642bc9018f7109ae366c062838d008a1db48a2800304de3cea021c07b01ba03947578ee7032e010c70991430dca1dbc08f80458036480c7b8807b012200bc7b9800709d603141c680a080870d2c75780e51dce065c07480e701ba00bc7b9800709d632dc65d914321fa417437c86b5251a3c2408d8d9b24ee0e347b88f7707fa1fa2017c48f000d006e0178e1302f23c240b98ee7031e05fc0218159000e01ec00d83db222601140bad09f1b3501167b684eb196e32ec06181bd0df245140228f3b00060e2c7b08f730ffa09e2022c26f181d006e0178e1302f23c240b98ee7031e056400384eb1ee2031c0de86f90dfa45143b7801b02ea366c5c6800301423cec0228f6082eb3dc400d8f6d07d200bc70981791e12001c2758159018e048c7b983870709006e03d801b023f33046cd401b805e384c0bc8f0902e63b9c0c7800709d605647b880c7037a1bf43b786f9228a05fc264807b1976006c0018f3b04fa331c050804519263e3a050c3bf07aa028420f401b80be0d2c0178e1302f23c240b98ee7031e001c27581591ee2031c0de86fb02fe010c234838d1eee3dcc22d85052516486409f82371412006c015402f800e056427584d71b36103c784802f1ee2047c1c6848f1ee5047e05e9277023e1ad47ba86fb100d00be2588ee702ea103c78484d71b36001c65b8cbb005e3dcc22d827907b20dac2a68f76805f02f40ac84eb00f600bc8898f6d071649dc35a86fb037a20340c98f751ed60ffc194402f805e02f465b8cbb077e0f6403c90270d823dd437d880c8963103c78484d71b3600bc05e8073000e13240ac84eb00f604ec94681870df21bdc33d914521fa449c93b8079077e11a464680070a063dd475780e3022111a6264852323ba11945c6440f83a2001a1c2ceaf068b064498381630de90a9693b80bd191108ae1e08e12844f0ddc7b04163a1b2081c1bc80112285) (q (ReplayFast.packedGroup 6 0x6ce83b87cf23b20af20d4c1fd16e5010e2d68042833f12a4828419d85de04041d341978cf241020cac4c9161106460fb84ac831f19dc2e990b082ff08548d240c58d1603120bec6690b5d05e617187d482eb14dc1ac406b8c1a01aa0b9c52f0e9105b62e883a482d30d4c20191030fc9059631f825482c716e46964161800a160a0afc5b9096d051e33282f8826b189c0d9413388860d52094c2f102d101ae302806a823f16ac78241178b4a3c3a08ac5ad04bd04462d68848821f199c334831e821319e433784a281fb3ccc33c929c81d316ac3ef40e78b5a275a072cb7f16ee23dc6b98b6e81c718a49a081fd1879037e331934081bb18a421140d181a216c410482630c5207ac16081611cc5034610485b10d6503361af8544815f07f40578e6c818f16ac12d40c58d1a2cd2061c2ef060102f62c081f4814319b485a874708220c6c0d88e8a813701342a9407b9bca01ec494891311fe0e647e940999f5e3eac1c58db280ff16cc350407b9b8a0e2c7e840798c5a352a032c1f113324af44fd406386ba29da02bcb6717ba06e449640538c5a2bb201ec2e10079014626782f3011a1252022c4c7198d010e31492d2807316b431481fd200d00c62d48205262217dc860401b8b86178a001c03103e2000a005c0471815000e2c680030036084c1518f4b1f1e339c10082e7008600e44cc8eb9008a0484005404584263ae47a581ff1b62392411880c305860144022806480a3084c7a584830902080c27a8728801706c423d8d3f0262017c2aa800b0b5a27ea005c66d202a42d4939870f07da031c0058242808b1abc103873880730a8c7c782e70586084c7a5820106363c5c3a1811d024e1a9c7388eb91b6200e406f811520ba1ad4022893500c603147fc404585463e3c78b8eb905ce006c1098f4b0402010c2aa82c3024e36c418d811d1ce2037c08a86e3217208b47b482d11f2a067487e80530e861a9c4fd81fd10be3fe441180c5223d010e1098f4b00860c6c3a087cf0c9218cc4fb8f2f14d1010e1618ce7008601144ca87ab10f501161098f4b008a27dc0fe8a68808b3e3c6d881211ce23ae467386330bf2334c2e28e208087084c0618eb922ca017c7248f69132a1b5c31986a48007006c10982a30c9a1f5c3a3803104020c6c00185851f1e3e9c1738125025a0b0c7388eb91b621d5482e86b502ca459472440038546000c2c68f8e8007155400d864d0fae1d1c018820106361f4c35382a305ce0b0c2c68ce71f4e04940968e711d7236c43aa80c30dba1b8c82e912721721ad411680031ed221244ee8e411bd6388402185e71f4617041e786b680873ea41c485711f3900c61098454805f131c26480228037084c0e08c951a7e00bc1518c9f003626ac9888936805f084c0e082a3192a34fc4fc801b993e401a008c2490171001e054828f229900060008e6707ee366c028802f00363c240088f6f00e201ec7bb92c71ef200c47b880c5014211947ba8eaf000e037c0cf86dd21fa3a2488f912705023dac7b083270542096413485731c2500c6017807b07fa10a41df8eaf00f600bc0218e1307fa00447b78f77258e3de41f98031008a3dd2018c3f71b3602f40008e670062067c06882291dce1b740af912c80870f6c8894035931e2dfa017c02f0002399c75780df00223dbc7b6834707de015c00d8f0900e201e436e86c9224e0e741cf849b0b1e010c7ba849d1dce02640ac816f1c2600d403f86971ec209640ef82508133006c78481a302a5010e7b680111ede0d1c1f78eaf005e02641bf80790dba1b241cf858f0086155400240439eda00447b7834707de3abc017809906fe01e436e86c9073e14ac1ce81470086000473380df00ae01c403d8cb519723de42ab859122023cec01c869703c6026c24f8ee68137015c0088f6f00e2000473380df068e00e434b801b1e12069c364839d093601ec8c1809b03ba1ffc2838f71070e3dca04dc0011cce00e436a912700363c240ac816f01fa384c0fd807e80f33abc00080791ccd02660008e670ea2417403cd27d184244941618ee719de3daa021ceaf1eda00447b780011cce366c01880790086051a03cc0011cce366c018802f1d5e037c0088f6f1eda0d1c1f7805700363c240388b8d07163dcc3708f79008a3dd40cf8111189e1b7437281df0d92470c1cf837f0b1e173486380bd1ec2384c1348250808b006c3e18f0880871d448e1905d0d720264114402f805e3dc41df8f6d00363c2403d80431c2601146cd812908ee142c213404580223dbc022801b194e3c22021c02f1ee2006c7848cb719763d8490180470ffa3272017c3bf00223dbc03d83c11c26458c1348f608037006c0178f71018e00447b783f1032a01c40008e670086485475740439d5e0a04017801b1ee213c4063819500f63d8402190fd0df206fa021c0010612399a017c01b032a0004733802f1d5e0c2487e86f900f20a0404d81bb062a010a03cc01b1d5e000473380df00223dbc1f8819500e2431c06180dc8087325c7b0402f8002010c733401b80363dd4232802f01c601e40668b8c81c73dd403d83ff186103362e28e12805f00bc7ba40798002399c0b08078805f11947b680111ede000473381471d5e417c1844011814200bc0088e1281430fdc000813480f33dc403c8f73019a02841fb8d9b0fc209640b640a1870e) (ReplayFast.packedGroup 6 0xebc5fb8dfc801321840ba807110c2003405b806d0012382c658818c8013218417981b1029a02dc315807100da00347138e1b04d631c43288008801b029408381748013110426182f3031619a4038806d0966389c70d915102420a246a3825700e201b4705824b0b720034004809f00e201b4025834100560cec1a585551c620dfc3a8905d0fa237b20c6c0b70492130c29082f30399041e15984c30a4202dc05484c305e60734083824b064505f641f885b10ae33c43c6873502ef1e0c41440b7811a02dc037807102fa218205bc0b7098621840bb808d031a105c425418d85e618ac037827318e23bd432a8efc82ef10ac8bb40b7816e19dc0bb818d10c2052c0a681bd011a05d20dec081010e0d042ce824b0ece0c8a0c6c861011a01bc038817d80da212c844885b10ae0f1c3c48cf082ef02dc0be834d0cde05bc0bb808705e618ac12582690b3600ac7fe80eb0c3e193c3288f8e82fb0234430817590960546436807100da0f1c3af8797227216ac037859717fa20fa05bc17705e618ac0dd80b704c21a2208fc16105e63a3c08f80b780e201b433486d3016e054461940b78da6430c334808d2222095c03080b707710586414881b00da20fc3c18731031a04520a8cd3702f9047e1308ffe82371fec36941198f6e21c206ad03b0f0502663228002812316b44d340859a021fca03dc1f514cd015e82c8d0b00ae0d8403d8103108101ee2439059003210e4133807b010a146c23b811b08e6049431f8c7f08164cc48768b7f1b8e3f641c68fdc810b175c03dc057002e0064243836326420eec36f83610b7a342c82c84390c5e409c03d910908da14bc8a88cbd005501ee1338ecf173a05448768b7f00f61f143b18ba117a62fac1cc811e80f73424682838719fd015e01a93210b7e121c02b8d07079a01ec1d0906908ed01ee01a824b1649015e01a85bf20b2015c042807b09c2138c05c8091085e14fa048c019090e0c2c36f84c504ce43b40b085390c7e41643178cbd023101ee01a84870b7e006421c847708e60494821863f18fe3094643405780321b7c01a85bf002e131431783e3204e175a01ac07b00ae116c0df908908ee1ffc08d811d08c200d202bc01905ce01ec00c809108b606fc02b80d5013225aa0a8cc7f1f3642944564099861643b404c40d581962de418592bb01333eac04c8faf070e03547d6405780f611748448019002e18bc02b817504cd024603d8dff0122381403d8f1f037a3c841e08151037e3c741c3848b1e4506fe1a58df8837b06f478e8bed084906f678f8425012238142438f2301aa0c4c6c240d581aa4bdc214415196f2032c5b4407b891641640489089003210e4832926b00f606f40a88477024a31fc561834b07fa0dbc026802321da3794637891c837b02d4092c477179a11ca03dd06520b2419c03d81a714b501ee82c906520ce10e422f83d10d06310493580912112006400b815103ba13a48ad8c7f0812374c996859d04ce25ac8d090ed0b12440403d4091824a0064844848b012202ac6b092e9087237e4683835106964cb423b81bd1c7e137433b932304ce06fa0dec477211233148334125a1120cb400c843920b2122c520864b037a3104901804720ce00ac1a5846f12d616240894119803210e4317863f0f36169a07fc017165a48cc5c2405983ce09fa020c0cb1331006600c8105024a37d42458d990812202c1c080410ce219bc33481d72266136488190df035a28d445583db0232285a020c643087218bc0f48515072d006600c8d991bea10242458105024a005c21c8c4124d60d2c17593550056442434180ff008e010416e827f09b604c200cc48b1bea049432184390b7e31641b280190242016416d4019820a0494321843908b611d46ca834b09a61024884836f003219bc33491330f6a0a4c26c81ad1155006621c862f00320862082c125020a20242458532820b122c3398613020219a43378125021a10e416c83bb00c2202c8f783831b2a075c26c81ad21be251c40b8247020908ae36d90a3206108a60028ff0824b08ac08682b70916005c76d86830e29043609282b7057208a4085812505720adc30d85b90c86005c3179059045a0d941b4810d046a12fc59190b71be6148402688e9004609fc36285b90cce1a4437f83330b1a3f1211acdf5024a08b4086861b06d20d9482c85b9205216742e0804d258e008c07e8b19172a1bfc69f85e4821b16e4333801706ae021c086804d106e0aca116c12504570ae415b8229969e00aa103c2bd14cd05d63488300824b199c404848b02e9048e3488b2c8033009c00c80250c864d54091906b0c06081c092844505720094651822c840f006401282290202338a091c025004e4d5400c86430246049609288df0c86497420484450572009c012860303c22b8c1038d9c824707dc091822a845b01e4824422b857214240138019004a4d54321925d11be102492982352091048e15c8027088a006494581230c5a1b6c03c8542845318b423c8aea844f02a48e340b18162362210ac04d0795081e888913284070dac1b88047104907fe31b87950bfe1574218830c80771b3401d87ee837b06f493541fb8afa19220fad181164107ae76f8db883c7263459041dfa0a225da0dfc4671a7e2fa45f2924f0f463a845e941bd804a297430141bb85e60c0200dc5a10035))))) (q (q (q (ReplayFast.packedGroup 6 0x77a11ac637062e424484141fb80d21f3438d8091131a26fa0bac64505ce00040fd8174815b032c056411b8902046a119c0690f9a1c6c00981f703ba0542116c1f70f3e06de9ae898d036d086631184670f3d07ee5a4919b116a2a4c07c863303f5037e55680df1369081e07c8f62840719141a141f58b16033205bcc45016d061e0c391eb0315078e6e5820283bb1d4c4c689bc837b16ac0a841b380d2310a0d4c1e314cd05d60ba893c830316b40d441158bba46a408a41779cfe17f46e741759342280a0b3c36126aa14d43638552812316a40484165898e040402941618b5a060203fc0690f9a188c8c5879e80d301a403f905901e2006432485f10bda05840b289fb0a261e9c3918019057e26b20b2c16100d201fc82c80f10c9217c42f585ed02ca29bc2d684a682cb16b473f416180d200641b184ad03ee05944eb816114890596034801902ca26b40c0815082cb01a432485eb0c4605845289089082a475445941618c9217ac31181b3268101fe034801900fe05844fa84ad0b5a07dc0a88a6680ff1934241898f00d2006432485eb0c460d8c2568b6b03ee275c03f8a448237120c5d940698c9218cc3268177015e05d4326847b0c9218c40b390f300d20e0c08d81650c5a14bc0e688e30cde19cc8998293067d05962de80170c0e185430c844508d607340b2820d0126004c5fc82471fce03b495481308237193493d86490bd6046c0d5c2750355046e24081dc80d31924318864d08f605d40b3927b015e005c2f58645267a47bc8f684e109c6181c30a81bd039a163408d85750b7225a48138069022607760ef8b78839b083c0dfc367002506f630387871a66024a0d5cbb713123aac52c418d931205f68288a5882ef2ee42408b7a815f05dc32680af18d212040734177a4f61932057c6490bd617c432686230d4241dc85a817709020e344f680af131105de4eb8e6d12ed05d601e81679476193203fc1b300fd05860658bd6809b013454d41518fbe17ac2fb9130829b18b41d4400980120b320a5c00921ad051e0048bf0826b0024368411f801246c208dc641153208cc2ba4119a27234e208ad051040a3a9a083c53d0aca117a016c4bd09ba00b2063c66702020c7a054c0a90156205a019c31b0b5208148b4873e80372dc400d8bd30066032c5e540339322006c5e980c70c9a1f3438d810714be004c2568ba91ae22454076803313e1041e0fb801b17a6031c32687cd0e36297c4c68b1a8037124400d81150d1602f408341158036031c52f81151f4e1604083411580362f1c20c899122f6031c3938d271fde41442c08bca8037006c0834033a1522c6a00dc991179e18ac0638115178e1a2c24c921b22f62b14111801b17a2199c2da853103da3e147b380010c8e11c41448653205e4c8c50b8033076904560638419022a27c42d685e90f7a1edc24882a319c2337c3cf4115883213ac5e78991018e1edc24881151f42284432384e920aa2b142ea908e822b2d4427580c7084a1c9c0768915191606e478a40c7822a2f4c240848317522f1c82c8a5f01e2032c5e58363018e2e2a08ac115020f041c5e54115932211ec8bd8b51022a2b1408c8ba908fa2f1c34580bd179e13e458d411988f60454562917b16a20d8c5c58a5f0b5618a40a38b1a822b18ac23d921b0c7a0b8c5e3865b08fa19bc33c84a31751041e52f899120a217cc2fb8f3481ab16b494940d39982034c7c740b78c7e481a052c0590e55027e5338a81040d02260ea84c90d1e0cac0d582aa810b02348f34071882e16ac5fa8cf90bc901be078805080db189c336400d949e22c403a89aa801300340048863101e4b94414400d801200343e6864d00de20a4044801303ee047a006c06d001a027c3768071014a299c8448084814b01c418a80090c8a015a04fc72d016e027c052872d0012032c08c40a580da1cb405280ed022a20a2052c81d0f0620d2036c72d020e01b4052409f813e0efc396811b03ee035208dc0090026046206ac82900121c6c15e85f701d102de40f87831071027e3b0811a811300241b188470902215a038c009013e1924414883f00de1e0c39987350f16305c0fb85eb00e202dc4314071801202240378071095a216c6788856811320a409a88630c5a002404f88430c8a20fc32680d5011211ec07882ef0b7a41944ae9032826b032c004411f982e20fa08dc07100da42ea08ac72d0dda01bc03687830229046641187831075045668d87f6820f20443c1881481ff188c3cf89a30269027e41487cd001b1cb43c1883e8013027c40d800d001201bc038806d10b6200c07f885719e21e34379811481ff21c408388610d16002408d84c501fd041e004880302320034438806f00e201b442d88431a0206e4375816720fe10c421984a510ae134c31d82fa801b20fc004880310e2041c08f8861092603c4006411f80de01b442b81770e661bc408acd1b1051041e0838d010dd644e40bb41078232210a05bc62507b90026438811f001102260378089103502963888114801300240b0409f907e01bc044c829217e203a004c00900de01c4844817c80134224004400d81aa20a2004c00901da02dc04f814b001a16fc07682f307560b1c72c88db11ca09fc0148088813f1a541d5800d80e2218c294886c8013130c05b82f310c200240c3884b0d2a01bc0368151082e) (ReplayFast.packedGroup 6 0x242568623003e066c32687cd0f9e1dcc0cc801b1652037c31a8a6513d90666298850f002616ec3808f010ac606620cdc153095a007c01c8481032b31a43e0401f8072054c0048531095a004c1af81bf0a1e007c00d81950902046c0b2929f24f6259455c8297162506560a980090c8a1f9c0a98039001214c4256864d0026143c0df835f003e1f4c3ab81ed1092066c0ca85df071e0dd463a419b8a6212b4009850f037e0d7c00f85c1032b19343e6877300362ca4396801303262ecc0b29008832719343e986a701f710642f3401f800a1c04780824b0ac600ac39e874501d639ea004c15300260d8c0a98039001203ec33084810c9a007c3e640fb957200e40a98bb1001329cc5dd8e5d0c921f2c39287d30eae1f343b9871b04ce004c2408d711186222473282af0146059448d844d08a610648cd8437086a03ec1c881f9047e00220c5c4c1003505762f88635057a284a0a9c0cb00ef01dc028c05115a901de8448077007229bc95d8153256e1f343968c5f164d02165d18b2680ef021403b415b95aa01948cd4085806e032c01c815d010a056c01181f70316120c8cd8ac68317008c0fb80cb1a9e2b520adc0850196057401b81870996056c56a418781962f82042c15d006e032c01c8ad517ae3fec3e6871b010a073c55f90c483074604593408580722f5c2418635004207dc1e18b26809700140ea8c1f0d1e0bbc2df808520260234506804b2186085c8d0415d80aa00dc065803915aa18d432487cd0e3605745cb8abf0109057600280cb15aa18d460f8be30b420b9202ac68f05de00dc0658ad5055e18d48cd87f503ee03c422b80550045054e2408bb6829f0b9c0694147800a187c0f48adf0575050e01c80b7084a31140c1413586c20da4464412f8c52401a08fc4150071039e2d0817681af005c2f740c18b5a01fa05fc20b0f3d02ee5718369100101f61b1802280ab400c1eb4051806e466c0fb802303de03c40658a1b08ad00de0658a6e801f14dc4c14005800a48ec6724005a476001402a82e119f50016316800f019629bc56a8c0d00aa01f4002829d001e032c3168ad51cd61f3c3e6871b0e5a014446a8a6f0c5e2edc91f89250c0a18ac01081ed1dfe00dc2038ab680a318b4537862f176e48fc4928621153e462c59391810d4203c4028935a801f18ac3168be514ea2674102805500fa0a7c007862d0c561634657407d8c5601f405d8a75133a2b745008d890e3e1e948e440bb8c5a084c31581c117de3254310899714da27e49698ad280fb18b403bc0cb15aa0194033d19b14dd015603b80670c8e284414690d3192e1d3c0f6805480ef18ac03382e719d618b487680cb2575019e3048067051a0a2c16e4067a2560b0c0028c9705521d3c1bb80bb00aa00e491d8c991a56353467d857105a234d46878c6507da0a1c0a340558c5618b400182590c5e00e42c68d2b18763064909806701ae1af201bc6050c0223942f040058c5a18ac2c280c119f60cc464c83211a1e064c315807d17d2181433e80e704b201dc05a800520564c8c69a91650e06062c6658c3b195e01542ac8037017e34641a985c9050e02d40a18135077e1cec1da849b09ce06846984077818201f4073825919f60cc464c83211a1e064c33f868111aa0f94002852122ca1c0c0c58ccb1876061c6578055050600dc05f8153023e3204893815d00ed039e316862b05a503069538a110c12459487882dc800b18ac00293311a6901f6073814f03661f4c35387cd032a1c0c61d916519962fcc2c785a924aa17a40cd807d029e29c203ec0c107da0a142fd8339025e01f435d87590b9d066e3178bb8832b053c3168bde829f053c9248d3522ca332c2ac83731a31062e3168692829f181433e80e706764c8c2ce840b065d039e0028d3501ce2f9c31680cb18b5039e2e1862d01962f8a041c0b5029d00e64bb8a4501ce00e404184a924422dec2c0905116f1039e04180e705c6020c0c5819b0b021a1a0c5cb7912ee067c52240e781061edc59b8a4503362ddc0ce88f701ce065455082af0336062c04184a923960a42073c5a90b56039c5bc80ed16d5067655082af062a062c04181b9033a16a45bc829103ee255438e419d8c5212a4949419b96f600e601c8b7d0a561554522862907a6066a01cc977148a00e40cf8b78807300e40418af903be1a34522821b16d603b40ce851f11ee2dbc02e801a84372914041917b095201c410d41df8aaa00e40418af912ee12a459b84f9154229140ef8b6b00e2486c5bb41df95f214c4076870111ee006c02e836316dd00e64eb84a912ee00e4522418b948a1a0c342867103be2de433b92330b6a062a10dc48d16ed062e4bb8b7d148a2be412e89d681cb3a5c533408396fe020c5be8623095216845e0912f0f9a18d40348aa081072dfc4c78b7f0106039403487cd0c4612a472540e593ae29145bf808300d21f3438d87a103ee004c25680ed16de2be490e88f681072dfc0418aa10c6a19243eb8747062a255418b408396fe2a8473582370106289c4e3919b03de07dc0788013095a2ebc10d8b4881071f343b9871b16fe29148cd81ef03ee03c401084ad01ca274444882f109a2133c0e792b303162ca404183d513a6032446840e596fe12b40b280ed01c908de2d688a280e318a4038419583be2de2063c68f028a031c0ca41df8952)) (q (ReplayFast.packedGroup 6 0xb8403586411bae11e4077823105b501ae033806b00a9013e020805500ce01a43e68095011235c48cb871b0c46028c428879f11ae263485481f700de0d9c027806b84060b84035404f820201a43e687730a5e19040df8479009e0662051c623017d025602a919700d21f3431180951cbe1e7a04ad19700d21f3438d862301da08b40094089a6ba28a2033c26700ce01a43e68623232e1e7a033c067005a01549ae809504ce168404488e716aa35cc0828b48812b00b42d08bdb0b42099c03487d70e8e0c6c02a8067011206e449540898b5616840768b9e80df188c5e080a280cf099c03487cd0e3601043118e5f00dd00b6016805506c6019c042ce5f0082188c05787cd0e3601be3cf85f70cc227fc736882c80cf00b402a816504ce0224016805502ca099c03487cd00ce03b4311935f26ba01bc5e08bba805b015400981f7010a00b403487cd0e3602541369197036e491a04ac02d00d21f4c3538095022316ac074ce61007100b6042802d04cd021602a801303ee39a404281110b5603a48c68a1282232aac4e08b9e812b01a43e687b1173e16545cd408580d21f34311808517822e7a042c5ab00fd01be04a803880cf041400f40558196019c02a8a1f00ca1f7c53740679c82015602a80690f9a032c5e28be280ab019c037805504cd01be0c3801902a5019e0658be30b4229bc0338069010a1f32033c0cb14de2b540ad8e6b0f9a1c6c396806f0196044401081f700cd044632280030222099c0dec0690f9a1cb438d8191819629bc037c06f164d044613380690f9a032c50f82188083032c4cc89490082007c03487cd0e3606444b3404192920444020888b1ae62622088c041037a0ba40e5887501da044449c41cb802607dc02081bd1292072c23f895b042225e20e5c01303ee252432687cd0e3626344b341bd86c6004c0fb8949003e01a43e6871b131a06f44ac40a9a61e006a020c041015201a43e6871b039607645338b21032306444c641d98152072c00c804106c62aec192807e8397072c4a480a900d21f3438d87732302355c4ad41cb8396222c4a480f91311072e0658999039603b405480690f9e188c0ec801b144225fa0ecc993157602a20ead2fb2365072e43a8623015201a43e786a10b5a24e2054c949001207dc8cd8952814f029c05441458b7e093c1f141138966006a063cbb90446262204cc6450132008c0018029006a372a04cd08906d5022655d807e802319140a98643018e2aec0ed80110a1a1404001801700ae0944089850d0a02005c128850b200616fc18183a10116302a008c0c7091e072c0ec815315764cf4821809900220224089c46700fd02260a980c715764cf424781cb03b2410c6ca861503b6022415a8099002241a49308d990c86131c2df8113048500462dc87170806004204cc0c703b60262063c145018d061e06580e0828b054c321848b1b3210e40d38f0b04b2202a063c0cb14de061c044c1cf0112074484481b101964aec5af80cb06321d043e792b71a3e2482044c1b1039e01a43eb874701960c6c5af408184920dda033c06715a9014e5888c8f14ad012e0298cd700960daa029c68f03aa132402980ed028a02240638081010e08ac5648429091e145a115c2e10455096633484bf04b109ae31487dc84d316fc263814684c7005c07d42618746006a037c06f2301039e33080e6800b0014614425f800a4c72084c0050211030e00280c282d300140b441bb800a06ea12ec0050e09096e00285a284b3001421d4255800a0b2a128c0050601091e0028d228487001451e4133800a04ca11fc00520ad08f60028c1a846f001450e421d800a0c7210dc00515e5082e002877483df001423141e9800a40320efc005202506fe002906c834300145ff419f800a32920cec0052281066e0028cbc8333001410e415d800a1ee20a3c00520c504b600291f4824b00148a84113800a144207dc0050d110396002861e807f397c03f401f81f6007c00480e5007e054c08990310156419c21e8147025a04920a3c54f01a5044e07d8153097e122c08340fb83ce0022072c15306c600240a980390a9e007c21280fb01ca044c1c68b451b61044e2a78b451f450396002811302a600242a7801f028e03ec1cd84250aa203947f7845906663e8a072c00903ee039432687cd0e36353c0ae8b33044244ba089c1530012153c00f8425033103ee0a98009003e10942a7854b0aa200e407d8c250916044a07dc03902a6002400f86670a9e0d840fb81ed033618c406f86490af21f343e985c10e361a9c07d809e83370d842a586c7087229042458131069211ca0ccc0391b7e3f141c6848b1f95051e245815304ce199c00f84250012153c1b0854b0aa2191401c8113184a037c21c82e7028d037e830856f08061fc200fc1530012007c0f384fe803f0da40a9400982a612b400f815300260024076803901be046c8cb8e5f109106561f0879e81bf001413382f1002616ec57981d512ba182c309801b0f5a0c1c07f92cd0db22e9c030852708ca0a6c609823d0afd007e0a984ad0072037c00d80ff00260024076801f032903fe24086a92685037e0a985310026143c1d5800901da0a540f98441000a3c04333855f0791007e33585eb0c921f3407f8ae08013054c00980090a62007c331866b0bd6006c3248f010fa617043df401f82a6) (q (ReplayFast.packedGroup 6 0x8616b8a50803f00540048e9f0c92003c008800301da004c0fb802d0f9a1c6c268898d1642007616b8b06802b000c0078009002203b4009864505ce09942c58f8e801f032c6298011000600b4004862303661f34007801526b61e7a00ac33704962f52007c00903661f3438d800f0e5a1c6c00181910021003e065802103ee2c9c4c68a6e8007004401686670196191400a801d18a6008c2d68003001e16dc00f821b0159008e00e80cb13f50076008802d003a002401181b30f9a1e143d784a10036133c377839305e200bc678813b03a900be016800903661f3438d87af002a007c0fb903e8047005400f8011005a0074268800903661f3438887af03ee005499d843f02c22aca00ec645002a00240d987cd0e361c4401687af03ee07b402082e700024cec01789a90446267a00ac0cb002a314c03487cd0c461e7c03281fa802b00fc1b38009005a46cc3d740118022007c016810d002900460268039005a00542dc80110a62002400e80230c8a162c01b90ab009e123c3f880c9029e176c603404d8072002401b81e5003603fc0264037803a008c0fb8037001201340d987cd0e3626345908d7305ae2332026c009003a008c0fb8037036605443e6918f1fd9007600486450b1600e401680110a620024287836303ee1c040d9801b0f9a03fc38d903e8023032c028802d002a0434008801d169900460168015021a0134008803701962f8400b85b90cce09a424781310b8a00f404092c2809b00b400a810d06d500f62e28793014900de0658a6f005a00540048645006e01a43e68ae3145216ac0fa8a50806f002401b8a0f144a19947de8a50806f032c01b8a6f005a0054004853102bd00de00f8015001200b401b81ed007a05943d781b303ee1f5c0ba8747180a0c5a01eca670012006c00f8a7114b2363c2198c90805f361c4c689ae802b00240d987cd0e361c440178015004605840fb933b02a226b2017c00903661f3438d8711005a00bc3d781f72676226c4d68c5d13d900be0658a6f08ae019416040158082032c1b1805514de0ac459340098012032c03b8009002a003c004804d007a00b400a82b9055a01a43e6872d0e361f3c033801b00de01fc09e82bd057e07dc0788023005e0bcc82d8249010e0bb4464813b010601aa037c62316023a82035c0a70b7214dc40b89690759019e004804d007a00b42dc801505720adc156861d00d21f3438d8667097a051c01b82bd03ee008c0dd8f0702c60bcc15e82bf03ee018e078818e802b00f415c861d001200b400a8063037a12d2031c039001201a403181ab00361f343b99342802b0024065802d007a0adc02680630b6e0ab403487cd0e3614dc3338645052a000c1d5821b00fe02440fd82bf0e5203e400a4063809a131c01e82b9056e121c031404d807a0ab403487cd0e3600240208055005a01340b6803d0012006406580e10c8a0ae415b802d0cce077c34882df042e24c40a4882680ab032c4fd8e6d14dd013601e82b7001201545ea8020807b00b401e804d0492005c29b819d0036199c2d381bf00d21f343b9871b0012032c0338187099e023482d80f100f6204c5db4067805a00f402680170a6e190433380e504d216dc2d3819d034206fc004864500ce055403582dd0462082c045858d00de108467481e30a6e199c072920103de11ac164406f89c600440d7406b8a6e199c13480170342169c1878a1103c5019e016866704d2131c00b816d0a6e06fc0468337038e28341128af711e63fa4049404d805a14dc0ce8009019603044fd403d809a00f401685370cce169c00480cb0496082c070802d0a6e199c0df808700aa00848878049039e04a202ac009013100f6004803d01310136004800f8c8a0b540014009805a14dc3338009009a004c00785a7034231aa007c04d0012003c30e805511920e0424791ee80ab0ab401c80690fa61a9c3e6871b039a004c0fb81dd057a3984528404d86ce00b4004800f00aa05b426385b50cce2b8c02680670fd611e412a802b049a123c03592c704ba1fc427e8093079a05747f3851a80d7093426385b50cce13f40498477035a087418740678a9e01565718066801f00b42da866700122b8c29b800f0a1e026c0e2805500cf03345b040558c82050c0cf82cf016d00fe03487cd0e36004c0fb81dd046628a2007c00f0a9e004a007c02d00122b8c007803f01da4aa412580ee809b159c118808e807f002423c802d0012003c004802d0a6e067400d803900fe03fc634400f86ba02ea004c04d005a003c2e0803f0072007c08d864d0f9a1c6c00481f70326027a01fc02d001214dc01f854f009f00b42da809b236600b400f84d103b6013c347803902ca030c62b84bd003646d407f883d1211013e1328b60807f00e432282e7007e01340698f8f1b7e11c41c68fc4809b153c004403f8c8a0b9c004854f091e3f2a016c02d2112013c0168055020a00b401f805500fa00b4334804f00aa338c850804c807f019c01f804e80cf013c016810500a9013e00f802d80aa00b4027808500ce1984035935d14ce3dfc424406b80aa013c0428067001207dc2d0815080cf00240fb8e5d14e619243e6871b02a2466c1608ab5044203e407688c2809f00b40338a3b009d019e02a806700d21f3404a8089232e1c6c31181950f3e16f407a8bc1161e26348c081f701e2) (ReplayFast.packedGroup 6 0x14c41b386670035004e2d5804f027a16a404885a1002614c4333859f06ce092c010801b831603043f8801b06be00ac05380eb0226039420680be8043013401f85a9012204f400780ed0866008408c82068047008c09e85a9012216ac076804e8047168400985a9012216b4011808900d2003c0378531005e017404f80248047003c2d080130b520244014803f004601dc016cb21003f007c02e818a805316ac0274023807e131c01085a901221684009804d003f0d9c90e805d0e32030489c824b1a1a04ec00dc0ad0036029c015401d8cca1f7489c80b9019a074c5fa8d9709a60e4c2188d170185006632b87070c26160431c86cf00721b9c417806121d645842bf401598d60a441b5400d825200fa002c48b000a005421c8029042a001400a802903ce4d52002c019003a1044557800d003a022c002801500460242002c00d003a001400a841100322abc00f80908033003400a8091036a004c3338019002a003401a801700ae048a00fc0df003d008e0118b24803b0074006801501222c9400c80238496024a00cc00d002a020c00c401d8046109400e800d002a00d482c80f10286024200ec00d001e1a3c6a480af0cc6005482c80f1003a003404886251a81006604880810031008e0068015004603fc0354023802a00340a8401f94ce0154033401d802a00340424015802a4b5c00e8363001a013a00ec00d002a028c331905906c6022c2d5801d14ce18a485a401d801a028c331800f0c524c5a00ac01502060d841068015009246ca00ac3630196003403c908901e20054243805706c201fc8e680890046175c49d83ff0bb6326c057822f10661fc4009802d00f6007c03a801c8047003403c8015211203c403e811b001a015c0448487005a146c0d88022805b0034002802c80fb003400a8079090e01fc21c83612412422402b8089239a14cc04a800f00fa023c2da809908ee02dc0578833067501f6006848701e2001408e851b005b02bc331802c802b003403c80052112122c22e836101e21a4404b801500fa00b40074097887201fc904860b0b6a0ad407d407f800a10e49968105177d01e60068439012e048406580db084a022c37380790fce162c03f822881b7003424580cb012e047422e908908721a3c35692f7128e10a406d8b1700f2162c5a14097812e032e081810b06c207cc015409788ba025a05bc00d081a02dc20286630fe21f8c0098765022d025e245800d012e022c212800d087233dc03c87e7011d025e0ed86ad25ee08bc09b408f80fe39da03ac39900ea38d46a380e11c610066047904e801b003407e80190b0e10e4244932d001a1224925801924d6310407e8f330ce610e400282bb047d016e7a280d31b2500de0d380ca801b10e4244800d265a10e431d848922f600341c093550706001418591330249006631d8489001a02f42c086770cde059c07e400d8c7612248af4005800a0da400c81030019006624580050a6604d416c400d800a37d46cc8409003242241b18097001a075c58b400d838a001608486792616042400c86730c8610e40028109001a13342558d98801b04242658019099a473408484cb0032016c2668091001a007401b806e801b0064047800c806f08240a480a2801b0424265801900b6133404880a30cc600347ac801e801b34fc0068663145a00da006c05b028237c45b9800c8213053c084849682a316347af414fa5ae040c6fa834b0216200400981b50121051e267804f0b561324266803f014a189c267804f0cc6051c85a41498cc63d6205fc63f264502b605680bf003502e60668dc8816302c405b80b8828f105c020410d821a3eea08bc117009d050e007874b002104f62d68010804738e4647802f006e05ac011402d805a39fa094c00f01f2008208dc11f00f504367e1849d1de904163338d510dbd03fe0488205001d0096060818b052a006c089802524d903d604f811280730e1c01c40ef883a00e2070c38b0071037e20c803881a70e3401c40cd88fa00e2065c49b09d1032624d8156803712e400d40c38976006a060c3ab003502fe1d8801a8177137c00d40b789ca006a058c4e7003502be26e801a815b111c00d40a78892006a052c4c30035028e25f801a813f110400d409b8cd2006a003c0b3000d026606f8bc2812b18a40068c3480ab02c402a4093836a004a016c2b1055e00b2029c4130071000e00180528123000c5f2400d80060032047c0030381022e00186fe8113000c4f1408580062e52041c00319290206001852480b7000c02d407f80064cc203ec0031d9d01ee0018a4e80ef000c48e406f80062262035c003133901a600189ea80cf000c4f9405580062b32028c00316cd013e0018ba0809b000c597404180062f7201fc003177900de0018b04805f000c4e1402d80062a1a011c00311b10086001892c803f000c4d5401d800622c200ac0031739004e0018bea8023000c500400f800629d2004c4c70479000e0078011000603b400981f7001201a43e6871b002a06a400f898d0039007e001800f001201a43e6871b002203b400981f7002a00840d44015801201a43e6800f00060044076801514a216ac5144015801201a43e6871b0022003c00180ed002607dc01684d104de132417985b90cce191438582468013000c0078015002200b426880091d3e03b4324801f14ce)))) (q (q (ReplayFast.packedGroup 6 0xff496287c300ce020c7a4837d07b2180c7a180fb01ea127477181a302e205ea00ec09d013d006600080030f86018423b401380320002001c0010256000a003c1a500d9000e03e80850102001c05780b1006e007400185d900264c9401f401380fa00e2001c03700fa02140408007003a19dc33c866f0a6e00fc05491df012e083c12f81070a6e02bc058800318f2008411b801324c100fe003803700fa0214040808f003a19ec33781ed0af6097c0f18001023a01f40cb80848073477c2978ed6800f000400e807d010a19ec08e86790072039406a80070a7614bc01f816f17aa03aa01fc189010e1cba01cc03703da000408e801d00fa021433d803f02de021c0e186791d0a00e403e872f043d00fe00081c300fa021433c811d0cf63a1401b81ed0072087c297807d010a19ec00e867704fe01645ea403980fa14dc1ad401d806e01f404280810cde00e463c822708020ff400e85788073000409380631f4e3e8c0698db0806f022c00040258cc6009401b86270b5200fc05090b5098e22ea01bca6f004b0004045803701f210cc067917315050046022801120a2011a000c041000100560f4814480030004012802b019203f2000c00100fa016c04080050056032c0168f8d19a2033400a400181b63e340008f89009203ba000c03901c2000484f8da481df407c07740fd81be0002077c00101a63692062c0ef155502667ca8fa7018a033404c40f781be00aa079c0df1f41008e0408c9b2212146200ac17d176d004e01180128007005400140198046006400140ef80462d0205ec0bd000503ae011818e818b031400140a18142000a073c17300050396011864681b71f6c00140d5804644aa068c0231421032e32e80028193008c39340c380460ad205fc023066d02de01181c8816b008c59a40b180462b0a057c023124502b641080028157008c1db40a98532000a053c0232575028e0118b62813f008c100409980464a7a04bc2910005025666380028127008c8b84091a2a6000a047c0230fb1022e17180028113008c17a40858cb2000a041c65500050206345800280ff18ec001407d8c72000a03dc023167d01e60118aee80ef008c475407580462a32039c023169101c60118b3880df008c185406d80460c42035c023146d01a60118b5480cf1604001406380460a8a030c6570005016e32d800280af008c4e6405580462a42029c023152901460118b5e809f008c5b2404980060d2c66080ab203a1604002833c8067029401940478052240a022c029110100f69108002802300a44534001800612440018023002218e432e865b0cee19ec00085c5007a1ddc01182a31f1500f601e821280030014001801110623f046dc80e11f6615ac00092c71f8e19742aa813f18163d440f5804723fa38a485986af185900460018cf7008a0dcc7e2901d016a102431d93090cf203d408680c9088a03ac00840459f663f040708db919863e2a017c02304260194151805b009500b60168949008a00bc4cc80378b521a62017c023005e252402280f9006e264c4b980cd0092039c4bf899b003e259a017c003004618ec4a4804501f20564225862912e600dc4c98939005e0a8c06a89990cbe2ba46238531029901160118003129218a44b98875008a19ec00b89391caa4c2c86540458006008c4b98037132601144458875129218a4027899b0b4219b439a80cd01be039c1ca80f1036206140bc813b12a61c4c4b3404f911621d401b89931292013c02880ed00e225fa028c949133216a402881f71eb1014601180450b52094401b899312920cdc4bf841702721eec0398062809f24e44a48629006e264c2d6879f0f7a037c7fc404d8046084c03282a3193d012e011821300ca0a8c7a3404580960114445404b8046252407c8037132625cc066804912fe062c71e89630ef5012606680532672423427d4045806e264c26780a512fe16ac05c40418922000a01fc48d000500de00180232436254c4b98d6712cd00be01189730a82084c49c81f10546327c068402d800a2622015c02b005a299c314802f172200dc007402f805e00de3328b20805f03b44fa802f1bd204ba017c5ad0b5627d40768b90805b299c5eb92cf0a8d00ae533891f000a00a407c802b25b21eea015c0f90f7616b42d085ab13ea2f6c0168b90801f16ac007402980522edc01b898914b22ae40018023169218ec3148853092200bc0158bb3006a1f1c33180c717723b246bd826b25c642d48be81ff0b92172c07980f703f20bfc077852d029500be0118b490b3e16ac2d08c69170e2eec00b802f04962c4c5d986ab003500de00182e3092219740f0834e805300a45d980350cc6063201ac261000500ce00b8250805f000c01185bf008a2c4c185929f0dd2026a014c023169206e4014402b81be4c52014ca5900662622012c7ed0005008e3db8002803b000c11d812d0c3230fa009cac3006d0046099823f2411003e08f90b4801b299c4429051122d000e002800f002200340014011809a01ac0088023009618a40098b7301fe03b401f8041003a013a001c0130f76000a008c01100d606040264023807e008c007801302521eea011c013007e008c008804d001e06040354023809a003c64780f100a20bcc0a3808100da1d1c18d81b1151e0612010c0c101522bfc05840138046004c27590328037) (ReplayFast.packedGroup 5 0xc403c85c1003e1fc403d83930b56047c1e240358032009c0284029803200dc029401d8b561a6200cc029006e00644638019002a00b40148037015608d200cc00b002a00bc016803700320bcc07681ed003a088c01d80ad246602943318223000e0024314800f000a109401580f7170e03347c0401d802a00bc00c8629001603b401b8aab003a003c56d86630065006601b80188053005401b80190c5200a439f87bd062e09c4088801d0126002c0178037016a035c062401d8b420072014c00502b20ce4014403188a2156a00cc015005a009c00c8ad4805f00dc016802f1376015c27c89c4805f00b400a81fd048216b45b98a888017002c0034027802a00c401640218b0e001a00ec6610b8645f200dc0250069001e003801580d600dc5098d671449001e00a801d000e1994016803719ce018c8ef8aa700362164595401b8036007600386650be600b408a8b26800f00140168007003a41445db401d805a414400e8007002a00dc02880a718a90076016803d000e005431481f700ca08145eb8051185e249400e800f172d00760038051002a037405f8d3a8033029c11a4007807a00648ef8037003608e400a8041003a040403f8019002a010400d91df006e08e400e80ed0a66001a00ec005005603dc2128fef1f0603340634007800a006474d85bd0082021433c803700360534010801d011e02bc003809880433a6c01b81e904190076098800520d6009c2e2910125121e7200dc5bd002a0104016803700fa000c29780bd01ce02a433781f7069608340cd8d870e3e1c34098805f0489006601e806300823e9c00a802d00560014066804313d9005600a80370cca2a2200ac005006e2ae4016905115aa00542cf85ad0b4216ac4dd8adb1556477c00d80ed151201744634015806e00f4567862901be42d2009c1770bea17dc8c3401181be047c038400184ee0002006c0910001002e0418000801301840004003800a0024001806706d500260008003024e019c00280090c2a185c009856b02d2002c53c40098002000c010800d098e0024093801100320002008c5bf01860252006c00100420014004800300ce06c404780af01160074006802900221994467400d8002019c030807d001a0334079400d94ce2c84332800d11f6062c00a80c12536095a010c0010006020c0ef801d8002002400181270033019c030802e80130014000800300c2036400491130f8611da004c00101b2000c041801907fa4b140048cfd011601bc6f0826280130074001801900ce39041fe8c790002000c041800903a2022200ec0010006446c20880670362084c00e80010006049c3ad80d90032)) (q (ReplayFast.packedGroup 4 0x3e00584c70006040400b801a800b000c003806700220012005c0370006001c03380110056037c00280cd0012028c0378f9301923f52001c013002a00b400186630be601340058115143d000e00c801f0042000c00980150c52003c00e806513f616b4097401d81e243145cb4019803e0084016800300260054314800f01c627ec5cb8019003a023405980d104a5007e00a90510059002e0058032803b002c12d40018016000200dc00b2465006600581de800b00145dc4013803200140238013002a249400e8b96802700644928005003e00640238013019a006c5eb4013800a007c00c80470042009c0dc801f002a03e400985ad000e0024012804b001603e40bf809b0026167c0c58262804b002c01b8007000600244dc8ad1158e09242638025142e147405d8420804f001400f8015008e03e418d873f0e36060a00fc0510033005491c802c802300640138051006e002c017801f01da0044584800d801a043a008c005005a0064017801f01da004403a80730b56132405280b900a900460058005000e002407685bd05e601cc2aa82c3044607b401d80ad1612004421280a51f020334038854f0a922fe42c98d9f00d203846128f7a803f001401a802d005e00a41118637003201cc00a8077016e48fc1de871f0e42013c3b187a90ef2) (q (ReplayFast.packedGroup 2 0xc0038067001a002c00480ad000a005434c89268013003c0008003000e019c00889df001227f2007c0370006001c033801115b100260018015005a00040038067002239945cd871f0d4e03a2000c003006e002c003806700120044263800f00c60d7c01180a300de002c00380091f263e4407080011b4d) (ReplayFast.packedGroup 0 0x1800700ce004400080050b562e6a002c0110002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34447 : (runProg 6 (evenMask 217) (s34447,get4 s34447 0) p34447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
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
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h52 h56 h63 h64 h75 h76 h84 h85 h90 h93 h98 h100 h107 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s34447 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4118 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z877,(R (R Z5312 u63 63) u127 127),Z877,Z877⟩,⟨(R u71 Z2013 71),Z5976,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2949 121),Z6932,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z287,(R Z4911 u84 84),Z287,Z287⟩,⟨Z1129,(R Z5424 u93 93),Z1129,Z1129⟩,⟨Z2256,(R Z6286 u52 52),Z2256,Z2256⟩,⟨(R u126 Z3206 126),Z7141,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5011 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1564,(R Z5536 u93 93),Z1564,Z1564⟩,⟨Z2484,Z6576,Z2484,Z2484⟩,⟨Z3491,(R Z7400 u24 24),Z3491,Z3491⟩⟩,⟨⟨Z699,(R Z5149 u84 84),Z699,Z699⟩,⟨(R u107 Z1805 107),Z5711,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2694,Z6779,Z2694,Z2694⟩,⟨Z3729,Z7623,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4287 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,(R (R Z5334 u90 90) u93 93),Z922,Z922⟩,⟨Z2058,(R Z6036 u75 75),Z2058,Z2058⟩,⟨Z2965,(R (R Z6990 u24 24) u52 52),Z2965,Z2965⟩⟩,⟨⟨(R u7 Z314 7),(R Z4939 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5453 u63 63) u100 100) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2316 u46 46),(R Z6360 u24 24),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3327,(R Z7184 u75 75),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z586 76),Z5043,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1637,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1637,Z1637⟩,⟨Z2505,Z6664,Z2505,Z2505⟩,⟨Z3569,(R Z7448 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z725 7),(R Z5195 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1898,(R (R Z5752 u63 63) u127 127),Z1898,Z1898⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6814,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3776,(R Z7723 u24 24),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4442,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R (R Z5357 u90 90) u100 100),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6108,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3059 121),(R Z7046 u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4960,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5484,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2382 126),Z6424,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3376,(R (R Z7253 u28 28) u75 75),Z3376,Z3376⟩⟩,⟨⟨Z609,(R (R Z5077 u84 84) u90 90),Z609,Z609⟩,⟨Z1657,Z5610,Z1657,Z1657⟩,⟨Z2560,(R Z6720 u24 24),Z2560,Z2560⟩,⟨Z3616,(R Z7515 u24 24),Z3616,Z3616⟩⟩,⟨⟨(R Z784 u12 12),(R Z5231 u93 93),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1928,Z5818,Z1928,Z1928⟩,⟨Z2825,Z6849,Z2825,Z2825⟩,⟨Z3830,(R Z7759 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4671 u63 63) u127 127),Z160,Z160⟩,⟨(R (R Z1101 u21 21) u30 30),(R Z5397 u90 90),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨(R u107 Z2216 107),(R Z6216 u75 75),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7078,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4983,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z1426 76),(R Z5511 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u107 Z2432 107),(R Z6519 u24 24),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3427,Z7303,Z3427,Z3427⟩⟩,⟨⟨Z663,(R (R Z5109 u84 84) u93 93),Z663,Z663⟩,⟨(R u98 Z1746 98),Z5645,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2642,Z6745,Z2642,Z2642⟩,⟨Z3672,(R (R Z7578 u24 24) u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u1 Z814 1),Z5264,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1969 98),Z5858,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z6888,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,⟨Z3875,Z7823,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4147 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,(R Z5319 u90 90),Z882,Z882⟩,⟨(R u71 Z2021 71),(R Z5992 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2953 121),Z6939,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z291,(R Z4917 u84 84),Z291,Z291⟩,⟨(R u85 (R u71 Z1158 71) 85),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u107 Z2271 107),(R Z6308 u24 24),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3210 126),Z7155,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5020 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1600 u93 93),(R Z5543 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2488,Z6585,Z2488,Z2488⟩,⟨Z3503,(R Z7413 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z703,(R (R (R Z5156 u63 63) u84 84) u127 127),Z703,Z703⟩,⟨Z1825,Z5728,Z1825,Z1825⟩,⟨(R (R Z2716 u84 84) u100 100),Z6787,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3738,(R (R Z7690 u24 24) u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z938,(R Z5341 u90 90),Z938,Z938⟩,⟨(R (R Z2079 u100 100) u120 120),Z6052,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6996 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4944 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5460,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2323,Z6380,Z2323,Z2323⟩,⟨Z3337,(R Z7198 u75 75),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z590 76),Z5052,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1641,(R Z5577 u93 93),Z1641,Z1641⟩,⟨(R u57 Z2512 57),Z6680,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3579,Z7456,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z745 71),(R Z5203 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1903,(R (R Z5767 u63 63) u127 127),Z1903,Z1903⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6832 u24 24),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3784,(R (R Z7732 u24 24) u52 52),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4539,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1053 85),(R Z5365 u90 90),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u121 Z2128 121),Z6136,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7055,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4966 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),Z5489,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2390 126),Z6440,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3384,(R Z7273 u75 75),Z3384,Z3384⟩⟩,⟨⟨Z626,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z626,Z626⟩,⟨(R u1 Z1674 1),(R (R Z5616 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u98 Z2589 98),Z6726,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3620,(R Z7519 u24 24),Z3620,Z3620⟩⟩,⟨⟨(R u76 Z790 76),Z5241,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1949 u34 34) u46 46),Z5824,(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R u56 Z2831 56),Z6864,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3854,(R Z7763 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4717 u63 63) u127 127),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u85 Z1105 85),(R Z5403 u90 90),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u107 Z2223 107),Z6236,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7100,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4989,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5516 u93 93),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R Z2451 u127 127),(R Z6532 u24 24),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3445,Z7328,Z3445,Z3445⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5117 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u98 Z1758 98),(R Z5661 u100 100),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2647,(R (R Z6754 u28 28) u75 75),Z2647,Z2647⟩,⟨Z3689,(R (R Z7586 u24 24) u52 52),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z845 65),Z5273,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1984 7),(R (R Z5868 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),Z6896,(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64)⟩,⟨Z3879,(R Z7828 u52 52),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4191 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5323 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2030,Z6008,Z2030,Z2030⟩,⟨(R u121 Z2957 121),Z6954,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4925 u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z5436,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6322,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7167,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z514 u12 12),Z5032,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1604 u127 127),(R Z5549 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2495,Z6600,Z2495,Z2495⟩,⟨Z3528,(R Z7437 u24 24),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z5737 u63 63) u127 127),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨Z2722,Z6792,Z2722,Z2722⟩,⟨Z3753,(R Z7698 u24 24),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4367 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R Z5346 u90 90),Z958,Z958⟩,⟨Z2083,Z6076,Z2083,Z2083⟩,⟨Z3018,Z7016,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),(R Z4950 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),Z5467,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2339,Z6400,Z2339,Z2339⟩,⟨Z3352,(R Z7222 u75 75),Z3352,Z3352⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),(R Z5060 u84 84),(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨Z1649,(R Z5587 u100 100),Z1649,Z1649⟩,⟨(R u121 Z2538 121),(R Z6702 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3594,(R Z7472 u52 52),Z3594,Z3594⟩⟩,⟨⟨Z758,(R Z5210 u100 100),Z758,Z758⟩,⟨Z1914,Z5772,Z1914,Z1914⟩,⟨(R u62 Z2790 62),(R (R Z6837 u24 24) u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3803,(R (R Z7739 u28 28) u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4582,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R (R Z2161 u34 34) u46 46),(R Z6180 u75 75),(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨Z3104,Z7063,Z3104,Z3104⟩⟩,⟨⟨(R u71 Z365 71),(R Z4971 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1372,Z5495,Z1372,Z1372⟩,⟨Z2396,(R (R Z6495 u24 24) u28 28),Z2396,Z2396⟩,⟨Z3390,(R Z7283 u75 75),Z3390,Z3390⟩⟩,⟨⟨(R Z647 u69 69),(R Z5095 u84 84),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5631 u63 63) u127 127),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u98 Z2605 98),Z6735,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3647,(R Z7526 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u76 Z797 76),(R Z5248 u100 100),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u98 Z1955 98),(R (R Z5834 u63 63) u127 127),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2863,Z6869,Z2863,Z2863⟩,⟨Z3861,(R Z7780 u52 52),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4731 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u85 Z1110 85),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u107 (R Z2237 u75 75) 107),(R Z6256 u28 28),(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨(R u126 Z3197 126),(R (R Z7126 u24 24) u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z440,(R Z4995 u100 100),Z440,Z440⟩,⟨(R u126 Z1542 126),(R (R Z5522 u93 93) u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2463,(R Z6544 u28 28),Z2463,Z2463⟩,⟨Z3456,(R Z7353 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z681,(R Z5123 u84 84),Z681,Z681⟩,⟨(R (R u98 Z1762 98) u100 100),(R (R (R Z5686 u63 63) u100 100) u127 127),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨Z2658,(R (R Z6762 u52 52) u75 75),Z2658,Z2658⟩,⟨Z3707,(R Z7592 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5291 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1992 7),Z5902,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),Z6918,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3947,(R Z7848 u52 52),Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4239,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z915 u90 90),(R (R Z5329 u90 90) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u56 Z2047 56),(R Z6022 u52 52),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2961 121),(R Z6985 u24 24),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4935,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z5444 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2287 76),(R Z6342 u52 52),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3321,(R (R Z7178 u28 28) u75 75),Z3321,Z3321⟩⟩,⟨⟨(R Z519 u43 43),Z5037,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5564 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2501,(R Z6646 u52 52),Z2501,Z2501⟩,⟨Z3563,(R Z7443 u24 24),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1879,Z5743,Z1879,Z1879⟩,⟨(R u85 Z2761 85),(R Z6807 u24 24),(R u85 Z2761 85),(R u85 Z2761 85)⟩,⟨Z3759,(R Z7714 u24 24),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4383 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R (R Z5352 u90 90) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6092,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3046 121),(R Z7029 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4955,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u121 Z1277 121),(R (R Z5472 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2346,(R Z6411 u28 28),Z2346,Z2346⟩,⟨Z3359,(R (R (R Z7246 u24 24) u52 52) u75 75),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z598 76),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1653,Z5601,Z1653,Z1653⟩,⟨(R u121 Z2547 121),(R Z6714 u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3611,(R Z7490 u24 24),Z3611,Z3611⟩⟩,⟨⟨Z774,Z5216,Z774,Z774⟩,⟨(R Z1921 u69 69),(R (R Z5782 u63 63) u127 127),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u126 Z2807 126),(R Z6843 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3823,(R (R Z7752 u28 28) u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4646 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1076,Z1076⟩,⟨(R u98 Z2173 98),(R Z6200 u75 75),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨Z3118,(R Z7072 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u71 Z369 71),(R Z4977 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1390 u75 75),(R (R Z5502 u63 63) u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6512 u24 24),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3418,Z7294,Z3418,Z3418⟩⟩,⟨⟨Z652,(R (R Z5104 u84 84) u93 93),Z652,Z652⟩,⟨(R u65 Z1703 65),(R (R Z5637 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z6741,Z2632,Z2632⟩,⟨Z3661,Z7547,Z3661,Z3661⟩⟩,⟨⟨(R u76 Z802 76),Z5258,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u98 Z1962 98),(R (R Z5846 u63 63) u127 127),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6878,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,⟨Z3866,Z7790,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4907 u84 84) u93 93),Z269,Z269⟩,⟨Z1116,(R (R Z5419 u93 93) u100 100),Z1116,Z1116⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6272,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R u126 Z3202 126),(R Z7132 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z459,Z5004,Z459,Z459⟩,⟨Z1554,(R (R (R (R Z5531 u63 63) u93 93) u100 100) u127 127),Z1554,Z1554⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6555 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3471,(R Z7359 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z689,(R Z5138 u84 84),Z689,Z689⟩,⟨(R Z1787 u43 43),(R (R (R Z5697 u63 63) u100 100) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2662,Z6770,Z2662,Z2662⟩,⟨Z3713,(R Z7596 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z866,Z5301,Z866,Z866⟩,⟨(R u7 Z1997 7),(R Z5962 u75 75),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z6925,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4074 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4119 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z878,(R Z5314 u90 90),Z878,Z878⟩,⟨(R u71 Z2016 71),Z5980,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2950 121),Z6933,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z288,(R Z4913 u84 84),Z288,Z288⟩,⟨(R u7 Z1146 7),(R Z5425 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2259,Z6292,Z2259,Z2259⟩,⟨(R u126 Z3207 126),Z7152,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z470 76),Z5015,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1574,(R Z5538 u93 93),Z1574,Z1574⟩,⟨Z2485,Z6580,Z2485,Z2485⟩,⟨Z3495,Z7404,Z3495,Z3495⟩⟩,⟨⟨Z700,(R Z5150 u84 84),Z700,Z700⟩,⟨(R u107 Z1808 107),Z5713,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6782 u24 24),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3733,(R Z7625 u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4291 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R (R Z5338 u90 90) u93 93),Z926,Z926⟩,⟨Z2071,Z6040,Z2071,Z2071⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6991 u24 24),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4940 u90 90) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5454,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2318 u46 46),(R Z6364 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3328,(R (R Z7186 u52 52) u75 75),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z587 76),Z5045,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1638,(R Z5573 u93 93),Z1638,Z1638⟩,⟨Z2506,Z6672,Z2506,Z2506⟩,⟨Z3570,(R Z7449 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5196 u90 90) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1899,Z5761,Z1899,Z1899⟩,⟨(R u62 Z2777 62),(R Z6816 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3778,(R (R Z7725 u24 24) u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4467 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R (R Z5361 u90 90) u100 100),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6112,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7048 u75 75),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4962,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,Z5486,Z1341,Z1341⟩,⟨(R u126 Z2384 126),Z6428,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3378,(R (R Z7254 u28 28) u75 75),Z3378,Z3378⟩⟩,⟨⟨Z615,(R (R Z5080 u84 84) u90 90),Z615,Z615⟩,⟨Z1658,Z5611,Z1658,Z1658⟩,⟨(R (R Z2581 u34 34) u52 52),(R Z6721 u28 28),(R (R Z2581 u34 34) u52 52),(R (R Z2581 u34 34) u52 52)⟩,⟨Z3617,(R Z7516 u24 24),Z3617,Z3617⟩⟩,⟨⟨(R u76 Z785 76),(R Z5233 u93 93),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1934,Z5819,Z1934,Z1934⟩,⟨(R u56 Z2826 56),Z6852,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3832,(R Z7760 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4691 u63 63) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5398 u90 90),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u107 Z2217 107),(R Z6224 u75 75),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7088,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4984,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u76 Z1430 76),(R Z5513 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u107 Z2434 107),(R Z6524 u24 24),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3428,(R Z7309 u24 24),Z3428,Z3428⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z5111 u84 84) u93 93),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u98 Z1755 98),(R (R Z5646 u63 63) u127 127),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2644,(R Z6748 u75 75),Z2644,Z2644⟩,⟨Z3675,(R Z7581 u24 24),Z3675,Z3675⟩⟩,⟨⟨(R u1 Z819 1),Z5266,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1974,(R (R Z5859 u63 63) u127 127),Z1974,Z1974⟩,⟨(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R Z6891 u28 28),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64)⟩,⟨Z3876,Z7824,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4162 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z887,(R Z5320 u90 90),Z887,Z887⟩,⟨(R u71 Z2022 71),Z5996,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2954 121),Z6940,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z292,(R (R (R Z4920 u63 63) u84 84) u127 127),Z292,Z292⟩,⟨(R u71 Z1161 71),(R Z5431 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6312 u28 28),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u126 Z3302 126),(R Z7156 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z481 76),Z5029,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5544 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2489,Z6588,Z2489,Z2489⟩,⟨Z3505,Z7416,Z3505,Z3505⟩⟩,⟨⟨Z704,(R Z5165 u84 84),Z704,Z704⟩,⟨Z1827,(R (R Z5731 u63 63) u127 127),Z1827,Z1827⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6788,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3739,(R (R Z7692 u24 24) u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4326,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z940,(R Z5342 u90 90),Z940,Z940⟩,⟨(R Z2080 u120 120),(R Z6060 u24 24),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6997 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4945 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5463 u63 63) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2325,Z6384,Z2325,Z2325⟩,⟨Z3339,(R (R Z7204 u24 24) u75 75),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5053 u63 63) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1643,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1643,Z1643⟩,⟨(R u57 Z2518 57),(R Z6682 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,Z7457,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z746 71),(R Z5206 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1905,Z5768,Z1905,Z1905⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6833 u24 24),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3786,(R Z7734 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4551 u63 63) u127 127),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u85 Z1056 85),(R Z5366 u90 90),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨Z2136,Z6142,Z2136,Z2136⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7058 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4967 u93 93) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),Z5490,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2391 126),(R Z6442 u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3385,(R Z7274 u75 75),Z3385,Z3385⟩⟩,⟨⟨Z629,(R (R Z5090 u84 84) u100 100),Z629,Z629⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5625,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u98 Z2596 98),(R Z6731 u75 75),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3642,(R (R Z7520 u24 24) u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z791 76),Z5243,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1950 u34 34) u46 46),(R (R Z5827 u63 63) u127 127),(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R u56 Z2832 56),Z6865,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3858,(R (R Z7764 u28 28) u52 52),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4718 u63 63) u127 127),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u85 Z1106 85),(R Z5404 u90 90),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u107 Z2226 107),Z6240,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z3181 62),Z7102,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4990 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u30 30),(R Z5517 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2454,(R Z6534 u28 28),Z2454,Z2454⟩,⟨Z3451,(R Z7346 u24 24),Z3451,Z3451⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5119 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R u98 Z1759 98) u100 100),(R (R (R Z5662 u63 63) u100 100) u127 127),(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,⟨Z2649,(R Z6757 u75 75),Z2649,Z2649⟩,⟨Z3690,(R Z7588 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z847 65),Z5275,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1986 7),(R (R Z5871 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2938 57),Z6897,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3881,Z7834,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4194,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5326 u63 63) u90 90) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2041,Z6012,Z2041,Z2041⟩,⟨(R u121 Z2958 121),(R Z6961 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z296 u69 69),Z4926,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z5438,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨Z2280,Z6328,Z2280,Z2280⟩,⟨Z3317,(R Z7168 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5034,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5550 u63 63) u93 93) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2497,Z6632,Z2497,Z2497⟩,⟨Z3530,(R Z7439 u24 24),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1871,Z5739,Z1871,Z1871⟩,⟨Z2740,(R Z6795 u24 24),Z2740,Z2740⟩,⟨Z3754,(R Z7701 u24 24),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4370 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,(R Z5347 u90 90),Z961,Z961⟩,⟨(R u57 Z2089 57),Z6080,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),(R Z7020 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1245 57),Z5468,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2342,(R Z6408 u24 24),Z2342,Z2342⟩,⟨Z3353,(R (R Z7241 u24 24) u75 75),Z3353,Z3353⟩⟩,⟨⟨(R u76 (R Z595 u75 75) 76),(R Z5063 u84 84),(R u76 (R Z595 u75 75) 76),(R u76 (R Z595 u75 75) 76)⟩,⟨Z1650,(R Z5592 u100 100),Z1650,Z1650⟩,⟨(R u121 Z2541 121),Z6708,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3595,Z7474,Z3595,Z3595⟩⟩,⟨⟨Z762,Z5211,Z762,Z762⟩,⟨Z1918,(R (R Z5773 u63 63) u127 127),Z1918,Z1918⟩,⟨(R u62 Z2792 62),(R Z6839 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3805,(R Z7749 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4585 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u85 (R Z1073 u69 69) 85) u93 93),(R Z5375 u90 90),(R (R u85 (R Z1073 u69 69) 85) u93 93),(R (R u85 (R Z1073 u69 69) 85) u93 93)⟩,⟨(R (R Z2162 u34 34) u46 46),(R Z6184 u75 75),(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨Z3106,Z7064,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z366 71),(R Z4972 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1374,Z5497,Z1374,Z1374⟩,⟨Z2401,(R (R Z6496 u24 24) u28 28),Z2401,Z2401⟩,⟨Z3412,(R (R Z7285 u52 52) u75 75),Z3412,Z3412⟩⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R (R (R Z5101 u63 63) u84 84) u127 127),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R u65 Z1698 65),Z5632,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,(R Z6737 u24 24),Z2608,Z2608⟩,⟨Z3649,(R Z7527 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z799,(R Z5250 u100 100),Z799,Z799⟩,⟨(R u98 Z1956 98),(R (R Z5837 u63 63) u127 127),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2864,Z6874,Z2864,Z2864⟩,⟨Z3862,Z7783,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z247,(R Z4904 u84 84),Z247,Z247⟩,⟨(R u85 Z1112 85),(R (R (R Z5414 u63 63) u90 90) u127 127),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u107 (R Z2238 u75 75) 107),Z6260,(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨(R u126 Z3198 126),(R Z7127 u24 24),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z446,(R Z4997 u100 100),Z446,Z446⟩,⟨(R u126 Z1546 126),(R (R Z5524 u93 93) u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2472,(R Z6548 u28 28),Z2472,Z2472⟩,⟨Z3458,(R Z7355 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z683,(R (R (R Z5126 u63 63) u84 84) u127 127),Z683,Z683⟩,⟨(R (R u98 Z1764 98) u100 100),(R Z5689 u100 100),(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,⟨Z2659,Z6764,Z2659,Z2659⟩,⟨Z3708,(R Z7593 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),Z5296,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R u7 Z1993 7),(R Z5947 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2942 57),Z6919,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4251 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5330 u90 90) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2048,(R Z6024 u52 52),Z2048,Z2048⟩,⟨(R u121 Z2962 121),(R Z6986 u24 24),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4936 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R Z5446 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,Z6348,Z2295,Z2295⟩,⟨Z3322,(R Z7179 u75 75),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z583 76),Z5038,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R Z5565 u63 63) u93 93) u127 127),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2502,Z6652,Z2502,Z2502⟩,⟨Z3564,(R Z7444 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1885,(R (R Z5746 u63 63) u127 127),Z1885,Z1885⟩,⟨(R u85 Z2764 85),(R Z6808 u28 28),(R u85 Z2764 85),(R u85 Z2764 85)⟩,⟨Z3760,(R Z7715 u24 24),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4399 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z968 u84 84),(R (R Z5353 u90 90) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2115 121),(R Z6094 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7032 u52 52),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z334,Z4956,Z334,Z334⟩,⟨(R (R Z1282 u90 90) u93 93),Z5481,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2347,(R Z6412 u28 28),Z2347,Z2347⟩,⟨Z3372,(R (R Z7247 u24 24) u75 75),Z3372,Z3372⟩⟩,⟨⟨Z599,(R (R Z5073 u84 84) u90 90),Z599,Z599⟩,⟨Z1654,Z5604,Z1654,Z1654⟩,⟨(R u121 Z2548 121),Z6715,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,(R Z7491 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5221 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1922 u69 69),(R (R Z5785 u63 63) u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u126 Z2815 126),(R Z6844 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3826,(R Z7754 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4647 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1095,(R Z5390 u90 90),Z1095,Z1095⟩,⟨(R u98 Z2177 98),(R Z6206 u75 75),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3120,Z7073,Z3120,Z3120⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1391 u75 75),(R (R Z5505 u63 63) u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6515 u24 24),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3422,(R Z7297 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z653,(R (R Z5105 u84 84) u93 93),Z653,Z653⟩,⟨(R u65 Z1704 65),Z5639,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u52 52),Z6742,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3663,(R Z7550 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u76 Z803 76),Z5261,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u98 Z1963 98),(R (R Z5849 u63 63) u127 127),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6879 u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3868,Z7791,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z270,(R Z4908 u84 84),Z270,Z270⟩,⟨Z1118,(R Z5420 u93 93),Z1118,Z1118⟩,⟨Z2242,Z6276,Z2242,Z2242⟩,⟨(R u126 Z3203 126),(R Z7133 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z460,Z5006,Z460,Z460⟩,⟨Z1555,(R Z5532 u93 93),Z1555,Z1555⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6562 u28 28) u52 52),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3472,Z7366,Z3472,Z3472⟩⟩,⟨⟨Z692,(R Z5141 u84 84),Z692,Z692⟩,⟨Z1788,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1788,Z1788⟩,⟨Z2663,Z6772,Z2663,Z2663⟩,⟨Z3715,Z7613,Z3715,Z3715⟩⟩,⟨⟨Z869,(R (R Z5302 u63 63) u127 127),Z869,Z869⟩,⟨(R u71 Z2007 71),(R Z5964 u75 75),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),Z6926,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4123 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z879,(R (R Z5315 u90 90) u100 100),Z879,Z879⟩,⟨(R u71 Z2018 71),(R Z5988 u24 24),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),(R Z6936 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z289,(R Z4914 u84 84),Z289,Z289⟩,⟨(R u7 Z1148 7),(R Z5427 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6296,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R u126 Z3208 126),Z7153,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z473,Z5016,Z473,Z473⟩,⟨(R Z1578 u63 63),(R Z5540 u93 93),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2486,Z6581,Z2486,Z2486⟩,⟨Z3498,Z7406,Z3498,Z3498⟩⟩,⟨⟨Z701,(R Z5151 u84 84),Z701,Z701⟩,⟨(R Z1814 u100 100),Z5715,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6783 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3735,(R Z7628 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4306 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127),Z928,Z928⟩,⟨(R (R Z2077 u100 100) u120 120),Z6044,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6992 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4941 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5457,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2319 u46 46),Z6368,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3333,(R Z7195 u75 75),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5046 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1639,(R Z5575 u93 93),Z1639,Z1639⟩,⟨Z2507,Z6674,Z2507,Z2507⟩,⟨Z3572,(R Z7450 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z739 71),(R Z5197 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1900,Z5762,Z1900,Z1900⟩,⟨(R u62 Z2780 62),(R (R Z6829 u24 24) u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3780,(R Z7727 u24 24),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4510 u63 63) u100 100) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R (R Z5362 u63 63) u90 90) u100 100) u127 127),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6120,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3071,(R Z7049 u75 75),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z341 7),Z4964,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,(R (R Z5487 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u126 Z2386 126),Z6432,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3380,(R (R (R Z7255 u28 28) u52 52) u75 75),Z3380,Z3380⟩⟩,⟨⟨Z620,(R (R Z5081 u84 84) u90 90),Z620,Z620⟩,⟨Z1659,Z5613,Z1659,Z1659⟩,⟨(R Z2582 u52 52),Z6724,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3618,(R Z7517 u24 24),Z3618,Z3618⟩⟩,⟨⟨Z787,(R (R (R Z5234 u63 63) u93 93) u127 127),Z787,Z787⟩,⟨(R (R Z1945 u34 34) u46 46),Z5821,(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R u56 Z2828 56),(R Z6854 u52 52),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3833,(R (R Z7761 u28 28) u52 52),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4702,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u85 Z1103 85),(R Z5401 u90 90),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u107 Z2220 107),(R (R Z6226 u52 52) u75 75),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7090,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4985,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1439 76),(R Z5514 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u107 Z2438 107),(R (R Z6526 u24 24) u52 52),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3430,Z7316,Z3430,Z3430⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5113 u84 84) u93 93),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u98 Z1756 98),(R (R Z5649 u63 63) u127 127),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2645,(R Z6749 u75 75),Z2645,Z2645⟩,⟨Z3677,(R Z7583 u24 24),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5267 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,(R (R Z5862 u63 63) u127 127),Z1977,Z1977⟩,⟨(R (R u56 (R Z2902 u24 24) 56) u64 64),Z6892,(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R u56 (R Z2902 u24 24) 56) u64 64)⟩,⟨Z3877,(R Z7825 u52 52),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4182 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,(R Z5321 u90 90),Z897,Z897⟩,⟨(R u71 Z2023 71),Z6002,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),Z6941,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z293,(R Z4921 u90 90),Z293,Z293⟩,⟨(R u71 Z1163 71),Z5432,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2274 107),Z6315,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3303 126),Z7163,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z484,Z5030,Z484,Z484⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5545 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2490,Z6592,Z2490,Z2490⟩,⟨Z3512,Z7418,Z3512,Z3512⟩⟩,⟨⟨Z705,(R Z5167 u84 84),Z705,Z705⟩,⟨Z1836,Z5734,Z1836,Z1836⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6789,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3741,(R (R Z7693 u24 24) u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z35,Z4342,Z35,Z35⟩,⟨Z941,(R Z5344 u90 90),Z941,Z941⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6064 u28 28),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6998 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4946 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,Z5465,Z1235,Z1235⟩,⟨Z2332,Z6392,Z2332,Z2332⟩,⟨Z3341,(R Z7210 u75 75),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5056 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1644,(R (R (R Z5583 u63 63) u93 93) u127 127),Z1644,Z1644⟩,⟨(R u57 Z2521 57),Z6688,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3591,Z7458,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1909,Z5769,Z1909,Z1909⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6834 u24 24),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3789,(R Z7736 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4558,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u85 Z1062 85),(R Z5367 u90 90),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R (R Z2157 u34 34) u46 46),(R Z6172 u75 75),(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7059,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4968 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),Z5492,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2393 126),(R Z6443 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3386,(R (R Z7276 u52 52) u75 75),Z3386,Z3386⟩⟩,⟨⟨Z632,(R Z5091 u84 84),Z632,Z632⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5626,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u98 Z2598 98),Z6732,(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3644,(R Z7522 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5246 u63 63) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u98 Z1951 98),Z5830,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2838,Z6866,Z2838,Z2838⟩,⟨Z3859,Z7777,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4719 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u85 Z1107 85),(R Z5406 u90 90),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u107 Z2232 107),Z6244,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7121 u24 24),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4991 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1472 u21 21) u30 30),(R Z5519 u93 93),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2459,(R Z6535 u28 28),Z2459,Z2459⟩,⟨Z3452,(R Z7349 u24 24),Z3452,Z3452⟩⟩,⟨⟨Z679,(R Z5120 u84 84),Z679,Z679⟩,⟨(R (R u98 Z1760 98) u100 100),(R Z5668 u100 100),(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,⟨Z2655,(R Z6759 u75 75),Z2655,Z2655⟩,⟨Z3691,(R Z7590 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R (R Z5276 u63 63) u127 127),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u7 Z1987 7),Z5890,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),(R Z6911 u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3915,Z7843,Z3915,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4199 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R (R Z5327 u90 90) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u56 Z2042 56),Z6016,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2959 121),Z6966,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z297 u69 69),Z4931,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R Z5442 u63 63) u127 127),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u76 Z2281 76),Z6332,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3318,Z7169,Z3318,Z3318⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R Z5035 u63 63) u127 127),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1606,(R Z5559 u93 93),Z1606,Z1606⟩,⟨Z2498,Z6636,Z2498,Z2498⟩,⟨Z3531,(R Z7440 u24 24),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z714 7),(R Z5178 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1876,Z5741,Z1876,Z1876⟩,⟨(R Z2741 u21 21),(R Z6796 u28 28),(R Z2741 u21 21),(R Z2741 u21 21)⟩,⟨Z3756,(R (R Z7703 u24 24) u52 52),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4379 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R Z5350 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2091 57),Z6081,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3022 57),Z7023,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4953,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),Z5469,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2344,(R Z6409 u28 28),Z2344,Z2344⟩,⟨Z3355,(R (R Z7243 u24 24) u75 75),Z3355,Z3355⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R Z5067 u84 84),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨Z1651,(R Z5594 u100 100),Z1651,Z1651⟩,⟨(R u121 Z2542 121),(R Z6710 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3596,(R Z7481 u52 52),Z3596,Z3596⟩⟩,⟨⟨Z772,Z5212,Z772,Z772⟩,⟨(R Z1919 u69 69),Z5775,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 Z2803 126),(R Z6841 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3806,(R Z7750 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4586 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u85 (R Z1074 u69 69) 85) u93 93),(R Z5376 u90 90),(R (R u85 (R Z1074 u69 69) 85) u93 93),(R (R u85 (R Z1074 u69 69) 85) u93 93)⟩,⟨(R u98 Z2167 98),(R (R Z6192 u24 24) u75 75),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3115,Z7068,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z367 71),(R Z4973 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1388 u75 75),(R (R Z5498 u63 63) u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R Z2423 u43 43),(R Z6500 u24 24),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3413,(R (R Z7288 u52 52) u75 75),Z3413,Z3413⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z5102 u84 84) u93 93),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u65 Z1700 65),Z5634,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z6738 u28 28),Z2613,Z2613⟩,⟨Z3651,(R (R Z7529 u28 28) u52 52),Z3651,Z3651⟩⟩,⟨⟨Z800,(R Z5251 u100 100),Z800,Z800⟩,⟨(R u98 Z1957 98),Z5839,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6876 u52 52),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,⟨Z3863,Z7787,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4905 u84 84) u90 90),Z267,Z267⟩,⟨Z1113,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1113,Z1113⟩,⟨(R u107 (R Z2239 u75 75) 107),Z6266,(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨(R u126 Z3199 126),(R Z7128 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z450,(R Z5000 u100 100),Z450,Z450⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5525 u93 93) u100 100),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6550 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3469,(R Z7357 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z684,(R (R Z5127 u84 84) u100 100),Z684,Z684⟩,⟨Z1765,(R Z5691 u100 100),Z1765,Z1765⟩,⟨Z2660,(R Z6768 u24 24),Z2660,Z2660⟩,⟨Z3710,(R Z7594 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R (R Z5297 u63 63) u127 127),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R u7 Z1995 7),Z5956,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2943 57),(R Z6922 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4271 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z918,(R (R Z5332 u90 90) u93 93),Z918,Z918⟩,⟨(R u56 Z2049 56),Z6028,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u121 Z2963 121),(R Z6987 u24 24),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4937 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1210,(R Z5447 u100 100),Z1210,Z1210⟩,⟨Z2310,Z6352,Z2310,Z2310⟩,⟨Z3323,(R Z7181 u75 75),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z584 76),Z5040,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1633,(R Z5566 u93 93),Z1633,Z1633⟩,⟨Z2503,Z6656,Z2503,Z2503⟩,⟨Z3566,(R Z7446 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1893,Z5748,Z1893,Z1893⟩,⟨Z2766,Z6811,Z2766,Z2766⟩,⟨Z3762,(R (R Z7716 u24 24) u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4418 u63 63) u93 93) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R (R Z5355 u90 90) u100 100),Z969,Z969⟩,⟨(R u121 Z2117 121),Z6100,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),(R Z7037 u75 75),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4958,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5482,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2377 126),Z6416,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3373,(R (R Z7250 u28 28) u75 75),Z3373,Z3373⟩⟩,⟨⟨Z603,(R (R Z5075 u84 84) u90 90),Z603,Z603⟩,⟨Z1655,Z5606,Z1655,Z1655⟩,⟨(R u121 Z2550 121),Z6716,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3614,(R (R Z7512 u24 24) u28 28),Z3614,Z3614⟩⟩,⟨⟨(R Z780 u12 12),(R Z5224 u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1923 u69 69),(R (R Z5788 u63 63) u127 127),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u126 Z2816 126),(R Z6845 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3827,(R Z7756 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4666,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1098 u21 21) u24 24) u30 30),(R Z5391 u90 90),(R (R (R Z1098 u21 21) u24 24) u30 30),(R (R (R Z1098 u21 21) u24 24) u30 30)⟩,⟨(R u98 Z2180 98),(R Z6208 u75 75),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3121,Z7075,Z3121,Z3121⟩⟩,⟨⟨Z387,(R Z4979 u100 100),Z387,Z387⟩,⟨(R Z1392 u75 75),(R (R Z5508 u63 63) u127 127),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u107 Z2428 107),(R Z6516 u24 24),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3424,Z7298,Z3424,Z3424⟩⟩,⟨⟨Z654,(R (R Z5107 u84 84) u93 93),Z654,Z654⟩,⟨(R u98 Z1743 98),Z5641,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R Z2637 u52 52),Z6743,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3670,Z7557,Z3670,Z3670⟩⟩,⟨⟨Z808,Z5262,Z808,Z808⟩,⟨Z1966,(R (R Z5852 u63 63) u127 127),Z1966,Z1966⟩,⟨(R Z2877 u127 127),(R Z6884 u75 75),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z3873,Z7793,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z271,(R (R Z4909 u84 84) u100 100),Z271,Z271⟩,⟨Z1121,(R Z5421 u93 93),Z1121,Z1121⟩,⟨Z2253,Z6280,Z2253,Z2253⟩,⟨(R u126 Z3204 126),(R (R Z7135 u28 28) u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z461 u12 12),Z5008,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1558,(R Z5534 u93 93),Z1558,Z1558⟩,⟨Z2481,(R Z6568 u28 28),Z2481,Z2481⟩,⟨Z3475,(R Z7390 u52 52),Z3475,Z3475⟩⟩,⟨⟨Z693,(R Z5144 u84 84),Z693,Z693⟩,⟨(R Z1790 u43 43),(R (R (R Z5704 u63 63) u100 100) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2664,Z6775,Z2664,Z2664⟩,⟨Z3725,Z7614,Z3725,Z3725⟩⟩,⟨⟨Z875,(R (R Z5306 u63 63) u127 127),Z875,Z875⟩,⟨(R u71 Z2010 71),Z5968,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2947 57),Z6927,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4146 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z880,(R Z5316 u90 90),Z880,Z880⟩,⟨(R u71 Z2019 71),(R Z5990 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),Z6937,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z290,(R Z4915 u84 84),Z290,Z290⟩,⟨(R u7 Z1149 7),(R Z5429 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2269 107),Z6300,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3209 126),Z7154,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z477 76),Z5019,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1585,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1585,Z1585⟩,⟨Z2487,Z6584,Z2487,Z2487⟩,⟨Z3501,(R Z7412 u24 24),Z3501,Z3501⟩⟩,⟨⟨Z702,(R Z5153 u84 84),Z702,Z702⟩,⟨Z1823,(R (R Z5716 u63 63) u127 127),Z1823,Z1823⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6786,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3737,(R (R Z7688 u24 24) u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R (R Z5340 u90 90) u100 100),Z935,Z935⟩,⟨(R Z2078 u100 100),Z6048,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6995 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4942 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1232 u120 120),Z5459,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2320 u46 46),Z6376,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3335,(R Z7197 u75 75),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5050 u63 63) u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1640,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1640,Z1640⟩,⟨(R u57 Z2509 57),Z6675,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3575,(R (R Z7451 u28 28) u52 52),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z740 71),(R Z5202 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1902,Z5763,Z1902,Z1902⟩,⟨(R u62 Z2781 62),(R Z6830 u24 24),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3783,(R (R Z7728 u24 24) u52 52),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z4511 u63 63) u100 100) u127 127),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u85 Z1050 85),(R Z5363 u90 90),(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨(R u121 Z2126 121),(R Z6127 u24 24),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7054,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4965 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1360,Z5488,Z1360,Z1360⟩,⟨(R u126 Z2388 126),Z6436,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3382,(R Z7261 u75 75),Z3382,Z3382⟩⟩,⟨⟨Z621,(R (R Z5086 u84 84) u90 90),Z621,Z621⟩,⟨(R u1 Z1672 1),Z5615,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2586 u34 34) u52 52),Z6725,(R (R Z2586 u34 34) u52 52),(R (R Z2586 u34 34) u52 52)⟩,⟨Z3619,(R Z7518 u24 24),Z3619,Z3619⟩⟩,⟨⟨Z788,(R Z5235 u100 100),Z788,Z788⟩,⟨(R Z1948 u46 46),(R (R Z5822 u63 63) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2829 56),Z6855,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3835,(R Z7762 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4707 u63 63) u127 127),Z164,Z164⟩,⟨(R u85 Z1104 85),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u107 Z2221 107),(R Z6232 u75 75),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7097 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4987,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5515 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2440 107),(R (R Z6527 u24 24) u52 52),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3441,(R Z7322 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u98 Z1757 98),(R (R Z5652 u63 63) u127 127),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2646,(R (R Z6753 u24 24) u75 75),Z2646,Z2646⟩,⟨Z3679,(R Z7584 u24 24),Z3679,Z3679⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z5271,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R u7 Z1981 7),(R (R Z5865 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),Z6894,(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64)⟩,⟨Z3878,Z7827,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,(R Z5322 u90 90),Z909,Z909⟩,⟨Z2024,Z6004,Z2024,Z2024⟩,⟨(R u121 Z2956 121),Z6942,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z294 u69 69),Z4922,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1165 71),Z5433,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6316,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u126 Z3306 126),(R Z7165 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z491 u90 90),Z5031,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5547 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2491,(R Z6594 u52 52),Z2491,Z2491⟩,⟨Z3515,(R (R Z7434 u24 24) u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z707 7),(R Z5170 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1839 u34 34) u52 52),Z5736,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨Z2719,(R Z6791 u52 52),Z2719,Z2719⟩,⟨Z3750,(R (R (R Z7695 u24 24) u28 28) u52 52),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4366 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R Z5345 u90 90),Z943,Z943⟩,⟨(R (R Z2082 u100 100) u120 120),Z6068,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6999 u28 28) u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4947 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),Z5466,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2336,(R Z6394 u52 52),Z2336,Z2336⟩,⟨Z3351,(R (R Z7217 u28 28) u75 75),Z3351,Z3351⟩⟩,⟨⟨(R u76 (R Z593 u75 75) 76),(R (R Z5057 u84 84) u90 90),(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨Z1646,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1646,Z1646⟩,⟨(R u121 Z2535 121),Z6700,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,Z7469,Z3593,Z3593⟩⟩,⟨⟨(R Z754 u75 75),(R Z5208 u93 93),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1911,Z5770,Z1911,Z1911⟩,⟨(R u62 Z2789 62),(R Z6835 u24 24),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3801,(R Z7737 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z88,Z4562,Z88,Z88⟩,⟨(R (R u85 (R Z1070 u69 69) 85) u93 93),(R Z5371 u90 90),(R (R u85 (R Z1070 u69 69) 85) u93 93),(R (R u85 (R Z1070 u69 69) 85) u93 93)⟩,⟨(R Z2159 u46 46),(R Z6176 u75 75),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3102,Z7061,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z364 71),(R Z4969 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1369,(R (R Z5493 u63 63) u127 127),Z1369,Z1369⟩,⟨(R u126 Z2394 126),Z6448,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3388,(R Z7278 u75 75),Z3388,Z3388⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z5092 u84 84),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5630,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u98 Z2602 98),Z6733,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3645,(R Z7524 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u76 Z796 76),(R Z5247 u100 100),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1954,(R (R Z5831 u63 63) u127 127),Z1954,Z1954⟩,⟨(R Z2851 u63 63),(R Z6867 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3860,Z7778,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4730 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u85 Z1108 85),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u107 Z2236 107),(R Z6252 u24 24),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3195 126),(R Z7123 u24 24),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4992 u100 100),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u126 Z1541 126),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2461,(R Z6536 u28 28),Z2461,Z2461⟩,⟨Z3454,(R (R Z7351 u24 24) u52 52),Z3454,Z3454⟩⟩,⟨⟨Z680,(R Z5121 u84 84),Z680,Z680⟩,⟨(R (R u98 Z1761 98) u100 100),(R (R (R Z5671 u63 63) u100 100) u127 127),(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,⟨Z2656,(R Z6760 u75 75),Z2656,Z2656⟩,⟨Z3696,(R Z7591 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z851 65),Z5285,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1990 7),Z5899,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),(R Z6912 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3931,(R Z7844 u52 52),Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4211,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5328 u90 90) u93 93) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u56 Z2044 56),Z6020,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2960 121),(R (R Z6982 u24 24) u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z298 u69 69),Z4933,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1172 71),(R Z5443 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2284 76),Z6340,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3319,(R Z7170 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z5036,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5560 u93 93),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2500,Z6644,Z2500,Z2500⟩,⟨Z3534,(R (R Z7442 u24 24) u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z716 7),(R Z5181 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1877,(R (R Z5742 u63 63) u127 127),Z1877,Z1877⟩,⟨(R Z2744 u21 21),Z6799,(R Z2744 u21 21),(R Z2744 u21 21)⟩,⟨Z3757,(R Z7713 u24 24),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4382 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5351 u63 63) u90 90) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2093 57),Z6084,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3033 57),Z7027,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4954 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),Z5471,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2345,(R Z6410 u28 28),Z2345,Z2345⟩,⟨Z3357,(R (R Z7244 u24 24) u75 75),Z3357,Z3357⟩⟩,⟨⟨(R u76 (R Z597 u75 75) 76),(R Z5071 u84 84),(R u76 (R Z597 u75 75) 76),(R u76 (R Z597 u75 75) 76)⟩,⟨Z1652,(R (R (R Z5597 u63 63) u100 100) u127 127),Z1652,Z1652⟩,⟨(R u121 Z2544 121),Z6713,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3609,(R Z7484 u52 52),Z3609,Z3609⟩⟩,⟨⟨Z773,Z5215,Z773,Z773⟩,⟨(R Z1920 u69 69),(R (R Z5778 u63 63) u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u126 Z2806 126),(R Z6842 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3818,(R Z7751 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4587 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u93 93),(R Z5380 u90 90),(R (R u85 (R Z1075 u69 69) 85) u93 93),(R (R u85 (R Z1075 u69 69) 85) u93 93)⟩,⟨(R u98 Z2171 98),(R (R Z6196 u28 28) u75 75),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3117,Z7069,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z368 71),(R Z4975 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1389,Z5499,Z1389,Z1389⟩,⟨(R Z2425 u63 63),(R Z6508 u24 24),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3415,Z7293,Z3415,Z3415⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R (R (R Z5103 u84 84) u93 93) u100 100),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R u65 Z1701 65),Z5636,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2630,Z6739,Z2630,Z2630⟩,⟨Z3656,Z7532,Z3656,Z3656⟩⟩,⟨⟨(R u76 Z801 76),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u98 Z1961 98),(R (R Z5842 u63 63) u127 127),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R (R Z2873 u120 120) u127 127),Z6877,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,⟨Z3864,Z7788,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z268,(R Z4906 u84 84),Z268,Z268⟩,⟨Z1114,(R Z5418 u93 93),Z1114,Z1114⟩,⟨(R u107 (R Z2240 u75 75) 107),Z6268,(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨(R u126 Z3201 126),(R Z7130 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z457,(R (R (R Z5001 u63 63) u100 100) u127 127),Z457,Z457⟩,⟨Z1553,(R (R Z5526 u93 93) u100 100),Z1553,Z1553⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6552 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3470,(R Z7358 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z687,(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),Z687,Z687⟩,⟨Z1768,(R (R (R Z5692 u63 63) u100 100) u127 127),Z1768,Z1768⟩,⟨Z2661,(R Z6769 u28 28),Z2661,Z2661⟩,⟨Z3712,(R (R Z7595 u28 28) u52 52),Z3712,Z3712⟩⟩,⟨⟨Z864,Z5298,Z864,Z864⟩,⟨(R u7 Z1996 7),Z5960,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2944 57),Z6923,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4275 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z919,(R (R Z5333 u90 90) u93 93),Z919,Z919⟩,⟨Z2052,Z6032,Z2052,Z2052⟩,⟨(R u121 Z2964 121),(R Z6988 u24 24),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4938 u90 90) u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1222,(R Z5452 u100 100),Z1222,Z1222⟩,⟨Z2313,(R Z6359 u24 24),Z2313,Z2313⟩,⟨Z3326,(R Z7183 u75 75),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5041 u63 63) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1634,(R Z5570 u93 93),Z1634,Z1634⟩,⟨Z2504,Z6660,Z2504,Z2504⟩,⟨Z3568,(R Z7447 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z723 7),(R Z5193 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1894,(R (R Z5749 u63 63) u127 127),Z1894,Z1894⟩,⟨Z2772,Z6813,Z2772,Z2772⟩,⟨Z3763,(R Z7719 u24 24),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z973,(R (R Z5356 u90 90) u100 100),Z973,Z973⟩,⟨(R u121 Z2119 121),(R Z6104 u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7038 u75 75),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4959,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5483,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2380 126),Z6422,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3375,(R (R Z7252 u28 28) u75 75),Z3375,Z3375⟩⟩,⟨⟨Z606,(R (R (R Z5076 u84 84) u90 90) u100 100),Z606,Z606⟩,⟨Z1656,(R (R Z5607 u63 63) u127 127),Z1656,Z1656⟩,⟨(R u121 Z2551 121),Z6718,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3615,(R Z7513 u24 24),Z3615,Z3615⟩⟩,⟨⟨(R Z783 u12 12),(R Z5229 u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1924,Z5817,Z1924,Z1924⟩,⟨(R u126 Z2818 126),(R (R Z6846 u28 28) u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3829,(R (R Z7757 u28 28) u52 52),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4670 u63 63) u127 127),Z141,Z141⟩,⟨(R (R (R Z1100 u21 21) u24 24) u30 30),(R (R (R Z5396 u63 63) u90 90) u127 127),(R (R (R Z1100 u21 21) u24 24) u30 30),(R (R (R Z1100 u21 21) u24 24) u30 30)⟩,⟨Z2185,(R Z6212 u75 75),Z2185,Z2185⟩,⟨Z3124,Z7077,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z389 1),Z4981,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1393 u75 75),(R (R Z5509 u93 93) u100 100),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2431,(R Z6517 u24 24),Z2431,Z2431⟩,⟨Z3425,Z7300,Z3425,Z3425⟩⟩,⟨⟨Z657,(R (R Z5108 u84 84) u93 93),Z657,Z657⟩,⟨(R u98 Z1744 98),(R (R Z5642 u63 63) u127 127),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2640,Z6744,Z2640,Z2640⟩,⟨Z3671,(R Z7559 u52 52),Z3671,Z3671⟩⟩,⟨⟨Z811,Z5263,Z811,Z811⟩,⟨(R u98 Z1968 98),(R (R Z5856 u63 63) u127 127),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u56 Z2881 56),Z6887,(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨Z3874,(R Z7796 u52 52),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z272,(R Z4910 u84 84),Z272,Z272⟩,⟨Z1128,(R Z5423 u93 93),Z1128,Z1128⟩,⟨Z2254,Z6284,Z2254,Z2254⟩,⟨(R u126 Z3205 126),Z7138,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z462 u12 12),Z5010,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1559,(R Z5535 u93 93),Z1559,Z1559⟩,⟨Z2482,Z6573,Z2482,Z2482⟩,⟨Z3489,(R Z7393 u52 52),Z3489,Z3489⟩⟩,⟨⟨Z695,(R (R (R Z5147 u63 63) u84 84) u127 127),Z695,Z695⟩,⟨(R Z1791 u43 43),(R (R (R Z5707 u63 63) u100 100) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2665,(R Z6777 u52 52),Z2665,Z2665⟩,⟨Z3727,(R Z7616 u52 52),Z3727,Z3727⟩⟩,⟨⟨Z876,(R (R Z5309 u63 63) u127 127),Z876,Z876⟩,⟨(R u71 Z2012 71),Z5972,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2948 57),Z6928,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4114⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34447 ok34447)
