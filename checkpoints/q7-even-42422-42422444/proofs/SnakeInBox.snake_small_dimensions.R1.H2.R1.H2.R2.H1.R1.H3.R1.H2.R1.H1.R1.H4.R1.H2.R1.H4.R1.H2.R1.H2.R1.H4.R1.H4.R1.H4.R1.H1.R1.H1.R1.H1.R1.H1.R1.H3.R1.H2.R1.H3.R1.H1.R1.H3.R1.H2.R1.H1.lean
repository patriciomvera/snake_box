import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s38860 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162443) (lf 936831192845123606) (lf 90117)) (node (lf 14966595743) (lf 136348502523990) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 7822320309438543102010) (lf 14161633475) (lf 14161633475)) (node (lf 7181459491) (lf 134704133898320) (lf 7181459491) (lf 7181459491))) (node (node (lf 106507) (lf 3449251) (lf 7305793448880598712356) (lf 106507)) (node (lf 30239724199971) (lf 864776897476165660) (lf 30239724199971) (lf 30239724199971)) (node (lf 114912455598217) (lf 1008922871206690900) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503516619794991923246) (lf 6494001586253917896712) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14027202705) (lf 1138774) (lf 936857586492899398) (lf 14027202705)) (node (lf 7449600047) (lf 126456722931776) (lf 7449600047) (lf 7449600047)) (node (lf 14027399313) (lf 101164466003980) (lf 14027399313) (lf 14027399313)) (node (lf 2007229) (lf 7674512144379207122956) (lf 2007229) (lf 2007229))) (node (node (lf 1269787) (lf 981886982677020730) (lf 1269787) (lf 1269787)) (node (lf 855787295844221098) (lf 8265096202707324796972) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610379350219) (lf 134704671260708) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522845) (lf 8191264172823892541452) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204359) (lf 3359063) (lf 6494019610548032061466) (lf 1204359)) (node (lf 10625756967207516225552) (lf 1035951068658057312) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377182403) (lf 7822320312737077985344) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909316706469) (lf 8190984947447971807240) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 774704907479523466) (lf 105562176487435) (lf 891813892429758502) (lf 774704907479523466)) (node (lf 58827831877675) (lf 981870487788011548) (lf 58827831877675) (lf 58827831877675)) (node (lf 119860593516682) (lf 1008926169741606998) (lf 119860593516682) (lf 119860593516682)) (node (lf 974931) (lf 7231916385199915925512) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 837764098019508268) (lf 7305793463174249873470) (lf 7748434236364146507923)) (node (lf 1369121227842879504) (lf 14227947604) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698569923) (lf 1103489670777962516) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 7231817308207136849932) (lf 3260675) (lf 3260675))) (node (node (lf 6862900449933387776138) (lf 1116998268757737483) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356211743) (lf 9150593961442522431532) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305045) (lf 1103512761730449446) (lf 15101305045) (lf 15101305045)) (node (lf 3326247) (lf 7453178241490100633620) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 7305649331493499338784) (lf 2483200005)) (node (lf 123708011454609) (lf 1117019159478976523) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687948871) (lf 8486484164185122619456) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805726941383) (lf 828744803935240200) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433745) (lf 954848888546885643) (lf 8781559997477323096102) (lf 1433745)) (node (lf 24741897609229) (lf 119858310889516) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1117012562409242714) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 7305793433487435923464) (lf 1859795) (lf 1859795))) (node (node (lf 954848892909928580) (lf 109955995058183) (lf 999906876395864132) (lf 954848892909928580)) (node (lf 3691405347) (lf 136354475212896) (lf 3691405347) (lf 3691405347)) (node (lf 9003002018649834406084) (lf 1103490770423824406) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195149) (lf 972867688861040652) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 1117002666804314119) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028272) (lf 1008916274136809526) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321423) (lf 134703731900490) (lf 15101321423) (lf 15101321423)) (node (lf 3424565) (lf 7674728321559367811092) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3506539) (lf 7674737335355692335136) (lf 319495)) (node (lf 15235113123) (lf 7822194192156302082076) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874311) (lf 1008916274136924232) (lf 57729796874311) (lf 57729796874311)) (node (lf 59930564976683) (lf 6272613635771236352008) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 5435957261) (lf 11543863340) (lf 972885283463266352) (lf 5435957261)) (node (lf 103915460010125) (lf 16643981366) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 1103489669972656136) (lf 14966972619) (lf 14966972619)) (node (lf 2023655) (lf 999917873659625480) (lf 2023655) (lf 2023655))) (node (node (lf 14564139159) (lf 126450682740747) (lf 14564139159) (lf 14564139159)) (node (lf 16644571321) (lf 837764095804915756) (lf 16644571321) (lf 16644571321)) (node (lf 136903762026697) (lf 1103473178908606496) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211543) (lf 882806691430170636) (lf 3211543) (lf 3211543))) (node (node (lf 8117414157133615890572) (lf 116555346771979) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 869299194036617376) (lf 7114244150) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025113761) (lf 134703328591940) (lf 123710025113761) (lf 123710025113761)) (node (lf 3350935) (lf 720658410730946582) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3440973) (lf 6125039693076896153626) (lf 155659)) (node (lf 12819095703) (lf 1026940568519524359) (lf 12819095703) (lf 12819095703)) (node (lf 4899512387) (lf 8412616119798322495546) (lf 4899512387) (lf 4899512387)) (node (lf 15504007363) (lf 5460866824533992112136) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155211) (lf 3187075) (lf 7674737337554715590692) (lf 1155211)) (node (lf 10847144907794593103878) (lf 8412616103305648078876) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 936859236700815496) (lf 8412697198885266473044) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911023) (lf 7305658325498614562824) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 15033171979) (lf 1071965575314260038) (lf 1812111379)) (node (lf 16040468655) (lf 13422477384) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 1103496267310956556) (lf 5839167571) (lf 5839167571)) (node (lf 16577847487) (lf 8781316788803793485836) (lf 16577847487) (lf 16577847487))) (node (node (lf 85232590957989897477251082) (lf 1035930175722176523) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 855786745484361882) (lf 981879282807259180) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066955) (lf 1103475378334548006) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244321) (lf 936825695286984716) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335435) (lf 3391835) (lf 792718203792261146) (lf 1335435)) (node (lf 12953329823) (lf 1117015861950873696) (lf 12953329823) (lf 12953329823)) (node (lf 1026937276696404162) (lf 9150485886046581620800) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 134155788124324) (lf 5903624711100845686792) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 385041) (lf 126452897726475) (lf 999900283486847014) (lf 385041)) (node (lf 96218878664867) (lf 8486529180390187106332) (lf 96218878664867) (lf 96218878664867)) (node (lf 7315529803) (lf 1035951066443415638) (lf 7315529803) (lf 7315529803)) (node (lf 1007667) (lf 972874285662470152) (lf 1007667) (lf 1007667))) (node (node (lf 5704425491) (lf 981879286095626284) (lf 972886383914434622) (lf 5704425491)) (node (lf 11879702701) (lf 15301640278) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 1103503964429336596) (lf 46734814781461) (lf 46734814781461)) (node (lf 3350935) (lf 6051252709085342334988) (lf 3350935) (lf 3350935))) (node (node (lf 8043618172539877081226) (lf 109960223178824) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11732417495893935505438) (lf 954865381221548086) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1826911) (lf 1103492970789290026) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 828750302298767380) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074084997) (lf 3424613) (lf 7674593220167616217120) (lf 11074084997)) (node (lf 2885984291) (lf 94568469331996) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 1026926275271098432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846534) (lf 972859992011096072) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695883) (lf 981870489734168604) (lf 792726999885283370) (lf 1695883)) (node (lf 59926403915789) (lf 11543593004) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449747535) (lf 9150621011627589025888) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 8191237149027105013768) (lf 2040053) (lf 2040053))) (node (node (lf 10256632915856606773254) (lf 116557292929078) (lf 8781560015069509140550) (lf 10256632915856606773254)) (node (lf 20669939748) (lf 15435907174) (lf 20669939748) (lf 20669939748)) (node (lf 9003002018649834291348) (lf 134700241584150) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162383) (lf 7231871351402665394188) (lf 3162383) (lf 3162383))) (node (node (lf 88521223348365) (lf 116554004594699) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691421881) (lf 1117002666804314166) (lf 106115691421881) (lf 106115691421881)) (node (lf 1008928926708908190) (lf 16443179112) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359031) (lf 972886381095862292) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 3309935) (lf 118757994070048) (lf 1368199)) (node (lf 6778298403) (lf 837755296490635292) (lf 6778298403) (lf 6778298403)) (node (lf 44535120437257) (lf 1117002666804428872) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261609002) (lf 7231844327605877866504) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 3288604689) (lf 12483354682) (lf 8191246178216592326704) (lf 3288604689)) (node (lf 846771849111306380) (lf 12482953274) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040845519) (lf 1103503963624030216) (lf 16040845519) (lf 16040845519)) (node (lf 25233924214) (lf 5534689831825006821388) (lf 25233924214) (lf 25233924214))) (node (node (lf 14563844233) (lf 136348770959414) (lf 14563844233) (lf 14563844233)) (node (lf 11585104751532957909034) (lf 864785692227010604) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101272265) (lf 1103496268653133856) (lf 15101272265) (lf 15101272265)) (node (lf 3326231) (lf 101164465848332) (lf 3326231) (lf 3326231))) (node (node (lf 4228128799) (lf 1117009265149542484) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 119853881704502) (lf 5033730115) (lf 5033730115)) (node (lf 123709622460577) (lf 118760544362566) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506497) (lf 747680008495218710) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548883) (lf 3244369) (lf 7231844337501482516506) (lf 548883)) (node (lf 1318945) (lf 1035947770123173978) (lf 1318945) (lf 1318945)) (node (lf 6778593349) (lf 954865382698156090) (lf 6778593349) (lf 6778593349)) (node (lf 57731139264581) (lf 6051162634893771505672) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1155085) (lf 3416479) (lf 118758262505508) (lf 1155085)) (node (lf 1035923583015338118) (lf 8412670146501176623132) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 8486511196778003169364) (lf 1663051) (lf 1663051)) (node (lf 16040730801) (lf 8191102041038283653128) (lf 16040730801) (lf 16040730801))) (node (node (lf 10403094675) (lf 15436144742) (lf 118761215950928) (lf 10403094675)) (node (lf 12819226791) (lf 126457259802696) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 134699570495500) (lf 6107619411) (lf 6107619411)) (node (lf 16510730430) (lf 6493929530858903093260) (lf 16510730430) (lf 16510730430))) (node (node (lf 120407194837147) (lf 1116994971498381370) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559213) (lf 1116987273641639980) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253867210) (lf 1103486373450989606) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178789) (lf 972859992816402452) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597603) (lf 3539291) (lf 8191210137324945391642) (lf 1597603)) (node (lf 12953329821) (lf 1035953265466703883) (lf 12953329821) (lf 12953329821)) (node (lf 1026937276495052932) (lf 8486457142587358347328) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029942616103) (lf 7674512142180183867400) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 385031) (lf 85770967105564) (lf 972885282792177702) (lf 385031)) (node (lf 6862972516324592599178) (lf 9150620974244193681436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7315529797) (lf 125351439925334) (lf 7315529797) (lf 7315529797)) (node (lf 13651140118577370775602) (lf 118759604944904) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10182981046450943836164) (lf 94567328989228) (lf 972886384317087812) (lf 10182981046450943836164)) (node (lf 11879686289) (lf 123159932829786) (lf 11879686289) (lf 11879686289)) (node (lf 186922681532436) (lf 1103472078725873686) (lf 186922681532436) (lf 186922681532436)) (node (lf 3383707) (lf 7010483400919983849484) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 1026930672914726919) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575611) (lf 1116994970222805046) (lf 12953575611) (lf 12953575611)) (node (lf 53332690001951) (lf 1103490772168654896) (lf 53332690001951) (lf 53332690001951)) (node (lf 3457325) (lf 7453205263087864905748) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3359079) (lf 792721502327144480) (lf 13221601413)) (node (lf 11208532131) (lf 116558702215196) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 954873077937373256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720617126) (lf 5903651732698609958920) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433759) (lf 1035913685262712860) (lf 7674737340853250474026) (lf 1433759)) (node (lf 97318390292645) (lf 13422362678) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 16443179131) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 972886380290555912) (lf 8121147495) (lf 8121147495))) (node (node (lf 86871553228934) (lf 5771804683) (lf 118760544206918) (lf 86871553228934)) (node (lf 34638307680279) (lf 900814488306368556) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232641372183) (lf 1103475377529241626) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 8191102043237306908684) (lf 3293455) (lf 3293455))) (node (node (lf 121506840682637) (lf 981901276328181844) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389089) (lf 1026937269984591926) (lf 106115691389089) (lf 106115691389089)) (node (lf 193520556818464) (lf 134704671473726) (lf 193520556818464) (lf 193520556818464)) (node (lf 3440955) (lf 972888580119150612) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740205138888510980100) (lf 3391859) (lf 7305676355290286866468) (lf 9740205138888510980100)) (node (lf 125905692565667) (lf 1026906483658768412) (lf 125905692565667) (lf 125905692565667)) (node (lf 12101532526851584983048) (lf 9150566955237920948296) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7315742821) (lf 972865489569316872) (lf 7315742821) (lf 7315742821))) (node (node (lf 10805715085) (lf 12886040640) (lf 104465953521726) (lf 10805715085)) (node (lf 3288719399) (lf 126456320278586) (lf 3288719399) (lf 3288719399)) (node (lf 6510223433) (lf 1103466580496564236) (lf 6510223433) (lf 6510223433)) (node (lf 136905708437688) (lf 6124985642184786214924) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14564139169) (lf 900822184887795723) (lf 14564139169) (lf 14564139169)) (node (lf 105016045559979) (lf 900814489246040108) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794139) (lf 1103475378200330276) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 7305793435686459179020) (lf 3277083) (lf 3277083))) (node (node (lf 6375596059) (lf 123154362794070) (lf 6375596059) (lf 6375596059)) (node (lf 6644359235) (lf 123152416636982) (lf 6644359235) (lf 6644359235)) (node (lf 1013431976446263456) (lf 1103496271471706186) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162439) (lf 101165136936982) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 6493992588950267789338) (lf 1138821)) (node (lf 53330676293649) (lf 119856096428122) (lf 53330676293649) (lf 53330676293649)) (node (lf 5704818693) (lf 1008908578226700346) (lf 5704818693) (lf 5704818693)) (node (lf 59930162274341) (lf 7305541231908302716936) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 95118293049477) (lf 3539325) (lf 828759099599880230) (lf 95118293049477)) (node (lf 1400875) (lf 981870486714236956) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 1026937270387376212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15973613744) (lf 7453250292487068925960) (lf 15973613744) (lf 15973613744))) (node (node (lf 12013723795) (lf 16643981323) (lf 130856380727406) (lf 12013723795)) (node (lf 1450033) (lf 119860995244116) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 1103472078591655956) (lf 6107586579) (lf 6107586579)) (node (lf 3187075) (lf 6272586616372495335436) (lf 3187075) (lf 3187075))) (node (node (lf 102815008776339) (lf 954868679756480523) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564735) (lf 981879283881033772) (lf 1564735) (lf 1564735)) (node (lf 999919527894007962) (lf 1103496269055787046) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211559) (lf 828747003763834900) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3342687) (lf 891797395594592282) (lf 1409359877)) (node (lf 123708011454621) (lf 1117018061242564708) (lf 123708011454621) (lf 123708011454621)) (node (lf 56629748359235) (lf 1026926274868330560) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214782563847118798918) (lf 5903633718300100444168) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81605370723245044590002182) (lf 864776899690758172) (lf 972886382303821862) (lf 81605370723245044590002182)) (node (lf 837765199679471754) (lf 105564659515436) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1495239061718728716) (lf 9150593986731289870426) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 2007219) (lf 7305766411889671651336) (lf 2007219) (lf 2007219))) (node (node (lf 10537312389) (lf 102258474139659) (lf 936856481612562500) (lf 10537312389)) (node (lf 450611) (lf 136354072559706) (lf 450611) (lf 450611)) (node (lf 121510599237829) (lf 1103478675795738646) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260681) (lf 6272631652368769122316) (lf 3260681) (lf 3260681))) (node (node (lf 1279038238836817932) (lf 1035937874518523976) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325087) (lf 105560230330422) (lf 12819325087) (lf 12819325087)) (node (lf 12913148743045081579550) (lf 1103503966308384816) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260721) (lf 972870987932844052) (lf 3260721) (lf 3260721)))) (node (node (node (lf 7231862348606289805445) (lf 3359083) (lf 7305766425083811184672) (lf 7231862348606289805445)) (node (lf 11476983971) (lf 125354795368476) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 8486457146985404858440) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 7674539163777948139528) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187857) (lf 85771235967004) (lf 118759605272624) (lf 1187857)) (node (lf 103915460059277) (lf 15033172022) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448519) (lf 1103469878763061256) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 909801898499457032) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458903) (lf 119856096297014) (lf 1071967769371410506) (lf 12416458903)) (node (lf 11437512784544503578646) (lf 1008900880973873196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12618104419007622332438) (lf 1103492969715548186) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227925) (lf 972870987395973132) (lf 3227925) (lf 3227925))) (node (node (lf 8117288054694580748428) (lf 1026937272333533268) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115288670369) (lf 119852807929910) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212113) (lf 1103492972534120516) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162431) (lf 999880488116797460) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13490004101) (lf 3252619) (lf 909828290805055524) (lf 13490004101)) (node (lf 1026915284114751620) (lf 837755299711893532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013063) (lf 8486529204579442917448) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315693613) (lf 6493992579054663139336) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456905) (lf 14228185172) (lf 118760410644548) (lf 11879456905)) (node (lf 4228243499) (lf 116561118134336) (lf 4228243499) (lf 4228243499)) (node (lf 14027448521) (lf 1103473177566429196) (lf 14027448521) (lf 14027448521)) (node (lf 1007675) (lf 7010429357724455305228) (lf 1007675) (lf 1007675))) (node (node (lf 972878685320429716) (lf 102263641784378) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015911276715) (lf 900814490588217388) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696389844702937114) (lf 1103489671851704356) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3391773) (lf 7674737324360576057356) (lf 3391773) (lf 3391773))) (node (node (lf 86441664369572614550798358) (lf 126452897726550) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 15235326147) (lf 1117018059967332406) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 1103512764146368586) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 972886381230080022) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 118757322981398) (lf 155653)) (node (lf 10671579287) (lf 136347495612427) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 900822185827434554) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 134705074339934) (lf 15504023779) (lf 15504023779))) (node (node (lf 221195) (lf 3473785) (lf 7453367401470543560740) (lf 221195)) (node (lf 56628540137507) (lf 9150449837458353291292) (lf 56628540137507) (lf 56628540137507)) (node (lf 119310502109321) (lf 116555346788436) (lf 119310502109321) (lf 119310502109321)) (node (lf 1648378493627121710) (lf 828753600028393480) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 7674638256168252833928) (lf 14630838362) (lf 118760544862278) (lf 7674638256168252833928)) (node (lf 11879702699) (lf 12885770304) (lf 11879702699) (lf 11879702699)) (node (lf 15101206673) (lf 1103489670241091596) (lf 15101206673) (lf 15101206673)) (node (lf 1810621) (lf 972858892767887372) (lf 1810621) (lf 1810621))) (node (node (lf 50031738724379) (lf 1026922976333217803) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844221082) (lf 8412670155297269645356) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610379350171) (lf 1103503965503078436) (lf 122610379350171) (lf 122610379350171)) (node (lf 3490079) (lf 909804097522712588) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335431) (lf 3424599) (lf 7010528444612839030810) (lf 1335431)) (node (lf 10805829789) (lf 1035951066443415563) (lf 10805829789) (lf 10805829789)) (node (lf 125908377215173) (lf 900825484362317888) (lf 125908377215173) (lf 125908377215173)) (node (lf 134155788370116) (lf 630578721601978376) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 774704907278172292) (lf 109960223064075) (lf 909828290939273254) (lf 774704907278172292)) (node (lf 90067113590792198824411146) (lf 9150566931048665137180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119860392116362) (lf 119853881704534) (lf 119860392116362) (lf 119860392116362)) (node (lf 974899) (lf 7305703361494888349704) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 954857684640038923) (lf 972885284402790462) (lf 1220629)) (node (lf 11215908654132681342992) (lf 136353669906516) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 1103490770289606676) (lf 14698569875) (lf 14698569875)) (node (lf 3285391) (lf 7305604284502109274124) (lf 3285391) (lf 3285391))) (node (node (lf 8043492070650799079562) (lf 1116998270033264704) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576148527) (lf 1026915280154820652) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101304989) (lf 1103478677137915946) (lf 15101304989) (lf 15101304989)) (node (lf 3162411) (lf 6051252713483388846100) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 738678306798600224) (lf 4630683653)) (node (lf 8265006124671624773776) (lf 1117019160754192486) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98530627489893313900199942) (lf 981890278997311552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941351) (lf 7231799291609604079624) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695889) (lf 85770967367708) (lf 936839988938145830) (lf 1695889)) (node (lf 59926403964965) (lf 123156845821996) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465227) (lf 1026943867457142880) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 7453367386077380771848) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 109960223064118) (lf 8781650085962545086532) (lf 1237015)) (node (lf 12550824099) (lf 126459138850916) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834406036) (lf 1103496267982045206) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244301) (lf 738667311682322444) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186389) (lf 1117002666804314123) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028256) (lf 1026930672914726966) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321375) (lf 134704134553680) (lf 15101321375) (lf 15101321375)) (node (lf 3473717) (lf 972885281584218132) (lf 3473717) (lf 3473717)))) (node (node (node (lf 581639) (lf 3162479) (lf 972886381901168672) (lf 581639)) (node (lf 8338730055520019054755) (lf 8486276978811053899804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 1026930672914841672) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 6493974564656153624584) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731785) (lf 1105974) (lf 7453376415266868084784) (lf 2214731785)) (node (lf 846773498580123812) (lf 105565599039546) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040714443) (lf 1103490769484300296) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 118756383457288) (lf 2039929) (lf 2039929))) (node (node (lf 10805747849) (lf 9060565046) (lf 10805747849) (lf 10805747849)) (node (lf 1531963) (lf 9150422824656682041388) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 134702523744288) (lf 14564368585) (lf 14564368585)) (node (lf 3227927) (lf 909828289194442764) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 116557561544788) (lf 1302559) (lf 1302559)) (node (lf 869298094524989600) (lf 136347495612470) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 123709890961617) (lf 1103512763743715396) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375425) (lf 6272631657866327261206) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286731) (lf 3457357) (lf 6272613645666841002010) (lf 286731)) (node (lf 14966579351) (lf 1026940570868416602) (lf 14966579351) (lf 14966579351)) (node (lf 5704818755) (lf 8486403096093294919738) (lf 5704818755) (lf 5704818755)) (node (lf 15504007331) (lf 5534653800828964536328) (lf 15504007331) (lf 15504007331))) (node (node (lf 1269899) (lf 3219847) (lf 972886382169604132) (lf 1269899)) (node (lf 10847144912193109417990) (lf 8486403079600620503068) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 972888033719779464) (lf 981901274113589332) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1958095) (lf 7453232278088559411208) (lf 1958095) (lf 1958095))) (node (node (lf 1812127763) (lf 15301927012) (lf 936859785516154954) (lf 1812127763)) (node (lf 11745452199) (lf 119860189937736) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 134704671064076) (lf 6107603027) (lf 6107603027)) (node (lf 16577716415) (lf 5682272791614206427148) (lf 16577716415) (lf 16577716415))) (node (node (lf 85232590957989897410068490) (lf 1035930178205564986) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559227) (lf 1008900880974135340) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066907) (lf 1103478676869480486) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277089) (lf 8781587004781436207116) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597579) (lf 3440987) (lf 999900282681540634) (lf 1597579)) (node (lf 15100813471) (lf 1117015860944044043) (lf 15100813471) (lf 15100813471)) (node (lf 954873085387358340) (lf 954868679890862144) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892455) (lf 828743704423596040) (lf 1892455) (lf 1892455))) (node (node (lf 647185) (lf 10470088732) (lf 101166210678822) (lf 647185)) (node (lf 102816082665643) (lf 1026906484061798428) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436432397) (lf 123152416637014) (lf 5436432397) (lf 5436432397)) (node (lf 811091) (lf 882806691161735176) (lf 811091) (lf 811091))) (node (node (lf 46731190509573) (lf 1008900883859898412) (lf 891817186803892286) (lf 46731190509573)) (node (lf 12953460911) (lf 15435874390) (lf 12953460911) (lf 12953460911)) (node (lf 186922681647172) (lf 134700107366420) (lf 186922681647172) (lf 186922681647172)) (node (lf 3449251) (lf 6125039685380314759180) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 981894678989979720) (lf 1286173) (lf 1286173)) (node (lf 11732412989545260630046) (lf 981886979388424246) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690034775) (lf 134702523875376) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 7010483405318030360596) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3457381) (lf 7305676353091263610912) (lf 13221568645)) (node (lf 2886000675) (lf 10469425180) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 9150611986836148224064) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720846502) (lf 8191029983444245594120) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1302663) (lf 981870486713761803) (lf 101166479114282) (lf 1302663)) (node (lf 11068532859376786292772) (lf 136350985551916) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5302214727) (lf 1117015860944126048) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 882780300735184904) (lf 2007269) (lf 2007269))) (node (node (lf 10256777031044682629126) (lf 116553870131211) (lf 972891882009526342) (lf 10256777031044682629126)) (node (lf 20669939732) (lf 136354877866086) (lf 20669939732) (lf 20669939732)) (node (lf 52232641470535) (lf 1071939182941552662) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211535) (lf 7305658327697637818380) (lf 3211535) (lf 3211535))) (node (node (lf 103914654638229) (lf 116557561380948) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691421873) (lf 116554004594742) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843297) (lf 134706147819630) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 8191246162823429537812) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1630343) (lf 3342703) (lf 828753601907441700) (lf 1630343)) (node (lf 3020201989) (lf 864776894657511452) (lf 3020201989) (lf 3020201989)) (node (lf 57729259970569) (lf 8412697192288196706376) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288176133265261412394) (lf 7305631303900850290696) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5436088337) (lf 12483387450) (lf 936845486496284720) (lf 5436088337)) (node (lf 846773498580074636) (lf 119859250413626) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712209) (lf 134699302060040) (lf 1712209) (lf 1712209)) (node (lf 25233924200) (lf 5682263784414951669772) (lf 25233924200) (lf 25233924200))) (node (node (lf 14564139157) (lf 864793387331960843) (lf 14564139157) (lf 14564139157)) (node (lf 11585104751532957909018) (lf 8412580083304722071596) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711950553) (lf 134704671227936) (lf 16711950553) (lf 16711950553)) (node (lf 3162395) (lf 7305766414088694906892) (lf 3162395) (lf 3162395))) (node (node (lf 6375612447) (lf 119855827861590) (lf 6375612447) (lf 6375612447)) (node (lf 5570601027) (lf 1117012562409111606) (lf 5570601027) (lf 5570601027)) (node (lf 1013431976714764496) (lf 1103503967784779846) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522881) (lf 6494019608349008805910) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548899) (lf 3342673) (lf 7305631313796454940698) (lf 548899)) (node (lf 53328528793629) (lf 1035947767908483083) (lf 53328528793629) (lf 53328528793629)) (node (lf 4899512325) (lf 9150539925943575281722) (lf 4899512325) (lf 4899512325)) (node (lf 59930162520101) (lf 6272523563778688778248) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 3020136461) (lf 3441021) (lf 828755801064947750) (lf 3020136461)) (node (lf 126455045701766) (lf 8486457122796149047324) (lf 126455045701766) (lf 126455045701766)) (node (lf 7181295691) (lf 1008922871877861460) (lf 7181295691) (lf 7181295691)) (node (lf 1949904) (lf 6494019600652427411464) (lf 1949904) (lf 1949904))) (node (node (lf 12013707411) (lf 15436177510) (lf 114361558171728) (lf 12013707411)) (node (lf 16040452263) (lf 13422641224) (lf 16040452263) (lf 16040452263)) (node (lf 5839151171) (lf 1103512759985618956) (lf 5839151171) (lf 5839151171)) (node (lf 16510599358) (lf 7231799293808627335180) (lf 16510599358) (lf 16510599358))) (node (node (lf 102814874558611) (lf 900825487650652224) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559197) (lf 8265123224305089069100) (lf 12953559197) (lf 12953559197)) (node (lf 999920078253867162) (lf 1103489671985922086) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195173) (lf 6051225691885624573972) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3244383) (lf 972885281986871322) (lf 7158066364012550996100)) (node (lf 15100813469) (lf 125351439925259) (lf 15100813469) (lf 15100813469)) (node (lf 1026937276696404100) (lf 954868681233039424) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 57731273252903) (lf 972858892499451912) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385055) (lf 85765531074571) (lf 8191237165519779430438) (lf 385055)) (node (lf 783720904639398026) (lf 1116978477548781596) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436383245) (lf 1117019159478976598) (lf 5436383245) (lf 5436383245)) (node (lf 2023669) (lf 999900281473581064) (lf 2023669) (lf 2023669))) (node (node (lf 10537312403) (lf 1116987273641295883) (lf 8191246189211708604484) (lf 10537312403)) (node (lf 12953460881) (lf 125358956118106) (lf 12953460881) (lf 12953460881)) (node (lf 119311307530437) (lf 1103473178237517846) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178761) (lf 7231844329804901122060) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 1026930675263766600) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575599) (lf 900825483422728246) (lf 12953575599) (lf 12953575599)) (node (lf 52232909938767) (lf 1103492971191943216) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178801) (lf 828753600833699860) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074183301) (lf 3457383) (lf 891813892027105312) (lf 11074183301)) (node (lf 11476967587) (lf 10469687324) (lf 11476967587) (lf 11476967587)) (node (lf 1035937878814244998) (lf 8043735289215570313288) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870067985174806694) (lf 7231817306008113594376) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695903) (lf 1035913683047514123) (lf 891806191687614506) (lf 1695903)) (node (lf 97318390292621) (lf 14227767350) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 1103463281693196296) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 8191246156226359771144) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805764245) (lf 9328836662) (lf 1071975471858434118) (lf 10805764245)) (node (lf 30239992635415) (lf 954857684640120876) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 134702523695130) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326223) (lf 828755799320117260) (lf 3326223) (lf 3326223))) (node (node (lf 103914386137229) (lf 1008922871206674439) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691323553) (lf 1035944469373550646) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457250336) (lf 1103503967247908926) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473723) (lf 972891878654083092) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740205138888510980100) (lf 3424627) (lf 765702103586127908) (lf 9740205138888510980100)) (node (lf 125905692565637) (lf 1035913683047727132) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614661) (lf 8412724213885960978504) (lf 114912455614661) (lf 114912455614661)) (node (lf 893035) (lf 720650714149552136) (lf 893035) (lf 893035))) (node (node (lf 11879456909) (lf 13422878792) (lf 891820490707484740) (lf 11879456909)) (node (lf 4228259887) (lf 12483117114) (lf 4228259887) (lf 4228259887)) (node (lf 6510223377) (lf 1103469879031496716) (lf 6510223377) (lf 6510223377)) (node (lf 1121531563521802424) (lf 6272559594774731063308) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14564139145) (lf 900822189384204346) (lf 14564139145) (lf 14564139145)) (node (lf 105016045559963) (lf 8043681230626878980140) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909840411) (lf 1103478676735262756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 882782499758440460) (lf 3293467) (lf 3293467))) (node (node (lf 4228112407) (lf 123151745466379) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 1117015860944044086) (lf 13356277955) (lf 13356277955)) (node (lf 1013430876934635680) (lf 134704671572042) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211591) (lf 7674728322658879438870) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 6272640667264605274138) (lf 1204357)) (node (lf 10625612834976808796176) (lf 1117012562409111559) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 97926681115941660810297348) (lf 1026922976736215098) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13134568226422340206660) (lf 7453115184498247565320) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 7305703377987562766374) (lf 6346382602072256233604)) (node (lf 25841543503907) (lf 1008892084881113116) (lf 25841543503907) (lf 25841543503907)) (node (lf 120410416439491) (lf 9150611997831264501844) (lf 120410416439491) (lf 120410416439491)) (node (lf 1704112) (lf 7674611221371986198536) (lf 1704112) (lf 1704112))) (node (node (lf 14161207443) (lf 16644137080) (lf 122058139566174) (lf 14161207443)) (node (lf 35737416622125) (lf 123159530176596) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698586323) (lf 1103478675661520916) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 6493947545257412608012) (lf 3195139) (lf 3195139))) (node (node (lf 120407194820755) (lf 981890281211904064) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356244535) (lf 9150566939844758159404) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305051) (lf 134704671277094) (lf 15101305051) (lf 15101305051)) (node (lf 3227943) (lf 7010456383720266088468) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 936833391868379162) (lf 2483101701)) (node (lf 12953329809) (lf 126452897759334) (lf 12953329809) (lf 12953329809)) (node (lf 47834058006599) (lf 105560230510656) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526599) (lf 6051207670890045292552) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187979) (lf 900805696441352220) (lf 8191246172719034187814) (lf 1187979)) (node (lf 1417261) (lf 109962706092076) (lf 1417261) (lf 1417261)) (node (lf 1495254455284219916) (lf 1026940568922259546) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 2023651) (lf 7674701293364533772296) (lf 2023651) (lf 2023651))) (node (node (lf 14295474325) (lf 102263909990454) (lf 999917877686157380) (lf 14295474325)) (node (lf 483379) (lf 125359358771296) (lf 483379) (lf 483379)) (node (lf 121510599237781) (lf 134702523662358) (lf 121510599237781) (lf 121510599237781)) (node (lf 3293449) (lf 828752500785184780) (lf 3293449) (lf 3293449))) (node (node (lf 1279039888305586188) (lf 1035937872303685643) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 864796144299262110) (lf 954873077803057206) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025195727) (lf 134702926594110) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309873) (lf 936849887495585812) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3391851) (lf 7305793446681575456800) (lf 1105927)) (node (lf 12013854883) (lf 126454307012636) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453701) (lf 954873079279550536) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500738633) (lf 972862191034384392) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1140957193) (lf 1116978477548142603) (lf 101166881767472) (lf 1140957193)) (node (lf 103915728511141) (lf 15301640246) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966989007) (lf 1103472077786349576) (lf 14966989007) (lf 14966989007)) (node (lf 7986667575) (lf 972891877848776712) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563942551) (lf 123151745204235) (lf 118761215295568) (lf 14563942551)) (node (lf 11437512780695877238806) (lf 1026915279751790636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622493385) (lf 1103496268250480666) (lf 123709622493385) (lf 123709622493385)) (node (lf 3277077) (lf 765688909446594572) (lf 3277077) (lf 3277077))) (node (node (lf 8117414157133615939732) (lf 1026937269984591883) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 869299194305118384) (lf 123151745466422) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025212065) (lf 1103496271069052996) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244351) (lf 5903651740395191353366) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13490069641) (lf 3375481) (lf 118759605174308) (lf 13490069641)) (node (lf 125355399856260) (lf 7379562406379015110684) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455614601) (lf 1026930673317609544) (lf 114912455614601) (lf 114912455614601)) (node (lf 892973) (lf 7231862342004387381256) (lf 892973) (lf 892973))) (node (node (lf 14026940553) (lf 14227767307) (lf 999906881764573252) (lf 14026940553)) (node (lf 7449468971) (lf 12885606464) (lf 7449468971) (lf 7449468971)) (node (lf 15101206735) (lf 1103475376589717516) (lf 15101206735) (lf 15101206735)) (node (lf 1007725) (lf 7231790286609372577804) (lf 1007725) (lf 1007725))) (node (node (lf 972878684649324680) (lf 102260353220619) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015911276699) (lf 9150485875051465343020) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696388194831515674) (lf 1103490771363348516) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3440925) (lf 972886380558991372) (lf 3440925) (lf 3440925))) (node (node (lf 10805829787) (lf 126450683002891) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 126450951569462) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 134704671621200) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 8191246163922941165590) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 999881587628425238) (lf 286725)) (node (lf 12819095707) (lf 136348770959446) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 8043681238323460374586) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789635) (lf 16443441256) (lf 15369789635) (lf 15369789635))) (node (node (lf 352267) (lf 3506553) (lf 882795693897973796) (lf 352267)) (node (lf 56628540203047) (lf 900805693153017884) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311039013001) (lf 1117009263874195540) (lf 119311039013001) (lf 119311039013001)) (node (lf 1648378493358686254) (lf 7010510420318724866056) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1204243) (lf 14630871130) (lf 999907981276201030) (lf 1204243)) (node (lf 11879702695) (lf 136352327729216) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322158224) (lf 1103490769752735756) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16376365244) (lf 8191020978444014092300) (lf 16376365244) (lf 16376365244))) (node (node (lf 85231410240267290920763402) (lf 1026922978950807610) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844155546) (lf 954857686116761644) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 121510733439179) (lf 134701181108260) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178785) (lf 8781559983183671934988) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597575) (lf 3490135) (lf 7453250302382673575962) (lf 1597575)) (node (lf 106113677910173) (lf 1035951068926492768) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907571875973) (lf 8412616123096857378880) (lf 125907571875973) (lf 125907571875973)) (node (lf 134155788370084) (lf 5534689829625983565832) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 139275) (lf 116557292929035) (lf 936849888703545382) (lf 139275)) (node (lf 90068884478223274941366282) (lf 1008892085552283676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981897982089117834) (lf 1117012562409111638) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007715) (lf 7453277314084833198088) (lf 1007715) (lf 1007715))) (node (node (lf 1946329107) (lf 94567060389932) (lf 882809987549134910) (lf 1946329107)) (node (lf 1369129474381430800) (lf 14630469718) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 981901281160872082) (lf 1103492969312894996) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3318163) (lf 7453178237092054122508) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539944263818) (lf 954873081225707592) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 96111964126363120197550110) (lf 9150611975841031946284) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832803997) (lf 134702523826218) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 6125039689778361270292) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3375461) (lf 828753601639006240) (lf 9463472261)) (node (lf 1335331) (lf 136347495776267) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 8486511185782886891584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 7305586267904576503816) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302667) (lf 85767678558219) (lf 118758396723238) (lf 1302667)) (node (lf 26941055082509) (lf 125355869110316) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 9150612004428334268512) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 7674728314962298044424) (lf 1728691) (lf 1728691))) (node (node (lf 47830836371475) (lf 109955995058187) (lf 972888583474593862) (lf 47830836371475)) (node (lf 12550824083) (lf 15301689444) (lf 12550824083) (lf 12550824083)) (node (lf 9002984002601856041108) (lf 134704671146006) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260685) (lf 6272640659568023879692) (lf 3260685) (lf 3260685))) (node (node (lf 103914386186381) (lf 1117002668079775816) (lf 103914386186381) (lf 103914386186381)) (node (lf 1441187619047604256) (lf 1035937872303685686) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967070927) (lf 16443441336) (lf 14967070927) (lf 14967070927)) (node (lf 3506485) (lf 882786897804951572) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122439) (lf 3244399) (lf 891800694129475616) (lf 1122439)) (node (lf 1351717) (lf 774704904928591900) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 1035937872303800392) (lf 57729259986953) (lf 57729259986953)) (node (lf 58830516477995) (lf 828750301493461000) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288473609) (lf 442379) (lf 7674737344151785357360) (lf 3288473609)) (node (lf 792728653582860428) (lf 109963645616186) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 134704671031304) (lf 14966972615) (lf 14966972615)) (node (lf 206716307161192) (lf 999873891047030792) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12416458901) (lf 9329000502) (lf 12416458901) (lf 12416458901)) (node (lf 34638576050203) (lf 7379562415175108132908) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885013) (lf 1103489671583268896) (lf 16711885013) (lf 16711885013)) (node (lf 3277079) (lf 936849886958714892) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 1117009263874179079) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 1008926169741606966) (lf 1597507) (lf 1597507)) (node (lf 123709890961569) (lf 1103496271203270726) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408193) (lf 6493992586751244533782) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548875) (lf 3490125) (lf 828750302701420570) (lf 548875)) (node (lf 14966841503) (lf 1026940568519524363) (lf 14966841503) (lf 14966841503)) (node (lf 6778560579) (lf 900822187169611834) (lf 6778560579) (lf 6778560579)) (node (lf 1035953273856082082) (lf 5682227753418909384712) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1400971) (lf 3375485) (lf 891802893152731172) (lf 1400971)) (node (lf 88859811120685952352403462) (lf 900805694495195164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972891882211819656) (lf 9150566961834990714964) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1958063) (lf 7674593206973476683784) (lf 1958063) (lf 1958063))) (node (node (lf 3422773267) (lf 15301640203) (lf 118760813297738) (lf 3422773267)) (node (lf 12819226795) (lf 123158724870216) (lf 12819226795) (lf 12819226795)) (node (lf 5704933443) (lf 118756652048396) (lf 5704933443) (lf 5704933443)) (node (lf 16040845503) (lf 6051207673089068548108) (lf 16040845503) (lf 16040845503))) (node (node (lf 87421711769747) (lf 102263910383674) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685107373) (lf 1026915279752052780) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 134702523793446) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293473) (lf 118756651892748) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1335443) (lf 3473755) (lf 101165405372442) (lf 1335443)) (node (lf 123708011454623) (lf 1117015862219309152) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026930679425286276) (lf 8043735284817523802176) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273482311) (lf 7231790284410349322248) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 253963) (lf 10469212171) (lf 1071957877524906022) (lf 253963)) (node (lf 102815948431523) (lf 9150611967044938924060) (lf 102815948431523) (lf 102815948431523)) (node (lf 5033730061) (lf 1117015860944044118) (lf 5033730061) (lf 5033730061)) (node (lf 811059) (lf 891813890416492552) (lf 811059) (lf 811059))) (node (node (lf 5704491029) (lf 1035922479140667403) (lf 118760007335998) (lf 5704491029)) (node (lf 106114751766673) (lf 868438) (lf 106114751766673) (lf 106114751766673)) (node (lf 186922681647124) (lf 1103512760522489876) (lf 186922681647124) (lf 186922681647124)) (node (lf 3514795) (lf 6272613637970259607564) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236565) (lf 981894675969933323) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405487) (lf 1008908577555300406) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034719) (lf 1103486374122078256) (lf 53332690034719) (lf 53332690034719)) (node (lf 3391789) (lf 7231844334202947633172) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 3506533) (lf 7231916398394055458848) (lf 10000375941)) (node (lf 3422871587) (lf 102265050841116) (lf 3422871587) (lf 3422871587)) (node (lf 127007486173379) (lf 1035933474525855808) (lf 127007486173379) (lf 127007486173379)) (node (lf 1071983720075411622) (lf 675614717875765256) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433735) (lf 981870490002604060) (lf 7453340383171314171946) (lf 1433735)) (node (lf 11068532857727317475340) (lf 12482723894) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989323) (lf 1117018059967381604) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 7453376393276635529224) (lf 2007253) (lf 2007253))) (node (node (lf 84023517546408279781031942) (lf 116557561364534) (lf 936857581124190278) (lf 84023517546408279781031942)) (node (lf 169328146415636) (lf 16643981418) (lf 169328146415636) (lf 169328146415636)) (node (lf 52232641470487) (lf 1103469879971020826) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244303) (lf 7453232280287582666764) (lf 3244303) (lf 3244303))) (node (node (lf 121506840682645) (lf 981901276059746388) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691421857) (lf 981901273039798326) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332689952801) (lf 1103489673596534846) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 891794097059708948) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3482023) (lf 828755800930730020) (lf 1122313)) (node (lf 6778363941) (lf 900805692213346332) (lf 6778363941) (lf 6778363941)) (node (lf 57729796874249) (lf 8486484168583169130568) (lf 57729796874249) (lf 57729796874249)) (node (lf 109412288167125515646877738) (lf 7453205256490795139080) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5436219409) (lf 12886007872) (lf 118759067811888) (lf 5436219409)) (node (lf 1433647) (lf 123157785346106) (lf 1433647) (lf 1433647)) (node (lf 6510223439) (lf 1103463281961631756) (lf 6510223439) (lf 6510223439)) (node (lf 136905775325369) (lf 5903624713299868942348) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12416458889) (lf 864793392365174842) (lf 12416458889) (lf 12416458889)) (node (lf 11585104751532957843482) (lf 864785693569187884) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16711885001) (lf 1103503965234642976) (lf 16711885001) (lf 16711885001)) (node (lf 3195163) (lf 7674701295563557027852) (lf 3195163) (lf 3195163))) (node (node (lf 2080595991) (lf 119852807929867) (lf 2080595991) (lf 2080595991)) (node (lf 6644342851) (lf 1026943867054456886) (lf 6644342851) (lf 6644342851)) (node (lf 1013431976714764448) (lf 134703462809670) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3547567) (lf 7453250300183650320406) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 7453205266386399789082) (lf 77978150488493595035746308)) (node (lf 53330676293663) (lf 1035947770391609434) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042054213) (lf 102261695627322) (lf 55531042054213) (lf 55531042054213)) (node (lf 55531981545509) (lf 6493884492663606050824) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 80999653353768227677749252) (lf 3473789) (lf 7305676356389798494246) (lf 80999653353768227677749252)) (node (lf 126455515504774) (lf 954848890023739420) (lf 126455515504774) (lf 126455515504774)) (node (lf 6107521091) (lf 9150593983432754987092) (lf 6107521091) (lf 6107521091)) (node (lf 1949872) (lf 7231889363602151653384) (lf 1949872) (lf 1949872))) (node (node (lf 14161191059) (lf 1138794) (lf 122060287705182) (lf 14161191059)) (node (lf 16040583343) (lf 136352864600136) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 1103466581033435156) (lf 5839151123) (lf 5839151123)) (node (lf 15973728446) (lf 6051225687487578062860) (lf 15973728446) (lf 15973728446))) (node (node (lf 120407060603027) (lf 900825483422728203) (lf 120407060603027) (lf 120407060603027)) (node (lf 12684992669) (lf 8412697176895033917484) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253801626) (lf 1103490771497566246) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309861) (lf 6125012668180596998164) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3277151) (lf 7674737332057157451802) (lf 1089541)) (node (lf 106113677893777) (lf 125353654567012) (lf 106113677893777) (lf 106113677893777)) (node (lf 1630279) (lf 9150539929242110165056) (lf 1630279) (lf 1630279)) (node (lf 56631493189671) (lf 8191020976244990836744) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647199) (lf 85771235541020) (lf 7453376409769309945894) (lf 647199)) (node (lf 837765199746654346) (lf 11543167020) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7315529741) (lf 136347495776342) (lf 7315529741) (lf 7315529741)) (node (lf 2007267) (lf 101164197412872) (lf 2007267) (lf 2007267))) (node (node (lf 14295408787) (lf 1116987274916986924) (lf 891820485338775620) (lf 14295408787)) (node (lf 864788446912544912) (lf 126458467762266) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510330785989) (lf 747680009770287126) (lf 121510330785989) (lf 121510330785989)) (node (lf 3211529) (lf 7305631306099873546252) (lf 3211529) (lf 3211529))) (node (node (lf 1279039888305635348) (lf 1026930672914726923) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953575583) (lf 954868679756480566) (lf 12953575583) (lf 12953575583)) (node (lf 105784551419033653416149022) (lf 1103496269726875696) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211569) (lf 7305658332095684329492) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221666949) (lf 3228009) (lf 999900283084193824) (lf 13221666949)) (node (lf 12013838499) (lf 119857237147676) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177416278150) (lf 8265096218100487585864) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500755045) (lf 7305604282303086018568) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695919) (lf 85770967531548) (lf 909820590197129258) (lf 1695919)) (node (lf 103915460059301) (lf 704566) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 1103464381204840456) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 891787499989942280) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563860629) (lf 119855827861558) (lf 999907975907491910) (lf 14563860629)) (node (lf 34638307581975) (lf 94563771793452) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248672326) (lf 1103489671180615706) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178773) (lf 7010528436916257636364) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 1008922871206674443) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557171377) (lf 116555346772022) (lf 106115557171377) (lf 106115557171377)) (node (lf 193520556703776) (lf 134702925938750) (lf 193520556703776) (lf 193520556703776)) (node (lf 3506491) (lf 936830093333495828) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188989884648439812) (lf 3506547) (lf 7305703376888051138596) (lf 1188989884648439812)) (node (lf 94569074278532) (lf 85769020948508) (lf 94569074278532) (lf 94569074278532)) (node (lf 119310502125765) (lf 1008916274808094792) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315742765) (lf 6125057697579801018376) (lf 7315742765) (lf 7315742765))) (node (node (lf 14026940557) (lf 13422362635) (lf 909834889216999492) (lf 14026940557)) (node (lf 7449485359) (lf 136351925076026) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502259728) (lf 1103472078054785036) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007723) (lf 6493920523659648335884) (lf 1007723) (lf 1007723))) (node (node (lf 828750302433935496) (lf 954865384644313146) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 103916399648923) (lf 8265042159511796252716) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696389844703002698) (lf 134702523777060) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326235) (lf 8781532961585907662860) (lf 3326235) (lf 3326235))) (node (node (lf 6375596055) (lf 123154631229526) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 1035953265466703926) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 1103503968053215306) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 972885281718435862) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 828753601236353050) (lf 1335429)) (node (lf 10625756950164884652048) (lf 1117012562409111563) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111478853827) (lf 1035930175990972474) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134568226422340206628) (lf 7674476113383164837896) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 702640716170477700) (lf 9328574471) (lf 855785095410728998) (lf 702640716170477700)) (node (lf 32438747504683) (lf 85769021210652) (lf 32438747504683) (lf 32438747504683)) (node (lf 981897982089117834) (lf 9150621005030519259220) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007735) (lf 972870987127537672) (lf 1007735) (lf 1007735))) (node (node (lf 12013756563) (lf 94567328563244) (lf 1071978769453793374) (lf 12013756563)) (node (lf 35737416605713) (lf 125358553464916) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916739) (lf 134702523645972) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 828747003226963980) (lf 3227907) (lf 3227907))) (node (node (lf 120409073901723) (lf 1008911876090232843) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356244527) (lf 8412724198492798189612) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832853205) (lf 1103503965637296166) (lf 14832853205) (lf 14832853205)) (node (lf 3260711) (lf 7231817312605183361044) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 6272631663363885400096) (lf 4630585349)) (node (lf 15100813457) (lf 126450951569419) (lf 15100813457) (lf 15100813457)) (node (lf 56630687899719) (lf 1116998268757917760) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526567) (lf 6124994647185017716744) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187975) (lf 900805696709787676) (lf 891803992664358950) (lf 1187975)) (node (lf 26941055131685) (lf 116559775957036) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495254454881517580) (lf 9150612001129799385178) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 2023635) (lf 8191210127429340741640) (lf 2023635) (lf 2023635))) (node (node (lf 14295408773) (lf 105562176487478) (lf 118760409989188) (lf 14295408773)) (node (lf 417811) (lf 126458870415456) (lf 417811) (lf 417811)) (node (lf 119311307415701) (lf 855766400827375638) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326217) (lf 7305649320498383061004) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397525) (lf 1035937874786959432) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 109956934729782) (lf 1581121) (lf 1581121)) (node (lf 15101321435) (lf 134703329247300) (lf 15101321435) (lf 15101321435)) (node (lf 3375413) (lf 7305793440084505690132) (lf 3375413) (lf 3375413)))) (node (node (node (lf 73735) (lf 3441003) (lf 972885282389524512) (lf 73735)) (node (lf 15235080355) (lf 10469851164) (lf 15235080355) (lf 15235080355)) (node (lf 57729259987013) (lf 9150539933640156676168) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621353597059760200) (lf 6051252706886319079432) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 2214731789) (lf 1116978478823964700) (lf 7305766433879904206896) (lf 2214731789)) (node (lf 97318390243469) (lf 15435874358) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 1103473177297993736) (lf 16040730831) (lf 16040730831)) (node (lf 2040055) (lf 8191291192222633558024) (lf 2040055) (lf 2040055))) (node (node (lf 12416376969) (lf 123154631229494) (lf 122060287049822) (lf 12416376969)) (node (lf 93696104730988573316399126) (lf 94565113970732) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930389) (lf 1103503964831989786) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293461) (lf 7305703363693911605260) (lf 3293461) (lf 3293461))) (node (node (lf 8117414157133615939724) (lf 1035944471588290644) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 869299194305118368) (lf 125351037157430) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123710025179345) (lf 134704671522884) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277119) (lf 6272586621870053474326) (lf 3277119) (lf 3277119)))) (node (node (node (lf 900799099506311300) (lf 3408249) (lf 1071957877390688292) (lf 900799099506311300)) (node (lf 1026915284114751620) (lf 864776896133988380) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125705) (lf 9150611991234194735176) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 7453223270889304653832) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 14228217940) (lf 107764488405060) (lf 11879587985)) (node (lf 4228243495) (lf 123158187999296) (lf 4228243495) (lf 4228243495)) (node (lf 15101206729) (lf 1103478675124649996) (lf 15101206729) (lf 15101206729)) (node (lf 25502367852) (lf 7305577262904345001996) (lf 25502367852) (lf 25502367852))) (node (node (lf 972878685320429704) (lf 981886982408585274) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015911211163) (lf 954857684774584364) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825607806998102042) (lf 1103492970386636836) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3473693) (lf 891789699013197836) (lf 3473693) (lf 3473693))) (node (node (lf 10805829783) (lf 126453166162006) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 1117019159478976566) (lf 14161600707) (lf 14161600707)) (node (lf 6913024035) (lf 118761215451216) (lf 6913024035) (lf 6913024035)) (node (lf 3457353) (lf 891795196571336726) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 548869) (lf 3391821) (lf 6051252716781923729434) (lf 548869)) (node (lf 14966579355) (lf 1008926169741606923) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 8265042167208377647162) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 134705073422430) (lf 15369789603) (lf 15369789603))) (node (node (lf 614411) (lf 3539321) (lf 7453376408669798318116) (lf 614411)) (node (lf 10846928735012479320070) (lf 8265042150715703230492) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 972891882211819716) (lf 8265123246295321624660) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1958119) (lf 7231871349203642138632) (lf 1958119) (lf 1958119))) (node (node (lf 1543675923) (lf 15033491552) (lf 108864000032838) (lf 1543675923)) (node (lf 12819243183) (lf 116561655005256) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 1103492968776024076) (lf 1728595) (lf 1728595)) (node (lf 16577847519) (lf 666609717644263436) (lf 16577847519) (lf 16577847519))) (node (node (lf 85232590831888008332066826) (lf 1035930177937129530) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 846779546229620890) (lf 9150539918246993887276) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 121510733373595) (lf 1103512761596231716) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211553) (lf 8191291194421656813580) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204363) (lf 3359067) (lf 7453277323980437848090) (lf 1204363)) (node (lf 123705863954589) (lf 1117015860944044039) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377182341) (lf 900825485704495168) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099004218327990436) (lf 5682263782215928414216) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 253969) (lf 119855827861515) (lf 118759605190694) (lf 253969)) (node (lf 90068884532267569981440010) (lf 9150593952646429409308) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436432453) (lf 1026943867054456918) (lf 5436432453) (lf 5436432453)) (node (lf 1007699) (lf 7674638242969750470664) (lf 1007699) (lf 1007699))) (node (node (lf 46731190509587) (lf 981879282806915083) (lf 7674737351848366751806) (lf 46731190509587)) (node (lf 106114751783085) (lf 15033172054) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 1103496267847827476) (lf 1744981) (lf 1744981)) (node (lf 3326211) (lf 693631315408535564) (lf 3326211) (lf 3326211))) (node (node (lf 8043618171440365453450) (lf 954873081494143048) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11732417495893935570974) (lf 1116987273641803820) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1008927827197329564) (lf 1103489672254357546) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3244331) (lf 6272613642368306118676) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3391845) (lf 7305658338692754096160) (lf 10000343173)) (node (lf 2617548835) (lf 136348770959466) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 1008911876761583680) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805189808295) (lf 7674521149379438624776) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433739) (lf 85771235803164) (lf 7305703380186586021930) (lf 1433739)) (node (lf 59926672416805) (lf 126455380754476) (lf 59926672416805) (lf 59926672416805)) (node (lf 6376005711) (lf 1035951066711900256) (lf 6376005711) (lf 6376005711)) (node (lf 1108019663920054450) (lf 972885280778911752) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 47832447049751) (lf 109960491499574) (lf 909835983359918150) (lf 47832447049751)) (node (lf 102266595197074) (lf 136354743648356) (lf 102266595197074) (lf 102266595197074)) (node (lf 9003002017000365523092) (lf 1103503964563554326) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293453) (lf 828753600296828940) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230797) (lf 116557292945492) (lf 121506572230797) (lf 121506572230797)) (node (lf 175926222913568) (lf 109958276907062) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967070879) (lf 134705074077790) (lf 14967070879) (lf 14967070879)) (node (lf 3522869) (lf 7674737328758622568468) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1237127) (lf 3285391) (lf 936836690403262496) (lf 1237127)) (node (lf 3020202019) (lf 9150359765465805717532) (lf 3020202019) (lf 3020202019)) (node (lf 57729796874309) (lf 109958277021768) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288176133265261609034) (lf 7010483398720960593928) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5435957257) (lf 1138742) (lf 972886382974910512) (lf 5435957257)) (node (lf 846773498580123788) (lf 116560715481146) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714439) (lf 118756383612936) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161192) (lf 8781650052977196253192) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14563942549) (lf 136348502523958) (lf 14563942549) (lf 14563942549)) (node (lf 32439015923739) (lf 7822284272944942678060) (lf 32439015923739) (lf 32439015923739)) (node (lf 136904298930377) (lf 1103490771094913056) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293463) (lf 999900281742016524) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 1117009263874179083) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 1026940568519524406) (lf 4765294659) (lf 4765294659)) (node (lf 123709890896033) (lf 134704671539270) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440961) (lf 828753600967917590) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 7010483408616565243930) (lf 286739)) (node (lf 8191210140627843104918) (lf 1026940571136852058) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5704851525) (lf 9150485882748046737466) (lf 5704851525) (lf 5704851525)) (node (lf 1876069) (lf 5903588682303826657288) (lf 1876069) (lf 1876069))) (node (node (lf 1663115) (lf 3391869) (lf 936838889426518052) (lf 1663115)) (node (lf 95668720124038) (lf 9150485866255372320796) (lf 95668720124038) (lf 95668720124038)) (node (lf 972891882211803272) (lf 8412724220483030745172) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16040911023) (lf 972868788104249352) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 15301959780) (lf 111063023288394) (lf 10134659219)) (node (lf 16040452267) (lf 125357748158536) (lf 16040452267) (lf 16040452267)) (node (lf 5704933395) (lf 1103503963892465676) (lf 5704933395) (lf 5704933395)) (node (lf 16510730462) (lf 6272568601973985820684) (lf 16510730462) (lf 16510730462))) (node (node (lf 102815008792731) (lf 1116994970222805003) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107357) (lf 94565114232876) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 101166210834470) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326241) (lf 5682272796012252938260) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597587) (lf 3490139) (lf 7453340374375221149722) (lf 1597587)) (node (lf 10805813393) (lf 1035953267681312868) (lf 10805813393) (lf 10805813393)) (node (lf 8412670170696942895236) (lf 8412670166292385923136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616135) (lf 7305577260705321746440) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385035) (lf 10470121500) (lf 7305793449980110340134) (lf 385035)) (node (lf 102816082649251) (lf 1035913683316555804) (lf 102816082649251) (lf 102816082649251)) (node (lf 7315480589) (lf 1035953265466703958) (lf 7315480589) (lf 7315480589)) (node (lf 679987) (lf 936849886690279432) (lf 679987) (lf 679987))) (node (node (lf 5704425477) (lf 94565113888779) (lf 7674737355146901635140) (lf 5704425477)) (node (lf 12953460909) (lf 16643981398) (lf 12953460909) (lf 12953460909)) (node (lf 1531270608053633044) (lf 1103469879702585366) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3547567) (lf 828750301761896460) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 981894679258415176) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691405471) (lf 1026922976333217846) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690001999) (lf 1103489672657010736) (lf 53332690001999) (lf 53332690001999)) (node (lf 3440941) (lf 7305631310497920057364) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074117765) (lf 3539301) (lf 7305703374689027883040) (lf 11074117765)) (node (lf 6644097059) (lf 109961632350236) (lf 6644097059) (lf 6644097059)) (node (lf 927851487757353094) (lf 1116998268758081600) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1108012517094375590) (lf 8781325793804024987656) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695879) (lf 1026906483658555403) (lf 972885283060613162) (lf 1695879)) (node (lf 11068532859376786243596) (lf 12885426230) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731147) (lf 1117019159479009382) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 7674737322161552801800) (lf 2023543) (lf 2023543))) (node (node (lf 10671546515) (lf 9060401206) (lf 999917877820375110) (lf 10671546515)) (node (lf 20669825044) (lf 864785690750533676) (lf 20669825044) (lf 20669825044)) (node (lf 47834326425623) (lf 1103472078994309146) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260687) (lf 7674593209172499939340) (lf 3260687) (lf 3260687))) (node (node (lf 103914654638221) (lf 981901273039798283) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691389105) (lf 1008922871206674486) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556818512) (lf 1103490773108179006) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391803) (lf 7674755343157132083220) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188959098322862084) (lf 3359091) (lf 7231889378995314442276) (lf 1188959098322862084)) (node (lf 10773348923200854310916) (lf 954848888547098652) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101532530700077023300) (lf 981894677043822664) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 109412288176132714901618730) (lf 7674566185375712411656) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 9731940489) (lf 12885426187) (lf 891817192172601406) (lf 9731940489)) (node (lf 3288719403) (lf 125356808634426) (lf 3288719403) (lf 3288719403)) (node (lf 53331750412361) (lf 666609718919331852) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905708437720) (lf 6051198665889813790732) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14563942537) (lf 900822189115768890) (lf 14563942537) (lf 14563942537)) (node (lf 11585104749883086422042) (lf 9150449846254446313516) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1117015867454554312) (lf 1103473179177041956) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244315) (lf 8191210129628363997196) (lf 3244315) (lf 3244315))) (node (node (lf 4228112411) (lf 119856096297046) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 1035951066443415606) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976714698912) (lf 1103512763877933126) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178821) (lf 118759605059606) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 6272631660065350516762) (lf 1106053)) (node (lf 53330676293661) (lf 119853881704459) (lf 53330676293661) (lf 53330676293661)) (node (lf 6778691653) (lf 981886980462428218) (lf 6778691653) (lf 6778691653)) (node (lf 57731139018789) (lf 7231754255613330292744) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 95118293082253) (lf 3506557) (lf 7453250308979743342630) (lf 95118293082253)) (node (lf 1035923583015338118) (lf 9150539909450900865052) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7181393995) (lf 8486529211176512684116) (lf 7181393995) (lf 7181393995)) (node (lf 15973613744) (lf 7305676339897124077576) (lf 15973613744) (lf 15973613744))) (node (node (lf 10403111059) (lf 16644104312) (lf 14497022056) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 14227783764) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586627) (lf 1103469879568367636) (lf 6107586627) (lf 6107586627)) (node (lf 3162371) (lf 6125012663782550487052) (lf 3162371) (lf 3162371))) (node (node (lf 120409073885339) (lf 954868683179196480) (lf 120409073885339) (lf 120409073885339)) (node (lf 864795044787617948) (lf 8486484153190006341676) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 990912328639266970) (lf 1103492970520854566) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162407) (lf 6272586620770541846548) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3318163) (lf 972886381498515482) (lf 872488965)) (node (lf 123705863938193) (lf 1117018059967332363) (lf 123705863938193) (lf 123705863938193)) (node (lf 47833655337027) (lf 981890277923536960) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029808136231) (lf 666607518621007880) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647215) (lf 864776894657298443) (lf 7674737338654227218470) (lf 647215)) (node (lf 837764100167843978) (lf 102266124582956) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1495254455284219972) (lf 1008926170412744794) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 2007251) (lf 7231979435594699227144) (lf 2007251) (lf 2007251))) (node (node (lf 117108525670547) (lf 102263641554998) (lf 972891881875308612) (lf 117108525670547)) (node (lf 1466419) (lf 14630600794) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 1103475377260806166) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227913) (lf 7453205258689818394636) (lf 3227913) (lf 3227913))) (node (node (lf 1279039888305635340) (lf 1026930675532202056) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819325103) (lf 1026926274868150326) (lf 12819325103) (lf 12819325103)) (node (lf 12913153249393488019486) (lf 134704671359024) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244337) (lf 7010528441314304147476) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 101165808025632) (lf 13221798021)) (node (lf 15235063971) (lf 123155772080156) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177349128326) (lf 8412670170690432434248) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273498697) (lf 7453178234893030866952) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7600842271574581133446) (lf 85769020735499) (lf 118758665158698) (lf 7600842271574581133446)) (node (lf 95119232770189) (lf 14630469686) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 675614719150833672) (lf 14027448523) (lf 14027448523)) (node (lf 7986798679) (lf 7674755336560062316552) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805764233) (lf 119852807667723) (lf 118760812642378) (lf 10805764233)) (node (lf 11437512784544503578662) (lf 981879282806997036) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12618104422856248672278) (lf 1103490770692259866) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195157) (lf 7453250294686092181516) (lf 3195157) (lf 3195157))) (node (node (lf 6936696433977169445004) (lf 1026937269984591879) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557105825) (lf 1117009263874179126) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025212121) (lf 1103490773510832196) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522875) (lf 118757188763668) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1188989885118226438) (lf 3539315) (lf 792723701350400036) (lf 1188989885118226438)) (node (lf 125355869642914) (lf 1116978477548355612) (lf 125355869642914) (lf 125355869642914)) (node (lf 110514274869385) (lf 9150593976835685220424) (lf 110514274869385) (lf 110514274869385)) (node (lf 893029) (lf 6272631650169745866760) (lf 893029) (lf 893029))) (node (node (lf 10805715081) (lf 13422911560) (lf 936856486981271620) (lf 10805715081)) (node (lf 3154468903) (lf 109964048269376) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573321) (lf 738667312957390860) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007707) (lf 828743704692031500) (lf 1007707) (lf 1007707))) (node (node (lf 972865490509791368) (lf 954865381221548043) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 103916399583387) (lf 8486403088396713525292) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696389844703002650) (lf 1103486373316771876) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3375389) (lf 7453376395475658784780) (lf 3375389) (lf 3375389))) (node (node (lf 6375858207) (lf 125353386082390) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 125351439925302) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 134703731245130) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 7674737329858134196246) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 8191102050933888303130) (lf 1597573)) (node (lf 87046201075363972919820304) (lf 1117012563684425818) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907571876035) (lf 1116994970223198266) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134568224772871192612) (lf 972854494452875272) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 774698310208405636) (lf 102263641554955) (lf 882806693175001126) (lf 774698310208405636)) (node (lf 32438613270563) (lf 1116978477548617756) (lf 32438613270563) (lf 32438613270563)) (node (lf 113263322349706) (lf 1117009263874359380) (lf 113263322349706) (lf 113263322349706)) (node (lf 974947) (lf 7010555456314998652936) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 837764092583575563) (lf 130854232637544) (lf 14161240211)) (node (lf 11215908654132681342992) (lf 126458065109076) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 1103486372243030036) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 7010456379322219577356) (lf 3252619) (lf 3252619))) (node (node (lf 120409073868947) (lf 1035933474257109003) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356211759) (lf 1008900881645305900) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853149) (lf 134701315325990) (lf 14832853149) (lf 14832853149)) (node (lf 3309863) (lf 7305604288900155785236) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 828752502127362080) (lf 1409392645)) (node (lf 15101075617) (lf 1117019159478976519) (lf 15101075617) (lf 15101075617)) (node (lf 56630687883331) (lf 8412697187890150195264) (lf 56630687883331) (lf 56630687883331)) (node (lf 127008828350631) (lf 6493929528659879837704) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302673) (lf 954848891969896476) (lf 909818391173873702) (lf 1302673)) (node (lf 26941055131661) (lf 11543429164) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495254455284170764) (lf 1035947768177016922) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 2023603) (lf 855758702970912776) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670533) (lf 105557411676171) (lf 1071975471724216388) (lf 117108525670533)) (node (lf 3959873587) (lf 15033253984) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 1103489670912180246) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 7674584201973245181964) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397517) (lf 109960491778120) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356162593) (lf 981894675969933366) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195679) (lf 134703463465030) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391797) (lf 7453367392674450538516) (lf 3391797) (lf 3391797)))) (node (node (node (lf 188423) (lf 3457387) (lf 882793494874718240) (lf 188423)) (node (lf 12013887651) (lf 136349911810076) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 981894675970048072) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621361843598311496) (lf 6125039683181291503624) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 3288473613) (lf 11543085067) (lf 7305793455477668479024) (lf 3288473613)) (node (lf 103915728511117) (lf 868406) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198023) (lf 134702523547656) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 936823496263729160) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563860617) (lf 126452897726518) (lf 130856380121192) (lf 14563860617)) (node (lf 16711688377) (lf 1116987273641377836) (lf 16711688377) (lf 16711688377)) (node (lf 15101272277) (lf 1103472079396962336) (lf 15101272277) (lf 15101272277)) (node (lf 3162391) (lf 792710507210866700) (lf 3162391) (lf 3162391))) (node (node (lf 8117414155484147122316) (lf 1035944469373550603) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869299194305052832) (lf 126450683002934) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123710025179297) (lf 1103503967650562116) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309887) (lf 7305631311597431685142) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1138699) (lf 3424633) (lf 855774096133701668) (lf 1138699)) (node (lf 125355869642884) (lf 8486367050803601473564) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311039013061) (lf 1117002666804592712) (lf 119311039013061) (lf 119311039013061)) (node (lf 61030076833839) (lf 7674584199774221926408) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14027071633) (lf 1106006) (lf 909835988728627270) (lf 14027071633)) (node (lf 7449468967) (lf 125357211287616) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 134702523580428) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007261) (lf 7453151215494289850380) (lf 2007261) (lf 2007261))) (node (node (lf 972878685320413320) (lf 981886979388424203) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 102816351084699) (lf 8043735273822407524396) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350227) (lf 1103496268921569316) (lf 122610379350227) (lf 122610379350227)) (node (lf 3490077) (lf 972888579582279692) (lf 3490077) (lf 3490077))) (node (node (lf 12819112095) (lf 9329000534) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 136347495776310) (lf 15235342531) (lf 15235342531)) (node (lf 7181459523) (lf 1103503968455868496) (lf 7181459523) (lf 7181459523)) (node (lf 3490121) (lf 972891878788300822) (lf 3490121) (lf 3490121)))))))
set_option maxRecDepth 524288 in
private def p38860 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35a965c1ef01064b2a95ac05d25694b361df8a7a8f3f0d543cf52cb82164b261aa925ca58f1b6c8bd44a189ae12823a8c0b90ea24b1641b88690d094b0e39b87a6a5830394265871ea57b130c02e83ef25794afe02e92bd88c6111295dc0e509a218cc38f474d8e9a02e295cc08f09c612823a6c74d0e6e01ca95bc5e90a094ad60038070a56711e428247538ea602e2958c05d02954abe3318498a31f17348c7471f88ca017438f52ad8e9202e2955c3650cc615cc60b5221a4420a2294cd299017121c644888710d614aa62e584f4a54f0fcc29e842aa54b017401d806ea5470cbc1ef52a18e6e1eda94fc5cb0a094a7607182f10f3d4a6e02e803d08d601c2924c3bf064948a62e684f48f3f017492488370f3e0a1c00780052451492602e873b0ece492294cc74f0fbb219c3ee529785760cd294ac7630edd48c600a80b924621c6a3d5c8370f5548d60469234a527094c17347fb8fc21fea948c04f05ae094c13a474b8e9602e2947c365246702e49198184a31f02e427a918f0e914a361848692a51749e41e35289a4be086a943c32f05cd4a1602e80db012a01c439b8742a507042c0a442a386ca0a8a940c5110b5615da90bc069242d49fe04282a28f9f22443e747a990ce1ea293ec32f04e9113e03584d907e6113a3a3c7ab106e1d1a93dc0f305ba0cd2920c08901e60b74920527990fe1f9a147c305051d1b9e37392778dfa21f4448888e8e5b1cb440e5217860a485a93ad1c90ba120a6448882890ff220443f52738ea202e2938c4fd0be5205e4488816a4df0cec1a547cd8caa306a398c3c10e621f32936c33b069149ae32a9174a4d3142c8bd526789ba035a92dc33b24b5499615287a5817248c43d247a391121e8a931c24b0c6e0a32930c8790f35497e3c4873790f21cda926c0612499497602f80b92486053292dc34923ee0daa92cc89b0f99495e04784a0a4ab481437352538112027a3dac7a50f6a0c82926c03900dd1d064458740a43b4874190517b8d621bf48bd886ea483013c04d4a6391161e923cbc06124991ca6531826d15511c963fd80b90e521d4a38cc7970f3e1c6439287330ff249023fac74d01711c7e05c87490e9a1c6438f87330fea49069208072a4a321e43fa524f8f3e20dc3fc524d84960a22925c3ef0aa21122924c06f000605223dac88b0f69491e047924589ae035a391c72301711d8e43c8762a4871d8c43c874c8e471c8c3a747bb8e4a1eea920c00708891d7e444875ea47f017c01d80e3243701bc05c921b0e6548f6034828e8ecb219c3b847238e461d940a4523b81120272912d2250f2d48e60f68148a46f22243cb476d91161db291ac25305711fc644487f0a4671db4918c88b0e9548be3c2821c834b022c0d2522d817e0cd2915c76510ce1e72914c14900de489e3af922591121cca3abc88b0ead09fe046827ea343023c8d052238e4a1e7a42dc89110b548863cf80b90e4a1d4213fc30d056909de13b801d04fd06a604581a8a43f092c14341a9822e06a290ec0b90f66486e4448748a43301a4188921784a20a3a90ac06b07e6114a909c01f242300c413a51878096461a446c88d0df9483e04581a8a41b13942f547cb8d0e1c42397c72f0f9547de8fb87cc84bb096c12e86c6a4171b74364835f0de11bbe2b286c906be1bca2b0c6c90ac21bba396c72d1109482636886590dc9481e0918176a3d347a43e6520590fa1efe44887bea40747cc2e752018dae10f42aa51ff907e1cb43f483c28fc7095c01947318e621f8a8fec3c306b21f8c3e4c89b0f9147ee2b691e4a3f3205c448883a8f83085c1e1472b8f820f0c39587e6a3ef226c3de51f58696469637e91a50f8147ce275869290e721cc35851f18ef620664408818904f209c44d8776a3df1b7438851ed902a47ae44d8826a3d3226c43d51e781fa0cd28f2c6c90ddd478e358882b110221ca8f0c555102a208644d8820a3bf0e0c1c28343056547768eb86c6a3b722043e051d986660cac06b51d7805a00bc30651d584c20c3c15951d387261c128e8c30d0561473e18582b2a39b1b948e5c5cf239321fc440883ca38f142429551c5803600bc21551c387060e1c0468253061a0aca8e0c25305aa0ac28dfc3b1070546f604784df07f612928ddcedb08c23b428dcc3210f2e22243d951b7871a0e1a8dac0bf018617228d9c4e5041617223ecc2f306460ea43d988890fb146c61c88704a35f01ac22751ad8fee46ae4338764a35303240678032a34f1bf442491a59102224a12bc25504ae1b1a8d1c06b09be113a8d0c4e10949467e349869b0612467627480d6a3370454292519989b6465e10085c8a32b02f40658242a3271b2436e86f2a323019407c807ca31f2224407518d8bce1c128c5c5d90e09127604783f50939462626c806b08e60fcc228518780ca03ec240807c893b135c24e518589b211ec22751838dfa0f0444788910fc9460637b84970ce645fe2ba917d8dfa209c8bdc89b111945e618782b4a2ef1bdc33984970cd545d6373861d10fa211e4488846a2e70b2c37e87b110da22528b8c6f7092e15ea27fc645052d13de27b84ff01ad45be08f81a2a2db1b0435e864f0c920c4c147516b8daa1ba28b4c51d0a3e00ca8b3c6e922cb1a8c1a451638df20cfc1cd8368852f09641858296a2c31bdc2d585110ae911be278843d08dd) (ReplayFast.packedGroup 6 0x35a9bfc3cf06694df61ea8704a6f71cf440984f4a6f301349295377879e0eea917c75f245d4dd61848334a5e7019c979537385f61fd29b8c0d50a094dbe07e918d0a094db62f08242a6d7005c91d5369841a0eea153c36505f21dac3d19365001e0a9a9b3c04d24754d76079804f26b94d961b281ef03094d8e1ca82e8a6c30ebc06b535f860e0834974535d85ba494a8cec20d23394d6e1f38442a6b3043c0a8535780ae10aa982c20900ce4c129aac7410f0d4d4e2728456a6a30bc43188680a33b0c548ce534f89ca11529a6c75702614d2e1f984e5235d4d2601b806ea68f0cec1b452a780aa4a9a9a2c4d9235d4d0e1a487bf0fca0f029a0d1ab0e414cfe26c850483a7074c382533d81ea075491d533b87e646ba99cc3f308554cde018842ca66b1b2438251b985e218c48dc8288a66715440a65331908248ba997c1ab02814c7698e83baa65b1d6c390532b87e6115a994c02304e94c9e1b183ba86cf0d9c8bd53258c56115a991c04f24754c8627383f308a14c7e39387bca63b0c54387531b839248ea98cc04524754c5e3f586fca62b13f434d5313862a4c4627380d6a61f013c07882e1039e026a986d1a70c3d4bfe0789252a5d71554412c8250f054b2e8f58574a583013c07a923aa57f0d8c1de83baa57702543a192b18e6e01ba957c0f524a54ab61f9842ea53b1bf43f583c2a50b073c0e8870487f30fe41fb86c6a4c707c4420409d809e02723dac1ab24750a9617782bd04921ed4152525b911e20fc2e7524f81fe1412925c50b081e14aa924d24f088916ce0fb85b2a4430184910523f810e4b02914c2f125751c9626587248e33018c38c489b83ce48fa151c085054522662639228912f0bcc9244895810e4aba449c2fd25952246031926291171334925488981024a12440c1e725fd21e603592ea90ef079c958487383ce4a72436c4c5257d21ae37c925a90d3014c13a406f80ba01ba03ac05d00e901c602e807080ef017403b466f8dea19ba335c6f50cd519b637a866c8cd31bd433446678dea199a2bec6f70af915e637b85788aeb1bdc2ba418581060612143c061050d0a9604282a4830f020c0c3418b8106062a222c0630889025604080948887018c221444980c61122223c063088d06260418188851b0184146428980c20a22145c0610515053602f814c8297017c0a5414980be0522153c085054d1266043849886d31be41b4457b8dee15ea2bbc6f70aed0dbe37c836e86db1be41b6436b8df20daa433c88110e5208e4408822909322044244863912221da403c891100d1eb644887ac8ef322443bc471d90f21c7242ac87910a91d6643c875890832224956471791121c5a400c88910c51fb644488008fd71fb43f547d78fda1f5a3e3c7ed0f8d1e063f6878083f321040fc483f908220fa417c841105d20964208824903b210440e480d908220323ffc8410ffd1dfe420877e90bf21b442f485390da214a405c86d10151ff643687fc909721b4425472791361c9a42cc89b10b1214644d88508fc31f8443548398fc220e2409c7e1102520de41b886890af20dc42b4795906e1e5241ac86710691e2e433878a8e37222c38d479391161e4a37ec8990df9223e44b86fc90ef223c37e4875912a1bf2437c8930df91ac643b86b08f0721d4358472790de1ac20fcc78303f1005639380148e431c8400a471d8e3a005238dc71b00291c5e38b8014a607038c02e9302a6170c341d882b8a43f018490f52398216017c91c524d83ca4932147c069051d4a0637b9280a3ab02348ea51cf811a473a8e8c08d23a1470604691c0a30b01ac8c240a38112028a312c6cb0c4913fe03484fe893f023c24f44a3811e128a149c06905250a460348290852b01a414a42b9811a0ae2158c08d05610ace04682b2856b023415a42b7811a0ada2a1c6cd0a851146035845082a3019c0a8409b8112026a050c0890141188e36586228c531b2c31446278d96189a2a4c6cd0a91151636685448a831b342a045478d9a151a03ec06500f91bc636486f08de71b24379516f811645ba0d1c08b0345068604581a0834f022c0d3445380d6114a22ac06b08a94c2636f91e4a3470fec8d153078092464214bc069052d4c1618a9266a6074a24037524d810604240d681848f6321b43d84fb181ca49320ecc39105c5075e0ec870303ad3cde79b81af035a3bfa79bcf3703623ec294cc2f301d20efc18f528383de01841aa9282a33317848cc409d811203c404e409f81120aec04f45b38b6605343b387df075516ce2d992990755115e0358456a6031d8c3ed47a9871a0e123b8c7a90ee11f7e41b87de8f371e6c43c87da900b1f84402476b91121daa97fc10702914bf630b8ca6a5f700bc21852f98116081c97452f7805e006c240842ea5eb044401952f383fa035a978c03108614bbe1288278a2f302348bc52ed80ca012403e474f89b61a5a05cc74f01714bae08084d901ad4ba608092e789b6035a3adc8670eb54b9611883e2a5c70aec19052e1877e086a96fc49716154b76042925ca5b70d5439152d98fe21cca392c05d010e1c9495e52d78eda1fca250c08f09414abe1f792aea43f0bdc90f52d582021d22969c7f31007222c4014749811a0c0c06b407380ba02e43a488890e6601cc0029220a5a30cc406b52438172490c0a544a5811e1292967c069060a)) (q (ReplayFast.packedGroup 6 0x814a31c37d0341518607e945f83fe035aa2ec0fd28b7080406b545989ce1152a2bc3030565515618182d104a60ac2a29c5f90c3d5146a1c80d701160e1a4d9c417081e26caa27c4ab094e3beaa26d27722d543868708442a89703fc0788f00a893131423190e1088d511e33182a48e8f0afc04a874724fd51160f6810b0309510e18383baa8830c1c19a543f907e223aa1ec5e10a0950ee3318682a873023418680d6a86f167c0ef5435820e042c7755433823a483aa18c71b0e69490e02f9242a52b07b40c2929502954b0e961927ea85f0afca16c24b24fd50ae02b8032a853134c3178444a84f080c08b8150a82b137ca0a5425840a0df418683baa8470df48e85421a3b61f9aa0fc5090a5921464288844a83b1684382541b82220682a0cc6c10c45505e28d8540a82b0fec228541390922172a08c34d0d5a187aa07c6c908670e5438244298852007c219540da3ca501e35d8624a8070ce43e38348a7fb207444753fb8b3a146c2a153e38ce24f8a9fac817108e186c355852aa7d7146c2a353d3832e077a9e5c4230a914b4607e85eb0402467a520c87510be19b251ec6c10c4a188c02b83f7085528c63e891db24dd288e4c4852c9427167c4ef49fb9076173a4efc1970b25262640e88850dd124b640c852c901321f4374466f8c0e1814019457d8a36164211bca3d27a6288c4048a130b3616f411b88310fae020c042857d0cde164c38787150d660e64382836d27f9234e35e859091530ca49684809846e1bdc9f5917c8cdf08dc416885f10621f5c0418087010a19f49e5866f0cea19c4356892d14620dbc36589890b1f0e34382457d846e20b442f88310fae020c04286b70d7a1c14389870f07324f2c1b68a3d0cea26241c6892c846f020c11b8507147a15f48b88a128afb4f4c511857d046e1af4387868b27ea22a403f808701020214290858f093e16522c7c5230d7a1c3c345868d0e26163c10289bb01ae0684281837d0bde4f047ab4237a7a6288c2be93f5115201fc0418087046e277c40488d32792284c2c989fb032226ec38a49fb8732202446993d3144615f49fa88a900fe020c0428593032e06444c489bb0e1e1acca01836c93771a3434580d7044e258628185ee901308dc4ef93d31446021c040896109d613f44dd840f0972202440c91c713f5267e34680d692c34f4c51193f50afa020c04085ef04224fec0db899f0ef61c4c43f86dd12c245ac52053fb810602043658a31036e28f43be867110be4f8a4cfc39927a6288c9fa857d27f6284c2c980830102021438281b706e61ddc4c4925906d908de9e98a230afa4fd436694070e260e6438282370bde17ac10883cd0aba267c4fd8a410da61ba4a04d279078508de9e98a230afa501c387868b0d1a1c4c9fa88a900fe140c06b82050b264fec5094227846e089c06b54078dba29044b093d3144615f49fa93eb28165024a038808a817157c2f55409810e020427584baa80f21fc8b554058276150aa01d3d314464fd43e787e507321c24382869507260c641e0899e8afb020c04385a90b7a284c4fd85110af9500609681b8a7ff217c43a53fd86e626229fdc083010e15ec28889faa7eb020c043859b0b42284c9e489dea7e30e641e153d3a7a64fae3398a3ca7b749643bb53d3947a1bd49e98083010e02149ed93eb0dfa223c4468781105e2164335866d0cfa1aac388857b27e2284c4cf859f27e94f6e51e86f527a6020c04380850dfa22343c087d710b219ac33693e30cfa1ab4518871106de1b2c9f889890e0a4f6c4cf53f982d6076a9fbc6fd0d3a1ba29fad3d911a54fce446833b24b20dba9f8c083010a0e641b683b113114fbe405882ca7db0cbc34b53eb8fae1bf29f4c33b06dd4f9e18793e584a60aca9f1c087010a4f329f0d2770dd14f7e10883dea7bb1c2c1c153d9810602049eb53d393f61b7452089610d66020c0438081010a4f4c4cf916b10fa1de43e7882922c645844c48a1327b61c142cf93d8a7b7020c040838f27b3234c9ebc217036d4f4e4fd86dd14821b3c35986bf01064f4c50993d5a5024f4441553d392c227ec9e98989071646fc38281970b3a234c4ef85090dd221f440b812d0a594f4e0418085067e0dbc3e893d190fe1ba29e7c4db0a06035a9e5c087010a19f49e553cd8bf219b29e5c66b14794f26285857aa78f01843fc925124464f163fa800b05114f0e04384cf10814f0604480f101ad4efe00d8274a77b0fcc23a91aea777014491d536d81fe4db29dcc3ef08ca4ea29dbc4e503f64e9c2c582370b914ed610080ff25cd46b602f8551111646b40a653b3836602521d2c2f3077e0e929d8c6cb04f54ebe01e80e508d601c29d6c5a303c14eae01e845f27531114870d2d900e13e1622f90e09eef3e1431b8f76a74f162c8b753a58ad217c29aac09526aa08729d1c1f306aa05229d0c1a1034a047c2c8539f80a2494a9cec5710b9119060178113022a115c31dc63b0c821b1a9cdc6910e1d0b7e16f870487ff169438243fd87fe0ff4363528f810a0be49475399a44a0a22941c355250648ac143539783a248ea90fc355020e487c9158148a72b0fe421543d787ae1c129c9c4d908a14e4623c8454a71f219c4158574a71b1a2c387538b860e03f41e98334a71316ac10e5387848e4a949128286a70b06bc10d5383898e21029c0c0670412) (q (ReplayFast.packedGroup 6 0x91ca87c2ff051154362738450aa170fd4252550985ea037c3fa47ab8b16483a3b9c25d24791d1e1b282bf0ee60614001800f0e8d1dce3b987650f561d1415180050129541e2b9818aaa0b02140418e9b06fa3962a81c1f706020eaa3a3c2ef0e8d54060f6810b029953fe20186c6a9fb16348de54fb85ee0a32a7cc055085a10c429e848ca9ef096415954f582360542a79c1c1283553c6077807ca9df18dca76c66329d7092c14487a10fc21a02a74c1c32835539e36394e589c6100c24f54e390ea538642f8666905b217c41646118f7a1f1c39388870c221b92a6fc06700ca08fc0bb54dd90fa211c30d48278aee209c0db54db81265292a6cc6dd23c9535e1c58704a9ab1a1c370870ea9a71b4437254d18cf612daa67c51d0859504640d881f10961f1ca0854cd882a532e2fc861aa9431a8435194a0a993168c2f754c783fe50e2a62c6ab0a52187a9bcd37903b5530e3018622a983195c2fb86770c3612dca5fc80d109952f643a880b097d52ee20f8425006552960dd91f10a5d4bee00d92faa947157c9fd548180a2028a9ccce83213e117c8504f97a01e049a49dc86f23b60d22490c423091522769cc8070824f049c44e899112763e5c49053418d0e1a4a7cdd0a51ea7129c84f4f0b8db217ec8bd4d4d87321f2e37087ca824f049c44e891a92cb0e647cd495d8ce6528a4acc08f0116167c2ca491d85ee210245ac6df0de122766a684958dba1bc214fd43f0ba104ae8be9280824f3534a4d891d1ea65294a4088b512ba52ec0938f5912b1049e4a68965113a1be4044807f011a022c0c186fd111a1e048f593c90126125478c8f0b037206dc14f812b024e4d0444054bba19a25640c180890116024c78e54b98cfa1c52a52d019294a2572a55c41729331e0c81ec81d0a553d4e48e903d1a9a526436a86f901120234374887d0f7e218c93682c905863d4aa52c33f0df20224045823103ae048c1a587c72955526637c80890116259445a839329322534447881d046207740eb859f02465292a4cc3930112022c2d29498a07b247437c903d290225944a6888d219a47ac4ac81832502254aa40d481123952de2e48714a9031b5437c8f44a07b24746a6903d103a149c0d586f90112009c00c812d028214b435086e91dee520443e503d8df22214447916b12c93e667d48f99035e3bda6a6c35f1236353481e900f123b2474a5786d50df24f82a5ac12d29670d2ca58c7c7110e1ba2a57c67312613e3e0448019011a00a413d82e89e633cb479883651f1d52b6044808d05cd524630e91a590961f0a81ecd4d201e2482811c339069535361af891b1a9a3e5c49d501b8112022c2d2813b03bd40661c98089011652ba7dbc12303bd3e5e7cb916b10fa218c4c6c6f513193e5e33a898c9eb3166c7cb4f55a3b649b279ccfa3035e3bba6a6d49b0112023404594ad1a9a3ce44578f551e5a524486689050306024c78c4f55915e0f447db8183120a1674a4881711eb23d527eec90f0caa244a78fcf0b1e2e0d5478f4f8f8112022c7c78f309e8b19ec9f04d4da9363d146a64fb7818e00a491e808d01163f7480d902306aa239a7a2d4ad1e893d56044808d1f6e3d540d888ae9e8b0f440638029247a22bc4738f391e89405e8d2926c9e8b022404680931e8a3c3c1aa8f549a9b52b46a64f398542245278dc87d0f7e49b26a6cd4d0112023404583d51e72405c80c808901160b0415e8f1aa02f0f244578183207a52c47964f3987920f5445782bb003200a413a901703063ce481e94b186ca3cc281ed4911f4f43344824f97811e022c2de85949e5b02347cb8f2d035e06c47d34f2d9f2e02240468ef3035a3cb279cc089011a3ce40d7903c9a9b023c04587050d6e523c2cb88af120a0224045818319e234540d98d4ca95f168c11c81dca95b0224045823103ae048c93787c70df252ae33d86fca953125c2ba54a78a1614b2a52c52d0a162562866c08f01161674a4e50978f8a2074a0f4fed8542125c8668fed06aa425aa51c5f9054219b624b866ca94314b4a4fc34b20431f1c40f50199e320b148105017811202340458f15202e0afc80c549d8a36165aa4cc23103b9525e00c802904e9403e80794969fb7022404682e89f1f52641aa8f8f1fb606cc785549b818a009c0a854998112022c8048f9503663c5aa4bc391011200640468029236252569d882e886df19d4150836f0cd2524e42f87d2a01721d4425861a9f2f0224046808b1e32402c0d98f96a913217c33453b989964ee2a3fc2e927ff0064014827aa50f4ffc334500f8e06022404692869f731be44314f9b8df251fa798c08901163cc47cd4fab8daa524a7acc089011a0d947ac81b11f713cc6a448fab03623cc27cdcf9b201d524e1ac86e90e5e221aa48c027003205024b2c67512c9523e01380190d9a0502a46c0890116168c11981dc8e5b1cb4296492d925a21baa45d3fd0a553e6e7cd81b31e3d52260d681af1df1521e94d9227029152161829476a9072c742088b06a9031efc43182c9069d51fe33a82a1111a49641b4547d84be0984363547b8d8e09841c35479810a0bbc939547784a20a42a3ad2af072a48ea969c4cb07de11249698498a8e701841238716a8e3133c1f78637089151be0859242a8db021c2668840a8d70bf40fb87f4a8d3037c0748e0ea8cf03cc1699252a8cb) (ReplayFast.packedGroup 6 0x418e07282f11082490c399800300dd3fbe035865100ce440c7f7905d8aa223fa819c4592a2d3fd60358ff51f92118c7e94ff580ca38ca74ec06b1d3a440c2319110924b422c4924f85a26211ac8a84eab9bce3aa622f8465227939c603380651ce23b6c72485cd13e315444f84e2980d60194768492580d601948dd8ee28ca3116471486511d562494831846308be3fd47c28ea908b2118c22f8ff522521194382911500d2008ca98909120d2431401d80e300de1ccc91b869122be18dca884ff5a1f644ec2ec91369f0b249483184631c5219447558f851d533aa48884f859c521944755892520c6454c22f80cd019601a403391150bda462c82e90f91fea42c47c280e303ce0bc43cf912307920eec386837306e244fc81990cf09a618dc04194e9849648828c5ce290ca23aac492906322a644542f68465019a032c035806900ce554483490c5200643b407181e705e21e7c89683c9077616f43868371093a457c86b915709a653ba88ac5e102ca44528a9c45908be1c14894d5491bb9422e232846322b5418e71486511d562494831806b08b2440c8a58469231644c2831ce290ca23aac49294e900d601a403385d90bc23fe485c90631bce038c0f391510e0a422c87382f10f3e44a43868694a11701ac0119531211600ec0358069217201bc39992370d22454c31895108f2f0bdc3cb553185b621a2a74c06b229d249675586511c5201ac03289251da23a7403284591db6116c763918ba1f63aa60b285f29d3b019475849258ca23aaca98806700ca17840be86511c523aac49295309d1f0e340d0492580ca1764672956d1c3e3b8c2ec95710bc2019473880691d1e33940358ed1019618cc49291b1071a0e54a748e5b035e23449848360924b01942f08e7119ca033405e892523160cd4754492580d20194747806b1da2037404080671c92079c066802305e2249415f82b31d39249602d8925243955c60328ce50e0955b605e801728ea1c12ab5d26105113aa60328ea8a31701948c583d51d51555e92a9022aa93009400b86cd0d9610baa98c0651dc143ee01280170a7e10aa759c1650bd93aae3288e2900ca43ec75585dd02d63aca755ce290ca243eca98954902d6157c22d80651d561164ab355499c5243ec0329556924b10ec49249b3936610444ec5531a1f655ac71450fb8ca238a487d845f08d2101c03595310bba55b2a98c06b02d6552287dc6511c52116403590fb0bba05ac2af95672a6155be035846308da441aa98d53121ed52c6a58926eaadb05ac88250fb88b2157cab3816b21f5559e01280170855554e75a845d1d551946aa986511443288421e89f0aaa755b471495532ace01ac0b5954caadb38a4aa9956b80d601940b58eacaaa701ac0328ed12ace116406780bd00d644c42349552aacf559c71455698f7e408aab3c459019e02f42828025002e10ac29e806b2acb01947688fcba29611b48a84e2980d601947148e2f1f963f1caacc46d1f993f2e3288e2900d63f2c7e68fc90bba20f45148fd98cb228864858a209c53116406780bd1c52118c2328fd71faa3f642ee8504aa7b009400b8e358abe10aa718c58d2a150936127824d0e4d38a60328e2b1c6238a40b88e329c63019471a8067042205dca9e85dd1c6154f603284592a2e38c6a9e8e308ca3116406780bd00ca172c27886512ab2141471855638fee49448d587f50012052aaacc5cb2ab1558622e8ec4aabf17e4338861caabb180c312555988b2033c05e86510a0a5562aadc7ff1109556627880651db60194278955782d63abaaaad3c30e65553e40187989f770bf43cf46518ca23eec2788459019e02f4035954f02d6554e282914aaa9f11943288fbb09e2116406780bd02d614148ad465189e2116406780bd0ca211942828fd4aa971efc1a74651907a01ac7e6865112162442328c659122d193632886bb0c993eee2788459019e02f4aa585051f75552eaa5816709e2116406780bd2a9d55468818465222d552e03380652a9605f2aa7c5052221552e22c883d0ade14f4aa5554daa9a11ac22f9106aa9b43cc23290fcaa9701ac22c84f12a2e5526880845f21ed4dae09885270add404e05e936a9e473c8c80981b11e693c8e0d981ad1e45551e3658704aa8b20f42b7490b8dc2242aaa1c0cf004a127aa37c1ed28dd550643e8e518f7e0d22713ce0f1c5238240d78e269c1f550470781b11ca155060d981ad1c1954fe03580651d5a118475a553d80d6019471b84611c5d54ee8fc8530a753004c00293a8aa6f01ac03380651c9a1184722483d907a54dc2788906aa7308440ba5537a9b215b44795527871e549aa9ac509240154ce1c8832f07c522ee45d89a4aa63118c23490f2aa5f4a94399828510814eae1f393aaaa5b46941a4552ba5420c829a1c353268520f641e94d8aa530a34915814c917704b445d55278b3e065c0ed551ba8e6546c42055258762548e1c583deaa431724389551f8b3e1c12a8ed02124dd20f62b2856d0dba20f2a8dc39f06ad242e03580690d0e194241ec06b00d2241c47f88f311f214242e7883b107a205c41191c724021054488890b2a33180c32748258dae20949005517819e02f428254958e02525295ac7390fee118c95a8442874b07a41d2551585e2488238cc719051147f60f681ef23f9098e36086c504c5544e1c68382aa23)))) (q (q (ReplayFast.packedGroup 6 0x13ba720c4ef08e201ac22c8f851c823fea7bccf791fed3fee7fd846908d645327fdd12f08da44d27fbc06b0246116406780bd004a005c0b88fcb1f0a14149b7842b085a179c2a186c10c4a0b6c5314f7988b201acaa48ded0f4f11ac6eb44ef88e2194403584ef20a63de482787a7017a005c91d806b1ace116406782df0b46141448384f120c11e9e03580671fbe041c03490470072116402d8025002e3cd404080db0f4e3fdc3a180950576298c82092a5048e1cd438d8757081204c482d852708553fde0358f3501b600e495847a780d63cd406d80671fbe01a4823803903563c8c3d390591fb307cc7dd47a78042032c0d08363019a02f403583cf28ca412c94b806900d6411c12582f701b649fc95887a69ef31944035806709de3f7c0838069208e11c406580211f620bc439987a30ebe4e8c82c8f7903563f6479a8f2328ca06848258363285d3f66328847109de01ac7bc81ab00d2411c7d8873b0f760bc407280bd002e4b8c04d4f7980d6019c7ef810700d2411c7d887350eae00e422c81310a4e559c207905a8eb3149c09844ef89de13c4238846d08d23de432880e3007211640358025002e3f6408381e7043a1e243ac81310a4e10ac89a4fd980d6019c7fe44ef9ef213bc238865100ce01ac7fb810701c600e422c8025002e4534235912f00de10ac39a852726993df60f3810701c600e402d87330e6a1ce43af88410eae1e2c43b8131043a149c2e585af2a893de627784710ca2038c06580bd00d601a40338021002e06ac0d981ad1efa42dc7fb8f79206a079c04d81a105760d8c7ec924105a6422486892a5048e0bdc9614fd98042032c0d0836300ce01ac7fb8069216e43947ec8fb10f3e1ccc89387a328ca50b48684f7d8ca206ac238846d036601ac8098f7c9fb301ac01082f105fa0bdc86e9465218d3a5e328812300ce01940ba4e8f819602f40108017038a3a3c04d44ef89de079c033806b03d63fec3288065024640cc2ee817689df116406780bd0a0a3a5c2774f6b8bc655b2751c06b002e008c9d88d7a9d2f11c432880e300723956958878894c7005c9944a29819a02f49be833489df172c238865101c6033406580bd00d6008410e8221035606cc1de84ef1e460684514838d06e63dac1df83351eb928a606581ab004201ac32884ef1e46068c2cd81b300d6341438244ef8356404a238c06b00ca19440338ce31d5a391408384711da23f6473581e702961d8c3c484ef14523b3c2f18e5501ba298a72ac5e30b96019403580671c8a079c671821d0366298eab68e189453172c032806b00ce39140f3810702961d8c3c480bd002e03ac51444ef80ca01ac0338e450ca23ab42388fd91cd6079c083814b0ec61e2422c95171d9e03ac278821d035606cc70c806500d6019c72281e7020e052c3b387bb017a005c04d82bb09de3a8c74b44ef81d6019403580671c8a079c083814b0ec61e243b08a6300d23a240658021010a0bdc125924324fe13bc1b1821d034206b472a4ea3817a005c04d82bb00d201ac0328e8905a63a8c17880e906413fd605e801705ae026a7f7c08504961c6a7ecc06b00ca05c4768447180ca01ac2388ed09f8f4fec2154fc5807e06c40984fc3804a005c2d0842a88e311c47e1855f08b2009400b842b1c5d3f0e238806500d6338c328812308b2033c01280171f86178c2af842b2ada3b0470c849f1d9b12b47664fc39f86019403381769f87019403585e91da128a610e81ab036648ec70c447188b2033c05e850500ca01ac7568ed102e239ac76784710b9a241a238c06b00ca3b44328812308b2033c0658ed3107a13c42e4856f1452146c2ce86d30a8e101c7ec86e52ab611c27dec06b00ca39a4737845b1cd538be03580651c5e3b0476784671da938be71b8ecb08b63b7a716c45b1d1938a670e845b1c2d27c6750845b1d4d19464f8865100d6019471495531d5938a64f88e2900d60194716816b1c5d390e03380651c86116c7234e3788c255824d9c459136538b632889f11c5238dc032845d1c5938de032816b1c6d38b60b58e2c9c4b0d5443949f19c4a11ac4f88fbd1f8601ac7e64fbd8ca201acaa64e2593e21944714806b21e605ac7de49f188ca117c3288e2900d655340b58fc48ca338a43288459019e02f4012801713e210ac29e8e2508c611947ea855f0a0938960328459004a005c215853d00ce41747124fa980ce01940f581f51c710b7e06680bd26fa0b7c19a49f180d63ea44f88fc700d60194aac8e2e9f9306fc91d49f193e23f0e0b58e289f5338a47c8c4592a7a40ca759c0cb0042483c732c38f034527c622c8025002e27c42154e2b8f8e0d3a4f8c9f108b238a429e8e2b1f5239062f495169c57019c032953893e301947c889f11d5e119488949f18ca23e4475980651c5216a42318e2b02ce39942e685ef00ca019c4f88e408b6f1da441c85b69f2301ac880806500d655bc7564eb388b238a4719c025002e14e42154e299c5211640128021002e39c42d185a1085605047194e9d8da61ba2738d0331ce138ce03580651c663f2422f8fc29ce301ac49295649c5319442d48eb31d3a3fd47c88e290bd605947384f919f2201ac7e54f9180ce118c82e8ffe9d6719442d480671fde40cc8488eb31f214246328905d0ca23fbc81985a9212142c63729205069542460358eb31f91) (q (ReplayFast.packedGroup 6 0xfc7c88ed71d1a39bc26583ef03ce06cc06e842b0a4e157c2b281310f6a1d543af87170502220221bd43f0ba90b7e22c875905bd0dce2ee939c85bf11640b880651cde38741b98ea71c66552416f437388b2019476b84cb010e01a4746810705e226cc2a88edd2a7a38ccaa480cf0196172441e856f0a66165c747870485ab16340d140cdaa860332141c5e30e09033623885b701660b543a584370f2a05c4328810700d2019402d80cd06e6132c1f782831d0e39a47508eb705e2079c07492da8507041c034806500b6010c1418e5f1cc6399c17881f327460d54391876128d21c6c7f782471cc24a4472e42838086041c034806500b6079c1418e9f1d024e8c1aa82fd0ec21c8c38d8fef01ba091c7498e15252239e2141c1e70086041c22c80cf017a01a4032805b01d20a0c74283bf05e61d7494f8220850703a40f3810700b60bc43fa87230e3a0a0c3e5891086e70194761845d1db1033623885b701660b543a584370f2a05c43288107019a01a4032805b00460dcc7368e8b1d863a940f383e7008603a4178843b0eda1d0438d8fef048e3a6473e89f128460ac472b8363035a51124f8c2bb05ae4ecc70d48a186e247021b9c79508e216dc05982d5086e194405e801709962284a3a874b02e2041c22c80cf017a01a403285050bba157c1b98e871d423b2417885511cd226ce0f380e924850dce38180cb0042005c01189b313e23acc1b9859103421b041ca8a2984ea189a4f8c12300ca383c0eb840f117d22862db80b305aa116406780bd0a0a178c2af870500ca1b2c4d98ce08f1b1b34364856e8e971d2c22c80cf017a0194282855f1ed622942078ce08e9702040328e1708ba388a1bbc0830102021406680cb00ca008401184391c1a384c1bb82b1072a068221cc0bd002e51d216ac0b308e201943a582d50102020c7148e8f1cb2116c72942d58e9611c4059843900ca10dc4f882f10b6e1e540b88fbd01d2079c328810700b610ec3c68ec505aa0f9c0218fee85ab019402d8ec51d360f9c021871b048e39fc16a8a628e9711c4059843900ca10dc4f882f10b6e1e540b88fbd01d2079c328810700b61e3476283e700861d2c450875d0876086c7f7871b035606cc74d82471c523fd473f48a180ca008c04288a11d364c2c1ef474b88720bc407480cd00ca008c1df8ebb0e960214a8282b91d351d2e0328ec500860f9c0f38439020e016c21d87571fde3a6c514840f026110ee3b0843b0e951e3623880b30872019421b89f105e216dc3ca81711f7a03a40f38651020e02f400b845b09e21e341de83bf1d6e387c10e81ab036648ec714478d85e203a40f3806500b6008c11087890f1a1d743b187bb010a020c9d183231d2a394c75b82bb2845387e0f3810700ca016c3ae808501063a54a128e529453019401081ab035a519472c47b5820e21043aa936a8ebb1e243c28763108210ee21d814a886f02cc2db879508e210dc717443980d201947168e86886f116406780bd0872116406780bd086e15ac282443780ca10dc9be8360886f33ac22e8ce0816702cc2db8f91086d1d6606780bd004a005c7fb4437886e11c4232845f0b6e1e540b8905e8873178c2824437816611c4232845f0ca216dc22c80cf017a14140718107004a005c2e585dd0abe10dc21581e7020e1d643b18789043a06cc7b944378b96079c07180bd002e10e421b87599c82450221cd5490eb910de3b187890f6a0872059c47108ca118c32885b70f2a05c40348e97086e02cc861875908ca118c22f8039020e116489c8439211d1d6602d875908b2117c2318e1f08ca43ac16e8a288eb3079c07181071f620bc439987370ebe48dc43b843d08764f12059c46308ca02cc7c4846508c601a4861826501c600e422c875900dd02ce071846508c600e4083806900b63b8486180b3211d3b86071846300d23d3c79f92a50e661d7c91b8e4110ee4e8c7c3843d1eda54443868f8a8eb306cc04081e701c6016c39987391efa1d7c3c582f105fa22049a1821a81670204059443788c6119483340b3848e02cc9528437286110e612387588167091c04080db254a1ccc3af923728e6052c21c80b305113a5e2db84591c6611c422f846308ca44e2738c8f9025a22aa70fd5491bb5249629286c68b6f11c449286510246019c03281770ca239c42f085cb08e2387c08385b708e211948ae45b783ea13442a885b71c81396e1e183990e25387e328812300ce01940bb8471124a11c43288459019e02f42828107019602f40328021002e172c2f08ee103ea13442a88e410ed208cc41c88c30b6a15c40d18e5b036248ec70f47959d2e01947e3953f1d5d1d7606780bd002e1414a3a8fc30e091d6605e8025002e10b492987590c1e0aec3ae879504dd3fde71a85049d2f11c4232846308b2033c05e806b2aa2444c95b8e969f8f3a5c22c80cf017a4adc032865102463de6033817a9c8307d4277c551029511c67bc847100d639042778459019e02f4883846d256e44027bcc65100ce3904032812302f5390627784710ca201ac7bc8ff721ce3fdc72084ef0ca23f1c2384759817a009400b923b085606ac3ac4fc79ff2048c22c806b1f963f1c07280cf017a01ac034805b217245141788fb10e6650f4809914e9f8f009400b8fc70939404e0fa946c9ff301ac0338ff89fff0b1404a4ff782e2) (ReplayFast.packedGroup 6 0x417489a8c96a0bb1bd489a8673155241745fa536f8cee11c29b6c6c90dba3fbc99a870f06f21614a734fc59f8a14ba89ac67322694dae9fe8530a6875284374887d0f7e3f149a1508f999a32c48478aaaa6b3105c8e3535587f64d3626f849ea687205c296852b025a4cf420b8aaaa67b1bd4994c67310c542262cf81972111397e72f8712a2f70ce4288917aa63306042bc531786c205d297ac6f50bf219c48d3861ca5c70ce4aa052db8dea17e433894e2a58747c4a0f52bb8cb22d0a897d12f0dd14ade366858ea29f2acc6278217229d47262e891c90dc94ad604785410a860fd497a52b1a8263aea94fc3f50aca1502829c39b20a5264e0598992a5331b4c9f0515d8dea21bc52091db103217d48ae49fb905227ea94bc0fb00f94a5634f93e0a5231424433528f86320f1a945d28b0dd14a0e33893cca4f31abc1a4521f8446035a902c0ff03b947de40e884ca37f138c18791be9d17223452091eb1d1547b625291cf880647061fa862284c309841298624a37f0ae401884a4a3770ce498f9022a35b101c311518b8406045c0d1515f8dd23f1e43e87bf102e3f1a845c39921161ba28aec6ad069a14bc8a9c265080e189a8a7c39917fe45163959022a27f04b4557513b8c0644ea7fbcff70a5944ee36f8648a26b17ec520512faa9621f2888c12d222141666238c3b1502142482c4e1f8dba4e3270dce1b1c3d449e2859127279144a67fb852ea24f47b42955123a1ca4e3288ac05704f5444610b902328420f1a87dc6c706f21c4a87cc7130d7e544a879c3c724f21b92847c509211d43ae00f827aa1cf1c4c872c6b30e0943762718696944714245114e3f9c7e05f2868c32d05d5433e19c8f0aa18f4c5c1e250c3a7d247dc93650b984a6189a85bc12d283d424620a91c6850304b410b8281283d423e0968a22a11749e43e050898b261adc2c74a238da6288a3f3cc93152a30cc64f8c830f821b4c9e887e6a0bb04b48095059825a14b440f87eb0f8e1f048118bb8a0a750248b5504b84e6189a820d1db069540d6433885ca06707ec06b501390de40168ed902294831bd4520500190fa1b927ffc179090605d27fcc12d0a623fde810834e934b02cc4d241b5842e06d27fac30f0d293fce12c830b05713fbe36e87129fc304440a04fcb83f6090a7dec6f50ce23ef27e3c52d1f8b1abc1a54fc38df24fca7dec5f914813ec693b86ea9cc3085c7304fa986c237127c8c217086d1d1e17987469f1703749aa4f8983de4a3a238c65508e110e607484389f0f039c95a4f85810254227bec41129813dce030946a9edb039ca244f6b83ea46b27a7c1f3243d3cfe17e92828c83139c320472581ce1c92725c6c31c9538ce3388e329c5313ac7144f1382123f12770c0611fdd38de2328e369d533aa47c24edd83e2541a76cc67129993b5e18394609d93042c94a4ec5807e4eca151c2f9054522660758898912f03a444b489589962252448c2fb1121222e031888a911300dc4444e558b3a3952761c20705a93aee33894529d6703d4a3a4ea784024db2752c0f1272d220602f88809d430e2c8df47ab840e1eaa450c30d11413a7e33d94ae931b1be44c64e9b808a53c274cc207274d3a5e026933c9cff39fc74792529d2b495c24f851b07ea151a4efd257093e00c420089df056d3a3e00e801f0566035424f4e8d8c6e0c8a745c6ab0af53a1e0cb8e858b261b141c34e81810602149f44e7f8182030c1598031093d39b6274830f01ad399e27293bc9cc704ec2a34e618dfa1e040db4e5f8d7e0e0272ec26d059939662ad85ea9caf08e4a644e55832e298a729c2512479393e18282949c9b00b400d827a9c970e0c1c4838d23a9392612882929c8f03941914e43a44e01c271fd35902fd38f607a80a08e330af494c4323a7521c6204fc81105ea1fd427a8215013e0c8a71cc24b29f538d602981409c67105ca294e2f8b42150a716c10101fa17c2714c4631ff5386e70d91ba9c470e1c16891c29c3f386c7714e1d98ae04b45444e1ba1163f2a70bcf731d961ed601b87b48f57047c3d54e0f848e0bf41434e0d81de4c62705c25304f1298e28d859294431b1c1fc860b006527c612c91ce8f6b036c95d4795949209b452c44338b4610ca3aec23107260f721d3c6f9074d1d66041810b03da48c2328c6770c3511c636885f729ba1b9221dc33922f50dde31b950e81670ddc059847100ce10ec23290028877019c0328e4886ef0ddc0338065016611c422c80cf017a10ec32885051c8d194605995368877019c23184652066400221cc1b31ffd0dde05984710ca2116421d837708be10e414180672a9234fa21cc4650bba17a403384390eb207ac802475980ce3f8221cc4650bd2019c21c8fe08e970bc490d45b78e6601ba21cc45f08b210e405e8067002e51d4a9e8f128873038c01c85cb0366395410e43778876019c03280b319aa0a0c21c83771c16019c03280b3087617a42ee8e4b1f5238e42e58651007e03740d98e4d0b6e0aec9aa45b780ca02cc03380691c7a11c431984d114c638ec12380cd244238fc17f86911c9d10ee22c8471016654f40338e4308be118c7f942df8a1614aa140c81710761752066c2472a2902ce2db80cd08b2009400b8e350ca211c43ca85b701660334aa1828109e22882140c171020e1164034806500b6009400b82df0102))) (q (ReplayFast.packedGroup 6 0x202286ed0dd24ad50b613692f4a8431acc35a8648a8070cdc1c353b38aa23c12971c6dd1fde387c387849f29ca10042c9837b0d8d4a3614c9282a4d713f49d2514fa93e14c2891c01d051d439e0ce83b90b261af43894c2f8cf209b42fb86d124d52fb619c86d90e4d2ede8d2834e96cf4a3434d4a9397e64fcc5d04a9184da29be971916a94c30d3c1a586af0d4614bc4efc6170dc91f9e10883c6878b0f1424894d521ce277c53a87e716ce298454a8a9314de2a44339826d0bf64f143e1884b10be187433386550cfa2a5c5dac6dd0e1d2d9e1e290e714ea1f9c2488b67170a2f546188c9904da024c9e287c30f62202ca014b67a1ce12443398bb7185e2d9c5da826d01260ce45f687c306912ede3398491176e453c8914bed8bf2202c42f8bed0975453e37a92db10de19f48ed870f0dba2f5c9f98b86a24719cc37a94d50922325ca108c9aa1f319f4a714bb78ce61bd4a6a8bb725b619f438a839923060c6434a4bb78ce61bd464b8bb717a1324636c86550dcd29d625c91c08fcf0f144ef94d50fce32445328aaf14ea30c4555841704da17dc19c908faa5a187a648c49113be5354648867329aa43e437a8aa928422ab2648c673229e1bd45548a71176f1b649f049df8b3e0e3c743912313bd1f9e87383c5176e1f9a5fcc4bd297e187a3f3cc31025a12443f38417211e408c5ae809327651f9e61881ab17462fdc04990230fce1f1c24f86fd005e007c051814119dd2ede1e290e709224a545db4bed9922199a5dbc6730dea1bf444787810f8e203487c812d285a024c0dd84bd081e2fb48118bb697db085c8118bf917862fb436e856723c950b68118b5aa1cf0e2c87354218bf621d436e885f0e1e504e33e8666a8070b3c62684baa7fb0c6434c53f384da4f1619c83489d0f167c1c78e86a76709b420b908f097a0d3440586a910e94ca620094fea3831f9c24f44b98062007c25c47e781aa030c3f3515d812612f28a7c67321f31bd444792db101a19f420b91f3096d42260808334a0bb13f43495059871e065c2c986b70e093fd6a0186fc989b0c6482e4c318cee19ec5d14ab1847e17b253fc6bd0b2528a615983031fe91f9e19a90dc8973100c1fa8a28878b0e340479089097245741e293350b0e0e1c36183430fce387c24f80251152035c87c82e68fcf02fc069849f003e0fd491d82e90e5f188c13d43c58e5e0e3484484b922ba535472f90e707320ee49e287e70dea29fc54b8c35192a19cc1e286fc94ff1bd45588a7f26522a4a558c6f5265230c253fc6f5071a19cc37e91830f8e0f1418c8bcf05c629ae19c93b28b0b085c94e43c58f8e1fac1c68217078a0f1c19b83190b0a0d22427c84d109e1f1c40e905906991cbe1c690890972457472f90e707320ee49e2872f14d604b45598a8114ea45ac19c887d110e1efc3f583490782099453ec31905c529ae8af914f19951cbe1c684b92112457472f83b9278a439ca6a86f5189a1cbc5418a7f14d617ec36883390dd221f4438850914f91cbe1c684b92112457472f83b9278a31341cc94d509221cbc365858f0b0e0e1c35f86c3271a23568e0849e8e5f1bd433986fd10ea218c3f587c70e5e212c43e93f3155a2ac453b85f9082e4b6c32886d9067223529f9c3c106320b8c1329166a78b023c2cd9123093e009406b88a90a060b9c9e085ee989b12e437a838d21ce124462686cb0b1e161c1c383370d7e1b0c9c6849f07ea189c132812d069a4e9e3e3939d8ce61bf29b6c67327c14ca633990138da24f82626c6f5025a4a543398c4d20262fca94ac12d22bd4a2e32a94d2a2bf52848af515d81820354194849f05ce007c91d50fb85c60b9c027923b21f303d434d43c58f021fac10b838d236e0e040c0839927ae0f14048831905cd4166357852e989b19cc37a838d20b2313462550598ce61bd41c682170dfa04b43f58781036a06ec0c08091070a0b9c1cc9058989b223c43a8417101a212c25e8c4d1d75416618c83c4992319f48f94c4d84ca0244174458584ca0b8a25cc29921120e342488c4d0d964e74a6a936d21ce163c2c2858721f20e6425c87e7192243ec82c9135152543ee89a8c30a0b341643e04c91a26a324282cc6f526521f9246ac63106ad12e687c915d09722acc665812d229d12e68ae90f906f20e64a6a82ad071a124482c88d5155e2a0453a86d106721ba47d5887d110e050c3df8807102e1fac1a583c102460c6409093c50971416687c839922ba43ec18c9059025a4a2c1e08bf12ad21f928aed4d50532124494a915d274d4fa61e1867d07321c5294ac29909221bd4339929514814576339915ca1f71b2c15682ab071a437424f8025005e100c9e290fb0d7e544c2b7836107721c24a2881510d2e03fc07d817ca7a3127c26b93cd89c61a4a945c12d29424a2a9e2c08f2976188c314840304e600ca25ccaa5151a103c27884b90a56024435782eb276709941a453a9a1ba127a9d3d135156145760968a410d5645729cec59b0b1d4a2e10b928aa1bb135c86e53978dd221f44238817298a14aa873c3b121ce1c4c2c393438d7e3a8289fc4d7093d4176275869a989b0a64844838d09224db482e8fbd16423ef420b8677189a2acc5ff812d2046423e3e287c7103a1bf4353852e989b5354847447188e23132847cfbd268611c489f505da9aa41748478c98a0bb) (q (ReplayFast.packedGroup 6 0x20ca4e0d5490dfa1f1c447882f103a06ac28583630a5a50bc094812f081e102c5e489c313822dec63f918122e216b40c2876f2b5b1c7413393c4ab2b09943134419883254f4aca887d22d655bc5df888f081e207429589458d424f8220cc6f71992142c37b83632b2a50bc44786fd289a21f420c840f0816207441787c7128a25045e38b510a5a45c48c081290b5a06143b79167265b099c38e51538dea5132664d5b10daa454a4c4c6d513112eeeacc8bbb2b1a32e46658cc91e2746042d494d497775684acc95ac93cb5514ad995a92b26223c4068bbb17ae323462e8c9f13ca2e1c4f3833909e2125ca6884bb08261024745c6fd0f8e47d41a4826705823a2c084932d1e252eeead49593177651345e65209880e18a25ddc86310fa223c406944d17aa2eec5a9849709e24824a688bd3080e530aad9d5a92b263254a268bceab6319ec3398b5ca2a7142c19c86e910fa1efc40b887106920b7c2fa91529313262416f55af830a1d9439055ad911e2074a268bc124962f92ad5d1cb0dd156a633d86731709470eac791c30c4d569e2858576ab4b563465c917119954bfe0ed92ff03bd568e00e80310855565640b88630dee1a9c37a95950a55568637b86f5196d567e34585c8ab2f564c6438c932b2e125c745559dab1e470c312559ba7ee1f1c1a486a90d464f82a9ec6732a795666339867b173d565e3398c92ab2b103c63755938dee1bd464550cf8daa1b445e94cc9aaee2fcc664958d219e332aac8c3390daa0d5aac7c6c30c0e4f5aac6ccb90a163252ac5c509291556261a18380aa5b1b741d8955b23de13a42e480c52a59561e92b958589c2138c5da558387060e140468342ab03022c0468384aaff13a48cb557d8d5e0ce4aba434386860d14019557b845e07840778176a70f0bf49c3556d870a0e0c04686bf2ad94d0e9a1955aaaf30ec41ee55778dee1bd4660557597d62f8c5ff95738b564602ab8c6f70dea310aab7c6f70dea2fa29fbc88727ed54b6103952caadb0ec48ef83852acf0c3c38855658da61b545ed556181aa1722aadc3b10e25556637a8be52aa722348f59170aaa30fd424f554d8d960d0c30386c69897169462549fb8b5627ec8b0554b8dea4a62aa4c6730cf62e9aaa2c5a52a830e3caa3553f846a0f7aa9ec67b173154e635e853323c954de0c09170aa63193c32584e7235d54b6068820d23bd545e09194b29f6f095c13a4c4b8aca312a166c86f10ea476c3d8834d059a02447db542f8dee50baa83d507037554560968bf897f71b4436a8bfaaa23100c311550f84ca180c3134a218dc2288267bc09319ed54261fa84a2a79b1554411882a97f32fe434e86a9296539468ba887d0d5a3942971c6a32a594ad6026809aa11730c465b8b9f19862fc437b94ee836b06d49e64c4b827615220dac3c50b3a06d428d92b50b2530be1af9192836b0f14366859d25c606d253ac12308e315949fd41b5878a167436694d7078a39545b5859d0d9a29d42c794d50b3a146c2c98181186206d46668ab3189e332c5d38ccf17fe09b462585f7067233143bd41b5a9aa54240da8aab14ca30bc55741b5986253542ce851b0b2606040da81231d2a151c271938d080e1c54367908b08e154266618b9f185e331a0dad507036a06e40498b6caa0f1dec3c091db0dfa1aa41a5447198922db433c8470aa0b19e4a774b6b96d64f3294fc5110ae939861368e6096d70f1428d859d16d64a7c9e854ff84da2b0a5b5cb6b279953ee1c78704a9e32e6c9f98beaa9df09b47fa54e781e61a5aa71c26d15954fa62d28e62a7af0e1c1c1830d05654ade1368ac0a1e7085c8795041a4ea1ba2730c86f198b476c424834d29ce187a5b5c3c50b3a2dac36694d696df048c8114b6b878a16745b78b6a94eb163c53a4c4b81264f5a5fcd3e110de1a8c8204b6fa56e29d25b5cc4b0ce20f1472a94e30a3616745b586f516de299c136886f10923aec20384110a82158c5474b6f878a146c2ce8c4b0bf219c4a718b6b092233145b7809304da2fe420384110a82158c6144cc5878a146c2ce8593256a312c2fc867129c62dac2488cc5174209b40498bf9080e10442a0856318ed331633886f5042e218c96d87e527d1312e1e28e5529c6146c2ce859316d61bd45d2867518962ab40c092b5198a024c7304b6b878a3954a718b6b0ce61bd4437887f23b619cc37a93e122ce1b44a6a872896d7538c24883c50dea146c2ce8593030219cc95a94f116d64b6c33e870f0d9e4f825b5cb6b111e024c3bf880d29dd53c633983c50a3616742c981810dea1244437888f10c6476c43f877f101a1f94a7892db0cfa53ec8b3916b04da2d62a7dc217036a0f1c09183191d2a135c34c54f18a3616742c98181092253eca788b9ca9f7146c2ce859303021f040da839902463a54a05c4e30e294ad6a05849f0062009400f855f2569502e26b940aa9e3024ca77c4bd0372539e20381230a8d538e1e294dd8b3a4adaa69c5630a85533602b80530a8d532e8ed93c4a17342e41594b7d8a222df21e2c3c5279b12849e69256a983458464254bf8a223212a57c33929553b6620a8ed9293f40f442654758a1651ae2848ca4957309b455c5469882e449aa30d1a7299542e630390b8a2cb1f1c8b254538cee512620b948aa87f19d4447543d83020a641c3542f8a16522a404c33910e2) (ReplayFast.packedGroup 6 0x1054425826d1d752d665c98b591716142c5e7cbb310dd2e066438c81179e2e042888bc38db60ce498f4b8197024fcc5e74a098a362822166c26d06720b325d9c33910cf1b6c4334b9786721b6c9484b958302076a3ffc7ff10992dce2d28c4b2a7228225b2c4070c3d289e13682cc941304ec2b2854293af17e433449c1a8f64f5a4dac6f528c126c637b86f5173124ee37b86f5197515e618791ee8a3321d42fc94888a1b4a044178e84897747bc2748fee887713842e44413a6521292204c82d0ccd077e0359310802b0e3c5138014825309b449d4015881604a45a28129002a3a3c20586f5161e4c6427881df09264c644e08c8883bf1bd4278888f101a223424b8579096e12ec04184070826102462586f51706275c5e883391d1504a600a8e8f08164c64364838f025214340ef843b0d4a1aa4208851912830e3c9084519973209b4847443b911e21bc40691db09e2104425b84910a322e6421d8b8483bf1bdc446886f23d6476c2788411297a024428c8b850b4a04ec5c781df03024a0228cc26d278a124c5ea450d871e0ffc62d44378b2e04ec74a4129802a3a3c20593190dea04a421b84f1082221bc4248ebb04da27042498b7e887716940cb949c886f102c747801502521bd498c838f10de476c9088bbf27e62dca094c6f5263210dc094435d8b524fc47f7412982521bd498c838f03560d8c44691eb0f9221649f18497251a15e47de92db22c20cdc0c082990cfa0bec1c28bb5073216a48c086a10a323b241ae88631076173c14f80eb09da0854919435d80c20d744a04129a63210ec09444938aca536221dc6f5263210de447880d09e21044135c497096d04a62fc86f5071e30845b28bb30b4a09b419c886f251a1b1466240159d1e102c98c838f172e005463d840f285e484465d4015972e309498c81ab06c61bd421d8b0f092621bc8ed888f103a2034431883b141a2f9c5ca8a0906724f14278840f069609ac13384370b9e522ca6891c70252085426685b90a1a20e400a449389e2270221dc50b09261bd44da89b11786125c19c9181111a47d42d4885908762ed434f9412984b4c64624943d184a1bd44e08c3e972f4c641c7932d172e484459b4b97a65a1bd4a1f84f110c621bc4e0883b1092500c2e78e330cae16a413694d5172d50fe37a886f109238cc20b948b0a1209b45b85211832e167c9084c25984a124c624543d89e23092946c4970dee22347de943d0af1449e24b841705be449c40d818110be4a341c354038dea105ca3053f9882e562a963c3390a224b1a996c417285d4c663398c3093a7274c94052ff87fa115a2bcd1eb10b215e28d3c6f5234e38ca908d4d913aa12528e1c3130ee5459e311805704e93a3e2b694d89d0b1bd4a1f4cc98da64f5264ac0d30a092fee33e85a917692f2e06a830f296d2eee2709256943747ac2bb49d39056206416f48338ada30ba205c833143619cc50d86f508165514a6c89d30ada1bf43e38b191776522c2848b249777101c207862914d62efa4e9c38f0dea274c0c0888d10b2223c4178579892e45c42bc86ab0b52199c33e8bb49437102caa28a1b29b22eec2b695a92a7a19ec5bc840f09e20b7c40b883b0b9e16ac5964bbb966e286c1c786f7111e274c417818125022cb2520c6250c46015c908842a947f00b40188524944f270c0cb952c94375664aa2838f1066568437e888f13a61f1c40681811436289c19c834904ca18a42038a3f285e2cc251fd5991702321cacb8497058212f2513cbcf2ab2142c5f24a1bab421bf43e38c9317e232dc9e2942f13cb099490449d582e24fe218ec31d063602e24e9d58f2b3a189419b82651275102e419840a93870ec4ab649c190c620ec0cb859f071e10dc2e782110b5207747428e7f0b2920ce2cf95408fdf138424f47e78dd252cc44381230fd61f9c0ed4601881e471a2d6c1970b3e0e3c5fc93f702461fac97f81db003a08449eb83c30d8a0e642cb8e8f0709106634584f90d25102e20c8b390fde142cabb9549111e20bc40e942f0a5a04a40978b4d1066102c24b91611721102eabb9549111e20bc28584070c0221bc8ed81ab06c6270478591710816460404185ad030a1dbca618a3f2b59270628595748c030cdca9b86009067101c28595492a8a55dc43791db111e20bc0d583631456289c5d095a5081646040c081f10c02061419b8349265a1dba3f7d5452aee5524447882f192a327c24b94c088331064a9e8b370dea51349f086d317b1106e12994568833106420d86f7071e1fbc447886f285e20bc8ed887f080e20cc0c0958f0c020cdcaca83489067142c8b886e922ce543c5fd47ef8dee3322300c38f238517fe2fd91350e4e0a64a01441baa8a56a420d85ff1641143e35f871088771bdc43791db278a010419c888f105e10ec300850e8bff125c37b888f105e4584a268bca8a2f16a498c441baa8a56a437b84590356183c1b189d513a62e046498497111e21bc406882f23b62f3c19c86d506960d2413582670a1e1aac28b851914821c5c16087ef083612f2287c6f72302219c8b881f10bfe0424ad744938a16125c20784f10a5612dc405881a883306acaa289e517761064aa4957710c6223c37e883b101a20743e389c118e22fac6608a1b143a2e6c20784f1291614c48e384370b9e12dc286850f025e07ac24985b92b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x32241c7882d2b26145a416cb7f04da29bc5e645ff871e2d4c24b916b10fa20a442d928305320e1c41695368a2f5134742886f10ea20bc43f885f092e4a2c9418bd30532535428b8386859b17fc5e182cc941315a493842cd866e1b1400a8b9d2aee0b345048ba719822ffc20b8ba2941317e45ad850b14122e445b48b5e941309b420b8a0896b732942848b5a859b55dc6428b87193e2f5c646851105992f0e00a856b0d7e47925b4c41716d12e8e9f9902105bd2e762de8a129413282416f4b9b88da336a50dca1b11190b362fc82cc971f0e3c1dc818f07052e2e1db868d0e212d6e5f58bc329e12d3e2e087148bff4c642058b4f0dba2d6c356840b0dba55dc37086cf071e2e3c8938c9d092e2e5c44681810bfd2d6e36e8b5a969f2d3c5c586ad0dee4c641c78b8f0bf221bc89386ad0dee32145d98bd6971f512464f4b8b96ae00525bec5a913752d3e98c840b169e2d6eabb8c8d27f232925abc56b29b12d3e8f2856b002926ee2d189bb0e1d20b62858b7c8d5b142ca5f450d876e559c1c0440b802a168c2de9058825720b48b84015881604ac3568cb10816005409586ad199a1b4c163850d127630c49f0450d8816005409586ad199a14345a746ad8ce6102c09586ad0dea2d5ca268b5a96af1ab4205812b1d151ab60958bf0886f2fa45488b98825704ac35682c7086e143419b840b0fcf30c49fb87c7069209b44d88b8e8a1b169419b86c5032e284c2cb84e1173a048ca5986d30daa2f8221bc6ad002a2e9c09585ad058e169436284372aee1432356c2c70b4a10dc3f385f90ce21bd409583370d8a1ab47308b56886f04ac16386c5032e284c2e2859f086d1f9e00a85f90ce21bd409587e716be2e4436d8b8b22f62e6a5c5c2c70b4a0cdc3628e55032e165c2e28b8b17391f9e09586c5058e0cdc13687e6973b169474a47e78b4a0d243e1884b1d76101c731412b82561f9c1638b4f0816422a5cbc6f52aa52e2e09191f495274b8c30e47e782562b0c3f382c7169e2a4c13687e70bf219c4095956522ea2a4432a8bdb17de14447894b898b524602549c12b15222f923f3c12b002a0b1c5a78cb90bf21bd465685111525184636a861082572e243f3812b08162e2a5c7d44d16b92e3633c850c97171bdc5e78b8f18624a623c7c8130f1d2e263f3812b0ce22d5c5b2c67117712d5e37b8b96944f1b4c750818127a927065bf8b571712142440447e7858e04ac5a7953d0d5b1f9c5e789b127c11436136886f1092476c1a7834902461ab45b28546859b09b419c8b8a8257270400a812b03020b32095c6f70ae216b4095850d04da2e442888c3c825716b435585f9025632d2286c6f70ae216b443794cb0a190b3600a89c10dee0b1c2d285ad071e0e1c14c82cd0bf2289c1368b5f258e2e42166c5ad174e0b345ff4a278dee15c416385a5002a16b443791db144e4f145af4a27871e55f451349c1802a27040cb8b3893830b1c00a89c116712d3e0cb89c1871e0e0c366851b1caa1c2c4e047e78da61b545ec45ad8cf219c45d342c798962d3c163840b173a330c33a86f52532329a163cc4b169e102c1c782c7138606040cb893b263251345f38cc917b90b1e6258b4f08160b1c5d186f5171a4c6494c42c79896102c5a78c39058e24ec2d68bf7263251322d6c93b19890b1e1c781970b3e3a2c6588bf70da645ac19c887d0fce1efc9e282c70b593a2e37a8cc58cea321ea26929917b930e662486f50cea4a6461c4c4b969e2fc62058015168d2f7e4d88b9916ae19c4a264bcf8cf22ee6136959a93bf1a1ca6a869526be1a4a308c3390e4e5264308887b13be0d225aac65516792d3e625838f169e270c0cb8b552b422f3cab28bb919562f6c65086710bf20ce49344bb9969e2d541c789c3032e312c5e795a10a122f7c5dc8bf097bf568440485f9173e19e4a264bcfab4200542058ccb195a56345f993190bf22f3a5aacb4f071e270c0cb83b11896321c6628b55171e2f8465186790dee51325aac6f50ce217e4745850b10122d54a1686550f962f7a404c6d510113a2ea268bd8998b0e3c4e1819703021b4c9ea8cc50cf219c45cc4cc5aa962e645f4826d06720d243e393f6990f312c5a7838f1386065c0c08015081655dc98c8c87172253bc5f14c878a1204aeabb8c3d0bf204ac6604c3d90de223c5d9882f25022faa549cbf317862a4a5dcc67125312da636d9498969f102c98c8b4f16d216b4acd826d13622e5ea26929916a92da6625801516d22ffc5d38cb5067209b428483490f8a105c81e4b69802a312c37a85f910de21245b4826d17222e5c5af4b699c66312a5a7c40b2632312c61e8bb916d22db45a786d30a121bd42fc94ae977309b420b91a717721b549cb915e987b312c00a8c3d189e142437a86712891312e00a8c4b190e322633c86711709321eacd826d170a454c5a94c4b970e327c33c86f504da3fd45eb450d97fe2d7c5f1850d17d530fe810852e984b286c3de4b598db60ce43c14a09a3ee3aea25bd3ef096d20d69658844802b20d400a840b167520d600a8b59173e09b441a95a10cf221bc8ed93c517e120d600a8b590b3e28245cf826d17e24f143e2881d19564d6464945b5817220d42da4b93866a1a525acc49316b12e2e36d931f27892e067f784bb0b912d6600a86f50bf225045c0867116b21b748fd943f10ea) (ReplayFast.packedGroup 6 0x1efc3e78817107e227c2e7828509da253c1f888c2850b174445f8213050913b600b80bd2476471c25984a71f010a162e785d101d6005c05e923b00d2019431a88bf1292408c0d984ed14de3d44a608e20825f241caa2828511fe1b3c37086e910fa205c3df854d0b5616a435d812f12be284444f89872a821be493689dd101209948e38615080e189c517489f8dc2257c35e879b1426167446889dd07e304b4811412f8d9e1ba443e87bf0a9a15442d581f50b521aec097889f07e255044a4897506721be4936887104ca17dc31289d887e302cc3df86cf0d7a0fc44d589cd0df20cec937856310e2048c2fb85450846282a44fc0b30d7a032c01093432a96068c4d589cd0b4a04eca69479b8d7a54f231ac8a7114a3a042ce94d7113d04be40b941f025a04bc35989551f6a22c2097c52701661f3c35e86350246149c1de806700ca39c448182310b3e284c0bb859311d204bc0c08355075118d6091806700ca05d41188e708ab302cc4d485630ab22dbc2a24559816626a4203842326de27da1f8c9790b5625f21d4c33b06d50e9e33b9298850b23fc37085a9120e551436785b10b5616bc142895f14220ce474e8fab10fa21ec3df87c906b60e9c284954113b90e9e1de83a705fa20840598559049a1c9c1f884450ff2488c14443a785fa1be41a483a9048e55ac3ed4285920e16ac2d895450b520ef4367806700ca554c374887b0f9220842ac843d074e0ce41ad8fab0c6a0a1440486f919ae52cc1d480390fb61cdc03a43a78d9e1ba443d88210ab221f440b87bf077a255485b879b0d9e019c31b8635074e1c9c3848d4a8f3701a40338d351fd21c9a1d3c0670c6a1c9c69e8349074e1e6c70750b78d661af419d89370716284c45887050b3a42dc4a45553920e16ac2d485091206552e47c95418d7a55027dac3932a3d04be035806500d23a240b581711f6a411c096812f24bf038c10d925f00e13fa63168fe8a273117c89c55458dba245aaa0c59d2a7b550c2c855398ac6429aa9bc5a523a554be2118622aa5b01ac034950fa14253ee2a890a8a9e31be419d8726a86350c4038472d8e5a1b92a76c32f0d29534614c89d6a997108ca614beb8c8a2faa21cc03f087110de338843693af19c44eb4ec581ba3b125bfc59f16fd505e2ce9416813f1edc04f54c180c254ba785c6f51e1516ce02f85b28e47017c39151fd83ca47f2924c05f2ac50dde31b924906ed43860f38ed09f0f11a401e807090ef3e1c23191ab10ee004400190e0865b01243f14327865a0c9c06b54038b36500aa5fc3b107be0cb44e154bd8c1246baa57c6dd0e1e0c547f7468f8dc21a3c388549d80aa10aaa44c0ff24cd1436388830f0a1a0e1408e81a2a8f70904a16546f8abe38baa04d4090dc9267e345899ea8d71a3438a54618b824e32a1fc3db287b0c24a2e542d876a0ecc06b541384820f7a558c55f1561500e2de85eea7ef0e2cabc53f1842e1742868c09721a13aa6045808f0b2d39567548ec71caa3b8a9f7c6890d314f5635e86bf02414efe07792528e8f1814210862281bf037c3a34bd997b218a29d6c76d0e694e9e0eb942702e94e5e32186c6a6c30e4c11c93aca65b142c297472b87361caa988c60704e21892130c26105714b8e0ff81d6a597515415c80c101aa0c3c2828698a58f181c312529185d20bac19482b8a51b04ec119855f0bda075c3d58542a5070a847e142cb85420b2a934c07d02ed48ce10381d6a45b0af41e0521f884214742a352118cf6218a8bdc08b011a0e1a8bad07d0d2d3c4e0478f12a2cf08341c151278176031c19a4b7f832a2dfa876c4b9093d41f606a907c992b02fc64a508f80ae188a845c0d1245941f60618334a0db12e425242b784a60ada834c6c304aa459a831c205241d40f615090c29f7b00b49df4f1387ea00ca768c10702953b2619782ea9d5b0cbc17183df1d2b0c3415c4e859d0a09d2395c72b0691101636286c308093a2e18882909d0b181c3114e63a0d23b8c876900310e64312730c55128dd395622e8ed09983167c2918195198233163f785969983167c5d18593093e06548d446ad8d5a51ac6464cb98322164a25fc4f1097d32b60ea81d102fd329e19d83490dea4e9a652c03900e10b3e33d82ce856b0aec15a411b82361b1a625c46108da3ab261ec55f0be530e602892ae9863082c0be4bf189b614125f4cbe90d3523ce05988f297d70c4c1484be98a0a137434a4be585fe53b25f0c06120c52f7e27885d497b310ac302862497ab064411181da97a70634099822303ad2f3e1a383f8979b168c99a4bc382260454363422f845e487a5d6d10f1ed212ac8894ba38b3e16425cec33b06722eb25bfc5230b252dae2d1870496d3025c1734b658ade05da1d6c3ad26c12d761ca8097065a0b9a5adc521093d2d4e00b802500ca01ac218848a95232eec5b542cd859a1b344e0c015105b168ca7d47e7846617ca202c405068517fe836907d0cc641e228bc4fb0a06514221bc5f90ccd102e27e848c859b10dc2058337059a145c3f34437886e19c420582cd0a2e566c136932d17bd145e00a86c5173910de16686710dea2d94a268b5288170b3420585170bfe10dc37b850b179e2d7453788090c2651322ffc40b071e449c2fc86f5179e270228bc2cd0a2e2e145488bd48a2f102c16685170bfe2dfa28bc2cd0816)) (q (ReplayFast.packedGroup 6 0x43c2940c20103f64d0a25dc3b109763fbc8f7838b287e4fda53ec39b22c60f0414c8a7ca48b025c17552078df2460a901c6cd072a0ffa200c4010b121292900c3b107b547f61368986a0034fd480046538ee6194a8f0c01d266d21ae0c1886a8ee70c443b951cd89d250f28b3c20722cd087e2e6821ea32b017407282ef01710c7e18f92a4a2b31b348a4c59d0e09451e5da935f23dd43be36985ab239943062af8548a17f166c2d181a2a16f1c0c17350b5808a4efa41ac50b0bf2105c3288497106940368e3850923c13af628894a89d2340347488ebc822b044408a8592a06316942a3501f811a0c3ca4450118e021bfc0ed500d83663af278bc1b3035a3c5a7f4d0ef0c6642727d2c2fd05153a362698e8c9f3f036c0384f95861e0ae27c0c4d908a91cc68b1839b0e613dbea1687129ea310443284f2f9e5e42fc8a3863722b13cbe79790b50c5e4302797c6330c624522790cf21036206b47994f219e4206cc8084f1d9e3a3bf2773cee71de13c7e9a2801f00f93c767d781af1f3d3b9e7ca81af1f493af679781ad1e393a460d8900c9d1301247db4e51807601c23dcc21f0f161ee2723c0370129390e085814a9c63042c0c34e2187260772707d47d0561352e2708e309a7b1384a854d3583ce497a18fd2a1063d335e3198322989b11cc2274c3d87de132c2224bcf806e01c2549c6d50da62ef2531c5a10abe17b40bb8543145f082ca7a4a2789ae5542508c5a118790dae19f836a941702140418f1893f300c40178bce93ef461c2f949eb85de0c92397c0490e5d277612c830b2479276626f83fb08ad2736080847b00f9271e9e38445001b00340099220937325542cb85930c4e26ae1fa87ee86b7017c030835a932f166c2de859293270c4c14a4987930e1a7c54949879ca21b924bec0e52a5601c24bcc5ab0ba125d6189947692c721ec74e495f8b4213f472c49558d82164c2cb84030fdd252662685d492870e2c1c283df03f6522249ec391254524de02b8f1286bb218c14f87e506b923462b9901c919318dc318910691870bc472348bf8cee3332458c1fb011603fc92248a783f606823a6c05d0e992296046808905ca2382451c039021206b4071889f830e4eb4038475b81f6019410692e68eb3023418580d68eab132c1f784428ccb11cc9a545d3821207940c34559822e3b0a2abc3cd0e0915560fa93328a2b121407d85138bba2fc2276c59d14c511062cf9334887f425c937437781ca01c21abc6d32961086607188810072390a10ac6bf0d7a065c509838f27b907e62cf8197071e275202dc6dd00b6245a04dd117220618cc853405b80b6241c36786bb0d7a1ba443e87bf102e1b8404d86f70b564f844a789f9278a156413289c705be101c30c862713ed026e481809b03f216742cf91950dc6008400b814100ce019498b41f980b61af42d4953c80b71b8448386cf0dd2221441f835727e213b443d88210f9221f43df80b30dc6019c0328377128626e44518339278a52cc091843f03f2085402d85270ba215bc1088176842b221c3f58885107e08642e980ed078d07e610a8147074247f40fc443f820e14542ab405b808202cc035806900ca016c09887550eb61ce4038843f0aaa3a242899472887f110421f951a86ef241c36784ed06ae1af404d86e9110a20fc9f886650eb2048c371806700ca0dda3acc6e910fa205ca0f94b306722522332c06700ca158c1269195116205dc31ac3392a2d0d5e276890701361b3c35e806700ca24f44c9833906ae265c2b1824d232a481ca5943578dc61ba443e881700ce0194a0f904102460d5a276c90701361b3c3748885107e1b8c0338065129e0ce4a59812306ef17441abc211262d0b260cb838f07050a16269824706ed09362d29404825f173c27593ec813704bcaa2890701361c1c36786e9110a20fc901409baa8a241c09786bd050a026c12695431745093604d86bd019600840d085930b3a1b3c374887d102e09344a790b7116252d44a4424d867239c4a59409b8d9e1ba443e8829017a005c1ab83910726026c126894f12aa24dc45881832501093605986cf0dd2221441f85d10b9e03ac0658021241e21ec41083bd067229bca598041049a0e640f482c91192230c288855706aa18d2164c06900ce06b40d98f1e849b0ce436786e10dd221eca598a6f0166032c010920f110a20fc43e83bd00ca240c37b85cf27c203ac12687091ede3af481881b1059222221abc6cf0dc21ba4442883f10f621f41de84ed07321c242e785d101d6240c12686f710521f3c367894f126e14448b0833b268e21c43328962849b02cc37b88210f9220a43e787bf00b60ce41ab8359113e27e44c3851122c24a04937926d268e155412683ef0996010417b8758913f227c0f388290f7e01dc39987390ebe1e2c10d9023035a4a04768489f80d6019476986371dcd13b627686cf0d76005c01182750c4a23a437c879ba6324f82276c6cf0dd2221441f84ec8c6b01a40328e91203e01c40d6928889db174419793de850b1b8409795450d9e1acc35f8907019600849a18181050a068c27686150b4a273451389c68c2b163c00a44ed80d60194374887d10f6221440b8829104220fcad385cf13d628442758509238e4804203848913550a169a1812f120e551436786b30d7a15c43cd8a130b3a161c374887d110a) (q (ReplayFast.packedGroup 6 0x343668686310c6637ba686cda10c5e36525cbc6cb16852e4e1978a60957311e46724a618d920d8466f4a3982d6337a516c021004e1ae435b919f0416081c0904a19848615a49ef498da77e2c1a4b9c32f12e6263450c86c906c227446df8dbd1b8611948c38cde9433263422c86b50d661b24194832f14321a441b08dbd255a462400e8fa2943326344b984590d961b342148dda942b1a443598710941f10a46f0498d865e263423589d093eb11ac6e449ef89aa226a4c6c32f13a21b24197845d06c236fc4c68cde93a31b24a6949cb8062007ca4a498d88b225cc1988f1f1bf605cc6e1497392e6119c23489859c0a33ac0b98dc893030144956497388b21b2c36684291bc211b46708ddd02e636f24acc6cb0d9a10a24a6cd031bae4d542558dd892630beca1d40118022110a495d1b7040a0e02494c22b0be124562f3924e922708ac2f6490fa0d209da47ec0f517e123c608e81a091d72ae457f48e788c6116c76548e181f22336025807c918f119c8a548af8b0234f20e6c019005228b20e5c1cd0396198448947af8ce62e5a0e5c9150396125c33985fb0052031c31582910dee0324047802b111a2164333867d08ae3cba332c6030d0e1b847fd86488cc3180c34394d50dc21994324429f88e6188a0e6c1cd11c2072c48781cd053e1bdca7788e6858f168c1198a08853f19c433c8930839b23c415d890f01120064046802904f622941748319071a24544758671039907760968a60839b481c6a68a38839719840e58fa7120a022c0478019004e05042cf85970d8202240ee83951c4225cc06380bb053e07343438b92853f006401381410116167c04785970d82141c091802b080e10c43128265069e1f1440e852f13961b4c89741cd8c4628e20e5c6610422048c4b987af0466073409d81cb115e231c4ac85a92a8e0b1c4c68e9f053e261449548c7a2be2742457cfdd2a8e4ffa3d7c6610246031405d802700320504a4790cd0f5e403c12185a10b1e26344c0833b141e47d23d7c8cd042224a474f80932a0d198633087af12e63d644f788af018a02ec1218e9f219a231ca8a88fd289a2532463c8c711fb23f44c648af9eb227bc74f821112e6256445785a9071e263414f929913e927be06280bb201e090c1ca88af8112022ca1b47af92e622bc3d788cd203627bc1c783950da6263474f93e08f5f22bc366866112e6031405d81ab0f5e403c12185a10b1e27bc4c686d326da28623d7c1ab115e19844b980c5017624a474f8093142a090cabe87af131928564b980890abe27bc3698d0d27c122be4b989d1115e4a5446648af8cc225cc11988af1fba0994acd8a0f8ce62862457c97312523a7c5dc959b141e0994163955d131a404c50a4661915e28644b980890116075c4668f371e5a198437a957da53227ba47ec3b123d122be4b980890116075c86688af252a23f2463d299118d47a6047808d01160e141c487030d8a165a7d0d16b23d2458a478d00f11e13cde047808901163cdc7d0901503663c92938c55b24e13e86047808901163cdc7d053638b42156c9e5517d8dee1be44c04fdd811202349b14985931a21bc8fa91db06760d3c13689849f27156c7174a399fba25ca516c2752ab925ce7c9957d145a25cc8668a1f0dee291c3398497140a45f48b0497392e628e4064802b29aa115a51cc973019200ac51c84568813125c33984090ae928e64b98a390d0e1996a6186650d2528e6abe8a470dea27a451c867127f22812abec973019200acabe8456ab2b00ac8d7557d819200ac4b991af0dbe47ea803c38b22f53e4e7c989731ff7032401586870d2613f48d74fa3a47a192a7c9c973019200ac22b4f558d7e1b0c3244e7988ca3fea4b9ce7912e6246a79ccf391f253ca6794900703623e8a798c2830d3525ce24a8f3112e622bc044808b0dba53648fd817111ee119470a497392e63cc60b594d892e7022404581d702e253624a3c94712e63cc445e47af87624b5a165c67505963d543d74f2b8956429278ec1b11e5539e6abe891b0dba022404591e50de205ac0b881d71c4e22ba70acf231e39384e044808d2b1d38467098e791c220af470a4e79857e0b0473c558f871a0b9aac6c0c7018a5632abed57d1235563609383baaafb02ec00c8e8f00f955e677786171df555d6a6c8173092955b60d7821caacf00ac00c842caacb3e5c96bc08d01163a4a3d4c08d01161ea2749c38b070939de44592d71db9384e7098e77058a3a4aab1c031005e0d1aaacc6730dea144424b8bb310ba199aaa9c5a52a970e4caa35545871a55141569588aa8b00cc0cf9582a097109c825433d85d203cc91d4125867a04941a5553d99d654f4700554388c635eaaa0c3b11f2d54f62318decaa5716348cb551b81ce03946da5517a5420c92a7fc6d524aa4f12a69c3611b9152d6a7f8b3aa9671b2c024827b04a609dc3808e9b260e0b9aa58d2f104f552a69f68014a5b34b643aa5277a4ee4a2a8fec67923f951ce96c8074a3671bfc35b91b3284e27642cb543f88e63782805c5f7201550f60738f86a80b31740968a8e936b19c44da53f58a064cda956c6cb0d9a4ab29efc6ff25a14f768e68692a5a313f498a92d124e14efe0968a4ea6df140434d5337847a17ca999c6ff0d6e0324973cea90b914a8e34991470d294a264c98e4f0d293fc68558ff106aa) (ReplayFast.packedGroup 6 0x1ccc0f18d311aee131c3af876b108206141d181489abf227c67c82dd1abe01446bc93551e6d357e198923a913f33e42758b4305ba1dd403681170d9a0cc46bd84631b12227c2448d5f131a34646ffc04d02812636366898c9abf0b746bd83310eea2d0c67c8d89113e35e41f3803d08c613141698d71011201740d581bf0392353c68c810900e23e2439a8d771dc207fc6b7868b259d227e23182dd01121b2c36680511abe35f421893bb004a06ac0df81c9239a353c68c8d83021200e42b981f1113d36268f98cf89abf014436586cd1b1133e65a182dd05a635c43ba83291afe1a446d089731b0e0bec6af8d7b09a633e26afc2dd05a635c404486ff0d721c0435b8d5e96870b741698d7101121dd437f86b90e021adc1988329015202ac0738d7f0d2225cc6c38b4319f2357e03584d910f24d549da8ed703f624ac6be85911b0635dc9558d4e99f335e43488d871b0a35ec1f394290c5e33ce96287f89687022436586cd00a248ec214843109f20094117477586520cbc3ba80e301b6357c93d8cf28eeb2d0c67c877508b2253416e8d791afe2604aa1494d88b225646ed846312991dd667c8b430d961b34194832f0eea35fc6ed927b05a2015c4e584308eeb33e408b86cd05761dd46ff8fa91aca340c44481ab036638d46904fa985a2272c7d3c6cb0d9a3e8e02b84309bff1b346af8d7919ea22240d581b31a32365602a81408eeb33e436586cd05ba35e402887751b130fd4218477599f20b746bc805105a635c40428d5f00ba045c36586cd065235f42618d8900e2000c01c8d19028207040d58d4f1f12350c21881e51aee0fcc6ca87750ea6061c17d85731b0e1c346c14d959af61fec40992bd113218ac6c182910e1a36526c4c7330e7a1fc440988991b0636047338d431af64af46c2862b0c660a446b74cf996860ca4197803d19f2362416e8d7f08d201c439e8dff1e6f129c6be4dff85ba35fc08b88131132360c27092570ae216346ff8d4e9d9718cc6b74dff83ca1b3403888a30e6634643b5804d028206ac0c38d81021605546984d89865e0ca45a18cf9007a36246848cf508d20b444e580710e7a204c44c8d0f1bf71fbc2538d069b13045c15d8d8908d2117c6f293551bef12b46f84d899b1212cc6bf4d898d9a22240d581b31c6a12cc6934cf99abe35a493d84b319e52d0e6d089730d221ad43598b430c96192467c8479242e360267cc4d90d9646bc8d18031003e09ec6bc8d7d19f20b4c2568cf499f3361c36586cd1ae24d546be866318f6105c62d4b4392e61a4402e8329168601a4a428291052e36146c38031048a35c467c93931af618bc5884cf98d22361c17d8085057613e489f8b931afa078c33184cf24c92d0e6d089730d220ca41978b4324f60b444e58d8919f2008c00b93b09b134e4c4e88d0d9a1a2c4267cc69112e636845a182d1065e0ca493d89cb0d721c0427c849f1726078c4958cf91bc234442568df699f333e46f18d13095a37e267ccdfb00ba18c467c8d891b2e2f3c17d95549bf72d246538af096871b2c3668d851b0e35bc6bc86311686105c58f4da192e61a4436586b50d661b34194842908e619246a18291222a36566c38d7b1ade0bfc7464d438d961b3400e92f099a30bfc0394b938d961c0419888a90e920224a3f41178d920cbc1b081171726006c1988cd101c6036c6b1931b19fd334608b810f17261b2c7268d7519a2008401388a91b2a1304036802f00361b24366817d1b42370c6a1842f1b7a37ec2348dfe9b2b059c6e24cd181a6045c08781111aa61b2c7268d75005a1bfc35b83290c2208346e385931b2a36f46688247051e36326cac6cb0d9a4bea668cb930042009c194802d022e043c3658e4d1aea04446a986111dae358c0718d3b010600ec02e81051bf61ccc3af87171c820fa46df91bd1b8128b60f691ab0eca1e2c0a59389030d184669d8dbb247a36341238f3e822f2e4c03686b90d921adc1978117029e04840fd9316822f36543658e4d0d921b34516815b02c2045c6b190111aa635d46688d1d035a29645288a5314be292c28486db27c2184c3084a2d820a1b2c7268b931b2a008401388a91b4237bc017801b0d9a28b46bf8d191a6200e476584591e5a01c46bd87330ebe39046c184e1086235f42538d789d97130436586c90d9a10bc6bc84691bfe3e1a516cb931b2a008401388a91b4237bc26086c90d9a00ec5168d4312e601c46ffc73d10264aa42b74d43972601b4017801b0d961b347968431091128b65c981051b2a008401388a91b4237bc1988d431d961ccc3af8f2d1bca39045168dfe9e5b139c3494ecb972637ee4b98e509bdf039c0718d6902e2370a6d0c6c90d9a13e427d856e9b2b0cbc5cbc6c91f512e4e198801b172601f419786b50d661b245cb8caf0c9e11f47d44caf805a0a3a5cbc32f13a232bc194802d05220cbc1988b93172e365436483611b7e18cc6c64d958d2600bc6a64caf86520cbc1988b93172e1a4c0178caf1a9b139c22b4caf97261b2c7268caf1a9a05cc6ba4caf86520cbc1988b93172e353400d807d0d96120c0b9815f02d228b46de8dc71a7636fc30b8551195d3536194832f0662006c5c98b9700fa1b2c36692fb090d2e5e00d807d0d9600b435a86b30d9a1a4423d92f7090a19241488ddd0d9639346c086b50d6619244e88617172e)))) (q (q (ReplayFast.packedGroup 6 0x18bc262801310ca1a12009c3e71df6004c00382f501da274419082bb0c5e118439b926110aa01c4144865d1c123bc4307804b25de3bbc15e89f11de5274631782f5098a1ecc400868493973bdc0b08f02931b0564776897383ca2566a138eea929b057477b492b8c6e0f9c26984488f730efc0f487b8913f0e5404b81e08f4b150c126941a8e9f035c4cf874f2719088e37a82228f273a447cc47759afe35e42598cf48ee3038c10d4743871a24aa308c61105820af478846119e1a0afc7f243e9986a04b454143c58b3e32e21a5c51108110a8e6168ebd1855088e37b86f9182d06fea278fc0822f045c7e784ad1e01045e25984a71dfd04360868117037e3364111817119c9088e0868cdf037f045c0df816d02e635aa0dfc1171ac605bc6e24117821a0cbc530811702d22e5a08bc32f021a2984364836104221bfc38082bb1a3a06fc0f08cff1d8a1d0c92881170d22461c4b989d11b9636f44c6847b1b7e07061f39428822f0cbc36483611a3a0aec0df8cff021a29846e181171a76057c5cb4117836600fc36483610d9a079c7c585cb172e15bc2418116837f0cbc36483611a3a0434530806506620b4c16e8e9b008a36946ba8085049201045cb815f090a11f42418d3b037e370c6df8dbd00be079c0838dbb01d613141f382f9246106fe0b982110dfe01f4504847d09061a4c6ba81bf1b9207046e185cd1b8d07063658d3b1b7e36f46e3855125f906fe8ce820d266506162738beb0c8a00c422b4117896636f2086c94d0d9a045c1e2810d03820b4c1f486b906520cbc15d8da5049234740c281ab037e088c8db8d5302120eec6dd82a30ee24d920c2c10d030a07260ad8dc4830b1b3408b83c5021a07041698da501120fa4036833106520cbc0bd81850bd2090c7e581ff1aa6184400e923a830b347469d806d02f60924042805d0576370c6f7818504863f2c0f1820103fe354c6e38dbb098e0be43d282a2830b01742ef8dc7098e072439981848393371c0fa8107010a1d7c4208ed11c820be417b82fb2a5a36fc6dd8dcb09ce3b5a0e0c1c91bfd061636586cd1ca23e1c22c84291b7904366b180e307d20f141698da50492022401d833106320aec03787330e6a1e8c3b5879304de227c0d58775024607046a982a303ca4c0c1e087e50f7e49bc1a5810d03091dd601d8d6301c601bc39e881300da05d40bf80672022080c3ba86cb0d9a10a423f84591b8622648cf8dc6913f4eec3bacdbd0c2e37221e2c32f078a1dd467f43c5913e25cc08b82bb111212cc25583c5129b0cbc3ba43c583561bfc36686b71b7a37041fa83c4913f25cc38083e904ca0ba404681170d661b34198832f0576227c4a689590282005c00f80551396222450a946514324d7c9cd4a199ad206bc6ad4a158dfe1b3435b8a15078a28ea4e5c6cb0d921b346818d110c2e2c745a3929514b125660d5888919fe05ac685494d82ce05940a98959129a06ac4448d0a929b1b340a0801700aa25324acc9dd1a7633fc6dd8d8d01b60d549c3494d8dfe07fca1c824309f634242f584e11475227e4b9870107d20994174805d022e1acc19782bb113e349c676869101b622245e78d2d03561ccc4a68d171d4e1c3a4a6c1ab010206bc68a94651a3e07a41808841278613546928ec31a51227e4b9870107d20994174808d0d920cc419782bb06c21b3467f8889035606cc0d88e71131a358c6a981fb14311dd636483608b6348dc39992a487d3227c1f484eb0b6211a44a645b187d2227c4ac82d113961dd436586cd1f46039c02e8d03094e3e1c68387330e7a204c5a187f119f602146898dfb26aa132417d8d0f1a0a13d442083e70b62110a5a1c4e3093d1dd61f4889f12b20b444e581170dfe1b3435b82bb1f4e12ac2598b431bb10fa644f895905a2272c36586cd1f461b2c4ac93ff113e1dd4194897307d22e4c68486911a2613542698d0f1d464ed25c9c97307d20cbc08b877512b2227c16889cb057622240d58cf914761a447538b931bf213546fa4b93899e12b46f14a3b9bee376a1f4c89f12b20b444e5877507d2342451d913f1a0d28ee3488d1305a21ad46888cfb0d964ffc35983290cc6353c43c8d050c9218bca428a3b1a1a13e45c94d4f8d6607fc38843e981b6227c4ac82d113961b2c9ff805d0652353c6848cfb1a061a44042803d1a22344c89f82fb1a0e0fa403887330fe22104a1481e310f234126a7c89f12b20b444e58775022e0cc419782bb19f2353c2568ddb1b4e1a446f1803700e21ccc40089309a9f00dc040805d0d9a37c46d486911bf20bec03888890e6606ac4208e3503c6349412184fd131933e637f86cd0d6e2d0e1e281ab11110f1624f87ef0946034c1e281a10b25256644f877500ba1c041988329065e0aec1748cf5011a020406d803712e601c44448733035625646bf86911b423a9c6c38d791b0612b426a8d7d09ae4bcc69881f510820c0417f8d771ade07fc034943892b3227c67a803712e6036c19780710e7a204c15d888903561dd436586cd066212ac2598d7d1af20fd44ac84311af601542628d1909ea06c42e58fcb1a9d25664ac84751b01227e16e8cf9113e2d0c22c8469130235e25a1c89f19f22d0c16e82d31ae202143ba83310652357c0d581bf0392353c68c8039021201ac275808900ba1a4c27391cd00e24f049798ed71b06) (q (ReplayFast.packedGroup 6 0x3bbc38c8d831dea13542638f090d223c020a2c0d10076100208dcbeb1dd2046c068923d1dda07fc77c81fb1dd6034c06880cb018a33bc12d825104b23bbc779838906ca08bc1148a4d15c606ec3c0877f0dfa1fa41618ab7251e0b9208dce0901c605147848ea304a23bbc01d806f0e661d7c12e81e3040a046ca1a814a8fe7134c26484cf1dfa3c0477f871f88f2468a0a2c67d017e034491e89dd052a09447798eef010a0bec38f87f3028a382238fcef7182e0972321c0830e45097612e8f068803394c777425d9f121c7c7848e0901c63be40f180d301a2017467692171dde00ec4c9923d13ba01bc31586430c8a3bcc39b825d1dfa360c9dc84d11dfe10047824f8981a23bd418fce091df20efc17980e31ca63bbc18f82bb057a53dc779471f9c12038c38f8eeb040e52e27b6c9dd010a3bca68ec6911de91c7e68e81e31c12020c7b68efd0c5e134c38f4f6d8422050c0c0820f010634740698e0919da3a8c01882511dde115c323889b04ba133c2008efe9d47034491e4d1d81a20bec77982592479345e02e82ff0c6216de9108841000a16da689c06b0396035ca1c82ed06220c1c7798ef11dea092c75182890f421f849a88663179f4d5477f49ef85fe130434249cd81ce1d323f9c1ff041a3bb44f78f04828b096412883110c1600c4014801d186a01f40a28efd1a2e112c23b8f072702189cabc8179139a4dfc68e4145803a01f422c82591de63c2417d808504a20c4401680290c56134c0a284470fe63c4477447f38fee46ac61a8eed03ce49240a580e901d650d477a8f01040a13e49674145805a3c4477481450aa2083478241459dde3ba478185511e0a0914014802301ae136c2708f011dfe0514392cbcf1c1105161f7806300764af439287f3028a1c6a08dc2591de60944777802900463db4322811b1a263bf27b6c0311a9a37e477e4f378c8a35326f7c2fb1e120bbc77a811b1bdd3496692862b13253c4610481509a4b02a47888ef5242e34947774f1185de3c364ee8ef29dc3052478181e702e23bb2228c45908d611441f98efa9d47072c31986311dfa4c4c7844e918c560c2c77983051dea0c4c784805f05da4b14a3c4e51877e08826fdc30b1de602141828ef506263c2402f82ed01da13243a84df18fc21a12146c1f300be0d5400487f524ba4984007828c801300240059528985b0c446168ef09a9f0a34915950097cb133c5f2411b810a191477e806301b2030c05f80c10176046c70480fb01ee36247808eed1dea131417782bd1a9e487208dc6451dfa3c1c06c803b08ca01c4399873b02361eec77a897385de341208dc1011e02046c26284c91dfa1914784411b81fa3bb40808f0101b202fc01d862b010a33b46f88efd1eda25cc17c82fb1df23c2431e864302363ba46fcc5511bef1c347824df58b96088208dc1510232046a4b9c05d113621044b98ee89be3040478080c300763c1c2368d0f0c56099439d88571e0e11b432e9579277a3c0a6f7c1011e0237c406c80f91c12040478080fd1dda37bc77880c11bee3bf46fa82909bef03f477680f91c12079c042805d02023c0406c846310ee15447288f050e661cdc4208d8305f6372c77c4df58062030c22b4df18986131477f89d91df937be04281e705ee226c7dd84c709923be47828dcb8e1a3c226e1c2ef057a0c7c95f927e90ab154468f415783ea07ac7748eed02ae21547044dc1898e463a6d4c45901b23c0407d8a149b4f0df47f94da5a6ee3bda6d0d2191ddd1fe63fb87f92356488c0a5800f0511362603280f901ad361e0f482f31081360e04282f90fe935a605580b5098a130c26384c91dfa3bfc7828f09011e27648e686891de9357e17882f71dea4b547794d5ba44a01da6a9c3f92855353e0f3894d929a3ba2693c6331e0d215668580631dea03b401d80710e66215477882f1172e3c2427484e31e0a3bfca36895983ea07c44ac8ee890ab342c77a80ed007601c439d87bb0e661fc442a862b1a4e3c2427484e31e0a3bfc3aa85511dd234b60ad8f029a4f3bd407682f5052e0c8415e8ef290ab4af477f84e310aa3c22692c03b2771347e0a88ee8939b096412882e5003a27340c286929a3b3bcc7778ef505ca0af45624d1788fa34568d780c300f9344e8ce93b28eb713443ad8f049a1f039c0384d0d81da13d2685c4631a1330d47044d07861e138c24f92570062161c15c858f0565341615e832099ff448c03e4cf9a3463bf2679d2391dd522861bc88a11c45336604294e899a33bcc65cd4251dd530d60b68ef6985b2e5c615cbeb1c11305e0b98f0297d73c0c5e7c1731ded2e5e07682ff08c63a325c9ca271df52a0e2c6925694c3467451dc1cb1e0d1d6e26584c51dfe3c04047875a943353f477f42b58c620334042808300163bcc77591b906fa0c3415a40cd85e2018491080cd243a09141258eef05763bcc450942323a20de49eb49f18c62227466849d183ee07bc782858d1dd52276000800b11391a26315820109ca01ac3228ef11e0e0bc40e58689276a035c78080f71c1211b403989d11dfd01ce04384c300e5274678380f71c121914778862b040233b43868ef913a23ba44f883551df63e9491293ae942b01dc70449f187e61fba4e8c15129ea046431d479f8f3e3ba24c6c98d1ded215678380138c5e118417a84c5002633cc222401385ea) (ReplayFast.packedGroup 6 0xa2c01080270236112c23d807b1e023c1c06b82c3062a0c1c1888f091dea0ad477847db805e006c68a4647818646ba2d9c11f13963ba43238f010992131c7848f050b663bc43b2c3550e3b1c3477c4647805e13048d784791e0513be4e58ee90042009c08d84ee851700bc145845689df4d7c0808ef9259e0d5477843ab894e2862145c4d91e020b0c4e58ee900be13042728f0503ea02bc26f8eff010e2104399802f08a63c0c23a847d1df63e1c704411f823e139478289cb1dd213040fa84d91e020b0c08280af09be3bfc0438722823f00bc8d78459023e46ac39c84ef1c120a2c77883ab1dea100403b463b88e63c1c94d8efa8b67132438e8f08875700b408d8647060a16ca145c4ef1c12047c8d587390ece488c22c80af07560a2c77a80ab0c8d0a2e22c80af051601c21d5c37705170014143411f93963ba43b28ef90fb602d40f68eeb023a047c1d58ef1015e00bc67684570c5618ec1458f091be21e821d5c31107551f6e4e58ee9020a05223b2c9cb1dd204140f981488d13191434c464793963ba4082864706120c1418383031e123bc477c8ef31e0e18c471c92230ece4e8a340d22b1c71191e4e58ee9015e041401080270236035c43c8d8901b203f47808e091dda079c0a487232356000439c89c68757009c010811b01ae272c774802d19da07d40f381ed1e0a3bb477593b7023a18fc14843a5874a3bd41d58caf1de116ce55b8f090c8a0a421d5c9cb1dd207cc042805f015e0d542d984c109ca139c05c8f051e121f74a8143a593963ba40f9805f015e00bc1d28ef106aa0eac26084e509ce51e478286811e110e961d28eeb023e04740168ced0c7e191c06a82908d031f7ca81464799da0e94775811d023e18fc6e045b393963ba40f980af005e0d541d5c5b30fb60eaa2d9d261264a38e21d2c9cb1dd207cc0828765031615c4323810513963ba40f98765031602bc04285711b521a0477883550b663c1401784570c562f9471c8f090f3a1a243ee83a51dd936a627284df1e0a15cc77f4681815e272c77481f300be36a4a3c8837005e3b747848dc10c5646f477f86630d0136a601784c11b523b7632284569b533c2426786468ecb272c77481f3010a017c057876f0eca1cdc05c8ea31de236a41898f0909923c04260802f230a46bc704845900ed36a6260802f0042009c08d80d708ae191478484c91b5246ba751c76f24c2092c711c355050d3706017845693e327c47834d5f80ee11648d74d138236344c7834d4f9dfe18ac4ec4d1f9a163a347044d17831615c42524d098316132c2b88cf3894a3bfa615c021004e046c06c82c301ae13747804c178c623c1a323d1bd1dfd18fe31f86470d8d1c760178f36815f02bc176863d805a48f21b8c463185502c631e9396815f0bb40108027005a046c77882f105ee3bd477980af11520aca057cef105ee3bcc176802d05720bfc78484e31dfe139c77e83ef09d23c1401082f71de60bc477a82fd1df202c40578105005e006c013836306860df41b88eeb1dba1dbc7118eef048e1c7401d8c2a93df0bfc784811b09ba357a3a8c1eb1b8116c631882ff05121e843f089ee804700b408d8d1f09920b0c315803100be008c2d88ef104b23bcc04282fb24e620dc3408663269a3bfa2d8c02305860914014811b05fe1d4404280871de63bfc181825309be3bbc6c48e090b620a223a8c2ff00be13241618750804700a401181f503ce07cc7828eed1df2139476b4bcf85fe154431b8d4e956f132426984cf1e023bf477f808f10f1271e038846d1e0d0c0626483010fe925361849266800f1e8491b87fb0e661114003807484b7021415e921c828b488c71c411b9856046c0a28f0104b63bf406984691a123c0a449c47d2345046e0a28f010236096c77e84c3179d046e781811b0e4913be23e8f028237046c77681451e020b0c55b8f0500ee07ee39e88131131046e0a28f010586046c77881e303fa07ec0ff84ef1dd10b0e07380eb0585190ea278efe84b70514780811b1de201840f1825b1dd20824101820b03fa3be47758f051dda0bf404180eb0c8638242318dc08c87096c4a6425d88b64d6a12dc1451e02131408d8ef103c6096c77680eb04ba1544782820d040e13be77c8eeb286a0bf41aa864284bb0514780825b1dda131407588771855096e0a28f01098a046c7788c3503f608040ff8e091dd63c1477c80e70aa2224a0a2cc2b1e0e046c778825d01c63bb40fe81fb03fe3ba47758ef906aa051479f876723560014911873904b618ac7d2425d982e046c77881e309de3bf43198465138e0bf477c825d244e01da277c4ef1dfe021c08d8ef1156e3c1460b81e301a6345c7848f0319e64a6c684d3bd1df533ce08d8ef100c2078c3998cf328d913be08d8ef1182e078c8d1845908e63bec01e89f11e1213bc679c2f11a3913be08d8ef100c2078c90d80831dd6080c10284ee93e30bfc4f84cefa8fa0ae260bc0d301562adc78284d1099a3bf477f83fb093d2b8e3998076956f046c77881e30416083477487199f763be2277c79f1df1100607480e505873424776425d83c60824102820d1dd250d42778f0484b701bc03a80e708d611947808efb23123bf20a2c1fd03f633cc774411b9856051408d81fd1dda038c02e820b1e0a082477c81e301a201bc39d87370f7648f44ee82511de6))) (q (ReplayFast.packedGroup 6 0x3be477981f306aa4b721b9c19508923bc40048f0500f63bac4e58ee9015e04142c68eff010e0dcc2aa8f09062a3be40f992c88aab0dcc03d8eeb00123c142c68eff0ae206542248ef100163bf44e58ee9015e18dc14692d31df2198c1868ef286e703540ca80091e0a272c7748105014e0b0c2008f011dea13bc1848303029a3c247798761100615520cac4491de20024782800b1dfa046c7818195058610040668f011dea03542ee84ef06120c0c2e48f091de618dc71c954f0aa906560058efd13963ba478184491de20024782807b1dd60414010802706e6079c0f981471dda3be461a85df0e1a38241d28f091dfe18dc1f78195276a3c0443687f723563b8477b41958bbe030406a9197076606547e5437386e6272c77485b31df2002c77e8f0300123c1402f80af0fea1d4c39b87e10b721c343428f088b7310f403b87248b67272c77484491de20d544e58ee9015e04141b987228317062c77f444980123c1431e830b1de60c4c7848085015e0c1477a840113963ba402f83111df207cc3a988050aaa21043c280d50236112477683bf03e637d42e4455580f63bac0058efd0ae2163444a8efe889318f41858ef3010a02bc1828ef50802272c774805f06223be40f98753100a0c4c78480d500123c1403d8eeb00163bf478185df074a465c77f857111290e96270952a86e70024782807b1dd600bc0438eff056b13840c5c58d0949033601080270236036416180d709b63c02004c0091de232bc77a840113963ba40fa802d05263a4491e400993963ba40048355019a3be2004c18b1dea002c77e83731e1218dc22489cb1dd207d42a880af020a0ad4004925c819b0334776818b1dea002c77e83731e1218dc224807b1dd6272c77480af020a006c010802702363bdc1e794251de602141d280d90586038c06b8f011c1213e403e43a583ea154492140cd83163bd40058efd06e63c2431b844913963ba42a8807b1dd602bc08d80cd010a0294779828d1df23bdc1e7837d077503360c58ef500163bf41b98f090c6e11244e58ee902360e9406682b506aa369477c444980163bf44e58ee9020a0c0c1838ef31df20d543408554874b0dcc784818b1dea002c77e89cb1dd204141b183a5060e3be41aa9503260215521d2c00b1dfa0dcc784863713963ba40fa855100f63bac0578021019a0b0c78088b11dfe1fe4445437383163bd44e58ee903ea002c77e8551015e04141848c2b2486047e03d8eeb005e00b404280871de6047c77f43718c6e00320c5c40113963ba40fa800b1dfa154403d8eeb015e00bc016800d0c6e3c240668085010e3bcc77f830f023f138c15c819f094903364e58ee9015e07d40058efd0aa20414921400da78e0034224407b819a047c784807b1de2272c77481ed0106002c77e80af020a0084013811b061230ac0c580d702023c042628e610e461d94782418b823e3c244e58ee903da020c0058efd00be02bc26084e309d213743a98eff1e0a3c043fd8370819b047c78489cb1dd207b4041800b1dfa017c0578ef50802062c3a987fb019a138c27484dd1dfe3c14780837187de15441b88442819b002c77e89cb1dd2047c7848ef5019a01ec77883551df21c347828551080207b4057808300be062c3a98839005e16e42b8857319e5062e4e58ee900f63bc406683551df2047c784800b1dfa13446fb40cd9dea062c03d8ef100163bf44e58ee90042009c08d80cd1df20dcc26084c50eb6035ca258e0910e63bb21b9cef5019a3be4200811f1e12272c77481ed0106002c77e80af020a37e492e40cd8316100403d8ef1019a002c77e89cb1dd20084013811b0982131406b8f0101f6512c7048e251dd9062e200811f1e1201ec77889cb1dd207b40058efd015e041401780d5062a0c3c77c8ef306aa0d947518d090199047e03d8ef113963ba40f6800b1dfa02bc31b84d30b66062c77a8401023e0d541d28ef8831716cc06a800b1dfa01ec77889cb1dd207b4082811b06060c1c7798ef904960d941aa8bcf1122047c7828f030f320b0c3b68f0106e6062a2d9c00b1dfa01ec778863713963ba40828021004e046c2d980d90586100415a80d71e023bd41aa84db09ae3be477b8f051dfe0f3c9938e768b67272c774807b1de2002c77e84d303da02bc041805f24e620dc31b8684823f002c08f8efc856b002c77e89cb1dd2041401080270236036416180d71e02136c26b8f051ed63bfa03dc07b005a0a4a145c4db0bba172208fc4d3019b272c774808303da0414057872280f7272c005818100f60c4c31e407ba7aa3d5432486c10241002e03d8e09051618ac08f89cb1dd202bc01782b51de20d5477c8ef70016029c0fa81e703da3c147768eeb09ca0f44a128ef304960a2491b87331abd002e15a8ef1004e272c774811f06aa3be4057828b0c5616cc1d2811b1dee002c77a83cf077621e478082c319b23bcca128eeb0106488412388a11ddd002e05784010b660a2c3158cd91de6272c774811f06aa3be4066800b01060ef465c400b88020334192800b2ad61eda1d2c307061a3bd4779840119b10ad62d9811f13963ba402f802d051e277491e8ef51de60c442008ef903e60e94a3c839b0f7627aa03dc28b0c56047c4e58ee9005a30d477681e700f63be41aa8ef10fb648f423d8dfb1e0101ee3ed89cb1dd230d477681e70b66) (q (ReplayFast.packedGroup 6 0x9477e806b14c101a600180131de20bc42008beb1c12272c08f8ef9004a3bf4035811b098e13542668f011e123bfc18a9246804b01a405a89cb004901a60098ef11a4e2fac704800305e210042248f06804b01a4780800300263bc41788beb1c1210047748ef7004a18ac0558f091e0e11242688f05001605c478140ab804a18ac5f58e090006004c7788ee900d23c04178840102363a342698371016633642a88ef31e0a136ca1c87ca804b000c0098ef105e22fac704840100ba0094784863709a608dc2db40259dd201a4780800300263bc41788beb1c12100408d8f070c66119411b923f24523bfc782800b004a3bcc6ad8796804b407c01287ee80d3000c0098ef105e22fac704840108c613146938322804707cc011401380260c4c00193fd0026000c03482ed06263c241858ef306223be4055845908022fac70480af15c6200434140af85da0c4c784830b1de60c4477c80ab17d6382420084d3099e135477e8eff1e0a11cc7838efb275e1ccc39d87bb112e0c9477683bd0bc23a9c0d582a7074a3baa055cbeb1c12100422c808500ba198c77f8a271df600f403887330e761eec44b8ef71dda056477481f31082134c039d3551df901a6009830b1de60c4c784800308022fac7048f0700d23bbc15289730cc61edc77f8737144e4ebc77d40698006004c7838beb1c120bb406a8069080200241288073126e3bec9d7873b0f760c8415d9213093d01ce128800317d63824009830b1de60c4c78480d5018e01a40048eff0cc602bc9d78efb00ae00cc1f98efd08ca2c4a009c0690236004c78092471dfe02ac0398efc8157004c780806902361364055407380263c04034811b00e63c1426d80ab9476035a039c0131e0201a4783800317d6382408d81cb01ae1374784862f05ea256491f401380d2000c18c811b1e0e072c06b8073032a3bf40098157052101ce783800309d60c6403986891df901ce3158beb1c1211b4001840100263c242718eff06e64af2001cef500063c1a011c98d1dd100362318d0e8007000c315831f0006072c08d86310c663c2477e830903bd000e00189110006003403580690c9a1c34a6a400d97d638240348ef100ce02ac77c82fd023d000e0068f0903962fac704811b0496008c778864d00e61d2406b8ef300060c1c04287971df2498491b873300ee2fac704846b1df63c0c73387f31ee63c12011c24b001a3c240e58beb1c12046c96780231dfa119412d8f0109ae3bfc1f780cd0ff61cf490b8eef007601d212dc2c304b60a32011c4c1060a072c004811b10f2139426f844d08963c047828eff060200d401191a88603021c5f58e09060a072c08d88791e0211b4161805d19da343c253873b0e7a1cdc77d88571026197444c860f1dda10a478185330c7e056c77481f50e9a0c0417d8ef91de60f4c1bc83ba8497092c18fce4f1de1096e5f58e0908ca00ec260800902364ee40388eff0e6613843f88f0510aa111a125c00d1e12072c5f58e0902360bfc039874901ae3bcc0018797246e1ccc1258efd09a61122125cbeb1c12114412d407385fe072c5f58e0902360354260831f08923bf443c84e509be3c047828eff08da01cc2d881f103ee092c7758ef91de60df4a2a82471ddd11262328322863f2fac0558e08801b072c08d830901ae046c0e5800d1e022fac70484e31dfe139c77e92bd0ff61cf423682c304b50a3690b8eee84b72fac50a425985ea1fd20abc3191e1213a478280630586130412882591dde3bcc177815704b5065677a840109ce137c7848eff0522094412c8eef288e3bca0c5c4e508ae0fcc1fd8642829b10040a2c73700ed047e77481f30f3d0416a328eea8157038c77680079e0605c477b40039c12100477a80ab06120c141818f091de23bcc318879700063bf42328006800738240718eed1a5a3ba42008ef5060a3bc41838ef906aa0c24784863106063bcc3cb92370e661e748d582c31e02029c0a4800300ea1164235844f1df503362329428815f046c03487591de61ccc40081cb01ae0c4c78484cf126101ee0f5946c801b04044a6400b9dda3824005800d1a39002e51d811b00160c24974400d80d20034778400b9dda382477a800d1de21c34704800b063d0036712871c80170c4c18a8ef11c4a3be2004c02f00163bf403d8eeb0012130426884cb03163c12004c07b1dd6272c77480af020a0084013811b00123c140ca8145001a3c2408f84e901ae0334780944b25f23bb44d98ef4819b03340a68eec819b05140048f05019a002c77e8c351a16382414683738ff61cf403b428d80163bf4685800d1e120024782819509d201ec775802f0eaa062a0a6c145001a3c2408f80091e0a03340ca89cb1dd202bc08281e7248500360a280091e0a008403d8eeb029a3bd497c8f0100163bf42248ef10c6e03340ca89cb1dd202bc00681e71dda30d468f414d80163bf42248ef10c6e00247828145019a06544e58ee9015e0084013800d03ce3bb461a93b51c122e5c7804145832a1124778800b1dfa272c77480af06e605142aa8f090c6e0a3477c8307061a3bd47798c2d0f2e3c043d087fb28e224ac77f849d1df5051606a819508923bc40048f0500163bf44e58ee9020a029c16184011e023bd42778309060605347848ef30ece18dc0a24555832a112477889cb1dd202bc0828315061e) (ReplayFast.packedGroup 6 0x79c10e440187ba0f6c8e6871087ff06840d382070b210eae04886111fc60b147f54373a9060dcc2078b0e874b0b1415f906e86e7105ca414371a63a1c4a1b4c4d709490c8e02e874a864307fc12180c107750c7e05d80c504850c2e43786a50c350c16334949306d10c061c8915885ff04440d142f787fa114a161c4e32a150a9e2df83c4854b08343e5428d8806128a144c6710a310a1e197869a84b7105c32842598d421a74496424b872a076a124c5a10be5077e7328380832b023c270945a8017002c7af8f43057a3d6a0c5c2070875056619783da829b0e4c1c581a0823f19cc24b84b71d79046ea3093f501ad0416096951d0a6102d621194190a8902be8628355200502ae1c786cd07fd01ce26381f7108101a618a945e804b03a412c402387260f7a005c00b21920b0483b400b858a0afc8394009840a4b8a003c0eb270500160288f128007002c77889cb1dd200140018007242e3bbc6f78f0c800f002c7788beb1c12001c00280b70006036477a810305ea0bbc0048f091de63bf478382971a4a18ac77f93ab1725002e5f58e09000e3bb400180d900163bbc952873d1026001417e8ef905fe3c2405e89ef1e023c1c23688991bed002e00282f11dea0bdc779800301820b449f24009800a0bbc77982f51e120bc427f8ef0800b000c05e8005001235a4a254009800a2fac01180030206002477f800b00e500264e58ee917d6133c26680088047001405a89cb1dd2000c06c80c117d6382408d8101156e3c0478484c700463c14778870d0e31008e0058efd098e13247828f090c8a062a005c9cb1dd2000c5f584c509a61344780944b00133c240058f04800b272c7748025023e000c012814d0e661e8c4e58ee903da3bac01180051de202ac0348ef501b203045f58e090012046c0828ef3015e3682082d465046a5092057c2491b85009601180051de202ac00180d917d6382402e8025243502ae04280831de6369c77540058046272c774800301b203045f58e090012046c0ac8eef048e001439987390f461e2c77b80af1dea370c77980ab077a0f4477681e70ee2226c0d58083020902ae5f58e09023605647778247000603640608023000a1ccc91b82870f4602bc77a8dc31de60a244e58ee901565094a6081ed1dd5056600180d9015e3bd40ac83bd2a2e001600180d917d63824037814d000200120acc0af1dea008c4e58ee900062fac70480ab000a07d40f38f051dda512c0a68733246e056477e8b971b95056600189cb1dd2079c776944b03ea3c140f68eeb018602f405d800902b20eac77d415980ae0fcc0198245051218ac995414d8006272c77481e71dda512c0fa8f0501b22fac7048f8700ee3bec6858efd1cce3c0a002c0af1dea272c774800301b2030c5f58e0900ba21043fa921b17c21ccc930800500ee0a2422c843d0c56115477e40af80463bdc1e78069015702140418cd080d3272c774800301fa3bb40f381011e0203640618beb1c120174420921b0e6600f403b8efb08c63c0c9de8efc8047000c06c8beb1c12272c7748ef903e6008c7dd8ef080472fac7048023004b00ec77782510006030491e402393963ba477c81f317d6382402e800301b2486c4e58ee91df23db4778835511c9004e2ef83a48007009477e8069000613944ac8f048007009477e800300263bc403489cb1dd207cc77c811b00d650e477982f10802008c399873b246e1eec3cb83211a0a18ac15d8eef2426115a011c0231e02009477e8beb1c12000c200943d00ee3bec22c933a80d3008c7808069004a3bf400180131de20bc45f58e09080202ac77d803d08d21d3444e80871a9d02ae0578ef3011a01a40128efd00d6000c0098ef105e22fac704840100ba046c1f980ab0fea021c77f84df01ae0c3c784814d0c5622740abc459234505360098ef1182e08da055c0251dfa02ac8d780ab004a3bf426f8eff010e114c3158156815f008c7808069004a3bf400180131de20bc45f58e09080201740428cd928f21fd431588370e6e50f477d83f301565054a868eff28763c22055cbeb1c12000c22c814c804701a40128efd00d6000c0098ef105e22fac704840100ba046c26c80ab1e0e072c06b830f1de6021401187f519b21cdc31593af23123bea011c0ab004a3bf403584d902363c1c0e580d7062a008c77c40ab815e009477e81590155047e0f38eec815702ac77f8f09004a3bf426c811b00d602bc0ca811f28723bcc33180131de201a400182f129d506560558eff010e055c0128efd015e05663158f8082af01a400180131de20bc45f58e09080201742db411f9df207dc78287cb269d02be78480690006004c77882f117d6382422c814d1e0e219431886848157004c0128efd00063c240558ef900d23bc45f58e09080202bc22c89f113a246f2057c02519f102ae0128efd09b2344c034c0251dfa01ac00180131de20bc45f58e090802046c26089cb023e3be4a1c8ef300d23c0405580af1e12462477d803d00de1ccc78392370c621e5a034c0691e0a000c0098ef105e210045f58e091396047c77c80251dfa01ac26484c31e123bfc047919c815f046c0128efd00d602ac78484cf1dfe130400180131de20bc42008beb1c12272c08f8ef928723bcc3158797234648dc399863a815701a4782800300263bc4178840117d638244e5811f1df2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1efc3e785a90b560fc4389955b120622ac1cc83c911d2167c1d4818113a9008605e802107264b92010c40b1ce223e200bc021002e0504205c56311e5032e20580cb06af01ac03288f311c623e424586d5080e1ba443e88171cb9032e02d894f06ae032c31a88e286af02f46d0844f11fe048c1ab88e89ce339c48af4e6da4de23a2732c8491241398647188f300d6019424688f30ac6245c36a86e910fa205c035806511f212242038e5da38e23fa72dc677124139662b1806700ca39640bd805b0195033e2d483d30e25032e05e80cf0196019c032817727f60f44a9044f389e648c272cc0bd0ad2537a723c5092931390e2b58e289c7310cc9294e29817a019c032823f02f93896985893c9c4716749f54443898a110a461c4cb1185383e1cd922d22c538260ed8eb303ad37ee1ca82e2817b02f447949218dee21ba476c06b00ca158c49040a7814e01c23a9c6770ea502f605e806b00ca0d842b691fb091a13f402d40bd91da102c47c88f3019602f403380650ac636840be813b0485259e33b86e6881723cc2b4840a91db23cc24a88ed00ce01944b381231bf6241c02d8175042238242d48e0f129e1ba444387eb1cb5383e24a89169c13245c4a790409bf7048c2b48da0940307ac10e4967892a457c500941f103e1f1c8118966881723cc0358065081537e6091941e9bef13f434b4df58b4239626f8c5a10bd537be37a86731f61372e2d092709b8709949584dc18d8e0dfc707440187160ec4ac08400929f1b4c36a894e9b532c545a386571695222e4458edf227245326d3c6d10daa2b726d2c6c30d7e1b1432791c31ea936860328f7892170c34485488b9c52222c76a4d698b4a15226afc0f702de23342a44d5b8aca503205ac5630169353e3668bc30a6e1dc2696c60704a21892322d1850c8934966928f388c8b191441c86989a4f022c8194d259e5206cc0d68f149a3f06bc06f4d1d83ae00549074d1588ee4852323c3f308ee191a463c45d118d344e89e915108b6456a687c5b3025a0d32685c081010e3c92684d0551ece06bc8154d05a0a23d7c0d790288d0b132417a8684813f132404f472f84a21cbc1494cff913a151267cc6c719db148c6764cf38466168c1254ced8a4200ca397cced04a2012413d86030e5d33be26484f499db461c1289217247a0c4c34c4cd98a6e466a668c7130bda18ec2f54cc19c6a36543134cb9809e09ea657c43d1c2930d633b8fc2985b174c9d68ae283bf077c1c44c2b811a39b2612c08324c5305e102837b11e12fae5e08bef087a2f6a5f2cf1b0dc92f861d88bd587160e025e7c1b50af92f2e52f865514b504ce09981d69753447c46490aa972f3d2c84d82bf21292e5638891cd0e252e4e0eb81e10b3e418a571c03901c601ba55bc4d11513117c5444ab1810a0bbc3fa4a89a6b600f4a394a6981c6036c79a49c393864c44a5d45ad8b5a2e9433a8ccc94c716f4a6a4a618bf6526251dc7030ad24b4250dc26524d928661ca8a5e8c87195c32148258a2216ac4124a1583060daa505d25524dd27c62d493f093df03dc97649eb8ce62a524efc36102f127463fc84fe93971c0c26c920c9387270c31149c7805e007c0a049c38cde09cc31449b39c920c5a4c6c183184a49ba4b9ca69025a2ea24acd1c51b29253606d9348926f1be41cd929c86d70e6c1b5493191e247740d0492b842e04b48a242fda00a1dea17cc2fd05f2424a1a6d02106992446544929518f9242e35f86b90d8a33ba47ec1191e21239e1ff8596914716ac28893cd1d7922862b191af09ca5354229489d826a04f4019489bab02477a3b3c1e50ecd18f62ce863c8c7703fc31d489583ca228a448c2fd1c45222e23088e690ef0e4ca9f4873810a4652436c0e500ed219611f8a628fc300b43f0485587264342166c60f05991f6e3ed87ca8f7303443dc40df83de037a17bc6b505ed0976262825c907303e467f48378bb223f20ecc32f03b120160629332900700dc7cf45d3835a174a2bec59d0af91ffe0408a0a8353080c0d447f981ea4eea04fc0e9013d14361db850c865b019419647f384a64b2a3f1c677234d1f8600d8cc08fbf168c94647dd8cf239723edc90b13bd1ee61d98bca8f6f0e4476447a38b3e2f523d0c38b13851e7e2e390e68f3b167c82c465b8cb64aea3ccc0f127751e5e0788fc8831716340c5477180a61f8a3b3c0dd2ad91d960f68e428eb70afc7234759840a50e20e0c45d03810bde35d86c305ed0a5618882948ea7105c800474d8ac64f2a3a5c7ff08dd18562cf86148e4b15948f247238bea46b22c5c6c50d7a556c2c58ea08e3b0e2ca5f47198d2a1a4c90b8689989a1932341c33326dd1a061af84ba8ccf49d474e46638b8a4e3232ec6df22765464aae83131ca51926247932b0919190e2fb8f50849b157c126463f8306286a2bbc50b294e15dc0918b948c7b505c513857c8c77137403446118e2a1a441ef460b8b422ac22dcc6cd283916de2fb86570c711126074844882b30e440ac45b3825a14c22d8d28b1f7221f22aac60b0571146608c834689ff0bac172838d1f2913be9ee869a896f17a492743ab8756184478744a59f7a38d2251d56307f90d968498365213904ae24b812b0ccd114636a86e688030ec4200955a889f0e2c900444d8df20cfc438444ba3b2008a224c7b9112d111e26288768807) (ReplayFast.packedGroup 6 0xeb228bc0170a2d0d0e00b834293ab005cac149bf802e28824ddc017297526de00b94c68e93005c3a449a9802e51724d2c017287125be00b945092cb005c76b48a9802e22a24a2c0172781089e00b82269257005c9e74917802e4ed2483c017233923fe00b935e91e7005c97448e9802e4762455c017233d035e00b80d689ef005c27b4033802e00ca44fc01722d1219e00b916c907b19543ed8a8a902b25144794577ab3e1c42166c67318f507765ab82cd03ba501463486f30a1214bc40f87c720462f220eec2cd0aee01ac33b886310de21f48ed881903ba4d6454242cd8aee096c1c7948d10ce0b34a3a86770de620f2166c01704b60e3ca4685a3046601ac16686b90d662e3c5c5946101ae457c091889f0cee4a6440a42cd88660b32433c0170b4616f410a879f137515de48b801718fa26dc12d838f0b4608cc631915f1d3a048c43e952703b62dac40b882918d6063c3598b7d0aed1e0e96f8b128817319c2058c5e86af16ac333425b960e096c584867706ad18fe2de899716b616521abc50910cd096e631850918f6096c03586730f05096e583825b06ae2c3c2cf940f0c7e22ac035886f10324d64633826d0fc522ae33b806b27f22dc2433c417107b01aca45481597722dc212dc25b18ae19dc62e806b253231423c1ce1d1259096e12d881506e623a21d3ce3d29ce028212dc81511e60e9c035825b18d231fc4558bc90a1217e440e833f0db61e0a12dc67700d621bc12d881910ce195447f883d12560cfc4b287ca874f0d5c1d3890311e615bc2cf8429120e46c24a7c6d30ce6244603593e092070e4c2cf89030e090e9e1d38911128b105c33b806b10de522c40c86a127c222aa495d35918c9245e63e8c631c3a288a47cc8d309150e9e47988f9082e0e9a47cc35711f223cc2cf83950e0a10a42b78907882e377247cc81506ae16f4a6a88f3120610cc98c88f89207005c7ac85bd0d6e1acc15389ba91f323e4035886f111a206492c890326b2308a481c8ff0542458c41e48ffa6b2319a47cc06b16f62ddc6488b5091e731f4476cc7b0ce61cb21d3c3a70cf201ac437948b26d6212413694c4874f01ac5bd83a716e1219e0358b7916e22d442fc8509067e219a182c2a1060923a60828a4e91c74e842ca425b80d621bc37388490d3e096a45dc945291522ae9ac8c68907b4d645de472d80d61cb240acc09180201ac33b8417291614246014651882e1d4c34f86a1293e19423f3c56b0fcd1e9615c8f95061a1c42396d29918c51a063ed8c6c8c7f19e43388b78887f16a431f435786ae10fc6298c5718b61cb45c484970d022ed221fc3570f4a10fc58547a598d6142c3d294d50b52460463d47a598d6142c63c8c7b0bf61e945c48bb48f4b125c339806b21f11cb62888c5086cf1954588435780d60d5c6358c530cee21bc40c935918bd0d5e1b3867706ae269c62e844f0fb63162340c67d25b50d5e33b806b06ad113e035927686cf113c0358c5718fa142c63d8673092e1ebc8c085a929aa31e436885fb06ce44d2227cc09180a300421fc4170cee50ba205c497082e142c16f881b102a217c8f5843717f615d21abc50b289102ce51e859080d702cc37a840b06ae1a0421f86c9184e316c0358fef0b5216f463a8615089e2a32035c6f50816309c1cc806b18ea02cc1ab843f0d921854546868118b624ac5e3406b887e1b741ab85bd0916005c37a89bf087e1b741ab859b00d518d61c7951e889f1a9c096844e887f1cb41ab85bd0b521bd463f868118b602cc31a812d02461e9421f472d8dea31fc3408c5b06ae02cc3538bc722d621f440b852d0f3a1cb23d2ca8d0422549a396c12d15191bce62e841718f91a761c793d28d031a041ab851b28de4fec2b2840b01661bd46138c7f18ce31d474e88850de620fc34e8215151a4fc42d48bce8d3b1a7405946f38dea31ec63f83570b3a1b3405986fb0b1e2ee45bc469d802e146c2ce8547219a1b3490f84272a9a0d0c01986c7033e2552340c493024618d637a86fb17f231fa245c5bd0e1d113e29691f927e1102e37a86f70816113c2de8c6e889f1bdc22786f518dd113e00b80b307624b5c34086f518fe005c20585c70b8a16a405983b125ae0e2c8ec83df042210fe37a8c750cce319a205c35701664d0c0ce801701660ec438a92d70716267c199823b07bd0d5e37a86f718dd033eaad86b30d7a0ec438a838b1cbe4d0c2cd8d070b21032e2de85ec817b16f44cb89130f4902ce37c86f5181901ae2b58cd080cf47fc2ea4065802e3a1c50982ad19d9016e37b917e802f02f400b835f017a005c03380651c8620f42d4805b01661bcc3778fef076215b44d289a912de10fc09188bb046205d2010c69d0d4e1cb200bc917002e008405e806b00ce01940658e2902fa016c1e9871111e61a4424640cb8196005c01080bd00d6019c03288f307b20f542458177019e1b3429f8704819f2d4c47940cb802e23cc4768356802f23cc00b806b00ca12242b18407129e1ba443e88171cba23e200bc021017a019c03284eb0816005c4798569120e016c4a780cb2b56033c0ba440b91e602f411884eb00ce01942b4890700b6253c374887d0f7e032c0ba93f7024639b2065c0bd00420f3c38985a92b55008605e8e6109d6245c065802102d623cc4718e590ad21b5447c890700b623fc374887d2b56)) (q (ReplayFast.packedGroup 6 0x3c34295c6a70a553c3645d91c7157e19d459646898d121a4a784c67525053c1e18c8f058cfa1a523a1c38d0e860b8c17386b908664c8a781c1cb0fb53c06112893c9dff0f6c1ee822911d13bf606895609daf1b2c3108ed69df71be437a8b609df30e54aa34ef79a9a4d4c3874ef581e64d9a779c2652b353bc6027805303c13bbe34586929ddb168c8e949f793ee05fa4ddc031005e007c4dd4eeb87921c12751c3d70bdd16fe2df85ee96a3006c2138ea30e8e1b2c0e586230d821aec5a846af8d5e14aa4e8d31113a218a2650c137206126ee0e589bb0cde188a196c32d13761222600c4230ac6300254cc50b19411abe357850b0a12343c54c4ee99a9a1a4a770c21717bd3b769ab86249daf14cc3634ec98fde06d275ed32305cd30063a381cb0c461b043038c009d47072c3148625084e19ba74ec6c320d21892748d4ed050e18ec0ac4e8d8c0e2272743d481216a123a73bd2950dd2326499e887c8b77158c9fd85bb282d39c660485989cdb195432d8b49166a17e41a54e618b361c125aace612b562d52730d5ab167509e6018801f04f139760ba848502f1396600d92529c8708fc504452d8df214b2643cc872532196a714c68d18c52c3e27684e11b41196e32a8b2a856300c415843678cb60d9c32d8b0e808f05e40be8047252d09262af823f049138769bc8e209b43146c2ce8cc991ce04442cb4cb98d9a146c3634c97803e127a640c1cb18cb22a434d4c6389f2140406b4c0595364a546404bc791fe1a4a5e2c5d90d25258606b90bf12c12f06326864b09ca52f25c6c2e319720b9a5bbc10d21152dd62f1869296e338b4281869a96a31dc42a34a6d841a035a4dec23d00d113de2b4888f09ee38722ddc41d1139126e2dd85911cae126c89f452d8dea306a1a6c509025a0d3429648ed91da325a4aec6f5168923b694a8aa8907b142c61f926e8d03157c2d085ec83bb0ec4aad8577232e081c49e87a0817b02f424981dc860b0e6c18245b18b8e3fbc10284ec889f17241b840bd962a02f422782cd07621f2c3408b0f00d621bc43f928b107a16c2340c1dd017a113c1d8893d25020e2c2dc920318c516c603592771789113e4768677089e23b405e81dd0b6224440358bbf16a2146c2ce8b8c8b633e5c0ee8301180a16c43404917922e13ba41ec06b2a0a2dda227c8ed15ca113c41e89118daa244241ec06b16a222345e3885912b9113e05e8f9715ca23b40ee9203107a060c197839100d622347e192590532113c1d4483d80d629b441e84508e5b1b34a9b444f83b20b9c1cc932301e20f7a05ecb15017a2bda21fd203002902f605e82cd8cee0b3205ec0bd137a1cb40ee843f16e2113c0358b750b0a0e643e58b1096eb01ac5ba950517812dc60ee843f002a293a4dec0bd03ba2c3c22785a10abe223c4de86e11716046c0e58a92937b16842af888f0d9a163c0358b77137a2e3435e8b8b0235223e2e18912817b2bdc476867711da02f4572806b202e09b494c8b70817b23b40ee80bd087f10fc035888f10c620fc43e928b18ca53542d493f116193196035929918c910fe9018a4e817b23b4035886310fa1bf43e381dd24064a2c5278ae5017a048c93740bd83ba157c05e85a124061b34035946f0a92141c35e86c50a3e518421f8399253a460c10883190bda17cc2e185030ff24784ab389a51b41302e0c18cc8887f01ac3e58713181610fc6364845908a21644eb4e1da66e035a549c06b15261b9a601cc030e1d02f62d0851b017936865fc82e49aa7303c614839b1791353e7ca82e69a4f3da488984b321f9341e0d8888899ff08d411291971856065c749428587de0a1263cc7ab18f133e61e98b9499db33b467c84ab094e3d8267cd0f509663d8a676cf65221612b487b4c7998f21c4a668d58d16a53246831920f0b861c4a63ec7132afe1c4263cc57d20c531ce9078e2098d70dc400487128fbf16943ef824d0276157c1198d690be617b402887ab1c1131a61af84ba925b170c4969413133d318e1c583b125ae318c199832f11d2267c38887150d7e17145ea8ea1034600b4a2b4c6387be08ec4cf871517e21a6262fc5c50e2924b6199892c969f0ccc195822d133e2d3c06b4c57927a4634143487787624b5c011887718ae089410a8c59933e1c4262bc3b125ae008c43b8225133e52dc38a84db295124b6474899f169d15de1d885772ab5205638886bf17c1033e2de80ce88171b4c37341dd83ba2c1a12dc0f3014107760ee825b00d619dc4378819149e0dcc2d9425b80d6318c70e8509059a24b20eec8150d92077412d861503ba20543648c5700d6102c284945298af096c6398c630a1231ec30a957318d5005e00b8d4e9857005c6154c51802e349a611c01719f1302600b8cec8803005c2004c03802e3342600c01719fd1dc600b8770972b005c5ca489d802e22724e1c017138528ee00b8a3a8977005c25d463b802e18ea3acc0170eb113be00b84ee832b005c0ca444b802e112a08dc01702352fee00b9246800b005c0024bf9802e354a034c01700d11d3e00b874e977b005caa2466f802e19ba5dcc0171edd2e2600b914696fb005c9514b7b802e407a5adc0172b110c9e00b832696a7005ca164a85802e51ea511c017291122c600b88b0933f005c4cf4a21802e47324a1c017128508be00b822e880b005c20243ad802e) (q (ReplayFast.packedGroup 6 0x16ee86685ba8fcf168c3f343f787ee3362332c6650fb51f8601787e0977b020c685490b86f2242a5adc6f5250d2d5602e921a961f0174a184943a5ae250a191c0e5064528b60858a2c8a1b03442864aff87223ab24f5c46519ad04ae339812a92df03a46c3400783d6001a10fc1eb043d230e37c901690cf1ea45de47d99c1e306a3e6c0b115be1b54aab479ba1fa441c22d91128e3302c43a98a948dd345048aa845f1dc91abe8958ebf08be4492353cda1093e034ca0d8b0e8d431b1c1fc853729391a7e1dc83b712dd1a7643786e710921a7c36986d50c362f722e8c2390b464d840888e2080cb167ca93869d042202642e885a900c9196e017849e829f05f40a78f108cb31b5456a465589b61374387453186723c6a1e0c6d30daa2f720a7c17f021e05f2058c0b10cb23004781814f07810a8e2e18df4829f3c0c35380b1029e0e348ac82a30cb50f060a787cd190d0a8e3cd9298853f108c3144289877e1f62117c2f112f906361a19166829f19dc3398b448163196420c814f0cb21a9c0e5822f138602c4143828919021a6c5b3829f031a0e54aa393110c4a4a440ea828485130d145c78c80845f196420c86a701623c0c1438aff029e0e541e080b11e061a6c0e586a711520ca4086814f072a20b40c78b8f07721a4c30a8da70cb61afc1c2867d0dd208bc38982d310fa075c2d48817024639b4a0f8b1c8163053c35386590a0213e4298814f051202c432c86e306c21a9c1ca95470d224c440e589c309f214045a8818d05463e5417381d5050a188c8c3847f19590a1636086c30d760484104c20b04121c4a058c6a705124c4432c814f0396270c01784f9093e1b8c1b080b105261a5419488a9050a0a7e93d8bd2850b1164314918908fe440c8869119214e0a1483d40b1a6221b2c22c862b0c06530caae829f230e11fc6d288670e321a440589103221a3ac486c88c3214d0a2632c84f90a02053c35385310cb213e427e84eb0d4e053c1ca81cb1e062bfc14488a90caa0f0679c87cd07821a8471982650dd219cc43e888715be1f3c3f58a7c8513196427e8f0315fe13e428084eb029e1a9c34a828904ca2d4432a83c0851319f432c84fd09f2140427586a7029e0e540e582e305320c3c06b86551e723e8456d87cd05122b7a32acb8f07721afc6d387130b522d52298c1cb16a22d4c78043c1878219dcacd43c187821f1c44386e909ff1b543688bf4878349b49e28bae829f1a9c32c814f017e030c2808c80829f053c20c865886430e4475e81d8829f1a9c32c81cb16a219544e1801b2476315c5ad814e85470ee40cc414f8cb21a9c0e589c3005e127c78e8bcb0d4e072c3ed8da7071a1ba4442883f10fa205c3718361262219644e1814f05461a5434d84ff04ca0f0431186bb0a621c4c1908e5d024644ba298c4eb0b5246642e78e5d163637e460243c1880e1abc78642a38d4e072c3ed8da70dd2221c3f58885107e21f44148817071a088c9f086e306c2196418c82db0c52189420386bb05460e6419083c11ffe048c339853118650a8e203865903961c4c5ca85a91ffe048c2988b1b05464fc44f54c578d962d440e5839116a6315c5e54b5b89fa170c11593a48cab072c3ed865483330e34017801b16b62754155819901ad2f2e0e589c32a8e00bc24f8f1d0b4d2d460e588a911db267c34a465591da19543688e7714b123b637188ed17964a5458f4a3ba46617224e0c5c70af91a9e3538f030cb2270451d801516a21f347434a3b8cb21a9c6008ca09383072c27e8df50ab6372c20c86490b8603dc0b1899f01ae3e4c34c86bd060e2e5232dc65b16511e6e37b86f51276195465f46a78cb21a9c3cd841909fa3c0c79f85690c911e6e32c8a3b0d4f3c0c3cd86a71b4e1b2c4e08f1685470a8c6194c1d868a0ee40cc83888d4f196460e8d0126de03cc3534d01983a0284353cf031b4e1e6c37183610d4e1bd46808a5d01262b2278ec5230b8e066c2cc4f179e861a9a773cee71e2e3c748044c1d8f361b2c7a589c12a96167c1118f031b4e1a9e37493e1183a21f4ad48a6f102e27943534f4b839619643cd84190d062d4c3658f4b0f42535c2d3819d0b06267c38a4f4b9e06369c7a193e12b524a546444f438df21bd45794c1d956a2b7c37a867527c11e6e32c8ca1058e3c0c6d38ca1002a1e6c3e6c6f90dea1f3460e4f3f83961a6c5b3908b1b1128ee27e81cb147608fc9d2905d125b1c344964ca19e063282719d3e10d431a8436a86d1219e514c5fa4ca1a63238cc36a93e10dea2d2432a8b4496a3072c2d2952f08462d443608ca10cdd3ce6577865515e12bfe57f865516013a1e98c8c869c674c647198ab4991319cc52e45bf845a16fa5c1cc89170619d464c4e338cb22b7c37a886f109209dc7198ad30ac63a1c5258adb04da024c7a04e879c7a3a1a719d2950f2a38cc5384c91992a288a60ec6f90dea3072488cac71692324456e46598cb22c4c339891115a13cde9e282650c491966781865916922b7479ac6f50daa4db2794c32f10ed3c9675e82e29e3704b48a74f1581e20b9a767ce7917d13abe6d093fa96f319ec3398b789cf303d41734e379cf238dc76084671d9d312e6258eaf08ca4402789d10308ca3ac2787cfbd034524ae474892b0d31324637a8675289922ee64881910b7a0dc2295c52b11753c365378ad28d4f) (ReplayFast.packedGroup 6 0x20b20edc13f1e6a026436a80b10dc630ec0f08c330f9a335c3724147997e113209fc13f1e6a019436a80b10dca21f43df88870fd61f3c6028b02827f3cd403280990daa02c4372887f067242c4091887d100e1efc9e28265002a04fc442883f028e19ec5cf8a65252a085c5c282c717ba2de20a3cf3500ca1b5405886e510fa1efc00a8147059a3cd452e41479e6a02c422886f7166e0ce405886d52162048c04c84510b3a388c3a6840700d63cd403286d501621b9443e87bf278a099444187fd013255744888b3f08de2cb209fcb6d188e2a0494a8c330cf624840498c430b3a388c3a68407097e309a04cc6d5013202c4372887d0f7e21fc0328f35067253fc8588123027e051c1348aab07e23264a5181db197509a619c80b10daa42c409186e510fa1efc8fe8a6507e22e142af85a1294651bc2a489b10a0e101c43886130d39051e0a3833901621b5485881230dca21fc1199527168a02c48fe8b9903b74c6449041478daa02c4372887d0f7e1f3c44387eb180904fe79a806501324c640a38015027d051e98c80b129fe1b5437288870fd621f43e787bf0fb202c477d84508197166c06540658daa02c4372887d0f7e3cd40a382cd1e6a019452e4147828e1b5466880b10dca21f43df8f352046048ca7f833900ca1b8c366855f0b42528ca3785490a0e101c1ac86d501621b9443e87cf108e21fc13481db0df621c42c786131836285465d41db8162076c34e42699556396c550414781623cd436a86e510fa1efc1348147059b0fc4590424d9d360baa0a3c24d1e6a019436a80b10dca21f413486fb028e53fc1328817152a202454e4269828e1b5466880b10dca21f43df8f352046048ca7f826500ca0b1c52e8b3f0daa02c43728885107e085c82993f117be16a46338c0d12f22f3c637424d828e019479a8cd1049a1b5405886e510fa1efc442883f04d20fc46498217129243ca134c0b10f462a52126ccd101623cd4a7f82650daa1b9443e87bf2046048c0a382c70d960194442883f11061ff443f8921049a3ee42288269196e1c8c60c4269842e09a2163c5630846189c360854484d32f7c035424d8d9602c446c8a9d154a2a8494c859d0a36388c37c921f0e9a101c2138a7918ae0d0c546819f137e11bc55741db861624ea0a3c0651e6a1b5466880b10dca21f43df813f0cee051c55583f11931051e79a806519a204fc36a80b10dca221441f86771556330c658821720a625e460d94dd197504fe36a80b10dca21f43df902329fe010443d87c906720d6c44387eb110a20fc423887f027e1c6409283f113c2324c64c8147190504fe36a80b10dca21fc490887d0f7e408c0918885107e211c22886a5027e076c71193fb080e158c30d80bd1dc2330a0edc6d501621b9443e87bf024a114443f8921204653fc020887b0f920ce41ad88870fd6221441f88471946568465d8a17028f051c10b87c127e20c2c13485d5073e16bc20684f2827f2aac55089f70615026679a8c4918761b5479a80b10dca21f43df884710fe1d4c61986772532408c1859571024627da032ccd10daa02c4372887d0f9e019479a87bf16de33cc0c0836b102e0e5404c8ca10cee306c2dc82c7032e04fc166924b19750266032809919a21b5405886e510fa1efc5b78cf303c21b5405886e510fa1f3c0c0836b1e6a1efc5b7881710fe1b8c0ed8921049a14ac228840f00d5026666886d501621b9443e80650f7e2dbc67986e301321b5405886e510fa1f3c0c0836b1e6a1efc5b7881710fe1b8c0ed8921049a1d4c295840f18f5093660881971915019625884a90daa334405886e510fa3cd432886fb00ca093465540658daa02c4372887d0f7e2dbc44387eb110a20fc40b87cf072a53fc1328a7d1312202460a8ca313fe0192404c5091012471a328c4a909621b5405886508f471b54328c6e510fa205ca7f89e50a5512c636a80b10dca21f440b84a91e6a28d43a98cb1283e048c8e38885107e0e544f184b121de173c32885a90b3e1e743d187050d660dc251accab26b2330a4f1c6d501621b94442883f10fa205c3a98a351962507c09192990a5a019449d44a98daa02c4372887d10523cd44f192031926320c1ca80b12a8e167cac98c8b22c243bc254929893c73cd49018c93190604fc4f186d501621b94442883f10fa1efc811929902461be4ac980651821335e091887d102e18040ed8c2699a33cd458149898a162624404c809080e32fe2fa8626995b3a6c7414ca18d962daa643cfdd1152491406b49df8d7e3e54485871087431b8c1acd36306c2277a04cc13b03b602620a3c3a1028e0d624fbc4071c45093619c824c93bf16842af854913be357c4fb49df8abe38bc0bf817b0a3e08ac0a847238b3a163a126c8170a12471c391887083c3321c1c787de813308cc2d1839503c20264126855f299e35a20edc5a3046615a44ef942703b6075c2f685f304163acc00d8150990f168c119813b0abe1d340ed8d69284e109cabd926898af146c66284ec980b4f145648e0f15e504fe33b8c98826f04fc09b866e98031694aa34bf5892e538440d4bdd97be2e7a3ecd3f30fb11c6638c8aaa8ca302c43288cba97a710f48694b618cf62d82151c4fd0545066601381988b7f166c2df4bcb876233421b3c3671b5103b60768cee8eb7036c3ad421f81d6087a223c0e3088d)))) (q (q (ReplayFast.packedGroup 6 0x215436983b5133e53b20a5c0410162102c0a58015263219647a186e68e3329fc387414b8162102c38c9019072624b40a54719a0321c641d983b502961704495414ba03208e41c98e570a06052a205c40b03b21edc3cd86d529da1a1c7a18da712cd1e6e020840b0f2207643db86d514b24a5458e830112a51e4680794ed0d161a7449e8b530a060a1a36ac3b1055624f494089450d16278c9f6440b8daa010498c91fd157e2b2437a840a8f1f0ce419d8acc8e331c542e085c312211b56020931912ba3ec224dc5fb06950a9e80c85a309360a9a28bc3790a2d1b4e11880228d5303ec5f446a38f1e2262305c4110f451746ab193288b6712fc0b9879a8a93022c04785948a530e541ad446f8da61b444fe42c78b3a067c16341378d8204dc8184359884e00ca0a3ce59028d0b7e11c85a307263872137cbc31981091ead18718828f08e42d185d118e5050e35e83588083091c020806507261b2c963951f028e0cbc0a181d8828f051c365804100ca0e4ca8f956f016256c47d8414784de010403281470d9646c43db92c703a22bfa137c041048e051c7948064828f0104032955304de091c020801504461b5405886e51f62555c43e95a914ca205c16f84070a52051a137c0410b3e552c0324247808232841c9806482871ee443b82b8808302c402081431bde2c82109c12d048d050e0a1955d016248241094247a9423f1c3724213842621f437286a30da23c6c5394213902e16cc525414b89f618420a1c14301621b5419c90b1025a32220a1c6d501621b9443e87bf07e2454c52e41258b8e267a08fc12d187e0fc2020c29f08de0194058811f2aba0c046d386e510fa04940208ad709e243bc56a4125a67a2c4a020c125016255746d386e510fe11bc03283010082248452a4041824a02c4aae8da70dca21f4032846f0f6e3a6c08f933d00822a4a092c06508de1edc74d811f0ce62c4c6448041816255746d386e510fa1efc09293c5204601040918339110a20fc43d87c905761b2c30784f117be0844109893d2a660e6477595911f56091c0a1826f02ee1e4429c875f0c1643bc0a5411f823e02c456c86d50dca21f499e8b3e88df02c4aae8da70a921b9c37b86a90dea42c4091846f27f62cda237c6f70dea048c305806b0df202c46d386e511061ff408f80650d9611ba305ce23166d11be203853929ae2ba4578846f15d91526058955d1b4e1b9443e85490ce62b222a4c6fb2421047e14f811e849317ec98f411f8b42019408f813d8722551a08fd55d0b420194124855f0a06047c466807d027a152208fc0650d961684a6b812710ca04f409a866f0c4e101c124860b09b643b4091855f1d5e13ac2d480b11b4e282c5798ae9023e2baa34ec22d0d392a960969568954301ac6738de908c637f254ac70305d52a0610380d694fb05fc0bd81fd02a129e646680f702f10b7e33d95a905be19cc5cc4a658ce62d8251ac093170d285e04b9204942b12fc24480bc914b023445249ff8cde308a452c1cb0112002c45249f78d0e41724f2d2c1216d278e26e84db0e29278652f809315952116422955e9397383496084be917f19cc45f49bf8de643f24d8d47d0f491a3e1d9868e861b0304194830d1e49196636986589313060c288812a92f30ecc1da8c6327d9254e5998a5915de2ca46058b3a929325245f186d717f9252636c86db196524ee0a885c70b3124960808504922323a434a48d9876a0682463d4750a5d187621e861c9117321464e843d18b91bce3ec86f2910f187c75d85f7199d076e1488e8b03b5196e32d88a68afb1c1c2be48719c2a1194713486f8df21bd460f427fa2f209fc38841a5834a08141038712878b171c1e2400d807600321fcc3f912490bfe9eb82ff10a303441598850854f0a9c06b4851870208141c34847a8b23e0434946af8d5e211c75b84652241211e235845d1d7120264e584548c730ff48d492fe8c3b17dc31c88510c390e8664f83a11825201e00f8031011e308c92b47eb9a26231c89b846122610cf619e82e28fb310442078c9a8f9b24d4150899084b34f442cc4021804209623e0d3211c351e8e2078c8e859f024c1674753a0ce118c832474d9c364ce423341bf9c2a389c22f8f2100061d340d78f9c822f045c0df8fbe8e9b3eb422f8fae8d4b00bc21744678d4a1d3423384691dc51d3676d846b22b50f8e34a83e30c760f6a391d25717764e3238cc6070c4d02be89680af1cc518465a986108ca31944a9946e38dc63a0a317c62f0c6218cc884462fa14218bc85646e3a142118c85246a5a27a44dc2368ec68d3b09044cf406f85e201ba328d00f1d2118fe1d9874e80df039419292a100dd186e058911688370b4420d452b807200dc00144f381c6088225fce37111512c66258eb52226118c88344a9a69e51645da444d892e2ce2206c59b0c7d0e861508b8686d744248568633223d0d6e2cf954686b3147c63c42cd805e0682163c51b18ae0fd42cb425984b21b9a04cc4a709663dfa032c09900ca2b7a134c6f910dd0786876863f17461af445d41db86261c4209fd26d17550266032867301621bd4437887f0dca1b4c6d389530fb5019679a80b10daa0ce48588065013229740968b2081330ce405886d52162048c09f83a10131019679a80650daa02c40ed86e510fa221c3df87cf0fd6301404c813f0d96) (q (ReplayFast.packedGroup 6 0x3d1c04080ff208a0364267896f108242740f38fe7095a428c2c68559035206ac3ad837d2125133e26984cf214253f485144bd989a4284269810121320bd407d8e8301ea3d1c01b808101b22d5407f904503ca079c80e94271fcd123e36e8bb526d21c4219fcd2b0e090a8619f82a10bf61cc4783830484c7098c604440b8a0e165c35643e980ca313c5ff839b183d0f1e285812d23750c762d090c085871be437e87d7118609948c1934706320a646fd42678332035c0d182ab1d2505b66318286822f0bbc20540df81c64cc204ecc2104ce29ea001c5eb0b364ae42f88df10bd6168c06f887b013a0f1c18e800316e2045c71a8929004e267a001c3c7063a17c42f585a301be21ec04e816d0b3637c44ac82c300063f4c2558fd0878f17c40b680df10f627bc6f883c700ae1d321e3c16d0be2037c43d89ef08cd0c760b685eb0b4637c41f489a7025a22f206fd4d901bd06ee3e0846681bf37c40b680df0c1e1bcc18e82650bd6166c2d183c703761f8c4b341bb8cee323473281ba891b29dc0968bd6878f19dca0883c710fe1aac427861e878f2edc0ddcebb193d037e6f8831d04ca05b42f5859b0b4617c424680df037624a4297812d081e2a3a0ddc31d04ca05b42f585a31be217c410881bb02da0f1c4e283e98be224a411e899e878f103c06fc31d0bd6166c2d18df101be3234551812d091e207c46340df8dee37c418e816d0bd6168c2f882110cfa139c11f892907d214bc096850b12ce19cc24b8863111a21d43d787e510b2202c1e383c30cd6037c25e452f847a27a44cf44e784ca168c108848f103e4cb40ddca9718ba0d3c3e2877f037628d413989ef0e99123e1328e2a891b1bcc5568cbd1936142c0969128863b05b42f5859b0b461c0c6f885f1042219f418e94d90de612345568cbd1936142c09694a50a5e536c048881b174a0ba442f829922ee3332246c5f11be217ac2d1816d063a5364379859b0e06084433e8b2314be2ce4096850b294a21fc04889e110360ba442f94d116990c76a068df102da17ac2cd85a32aba19f434d86290c4a101c47093210bea386c3568a8f18ba31c463f812d0a5e19cc5fa416d8be208f411f831d0be217ac11e892902da1c0c7ed899e863b4dd498a429b8032009c46e89e90282099e096811682db17ac2cd8267058624a42f8823f04ce4c5471685eb0b4637c4920830923ce0a6c246816d175a072c4cf429b85761164273847718a2035c64080271c6a3e3414d8fd52076341c76f429b8956455a133d3150bd6168c92083090be2121c24784e702da08fc49491e71902349a05cc745095e133404380dd1d8a02e410d826705360c748b94c3f89b629b261dc6c10d860482204c51108111d4e042937288c31d4c61d846508c239ba61dd06108da39aa619c703079a17ba225c86b143d08d6225823501ad309e13b8d851847538c5a34c1ba7b6500240bc6fd22ca1b9a36fc6030dbe54c472980d5062646bc89d4619902e1efc30c8862982330440ac4c1984ca010260ac67306b90c1633a830490cf09cc4334c1389723b22608c361047624f2138c27304e200ca3a9c7531ce52356606869329ca138c46a4519872e243c1c4425584aa14624f5c4d113d5303689f8a272a21302e0718076980f2d2c58a8a5f195e2cba602d1cf093e1fbca054bfd81d613d25efc063010e132c3fa4bdd80ae2f4e028929097573ba424442b79756168c15b838f2a8e382c1198ef09757005415b4b6396c611742358e6a973f065ca8f86b9236d2e660278eb32a3e4b025c4c0c1017e0eea4f5c0e505e227aa1bdc37b28652476042891c80231d7c3f8855109a200447204b85807a01c4a1e80e320912dbe51f825696db07fc1008fee87fb0ff477b4b63a0b611947344b6187362ba25aec69117112ca6994913e963b296457fc65714b52bc68da8bf08d4b006c3524aef818202fc1dd8b8094ab21440d193d6932703049b84295852a264c8f74a4d94ba293452a8a491fda292a575d34f28b21c3a3e6d0a109a242a222bc0c90056115c0e5808d148628144e28bd30f9a291a566cf8108aa51648ba4a9398ba06fc54b4a879ffe188a53fc6d7201929e658485ab161529ce30382710c4d227e360904b113d299e78a8f24881316ac20449898bf62622505c5fb081102d6a9780b50e8e3a324fec5fb16b5277e9eb87030b2d20965c38b9114ce20945b1498785ee485431149798de610a48424967956604b464f4961950e3184603882518a925761368ac88c3b09b430e45b7882a16da429c65710a5187632b861c8e9710443a5864290a7142476c45b7887a1b5c8e3900d103616a442985b70e1d254e28486d7293116de33e85b682f729e40bd492d86c229f20c9c193070d24ae5e5871092431dc416fc03121d5051e16f8147241d1e460a5888f27fe0cbc3c886d310ee0ecc1da892b0e1225e4490492b865e1d3c5ae82530f4924861978be90fe62d72447c27702950d3619c834c8dab076436a87b6910702c433b887b04ca261a43fc4170a5d1866096834f0c323f1243dc14b00c9024e04984971f0521961368cf6804304b4010482586760d323fec25f13bd1f262ce8c568f47022c4b0479b89d233fa3a8c6f7271d046e447811a8e8702fc3a146598dee2092205c0eb0ea10c861978320859b0b3489f414b8162102c0a5832f201e) (ReplayFast.packedGroup 6 0x6b47d980010226025484f865f0636191c85284a721460fec6ff88a1282d19ae04a909f0636191c00090a5023a3b0c26a4111812a427c18d84e7208a429405f811109a9191e04a909f063642943358647203a06ac04a909f0002139c82287c108720c6c85280d91d062e1401e84b30e661ce492f8f470ed61e2c079821d2132172c1df91b5213a15c447e818702163f9a323c095213e000427390450f821b0c35f86c508720c6c85280d9018236340818e8300ba2e1425987371e8e03cc32f809721323704a7e90932146130c5584103812a191c84f40958002139c82287c108720c6c85280d902063a0c07c80ef009642647a38081214e399c24190a100c6131440d884f02d23ecc0eb803f100e025439f87b51082427417a8684909f139c82281031d06012c0778f47214e206c2418e6701f2000436186bf0872213c855864f15161c34317484fa132411484e83e12599206e0d581af036640747d9853d1fc1204625583f521451f060f481e7213a05f647e8fe68207139c0368811020605f2088c1b30221097e44a901c8207139c82288111fce079c036805d00020c6c85280d91cce4284262810301e642643e087371562424c12f881b010e020c851901d023a001240dc00100da139c8228e672142040c079909900ba20447f381e70636429426280d90f821cdc55890931036242c84e481b80da139c8228e672142040c079909906364294262805d12de1ccc4004811800202fc08c8150901f055485344e789ce427c06180c1017e25147a3831b214a12ac4d590a289cf030c06080bf128a139a403c0010d861afc36280c11b1a0aec15f8dc12125200674187c18872302a000c001214d1a1638690ac822304447d9464781de139e2738f46831312cc84f40018002191c7a3831b214a12ac85184b31356427a081cf471d060c6c852843904220034081876f0f120c6440187330966427c0c4821b8ece12ac80e8d4b21450626040831b214a131403180d90b9646d42b884ab096a428c2c6901d035e079410d818910820e749034647887203bc0798e83213221b418d90a50002191c078904501e64264399873b10021eec8558897213a1c34856862f0d091ed61cc83bf12de0f844ca465f81de3a0c850840701e241140799099063642942628063087242ac24493af11ea1ccc34c896f0a15191e000843906364294733909f2156191c7a380ef01e63a0c84c93af0e76129c42b90a313b218ae31580b10cbd191e0008e67213e139e18d84b32149000600080bf0182030c18d90a52152173482289451e8e139c0a9c1532145139e18d90a50b9a411405f80c1018625142558f4680030c6c85280011e8e1d140a9c31b214a030c2599551213d045e0a98fe6801b10e439b88028003139c85090a9000242a4851808701e24114079909900c60c6c8528439001a045c849400d81de0c6c85280c10c8e003416b93e4801b3a0c006906a8c8f1cf4409864680030c6c85284c70872036400084f48c8f10e418d90a5098e036427a400181e241140778e830636429421c80d9000203cc84c80c31b1a0bcc17a909d215a127ca728709100d139e85487b509ce428c1fd86471e8e03cc3e04647a1521ed427390a307f6191c74180f90f83426417a8b432159191e18d90a5098e10e406c937b0872200a273c31b214a131c21c87c110221cdc323909901e603e42738f468c8f10e418d90a5101e3d1c253909f1006191c741480f887203bc4368e828f8310e418d90a509563d1c0798d0d21311ed618d90a52152131c3da8f4701de03cc07890990f823a0c822831b214a10e406c800180ba20444078737000e000403847c188720c6c68690a48f6b0c6c85280c30966427c9de90a68f5f0c6c79547458956428a21cd0a70872030c3a293bd213d1d360d9922f21c11d1618d90a508d23a0c335c0ef0c3f12cc7a344d5894e428a21cc31b214a1b8c850845b213e03bc21c8f46897b057c7f344398636429406184ab2aa2428a18dc0f501f63d1c741894d01f63a0c18d84bd189a10e225ece83214212be23290aa8873427c16ac46b215504460d581af203a044416a431ba14e12f485680fb1d0603fc82280f51e8e040484c852f08723ecc26a84af21460c6c8548e670ab312b484f44af8202426407a8f4701fe411407d8e83097a42b429784391f661c7c26a431b81fe411425e90ad0a5e0364080909901ea3d1c07d8e8308723ecc26a84790e721e2c399805d017e01ec17982ef213a424c18d821b035606bc80e811128c50c6e080909905e63ecc07d8e8301ea3d1c6c7831b0f6a12b42578585213e4dac281853d18a910e639a8741036610e4762875b20d60aec9f390928a5f07ac0f490a90a171c3484e44d5a1421ce43c584bd215a03ec741805d01fe411407a8f470202426406c84d509961f3485185dd0e1a062c84e901d077e4e1226ac733010225bc84e870d2152133e00881551fcd12f607d8e8301ea3d1c01b80d9097a142c9cc80710a16428426984d52152040484c82f501f63a0c02e80f51e8e020407f904501b21ccc267884103ca4072285d0a7097a427c07a8f4708f2142a26ac0ff208a07ac07a8f4701f63a0c26a8101213212f484f805d1f0a1cdc9d790aa8a17468c283c4ad2145139e4018e82899f1cd43a08733097a427c080909905ea03ec741805d01ea))) (q (ReplayFast.packedGroup 6 0x100a085c16f1d0503c626a90a480b7129c852404d840a4272003d0a7000e03c402692a7213d01360268f470a0e001c07891a2809b00040269366800f03c400390a500b6427c29e805b213e013400093bb293a20447a3400781e20134003909f0a7a2562003c0070bd241142ee90a902d23a0c07190a108be00f403884cf0e6503c62b4800680b7087c026cd8d000e016c7a38001009a38e202dc0070356172c078909f02723a0c08b9045021642940d780db1006016c39c90a90f162802085c10b203a070c078909f000e168c853853d08fe043a0aad0930eb64262085c117208a04e474180f1213e001c2e587670f121cdc3b1880308b206bc85380070a7a1774a4e90a902aa0fcc7f390a1021639020d7c5a30be6532473386e2822f04e4078909f0356001c0de901d022e06bc0fdc5e9214d06be74185cb214a06bc85541d383da1d7c3b588412472511417683a306c60eec84e41af83da036c236880309561ccc39e90a30ed6204c71885712a16130427a413982d2429a087d547085103c608780db01ba03c4741410f800e429c4078fe702d206ac2e58e83096642942f4904508061e24081c737016f4a6c8554007a156001c09c8f47021e06ac05b909f044211640b390a107ce429c0b48e831006222439982bb0fe250a48568691020642620b3c479214d04e608781af000d043e00381fb021e271c89f410f82ce3d1c0fd8139021e001c0b38f47035f3a5c6c681d2821f043c6ff4167816e141c84f41399fce428c85380b7213e001c110816908f23a0c85084cb1512001c11084792142017c2a881392151054e26d803d2142072c02f800101c6079c69a929b27561ccc317876b10821c34176909d01ae0e741039445203904e6003822108f2428426580b7213e05a4741803d2156021c22c81390e661fc461e862f0e1a42740b3904512de054a09cc0751d0502de003822108fe429a003c007214d027e27480d680b7200c39c878b043501560068e82800f429411084590002059c0b48155208a3a0c7f3805d00aa428423a909f215650f40e5873b0e6e1eec05b90a900b640740418007213212cc44b8f47213a013404f8907215902dea1e87390f1603ac2e684030356087a02dc18b09a9001ea1e87350e661d7c0e5803d2142079c02e80eb000236346c7808302161d9491c86db00b6001c42090a90992130c85690a3120e19041fd909d06a202dc38d8245006604e410f40b787d60fb4975405ba87a1ccc3af92390e7a204c01e800105da02dc02d909d17fa173485484e514d9016e000839f05f234d40d581af1e8e0b4c95a405582ce41140aa8fe703ce05a4741805d214a03ac1108459098a111c2a8854f21520adc02a90ab03960c6c80e8083028a1dbc3fa83e121320dfc7a381af096a38c4255805a87c3000401282f3215a241c84e437f82d23a0c0b3904502aa3f9c0f390a501d60884223855121520adc02a831b203a020c22c810b2156101c2a78553086a15b40fd8d8f18161ccc3f8875f24724d74835803b06fe428c1fa88af1a7a16244dc94f886ff0fbc61e8b0f0c5a0d04a4c872712c62c8a0a2c1451d050c6e8558e8300ba088422c818b040e428c0a281cb098a00045ef82ed01ae13a4856875305ea12ac849909928ce3d1a15bc169086a1224110421f8002087a110d0a703f612542b741fba14e14f484f81fb214a000409d821fa6ce187a0fdc1fb213e087c851800102764d9c2568f46843f000426b95390a0907ee513853d0a7e14dc02a90ab0162428c6c691930e0a2d34759844d026a04ec7a388e70b1e27820bec0b11695058e96c880282a71a4484c4111989a4282081c2bf058a424c15b906a81e3058c82240ef9d06020c6c6855707ae427484c82f3139903b64b2869881b34ffc490409582b63f9a039c4c9098e42b451090a88003040c7a380ef1d0602548548001208a0c6c8528439001b07ec6054001817e030406189451e8e000418d90a5096612ac84f950b2145000618d90a500e6003480e80d91e8e06c47d9800100aa0622000c00100e6003480e80d91e8e06c47d98113012a13b499740d9812a000400684ed203a01cc0d580f1208a06b47d981131bfd003603981ab0636429404a90a9098e000405f811d182e068484e837f03ee424c0068f4701de03cc0788e832132411443985cd077e1e2c279400d800201cc0d58c17213a047405f81a106fe424c04a90a903ee0c6c85284c701b203b484c80f91d0601740068d8281db000403981ab023a02fc0d0837f2126021460b909d05f2025485481f70636429406c81111d0603dc82285cd01da3942088c31b214a025485484c7087200dc4e6407380e63d1c081c7af02a503b604a90a90636429421c86a280e70c6c85280952152131c000843901b203bc07980f11d064264822805d0b9a03b447e909d07c20efc179821f0f0a1ed403993a5133903b618d90a5012a42a407890450b9a03bc06c8fe708061e2439b8800812b000421c831b214a036427390450f82025484f81031d062e1401e87330e721dac3c5866b203a03b4259925f043a3d1c2e580f3236a42642b883bf030e4274085817c81db025484f84390636139c0818e83170a1cf440987390f16000482287c1214a03640888f4701e6426432391b50b9603b411090ad077e142a323c1111e8e139c822866b203a) (q (ReplayFast.packedGroup 6 0x9685480550002144c0038fb3215201cc741803901c601c4399876b0ebe1cdc01280052146004c85084cb00c6021c0708f4700a2036c7f3810703ce05244208095040e083480e909d0746493206dd0a9004a03847a38051002642840038fb300e63a0c01c80e300e21ccc39b820b012a0794a13901c812b022400290a30996018c043800110820bb41f080d7213213a4856875328ce424a039c02500aa000446640258002009426d80550a0a427c00290a30bba016a02ac05508b20014851801321420fbc2658063010e001c7d9800108fe120c8528e83215603ac01c807103960514399876f0fe21d7c222862f120e42740f4896f1b06424c6158207041640747f38109035a493469a87310291015622c80052146004c85084cb00c6021c0038fb30002427c01284db090a3a0c85580e327564a6c0e5862f0e6614bc42082ed01ae081c105901d1fce06b40a94025a13e00140784013800a428c0008e67213e016c27285dd2565001685380051e8e038438f80051e8e004c82280e1004a429a006c15f1d0500160099045000a427c03990a501d6003426f84e1214242a406d845b03d6173410e81ab1c1a0152006c00d00e642940099045214e001c7d9809501be42848de91a329fa15c423e901d112a3a0a06fc00d0026429c00380df1d06383485a80e90bae055c12540e981be3a0c85a8e0d001a004c003818b0496167c92b40df80e642942628005213e0f9c031800d0b52004c82280eb000e3ecc02184911b1e50f49d587330fe21dac12e86d701be172c0c5901d010604240f281ad030e493438b929f0a220cec2fe91e281bf01cc8528005213e50f439c878b098a018c0068013208a03ac04780071f66000408780d705da037c541901c81bf020c0f281ad01bd0036009904500e642940758005213e42a40f585cd01b608740d58e0d1d0611a400640db800a427c85387890e6e50f474180db1126428206dc005213e1e2439b943d1d06494485481af04b90256002909f08b2116c8d190a080e7004c82290a70e3e0092009c0011b1a004c7a3807309ae4a140744073800a427c853808f000242940668e8300ba039ca1e87330ed6036c04a90a109be0fec855815b1fce01cc06b819518a2078c0ff90a9203a521c84e84c7184a0e8c68b4073811e429c85280cd012a428426f89d902b63f9c002909f1d0650f439b80d1214a3a0c073805d000203b484e81f327de01cc3a48d83212503b618a80ec812b429c04a84c5214e036c002909f019a3a0ca1e87330ebe1cdc073805d0002390485485df0316065480e82ed010607b43fa40db800e3ecc0838094819b05bc8534013a14e0014009816f011e0332009c081214e001c7d9815b1fce041c00990a903ea038445882ed02f242843e685512486036c08541798e3e429a0aace410aa21da43fd935a800b00147a380e1214e05e426b847f02a900161fa90a700a20624002856308610016000939f26220014aa88051000248ec2708b7f2a110626028800124764e7c1fa92030855055e2c68bba8263001c7d981fd0406097c82240e1a14e42940c480e10002120c46640e1a14a03840038fb31d0612cc84f815710061ccc39e84ab0ed6204c851808f02f2428426284f50b9606c4854818b1a7a40742b885d3026241120d8c89900220254822417988ea468a0abd0a50dc6055c3a24155804a12dc8224131800e3ecc0d881090e661cd43b587410262061a066c0071f6640740d88e830212427c25990a5214e1c7c850939907ce200c85587330e6a1fc43b58741019a04c485681870d2215c486e4131800e3ecc0d8800103e207bc854909d09c226dc4b2815481733f9c01f82110ab201367f38007189a05e4850851529f50116000933f17e2543a01fc1e7000e3ecc083805f0366037401f80870002363c870874d0ec21d8c8d585cb0eae1e2409884ad0a4e427c025848108562fc41f290a901721c82012d0a109ae00046c68025009a3a0c24285150a0a42a40fd8f47008a494c2198e0c809b009485084d7000e3ecc00080e304361ccc39c87f10f1601340d581b31e8e03a664b923a809b000410f909f2156070485686910a5e088484c8bfb01d2013210fc4d700020fd423f82b50a0a42a42e58a008437038c0038fb3007242842578070804b428410880071f66407408481ad03ca086c741803901c600943c487870e6e1db40388187043e4e62012c2112142086c74180e3000e3ecc01c901d03ca06b426b84eb0922000410e85cb0a0a116423f8071112a427c399873713f61fc43af80250eca4d6c7f3820b0f99086e80e84d7000e000424285150a0a42a42f1821b1e8e0114704923a804b00045fd84d7000e3ecc3b7924d004a42643a4830706c900960038fb3021207943b781870ae200045fd8221215a00948de90a0804b0794041806309a60092110c309062a4264074909c843f15c424e40e981d24b820fdc5cb043e07ec822421f8102134403180071f6600040f580dd03664cc410e82ed0f122fec3b182031fce1544768421b800e3ecc01f808109a2018c2e5810903e206c485385e9208a03743b38f8b26621e1c15d82ed0eda061c926857106c60a741b482b1212506f67f381071c8106be2a88169897a429a09cc69b260e189208bc4ab085601447a3410f800e3ecc1058201040e3f9c822901d035a) (ReplayFast.packedGroup 6 0x59e032832b00824c1c02a86cb0d262f1447985dd26fa30c20b1c5c10b8623a2059c4b92341015602a86cb016617a42f2869b16ce058c8f382db0e09058e05985e90d3617942ef86cb1d4502ce02a86cb016617842ed84ef0d360f5c38282db224d02ce365816909fa179c60680b302de059c0ff855702f218ec18a8163105a0eea0c3c8c31315058e365855707320154987816304ca08440c3858f0cca06240ca8a19089626420cac1cb08de50220c4c96d117221ac4cd418780ca024e0e5893511ba291c0498a1e82f305a42f386cb02de059c2ab805516e21a5416d944082df1b2c8c6416980061a4a0b3c23f045608cc38185eb09fa02cc02a81670d2a106c16d8f0f0a31059e0b1823f04562dc4032891b133d058e0b185e929b1058ea6c85e50bbe1a6c07e869300aa1b2c99a8ea302ab0b6c9ba405580aa15aca06408f872e551a02ac055045608f404785a90b7a1a4c0a9d55d0cfa267c0208b4b148e287c24d8a04811f01541198041280e1c4c387938d137a000c00c802b0112023c2b4855f08560a6a02ac22b047a08cc2f485e10bce501c02084fb0e261c3c60189a50d22274404481cb00a902ce31e8c0d016505260858e14828f2a3c607886b18e105161d7952282633ef431241178bca176c0014111a1e240b482b90cb21b6347c7b4410f8c5e2ea2085cb4b165e10f458a405b80b62c12084c2531451040e55a826d15b503c638688ff0d2903be287838881db308c6ba40eba96a085c47540e9a4b631da073c1970b3e163c10a86b9021a198c3ce82c90d3e1c3450b869681c31c3c0a386bd054d037e06980c3019222aa066d187027102e683e908b0e9102de36086210a8d02a6197893d014f08ec11488ec812b318c632407b8b7a122c18a871280e72b2c5a68af5184640f2031cd4d2ac64bfa02dcb4d0dea2d0400a858514bd01560058934809b072c047836100ca443c50f8497148d01165ea83af034500fe464836a804b3fa4878400d84ae1892003c0c5040e30ec0194005a14e00040038005214611e423a8f9a800300fc8528007004a46bc00f800d213e001485180011b1a12b40398f46807f0014851800d1ea50096006909f000e001485184d900b5003600383f3235e485400384e529a9001e0069045000e056c853401386fa3a52003c0071f663f9c083800521464284265800d208a363400990a5004a427c2568f47007e4e640aa90a909b617848cb8495173241ac31490ab0c2e02c45a3404380864d6c3fb87fb23561cf40538ed0807f00340669044804b3f9c00990a5214200fc7a3800d208a0094853800521460034822847f0bd201142578162807f3f9c00990a5001a41143fc8c3903a2073c853847f096e1374a07864d2156551c1b34013800a428c0069045000212ac2538f47213e01443cc939f0f2e06ac0e8901d0026039c012c0cd1d05004e0f680071f66041c850800d208a001485180130ec21d8c3b68bdf030e0bb42b990a90402251427490ad05ea0bec84c82d32125004e0f684eb000e3ecc0838005214642842658063001a41140438e412152429c100816f1d061b8c01c807101de074c399400d800e3ecc000801303d6003485280e101d617347a3803f213e4eec0d5821d0f121d8c01290a1009a06f2012c00d214a03847a3803f213e00049dd805124a60e54012800521460fcc08b8c010859013600690a1009a0154371404d800a428c1f7873724a2003485280eb000e3ecc221807b194a3a0a012c03f213e0094853403f800a428c006805a804b116400680e11e8e004c85285cd01d607ac0008483028a1e24012821c801b004c0f580052146001c7d9800d213e010c01f90a7009a116424284791d06428407180710e6e2f7a039d33f24763acc5b5404d807e003484f80052146004c26681eb010e01cc7a38095009a3a0c02e81030fe902560718cac80e7003484f80050a0d0136853800521463a6c7a3815f017100fe000803f009a3a0c039807b1e3e428203dc1af0025013605480071f66003484f8043000a428c00984cd00f61164038873302ce0134850407b801a427c16a800d00da0bb4003909f002608440008095214213649a2802b01ae01ec0ba4095800e3ecc02180a900e21ccc00290a3099a10d4026d3ab00223f9c02690990d2218bc855407b800a428c10188d1026100fe054800d213e00fc741807b05aa2c2203dc0071f66003484f8043000a428c00984cd08b201c439987f126b6059c8504073890a429a01fc03f02d101560af90a6809b000417982ef05ea427484990ad011a4c1201fc0052146003484f80071f66004c870804d1d0600fc7a38e9b000e3ecc08380052146133422c847b02aa4282026d1ab0e7202a400680b7213d003600691871d0642ac2328110801b01548538073203a022c0268203001a00148518013099a07ac0038fb30002017401c80e300e21ccc39c87f10fda01ec3c582ed043a035c26e84d9215a42841f78755187a16ac33f8498809b004c0038fb31fce0134741803901c601c4399801102210136853847f042201345844073a14e004c00290a3000e3ecc0848573112a174c741876f0ec6057c7f38e41022101560038fb3035606cc3fc8f46804b06ac9dd4013a14e42a40098055004a025407080730dc5036e44b896f0f65025685480550002144a039ce9b1e8d))))) (q (q (q (ReplayFast.packedGroup 6 0x16f45da811501c21c54061848b0d7a265c10294270b361644a0183b717f603ec98b41bd9f9a41945718ed4836716f42cd84d709ba23e208ac1b30b3616f408a80e1280606f424584dd00f610320ded403019616f42cd86bd0b22070c89f407b81c216f4389807b0379070e2af89c68367166c0d986bd132e070c87241c19bda117c6f041b381c2500c24584dd00f616f4389859b022a06cc0dec2050f4506ce07094030916137420640e181c206cc0708f590d1626f20d9c1ff018616f42cd848b0d7a16444cb81b5077603540da82330cb503867ac85bd0b361c4c38a86bd0d161a342c88997044e06d432d40cf83ea13442a88a030b69030e7ac85bd0186033c1168a85048251ac06b40cfa806140c065855f1eb2030c2de8bb90b361acc4819403019e05fa061c1b30b7a033c2cd80d50186034c11f940309ae137407088e2836716f4067859b0722551c0d98903037a16440e080d309ae138c0d094030e2a00b400d879707a63a5472682e48383240c7ac81c0839f419482f845f1ce507062cd85bd019e06cc0de85910722127c01781a1114e02fc30885be837b1af429188d90e2506ce2de859b132e06c62ca87190a422d0a0cad09123ee190a0c4c68b133e171c5dc417f8b7a13ec2068189122616f4a6a84fd0ad605fa0c4c2cd274105fe000836702fe46c413b887b184625e20bfc42900ca0d844df41219ee23dd431b8f4880ab42cc8a186372265000602a80010b36282409080010b3605a42de85908243473c09041698a3628f20b1c0010fc21b2c73083930a5220b42cd8055280616f427d81e0824300042cd80550fde44fc2f7409d875a0192022c973069d00fe5598497154500060b1803f0002157c35d86232b4605e40ca804480a31aec520404580021aec311803f0abe058c0bc842b0c4a1b2c022869516ea1c1416d9212808b00fc2af816300021aec3128623238a05e4215804500ca0fccad182650d7e15ac0b480550d961c2413a84331c6a297c0ba918b2a261e4c96084b10311011602a80508003058c01f855f008a188c0bc95a302420002028d5332425000601f817f00021c4c0228623007e157c0b181790856189451e8163238a05a402a86cb00a238d40ba88fd0d8d0146365882d13f1011601f855f02c6181c0228bd900a2168c77c827480a3181c0b1803f008a05a40288055013a462c0ba819582fe04862af8bd90d9609d493e83911e61014601f855f02c601145ec860700aa05ac0288163008a180c17b828d00ca00fc0b581230abe058c5ec82650ad61ab47fb8c8d193e222c24b90fe813b00fc2af8163008a2f6436586c3272a180c17b85f50ad605a402a809d00ca55dc5a58949024231746388a8f078e2f22090c9cb037e2a4c53b8a9f081e0ce44a9409d8d862f643038605147a027401990071f2d0276090816100a354cc13a404580a2011431480530032013c000871302d2000402a809d079230cc1e581750a064c1434a409d807e0a343658f3105060f3c676405180aa05a401f856b0d86181c00d80450c5209cc0298603009e01440ca8a2902c60bdc146855f00021b2c0d88223072e3cc41418319097e2de404e87130732460a0d8c16900aa0e240d7cf11262d06568c581a702ea29541c5836080a301543658194808b006c302803f0abe058c02a86cb293a01440228195905a3bb445d81d6808b00fc2b5860300ae0104028860502c6157ca4e801b05ee181c3618055032a1edc5148c07008a069a0cac03f0ad6180c02b804100a218140b1855f293a0bdc0b48055035e06540ba41af807e05fe2b58360807f00fc0bc86bb23ca00fc0bc800102c6007c301845300aa17b42d085a30be205a40bf80410c521fe4a4e8177032b462c603417f807e000402a85ed0e0600642f884fb16e205a4029817f0c220d820bcd08f0c4900fe0b1800100aa17b42d085a30be22dc40b48bd9007e188ca6c95a304ea25640bb817f02f20d820c4cd53028d00fe02a816302d200042f685a30b422f6435d860523ca180c22986211caa2c2401f8b1482f3403ca769305127900fe058894f007d05a60b1800100aa1b2c0b486250c521b0c35d804b0d024e520b4c163260e012434d850300f9059e5598a9f1546556453b41638002015493541558bf62d3201fcc5b04262a32000c001007e170c2e088a90d2a1a6c0a9c503133d00065ab8153000216a459c866516962cbc2888a0b1699054e020803f00ca042433285c10b86058c34d8503133e2f2c4d980d6808f1e847cb403f82aa0064014804704ea00fa023c15502a61a5482e86650b5201540b3838d008d059e365816882a703140aa80290cca02ec00c80010b52015436581530e1a09d449e87a9086601945218a1f140a291c4c8898911b9055606280bb00321b2ca6c84950bae0a2c2ae85670e0a1a4c34d8bd907aa0552000c67d00021a4c2ee94d88003000433e808d0116059c07783b100ca246a0b3c0011e0a059c0b7c127224d059e0008f050cca19f482e85a900aa1b2c0b4804785b6010401580c9235e02240458a43143e28144e28a191322144421e8f23131900fe020891a800305bc33e8f0502ce011c5be84fb0a06170c967905d0cca2d2c9a78361007e0002023cf050d9619f4195905d00aa05bc47985dd0bb2082c9be804682df19f43494167a0ba059a0b4cbc50e09) (ReplayFast.packedGroup 6 0x7ee0e98a2b140e27cc288807f0106021c2bd88310fae3a046348aec83a7020c040825f03a6263c74087d30faa202c3bf826b11b650040dc89e70246388c0fd86cd0b3a46c449941fb880e021c0fd426b83a6263c74087d310be09ac51b93e3148909ae1c9835a83a70e2c1d8858b140609ac46d8197042a284c1e283850e2230ac0e9871c84d7020c040915913ce04b4961940084bf09ac45686dd01060204377827504be3a043ea877f04f3500447d425f8dba1bbc041808112ee04b4a0091f104bd09d636e835f080109ae3648fb484bf1b741af840112ee507c4bd425d8b3e503a11ac0230469092e1da832f0c7d00fe3c9803f151e2a9c278910a84934a4c1754241a2ae3e34255915a847b0d846764239960a297c10b8b40811f169c0474233a4b62d02112cb39164620f457a4187a2fa072c02082650dce1b440c34023844a008a04fc201013d08ae4ee8e4f05c5089e36486dd07f9088636b86db15b9087e70d921508cd087600d801f093e239a10dc9651729038e0718ad88427195c56341f986521a3434a41bd88224c32078d40f036a167c5dd40c38cf21872033d585093d01863f0839680a3159402880c300ce15b4090898701e2188c35d86f102e605ac0b081710bea030c0fc81bd0c46181c2fa82130c52099419c86db097e13ac94493c50f7a1f14393883f0a1217542e78b1f00c215342a5846b1c8907e65678ad3081e07e2078c121080e03c431285f50d761bc40dec1bd03f3084c06181f915a62b7c2848673291507e610986db0672086c7238b1f0cb22c640fc852915ce0a8455e421b9692254c59042138dee1bd47a18941166d06f657c8acf160614248e386f5037903c6061826500ae125437680f0837b20745ac40f1824203c458f8ad316420ce437a85fb278a19643e38b190dfa14a433a8abc81e3101c36491c7103e1f1c1a483372729019e2b6856500a2261c0909289092a05c40b9816102d6019c10986d701c603c45288a5d0672142437a85fb12a61ac420387c714d618a2078c6d7042e2be458183390a120fc437a824881c72b3c10b8a4a80c312fc21e8fcd037a3ff485e8ed50e66079c071875f0ed63f6444086af06a619642e990390116004c07890d30dd216bc03042139602085c52d4067839e118420387f900ce10f452d8add0a622c7a033c4eb20ca411c7358fdf039614ac5348b5d1fb2413c033806e839f2d8c0e740518ada0d7c2b286f10ca20142101c12d1dc2103ca9d406180c224720fec6570e9507ee33d915c83e726ec16f41f19b4e25220f7c20506f507b601d8b5483d316cc3f541e58d9627fa0f0c70307c5074e11c879a838702c45a64199872a321a0b1c67304d504860e981c316e602f40e1812124162bda090c199161a2c1c584850903a604842cf8b0b14f24604589412183a63be455d812115ca23dc3ed8b1115a20a84589412195a2074c05e8163017a070c0908b11162617ec58486db0672074c5868015240614a45838b0b0f0629e4284875083a7070c24a81d306be070a0e9c199161a293c57b8217038601ac60a8b128387070c1328b130ce62c54058806b102d070e58a8041017906ce33d8ff48333000405e41539c9a068a017ce8f005e0486a61955d0cba0fcc36f402f805e04841b0884702a606642498bef19521b6c0178a251636142436e94d91fde0dc40b58205036618a43118273050a19ba0d9cb1b15da1be45ce86cb080e27e4a4c85f51db906660cc8b1b03661b5c36c8bda83672bb45ce81b30bf62cfa0d9cb270df214244a994f1080e1ef450d8628833300bc090849306c1054e586802f02420d840e18b9d0366124c58d8b3d0b5253640b986af0332101c36c815283871c3410694430d2906662d486af080e066459341b3805e04841b09311073206cc314862304ca09cc35d860523ca47ec0b0856502d62c6c7f785a9000e2e04294886715da258493687bd1042070c5f7839b1889070e57e953507362f6a0d9c407073200bc090836109263a3c7f78b1b0b5206cc5f78cc719520ce437a86db238e142440f94990f8e17d479b41b395fa054c36c833907363c6c576838d033232ac54d86f50bf6110454c94988333403421e806b18ea06462fd895282a72f6c5f58a7e8243019424a8b40805f4c440a9865106be0484197936f005d05fe00d84dd065e0e4449e81991d4a353a0a9d4ed050e13749278e2500f500be0a986d3005d054ea76828709ba403c5a9402f850e0cbca7689d104e61374988900f07222fa419089c3061e00bc06b8b430452551c49e85a7187e1d647384121a6220cbc80780b517d201ec9858c10822b2f9457640e18ce619b206ec70311a5033e132887a81972f4c5ec40c3a986197423a83f30dbe557203dc391065e3b3c143405f98324f1202aca630b3601543cf811529460384a0181b3081a06440cd807b0d6605fa02ac05501c2500c7ac815280ab00042de87150186122c35e8997040a045407081c32a4e0eec18882ed28862dfc065856929465094a13859b0b2227645da94030b9615c405e81d317260e540328b4b144e1244275913f0de609e402a81e107560794090805f01ba0e9406790de83cb41341d28f3283c33df45d241d389161af44cb859b038a43920e1c0e10b7a1c5424586bd132e08140e181a1005e166c2de86bd0b22500c0d9849e8387)) (q (ReplayFast.packedGroup 6 0x189461140458dba1b3c05080b10dca21f43df93c517ca0112050c825032e1f0c3d882cf14bd025e053893d0d660f7c19987050b3e028436e86bb02aa056404b826504ee188c2038ae114be2c8c19c8d0e832f4f14246834e812f1aec31286dd1846025a0c1c5c50b8e23a20acc6b3229105568ac80a707be1b843598e4f127a02c40a582771f7a3014a8f84a50836037489690c51fae400c7a790d681bb1af4a13893a814f0294ab283d9014d0296ab286bd07ba0f6c07e80a501ba0cac60281550e2a16643458c5081c32cbc52f8b23025a038206ec0a507ba0f6c07e86dd01ba056405082770296308c4f08f3a82ab17144d440dd81fa559435e83c5133e317c47440a587b60f74ab28b4f014a16a438a95650d163bfa056cb39168216ac59740a587ba084436e86cf02b2029405680dd16722b840aa818316460fc43ae8a5e83071b7406e8ae107ba056456586cf042202940568b3902aa4fcc5a385112aa6278452f8827030606043d08af482ab1b7457085110dee1ef40aa8bec81c3425c1a740dd8d9e1b741ee821102b202943338ad907ba056436782110dba0294441866716762b0c59886f7008209940d940ad8dba1b845a58b3d06ae2cd2052cb250dee2cbc7a28abe813b446c3199104812f27847a040878d0623540438419133e062477f85c701b9021e38a85c50b8e2442042d55b0aee0e2c8b3408389b62a02040d58104cd01fe6388c7f081231da02fc09700be0ef4032405f80be025c8b588e480bf029443e805f01c201fc180890d10b61eb4040808527c61f74497407f8f9e1de403f8883012d01fe04b807f0106021c0408085015a276ca0088cf0b3e065ca6b8cf10f3a1ae46ac8d5109c20b2473f809d05ae2152070c87d1052216c04b8883010602145068a3322e21aac07040ad9d02260a02fc05f015a06dc0dc81c7012e010400081d305ae01ea0e9c6cb29ae06d40e98bbc836b16040da41d3812e02c436594d7010e02042c38f82838f025c058804100fe020c040868313864c8c0cf8f2683730cbc0008876836f21f404b804104ca20a43df8083010e4f144ab92790af503c600085a6815b025c60980ad02120102056c0970162021c04290d480bf21f43e78e810f7e025c02f8938814b025c43d8265012e29bc49f4097812e074c477409781e2237c0e38081010a029410882171212025c3be87b100021f744864097838e020c0408279038e025c041808100aa02b2052c1c7010602040db88e50ef6476c535877b23b623940e380a507e24fcc47d8d5b121903c605284930106021c0dc877b0eee476c8f581ef01e2025c46589cf025a408c4ab41b9812e06e445641efa79215ec28889c8837323ec0418081280102b60dc8123015903c607881d3010602040e381fb03de25ac1c691591332500409682fc83df071c11b80a527b2085c3c0877f10861fa41e1839903dd08de052805503f6071c0418081046e1f143bf9401163629d40dc423780aa408c1f88a75163507ee02a895b014a03c436481fb0b3a163c49c41fb838e074c49f894b27b204b43bd8819283e25420e3c09700fe1f6c0438085046e44d446b40f1812e1be40788e810fa21f5c8ed81c711821bf445993c5118a099440c85091766471c2fa8613080e189c46741c784d6048c23880a481e302940788a7504d503c60e38083010201540788b1a838f071c0528083010a4f643bb925906da0e649ec8781108607be4f88fee838f029404b81d30106020445b8e810faa1dfca0081b914ea2662078cc1b1d01029604b88db03a626840528a2b27b21e0452286f52739029605280551439029604b88db010602042b880a510621e040dc81b702460844056940113cd02b62d08a110abe0c74a3787f9093a17b474c8bbc814b020c0438a030a2215ea04bc91903f6025c00a86c90dba0294ac285d1093d029604b86dd0106021c04280a504fe4092052c097014a1b240e281c70e09029636e80870102021413f8f56812f021c0408085012e097405680a501e23d5c5de8fef295e418c01682b881e35614052825d012e1b2407887ff0dba3fbc0f7841281e30294056825d237e2ed2052c0ad04ba025c0418081010a0294103820d177a3c648df91ee814b0974056809708761b743648bbd241e50cc3d5802d0d8e17240408087010a3d5c06a84e909ca15540528236815b025c040808701e202147ab82ad177a004c0c7825d170102967bb82911e99025e12e8097014a480c0418085015a097c61a897e84bf020c0439468815b020c0428c3512ed029604b8083010e02944c18a0d1d021f54901882f2792276a052c09704be4c4436e8083010e0214ac387a52049025e12f83630dba025c1ca82bb0d920294056807f0106021c04280e703f2561c9429025202a0b4c813874f07720a24817425f838e503a0fdc5a3281e1f9c27e856b179a0e3c3ef827503f64c2412f42758106021c491891f1d021f5441793c900aa249a12fc38f12e225ec0418081046e202421e8f7b038a40da0fdc083010a430c13680011219074e0e989190ad630ba0e9c1d303f6097c48c426b94623a0212fcc2f00fe0d7c2b6856504be27b44d689cf097625fc74087d11032180212fc07f06be30bc2b6856504be20c43eb8e810976097c415882312ee25ec4b885ab2a6a22d411b425f8106021c9e491611391) (q (ReplayFast.packedGroup 6 0x3bdc0498563090d024e34881010e221c3c1068307187e43342e4403f812600fc0318047224e005e3a3889d0c0e005a049c13b0125005e31280170c45024e0b280ab0126075a055d35d01e64e7c31440938002018c09a81490e8e127c4928b6702ca04fc049803f1802049c05581a9028605d447093e8824f169428d8597138207146c493a6807f011c09a874700c6052424f8165012600fc2ce851b22b2165c7118061072e0dd4213954d03c900fe0008063029224943498687026a1d1c24f91af02ca04fc12d81691696024c33e81270e8e018c0a4849f0002249412d81690d262d9c01f84b1034a4c1c09c8d890c52181c8ea8c1d06b105a60588bac812702248668e9f01263bcc02041658002018c0a489250d261a1c09a80470436433474f831f0156061c22b414fa60e238431441498d160772049c08b03ae024a09fc04706c204d639280638dc2011c03286bb2a5e00043a3862508a6018c05b4127961231fc2fd807e816f1b8436e8b4b06c2392408780050e0e028e056809c80c71aeca9786e10e8e114c31281790c461b740238065169643348ac8061006609441b091c10afa043a030c2c700c1011e39680630846108405b86bd0d7e1aec312810917c2028c023859d22b21f240938fbd07fd028e3128001260e1aa409c4047816e1aec31286e1000208aca3b872d00c61afc0848be104ca108c90a86dd0d9e1af421380a30d963ef40d3825f008e2c5410f84b10a7a058409f40478e5a097c5a581a70456011c90a8c9502a204d429f853d0292043c5118e3e82930594775937d015e02c40854135826a04fc2a18177122a0f444f1413f8e5a4854a84853902e23bac5268e151c4e0484085846504b904d60bd81750a72493c2ab89e2816f018c09f872d08421b2c02381350b3a45643e4866329ae049c0c083ff033623a405b86950bea188433e80410dde2d345658af50f1e0dba09ac13507621b2c0318427027e00042118169008e1f6c1158135076a088c0a783330d2a19f439681a5242a028c7db8625008217d4377814902cd053e199869b01f614fc29e8eeb029d088e06b899f03bb1954349413580c60004023813f0842109c36587110e261a2c2e4820b1f6e1894303866f026a001a023c08b008d05a60a380bb019243345e58c7c828f33e434a869b0d1a324209fc42300021b2c36081690a3e14d41fb85332a8e033409f83cd18f904fe53e81771dd628bc3894127a7520f2c60240b788421f242ce8cb90cc60474aa883fe80c71cb436580630b3a146c71194d7199212e435340b380a63eda031c6290c461b0430388690a8a159405b80b3027e18a400081dd0d162f2c341822b2172051c7cb906d076a3244311872d298603ec303886911d217d44ba82651c7a1b2c031870d034a19f40938261016221c40b3413f800208ac059868b2172051c7cb80b7076a23a434d40b783ba000438980b30e5a088c3488af1027e18a431180b70c0e21a2111c001045642e4059868b028e3e5c05a80010456530c0ee8713236a02cc34590b9028e3e5c3659459044618a41328fbd2426188c25f86c10ee215142b28261962a07c412fc0b104b9088e976862883bb1aec311414797c21afc0ee40b3800208ac85c80b307622052093c39903e2088c1de82371696051c597843d1672049c12f8ec11d9a386212fc43d04be00dc01e8f7084bf10f412f806f172e2e82093d0df1eba12b487140b38c461aec38780b30e220ed4093800104561cb48da874f187e0f3c1d38cec84bf10f42d58ed321d201bc85d410b96722d34597810b11462d0212ec223046f2f945328fb08457034406a83b30d1a52da0fdc287144653b20f7c6cb04dd07b68e295a3068d036e6ca8b6480bf017c06d41d380be07b20e3c05f064506de02f871a835b017c4204197835a28b20c1ce49045505565398e94814b029c22c80a502aa1b7436487cb060e065c3b98493147e48f20aacb3503062b0405381b70bee06e456b40a583064adc05381550cae0294307827708b212a4846843d1649055659a80a58dba479405294d50d0e0a2c34c40a582aa0292061c6d7018506e633c826d29224f12052c0a7036e060c95b81c7077202940dc41c7814e06dc0c192b70c1e09dc5b6920b08b212a48219077211a41fc1df8c41087a30da0dcd55f166d06de32b8b34836708141038fee83072d5c0c141978dba53543438bc08307029c0c18155164a2cc40fe8b34814b46940524183920a060c7778c650307029c307849308b2060c5ab8c948307116421486c916ae264c0bf80bb020203fc07d80f50fb63e045c08e55092a05ac1af83bb0b1e169c85b942503ad05fe2828bf11c3d055615294d4814f029c0aa4159a50254920aac155135e31c43ed94d918da15946378c53177e2c2419c85090ce63c2a0aace8f1671052e98882611f2a0ca434a40a78296029c020826514de2efa0a6c5250d962dbc196414b80ca029c09e887b02120994058890f17c21bac43e87bf014904fe20c8683027a2f2c38185a707be54bc35d8c7c827b1064341813d201e53b4143931116a605fc4e140a7910602c443d826529fe2f9a052d3c5027d028605082c1058a368a050cd71057e35ca04bc1a3029a011636e80a52aca1aec35980a7127a0f7c18c833303061c54382899f0b3e025c2ce8161041e067402282650296) (ReplayFast.packedGroup 6 0x43e580b30e2a1c4c345932b016d02ce1c6958102f2188c3128001236a02ac4ea8385083e0b445f440ab8106081c455409981321b2c2c786c30d7602aca8985830e2502ae35d838d0d8645ec05486630c0a1b0429483b90e1a22a412c869b033e09c44e840a98d2a1c445e3870e813307e4988923d0c46026434386888133188c203862504ca14a41c69159008e00d4047d4d9010f016c7fc80c114a500d60328034810b099411c80851762329c5ff408586722c143958af480df459c2e4406b9e4a3e5400e923b049101868078287192a07ea023c391201e00040238061127a011409e814680c3011c1d8806a808f403c05483b1050e403c02380010d9646c439680a90456018491a87b70ff20552023c06f050e0004115832f201e011c4f18234808f403c000822b076a05b47948047000201ea037c6cb01e246c2035d00f07660ed40b686cb23620c042948287008e018619789e503b1011e74a9235048d01065c88191174d0026037804100ca002420380470002003401a94d900b6013c0308509002a01aa037c047165601040328b2f00020024203800d12022b5458b8b2d157e2bec5be83390bf619f478d830514a60054574406b823e0302030cf43000201441108509173a2cfc5308b3c809f000456a805115b10106905804703e200242038e9d001a00d4058804104ca04245f08f43046d00d65a58b2f15c22c8c5a683390dea0642012c14901ae267c34a83070e21002602386292426188c35d8ef7292e3ef4337804f0d961b04059814904ca01ac0068001004a002422c8e55097e15bc64a924f092a0d7c0e78d1d013100260128629292e188c7de866f009e1b2c36086bb016605240848e9d001a000401a8009011e018438981df040e0e22030c6230d7600340128001006a052436586290d8202cca4b8fbd0cde013c004808f17160ee40308c630241018631486230d76011c9098ef700d612240904009802a00fc004844e807f1c4c63e8a3a806b0484000802504563a74314810917c20ef431186bb029243b4a4b8fbd0cde013c01a86cb0d8202cc909826500d60184023800d175614046318bb91796020c100820b0e22075c3488a4d03ae389c773806f23f6341405880e0804b011c31492130c461aec77b94971f7a19bc36586c1029204240358e9d001a0004042802517c23ed410e803f024214040c4892a807f116472a89250ade0d7c0f04025810a188c35d814921da011c31492131dee525c36586c1016609940358001001a009401f8505249e479409081cf010e026604c80ab018300040288a5681570004071834d00b502665298afb042e2c9a043c1cf0c461aec8f28629292e3ef4337804f0d9606ac31a81d717120604357808715d22cb47848abe810f0004314826500a22b0c59f8aed08920b2a042c6230d76011c31492131dee01ac24484bf024101ae03586230d760262035d18716ce1a6c34980f911c21a2c19a8bcb2aca0214035808707aa0112035ce9d230e2d9c34d80f9066a021435d862502122f8413286930e0e1a2c5e595651b1208a447090b521da116433e8319080e0034aba806b008e000405380ab02ba083c0c080c116961ab406d80dd196a274c64f40dd8bf604aa06dcccb17420b2c57640c181620902055ce9d230e2d9c34d80f9066a021435d862502122f8400681310d261a2c5e595651b1208a485a957500d61d7466081a70f26186c52f4085a30e1a6c5b386930d1603e419a8bcb2aca36244708477083e012c20395751d3a003400087130312082c04280ab0c4a0104963800702460892055cfbd0299026636586290c461b04744406b800215bc24180791d0a18a2031c17323c9018669680470525016e0008b1b00a22c5a023c1cd0fb50096747836100ca00349448b4b008e009435e86bf0d76188c0bc862502624cac08480dd021e1c1c2cc8ba30b223f843818fff0702229a012ce8f00ca4a241b08b4b12362cbc0239549001a1c44389867d0d1a171c631869b0156362411e8407083e1094995802500b621bc1f489fd2b160e8202dc7130e221a342e38c6309de003400080150686016c0ba81ef1fc2392a02dd42702a253d401689de808f0e6403280012a92246c023805b1711011e1b0800d28821a5434d870d133e01a49828f1d040a16542cc859f0d823304543403f801a00043658a3d0ade00fc02080b11f7a243c12b8fb722ae2fe4027913d095a3e3201fc001007e00342b78a3d0fb62bac3659549008e1c44389868d133e16a4030869b015636245508e1b18ba2c2463b850924b60264a4540618e2616a4aa484eb249e03ec030806b01d1018638985a92a9215bc72a80db0c6a21bc1194047aa9200fc2b78399008e030403086950d361c34275924f01f62e8c0318e5501b747140a880da80c731745848c2918ee0a045474061863242246c48aa11c36460c6144047a8822fa201fc0bf21162fa2006c00d053e525c05a800d807e018c02380010d961d1c5f480bb0216146c8ac80171c46109c030866f001a00ca085c03f00021a543438135024e01045a5810b0dae2cba093c03f0d3600045f480fb00c604d402386cb1f7a243c09386211dae1a844964127807e243c7de804700c6000434d8af117d202fc05d86230d82181c09b866f299a068c38193d706e100fe03180010e8e052401f94cb0846)))) (q (q (ReplayFast.packedGroup 6 0x17dc2fd8ccc802f011400486dd002d011602286dd168d011602283390dba1b845a585f70d9e2cbc5918509009a2bd437c94aa809b1b745918b2f06721b743708b4b0bee1b3c20b81951c8e3c6c52f86f7042a029a022c6dd15c100d600b8008805f1b144789563198900b61d8928125ae08ec62c83b1005a0e2c022402d87624b5c11d8231047e4a0401a86bf17c23a843dc81a301ae00b44f1802f056500d61d892d70716556c388850d013d00860108047006900863c88020807f472c375402f933e4fb2010c02f0042220c27f80cf01621b9443e87bf007d0086447804d004221ec02d83b125ae0cbc9f6893d02b21a2c34e805080b70ec41c589e3065e14040ac808080a3465c2bb8e4d012e4d0a026c88f07220a1c7c7832f29da07e426e8033009a24f45a9850310f61fcc87d404d911e53b40fc83911f1e1a7403040338762250ca92815916f500be3e583b11f2e1a1c34786e110f6223c91a8391065e4fb473c824a804300842d48033005e015443d80b104ca00d444183c1022a47243728211110a24f441f870d025d00fe9368a6f175d00d6017888e8043220c017803f030213b401a80b110f60994a7f8bf714e22f443398020807f00cc01788830a5a02c401f86cf10f6099402686e6807f00cc441802f0e260e64058887b007e0994026d4ff0ce62fda01fc52d0dfa1f5c058845107522eba01ac59f0362164a019c02f111e0e2c1d891e9008a556c2e385c50e220c9ca91823b031100be0238008800f00240008047009a1aec8f2802b000e00bc2b68c9506e100be0198035005e18a498883952406032a017c04d0d76479401780470aca1a6c18c805a806b013435d91fa806700cc34d82dd009a001c35d86f123ca011c0b58c6a8067013435d80330d360b6caa391e5000215942d34033809a1aec3608529006a00ac0a590fb0662001c01f808b0066066c0124035809a1aec36186c10d961c0c01a85490b26164459486930d36138c0d988a8809b01343118395080e536431282650926021a026c04d0056188c74781790d9610ac36e89f8809b01348728724809b188c29c94d880671814988827100662f74314402f805600040174017800e4c4400b94d50525005e0238361000a005c0328007000253545a5804d015a446c04e8631108e44740f98d4c809b00ac0238001002e14a4042403f84b2473c2cc4017808e00ac1b08065000e4c44000955d0c4a2d2c14986c10d761814002871306e23bdc10282590145001e330802b029600d400380170c4a3f6c17186bb029222a200bc007006a551c0fc801701120b7434d8c63106d005e0038001007e005c2e484db01bd005e01580352a8e005c02380010d9614a42bf86c70dba021201fc02b029600d41738331000e4c4414981f9002e011c00086bb0c42052401285c916a24334294949b0002090c0138e35007e1a441dd8710807f1b2c1fe80010d261c340428e8f03d2251a003c02b2622052c01a9547002e011c06280d30b8e0804103820b041a47b4032804d04e60144173803f0d76181431080a9000e1a4411e94d902d6125201fd311008e00043658623265602dc5fc86c71786227c01f85a680a3551c02382dd0d3620dc74b8e8f13860d8461d8a86809b082c05f93110c4a18a4948860517ba4eec0ea8006806b00ac0008703072a052c02686250c521b0435d80350ff20b941988691009e03140544035809a189435d8001008e1c0caae86290d8218149a98407072a1a4c34d867d06320cc402780c50b8e0144aba814f016a00d2028c04700ca18942fa800100a2124c14f8361165e12c403f4051800218a4203955d0056011c01a94d900b600ba027c14925ce0092026c2db0d36136c0378603012a1b2c00b86bb25fe011c31080010d2a1c341ca802b17e203ec042812129b200bc3578051009e2d84026406f85b61a5400b86cb0c4601bc38386c680df0b6c34d8c4d080e026402383950d2a09cc13293110002227c6048efd0d0e0a4404a8065011e01ba04cc00105b61a543868047072a1a6c75384db05c20994015814b0e064c4404580c5018e072c2e48687219a3aa414881110d82188c203918729360d8404380ae802f005c361862505b61a6c3818623144e00ac04a93110d8a00041a3811d0b2e2bc204ac3950056011c0008e8f010b0194042401783f2026c48b80950056005c36182550c4902563618623008e55d406683610131005e361862301361afc0fc891700560254059801703d902ce36186232a8e05dc29c81ec812b07e435f8149008e3a3c4e1809506c2044c1008174813700ac9888027068d026636189c302260464543406f86c215bc04d8b4a80b70144027804d00b64444529404d80a22bea015c38d008e000436581f90b1e019404c802b0bea1b0c35d860522f60524054867d009a1c4c1dc869f012a22a434d8c9101ea0bac1738271284a01bc901849302ce0d840568d0880df000409985a6809b0e34000806e805702640238065000202cc1dc802b0e1605242e4402b808e019404c80b3077205e431186250d9607e41c693110002535406081490e1e00ac3488e130e9e025407a82e712161b1c44f9394805753543118001008e019404c8625016603040a483b902f21a6c45480db00560134249842a81b747ec02640c1816e1c248c486928167188c31281f9008e) (q (ReplayFast.packedGroup 6 0x1b601f84590d961b24178822f06ee0aec39d87bb064a0ef4032807280d301bc6da80af1b5d017e0088207007e033c0458e2880bb18cc0be403d807200f401b8d2129e6340a020c6cd007e028c27e801100de1b2c35987010d92013440287db03b60a5c5a5801d04a20b8c95780a116be2e1c5d28ba70672105c37a804080871b2c364808e801f01bc007803f15721a6a007c011007e11640378043014611cc34a870d001e37346d78d3f287e03940e58fd900ee364c39d83130f76245c44b8d64801f010c01f806f00ba34e400886950e1a36b401e845900ea1ccc3af923700be362c9d1800f1121017601e8011007e01bc34a870d08b20394038873b0086028c02e805f80de061434a405d8f7601bc34a803f0a02004402e8d9f1b22072c44b805f1ac1017601e803f08b201bc365822f05760174014801904fa229202ec7bb01ca0bc419283bd00de1a5401f85010022017444b8fd91a5e017e100899e80bb1b241b08dba809f365c2538d98808701bc34d8011041600fc37f86b30d6e140427e804e807f02dc008803f0112010c9a58ddc80870044037878d0bba1a6a01fc121002216a436586c90d9a10a404d8eab008611a422f87d91bca177401f860a8087048436586cd08523aac00886c9016617742b740118d961b3405a80110242010c02e84291d5501760218011024202d404f8c4d0145010e00886cb0d9a10a405180bd0022010c05a80890d921b342b7806900ba13349aa8dd880bb05c46b2806909f6140c0378daf00ba01b46f18de10396017c6e6831501ae08146aa871f1bb215cc616816b1a4101b60f5806f1b5e039436582f503a602446bc406980da0482021c011016a381c09086cb0d9a11ac0654011817a02d402e80a300de1164280806908f211fc34a80111b72377c6f58e0701ca00f41f393af03961ccc39a873b0e6e1d7c3dd88570c56010c6a3816b02e234a46b681070432079c44b90e1036e374c36d854f048a0d0418a829118c6367410282f1049e35745ef87511129010e0378db90182374c44b815b1ad90046037869508fe11e422c816102d605c406680e5008621b40e587390e761eec42b862b002235046918d67112e373c18a8c63040a065c6ab401190da1cdc39980e500ba13444f580111a6634bc0f58ab1052e34da021c6ff0e0237b46f08d4900860cfa066c06f1b5e36c469c8d1b008713442a8804280d301a40668459016a01740378e031b6e37446f380e505e607dc26881ad0e6621b2067c06f0d2901a670280cd014613e42808459016a01bc0e58695260a01a46a28e031ad6379c60580110e65033605a80a308e603346ee8e0500de1a5418a81cb18c6078c1028db70dfe1adc2c991bd007a01bc34a8e031be613340e381851b35033635987128183526c98240bd816a028c05e8dc7019a358c0608dc50a0201bc6d5805d08f21a546e48dbf03961344982805f1b75030605a86cb0d9a0302066c1c9017b02f46e340cb8852377a05ecd3b016a028c06585511b8a36fc23c8c4d0179032e05180b501961b243668dc50ade11e423f8dbf156e36f2065c6cb0d9a13f4060c429017b04844fa8dbc816b339467480b519aa07d405180b708b211e423f8ce319c21544268935b0fee46ac7688a3919a502de36686c90d9610a40428ce0816b337c0b08ce48167375c6ed846319c102be2538db2814701bc34d40a180de028467e8cf5057a33ea04cc0ff136d025e3198b4a81230b7c8d7405780ae1b2c36694b080ff3fd4570406f80de0264364810d01622b2a037c07f012201bc41c8cea812301bc03f86b50d660244a988ceb003e4642048c09100fe51646f68691012d0246037807f0d961b24048836713090246037807f0d961ad435986c90c9650840488ceb0162043413b8c2319b5024607c807d003e1912037c0a300fe1ad4359806f268a3e040188691051e192a037c10d0d9a01fc36486cb085209dc03780910eea21ec61140a380fe048436586cd085201b6036809b0381026636582bb04ee026204fcddd08d6381204dc09b0f4e338a04dc45d08ca3382037c07f0242026c7008d111d3654f4675898100dd026e03f81210d961b240588c2319ea35fc74d8b9a81330aec03f86c90d9a1b2c214887b18461bcc6bc409782421b2c3668e0108b6283a044c6cb0d921b34042c04d0de501fe03f87010d7245ec0448019011a00a4a4a816e80ff0134042804d00fe1b2c364810d04ee308c6bd87db0d922d2c9448eca810b0434042407f809a1bfc36586b30d9201fc08683331c8609dc6118149179602a43ed8713236635dc0c28d311ade0d54570407f80fe040407993550d961b240868277184635fc6be84ab19e901fe03f8b770d66035c18383090e2101fe5bb80d500fd025636586c904ee03b2047c04d1845021e07e8242810b1b2c3648c2680ff21e4796406f88d23782030c06100de183c03f80bd0102105400b808506be2a7445a85b7155d02160828ff915e6099436a895c80ff01fc040c04d169901fe419806080df0184026920b193d0186590806f0386018437d804d002e01bc6658c4f1566085c30c87e510760f0c1cc89f10e2501be307801723f602f452e8b3f04062c0a030c0610f86476c425841706150186030812d14b901868118ade80b70e545b4874e80a301345914017802e01360108064808b) (ReplayFast.packedGroup 6 0x7f40584023806a013433b803f011e008c00080a50142028c49b839b0586037201fc04d0cee00fc8ed8269014900fe93680a480431a1c0108694806741c479e82bf20e90086370802123f60c643e583990fb6020437a86732a82460c05940258bf206f2010c7cb29aa008447f934080431a1c00080bb019214143494003802e1c4a000c021002e2d5c000804d00aa004404085f9092e033c001870f0b5215d44158849004a04843218f511e060362012c05500222d5c0408021019e005c001870f0b520224a308001009a009441a8050804b13f40e58bc50d320c1c27b400396ae015400880810042005c24b80cf01120004026867d0d0e1c3421b80d910ba2124321812109fa15a4001402180aa00445ab8001009a1684010867d0d1a1a1c06c80810bee125c21b885d1092190c090895f0ab616a4383834b016a046a010cb570102008402a8011092e2d5c000804d00661b8406c905d004900ce02a801116ae1c4401f80331b964e2c6fb403381b2125c019403f8e220154391946100222d5c00089f7009a0484208849704ee023c8418ebb267621340279087101a10b40b1804b08c639f2010c05500222d5c04084970002013402087110042372c090803f08223c0c4da404196ae1b8401f895f054637dc2e080db115100fe06c803380020134012c12123e63df2001c0030e1d006e0108023071a00fc012808100560ee4901803305c60ba419e8e0d1dea006c0d74033871a4564901804d04ca00cc36286bf068a010420384110242158c038854480670e3402e4025871a00fc01982e306623f6c0124033807e00cc0108399004609941dc8017010200ac04b86f5008e0e340118065173e0544039827b06c2014c024817480cb0d140c94047809a1f8c023405d82a60e1a023c047163500961dc8017004900fe01f833106f20e3402e812108321a7a02ec0810056013420889b508b23c0c1b3404795f2161404f40418bf219c437a930c807f0204015804d0bf219c414c80811e0a2d6a01ec4970021004e16b827b00a6004a019c03d006601041c6830d21f6145c34d4033807a0e340328011000201342dc87430532020434d84eb09fa021434a867d13ae00cc430403d80020e341dc80471f1e22a2010c39903fe008401e838d006e017401f85b9022e176c00b870e80bb0e3418c82110046021c01580e7017a025c86380a2808f51842dc8016807b00840ff80232885008601183610d3607fc011802101fe090c1ca94ad0c761a52010c69b004203dc27e84fb01324bb41728dfb1c19008634d84fd09f617a434a81210c76565401040238722008c02e900f065e0a1ca7690fb09f6140c18780d7045a05140354033901a058a011c32f0d3600cc0238023010a01341978081013617e4a76807b17d219f414c80f50cd2370c3db4033872216e4197869b0066008c19783b100f62fa43f980f50f6d00ce49e802304760cbc5f44023a9da0cbc34d8391201e0cbc27c850116a624f40118a6700d60aac0194023872200f401181d116f642da026c04d168d0226026808880ff013403f4045809a0112056c04d01590376026823881b7013448d40d9809a2d2a067c04d0d59033602688868197013422640c1809a16b205ec04d2aed02de0268968816b013450240b3809a268a058c04d17c502be0268934814f01345f940a5809a2bd2051c04d160902860268ae0813f013454b409b809a011c45f4097809a22fa04ac1212a1a1a443f5401385ce004c0eb409187623a4a044c7cb0e261c445a585a90cfa282a03bc00704ed01d606b89a50af1007e00f83470a4a00e2027c51d0c12013a007c00f094501ce0078b6e80e3003c06c406f801e26c2036c00f07f101a6007863880cb003c730405f801e185202ec00f0865015e0078930809f003c3294043801e27e2020c00f105900fe007918c807b003c3824039801e1b1a00fc01d003e1832010cf13222d004601c8011167201940108b38807719e40944039809a029459c4037801e163a008c0071665003e0078011006e00e40b9872f009a028c23d803a806f00e4007806f006e013403786cb0e021b2401e8d810076308c4ee82e2807b00e4007847b014500ee6cd8e050d6a1acc3648de70c9e025a01cc00f00de1c0401d824d007100eea59800e8073003c008817300863602008c00f00de00446e28037890a1a6a008c0110d921b342b78dc480231b2c36486cd014613f40908dc9085236f405887d8801f00dc01f800f0d6a1acc020864f08b200442d4806f0dfe1ae438086c90d9a1adc05184fd100a00e41c1804d0e2200ec5a5840b0cfa1a342cb8917014e0f7c01e8a0b07d100f601c86b30d92003c35a80410c9e01345a58dcf1b2218cc6ea403b8072004401f80a309fa201428086b30e2204945dd4039802200fc05184fd100a140426d803700de1bfc36586b30e021b2435b820d0c7e26942e4804d0b2e44fc0188361171a025201bc01102ae00dc045803f002201bc34d86950a020c3c0414037801e1ad435980410c9e1b2401b8ce319ba017467540378e021ae400880cf0e1a0e0401e80a30116004401f850101060bb46a1847f040e116403786cb0e02015c5c68037187202844be8db6806f00e401b803b19ea53cc68c403d8e021ae40208011019e1c341c08207030201bc01e805f2a3601a4036804f1b25))) (q (ReplayFast.packedGroup 6 0x48432b80810dea03048054019800e3bba00ac007002a1a4c007c0210d16003a00ac02100121b7400b800d003e001c5b386930d361a2c6c480150716422a00ac0090e1219f400a8007002e003436e80c1009a020435f802110a20e04018829913ae21744248019080e023c0664019890e025200ac0010012005c35f86bd000e00540108d150032505c2a2870305fe1a4c0188d4c803b47943788e8f005200ba004cb8b000e052434d8033224e422c6c48001000e00545c5869b006600b40048a1500520072019c0070d362e2c1d887a12ab60ccc96b80aa805b002413b800123ce00b4047836101ba40fa016c0211d1e2b32014c4931d1e10a2013c02522ce267a012c70f0e260ee44cf401380c60d82007c64903760482003c00700424a22003c0210002003c1dc8007071a00ac0098b8f00be10fc0c78c95066e1afc1c28711053219f4747801b8102004600886f701b2013402281f1019e40d44eb4013800e0e3400783b901a600040098c9500361a4404987150d7e459a00dc38d077200ac05f80210d2a3c9433e8299004a3fbc00d40258cfa00843838561003703640408045012e2d6a009c001001e0ee40038037002e1c4c2e385a6800f009424980250dba1bc48f2816b001e0ee40128fef0b8e006c34a81b31c961b7401080d323ca4e441048b6d02b2000400a8013000e004437b8fef0b521b748f284eb000215b401388eb296a1e5408193f11f2220ec5528b82804f09dc0908027039e1abc01c80e31cea0d5471d402784ee004437b87f90d4a34940368a4914b20cdc01d40258012007604086f50182023c03f401b801e0ee43488715018a02a435f80bf01a2006a009c00f077202fc06880c500261a4405487150d7e006e04183891d4202e2009c00f0772004c36e91e50a2a3fba009c009001e00041dc80d100361c0c00e889b033a081c0098e5e8037325423d848509020ee405f80d1018a1e7c250801300321c4c041838900f2101200cc6bd0a82005a009c08102b203449f2808f06c2032c83c400f8002003c06380d50d1a2e2c1db91ef0d76005c38a85c9010216744c98027006e54bc009868d076e1c548f78001060603bc13b808f06c2062c2ff40139716005c34683b7062e0abc2dd400f8042000400c8c630242009c012802b006e00a45f4869501fe03d407d867d2b1e2a5414c82650026003c06c8081009a195c422400f84ca048401080010dba47943788fef269e006c019802d0b06003a00dc00100be2e02009c03700022fa407a8a9504ca563c14c838d04921a5433e80fb01fe00ac09080210e12006ca1291e50de212a40168013006700f4339803313fa2aa2019caff108900b6090802d085205ac0df402d8a7614e40df402991e61a445ae801b0e29009e1d8802d2a4a278c4744025804e006400080151c7a318c01480070dba4794012803d006601dc5a28865159100f6555856500c1009600393190002005409080210dea00cc01e8aa90e52009201ec007000200540908a590f2a195c97a4033800e4c640008021095209dc019849302420dcc21480391cf5003e0d1916f023a003a019c0eb11d60d74a5a40298032318c090802101b20204004804d0cae023c97a402780020064631802101f6267c5fd8bf1267e05fc38780d90102005c7978bcf0079006600c802380560e347c74019811a022c04890890031007e0e580d90102013405780b70bf606e200cc01900522294132827d000e020405780b70dea19d47fa401d836a1282005c0230dba4794378817300461b74010800700160074000802715de3a3c09084a9003e00ca01cc03908ca117c8424039a10211ac846401f80861a9421795a3003d00ce0bf84be803b008c36e801d23c9009e9058022801f475c01c400b80461b748fd80230dba479401186dd001e198c0008041001647bcac680270de21a640bf835f1711009e4749442803b1594011400b80461594346867d0082008401186dd09520484007801d0cc6001c0008429004e035c14a82770de200fc0b5817306be05c40b0892501ea01645c4826306e61abc02380570356013c708800b009211940818032809f385c1098ac4809338441d5800b08ca0d54857404783ae06fc5248a5914b6030c5294041804600042d88c95007f008c36e86f123ca001c2148021005f12a401f40278046001c21486dd004200040148019004e02ec1a3806902fe048403e84be801f008c36e8021008e0104017800f272501067478022805f011c000802f003a008c36e8663000e0084090817f192a10a44928993249e02ec07d80f500b60b9472a86f102d639340d081bf0081011e01780230dba00840248e8f009e011a017c0230dba001c01092030a3616742d8805712aa164c0178cb8809f003ca86404980464fb434b8329091d011e01180070852008c36e800723ca1bc401fc1731429007601186dd0cc6001c010808d00de09fc3fe87a50a46148428d8227003a094c154803f23de3fbc2e3857f0f5622a40cc933502820b64218869b0332023403a82bb000e00845bd80fb18c604841b981bf163a385a020ca5314a2297452c885314b500fe01186dd00de09fc3d282a9011a094c01f848f0e1a50945c4801d00421ff4113851b0a42001c03384310b2a1c0c2cf806b0d2247ec03e8a14807f1b743318b530f6e03d41434035814e) (q (ReplayFast.packedGroup 3 0x158c4234005800e002401186930d161a6c45483b9066219f45b3802b071a008400b8027004a0cdc05583850532007400d40018012008c00386930d161a6c45483b9066219f45b3802b071a0a1c0108001002e009c0128013066e02ac378838501020a6400840018012001c34d838d0042000401186930d1622a40c18331050e10fc24980d901020d845488e0d000a08f4056804b1a2a233420e818d0139002600380210002002400b86dd001a036402680150032158c090865702e6057c01a86930d361c2441c8ff08033005400480170ac6002400b800d000e008400c8455142a002436e84070042036400b800d009a) (ReplayFast.packedGroup 1 0xb000e002401b80230d261a6c34588a9077200042ce85c70005000600480070d2600ac01b80210002003c0028539142a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38860 : (runProg 6 (evenMask 217) (s38860,get4 s38860 0) p38860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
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
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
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
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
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
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h44 h46 h64 h76 h84 h90 h91 h102 h107 h116 h117 h118 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38860 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R Z7285 u116 116),(R u1 Z4 1)⟩,⟨(R u71 Z740 71),(R Z4614 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),Z5522,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2525 57),(R Z6682 u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3861,Z7539,(R u7 (R u1 Z195 1) 7)⟩,⟨Z928,(R Z4987 u117 117),Z928,Z928⟩,⟨Z1857,(R Z5754 u107 107),Z1857,Z1857⟩,⟨(R Z2848 u56 56),Z6807,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4156 u20 20) u84 84) u107 107),(R Z7749 u28 28),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),(R (R Z5122 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2075 120),(R Z6063 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3206 126),Z6896,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z599,Z4392,Z599,Z599⟩,⟨(R Z1495 u125 125),Z5270,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2323,(R Z6386 u44 44),Z2323,Z2323⟩,⟨Z3458,Z7024,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3716,Z7332,(R u65 Z25 65)⟩,⟨(R Z783 u12 12),Z4654,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1746,Z5588,Z1746,Z1746⟩,⟨Z2596,Z6728,Z2596,Z2596⟩⟩,⟨⟨(R Z297 u102 102),Z3923,(R Z7590 u28 28),(R Z297 u102 102)⟩,⟨Z1032,(R Z5032 u117 117),Z1032,Z1032⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5789 u107 107),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u57 Z2940 57),Z6831,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z436,Z4200,Z7769,Z436⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R Z5153 u20 20) u84 84) u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2126 121),Z6138,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,Z6924,Z3323,Z3323⟩⟩,⟨⟨Z646,Z4463,Z646,Z646⟩,⟨Z1559,Z5296,Z1559,Z1559⟩,⟨(R u126 Z2386 126),Z6446,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3506,Z7062,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,Z7404,(R u1 Z43 1)⟩,⟨Z804,Z4703,Z804,Z804⟩,⟨Z1782,Z5627,Z1782,Z1782⟩,⟨Z2656,(R Z6754 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z321 71),Z4083,Z7622,(R u71 Z321 71)⟩,⟨Z1082,(R (R Z5065 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1977,(R Z5833 u117 117),Z1977,Z1977⟩,⟨(R u121 Z2961 121),Z6856,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4321 u91 91),(R Z7815 u116 116),(R Z491 u90 90)⟩,⟨(R u57 Z1250 57),(R (R Z5176 u20 20) u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2183,Z6206,Z2183,Z2183⟩,⟨Z3373,(R Z6955 u44 44),Z3373,Z3373⟩⟩,⟨⟨Z683,Z4505,Z683,Z683⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5447 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2435 127),(R Z6546 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3566,Z7147,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3808,Z7469,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z856 65),Z4927,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1824,(R Z5673 u107 107),Z1824,Z1824⟩,⟨Z2729,Z6781,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4124 u20 20) u84 84),(R Z7708 u44 44),(R u7 Z338 7)⟩,⟨Z1119,(R (R (R Z5100 u20 20) u84 84) u91 91),Z1119,Z1119⟩,⟨(R u71 Z2018 71),Z5998,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6878 u44 44),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4351 u91 91),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5231 u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2282,Z6298,Z2282,Z2282⟩,⟨Z3424,(R Z6993 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z704,(R Z4575 u117 117),Z704,Z704⟩,⟨(R Z1657 u128 128),(R (R (R Z5477 u91 91) u107 107) u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2489,(R Z6622 u116 116),Z2489,Z2489⟩,⟨Z3613,(R Z7200 u116 116),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3674,Z7294,(R u1 Z12 1)⟩,⟨(R u71 Z748 71),Z4625,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u38 Z1713 38),Z5526,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u121 Z2547 121),Z6713,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3866,Z7547,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z940 u20 20),Z4996,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1867 u116 116),Z5762,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2858 120),Z6811,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4163 u20 20) u84 84),(R Z7753 u28 28),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),Z6082,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 Z3255 127),Z6900,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z623,Z4403,Z623,Z623⟩,⟨(R Z1499 u125 125),(R Z5277 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2332,Z6402,Z2332,Z2332⟩,⟨Z3471,(R Z7029 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R Z7351 u116 116),(R u65 Z29 65)⟩,⟨(R u76 Z790 76),Z4666,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1759 u102 102),Z5596,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6733,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z305 7),Z3955,(R Z7594 u28 28),(R u7 Z305 7)⟩,⟨Z1050,Z5042,Z1050,Z1050⟩,⟨(R u38 Z1927 38),(R Z5797 u107 107),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u57 Z2944 57),(R Z6835 u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u26 Z450 26),Z4224,(R Z7778 u44 44),(R u26 Z450 26)⟩,⟨(R u120 Z1212 120),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2145,Z6158,Z2145,Z2145⟩,⟨Z3328,Z6932,Z3328,Z3328⟩⟩,⟨⟨Z651,(R Z4478 u107 107),Z651,Z651⟩,⟨(R Z1577 u63 63),(R Z5421 u91 91),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2401,Z6470,Z2401,Z2401⟩,⟨Z3522,(R Z7072 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,Z7418,(R u65 Z64 65)⟩,⟨(R u1 Z817 1),(R (R Z4904 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,(R Z5639 u117 117),Z1791,Z1791⟩,⟨(R Z2660 u116 116),(R Z6760 u44 44),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4090,(R Z7641 u116 116),(R u71 Z326 71)⟩,⟨Z1095,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1095,Z1095⟩,⟨(R u7 Z1987 7),Z5845,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6860,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4330 u91 91),Z7822,(R Z514 u12 12)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2188,(R Z6226 u116 116),Z2188,Z2188⟩,⟨Z3382,Z6963,Z3382,Z3382⟩⟩,⟨⟨Z689,(R Z4555 u107 107),Z689,Z689⟩,⟨Z1633,(R Z5452 u91 91),Z1633,Z1633⟩,⟨(R Z2449 u107 107),(R (R Z6562 u28 28) u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3572,(R Z7154 u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,(R (R Z7484 u44 44) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u26 Z873 26),(R Z4952 u91 91),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1831,(R Z5678 u107 107),Z1831,Z1831⟩,⟨Z2741,Z6785,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4134 u20 20) u84 84),Z7715,(R u7 Z342 7)⟩,⟨(R Z1127 u118 118),(R (R (R Z5106 u20 20) u84 84) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2023 71),Z6018,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6884,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4364 u91 91),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1469 u30 30),(R Z5238 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u76 Z2286 76),Z6330,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3430,(R (R Z6999 u28 28) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z713 7),Z4584,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R (R Z5484 u91 91) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2498,(R Z6639 u44 44),Z2498,Z2498⟩,⟨Z3618,(R Z7225 u116 116),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,Z7299,(R u1 Z16 1)⟩,⟨Z758,Z4630,Z758,Z758⟩,⟨(R u38 Z1724 38),(R Z5547 u117 117),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2563,Z6717,Z2563,Z2563⟩⟩,⟨⟨Z247,Z3875,(R (R Z7562 u44 44) u116 116),Z247⟩,⟨(R Z966 u84 84),Z5015,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,Z5769,Z1871,Z1871⟩,⟨(R u120 Z2914 120),Z6815,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4170 u20 20) u84 84),(R (R Z7759 u28 28) u44 44),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),(R (R Z5133 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),(R Z6094 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6906,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z629,Z4416,Z629,Z629⟩,⟨(R u126 Z1541 126),(R Z5283 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2342 u125 125),Z6414,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3488,(R Z7049 u44 44),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,Z7367,(R u65 Z33 65)⟩,⟨(R u76 Z796 76),Z4675,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1763 u102 102),Z5612,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2620,Z6743,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z312 7),(R Z4062 u91 91),(R Z7608 u44 44),(R u7 Z312 7)⟩,⟨Z1070,Z5049,Z1070,Z1070⟩,⟨(R u38 Z1936 38),(R (R Z5803 u107 107) u117 117),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R Z6844 u28 28) u44 44),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4240 u117 117),(R Z7799 u44 44),(R Z462 u12 12)⟩,⟨(R u120 Z1224 120),(R (R Z5165 u20 20) u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6178,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3341,Z6937,Z3341,Z3341⟩⟩,⟨⟨Z657,Z4489,Z657,Z657⟩,⟨(R u127 Z1583 127),(R Z5429 u91 91),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2408,Z6506,Z2408,Z2408⟩,⟨Z3531,Z7076,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R Z7442 u116 116),(R u65 Z68 65)⟩,⟨(R u65 Z840 65),(R (R Z4911 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,(R Z5663 u107 107),Z1814,Z1814⟩,⟨(R Z2664 u116 116),Z6764,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4102,Z7668,(R u71 Z330 71)⟩,⟨Z1103,(R (R (R Z5090 u20 20) u84 84) u91 91),Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R Z5915 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R Z6865 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4335 u91 91) u107 107),(R (R Z7828 u44 44) u116 116),(R (R Z545 u91 91) u107 107)⟩,⟨Z1353,(R Z5210 u91 91),Z1353,Z1353⟩,⟨Z2207,Z6246,Z2207,Z2207⟩,⟨Z3388,Z6968,Z3388,Z3388⟩⟩,⟨⟨Z693,Z4560,Z693,Z693⟩,⟨Z1638,(R Z5467 u91 91),Z1638,Z1638⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6586 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3593,(R Z7159 u44 44),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3835,Z7505,(R Z163 u12 12)⟩,⟨Z897,(R Z4960 u91 91),Z897,Z897⟩,⟨(R Z1842 u44 44),Z5685,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u62 Z2777 62),(R Z6789 u44 44),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4140 u20 20) u84 84),(R (R Z7739 u28 28) u116 116),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R (R Z5110 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u38 Z2041 38),Z6038,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6888,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z591 76),Z4375,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1475,(R Z5249 u107 107),Z1475,Z1475⟩,⟨Z2295,Z6354,Z2295,Z2295⟩,⟨Z3446,Z7009,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z720 7),(R Z4594 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1675 1),(R (R Z5490 u91 91) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2505 u128 128),Z6654,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3642,(R (R Z7255 u28 28) u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,Z7309,(R u65 Z20 65)⟩,⟨Z778,(R Z4636 u117 117),Z778,Z778⟩,⟨(R u38 Z1730 38),(R Z5568 u117 117),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2579,Z6724,Z2579,Z2579⟩⟩,⟨⟨Z290,Z3879,(R Z7578 u28 28),Z290⟩,⟨Z1023,(R Z5021 u107 107),Z1023,Z1023⟩,⟨Z1897,(R Z5775 u117 117),Z1897,Z1897⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6823,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4183 u20 20) u84 84),(R (R Z7765 u28 28) u44 44),(R u65 Z427 65)⟩,⟨Z1182,(R (R Z5149 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u57 Z2102 57),Z6114,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3318,Z6920,Z3318,Z3318⟩⟩,⟨⟨Z637,Z4431,Z637,Z637⟩,⟨Z1553,(R Z5288 u117 117),Z1553,Z1553⟩,⟨(R Z2347 u125 125),Z6430,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3500,(R Z7058 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3757,(R Z7381 u116 116),(R u1 Z37 1)⟩,⟨Z800,Z4688,Z800,Z800⟩,⟨Z1768,(R Z5619 u107 107),Z1768,Z1768⟩,⟨Z2634,Z6749,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z317 7),Z4072,(R Z7614 u44 44),(R u7 Z317 7)⟩,⟨(R Z1075 u117 117),(R (R Z5060 u20 20) u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R u38 Z1946 38) u46 46),Z5821,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u121 Z2953 121),Z6849,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4315 u91 91),(R Z7810 u116 116),(R u76 Z477 76)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5170 u20 20) u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2173,Z6190,Z2173,Z2173⟩,⟨Z3355,Z6947,Z3355,Z3355⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4494,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1595 127),(R (R Z5439 u91 91) u117 117),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2427 u63 63),Z6522,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3548,(R Z7114 u44 44),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z87,Z3801,Z7454,Z87⟩,⟨(R u65 Z849 65),(R (R Z4915 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z5667,Z1818,Z1818⟩,⟨Z2674,Z6774,Z2674,Z2674⟩⟩,⟨⟨Z334,(R Z4108 u117 117),(R (R Z7693 u28 28) u44 44),Z334⟩,⟨Z1110,(R (R (R Z5095 u20 20) u84 84) u91 91),Z1110,Z1110⟩,⟨(R u71 Z2010 71),Z5970,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),(R Z6872 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4340 u91 91),(R Z7842 u116 116),(R u76 Z578 76)⟩,⟨(R Z1364 u28 28),(R Z5215 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2213 u44 44),Z6270,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3415,(R Z6978 u44 44),Z3415,Z3415⟩⟩,⟨⟨Z700,Z4566,Z700,Z700⟩,⟨Z1649,(R (R Z5473 u91 91) u107 107),Z1649,Z1649⟩,⟨Z2482,Z6606,Z2482,Z2482⟩,⟨Z3606,(R Z7170 u116 116),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3854,(R Z7525 u28 28),(R u76 Z182 76)⟩,⟨(R Z913 u84 84),(R Z4975 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1849,Z5693,Z1849,Z1849⟩,⟨(R u62 Z2790 62),Z6795,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4150 u20 20) u84 84),(R (R Z7744 u28 28) u44 44),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R (R Z5117 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2062 120),Z6050,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6892,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4386 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1484,(R Z5254 u117 117),Z1484,Z1484⟩,⟨(R Z2319 u46 46),Z6370,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3452,Z7017,Z3452,Z3452⟩⟩,⟨⟨Z728,(R Z4602 u107 107),Z728,Z728⟩,⟨(R u65 Z1695 65),(R Z5497 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z6670,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,(R Z7274 u44 44),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R (R Z7288 u44 44) u116 116),(R u1 Z5 1)⟩,⟨(R u71 Z742 71),(R Z4615 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R Z5523 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),(R Z6690 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3862,Z7540,(R u7 (R u1 Z205 1) 7)⟩,⟨Z932,Z4989,Z932,Z932⟩,⟨Z1859,(R (R Z5757 u107 107) u117 117),Z1859,Z1859⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6808 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨Z386,(R (R Z4158 u20 20) u84 84),(R (R Z7750 u28 28) u44 44),Z386⟩,⟨(R u71 Z1158 71),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2076 120),Z6070,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3209 126),(R Z6897 u44 44),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z609,Z4399,Z609,Z609⟩,⟨(R Z1496 u125 125),Z5271,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2325,Z6390,Z2325,Z2325⟩,⟨Z3465,(R Z7025 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,Z7334,(R u65 Z26 65)⟩,⟨(R u76 Z785 76),Z4655,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1752,(R Z5589 u107 107),Z1752,Z1752⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6729 u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R Z298 u102 102),Z3927,(R Z7591 u28 28),(R Z298 u102 102)⟩,⟨Z1044,Z5034,Z1044,Z1044⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5792 u107 107) u117 117),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z2941 57),Z6832,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z440,Z4215,(R Z7772 u44 44),Z440⟩,⟨(R Z1206 u56 56),(R (R Z5155 u20 20) u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2128 121),Z6142,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3324,Z6925,Z3324,Z3324⟩⟩,⟨⟨Z647,Z4464,Z647,Z647⟩,⟨Z1564,(R Z5299 u117 117),Z1564,Z1564⟩,⟨(R u126 Z2390 126),Z6450,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3517,Z7068,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R Z7409 u116 116),(R u1 Z44 1)⟩,⟨Z808,Z4704,Z808,Z808⟩,⟨Z1787,(R Z5628 u117 117),Z1787,Z1787⟩,⟨Z2657,Z6756,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z322 71),(R Z4086 u107 107),(R Z7625 u116 116),(R u71 Z322 71)⟩,⟨Z1083,(R (R Z5066 u20 20) u84 84),Z1083,Z1083⟩,⟨(R u7 Z1981 7),(R Z5839 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z6857,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z493,(R Z4322 u91 91),Z7816,Z493⟩,⟨(R u121 Z1279 121),(R (R Z5178 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2185,Z6214,Z2185,Z2185⟩,⟨Z3375,(R Z6957 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z684,Z4507,Z684,Z684⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5448 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2437 127),(R Z6550 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3568,(R Z7148 u44 44),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3818,(R Z7470 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨Z859,Z4932,Z859,Z859⟩,⟨Z1825,(R Z5674 u107 107),Z1825,Z1825⟩,⟨Z2735,Z6782,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4130 u20 20) u84 84) u91 91),Z7712,(R u7 Z339 7)⟩,⟨(R Z1124 u118 118),(R (R Z5102 u20 20) u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2019 71),Z6002,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,(R (R Z6879 u44 44) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4354 u91 91) u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1447,Z5233,Z1447,Z1447⟩,⟨(R u76 Z2283 76),(R Z6310 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3425,(R Z6995 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z705,(R Z4576 u117 117),Z705,Z705⟩,⟨(R Z1658 u128 128),(R (R Z5479 u91 91) u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2491,Z6626,Z2491,Z2491⟩,⟨Z3614,Z7203,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,Z7295,(R u1 Z13 1)⟩,⟨(R u71 Z749 71),Z4626,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u38 Z1717 38),Z5527,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R u121 Z2548 121),Z6714,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3868,(R Z7548 u44 44),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z942 u20 20),Z4997,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1868 u116 116),(R Z5764 u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u127 (R u120 Z2859 120) 127),Z6812,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4166 u20 20) u84 84),(R Z7754 u28 28),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),(R (R Z5130 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R Z6086 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z3256 127),Z6901,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z625,Z4404,Z625,Z625⟩,⟨(R u126 Z1530 126),(R Z5278 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2334,Z6406,Z2334,Z2334⟩,⟨Z3472,Z7030,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R Z7359 u28 28),(R u65 Z30 65)⟩,⟨(R u76 Z791 76),Z4667,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1760 u102 102),(R Z5608 u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2613,(R Z6738 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4050 u20 20) u84 84),(R (R Z7595 u28 28) u116 116),(R u7 Z306 7)⟩,⟨Z1051,(R Z5043 u117 117),Z1051,Z1051⟩,⟨(R u38 Z1928 38),(R (R Z5798 u107 107) u117 117),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z2945 57),(R Z6840 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z458,Z4228,(R Z7780 u116 116),Z458⟩,⟨(R u120 Z1217 120),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6162 u116 116),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3333,Z6933,Z3333,Z3333⟩⟩,⟨⟨Z652,Z4482,Z652,Z652⟩,⟨(R Z1579 u63 63),(R Z5423 u91 91),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2402,(R Z6494 u28 28),Z2402,Z2402⟩,⟨Z3524,Z7073,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,Z7427,(R u65 Z65 65)⟩,⟨(R u1 Z823 1),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,Z5641,Z1797,Z1797⟩,⟨(R Z2661 u116 116),Z6761,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4091,(R (R Z7650 u28 28) u116 116),(R u71 Z327 71)⟩,⟨(R Z1098 u30 30),(R (R Z5071 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1990 7),(R Z5848 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6861 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4331 u91 91),(R Z7823 u44 44),(R Z515 u12 12)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5185 u20 20) u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2200,Z6231,Z2200,Z2200⟩,⟨Z3384,Z6964,Z3384,Z3384⟩⟩,⟨⟨Z690,(R Z4556 u107 107),Z690,Z690⟩,⟨Z1634,(R (R Z5464 u91 91) u107 107),Z1634,Z1634⟩,⟨Z2454,(R Z6566 u28 28),Z2454,Z2454⟩,⟨Z3579,Z7155,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3825,(R Z7491 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u26 Z881 26),(R Z4953 u91 91),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1834,Z5681,Z1834,Z1834⟩,⟨Z2743,Z6786,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4136 u20 20) u84 84),(R Z7725 u116 116),(R u7 Z343 7)⟩,⟨(R Z1128 u118 118),(R (R Z5107 u20 20) u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2030,(R Z6022 u116 116),Z2030,Z2030⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6885,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z588 76),Z4371,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1470 u30 30),Z5241,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u76 Z2287 76),(R Z6334 u44 44),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3441,Z7002,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z714 7),(R Z4590 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1668 1),(R Z5486 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2501 u128 128),Z6642,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3619,Z7227,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3696,Z7300,(R u1 Z17 1)⟩,⟨Z762,Z4631,Z762,Z762⟩,⟨(R u38 Z1725 38),Z5549,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨Z2567,Z6719,Z2567,Z2567⟩⟩,⟨⟨(R u38 Z267 38),Z3876,(R Z7568 u28 28),(R u38 Z267 38)⟩,⟨(R (R Z967 u84 84) u91 91),Z5016,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u38 Z1874 38),(R Z5770 u117 117),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z6818,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4172 u20 20) u84 84),(R (R Z7761 u28 28) u116 116),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2097 57),Z6098,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6909,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z631,Z4422,Z631,Z631⟩,⟨(R u126 Z1542 126),Z5285,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2344 u125 125),Z6418,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3489,Z7054,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3753,(R Z7373 u44 44),(R u65 Z34 65)⟩,⟨(R u76 Z797 76),(R Z4679 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1764 u102 102),(R Z5613 u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2623,(R Z6744 u44 44),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z314 7),(R Z4063 u91 91),Z7609,(R u7 Z314 7)⟩,⟨(R Z1072 u117 117),(R Z5052 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u38 Z1937 38),(R Z5809 u107 107),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z2949 121),(R Z6845 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4247,Z7800,(R u76 Z467 76)⟩,⟨(R u120 Z1228 120),(R (R Z5166 u20 20) u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2164,Z6182,Z2164,Z2164⟩,⟨Z3351,Z6938,Z3351,Z3351⟩⟩,⟨⟨Z663,Z4490,Z663,Z663⟩,⟨(R u127 Z1588 127),(R Z5431 u91 91),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2412,Z6510,Z2412,Z2412⟩,⟨Z3545,(R Z7097 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R Z7446 u28 28),(R u65 Z69 65)⟩,⟨(R u65 Z843 65),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1815 u107 107),Z5664,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2665,Z6771,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z331 71),Z4103,(R Z7671 u116 116),(R u71 Z331 71)⟩,⟨Z1105,(R (R (R Z5092 u20 20) u84 84) u91 91),Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z5958,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),Z6866,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4336 u91 91) u107 107),(R Z7829 u44 44),(R u76 Z573 76)⟩,⟨Z1355,(R Z5212 u91 91),Z1355,Z1355⟩,⟨Z2209,(R Z6254 u28 28),Z2209,Z2209⟩,⟨Z3390,(R Z6972 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z695,Z4561,Z695,Z695⟩,⟨Z1640,(R Z5468 u91 91),Z1640,Z1640⟩,⟨(R (R Z2479 u44 44) u64 64),Z6590,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3594,(R Z7163 u44 44),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3837,(R Z7510 u116 116),(R Z164 u20 20)⟩,⟨Z909,(R Z4961 u91 91),Z909,Z909⟩,⟨Z1845,Z5687,Z1845,Z1845⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6791 u116 116),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4142 u20 20) u84 84),(R Z7741 u28 28),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u38 Z2045 38),Z6042,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z3120 u128 128),Z6889,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z592 76),Z4376,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1476,Z5250,Z1476,Z1476⟩,⟨Z2310,Z6358,Z2310,Z2310⟩,⟨Z3447,(R Z7014 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z722 7),(R Z4595 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z5492 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2506 u128 128),(R Z6658 u44 44),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3644,Z7267,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,Z7320,(R u65 Z21 65)⟩,⟨(R Z779 u12 12),Z4641,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1736,(R Z5573 u117 117),Z1736,Z1736⟩,⟨(R Z2581 u58 58),Z6725,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨Z294,Z3881,Z7581,Z294⟩,⟨Z1024,(R Z5022 u107 107),Z1024,Z1024⟩,⟨Z1908,Z5777,Z1908,Z1908⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z6824,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4184 u20 20) u84 84),(R (R Z7766 u28 28) u116 116),(R u65 Z428 65)⟩,⟨Z1184,(R (R Z5150 u20 20) u84 84),Z1184,Z1184⟩,⟨(R u121 Z2115 121),Z6126,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,Z6921,Z3319,Z3319⟩⟩,⟨⟨Z638,Z4440,Z638,Z638⟩,⟨Z1554,Z5290,Z1554,Z1554⟩,⟨(R u126 Z2377 126),(R Z6434 u44 44),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3501,Z7059,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R Z7390 u116 116),(R u1 Z38 1)⟩,⟨(R u76 Z801 76),(R Z4694 u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1770,(R (R Z5621 u107 107) u117 117),Z1770,Z1770⟩,⟨Z2651,Z6750,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z318 71),Z4074,Z7615,(R u71 Z318 71)⟩,⟨Z1076,(R (R Z5061 u20 20) u84 84),Z1076,Z1076⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z5824 u117 117),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u121 Z2955 121),Z6851,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4316 u91 91),(R Z7812 u44 44),(R u76 Z479 76)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5172 u20 20) u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2175,(R Z6194 u28 28),Z2175,Z2175⟩,⟨Z3357,(R Z6949 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4495,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1600 u91 91),(R Z5444 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2429,(R Z6534 u28 28),Z2429,Z2429⟩,⟨Z3550,(R Z7132 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3803,Z7461,Z88⟩,⟨(R u65 Z851 65),(R (R Z4916 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1819,(R Z5668 u117 117),Z1819,Z1819⟩,⟨Z2680,(R Z6775 u44 44),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z335 7),Z4115,(R (R Z7695 u28 28) u116 116),(R u7 Z335 7)⟩,⟨Z1113,(R (R (R Z5096 u20 20) u84 84) u91 91),Z1113,Z1113⟩,⟨(R u71 Z2012 71),Z5974,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3034 57),(R Z6874 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4343 u91 91),(R (R Z7844 u44 44) u116 116),(R u76 Z579 76)⟩,⟨(R Z1365 u28 28),(R Z5216 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2279,Z6274,Z2279,Z2279⟩,⟨Z3417,(R Z6980 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z701,Z4567,Z701,Z701⟩,⟨(R Z1654 u128 128),(R (R Z5474 u91 91) u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2484,Z6610,Z2484,Z2484⟩,⟨Z3609,Z7173,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3858,(R (R Z7527 u28 28) u44 44),(R u76 Z185 76)⟩,⟨(R (R Z914 u84 84) u90 90),Z4979,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1851,(R Z5694 u117 117),Z1851,Z1851⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6798,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4151 u20 20) u84 84),(R Z7745 u28 28),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2064 120),Z6054,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u62 Z3181 62),Z6893,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4387 u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1485,Z5256,Z1485,Z1485⟩,⟨(R Z2320 u46 46),Z6374,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3454,(R Z7018 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z733 71),(R Z4603 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),(R (R Z5499 u91 91) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),(R Z6674 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,Z7275,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R Z7290 u116 116),(R u1 Z6 1)⟩,⟨(R u71 Z745 71),(R Z4616 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,Z5524,Z1706,Z1706⟩,⟨(R u121 Z2541 121),(R (R Z6694 u44 44) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3863,(R Z7544 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z935,(R Z4993 u107 107),Z935,Z935⟩,⟨Z1862,(R Z5759 u107 107),Z1862,Z1862⟩,⟨(R (R Z2850 u56 56) u63 63),Z6809,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z387,(R (R Z4160 u20 20) u84 84),(R Z7751 u28 28),Z387⟩,⟨(R u71 Z1161 71),(R (R Z5125 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u102 102),Z6074,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6898,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z620,Z4400,Z620,Z620⟩,⟨(R Z1497 u125 125),(R Z5273 u117 117),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2326,(R Z6394 u116 116),Z2326,Z2326⟩,⟨Z3469,Z7026,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,Z7337,(R u65 Z27 65)⟩,⟨Z787,Z4656,Z787,Z787⟩,⟨Z1754,Z5592,Z1754,Z1754⟩,⟨(R (R Z2608 u116 116) u118 118),Z6731,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z302 7),Z3935,(R Z7592 u28 28),(R u7 Z302 7)⟩,⟨Z1046,(R Z5038 u117 117),Z1046,Z1046⟩,⟨(R Z1923 u117 117),(R Z5794 u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2942 57),Z6833,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4218 u107 107),(R Z7774 u116 116),(R u26 Z446 26)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5157 u20 20) u84 84) u107 107),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2131 u107 107),Z6146,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3326,Z6926,Z3326,Z3326⟩⟩,⟨⟨Z649,Z4474,Z649,Z649⟩,⟨Z1574,Z5301,Z1574,Z1574⟩,⟨(R u126 Z2393 126),(R Z6454 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3519,Z7069,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3775,(R Z7413 u28 28),(R u65 Z62 65)⟩,⟨Z811,(R Z4715 u117 117),Z811,Z811⟩,⟨Z1788,Z5633,Z1788,Z1788⟩,⟨Z2658,Z6757,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z324 71),(R Z4087 u107 107),(R (R Z7628 u44 44) u116 116),(R u71 Z324 71)⟩,⟨Z1088,(R (R Z5067 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z5841,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z6858,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z506,(R Z4323 u91 91),(R Z7819 u44 44),Z506⟩,⟨(R u121 Z1280 121),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2186,(R Z6218 u44 44),Z2186,Z2186⟩,⟨Z3376,Z6959,Z3376,Z3376⟩⟩,⟨⟨Z686,Z4508,Z686,Z686⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5449 u91 91),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u127 Z2441 127),(R (R Z6554 u28 28) u44 44),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3569,(R Z7150 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3821,(R Z7472 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z864,(R Z4933 u117 117),Z864,Z864⟩,⟨Z1828,(R Z5675 u107 107),Z1828,Z1828⟩,⟨Z2738,(R Z6783 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4131 u20 20) u84 84) u91 91),Z7713,(R u7 Z340 7)⟩,⟨(R Z1125 u118 118),(R (R Z5103 u20 20) u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2021 71),(R Z6014 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6881 u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4356 u91 91) u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1461,Z5235,Z1461,Z1461⟩,⟨(R u76 Z2284 76),Z6318,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3427,(R Z6996 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),Z4581,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,(R Z5481 u91 91),Z1659,Z1659⟩,⟨Z2493,Z6634,Z2493,Z2493⟩,⟨Z3615,Z7204,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R Z7297 u28 28),(R u1 Z14 1)⟩,⟨(R u71 Z751 71),Z4627,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u38 Z1718 38),(R Z5528 u117 117),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R Z2556 u117 117),Z6715,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3873,(R Z7550 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z943,(R Z4998 u117 117),Z943,Z943⟩,⟨(R Z1869 u116 116),Z5766,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u127 (R u120 Z2860 120) 127),Z6813,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4167 u20 20) u84 84),(R (R Z7755 u28 28) u44 44),(R u1 Z404 1)⟩,⟨(R u71 Z1169 71),(R (R Z5131 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2091 57),(R Z6087 u44 44),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 Z3257 127),Z6903,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z626,(R Z4408 u117 117),Z626,Z626⟩,⟨(R u126 Z1535 126),(R Z5279 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2336,(R Z6410 u28 28),Z2336,Z2336⟩,⟨Z3473,(R (R Z7032 u44 44) u116 116),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R (R Z7360 u28 28) u116 116),(R u65 Z31 65)⟩,⟨Z794,Z4668,Z794,Z794⟩,⟨(R Z1761 u102 102),Z5609,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2616,Z6740,Z2616,Z2616⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4051 u20 20) u84 84),(R Z7596 u28 28),(R u7 Z308 7)⟩,⟨Z1054,Z5045,Z1054,Z1054⟩,⟨(R u38 Z1931 38),(R Z5800 u107 107),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z2946 57),(R Z6841 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u26 Z459 26),Z4235,(R (R Z7792 u44 44) u116 116),(R u26 Z459 26)⟩,⟨Z1222,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z1222,Z1222⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6166,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3337,Z6934,Z3337,Z3337⟩⟩,⟨⟨Z653,Z4483,Z653,Z653⟩,⟨Z1581,(R Z5424 u91 91),Z1581,Z1581⟩,⟨Z2405,Z6498,Z2405,Z2405⟩,⟨Z3528,Z7074,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,Z7436,(R u65 Z66 65)⟩,⟨(R u1 Z825 1),(R (R Z4907 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1803,(R Z5643 u117 117),Z1803,Z1803⟩,⟨(R Z2662 u116 116),(R Z6762 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4092,Z7654,(R u71 Z328 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z5088 u20 20) u84 84) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1992 7),(R Z5858 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6863,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z519,(R Z4332 u91 91),(R Z7825 u116 116),Z519⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z5188 u20 20) u84 84) u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2202,Z6234,Z2202,Z2202⟩,⟨Z3385,Z6965,Z3385,Z3385⟩⟩,⟨⟨Z691,Z4558,Z691,Z691⟩,⟨Z1635,(R Z5465 u91 91),Z1635,Z1635⟩,⟨Z2463,Z6570,Z2463,Z2463⟩,⟨Z3589,(R Z7156 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3830,(R Z7502 u28 28),Z141⟩,⟨(R u26 Z882 26),(R Z4954 u91 91),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1837,Z5682,Z1837,Z1837⟩,⟨Z2744,Z6787,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4138 u20 20) u84 84),(R (R Z7728 u44 44) u116 116),(R u7 Z344 7)⟩,⟨Z1129,(R (R Z5108 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u38 Z2032 38),Z6030,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z3107,Z6886,Z3107,Z3107⟩⟩,⟨⟨(R u76 Z589 76),Z4372,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1471 u30 30),(R Z5243 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u76 Z2288 76),Z6338,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3443,Z7004,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z716 7),(R Z4591 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1669 1),(R Z5488 u91 91),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2503 u128 128),(R Z6646 u116 116),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3620,Z7232,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,Z7301,(R u1 Z18 1)⟩,⟨Z768,Z4632,Z768,Z768⟩,⟨Z1726,(R (R Z5555 u107 107) u117 117),Z1726,Z1726⟩,⟨Z2570,Z6720,Z2570,Z2570⟩⟩,⟨⟨Z268,Z3877,Z7571,Z268⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5017 u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u38 Z1876 38),Z5772,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z6821,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4176 u20 20) u84 84) u117 117),(R (R Z7763 u28 28) u44 44),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),(R (R Z5136 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2099 57),Z6106,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6918,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z632,Z4423,Z632,Z632⟩,⟨(R u126 Z1546 126),Z5286,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2345 u125 125),Z6422,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3495,Z7055,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3754,Z7378,Z35⟩,⟨Z798,(R Z4680 u117 117),Z798,Z798⟩,⟨Z1765,Z5615,Z1765,Z1765⟩,⟨Z2629,Z6745,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z315 7),(R Z4064 u91 91),Z7612,(R u7 Z315 7)⟩,⟨(R Z1073 u117 117),(R (R (R Z5058 u20 20) u84 84) u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u38 Z1940 38),(R (R Z5812 u107 107) u117 117),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u121 Z2951 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4248,(R Z7801 u116 116),(R u76 Z470 76)⟩,⟨(R Z1229 u84 84),(R (R Z5167 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2167,Z6183,Z2167,Z2167⟩,⟨Z3352,Z6939,Z3352,Z3352⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4491,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 Z1589 127),(R Z5433 u91 91),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2423,Z6514,Z2423,Z2423⟩,⟨Z3546,Z7100,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3795,(R Z7450 u28 28),(R u65 Z70 65)⟩,⟨(R u65 Z845 65),(R (R Z4913 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1816 u107 107),Z5665,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2668,Z6772,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z332 71),(R Z4106 u117 117),(R Z7676 u116 116),(R u71 Z332 71)⟩,⟨Z1107,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),Z1107,Z1107⟩,⟨(R u7 Z1997 7),Z5962,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),(R Z6867 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4338 u91 91),(R Z7830 u116 116),(R u76 Z576 76)⟩,⟨Z1358,(R (R Z5213 u91 91) u107 107),Z1358,Z1358⟩,⟨(R Z2210 u44 44),Z6262,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3412,Z6973,Z3412,Z3412⟩⟩,⟨⟨Z696,Z4563,Z696,Z696⟩,⟨Z1643,(R (R Z5469 u91 91) u117 117),Z1643,Z1643⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6594 u116 116),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3595,(R Z7165 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3840,Z7515,(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4962 u91 91) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1846,(R Z5689 u117 117),Z1846,Z1846⟩,⟨(R u62 Z2781 62),Z6793,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4143 u20 20) u84 84),(R Z7742 u28 28),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),(R (R Z5113 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u56 56),Z6046,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6890,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z593 76),Z4382,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1479,Z5251,Z1479,Z1479⟩,⟨(R Z2316 u46 46),(R Z6362 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3449,Z7015,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z723 7),(R Z4596 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5494 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z6662,Z2507,Z2507⟩,⟨Z3645,(R Z7268 u44 44),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R Z7322 u28 28),(R u65 Z22 65)⟩,⟨(R Z780 u12 12),Z4643,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1740,(R Z5577 u117 117),Z1740,Z1740⟩,⟨(R Z2582 u58 58),Z6726,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R Z295 u102 102),(R Z3914 u91 91),(R Z7588 u28 28),(R Z295 u102 102)⟩,⟨Z1025,(R (R Z5025 u107 107) u117 117),Z1025,Z1025⟩,⟨(R Z1919 u102 102),Z5781,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2938 57),(R Z6825 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4196 u91 91),(R Z7767 u28 28),(R u65 Z430 65)⟩,⟨Z1196,(R (R Z5151 u20 20) u84 84),Z1196,Z1196⟩,⟨(R u121 Z2117 121),(R Z6130 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,(R Z6922 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z641,Z4443,Z641,Z641⟩,⟨Z1555,Z5292,Z1555,Z1555⟩,⟨(R u126 Z2380 126),Z6438,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3503,Z7060,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,Z7399,(R u1 Z39 1)⟩,⟨(R u76 Z802 76),(R Z4695 u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1773,(R Z5623 u107 107),Z1773,Z1773⟩,⟨Z2652,Z6751,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z319 71),Z4076,(R Z7616 u116 116),(R u71 Z319 71)⟩,⟨Z1077,(R (R Z5063 u20 20) u84 84),Z1077,Z1077⟩,⟨(R (R u38 Z1949 38) u46 46),Z5826,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u121 Z2956 121),Z6853,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4318 u91 91),(R (R Z7813 u44 44) u116 116),(R u76 Z481 76)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5173 u20 20) u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2177,Z6199,Z2177,Z2177⟩,⟨Z3359,Z6952,Z3359,Z3359⟩⟩,⟨⟨Z679,Z4496,Z679,Z679⟩,⟨Z1606,(R (R Z5445 u91 91) u107 107),Z1606,Z1606⟩,⟨(R u127 Z2430 127),(R Z6538 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3563,Z7145,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3805,(R Z7464 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z853 65),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1821,Z5670,Z1821,Z1821⟩,⟨(R (R Z2689 u20 20) u56 56),Z6779,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z336 7),Z4116,Z7698,(R u7 Z336 7)⟩,⟨Z1114,(R (R (R Z5097 u20 20) u84 84) u91 91),Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z5978,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6875,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4344 u91 91),(R (R Z7849 u44 44) u116 116),(R u76 Z580 76)⟩,⟨Z1367,(R (R Z5218 u91 91) u117 117),Z1367,Z1367⟩,⟨Z2280,Z6282,Z2280,Z2280⟩,⟨Z3418,Z6985,Z3418,Z3418⟩⟩,⟨⟨Z702,Z4570,Z702,Z702⟩,⟨(R Z1655 u128 128),(R (R Z5475 u91 91) u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2485,(R Z6614 u44 44),Z2485,Z2485⟩,⟨Z3610,Z7176,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3859,(R Z7530 u28 28),(R Z190 u84 84)⟩,⟨(R Z915 u90 90),(R Z4982 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1853,Z5696,Z1853,Z1853⟩,⟨Z2825,Z6800,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4152 u20 20) u84 84),(R (R Z7746 u28 28) u116 116),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),(R (R Z5120 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2073 120),Z6058,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6894,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u76 Z597 76),Z4390,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1487,(R Z5268 u107 107),Z1487,Z1487⟩,⟨Z2321,Z6378,Z2321,Z2321⟩,⟨Z3455,(R Z7020 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z736 71),(R Z4604 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),(R Z5501 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2522 57),(R Z6675 u44 44),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3656,(R Z7276 u116 116),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3672,Z7293,(R u1 Z7 1)⟩,⟨(R u71 Z746 71),Z4623,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,Z5525,Z1712,Z1712⟩,⟨(R u121 Z2542 121),(R Z6702 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3864,Z7546,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z938 u20 20),Z4995,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1865 u116 116),Z5761,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6810,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4162 u20 20) u84 84),(R (R Z7752 u28 28) u116 116),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),(R (R Z5128 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,Z6078,Z2083,Z2083⟩,⟨(R u127 Z3254 127),(R Z6899 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z621,Z4402,Z621,Z621⟩,⟨(R Z1498 u125 125),Z5275,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2330,Z6398,Z2330,Z2330⟩,⟨Z3470,Z7028,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,Z7347,(R u65 Z28 65)⟩,⟨Z788,Z4665,Z788,Z788⟩,⟨Z1758,(R Z5594 u117 117),Z1758,Z1758⟩,⟨(R Z2611 u118 118),Z6732,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z304 7),Z3943,(R (R Z7593 u28 28) u44 44),(R u7 Z304 7)⟩,⟨Z1049,Z5040,Z1049,Z1049⟩,⟨(R u38 Z1925 38),(R Z5796 u107 107),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u57 Z2943 57),Z6834,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z447,Z4223,Z7777,Z447⟩,⟨Z1210,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1210,Z1210⟩,⟨Z2136,Z6150,Z2136,Z2136⟩,⟨Z3327,(R Z6930 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z650,Z4476,Z650,Z650⟩,⟨(R Z1576 u63 63),(R Z5308 u117 117),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R Z2396 u102 102),Z6462,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3521,Z7070,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,Z7416,(R u65 Z63 65)⟩,⟨(R u1 Z814 1),(R Z4716 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R Z5634 u117 117),Z1790,Z1790⟩,⟨Z2659,Z6759,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z325 71),(R Z4088 u107 107),Z7636,(R u71 Z325 71)⟩,⟨Z1089,(R (R Z5068 u20 20) u84 84),Z1089,Z1089⟩,⟨(R u7 Z1986 7),(R Z5843 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6859 u44 44),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z512,(R Z4324 u91 91),(R Z7821 u116 116),Z512⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5181 u20 20) u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2187,Z6222,Z2187,Z2187⟩,⟨Z3378,(R Z6961 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z687,(R Z4554 u107 107),Z687,Z687⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5450 u91 91) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2443 127),(R Z6558 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3570,Z7153,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R Z7481 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u26 Z869 26),Z4935,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1830,(R (R Z5676 u107 107) u117 117),Z1830,Z1830⟩,⟨Z2740,Z6784,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4132 u20 20) u84 84) u91 91),(R Z7714 u44 44),(R u7 Z341 7)⟩,⟨(R Z1126 u118 118),(R (R Z5105 u20 20) u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2022 71),(R Z6015 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6882,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4362 u91 91),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1464,Z5237,Z1464,Z1464⟩,⟨Z2285,Z6322,Z2285,Z2285⟩,⟨Z3428,(R Z6998 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),Z4583,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R Z5482 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2495,(R Z6638 u44 44),Z2495,Z2495⟩,⟨Z3616,(R Z7217 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,Z7298,(R u1 Z15 1)⟩,⟨Z754,Z4628,Z754,Z754⟩,⟨(R u38 Z1723 38),Z5530,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2560,Z6716,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3874,(R Z7559 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z964 u84 84) u91 91),Z5000,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1870 u116 116),Z5768,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u127 Z2869 127),(R Z6814 u44 44),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4168 u20 20) u84 84),(R (R Z7757 u28 28) u116 116),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),(R (R Z5132 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2093 57),Z6090,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6905,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z628,Z4415,Z628,Z628⟩,⟨(R u126 Z1536 126),(R (R Z5281 u107 107) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2339,(R Z6411 u28 28),Z2339,Z2339⟩,⟨Z3475,Z7037,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,Z7364,(R u65 Z32 65)⟩,⟨(R u76 Z795 76),Z4674,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1762,Z5611,Z1762,Z1762⟩,⟨Z2619,Z6741,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4052 u20 20) u84 84),Z7605,(R u7 Z309 7)⟩,⟨Z1060,(R Z5047 u117 117),Z1060,Z1060⟩,⟨(R u38 Z1934 38),(R Z5802 u107 107),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u57 Z2947 57),(R Z6843 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4239 u117 117),Z7798,(R u26 Z460 26)⟩,⟨(R u120 Z1223 120),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6174,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3339,(R Z6936 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z654,Z4484,Z654,Z654⟩,⟨Z1582,(R Z5425 u91 91),Z1582,Z1582⟩,⟨Z2406,Z6502,Z2406,Z2406⟩,⟨Z3530,Z7075,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,Z7437,(R u65 Z67 65)⟩,⟨(R u1 Z827 1),(R (R Z4909 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1813 u107 107),(R Z5648 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2663 u116 116),Z6763,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4099,(R Z7663 u44 44),(R u71 Z329 71)⟩,⟨(R Z1102 u30 30),(R (R (R Z5089 u20 20) u84 84) u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1993 7),(R Z5864 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z6864,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4334 u91 91) u107 107),(R Z7827 u44 44),(R u76 Z520 76)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5209 u91 91),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2204,Z6238,Z2204,Z2204⟩,⟨Z3386,Z6966,Z3386,Z3386⟩⟩,⟨⟨Z692,Z4559,Z692,Z692⟩,⟨Z1637,(R Z5466 u91 91),Z1637,Z1637⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6574,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3591,Z7158,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3833,Z7504,(R (R Z162 u12 12) u20 20)⟩,⟨(R Z887 u20 20),(R Z4956 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1839 u44 44),(R Z5683 u117 117),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2745,Z6788,Z2745,Z2745⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4139 u20 20) u84 84),(R Z7734 u28 28),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),(R (R Z5109 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2035,Z6031,Z2035,Z2035⟩,⟨(R (R Z3118 u116 116) u128 128),Z6887,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z590 76),Z4374,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1472 u30 30),Z5245,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2289 u107 107),Z6350,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3445,Z7006,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z719 7),(R Z4592 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R Z5489 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2504 u128 128),Z6650,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3632,(R (R Z7253 u28 28) u44 44),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,Z7308,(R u65 Z19 65)⟩,⟨Z774,(R Z4635 u117 117),Z774,Z774⟩,⟨(R u38 Z1729 38),(R Z5562 u117 117),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2576,Z6723,Z2576,Z2576⟩⟩,⟨⟨Z287,Z3878,Z7572,Z287⟩,⟨(R Z969 u91 91),Z5019,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u38 Z1879 38),Z5774,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z6822,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4182 u20 20) u84 84),(R (R (R Z7764 u28 28) u44 44) u116 116),(R u65 Z424 65)⟩,⟨Z1177,(R (R (R Z5148 u20 20) u84 84) u107 107),Z1177,Z1177⟩,⟨(R u57 Z2100 57),Z6110,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3317,Z6919,Z3317,Z3317⟩⟩,⟨⟨Z635,Z4430,Z635,Z635⟩,⟨(R Z1547 u90 90),Z5287,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2346 u125 125),Z6426,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3498,Z7056,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R Z7379 u44 44),(R u1 Z36 1)⟩,⟨Z799,Z4687,Z799,Z799⟩,⟨Z1767,(R Z5617 u107 107),Z1767,Z1767⟩,⟨Z2632,(R Z6746 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z316 7),Z4071,Z7613,(R u7 Z316 7)⟩,⟨(R Z1074 u117 117),(R (R Z5059 u20 20) u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z5819 u117 117),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u121 Z2952 121),Z6848,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z473,(R Z4314 u91 91),(R Z7808 u44 44),Z473⟩,⟨Z1235,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1235,Z1235⟩,⟨Z2171,Z6186,Z2171,Z2171⟩,⟨Z3353,Z6940,Z3353,Z3353⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4492,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1594 127),(R Z5437 u91 91),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2426 u63 63),(R Z6518 u44 44),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3547,Z7109,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R (R Z7451 u28 28) u116 116),(R u65 Z71 65)⟩,⟨(R u65 Z847 65),(R (R Z4914 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1817 u107 107),Z5666,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2669,Z6773,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z333 71),(R Z4107 u117 117),(R (R Z7683 u44 44) u116 116),(R u71 Z333 71)⟩,⟨Z1108,(R (R (R Z5094 u20 20) u84 84) u91 91),Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z5963,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3032 57),Z6869,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4339 u91 91),(R (R Z7838 u44 44) u116 116),(R u76 Z577 76)⟩,⟨(R Z1363 u28 28),(R Z5214 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2212 u44 44),Z6266,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3413,Z6976,Z3413,Z3413⟩⟩,⟨⟨Z699,Z4565,Z699,Z699⟩,⟨Z1646,(R Z5471 u91 91),Z1646,Z1646⟩,⟨Z2481,Z6602,Z2481,Z2481⟩,⟨Z3596,(R (R Z7168 u44 44) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3841,(R Z7520 u116 116),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4964 u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1848,Z5691,Z1848,Z1848⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6794,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4144 u20 20) u84 84),(R Z7743 u28 28),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),(R (R Z5115 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2061,Z6047,Z2061,Z2061⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6891 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z594 76),Z4383,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1481,Z5253,Z1481,Z1481⟩,⟨(R Z2318 u46 46),Z6366,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3451,Z7016,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z725 7),(R Z4598 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R (R Z5495 u91 91) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),(R Z6666 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,Z7273,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,Z7329,(R u65 Z23 65)⟩,⟨Z782,Z4644,Z782,Z782⟩,⟨Z1741,(R Z5582 u117 117),Z1741,Z1741⟩,⟨(R Z2585 u58 58),(R Z6727 u44 44),(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R Z296 u102 102),Z3919,(R Z7589 u28 28),(R Z296 u102 102)⟩,⟨Z1028,(R Z5027 u107 107),Z1028,Z1028⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5784 u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z2939 57),Z6830,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4199,(R (R Z7768 u28 28) u116 116),(R u65 Z431 65)⟩,⟨(R Z1203 u20 20),(R (R Z5152 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2119 121),Z6134,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,Z6923,Z3322,Z3322⟩⟩,⟨⟨Z644,Z4451,Z644,Z644⟩,⟨Z1558,(R Z5294 u117 117),Z1558,Z1558⟩,⟨(R u126 Z2384 126),(R Z6442 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3505,Z7061,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R Z7401 u28 28),(R u1 Z40 1)⟩,⟨(R u76 Z803 76),Z4701,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1779,Z5626,Z1779,Z1779⟩,⟨Z2655,Z6753,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z320 71),Z4082,(R Z7621 u116 116),(R u71 Z320 71)⟩,⟨Z1079,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1079,Z1079⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z5828 u117 117),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u121 Z2957 121),(R Z6854 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z484,(R Z4319 u91 91),(R Z7814 u44 44),Z484⟩,⟨(R u57 Z1248 57),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,Z6202,Z2180,Z2180⟩,⟨Z3372,Z6954,Z3372,Z3372⟩⟩,⟨⟨Z680,(R Z4500 u117 117),Z680,Z680⟩,⟨Z1614,(R Z5446 u91 91),Z1614,Z1614⟩,⟨Z2431,(R Z6542 u28 28),Z2431,Z2431⟩,⟨Z3564,Z7146,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3806,(R Z7466 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z854 65),(R (R Z4919 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,(R Z5672 u107 107),Z1822,Z1822⟩,⟨(R (R Z2691 u20 20) u56 56),Z6780,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4123 u20 20) u84 84),Z7705,(R u7 Z337 7)⟩,⟨Z1116,(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),Z1116,Z1116⟩,⟨(R u71 Z2016 71),(R Z5990 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),(R Z6876 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4350 u91 91),(R (R Z7851 u44 44) u116 116),(R u76 Z581 76)⟩,⟨(R u76 Z1439 76),(R Z5220 u91 91),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2281 76),Z6294,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3422,(R Z6990 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z703,Z4571,Z703,Z703⟩,⟨(R Z1656 u128 128),(R (R Z5476 u91 91) u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2487,Z6618,Z2487,Z2487⟩,⟨Z3611,Z7195,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z194,Z3860,(R Z7537 u116 116),Z194⟩,⟨(R (R Z916 u84 84) u90 90),Z4986,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1855,(R Z5703 u117 117),Z1855,Z1855⟩,⟨Z2838,Z6801,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7748 u28 28),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),(R (R Z5121 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,(R Z6062 u28 28),Z2074,Z2074⟩,⟨(R u126 Z3205 126),Z6895,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z598 76),Z4391,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1490,Z5269,Z1490,Z1490⟩,⟨Z2322,Z6382,Z2322,Z2322⟩,⟨Z3456,(R Z7023 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4608 u107 107) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),(R (R Z5504 u91 91) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2524 57),Z6678,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3658,(R Z7283 u44 44),Z3658,Z3658⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38860 ok38860)
