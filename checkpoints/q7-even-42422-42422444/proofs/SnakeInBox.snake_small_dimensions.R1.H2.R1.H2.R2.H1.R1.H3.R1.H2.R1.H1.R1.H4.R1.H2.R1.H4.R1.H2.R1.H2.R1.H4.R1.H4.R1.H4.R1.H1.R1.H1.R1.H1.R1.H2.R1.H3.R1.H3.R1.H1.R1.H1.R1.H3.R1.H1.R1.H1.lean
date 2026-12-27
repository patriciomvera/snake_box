import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s25452 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116557292929082) (lf 57349) (lf 57349)) (node (lf 1035927981061849222) (lf 1116987273641558060) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1794259) (lf 8412724223781565628506) (lf 1794259) (lf 1794259)) (node (lf 2105533) (lf 855785095276511268) (lf 2105533) (lf 2105533))) (node (node (lf 79791760605869320014209030) (lf 119853881704459) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11745452199) (lf 1008926169741606964) (lf 11745452199) (lf 11745452199)) (node (lf 761941) (lf 6272631650169745866760) (lf 761941) (lf 761941)) (node (lf 3260711) (lf 107759119417412) (lf 3260711) (lf 3260711))) (node (node (lf 1204243) (lf 8412616101106624823320) (lf 1204243) (lf 1204243)) (node (lf 12819284126) (lf 1035927976967716918) (lf 12819284126) (lf 12819284126)) (node (lf 1099004218327990436) (lf 87970326315020) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359067)) (node (node (lf 156136825323532) (lf 136347495432232) (lf 156136825323532) (lf 156136825323532)) (node (lf 13960290440) (lf 1026943867054456896) (lf 13960290440) (lf 13960290440)) (node (lf 140753461969072) (lf 101166210138134) (lf 140753461969072) (lf 140753461969072)) (lf 1035911486507892760))) (node (node (node (lf 1335429) (lf 109960491499584) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 100059853537332) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1098999269653364932) (lf 1117019159479009382) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3187075) (lf 855775194571587622) (lf 3187075) (lf 3187075))) (node (node (lf 1663115) (lf 126453166194790) (lf 1663115) (lf 1663115)) (node (lf 3959857203) (lf 900819985864540214) (lf 3959857203) (lf 3959857203)) (node (lf 123710025195727) (lf 855785093397463048) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424565) (lf 122052770775128) (lf 3424565) (lf 3424565))) (node (node (lf 5704687637) (lf 1116976278525526040) (lf 5704687637) (lf 5704687637)) (node (lf 1017928978064244931) (lf 1117002666804314170) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1108016365720846502) (lf 81369766215700) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506533)) (node (node (lf 88521290481808) (lf 1026937269984591912) (lf 88521290481808) (lf 88521290481808)) (node (lf 42336231399437) (lf 8412670170690432434248) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 909815095994433562) (lf 2023603) (lf 2023603)) (lf 9329000488))) (node (node (node (lf 2483101701) (lf 981894679258415176) (lf 2483101701) (lf 2483101701)) (node (lf 11068532859376786292748) (lf 125351036928052) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 66526963769417) (lf 134703328313412) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293449) (lf 93465468403754) (lf 3293449) (lf 3293449))) (node (node (lf 1187975) (lf 9150359763266782461976) (lf 1187975) (lf 1187975)) (node (lf 101717107957927) (lf 100062672191542) (lf 101717107957927) (lf 101717107957927)) (node (lf 123710025113761) (lf 909801897425715208) (lf 123710025113761) (lf 123710025113761)) (lf 3408193)) (node (node (lf 48929945346069) (lf 119852807651368) (lf 48929945346069) (lf 48929945346069)) (node (lf 1026930679425286276) (lf 1026943867054456890) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 59930565173291) (lf 738671708655091732) (lf 59930565173291) (lf 59930565173291)) (lf 3375481)) (node (node (lf 12013854883) (lf 126450951569448) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 1117002666804592712) (lf 7449731147) (lf 7449731147)) (node (lf 991351) (lf 936833390794637338) (lf 991351) (lf 991351)) (lf 116557292929076))) (node (node (node (lf 13221666949) (lf 136347495530507) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488437388) (lf 1008916274136809524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510733373595) (lf 666607518621007880) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326231) (lf 122058139484230) (lf 3326231) (lf 3326231))) (node (node (lf 3288473613) (lf 83567179153432) (lf 3288473613) (lf 3288473613)) (node (lf 1414164371814629418) (lf 1116992771199696950) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789603) (lf 7674512144379207122956) (lf 15369789603) (lf 15369789603)) (lf 3457357)) (node (node (lf 6107160603) (lf 109955995090984) (lf 6107160603) (lf 6107160603)) (node (lf 57730333745223) (lf 1117002666804314176) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676909) (lf 855765300040679444) (lf 15906676909) (lf 15906676909)) (lf 3359103)) (node (node (lf 94569074278532) (lf 94565114003500) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027448521) (lf 1117018059967332428) (lf 14027448521) (lf 14027448521)) (node (lf 1693419988130267224) (lf 12349341800) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 900819985864507403)))) (node (node (node (node (lf 548869) (lf 123154631229498) (lf 548869) (lf 548869)) (node (lf 22542605918217) (lf 9150539918246993887276) (lf 22542605918217) (lf 22542605918217)) (node (lf 1744981) (lf 8486529214475047567450) (lf 1744981) (lf 1744981)) (node (lf 1941725) (lf 765703202024013862) (lf 1941725) (lf 1941725))) (node (node (lf 7379382255801213173892) (lf 1035951068658057312) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040452263) (lf 1117012562409111604) (lf 16040452263) (lf 16040452263)) (node (lf 15101305045) (lf 738665111585325064) (lf 15101305045) (lf 15101305045)) (node (lf 3195179) (lf 111057654333510) (lf 3195179) (lf 3195179))) (node (node (lf 10403094675) (lf 954846689524023320) (lf 10403094675) (lf 10403094675)) (node (lf 175926223028272) (lf 116553870213178) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616135) (lf 738667310608580620) (lf 61029942616135) (lf 61029942616135)) (lf 3539291)) (node (node (lf 6375596059) (lf 1026930672914726952) (lf 6375596059) (lf 6375596059)) (node (lf 58829040083011) (lf 1035953265466703936) (lf 58829040083011) (lf 58829040083011)) (node (lf 974947) (lf 12348882966) (lf 974947) (lf 974947)) (lf 100059182333963))) (node (node (node (lf 1335431) (lf 116557292929088) (lf 1335431) (lf 1335431)) (node (lf 95669055742090) (lf 981884780365135924) (lf 95669055742090) (lf 95669055742090)) (node (lf 1098999269653250196) (lf 137998642249748) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3260675) (lf 91266445000742) (lf 3260675) (lf 3260675))) (node (node (lf 81000834017446539126980612) (lf 774702701744554008) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 1008906378532044854) (lf 12282388643) (lf 12282388643)) (node (lf 14967070879) (lf 101164197412872) (lf 14967070879) (lf 14967070879)) (lf 3359031)) (node (node (lf 83572884127876) (lf 94563100622888) (lf 83572884127876) (lf 83572884127876)) (node (lf 55530505183301) (lf 125351037075514) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755017) (lf 7453178241490100633620) (lf 66527500755017) (lf 66527500755017)) (lf 3359083)) (node (node (lf 123156108083344) (lf 1008926169741606952) (lf 123156108083344) (lf 123156108083344)) (node (lf 59928820162573) (lf 8265123239698251857992) (lf 59928820162573) (lf 59928820162573)) (node (lf 1859795) (lf 747682206444732442) (lf 1859795) (lf 1859795)) (lf 900814492534374444))) (node (node (node (lf 4630618117) (lf 109960223342664) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511147) (lf 109955995140148) (lf 103915728511147) (lf 103915728511147)) (node (lf 12691792317210304249880) (lf 5460866824533992112136) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3244301) (lf 855780693203468336) (lf 3244301) (lf 3244301))) (node (node (lf 1302667) (lf 83567984410648) (lf 1302667) (lf 1302667)) (node (lf 1107989974287311026) (lf 8043681236124437119030) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1013431976714698912) (lf 666609712141336588) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3547567)) (node (node (lf 1261056275853262856) (lf 136347495333928) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 98531217785703672605851654) (lf 1035953265466703930) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355938164705535475754) (lf 828759098391920660) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3473785)) (node (node (lf 1351717) (lf 900814488306352172) (lf 1351717) (lf 1351717)) (node (lf 14027448523) (lf 1035944469373550668) (lf 14027448523) (lf 14027448523)) (node (lf 974903) (lf 101166211137574) (lf 974903) (lf 974903)) (lf 126450682724363))) (node (node (node (lf 188423) (lf 1026937272601968724) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 1117002666804314164) (lf 4228259887) (lf 4228259887)) (node (lf 9224371956933029675162) (lf 936823494652641288) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162395) (lf 114361558040656) (lf 3162395) (lf 3162395))) (node (node (lf 5436219409) (lf 1008889885857628184) (lf 5436219409) (lf 5436219409)) (node (lf 1548460) (lf 8486457137089800208438) (lf 1548460) (lf 1548460)) (node (lf 59930430971941) (lf 8781316788803793485836) (lf 59930430971941) (lf 59930430971941)) (lf 3244369)) (node (node (lf 86871821664394) (lf 125351036928040) (lf 86871821664394) (lf 86871821664394)) (node (lf 44535120437257) (lf 125351037075520) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911055) (lf 81369766608916) (lf 16040911055) (lf 16040911055)) (lf 3506559)) (node (node (lf 125355869642884) (lf 94565114052652) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027399313) (lf 8265123246295321624660) (lf 14027399313) (lf 14027399313)) (node (lf 140754200461496) (lf 10738139206) (lf 140754200461496) (lf 140754200461496)) (lf 954863185621057590)))) (node (node (node (node (lf 548875) (lf 126453166161978) (lf 548875) (lf 548875)) (node (lf 57727112241161) (lf 8486511174787770613804) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933972254741) (lf 8486529217773582450784) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449862207) (lf 882806693175001126) (lf 7449862207) (lf 7449862207))) (node (node (lf 1138699) (lf 1117015861950873696) (lf 1138699) (lf 1138699)) (node (lf 35737416572945) (lf 1117015860944044084) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510338139) (lf 7010510420318724866056) (lf 6510338139) (lf 6510338139)) (node (lf 3457325) (lf 122052099637318) (lf 3457325) (lf 3457325))) (node (node (lf 14161240211) (lf 8486457120597125791768) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 126450682822714) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 101164465717260) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408225)) (node (node (lf 10805829787) (lf 116553870311464) (lf 10805829787) (lf 10805829787)) (node (lf 981897982089117834) (lf 136347495776320) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811059) (lf 114355115524118) (lf 811059) (lf 811059)) (lf 9328754728))) (node (node (node (lf 1597579) (lf 123154362794048) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 100062672109620) (lf 26941055131685) (lf 26941055131685)) (node (lf 2015454) (lf 16845635688) (lf 2015454) (lf 2015454)) (node (lf 3449251) (lf 855785095679164458) (lf 3449251) (lf 3449251))) (node (node (lf 94567463469188) (lf 83567984312344) (lf 94567463469188) (lf 94567463469188)) (node (lf 1387172460461703188) (lf 1116992771199549494) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12986944728738600517712) (lf 882780298453483528) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359035)) (node (node (lf 116558434312324) (lf 1035922479140667432) (lf 116558434312324) (lf 116558434312324)) (node (lf 117111478853827) (lf 1008922871206674490) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500738601) (lf 765699907515662356) (lf 66527500738601) (lf 66527500738601)) (lf 3285391)) (node (node (lf 2886000675) (lf 1117012562409111592) (lf 2886000675) (lf 2886000675)) (node (lf 100344827939109294114897932) (lf 8412724213885960978504) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 991349) (lf 101165405093914) (lf 991349) (lf 991349)) (lf 1116987274916986924))) (node (node (node (lf 9463472261) (lf 116557561364556) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 123151745286196) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794139) (lf 720657313366704136) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 882809992917844030) (lf 3260687) (lf 3260687))) (node (node (lf 1433735) (lf 1035911484024455192) (lf 1433735) (lf 1433735)) (node (lf 136901614297241) (lf 900819988146356278) (lf 136901614297241) (lf 136901614297241)) (node (lf 1153045214430625952) (lf 6124985642184786214924) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3211591)) (node (node (lf 101715094446217) (lf 100060658843688) (lf 101715094446217) (lf 101715094446217)) (node (lf 1646665) (lf 136347495776314) (lf 1646665) (lf 1646665)) (node (lf 7315742821) (lf 101165002440724) (lf 7315742821) (lf 7315742821)) (lf 3219847)) (node (node (lf 55528357437477) (lf 1026915279751774252) (lf 55528357437477) (lf 55528357437477)) (node (lf 16040714443) (lf 1026940568519524428) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 96767761383472) (lf 16712130743) (lf 16712130743)) (lf 136347495333899))) (node (node (node (lf 1368199) (lf 116555346771979) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 125351037075508) (lf 7449468971) (lf 7449468971)) (node (lf 6510321755) (lf 7010456377123196321800) (lf 6510321755) (lf 6510321755)) (node (lf 3391773) (lf 130854232637544) (lf 3391773) (lf 3391773))) (node (node (lf 14026940557) (lf 1116976278525132824) (lf 14026940557) (lf 14026940557)) (node (lf 4362592315) (lf 8486484158687564480566) (lf 4362592315) (lf 4362592315)) (node (lf 107598678076773038304280612) (lf 693631314334793740) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391829)) (node (node (lf 981871590588432522) (lf 109955995140136) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 57730333810761) (lf 1008922871206674496) (lf 57730333810761) (lf 57730333810761)) (node (lf 17248936113) (lf 936830092259754004) (lf 17248936113) (lf 17248936113)) (lf 83571943833624)) (node (node (lf 88859811084653856798556166) (lf 8412616112101741101100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107603027) (lf 1008922871877861460) (lf 6107603027) (lf 6107603027)) (node (lf 893021) (lf 10738270296) (lf 893021) (lf 893021)) (lf 1116992772475125814)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495383051) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 9150611975841031946284) (lf 57727649128457) (lf 57727649128457)) (node (lf 102762974726246480931749908) (lf 1117015860944126048) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 210014103650366) (lf 101166210547750) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 614411) (lf 125353654567012) (lf 614411) (lf 614411)) (node (lf 11879686289) (lf 126450951569460) (lf 11879686289) (lf 11879686289)) (node (lf 6376087631) (lf 765686709349597192) (lf 6376087631) (lf 6376087631)) (node (lf 3244337) (lf 936859780147445834) (lf 3244337) (lf 3244337))) (node (node (lf 3556974613) (lf 9150566928849641881624) (lf 3556974613) (lf 3556974613)) (node (lf 13624713411) (lf 981894675969933370) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846502) (lf 936825694213242892) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539297)) (node (node (lf 14966579355) (lf 7114162216) (lf 14966579355) (lf 14966579355)) (node (lf 981897982089117834) (lf 1035937872303718472) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007251) (lf 765699907918315546) (lf 2007251) (lf 2007251)) (lf 125353654517800))) (node (node (node (lf 7158066364012550996100) (lf 126453166161984) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 5100748852) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287332377) (lf 101166881873968) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 8781505956480817807402) (lf 3178761) (lf 3178761))) (node (node (lf 647199) (lf 1035911484024356888) (lf 647199) (lf 647199)) (node (lf 34638307581975) (lf 981884780365217846) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401323098192) (lf 936823494653034504) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3506491)) (node (node (lf 10256632915856673923078) (lf 4295393320) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 117111478853765) (lf 1117009263874179130) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282196222757367775272) (lf 909815095591780372) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3359091)) (node (node (lf 11476967587) (lf 1117015860944044072) (lf 11476967587) (lf 11476967587)) (node (lf 6376005711) (lf 1026930673317609544) (lf 6376005711) (lf 6376005711)) (node (lf 2040053) (lf 7674701303260138422298) (lf 2040053) (lf 2040053)) (lf 4295393291))) (node (node (node (lf 10000375941) (lf 126453166161996) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 136347495432244) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12765570287955625001034) (lf 666607516339306504) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211543) (lf 104465953390654) (lf 3211543) (lf 3211543))) (node (node (lf 1695919) (lf 819738700165857304) (lf 1695919) (lf 1695919)) (node (lf 136351858475160) (lf 1008906378532192310) (lf 136351858475160) (lf 136351858475160)) (node (lf 6778806339) (lf 7010429357724455305228) (lf 6778806339) (lf 6778806339)) (lf 3342663)) (node (node (lf 101165808427156) (lf 1035927976698888232) (lf 101165808427156) (lf 101165808427156)) (node (lf 40136939708425) (lf 1008916274136809536) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 999900282278887444) (lf 7315693613) (lf 7315693613)) (lf 3441021)) (node (node (lf 55528894275589) (lf 819749695282135084) (lf 55528894275589) (lf 55528894275589)) (node (lf 101553310987325458780586000) (lf 123152416637004) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2039929) (lf 12349341766) (lf 2039929) (lf 2039929)) (lf 100064886734902))) (node (node (node (lf 79790579942186610048679940) (lf 1008926172627337306) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879702699) (lf 1008922871206674484) (lf 11879702699) (lf 11879702699)) (node (lf 6510321749) (lf 101165808287752) (lf 6510321749) (lf 6510321749)) (node (lf 3227941) (lf 936853183077679166) (lf 3227941) (lf 3227941))) (node (node (lf 11879587985) (lf 83569997774872) (lf 11879587985) (lf 11879587985)) (node (lf 4228341815) (lf 1008906379203444790) (lf 4228341815) (lf 4228341815)) (node (lf 125909316706469) (lf 855771899526365196) (lf 125909316706469) (lf 125909316706469)) (lf 3178841)) (node (node (lf 156132396138508) (lf 123151745286184) (lf 156132396138508) (lf 156132396138508)) (node (lf 114912455598217) (lf 1117009263874179136) (lf 114912455598217) (lf 114912455598217)) (node (lf 140753462198480) (lf 84669374873622) (lf 140753462198480) (lf 140753462198480)) (lf 981868290710913048)) (node (node (lf 127005875298467) (lf 1008900880974053420) (lf 127005875298467) (lf 127005875298467)) (node (lf 1745107) (lf 9150611997831264501844) (lf 1745107) (lf 1745107)) (node (lf 2056381) (lf 6494019616045590200356) (lf 2056381) (lf 2056381)) (lf 109960223064122))))) (node (node (node (node (node (lf 90117) (lf 116557561364538) (lf 90117) (lf 90117)) (node (lf 1035927981531652230) (lf 8043735273822407524396) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1728707) (lf 8486511200076538052698) (lf 1728707) (lf 1728707)) (node (lf 2007277) (lf 101166076461092) (lf 2007277) (lf 2007277))) (node (node (lf 110511187370117) (lf 119856096428122) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819226795) (lf 1026940568519524404) (lf 12819226795) (lf 12819226795)) (node (lf 761933) (lf 828752500516749320) (lf 761933) (lf 761933)) (node (lf 3309863) (lf 936856480538820676) (lf 3309863) (lf 3309863))) (node (node (lf 1543675923) (lf 8486403077401597247512) (lf 1543675923) (lf 1543675923)) (node (lf 12819218590) (lf 1116992771199942710) (lf 12819218590) (lf 12819218590)) (node (lf 9003074083391570215076) (lf 828752500785184780) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391835)) (node (node (lf 1302559) (lf 109956263641128) (lf 1302559) (lf 1302559)) (node (lf 114362699776136) (lf 1035951066443415616) (lf 114362699776136) (lf 114362699776136)) (node (lf 140753327751344) (lf 93464394285078) (lf 140753327751344) (lf 140753327751344)) (lf 1116976279532273688))) (node (node (node (lf 1597573) (lf 5100797963) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 900819985864507444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098999269653364884) (lf 666609718516678668) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195139) (lf 855775195645329446) (lf 3195139) (lf 3195139))) (node (node (lf 1155085) (lf 1117019159478976523) (lf 1155085) (lf 1155085)) (node (lf 3557187619) (lf 100060658876470) (lf 3557187619) (lf 3557187619)) (node (lf 15101321423) (lf 101164197134344) (lf 15101321423) (lf 15101321423)) (lf 3473717)) (node (node (lf 83418980840614172431630340) (lf 94561490010152) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1613893) (lf 116553870311482) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 81370839957524) (lf 66527500755045) (lf 66527500755045)) (lf 3457383)) (node (node (lf 123156108132504) (lf 1035944469373550632) (lf 123156108132504) (lf 123156108132504)) (node (lf 59928551710733) (lf 8486457146985404858440) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056419) (lf 87971265708058) (lf 2056419) (lf 2056419)) (lf 136347495235591))) (node (node (node (lf 4630585349) (lf 1026930675263766600) (lf 4630585349) (lf 4630585349)) (node (lf 11068532857727317475340) (lf 126450682773556) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53332287234073) (lf 16442523718) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326217) (lf 855785096081817648) (lf 3326217) (lf 3326217))) (node (node (lf 1302673) (lf 83566776451096) (lf 1302673) (lf 1302673)) (node (lf 105015777091751) (lf 1116992771199598646) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709890896033) (lf 936823495189987336) (lf 123709890896033) (lf 123709890896033)) (lf 3440961)) (node (node (lf 48929945346057) (lf 123151745187880) (lf 48929945346057) (lf 48929945346057)) (node (lf 8412670170696942895236) (lf 1035951066443415610) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930564976683) (lf 828753600833699860) (lf 59930564976683) (lf 59930564976683)) (lf 3408249)) (node (node (lf 15235080355) (lf 1117019159478976552) (lf 15235080355) (lf 15235080355)) (node (lf 6375989319) (lf 981901273039798348) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 84669375381530) (lf 8121147495) (lf 8121147495)) (lf 119856096297012))) (node (node (node (lf 13221798021) (lf 136348770959436) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 1026930672914726964) (lf 1433647) (lf 1433647)) (node (lf 122610245001371) (lf 87970057207816) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408153) (lf 12348883014) (lf 3408153) (lf 3408153))) (node (node (lf 5435957261) (lf 900803493190123544) (lf 5435957261) (lf 5435957261)) (node (lf 1414164371814629402) (lf 8043735279319965663286) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007363) (lf 666609716570521612) (lf 15504007363) (lf 15504007363)) (lf 3490125)) (node (node (lf 6107389979) (lf 116553870164008) (lf 6107389979) (lf 6107389979)) (node (lf 48933166964745) (lf 116553870311488) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 7453367392674450538516) (lf 1957999) (lf 1957999)) (lf 3383707)) (node (node (lf 125355869642914) (lf 1116987273641410604) (lf 125355869642914) (lf 125355869642914)) (node (lf 15101206735) (lf 126450951569484) (lf 15101206735) (lf 15101206735)) (node (lf 140754200477940) (lf 104464342777918) (lf 140754200477940) (lf 140754200477940)) (lf 100060658843655)))) (node (node (node (node (lf 286727) (lf 125351036928011) (lf 286727) (lf 286727)) (node (lf 57727112241189) (lf 8412697176895033917484) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933972369429) (lf 9150612001129799385178) (lf 48933972369429) (lf 48933972369429)) (node (lf 1941693) (lf 828759099599880230) (lf 1941693) (lf 1941693))) (node (node (lf 900799099506311300) (lf 1035951066443415563) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040583343) (lf 1026943867054456884) (lf 16040583343) (lf 16040583343)) (node (lf 123160135155924) (lf 6272640657369000624136) (lf 123160135155924) (lf 123160135155924)) (node (lf 3244331) (lf 1071967769371164742) (lf 3244331) (lf 3244331))) (node (node (lf 12013707411) (lf 1116976278525280280) (lf 12013707411) (lf 12013707411)) (node (lf 21475369022) (lf 119852807749690) (lf 21475369022) (lf 21475369022)) (node (lf 61029942616103) (lf 828753600296828940) (lf 61029942616103) (lf 61029942616103)) (lf 3244383)) (node (node (lf 4228112407) (lf 1035937872303685672) (lf 4228112407) (lf 4228112407)) (node (lf 58829979623499) (lf 125351439925312) (lf 58829979623499) (lf 58829979623499)) (node (lf 974931) (lf 104459510726678) (lf 974931) (lf 974931)) (lf 9328607272))) (node (node (node (lf 1597575) (lf 116553870213131) (lf 1597575) (lf 1597575)) (node (lf 94569476931722) (lf 1008906378532012084) (lf 94569476931722) (lf 94569476931722)) (node (lf 1818834) (lf 16845176854) (lf 1818834) (lf 1818834)) (node (lf 3293443) (lf 909818391173873702) (lf 3293443) (lf 3293443))) (node (node (lf 774698310208405636) (lf 83566373699608) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388627) (lf 1026920777309962294) (lf 12282388627) (lf 12282388627)) (node (lf 1008928926708908190) (lf 855758700689211400) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3408183)) (node (node (lf 116558434312338) (lf 954857684640038952) (lf 116558434312338) (lf 116558434312338)) (node (lf 55531042086981) (lf 7114162234) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500754985) (lf 693635712381304852) (lf 66527500754985) (lf 66527500754985)) (lf 3391851)) (node (node (lf 1335331) (lf 1026940568519524392) (lf 1335331) (lf 1335331)) (node (lf 59928551661581) (lf 8412697192288196706376) (lf 59928551661581) (lf 59928551661581)) (node (lf 1859763) (lf 765696606027989018) (lf 1859763) (lf 1859763)) (lf 981879286095626284))) (node (node (node (lf 2483200005) (lf 109960491778120) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059301) (lf 5100798004) (lf 103915460059301) (lf 103915460059301)) (node (lf 12691900407449987481624) (lf 720652915320127496) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3326221) (lf 96762929397808) (lf 3326221) (lf 3326221))) (node (node (lf 1433739) (lf 981868287690702872) (lf 1433739) (lf 1433739)) (node (lf 1107986675685277862) (lf 8265042165009354391606) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1153045214564941984) (lf 5682263784414951669772) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178821)) (node (node (lf 1261056275853246472) (lf 100059450884136) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12027736542807803314182) (lf 125351439925306) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13355929156955920744490) (lf 792714904183635988) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3506553)) (node (node (lf 29139809902627) (lf 94563100688428) (lf 29139809902627) (lf 29139809902627)) (node (lf 14966989007) (lf 116555346772044) (lf 14966989007) (lf 14966989007)) (node (lf 7986798647) (lf 91270203244582) (lf 7986798647) (lf 7986798647)) (lf 126453166161972))) (node (node (node (lf 319495) (lf 1035944469373550603) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 116553870311476) (lf 7449485359) (lf 7449485359)) (node (lf 9224362949183415074970) (lf 74772696449032) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195163) (lf 122058139484248) (lf 3195163) (lf 3195163))) (node (node (lf 9731940489) (lf 1026904284635545624) (lf 9731940489) (lf 9731940489)) (node (lf 1564735) (lf 954863183674900534) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 76971719704588) (lf 57731139018789) (lf 57731139018789)) (lf 3342673)) (node (node (lf 981871590588432522) (lf 126450682773544) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 57730333745221) (lf 7114162240) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911023) (lf 81370840350740) (lf 16040911023) (lf 16040911023)) (lf 3539327)) (node (node (lf 1368103) (lf 1116987273641459756) (lf 1368103) (lf 1368103)) (node (lf 15101206673) (lf 8412697198885266473044) (lf 15101206673) (lf 15101206673)) (node (lf 2056411) (lf 10738270278) (lf 2056411) (lf 2056411)) (lf 981884783385329718)))) (node (node (node (node (lf 286739) (lf 7114014731) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 1008900881645305900) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132995510293) (lf 1026943867457142880) (lf 51132995510293) (lf 51132995510293)) (node (lf 210014640652382) (lf 101166210400294) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 106507) (lf 1117015860944044043) (lf 106507) (lf 106507)) (node (lf 11215841098488869093392) (lf 1035953265466703924) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332690034719) (lf 747672309632122888) (lf 53332690034719) (lf 53332690034719)) (node (lf 3522861) (lf 6980042822) (lf 3522861) (lf 3522861))) (node (node (lf 945853788618653843) (lf 954846691000483864) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 5033730115) (lf 136347495432250) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526567) (lf 101164465848332) (lf 131407143526567) (lf 131407143526567)) (lf 3440993)) (node (node (lf 12819112095) (lf 123151745384488) (lf 12819112095) (lf 12819112095)) (node (lf 113263322349706) (lf 981894675969966152) (lf 113263322349706) (lf 113263322349706)) (node (lf 679987) (lf 6980042774) (lf 679987) (lf 679987)) (lf 116557561364520))) (node (node (node (lf 1335443) (lf 123151745286155) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 1116992771199516724) (lf 26941055131661) (lf 26941055131661)) (node (lf 16510599378) (lf 101166210785318) (lf 16510599378) (lf 16510599378)) (node (lf 3514795) (lf 101166478835754) (lf 3514795) (lf 3514795))) (node (node (lf 253969) (lf 954846689523728408) (lf 253969) (lf 253969)) (node (lf 11363716796102272647188) (lf 900819985864589366) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1585320401457348696) (lf 7674728314962298044424) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391803)) (node (node (lf 84022336846697872777953286) (lf 1116987273641295912) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125907571876035) (lf 1026937269984591930) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731139051561) (lf 101165808386068) (lf 57731139051561) (lf 57731139051561)) (lf 3309935)) (node (node (lf 3422871587) (lf 1026943867054456872) (lf 3422871587) (lf 3422871587)) (node (lf 1695823) (lf 1008916274808094792) (lf 1695823) (lf 1695823)) (node (lf 958565) (lf 936849887898239002) (lf 958565) (lf 958565)) (lf 100064618266676))) (node (node (node (lf 10000343173) (lf 119856096297036) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511117) (lf 125351036977204) (lf 103915728511117) (lf 103915728511117)) (node (lf 52233044189259) (lf 6124985639985762959368) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293455) (lf 104465953243198) (lf 3293455) (lf 3293455))) (node (node (lf 1695879) (lf 1116976278525083672) (lf 1695879) (lf 1695879)) (node (lf 12416630936) (lf 9150485880549023481910) (lf 12416630936) (lf 12416630936)) (node (lf 1859683) (lf 6272559594774731063308) (lf 1859683) (lf 1859683)) (lf 3227975)) (node (node (lf 101715631349897) (lf 954863182198259752) (lf 101715631349897) (lf 101715631349897)) (node (lf 44535120453701) (lf 109956263641152) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742797) (lf 909828289731313684) (lf 7315742797) (lf 7315742797)) (lf 3375485)) (node (node (lf 29139809902597) (lf 94565113954348) (lf 29139809902597) (lf 29139809902597)) (node (lf 16040845519) (lf 1035947767908483148) (lf 16040845519) (lf 16040845519)) (node (lf 2023655) (lf 96767761514544) (lf 2023655) (lf 2023655)) (lf 136348770959412))) (node (node (node (lf 1122313) (lf 116557561544788) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 7114162228) (lf 4228243495) (lf 4228243495)) (node (lf 6241869909) (lf 693629114103578632) (lf 6241869909) (lf 6241869909)) (node (lf 3440925) (lf 104460584534078) (lf 3440925) (lf 3440925))) (node (node (lf 10805715081) (lf 900803493190172696) (lf 10805715081) (lf 10805715081)) (node (lf 4362592311) (lf 9150566945342316298294) (lf 4362592311) (lf 4362592311)) (node (lf 107598678058756990325784612) (lf 747685508469276684) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3424597)) (node (node (lf 1812111373) (lf 5100797992) (lf 1812111373) (lf 1812111373)) (node (lf 48933703852041) (lf 1026937269984591936) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040730801) (lf 936830093333495828) (lf 16040730801) (lf 16040730801)) (lf 900803497418096664)) (node (node (lf 88859811120682653817520134) (lf 8486403088396713525292) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107586627) (lf 9150593983432754987092) (lf 6107586627) (lf 6107586627)) (node (lf 208914994790492) (lf 130852622024792) (lf 208914994790492) (lf 208914994790492)) (lf 9060220986)))) (node (node (node (node (lf 1106053) (lf 136348770959418) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 1035922479409578028) (lf 1400875) (lf 1400875)) (node (lf 102762974726248130400518164) (lf 1035953265735155812) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105593) (lf 999900283486847014) (lf 2105593) (lf 2105593))) (node (node (lf 1155211) (lf 1117018060974129252) (lf 1155211) (lf 1155211)) (node (lf 97318457409680) (lf 1117019159478976564) (lf 97318457409680) (lf 97318457409680)) (node (lf 6376087583) (lf 828759097586614280) (lf 6376087583) (lf 6376087583)) (node (lf 3309873) (lf 1071967769371410506) (lf 3309873) (lf 3309873))) (node (node (lf 5704458261) (lf 8486511163792654336024) (lf 5704458261) (lf 5704458261)) (node (lf 14161584323) (lf 1008916274136809530) (lf 14161584323) (lf 14161584323)) (node (lf 130857387704486) (lf 1071933684510818316) (lf 130857387704486) (lf 130857387704486)) (lf 3391845)) (node (node (lf 14966841503) (lf 136347495530536) (lf 14966841503) (lf 14966841503)) (node (lf 44535388921925) (lf 109958276939848) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056439) (lf 101165808435226) (lf 2056439) (lf 2056439)) (lf 126452897726504))) (node (node (node (lf 1089541) (lf 9329000512) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 116553870164020) (lf 59926672416805) (lf 59926672416805)) (node (lf 66526426865737) (lf 104465953628222) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 93465468256298) (lf 3211529) (lf 3211529))) (node (node (lf 647215) (lf 83569997578264) (lf 647215) (lf 647215)) (node (lf 11437512784544503578662) (lf 1008906378532094006) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025212113) (lf 74772696842248) (lf 123710025212113) (lf 123710025212113)) (lf 3522875)) (node (node (lf 10256632915856606773254) (lf 109955995041832) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125907571875973) (lf 1008926169741606970) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196222757233557544) (lf 87970863054868) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3391859)) (node (node (lf 12013838499) (lf 1035953265466703912) (lf 12013838499) (lf 12013838499)) (node (lf 7449747535) (lf 9150611991234194735176) (lf 7449747535) (lf 7449747535)) (node (lf 2007269) (lf 855768597501820954) (lf 2007269) (lf 2007269)) (lf 9328656436))) (node (node (node (lf 11074117765) (lf 7114162187) (lf 11074117765) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 109956263641140) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12765570287955625000986) (lf 7674512142180183867400) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227927) (lf 104465953521726) (lf 3227927) (lf 3227927))) (node (node (lf 7600842271574581133446) (lf 7822239225953552613400) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136351858475160) (lf 1026920777310109750) (lf 136351858475160) (lf 136351858475160)) (node (lf 7181492323) (lf 7231790286609372577804) (lf 7181492323) (lf 7181492323)) (lf 3162443)) (node (node (lf 101165338624136) (lf 100062672109608) (lf 101165338624136) (lf 101165338624136)) (node (lf 48933703852103) (lf 1026930672914726976) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315497005) (lf 1071957876316946452) (lf 7315497005) (lf 7315497005)) (lf 3473789)) (node (node (lf 88255274378863047984037892) (lf 8264961094718503436332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12396576851988690042896) (lf 1117015860944044108) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13872496543863466164312) (lf 111063023747146) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 100059853537291))) (node (node (node (lf 79791760533807327459983364) (lf 1026940571136852058) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702695) (lf 1035944469373550644) (lf 11879702695) (lf 11879702695)) (node (lf 6510321741) (lf 87970057601032) (lf 6510321741) (lf 6510321741)) (node (lf 3162407) (lf 104460584681534) (lf 3162407) (lf 3162407))) (node (node (lf 14027071633) (lf 1116976278525181976) (lf 14027071633) (lf 14027071633)) (node (lf 4228341791) (lf 9150593966940080570422) (lf 4228341791) (lf 4228341791)) (node (lf 130307497435301) (lf 87970326036492) (lf 130307497435301) (lf 130307497435301)) (lf 3211609)) (node (node (lf 156136825372692) (lf 125351036977192) (lf 156136825372692) (lf 156136825372692)) (node (lf 13960290500) (lf 1008926169741606976) (lf 13960290500) (lf 13960290500)) (node (lf 140753462198448) (lf 12349341718) (lf 140753462198448) (lf 140753462198448)) (lf 1008889888475185176)) (node (node (lf 127005875364007) (lf 1026915279751970860) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698586323) (lf 1035944469642133588) (lf 14698586323) (lf 14698586323)) (node (lf 2105589) (lf 7453250307880231714852) (lf 2105589) (lf 2105589)) (lf 109960491499578))))) (node (node (node (node (node (lf 155653) (lf 119856096297018) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 8412670155297269645356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728659) (lf 1008926170412744794) (lf 1728659) (lf 1728659)) (node (lf 2007261) (lf 936838888352776228) (lf 2007261) (lf 2007261))) (node (node (lf 110511187435657) (lf 1117012563684425818) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040452267) (lf 1035947767908483124) (lf 16040452267) (lf 16040452267)) (node (lf 15101305051) (lf 7010501413119470108680) (lf 15101305051) (lf 15101305051)) (node (lf 3326247) (lf 999906875724726340) (lf 3326247) (lf 3326247))) (node (node (lf 1812111379) (lf 900803495471939608) (lf 1812111379) (lf 1812111379)) (node (lf 105015575691422) (lf 109955995140154) (lf 105015575691422) (lf 105015575691422)) (node (lf 1099008066820014244) (lf 7010501415318493364236) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3440987)) (node (node (lf 2080595991) (lf 954873077803057192) (lf 2080595991) (lf 2080595991)) (node (lf 1663051) (lf 123152416636992) (lf 1663051) (lf 1663051)) (node (lf 974965) (lf 104465953177622) (lf 974965) (lf 974965)) (lf 94567328481320))) (node (node (node (lf 1138823) (lf 9328754752) (lf 1138823) (lf 1138823)) (node (lf 90068884532267569981440010) (lf 100060658843700) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1098995421161226388) (lf 1103463281961631756) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227907) (lf 909818389160575014) (lf 3227907) (lf 3227907))) (node (node (lf 5167521805) (lf 1117019160754192486) (lf 5167521805) (lf 5167521805)) (node (lf 3557187603) (lf 954863182198292534) (lf 3557187603) (lf 3557187603)) (node (lf 15101321375) (lf 936849886690279432) (lf 15101321375) (lf 15101321375)) (lf 3506485)) (node (node (lf 117108257235091) (lf 819749693805658152) (lf 117108257235091) (lf 117108257235091)) (node (lf 55530236715075) (lf 119852807847994) (lf 55530236715075) (lf 55530236715075)) (node (lf 57731273498697) (lf 828747003763834900) (lf 57731273498697) (lf 57731273498697)) (lf 3309929)) (node (node (lf 123156108132496) (lf 116555346772008) (lf 123156108132496) (lf 123156108132496)) (node (lf 44535388872717) (lf 954873079279550536) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056403) (lf 87971265839130) (lf 2056403) (lf 2056403)) (lf 136348770959400))) (node (node (node (lf 1409392645) (lf 1035937874518523976) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786243596) (lf 7114014772) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 66526963769369) (lf 16845176902) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178765) (lf 101166881767472) (lf 3178765) (lf 3178765))) (node (node (lf 1433745) (lf 83567179104280) (lf 1433745) (lf 1433745)) (node (lf 135802102669479) (lf 900819986133090358) (lf 135802102669479) (lf 135802102669479)) (node (lf 141302345375905) (lf 936823496263729160) (lf 141302345375905) (lf 141302345375905)) (lf 3506497)) (node (node (lf 48929945329673) (lf 125351036878888) (lf 48929945329673) (lf 48929945329673)) (node (lf 1026937276495052932) (lf 123152416636986) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076604459) (lf 765693306419363860) (lf 61030076604459) (lf 61030076604459)) (lf 3424633)) (node (node (lf 12013887651) (lf 136347495776296) (lf 12013887651) (lf 12013887651)) (node (lf 7449731143) (lf 1008922871206674508) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 1071941381092212762) (lf 8121147447) (lf 8121147447)) (lf 123154362794036))) (node (node (node (lf 1105927) (lf 981901276328181844) (lf 1105927) (lf 1105927)) (node (lf 3288719403) (lf 1035937872303685684) (lf 3288719403) (lf 3288719403)) (node (lf 120410684874907) (lf 101164196741128) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424537) (lf 130854232637510) (lf 3424537) (lf 3424537))) (node (node (lf 3288473609) (lf 83567984459800) (lf 3288473609) (lf 3288473609)) (node (lf 1414164371814563866) (lf 8265096208204882935862) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504007331) (lf 8191020978444014092300) (lf 15504007331) (lf 15504007331)) (lf 3178833)) (node (node (lf 85232590957989897410068490) (lf 119852807700520) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 57729259986953) (lf 119852807848000) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960551) (lf 7674728321559367811092) (lf 7449960551) (lf 7449960551)) (lf 3408255)) (node (node (lf 1026915284114751620) (lf 94563100786732) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15101206729) (lf 1117019159478976588) (lf 15101206729) (lf 15101206729)) (node (lf 1153058410315284664) (lf 104464342908990) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 100060658843659)))) (node (node (node (node (lf 155659) (lf 125353654517818) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 9150566939844758159404) (lf 26940786663433) (lf 26940786663433)) (node (lf 51133264076869) (lf 9150621008329054142554) (lf 51133264076869) (lf 51133264076869)) (node (lf 1810621) (lf 7010555472807673069606) (lf 1810621) (lf 1810621))) (node (node (lf 900803497552822404) (lf 123152416636939) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1450033) (lf 1035951066443415604) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 6494001586253917896712) (lf 1826911) (lf 1826911)) (node (lf 3326251) (lf 114355115524166) (lf 3326251) (lf 3326251))) (node (node (lf 14161191059) (lf 8043735262827291246616) (lf 14161191059) (lf 14161191059)) (node (lf 175926223028272) (lf 123151745286202) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273252903) (lf 765688908372852748) (lf 57731273252903) (lf 57731273252903)) (lf 3318163)) (node (node (lf 6375596055) (lf 109958276907048) (lf 6375596055) (lf 6375596055)) (node (lf 99740291179273090748661770) (lf 1117018059967332416) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 5906153494) (lf 974899) (lf 974899)) (lf 9328656424))) (node (node (node (lf 1204363) (lf 116557561364544) (lf 1204363) (lf 1204363)) (node (lf 95668988559498) (lf 1026920777309929524) (lf 95668988559498) (lf 95668988559498)) (node (lf 16510599378) (lf 12349341813) (lf 16510599378) (lf 16510599378)) (node (lf 3318163) (lf 8781559997477323096102) (lf 3318163) (lf 3318163))) (node (node (lf 79174300680324) (lf 83566776352792) (lf 79174300680324) (lf 79174300680324)) (node (lf 100067571941522) (lf 1035927976698921014) (lf 100067571941522) (lf 100067571941522)) (node (lf 1843297) (lf 855758701897170952) (lf 1843297) (lf 1843297)) (lf 3424567)) (node (node (lf 954846693886673028) (lf 1008900880973791272) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 97926090784102505085681668) (lf 136347495530554) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273269289) (lf 693635713455046676) (lf 57731273269289) (lf 57731273269289)) (lf 3441003)) (node (node (lf 2617548835) (lf 1035947767908483112) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939109294114947140) (lf 8486484168583169130568) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1728691) (lf 792718202718519322) (lf 1728691) (lf 1728691)) (lf 1026915282369413164))) (node (node (node (lf 4630683653) (lf 1117002667811340360) (lf 4630683653) (lf 4630683653)) (node (lf 103915460059277) (lf 116553870213172) (lf 103915460059277) (lf 103915460059277)) (node (lf 12691900403601361141784) (lf 630578719320277000) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3162383) (lf 96764003139632) (lf 3162383) (lf 3162383))) (node (node (lf 1695883) (lf 1008889885857579032) (lf 1695883) (lf 1695883)) (node (lf 1107989974287311014) (lf 8412616117599299239990) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9445746397716005126304) (lf 720657313635139596) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3195205)) (node (node (lf 88520954912905) (lf 100059853537320) (lf 88520954912905) (lf 88520954912905)) (node (lf 12027736546106405347334) (lf 1117018059967332410) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13355938164155175485482) (lf 792714905257377812) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3539321)) (node (node (lf 55528894275619) (lf 981879282806980652) (lf 55528894275619) (lf 55528894275619)) (node (lf 16040730831) (lf 1117009263874179148) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 93469226500138) (lf 16712130791) (lf 16712130791)) (lf 9329000500))) (node (node (node (lf 581639) (lf 1035944471856726100) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 119852807847988) (lf 3154468903) (lf 3154468903)) (node (lf 9224371956382669815962) (lf 720660611901636616) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244315) (lf 12348883032) (lf 3244315) (lf 3244315))) (node (node (lf 10805715085) (lf 1035911484024504344) (lf 10805715085) (lf 10805715085)) (node (lf 35738356244535) (lf 9150539923744552026166) (lf 35738356244535) (lf 35738356244535)) (node (lf 59930162274341) (lf 76972793446412) (lf 59930162274341) (lf 59930162274341)) (lf 3342675)) (node (node (lf 119857371897994) (lf 7114014760) (lf 119857371897994) (lf 119857371897994)) (node (lf 48933166948361) (lf 136347495530560) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407076245678) (lf 7674755343157132083220) (lf 131407076245678) (lf 131407076245678)) (lf 83571943604235)) (node (node (lf 56628540153895) (lf 900814488574951468) (lf 56628540153895) (lf 56628540153895)) (node (lf 1008921229322158224) (lf 9150566961834990714964) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 958573) (lf 111061412544586) (lf 958573) (lf 958573)) (lf 1008906381149601846)))) (node (node (node (node (lf 548883) (lf 9329000506) (lf 548883) (lf 548883)) (node (lf 57727649128485) (lf 8486529189186280128556) (lf 57727649128485) (lf 57727649128485)) (node (lf 102762974726248130400632900) (lf 9150612004428334268512) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 210014640652350) (lf 909828290939273254) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 221195) (lf 1035953265466703883) (lf 221195) (lf 221195)) (node (lf 11215908654132681310224) (lf 125351439925300) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6510338127) (lf 747672311913824264) (lf 6510338127) (lf 6510338127)) (node (lf 3178801) (lf 122052770775110) (lf 3178801) (lf 3178801))) (node (node (lf 1220629) (lf 9150539907251877609496) (lf 1220629) (lf 1220629)) (node (lf 5570601027) (lf 109956263641146) (lf 5570601027) (lf 5570601027)) (node (lf 135805726941351) (lf 855760900920426508) (lf 135805726941351) (lf 135805726941351)) (lf 3490145)) (node (node (lf 14966595743) (lf 125351037075496) (lf 14966595743) (lf 14966595743)) (node (lf 119860593516682) (lf 1008916274136842312) (lf 119860593516682) (lf 119860593516682)) (node (lf 13651122103079349665842) (lf 122052770775062) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 119856096297000))) (node (node (node (lf 1597587) (lf 125351036977163) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 4295442484) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287332425) (lf 134702523793446) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 101166479114282) (lf 3547567) (lf 3547567))) (node (node (lf 385041) (lf 1008889885857480728) (lf 385041) (lf 385041)) (node (lf 1387172460461588500) (lf 100060658925622) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1585320401457348688) (lf 882780299661443080) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440955)) (node (node (lf 10256524826167014998022) (lf 100059182432296) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125908377182403) (lf 1035944469373550650) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500509225) (lf 855771900063236116) (lf 66527500509225) (lf 66527500509225)) (lf 3342703)) (node (node (lf 6644097059) (lf 1035951066443415592) (lf 6644097059) (lf 6644097059)) (node (lf 5436465227) (lf 9150593976835685220424) (lf 5436465227) (lf 5436465227)) (node (lf 958549) (lf 101165405372442) (lf 958549) (lf 958549)) (lf 9060171828))) (node (node (node (lf 11074084997) (lf 125353654517836) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 126450682822708) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232909905995) (lf 828743704423596040) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195157) (lf 909831590682116158) (lf 3195157) (lf 3195157))) (node (node (lf 1433759) (lf 819738698957897752) (lf 1433759) (lf 1433759)) (node (lf 16644513974) (lf 954863182198439990) (lf 16644513974) (lf 16644513974)) (node (lf 6913040483) (lf 6493920523659648335884) (lf 6913040483) (lf 6913040483)) (lf 3260743)) (node (node (lf 828750302635262088) (lf 1008906378532012072) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 48933166964805) (lf 954873077803057216) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742765) (lf 936849887495585812) (lf 7315742765) (lf 7315742765)) (lf 3391869)) (node (node (lf 55528894308389) (lf 1116987273641361452) (lf 55528894308389) (lf 55528894308389)) (node (lf 1712209) (lf 1117012562409111628) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 104465953980478) (lf 16577781943) (lf 16577781943)) (lf 100059450884103))) (node (node (node (lf 40133852274697) (lf 1117009264881107028) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449468967) (lf 136347495530548) (lf 7449468967) (lf 7449468967)) (node (lf 6241869901) (lf 7674539163777948139528) (lf 6241869901) (lf 6241869901)) (node (lf 3490077) (lf 909831585313407038) (lf 3490077) (lf 3490077))) (node (node (lf 11879456905) (lf 954846689523925016) (lf 11879456905) (lf 11879456905)) (node (lf 4362592303) (lf 8412724203990356328502) (lf 4362592303) (lf 4362592303)) (node (lf 107598678076771388835266596) (lf 765699906978791436) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490133)) (node (node (lf 6241345557) (lf 116553870213160) (lf 6241345557) (lf 6241345557)) (node (lf 57729796874249) (lf 1035944469373550656) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906513073) (lf 81370840498196) (lf 15906513073) (lf 15906513073)) (lf 83571944030232)) (node (node (lf 88859811120685952419553286) (lf 900814490588217388) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107586579) (lf 8486529211176512684116) (lf 6107586579) (lf 6107586579)) (node (lf 2105595) (lf 130852622024808) (lf 2105595) (lf 2105595)) (lf 4295442443)))) (node (node (node (node (lf 1138821) (lf 109960223064128) (lf 1138821) (lf 1138821)) (node (lf 58826892337187) (lf 1116987273641803820) (lf 58826892337187) (lf 58826892337187)) (node (lf 117112149942421) (lf 9150621013826612281444) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018081) (lf 101166210678822) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269899) (lf 1117018059967332363) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 136347495776308) (lf 1466419) (lf 1466419)) (node (lf 12913153249393756454942) (lf 7010555456314998652936) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375413) (lf 114356189331536) (lf 3375413) (lf 3375413))) (node (node (lf 46732801155093) (lf 9150593950447406153752) (lf 46732801155093) (lf 46732801155093)) (node (lf 15235326147) (lf 1026930672914726970) (lf 15235326147) (lf 15235326147)) (node (lf 135255434215590) (lf 101165002047508) (lf 135255434215590) (lf 135255434215590)) (lf 3424613)) (node (node (lf 123705863954585) (lf 981901273039798312) (lf 123705863954585) (lf 123705863954585)) (node (lf 59928820162635) (lf 1117002666804346952) (lf 59928820162635) (lf 59928820162635)) (node (lf 2023651) (lf 855771900465889306) (lf 2023651) (lf 2023651)) (lf 126450682626059))) (node (node (node (lf 872488965) (lf 136348502523968) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 119852807700532) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933972287513) (lf 138001461477438) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227913) (lf 909820590197129258) (lf 3227913) (lf 3227913))) (node (node (lf 81605370723245044590002182) (lf 1116976278524985368) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578646) (lf 1026920777310011446) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025212065) (lf 999873890375745544) (lf 123710025212065) (lf 123710025212065)) (lf 3350935)) (node (node (lf 1253401) (lf 5100699688) (lf 1253401) (lf 1253401)) (node (lf 125908377182341) (lf 1026940568519524410) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030211084363) (lf 87970863185940) (lf 61030211084363) (lf 61030211084363)) (lf 3424627)) (node (node (lf 15235063971) (lf 125351439925288) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 1035937872572366920) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 84669375234074) (lf 2007253) (lf 2007253)) (lf 109960223064116))) (node (node (node (lf 13221601413) (lf 9329000524) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 954873077803057204) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12765570287955624935450) (lf 666607517547266056) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3277079) (lf 1071961177267748926) (lf 3277079) (lf 3277079))) (node (node (lf 1187857) (lf 8264961083723387158552) (lf 1187857) (lf 1187857)) (node (lf 16644513944) (lf 1035927976699068470) (lf 16644513944) (lf 16644513944)) (node (lf 15504023779) (lf 666609715362562060) (lf 15504023779) (lf 15504023779)) (lf 3195211)) (node (node (lf 101165808427144) (lf 1116992771199516712) (lf 101165808427144) (lf 101165808427144)) (node (lf 57729796874311) (lf 1035937872303685696) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941733) (lf 7674701299961603538964) (lf 1941733) (lf 1941733)) (lf 3506557)) (node (node (lf 125905692565667) (lf 8412535047308448284716) (lf 125905692565667) (lf 125905692565667)) (node (lf 12396644407632502259728) (lf 1035953265466703948) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988264583272) (lf 114361558630480) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 900819985864507399))) (node (node (node (lf 79791760605864921497911300) (lf 1035947767908483083) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819243183) (lf 116555346772020) (lf 12819243183) (lf 12819243183)) (node (lf 794717) (lf 87970057748488) (lf 794717) (lf 794717)) (node (lf 3211559) (lf 107758045675588) (lf 3211559) (lf 3211559))) (node (node (lf 14027202705) (lf 7822320290746845429784) (lf 14027202705) (lf 14027202705)) (node (lf 105015575691422) (lf 1026920777712959542) (lf 105015575691422) (lf 105015575691422)) (node (lf 1099008066820260036) (lf 909815095054909452) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3277145)) (node (node (lf 156136825372684) (lf 126450682822696) (lf 156136825372684) (lf 156136825372684)) (node (lf 114362699776136) (lf 1026940568519524416) (lf 114362699776136) (lf 114362699776136)) (node (lf 130857723101360) (lf 10738139158) (lf 130857723101360) (lf 130857723101360)) (lf 1026904286984699928)) (node (node (lf 819750800901554310) (lf 1035922479140929580) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295916739) (lf 9150621005030519259220) (lf 14295916739) (lf 14295916739)) (node (lf 2105581) (lf 828759099465662500) (lf 2105581) (lf 2105581)) (lf 5100748807))))) (node (node (node (node (node (lf 286725) (lf 123154362794042) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 954857686116761644) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698569875) (lf 9150593986731289870426) (lf 14698569875) (lf 14698569875)) (node (lf 2007229) (lf 828755801064947750) (lf 2007229) (lf 2007229))) (node (node (lf 684626317392527492) (lf 1026943869403299936) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12819226791) (lf 119853881704500) (lf 12819226791) (lf 12819226791)) (node (lf 14832853205) (lf 738665110377365512) (lf 14832853205) (lf 14832853205)) (node (lf 3162411) (lf 111056580591686) (lf 3162411) (lf 3162411))) (node (node (lf 1812127763) (lf 9150485864056349065240) (lf 1812127763) (lf 1812127763)) (node (lf 105015575691422) (lf 5100798010) (lf 105015575691422) (lf 105015575691422)) (node (lf 1892455) (lf 7453223273088327909388) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 4228112411) (lf 1008916274136809512) (lf 4228112411) (lf 4228112411)) (node (lf 58829174317131) (lf 1117015860944044096) (lf 58829174317131) (lf 58829174317131)) (node (lf 958515) (lf 12348751894) (lf 958515) (lf 958515)) (lf 9328558120))) (node (node (node (lf 1204359) (lf 116553870213127) (lf 1204359) (lf 1204359)) (node (lf 783720904639398026) (lf 954863182198259764) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002017000365523092) (lf 1130484879725854732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 91265371258918) (lf 3252619) (lf 3252619))) (node (node (lf 5167751181) (lf 136348770959466) (lf 5167751181) (lf 5167751181)) (node (lf 3959873587) (lf 981884780365168694) (lf 3959873587) (lf 3959873587)) (node (lf 14967070927) (lf 101164197281800) (lf 14967070927) (lf 14967070927)) (lf 3522869)) (node (node (lf 117108257235077) (lf 94561892663336) (lf 117108257235077) (lf 117108257235077)) (node (lf 46734412161093) (lf 123151745384506) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273498665) (lf 7010456383720266088468) (lf 57731273498665) (lf 57731273498665)) (lf 3342697)) (node (node (lf 1008894837821472912) (lf 1117009263874179112) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 51132727140365) (lf 9150539933640156676168) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056371) (lf 828753601236353050) (lf 2056371) (lf 2056371)) (lf 94562295316491))) (node (node (node (lf 2483134469) (lf 1035937872303685643) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 136347495383092) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526426767385) (lf 138002668781648) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195149) (lf 855780692129726512) (lf 3195149) (lf 3195149))) (node (node (lf 1695889) (lf 900803493190074392) (lf 1695889) (lf 1695889)) (node (lf 855785096552530086) (lf 7822320307239519846454) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1153045214564942032) (lf 74773770731528) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522881)) (node (node (lf 1261056275853262868) (lf 126450682724392) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12027628456416746422278) (lf 1117015860944044090) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13355938164705535475786) (lf 765693307493105684) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3449251)) (node (node (lf 15235113123) (lf 819749693805723692) (lf 15235113123) (lf 15235113123)) (node (lf 7449862223) (lf 1026937269984591948) (lf 7449862223) (lf 7449862223)) (node (lf 974951) (lf 90170691616804) (lf 974951) (lf 974951)) (lf 125353654517812))) (node (node (node (lf 73735) (lf 1008922873824018516) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 109958276907060) (lf 3288719399) (lf 3288719399)) (node (lf 9224371956933029675210) (lf 882780298318888968) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490073) (lf 111063023288394) (lf 3490073) (lf 3490073))) (node (node (lf 5435957257) (lf 954846689523875864) (lf 5435957257) (lf 5435957257)) (node (lf 1414162721943142426) (lf 8412670160794827784246) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1876069) (lf 666609717644263436) (lf 1876069) (lf 1876069)) (lf 3211601)) (node (node (lf 120407194820755) (lf 123151745237032) (lf 120407194820755) (lf 120407194820755)) (node (lf 48933703852101) (lf 123151745384512) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503516619794991923246) (lf 882786896731209748) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3441023)) (node (node (lf 125355399856260) (lf 1026915279751872556) (lf 125355399856260) (lf 125355399856260)) (node (lf 123709085524113) (lf 136347495776332) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905708437688) (lf 107762877661252) (lf 136905708437688) (lf 136905708437688)) (lf 100064886882358)))) (node (node (node (node (lf 286731) (lf 126450682773515) (lf 286731) (lf 286731)) (node (lf 57727649128487) (lf 8412724198492798189612) (lf 57727649128487) (lf 57727649128487)) (node (lf 51133264076821) (lf 1117012562409242714) (lf 51133264076821) (lf 51133264076821)) (node (lf 9445858999802391134396) (lf 855785095410728998) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 900803498022609030) (lf 123154631311456) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 35737416605737) (lf 123152416636980) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332690034767) (lf 828753600028393480) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391789) (lf 114356189265990) (lf 3391789) (lf 3391789))) (node (node (lf 12013756563) (lf 8265096191712208519192) (lf 12013756563) (lf 12013756563)) (node (lf 21475369008) (lf 125351036977210) (lf 21475369008) (lf 21475369008)) (node (lf 61029808136231) (lf 855785093665898508) (lf 61029808136231) (lf 61029808136231)) (lf 3342687)) (node (node (lf 6375858207) (lf 1117002666804314152) (lf 6375858207) (lf 6375858207)) (node (lf 99740291233317385788735498) (lf 1117019159478976576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 6979895318) (lf 811091) (lf 811091)) (lf 109960223064104))) (node (node (node (lf 1335435) (lf 119856096297024) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 1035927976698888244) (lf 1417261) (lf 1417261)) (node (lf 2015442) (lf 16845832352) (lf 2015442) (lf 2015442)) (node (lf 3326211) (lf 792726998811541546) (lf 3326211) (lf 3326211))) (node (node (lf 94567664820362) (lf 900803493189976088) (lf 94567664820362) (lf 94567664820362)) (node (lf 1387172460461703204) (lf 100062672142390) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332690018385) (lf 855758702970912776) (lf 53332690018385) (lf 53332690018385)) (lf 3522871)) (node (node (lf 116558232961156) (lf 1026915279751708712) (lf 116558232961156) (lf 116558232961156)) (node (lf 97926681115941660810297348) (lf 981901273039798330) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738633) (lf 747685509006147604) (lf 66527500738633) (lf 66527500738633)) (lf 3457387)) (node (node (lf 2885984291) (lf 119853881704488) (lf 2885984291) (lf 2885984291)) (node (lf 100344827939107644646129676) (lf 9150566955237920948296) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224480056518695862450) (lf 855785094605422618) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 94567328989228))) (node (node (node (lf 4630814725) (lf 1117002668079775816) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511141) (lf 119852807749684) (lf 103915728511141) (lf 103915728511141)) (node (lf 12691900407449987383320) (lf 630578720528236552) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3244303) (lf 909823888732012592) (lf 3244303) (lf 3244303))) (node (node (lf 1302663) (lf 1026904284635496472) (lf 1302663) (lf 1302663)) (node (lf 1107989974220161190) (lf 8486403093894271664182) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1153045214564843680) (lf 6051198665889813790732) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3162439)) (node (node (lf 101715631349909) (lf 900819985864507432) (lf 101715631349909) (lf 101715631349909)) (node (lf 12027736546106338197510) (lf 1117019159478976570) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 855785094202769428) (lf 1941613) (lf 1941613)) (lf 3187075)) (node (node (lf 29140078370853) (lf 1008900880973856812) (lf 29140078370853) (lf 29140078370853)) (node (lf 14966972619) (lf 1008926169741606988) (lf 14966972619) (lf 14966972619)) (node (lf 2040055) (lf 101166882226224) (lf 2040055) (lf 2040055)) (lf 136348502523956))) (node (node (node (lf 1122439) (lf 116557293109332) (lf 1122439) (lf 1122439)) (node (lf 4228243499) (lf 123151745384500) (lf 4228243499) (lf 4228243499)) (node (lf 1810525) (lf 6051225685288554807304) (lf 1810525) (lf 1810525)) (node (lf 3375389) (lf 130854232637528) (lf 3375389) (lf 3375389))) (node (node (lf 11879456909) (lf 83569997725720) (lf 11879456909) (lf 11879456909)) (node (lf 35738356244511) (lf 8265123229802647207990) (lf 35738356244511) (lf 35738356244511)) (node (lf 107598678076773038304280644) (lf 6272586616372495335436) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375445)) (node (node (lf 119857170497674) (lf 136347495383080) (lf 119857170497674) (lf 119857170497674)) (node (lf 57729259970569) (lf 981901273039798336) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960177) (lf 909808494495481876) (lf 16040960177) (lf 16040960177)) (lf 83571943735320)) (node (node (lf 88858040197222780681601030) (lf 7822320301741961707564) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728595) (lf 8486511196778003169364) (lf 1728595) (lf 1728595)) (node (lf 958557) (lf 114359947558992) (lf 958557) (lf 958557)) (lf 1116992772206690358)))) (node (node (node (node (lf 548899) (lf 136347495383047) (lf 548899) (lf 548899)) (node (lf 57727112224777) (lf 1026915280154820652) (lf 57727112224777) (lf 57727112224777)) (node (lf 102762974726248130400632852) (lf 9150621011627589025888) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 210014640521278) (lf 936849888703545382) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 352267) (lf 125351439925259) (lf 352267) (lf 352267)) (node (lf 11879702701) (lf 1117018059967332404) (lf 11879702701) (lf 11879702701)) (node (lf 6510338079) (lf 765686708141637640) (lf 6510338079) (lf 6510338079)) (node (lf 3211569) (lf 130849266532422) (lf 3211569) (lf 3211569))) (node (node (lf 3556941843) (lf 981868288764755992) (lf 3556941843) (lf 3556941843)) (node (lf 5033746499) (lf 954873077803057210) (lf 5033746499) (lf 5033746499)) (node (lf 135255904018658) (lf 76972793839628) (lf 135255904018658) (lf 135255904018658)) (lf 3514795)) (node (node (lf 12819095707) (lf 126450682921000) (lf 12819095707) (lf 12819095707)) (node (lf 119860392116362) (lf 1026930672914759752) (lf 119860392116362) (lf 119860392116362)) (node (lf 2023669) (lf 747685509408800794) (lf 2023669) (lf 2023669)) (lf 123154362794024))) (node (node (node (lf 1597603) (lf 125353654517824) (lf 1597603) (lf 1597603)) (node (lf 59926403964965) (lf 109955995090996) (lf 59926403964965) (lf 59926403964965)) (node (lf 66526963769429) (lf 138001058676774) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 7674701312056231444522) (lf 3383707) (lf 3383707))) (node (node (lf 647185) (lf 1026904284635398168) (lf 647185) (lf 647185)) (node (lf 1499191) (lf 954863182198341686) (lf 1499191) (lf 1499191)) (node (lf 1585320401457315920) (lf 909801896486158344) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473723)) (node (node (lf 10256632912558071889926) (lf 3892740136) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 125908377215173) (lf 116555346772026) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282128667113555558440) (lf 87970862907412) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3482023)) (node (node (lf 11208532131) (lf 123152416636968) (lf 11208532131) (lf 11208532131)) (node (lf 5436465223) (lf 8486529204579442917448) (lf 5436465223) (lf 5436465223)) (node (lf 958517) (lf 7453340374375221149722) (lf 958517) (lf 958517)) (lf 9328607284))) (node (node (node (lf 13221568645) (lf 126450682920971) (lf 13221568645) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 7114063924) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232909840411) (lf 7010429355525432049672) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 936853188446388286) (lf 3162391) (lf 3162391))) (node (node (lf 1695903) (lf 819738699360550936) (lf 1695903) (lf 1695903)) (node (lf 136351858475160) (lf 981884780365316150) (lf 136351858475160) (lf 136351858475160)) (node (lf 7181475939) (lf 828743704692031500) (lf 7181475939) (lf 7181475939)) (lf 3293511)) (node (node (lf 87971199090824) (lf 1026920777309929512) (lf 87971199090824) (lf 87971199090824)) (node (lf 57729259987013) (lf 981894675969933376) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693645) (lf 101165002588180) (lf 7315693645) (lf 7315693645)) (lf 3416479)) (node (node (lf 55528894341157) (lf 7379517379178834346028) (lf 55528894341157) (lf 55528894341157)) (node (lf 53331750395977) (lf 1026943867054456908) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023607) (lf 107764488863812) (lf 2023607) (lf 2023607)) (lf 100064618299446))) (node (node (node (lf 40134926082057) (lf 1117009265149542484) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449600047) (lf 981901273039798324) (lf 7449600047) (lf 7449600047)) (node (lf 761947) (lf 693629115311538184) (lf 761947) (lf 761947)) (node (lf 3522845) (lf 936853182003937342) (lf 3522845) (lf 3522845))) (node (node (lf 14026940553) (lf 981868287690801176) (lf 14026940553) (lf 14026940553)) (node (lf 4362592287) (lf 8486511180285328752694) (lf 4362592287) (lf 4362592287)) (node (lf 107598678076773038304034852) (lf 101165808320524) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3539285)) (node (node (lf 6241345549) (lf 119852807749672) (lf 6241345549) (lf 6241345549)) (node (lf 57730333745161) (lf 116555346772032) (lf 57730333745161) (lf 57730333745161)) (node (lf 17248690353) (lf 84668301131798) (lf 17248690353) (lf 17248690353)) (lf 954846692946640920)) (node (node (lf 88859811120685952352403462) (lf 954857684640301100) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12470404363979179180050) (lf 1026937270387376212) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2056429) (lf 828753601907441700) (lf 2056429) (lf 2056429)) (lf 9328656442)))) (node (node (node (node (lf 1204357) (lf 109955995140107) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 100059450884148) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510330671253) (lf 1117018059967381604) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105569) (lf 1071957877524906022) (lf 2105569) (lf 2105569))) (node (node (lf 1400971) (lf 1117018061242564708) (lf 1400971) (lf 1400971)) (node (lf 3691421747) (lf 100059853570102) (lf 3691421747) (lf 3691421747)) (node (lf 15101321435) (lf 792708305905909768) (lf 15101321435) (lf 15101321435)) (node (lf 3391797) (lf 1071971067906293840) (lf 3391797) (lf 3391797))) (node (node (lf 3556941829) (lf 9150611964845915668504) (lf 3556941829) (lf 3556941829)) (node (lf 15235375299) (lf 109958276907066) (lf 15235375299) (lf 15235375299)) (node (lf 135255904018598) (lf 855765297221779476) (lf 135255904018598) (lf 135255904018598)) (lf 3457381)) (node (node (lf 123705863905425) (lf 1008922871206674472) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535388921869) (lf 8265096218100487585864) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 87971265560602) (lf 2023635) (lf 2023635)) (lf 126453166161960))) (node (node (node (lf 1409359877) (lf 136348770959424) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 123151745237044) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526426865689) (lf 138001460543550) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260681) (lf 936842186887659562) (lf 3260681) (lf 3260681))) (node (node (lf 1187979) (lf 774702702281457688) (lf 1187979) (lf 1187979)) (node (lf 11437512780695877238806) (lf 1035927976698970166) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 141302345490641) (lf 74773770584072) (lf 141302345490641) (lf 141302345490641)) (lf 3375425)) (node (node (lf 13745439023113) (lf 116553870114856) (lf 13745439023113) (lf 13745439023113)) (node (lf 954873085387358340) (lf 1117012562409111610) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61030211084331) (lf 1071944682177413140) (lf 61030211084331) (lf 61030211084331)) (lf 3252619)) (node (node (lf 11476983971) (lf 1117018059967332392) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 9150620998433449492552) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 909811793030365210) (lf 2023543) (lf 2023543)) (lf 9328754740))) (node (node (node (lf 11074183301) (lf 136348502523980) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 981894675969933364) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12765561280206010400794) (lf 8191020976244990836744) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293463) (lf 12348751942) (lf 3293463) (lf 3293463))) (node (node (lf 1140957193) (lf 819738702179123224) (lf 1140957193) (lf 1140957193)) (node (lf 34638576050203) (lf 100062672289846) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 7453151215494289850380) (lf 15369789635) (lf 15369789635)) (lf 3391821)) (node (node (lf 1269787) (lf 4295442472) (lf 1269787) (lf 1269787)) (node (lf 44535120453641) (lf 109958276907072) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941677) (lf 855765298966937620) (lf 1941677) (lf 1941677)) (lf 3539325)) (node (node (lf 125905692565637) (lf 94563100737580) (lf 125905692565637) (lf 125905692565637)) (node (lf 123709085573321) (lf 125351439925324) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988264583256) (lf 12349341784) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 900819990092513334))) (node (node (node (lf 79791760605869319544422404) (lf 1035947770391609434) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040468655) (lf 1117009263874179124) (lf 16040468655) (lf 16040468655)) (node (lf 6241820749) (lf 87970057879560) (lf 6241820749) (lf 6241820749)) (node (lf 3227943) (lf 999906875724578884) (lf 3227943) (lf 3227943))) (node (node (lf 7674638256168252833928) (lf 8265042148516679974936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819284142) (lf 9150611981338590085174) (lf 12819284142) (lf 12819284142)) (node (lf 1099008066820260004) (lf 87970326183948) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3342681)) (node (node (lf 1279072873453092876) (lf 7114063912) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 13490487432) (lf 1117012562409111616) (lf 13490487432) (lf 13490487432)) (node (lf 1153052362329948336) (lf 10738270230) (lf 1153052362329948336) (lf 1153052362329948336)) (lf 1035911486239457304)) (node (node (lf 1035923583015338118) (lf 94565114150956) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916691) (lf 1117009263874359380) (lf 14295916691) (lf 14295916691)) (node (lf 2105565) (lf 7453277329477995986980) (lf 2105565) (lf 2105565)) (lf 9328754746))))))
set_option maxRecDepth 524288 in
private def p25452 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25327f0c05101593f7e07e8fdd8796036a316c62d01513ed604b8f508c9b1b3c31c40bd817a3ed43264fdb85160c0a7ecc3171f5d3f5e36886dd8ea21b727eac09f04f2036a7e9c0f903413f4614c80da873302841cc4fcf8dca0f727e6c07104f6036a7e5c3d50b053f160c380951f893f2606380d905350e5605083cf07293f1e15c8f329f8b041c7e1c2b91ea13f0615b83069f7f00f40544fbd84f615fa313c0e5077a189a7dcc3b500ce0c5c7dc4fbb80ce3ee61af83489f6f03941e1850d0c4d193e32780bc9f6b1d3c37283da9f67019c1af834c8c9f193c31e807c9f63030c06a829a9f5f15141c7462784320d9403386269f5b193405e41e983d207c239dc7570e7616527d5c2f112953d5631e86989e67019c7aa870d0d0607bc00980071e653d5603386410cbe3d527a0c09f1e813ea613f856c845706e41154fa78372097236cc6bd0db118b631680bc9f4b09fc2bc4f89813e3e227d1cf8d061d08ae04f824704553d360db8f4c9f4318f43244f9f820e04ca110c2df04413ca60388f289f3b30241c58bdc9f37025c1104f7f8b623dfa7ccc28f061d3e5e17883089f2b06340c58f1d05c63e4e3b286b38eae1aca325c6eb0d7a192a7c8c19503493e3e077825105353cd604d80ef04a23cd27c6c7450d853e2e1788f669f1306fc140822c9f0f046409089128c571c343154f8584f607f27c1c5dd1f0317cc3a187570ea93ca613d8f289eff17042ee47038eae1c0a7bec7570d663dc27bdc5c50bba0aec10783088d17196c3454f11851a158c2bd46b19e221ac23a2c7470e893de61f284d08de31d5c3784f778b6e0a841584f7585420aba7b9c197060d3dc615382f905c51d863b187611e393dbe1e680da9edb0f4c25540ab81d602aa7b5c1b703c13d9e2db82a11ecd1a1e3a786868cff1cfc33f4f6981e6068231ec73f0c793d7e035820d1ebd04d603481349ea301a47a84f67855e070c1714f658ec61ac27b1c0d7060d3d8605083948d2f16dc1578f1b0bb91a2634486970525022602980889ebf00fc03c46478ea2191a34ac69505253ae62ca85f31d721ce27aec6370c2d3d662d886371e3919f633e8f4f8ea21a2233dc06b1eb118b6326874f0c8902ae04d80aa8c4319ec34186210c5a18e436b8f4e8da7193c05e4627817a193432786210c4e18e43698f4f9e9e01f27adc73f0da53d660d881f09eaf0c5c1a74f5580f2001409946978ea21a5a7a9c0a10792036a328c6510179196e39f865a8ca3194477081329ea302f432786270cb604ea34dc62d0d353d3e00483488caf1d3c32b40ab80a202aa79cc0691e713d361438071058607f27a5c28306053d2614383029e8f06140994f45850e0b2a7a1c74f0cf5021e03780868cd71d443354f41837208b2367c74f0d9d3cfe05e864f0c4e1b4c1a34f3d83263cee13e83029e73041c79bc0bd0c9e189c32d81349e6b016c055465d8cba1cc43404f33826601e4798c6570e9e18e232ac7510ca93b660508ed89e5f18b4341472b8eca194e3ab872a83d31a0c05e862d0ca5078e0f1802103d105b604e816c8d2b02f434a874f0c993b0e2d28ec29e5b030c06283069e5701c41438f29836e07f2046c06f01193c9e0388287036e07fa792c0c3018a0c0a791c0231e0f00dc0f04ec180ae3b02758c5c70ea7185431bc7610c6e1abe3a985f282e302740b8459b8b823ac2180c5a50b3610ba17fc30101aa0bfa31ac6350d5d070e78386b0838307040e185ae9e4311f42594f1f82c605ea78ec5c10c2d3bfe77f86b09e371d0c34fc7570d3d18c63a286310d860c2278cc3d50afd3c2e2f984b51e161d5278bc5d70bc716e430d85e29e2b06f401c4f138b92185a788c6370d7e0c2a787c30b057a3c3635f86a98ec61aa2785c7570e211a86350830b0c621b0a784c7611e0f1d8c34e4f0585623b6e2f98edb0d41177e2d885de8e7b1cf42ca47018ce61bce3a386f28ccf1c043b1866e8c6718cc3334f038e0e1c5c35c4f018ec61c0277fc7630e813bf607c829a9df719cc77cc7470d4112c62588ef78e8a1d1c3894ef58b7613f430484209de7172417982ba9de3007c01a833e9ddf01bc07a80869ddb042c0944eeb9dd6330c1ae8cba8bd318742f44eeb997e33141b08cb88003001c000826703e23ba6149867b0e9e1a52773c0c3018e12aa772c5cf0bcd32fe1b8835b197d022603780f3029a0222771c6d51dc31cc432e4edf832a12aa27bc5b309ee3b762f9871d1db71d1c3ac41bd837606f42d74ed9879e0e6276bc5cf0bc53b562bc858304fe3b4e1e980da9da316742d4842c9d9f124425a4ecd81e601bc0a980869d9703040d4c0cf0349068e0d480c303453b262dc85e89d8f01bc07a808a9d8b0f64367874f0dc93b0e2cd842c886310c42cf842a898b1314261860e897f12fc25d860e8723028418c83909d8301bc07b837901153afe0ca84c1079612aa1c8c3c907213af62f983090eaa1d5c3604ebb88ea0e2c2a984590be61c0475cc7630ea53ade2d885dd09e23ad63a1871b8eae1c6a348c5f30d221cdc3ad4eb388ea0e2c22f43e788e2116a1efc3df07ce036a758c5dd1d5f1854756c7411d571d8c3b0416b822205aa754c5a90b3e147428b828903f93a9e2d88535088217821ffc5b10b8a177a1fec3fd07fe00e2752c2a705da0b82751c1bf050208122edc5b10bb5) (q (ReplayFast.packedGroup 6 0x1c0c43e906b090241cc435485788fa16c438b458f8de21c6c277858f0829211e23f832b075d0b9617882e48f93211c3a186b30f91211e83c88470b82215c44584410bbd41e642b888b20d617042ef843710d641de19b904187f2109242bd06b10ae41dc83c907b10d611fc820507b866e10a2834c0f9098e065476a5041a0d241027bcc61f1ef141e6237887d0e1219dc82050778b82211c83b85de863716a427f84fd00c60c6c19f5077a0d610ec4359075891241ce1fc84228f3b14c43ce506ba0d6120c42b46b58d6a41c677c8f76a0df175c164506d8aae215a835c115012a024c0bf90698cde3d943e450678cea1d52832c3230841418e2eb842c9deb0cdc77a50618c1618042bc505f8922117282ec6f50e96177a82dc5c10bbd416638887130de21d1420b858b0bbd415682a82b0a0af138426f8038a0ab16342ef505387f6119a828c40108d11f2604a80970f913f4614b8fd0a07311cc81c504f9f1a0c2a826c12102fd21f604a809908de1214244887d207221aa825cf650cdd412635782a11eca0b9a407cf810bb51f2640787c9208f0a8417342278372089a2a5c099012e152a822cf810bbd410e23e9041812a024c0be503da07a1c1281fc6b5207b1d142ef503b87960fac06d454b89ae152a81cc3f108bd3dce1418f72a06f01ac36b8f5b1e5e1b4c00781f0a06b026c07680daa067007c0f0503180ba02b2817c05f03cd403e07d900ea05b0d24326c64d00f93f760ca80fb1fb91d1e03487471dc604ea815c04301ca08641b7807ca053010c1ac83490c9a01ea813c02702e1133e28485668993133c2ff84c8a04b1004242849f08cd408e084819102d11a2611886888adf15bc307502181aa06827cfc2b91f3e19740f7501f80b202b280ec31d067d406e1fc8420a0333b6c159501784fa0a6a80ac37300f6190c37583dca027006c0564ff180a63fc22bbc27f053515d62bb85750c1d404606c83ec898b03e41f685750989403e26081a4a01b09f40cd8fdea017066c769500986220d1a803c063067d401623f85f29da70a2c769500385420b82800c6390cae3eb27ffc2af1ffb1a7c36083089ff706f40f34ff9826a3b843144ff781e202b27fac60b0c02160a774cee903e13fce0f886850db20d2a7f8c151010d0b360c28107059900a601481e09fdf016c0564fd98c7a01f27e2c05b01da02b27dfc5950d393eee02a80869f6f04f40d04faf86220d227d6c185020e04d212dc3e50b05095e12d860b04ad3e5676e84f48d1309940d7868904453d5e2f98f318d8e0c2a18ec31d063616ba772c0791e623d1a76bc0f3197f053402980868ec71a04770813a8ebf175c16742cd8cb604ea163c2c70b420b323aec107027518b6049862c83d301ac0f446278132189a3adc2671f6d1d660c28f948c4301b43104221812e08823abc0991f5d1d4604c8fd88e9f09cc7e24747877e3d5a39fc5b91dc91cf61db8fba8e73024c7df473780be078239ac373197d01f6033807c80f3019c03c407f80ce01fa03dc06700f50206033808089e716cc27944f58b6613d20f7c06b03dd02a604980a88447025c1114165812a05921a5c06d06950d260368348871b02641c6434780da0d1a1a7c06d069d0d36036834c83e701ac0f941f780d607da0f8c06b03e107d603581f4827701a409d413780d204da09cc069027104ce0348132856716dc15942b18b6e0ac215ac5b70569106e2da841a883316d420c44178b6a105a157c5b7055d089604b8224871f02641c745dd8b6217722f0c5b10bc110562da841489df16cc27744f18b6613c2399c5b91dad1cbe3a3873c8d5b1d1c35646658e8e199238ec7470e391c5e3ab87388dbf1d5c36f468f8eae1a3a338c7570ce1189639f86248cf31cfc33c46db8e9e3eb2364c74f0db51b1e36486c68d771b2435d46a78d921a9a349c6c90d2519de36486768e2b1c5c38a47078e2e1c1a37ac7170de91b8e38b86e28ceb1c5c33a47298e6e1cba391c7370e451b8639b86e08e3f1cdc38f45958ec6165235ec7630e510fde35e83f68e631af439a47278d7a1c9a387c6bd0e1d1bfe35e86fe8dd71af4375470d8e1a1cca392c70d0e491bf639886fc8c471d4431146cd8ea21b322f9c75f0be51d563ae85f28e731d542f946ed8eb617ca317c7590be5165639c859487ef1bb41fb40198c5e0062314c6290031189631280188c47188c00c4f47820e01a47a34fed81d601440434f8580e23e127bac5b71ee917a62dc85e89ddb017c77640b1813602c227fc5bb09fd07f603881fc872702841c9439781420e5a102c07104090806038820083ff01c40ff420380e2080a116c09f0459089e04f82268453027c11444238b7a108a234c5eb08d111ae2f5846a88cf17ac233408f80de023a056c09b015902be04d80ae89fb16ec27e45058b761412280c5bb0a01140e2dd8502885316f421444258b7a1092210c5bd0841109e2de8426811701bc04545e78b72179a2f2c5b90bc905ae04e816a82d302740b4416f813a05ba236c5eb08d93e1e2e685e29d8f01547634ea380e23a8a7afc0e51ebd34e67c38a4499fb33f40b98d389f3f061c03582b91f3d3fae255840108d53f8604d8fe08d07015477746698e9e19a2315c0190c561a0a7f4c09d03323f7a7f3c1b703cd3f96142856c9fc701bc02a808a9f570154766494d9f56) (ReplayFast.packedGroup 6 0x19ea651c36706ee1c4c0da8c7f098237aa63fc61f06a23a44730836d1cfe317c65284ca86cf1c4c0da835100de31fc6518cb3197632e41b38e8d196132ce651806f06a232cc66183531d1a32d2659cca300de0d441ad835519663a3630f8e8c9d4f1d847bf4e8d98be367e2688ca5829e44f2651c06f1946329c1ad8ca498ff1c4c21884c100de367c63f836118f531fe260806f18fd397e11c86949b3f13040378c7c9957030480942fd85fa32aa6bac3f91115318685890ca868700ac00d85bd0b760d0a62fc02b0036107c19f47c588e64312389cc5f0e2644b4448914b111214a43e24c5f9b3e06d2403c2f1100d316e2c682b08f8b1c4c896889122521f142eb8f7f0fda31663a18c538d3e432a28fc51f06e60dd4749451f9d1a0ddc74741b5836a01bc28f8c58836b35d4896806f00e2314c62f8713036a316c4488c610a1a14bc4448887a28e221a62dc06f18b6055a0dac1b51cbe1dec22388909cbf01bc62d8c50836b01bc62e41b3836a06cc2ca4c5b898231741ad8c5a8e2701bc2568e5f1d4e317425687129d4f12b489680d3019e110421a8875086212ac38987c88edf135c2a884f08e27397c8a1912d0e26110421a887522521f3c2eb847d0fde12d488c90ca8e2701bc25b87130e8a19940a5876f194e053c63e476f8ede3a9c3c1514f89ba13fa8a6c5a90b3a10ba8a5c5d3225144861a880d301820d8c1f68e9c9cbf452c72f914d229e0ddc8908de8a29f44b4749844108861e0c0a78deaa29b0d8c1b2914b1cbe37c4890c14f2241452e28f8d7586ca0d8c6ba51498d3e0ad228fcd6b06ee35a228dc51f0b3a146a72fce5f06ee0d8c7314e5f9cbe0d947364d9f804e006c0974cfb9b3e05cc67d51478ba644528a2c5c10c25450e8a2837506e6450c749514587ae44b48a2844110bd45168a1806f1975450e1af835d06b601bc66351418056006c2ae8340a27f0bc478e513d804e006c0944f39830a3ce2813c0cf204d44ee3a191398d3e0aba86cc1d51ee931b686c85e09897312c0b98c6ca26f1a847bb502d802e001c81651358aba13f2899c6390d9e0d1a7ffc29f1ffd40a618890289f7f3efc1575131a19e0aba7aacf55052544be06980cf224e12aa896c5cf0bc544ae2e7912987f210ba893c401085d4496892806f18f14496699813f1af51d8e3b181f6a247009c00d812ca243033c06081a6a23f0c2488ec6c70ed5446e34f82b0a2333be438947c18a1a314a3b8c7c10ee143068608f76a22f08341048dfca22b01c48725113810e00840fe40098c7e1b541af8347001201ea310c62103e144461888355068d443e0d6827503e144361ec8fd99fb21ba2885c319073144260e081fca20f115c0b2475d830a1d722fec403063e16ba2c0c26d03ed15f62be85fd0b0144160c5813a8e6303ac045468d84461a343988566a207413c2f0510187a20c7c1c947718eee04843b847c1823604643e050ff80e207fc01780daa1fb1d0c38d84ee8ccf116c333817ca1f70fe487cc5d70b5d43de26b84eea187162c2c690c2a1eb0fec260846920461f22879c4dd09f9225627f84fd00c62252370c55b014e0ec637686e1076143c6238849108b143be199833b007143b62ac81d1051e0912058c2f30615017602e80b0a1d716dc6cc50e9991e38441ac8e12a1cf381c70a85451c3d439626e851ca1c70cdc1bf50e18b62110423e90449d73172c26d8eb8a1bf00bc0fe5093a12612ca86ec5a909fd436e37a841490bb156c42e50d98e861a7c7bb50d785621a9c3a685de8f5f154c3d750d5890611dc42950d38136007404f802f03ce097a868c4f1219f1c7c35150cd853e046415850cb853e0ac2864c5d3085d431e7668ff119e9366676d8f749a631d0c34f8f7499eb027c6cc8cf502e634c267ac09b013e33d242ec55510b943161f88416a17f028404e8487217d430e20b82b121831a9c37b50bf87f611aa85ec48d08b5365e04e8d968d6f1ca435b4d99813e02746cc50bb89ba16ba6cec01d005e079a69ac09b013a33e667c8d9c9a2b357c0b98d1499f334d40b98cf8857b18d415e50b18d4e42c231ac6350e9942e61508f04a16f124422d50b5880211aa7d0c03d00f63e8439c4f0f8b8a0a9c1768f0ea16704843db50b18e9a1772857c17319fd42b614081bf03fd3ac613d8fd6847f16dc34f8717047e0ad20e3c5550aca3ac20e2c1c5038e16ba855c7030e2212ca7ebc1b703fd0e3e1de8317069e3f5c1c750a987820c5c287834ea14f143c1a643bf81320efc36d50a584e6063c36950a38b8e1852850c0f9213f065406d4fbb81e63eea3b0c7610e813ad675a85dca13b135c27a509b873e0e6c66d509999c6050c664509785a6179284ac0fb01da3382326c64d0699424e38a8754a123027c14180daa11f039c1b9807aa11b040c0838cca8c770c4c311863aa1171b041854f3780d23cda844c0630071421e1e285090691421677c86c2a1070be41ff8ead0c2d4206056825ca0ff09f4183507d89aa13c2451c4890c1d222e2448420826304240b4412b8262007c095479d8f3a228c30d888aa0f31c74396506d8aba160a835c61b0c1d225618c833e91171e7439988a290fb0a7c35382ae90d71bd43aa4857892211c425947c9890e0fec211479d90ae1d0c7bf87c90f3a22522a5c5510a95215e3e4889520da16c438b88571116))) (q (q (ReplayFast.packedGroup 6 0x3c6e78d85daa39b10dc8bf51cb8242430c8d251c982be41428e3d185072547161e48392a387028c13051c18a4617728dfc55700c946f688c8418a37704848bf51b98b6e41128bfd0c322fd46de1bd8057070146d678e8f310ed546ce1798ae2a363135c2a88edd9dba13c289dc29f227546be145857ea35b13748d5c5d30b5d46a67bb82b1053e2aaa8d3c5350a5226ea8d2d1750bbd468e2c586169def12cc77b85daa3430284210831900720424211519f8b6216cc54b519da046132a8cdc2ed22c54666014884c903b00a440e519785e6458a424c029109146560cb8302898b13141875193822a3dda8c8c035004604b28c7c28d061d3e8e7d185dea31b17241798614a3173f442bf51898242461a0e1c1c3200542e62db90b8a30f3ddc78d8f7ea30b0c7c18c84fca2e70f442bc503d8b8210dc81e9172a2c345843b35183880a00e25d9c43708762eca8c0c2f3146145fe2ef91218e861a7c3789120a2fb1c5425c517ba27617828bcc6a12195316e38b862f0e863be462d85dc8bfb0f442fe8398a2ef04840c0486b90d610628bad1490e8545ce1f890f0a2af10142d747358e6a164c8ab4735824210621b3c3670e6945b68b68c18a2e3432c8b7d085061d45b62488c0ea2d70c3c7c685dca0d7170481e45b98b7241aa8b4c02303cd1d863b085de8a9b136c2b2854ca2cf0bc45a64c5998b20ffa8b2c29f024231fc1ff5163a09e0ffa6adc1df0a0535666a78d5b0c2235628b0c7451efd457e77c82b0a2bb16c42da8a7ea2b7064406d51598e2e1d0c7bf515782420ac23dec0290f79455621a84371775454e2e08eb6a2a31d0c2ed514782420ad28a1c109025d4506142857ea243105c88cc5930561444e2e090449f033e042f0510d83220692883c435086e29a2333c4770ccd43f6073910c8dc3120c37050838b92420a87dc3d10725019629180648013039c00450f58802418a14ac0e90529429603590a48e8f06343a344cf878a133a7cfc2731f3d431607c81a49b27026c6c94cb9808e32e2857c27b2225429e0c49106a13b122487a507d8b7a43ea816c3c5214d404e238905e84b7187c12d422184de08823abc3c10ead1d461de87508b3716c42cd4ecf88e23b3a621c199188506ce0cc81b28ef741d43bd500f8aa242727f0c2f31e253d7e0ca900e8e73037c39c47af8ab61eba398c0510e613c7e02c8ff69dd73d841c983fb0632109a769c0d907253a8628786209d23025404b90469d1b0f4c14280da9d0f06dc0fe4e858a4e07442ac907c9d0709ec1014e81836e08020f9d02d03e539fe2d5851c9cfb03943104e6b8b5a0b2a1a5c311069502be07880ae8c4340b43104e6987a6066c255458183621602730c05f025d345668a8dba9c9742bc6d14e298912108a663c0fd01f21322662c5d509ba145a1b3c3671dd51cd61b38cc50e6a331a28fca6302422e821b3c3670a3d389e2eb82ca9b2701bc0758ed29b1f197409c4d8d835a09cc0f74cbb81d63f82655c3fb08d131a60cc813098cf11dc78f4c638b5e0c7462fc4e50071310e1e784630955219e01181288ef3174c28b467984f607fa0dac55709dd01962e184d521fa1772014c1b50052019433c836306ca364a33cc06f022a31ac1ad835518d2319c433843100de130463141db8c9219e40ed476d8c263ab42ef4713822a41d20d9c46302e106a60f0850280cb00a43898c43036a06a409f802906b200fc1b18103022a01c403780651956055c3b68ca518be41d424f87770ef216d41f88473082a1bbc780845908b60ef418b8185026a196433086230db20d3c2e381b31b9532ae1a18c4298bf00a41b283631d41310e01481a906ca0d7c890477b8862034c067877a90cf0d4406980cf0056006c218833f0ef71f2425541a980521c4c0da81a90ef60d0c1a880d301820fb23bdc141022a01bc0ab84310ef6127c655902710cd1dee3bd912d08821e0a433c06f189506a60378c7d00521c4c06083430351131638a86c48987167c2d682ce877f040c09a4377831a04d2014cc4310ce06d401483bf1c960ddc72643bf8986310c0da8867098a04fc072811506a2033c03880650a3e317c65d83771c523a241338f5f0c72403c1df8e94997704fc07280cf00e201947138e8704ce3d7c31c900f077e3a4262fc02b003631061c887c9067d0efe0c683be898b36341bb8d8e8987317c4334343898210c2014c4c3068600a2261c3512282317a014c301022a0d4406980c10056006c28f8c5f07da131419f83410986108c2d484ff049e00a21a1c35106863102621c1b51956033c013816919f53106620836f188500a600d802890cf06d40378cbb00de0d44015801b10ce1024208833f1961219e037811510ce39846558c4c9cc301bc813817318e5219e3e48431093e44b4433844110e9367e03885d30a39330e2e98432997308e4054470f893a1c3c3304cb38d4e0ad20dac1b5194b12342184ca38bba31fe78d82b08e2701bc1b38eeb0e260d6c6624c5f98be39f41bb8e8098bf0db41b78e9286cf0d8c1b3471380de3bac663436786be0d9474e41b586a206d4389836718fe0d7c1ac83631946317c74284bb1d05328e1b38c7f06c60d7c0da87130c3e328c6cf8e68994706d4389836718fe0d8c65183651be1328e2608ca51cd531fe1b3851f036a1c4c1b38c7f0982328c6f4467b84da) (ReplayFast.packedGroup 6 0x3922958c07101a24ac2966c0c5018e15b264dd2cd19354b561e683ec9c930aac01c4e2387960fb2657ce49195e08347114eaf85e60be44af4e7b80521e3a47fc28903fd23f647f88fd088a2e7a47fc43f086e23fa720c5c11d5d370e7208e7b05be370a969c6130c32171c5a782f1171d1db62e0876ca5a33dd42a98eda920f11ec483528b96260be4561490787ae12e221cc439120e4a2c5f952cf8aa62d9a52aca5514ad4b361098207191d4b2e7ee8430a59332a4722820d1c394b1e87792c58bae101415585aea4f314a449d50a39cd21d7a60bc619214630342488c16a09316dc8244aeda4f22bb2961c437154949ce9398b6116f210d45c35273a4e610ec21b8b58a5830bc41704c9b9c16445c64d52bf855a0c7295ecb0905f22ada95dc2f305e22ac295ccb7f09222e1a95bc10b021a16ba95ad1611c16084464d432188060c820e1cf7505e2070a959c2a1053e2aa2444c7970a562222698cd311efd4a6e94d918ca563033c18182c6886712942195161841e08646474913a2c24512482c913087610fc4824913974a111c48944f58b8a13d2957c3f108e64a12956c5d30a314aae1c091b7010d4aa616e82caa54f0f941c052a58baa1462951c2f306114a861918064a50b4a14357526da23a18528ecc29f24d9403e0eb91d9201d49b68988422a42311d49365131822a3c12832d13109e1317e2e985af09c6317a45ac43f11693efe2c9845a8ec3135c2a892108d4717043b044f583ae15642d98fbf07de075c14f82af0d461c7c83284f4a42314c490851fb8ab2154450e441381d20f6a207c5230a6226d2206c413081a103c8fd4fbf853e3efa94fc99308ea26a294ec58b07cd4a6e78491eaa53316dc7ae858d1e094a5e16885e491570744455529586164a4e84282b0a5231a7c33143ad895e0eb24f7c53313dd27fe2a389fea36316cc8d8528f85124422946c4fd00c60782757ceaf0bbd4a2e2218ba6a513035c1f651138b62444a943c4030b5d4a16780845aa50743bc27e528185a2179a783c0631e0e0cfa93fc7170eca186293ec3cf072549be3bc828903f9483e14f8f04a41b10fc906450189ba14028f4c55d229d2fa60e48bcb8aba13fa503d20f17d127de2ae91e8896312c42ef49d393a6156c2a98a0693a72f2c2aa89f69397272c93789d2a4f70fc41f34eb387e23aca85dc5bb217540f61c5903ca08b17cc35382af0b1a4112509c3f1216d27e650985530aaa27e2509cbd90ab6284a5d1cba30a5214ac4c244398872241a5dac437087610fc47f4ba3974614d44d14439887210f45da527995f610d45695277853e171415d5273a4e62dc293ac28f0611441e8838a69152210d453f5107a4ea441c2208a5ca4eb298421d8a78a4e711045aa527195ca10ec5654907923a241c21a89148ee700a43b94f818b623e02937c55b14e53c162db8f04a4db1abc7808eb2a4d70c641c94c7f98fe3dfa88cd11908b549a693485530aaa2802934ca1d0ab62f9a88fd11f0c29499e0e782ae837b06f40f0526582424942931c1cf23d549862e291b8a4bf1c5c92ec6c1061d496e11c82b4a2730c641cb4eb79efe3adc3a18591227144c62c69130a4b345d42f0463185d618c292bc11520e549562db9066a4a7157428251c78792471a928c47d02f521f62ac887c925b075c0ea892c90fb075c43e524f8baa13942d752038b6e480a926c1d703aa24ca925c47d08ee301a924c07702953d8e06c8f62a48f11f423b8a80a2bf16c48af5245853e435a921c5b1208949062978970901f16c440752339df21c74159923309e948fe24383fb08421f2491ec31900c20d028afd1b90c5e16348af523b87f6121c21052398aba43ca91bc4e103ba13fa91ac1cf136547ee8fd900e98c7174c631523386460454213523188fa2a42917c48308fa2f6a913c47d244d48b608a87c8a4434884865522b88fa48a62418b66a44f120c5eb522588fa120c5375223890629c2910c115084506a62ae81a890fb16dc43e521f8aaa0a3c75e521d8aa615445e34be988ee11f45f446318c621772395c5530e55486e2b1828d0afd3ffe1798ffe9d6b154475a90f68e57136c3959212a1b7156438b4721a1b61c8290cc47308fe29b290bc11d082d48562aa8754a42715942e38612a423074475b520f88e611fc23c8bcea41b04748bf520b82e60eba904c5a10b56145a903c74302324522857c0f5215d481639286d6a4071d5433a8180a403146c2728f84a3ff15542e090e0a3fb11f45b851fba19e0ad27d2cfa50b053ea67d48582a3f33e1c54650bb8bae42ea89dd13b07fd104e2ef87430e361a7c8078413056947de09082b5090247d62da8edaa3e7463c2bd51c18b8647028f8c56323d947be14f8ef2a3db0a342be51eb853e0aba659ccb30be51ca6376872909b547a60e4914ea3cf029c0c051e59efe0ad415884eb23a5151e2a891e4835300dc01181a889b7136c2b28546939715542a989ca9e330f942bc4bdf851a3c6243ec87d0be527fe5ef85590aae27fa5efca170ab62f7a8f2c5550aa627ea121c6910485478e05387550dc60eba0d4c31f063206a28f0c43723752f16240847d09062f128efc483179947762418b62a3b70bcc7ab51d9a19e0aca8ebc1d5130129562b28a54a2f30bcc8bc51d58aca46328e9c593083147462a9855117ad473e2a9855117c1)) (q (ReplayFast.packedGroup 6 0x3b16762932ca717062c1df538985e6413a8aac19d094a132a827c5c5209d41a60908bf297632ec48aa8ba092232fbc2228910923710dc21f891a8c0b18142fd860320d14e1e4038578a0d30f9412d90691ef14e161f485828b3315ac2bd45978b2e1664217538383aa34c29c0c4811e09454663484668b1f163c8a8536ba6d641ca9bfc1d51d6d4b5e2b08f229f53158427f4d95a5ae00e2403c3d31f5118d617c85c50a56201c31a8f7e900f07b44034189830a06246ca537d85460ac264ac215040e32529bdc3f926f3175c21753778b7a17ac243860ea6eb12448a253738c12183412e537187f2418a9b7c5c11d694db683a848926d70184210536985f20a9c1704d9b9b3633da992c109021a11a294ec09f050a4c9288ece530a1a383a0fac27303e936ae04b80951b552afe58882f9157d3a861e28ea09d37037c03e4e45850a08b26fecdfd1c0639141038e1c9bfb37f410a820b1c1537f66fe820f1bed184e2488eab1e024a743094e8ba23a02c2716c4c701f6132a715c5b509021c5a712ce251c563a242878e9a9c4b3a2c71285091c593a2e286850b1d1542ce85988029b3705cc6cd5367937e25240eb8932a6cb073c0e88a96a6c74d8c51681cf13b94d8e0ea81d1138d06f602a81bc83b7011c11c81db1971437e86f80da80f3010403c5361843202029afc04100f5080e10181ff058a070265eccbd08ae32da03cc21300f14d7631f86fd08914d6e18b83bd06914d6601e807aa6af0f249354341803e0d029aac2a705c533be04b809519dd0d0601a8340a57f00dc01a92bea6a701540f381e126a3158427e534f837e0a040fe534d9d0e01540628086a69730445fa84371839443e285910f0d0a1c9c29b53498022005c0f453478aaa159a832c31924f90afe034806b057d3ade75b858920c94d16090848122fd3d560728f5500f927f64fe8928a6870ed41ed49fda25a280429585310a6a27f44fd89ed1ed7174c26e923923d20cec7b5851c8c3b18743995341822a38a2271c4e30a390c7e2d4846908d60c7c93e533f8b5a1684216533d880a10ba99dc4770e2d4ce62d8848322b14cde03192ea9e073c0c22d4c7581ca03a463a51cf8a1e142c7314e7d84ce39f2314d1cf183e155c5f3404f8626013c314464f80ce193a99ac09f0136095c3c25333831a0efa32ac3c32221048e32c865502454cc604f828101b54cb61de8317068d3b2e0c6813a995703c41e480ad00460e62444c8890d81314e2438caa9137039403e48758d6a0b8a3bdcf1d18a61d92069c5cf1d961e5c44d80d3088a10dc013801b0bae21d4094877b0eed21d603782d502b91f3e7848f7681a71f3c99685d70fde45e4069812110e94cbe7f0911d25c1226e44d932d225a034406785d70fde0c1417982d51cb14cb62e7883c9137329444d4ea788f61c5a44dc7970b7e177c448c74b0e2a3c82444c6b310bd221e09090ca8efb46fc3be485f85420b8a418c55722b1201e15382ba8fdb0cdc89a40d38b9e175c3f7829f0f2e034c067919908621dec42f84ab022a11ec91d83371136155c78247978f2e1fb489688908fdb1fb44448431091a3a9c40388308fdb1fb429888868fdb01c428d85630b360bac99687ed05e620c2996c0710baa2bb42d582cea60315746c6c33721e518ae0d6862b1b1900261db8008852b09ac14a50f78aa243da6c9c19b1b2532e60708cb8a4bb121498052378ac248da8cfc5b7233d496e2e8861d252d3dee2d88f7a8ca301a43284f39812a3ce28b7c23d24b508fe8b78f76847b08f411f925ca4b71c5c31786c11df2496c18750db8b66436a995c1211eed4ca6305857ea64f018419f532581f63dba991cc671df73bec7bb504fa09e1772949c2a10e03046486b441788ee0fc408d84170e02319a7d4c27f2141361e94992e097e33ea42bc4bb3893e2ecc5d2844117e1329e6ab8ca7027e361a990c4911e254c7e04e80a108d54b5e72492d6a63b16b4837531b85420bc435053198ad21de298bc59f0b42044a166c2cd0cd94c5626f833509f94c4e239847f10a516be2d5859d0591145628a85aea6230fc420c48d585e22352987c19b06052bb62ea851c95972b2c5765309a6120972986c2ed0d414c2e7c48519261315ac116422b845608b406280d9050a0fb42be530785e6287a943c5d7250d4c16966857ea607097c130829704594c0624f9050a433486453b847514d5318e1fc8c62a5ff0a8497b52df839e4b7a97ec55b0aaa2caa8abc58d0c2d400e2ad855516d5086e10d90029bff174c8ab4dfb85e24b7a683cd071bfe08cc6fd52fba59a15f2975c0a125d54be6300857aa1f317ac87c52f785e20b8a97ac0bf01960a6a87cce4921f108a613c8228a1f3100487c41a983520e4a979c2db1cb14a260619288a5e3018c27e52ef9e4a405a976d2cd0aed4a362d581bb251940ce0199032a5d70c6401c52dba5b62c6c21d8b30a5b710dc96d5271850608b2565d27108822b2a350c6a1055d45762db915ca5d344bc21852e79c4e41bc972c28703fd4b8e145856ca5c30bc418552dfa4ea42147ba52dda4fa11aa565cac7159610dc56952d58b064b542bd42bd8b820af482d52bb931e26e41eb899aa517175472485aea22f4aec9454eaf85e22a824a6ceaf1299326e64d8c83222e37da96dc441162d4b660e78f74a5af175c8ab4e498552) (ReplayFast.packedGroup 6 0xb9430a85451b6d1e4e7599039104a0bc417285450c291e462a992108f0b009429587a1047e1e441c585530f3216c4394463787f246aa0f2c0250f2614c43c380250f2614c404f87a1017e032c31b829b005e00740f28785047e028404d81d71a0e0e2c42a479988a2435231bc6370fe11e562d88ebc8c6f009411787930a6208fc22885b1003a00bc0f39335051a43543d0878b0aa218da3c9c837101a1f1c3cc801d005e079c11f809b013e0bc496f87ad04ae0a340b1888906111e0640190b3262118de1788ebc847f00b400e823f025e009485f8795217e08fc08a87c310a6435401285b11106154c31b81c9196518de2ae90bf004a47a4282887f066e1e4a11fc0c9017e18dc11f878103491eae06480bf034908fe11f8637019202fc83a81a4847f214c31b87c3004a16c443287cb047e1eac3d79067109508fe09080c9017e157c0d2882f22fe10ec420825b051a08fc402484b814e45da31bc637004a212c3cac87b0a621e52425c6370f860094425886920ea41dc43c8441108121a604d809d114d212e01285b11106435442588648f2714a44204637804a42fc42888690f261f3467a88a50a8615143dd85b10c6e2262425c12111091e4e4258025013a42fc42885b10f2604848f0888524ba223a3c9c0250f2614ac436484b804a42fc2d891e90392212c4288cf5114a22142a181211b32200a425c025217e214443991e12396223c21d84851ef2212a44cc5c10c2a0bc43db48699132229467a90bf004a150c2a28c5110d214c43c94c51814202747158765080211b42469144989b04849c04899804a226429887a098970ffc77f8ea48fe31fc401248a79c9634ea428c48109062142452c0a10136027467e8da0910b221467a80cd019615142a18d3f0c5e3be415a81c923d215b2442c0a10136027467e8d2890bb122483d4855804a21542988790909f16c492f47af90ba1ebc4fe47f1906e14c43c647cba626219423a88508f830b7416447b19d163f823d2c3372035194613786508f03027492e472785e21d4a0e8c21f03a114ee01e853b1d361c9c321467d88fa3d5a09fc13f1a9d179e1508d86804b44b401242fd8c021cca012c81b0f4a009410b8219107e1f4c0e1cf750d3e1b040e18f8b05be0c2211ac47d24bd05de7ad932c804b032c0178177004a1fc411a81ff0aba3c5c45287a5103614b4427825b05fa22146fe81c9114e1f4c2db922f25a2218a17ec0250fe208d478b88a50f4a00bc06581ff05fa32543d845e5873e02f211ac7f1004a0324016801d0cfa174411a861b0bca0b447e981290bce1f2c3c0811918a1179e00e802d025200bc06581ff0bcd19f640d87c10f4a0a343f8883f01961f4c33e88a5005e07fc04e8c4b1c2636c410582df1ffa3dd2625c0cd01961424286856d1c3d1f063d287f102ee032c452852d109e00bc0ff802d003a22143e090e3025d227e0e48d988f831fc445280c9017e179c95381a48bcf026c04e8c4b0f82179a442c0bf0136007404e8ecd1fe2179c2868d971a5e05cc679467d8fe2229401780cb03fe02fc00e809f0cfa431c703850d1c651fc60bb91e903923e1c3d8c81b0fa64c6c41f467d992e143464545e799f634da17ecc9f0a1a3232012c025019603241824025a25a20fc3f8881b05da009406480cd017e032c86f82fd114a0b5488e417782ee44b444f93b9114a0bf606680cb0192009405f90df0a36158c17e45cd8b4239fa17ec7f10b92206c936883e8443333c2758cda82ef08840bb82358ba202fc00e9281010d07462b28e3882ef173445387a5113e026c04f881b107e0bc46ce817704ae1ec414781d1043e37e20bbc83f0f4a0a3440d88a70aa216cc04d87d303aa34140bb8f6684430bf406580c904422044181883905e2032c00e802f03fe1e7c0f38c9104163212110c2fd044214342f3852701960324017830303fe1e2c11a8c908bcf032c064802f101a0c0c41b82f103fe32421edc0e3073e0f6a17ec2fd0b9b032c064830285fb3e1c17e4235803a00bc0f3809f013a0bc441b87bb0f1a075411a417782ee3af217ec7d3113e007404f802f013a206c3d281e703aa321411acc6f05be3202110d3b70442229c0508cb7113e32f49538863110a213c1948cb0844317342f3809b0192007404f802f04420b440f38c87046a095c7e98c7a846b026c626809f192e08d497a8785042a327a110c507019600bc0fe8c93003a4ed404f8c970416088433e867a8443027c64b81b1013a31cc04d8c4d0196032411a822105f94ede9db912d113e4ee629387a4910b00c400e8863068a0e2c85f8884997b227c06680c90062007465e84ab217e218c1a28877065632c265ec09d18e6028465e8885080211b29dbc79f0196007401781ff1926082c9dac1e7190d4ece29881d522eb45d47bf53b18aa64ebe2418716a75b11f42408b30a75717c49bfc53126fd4ea623b8481165d2cee23b847d16754e9e23e847716f5356e2b0833d1ab54e9612f93a381de02b2936c2f124da4b8208bc2a5022e0ac29d0c47d0e2d4e7e178939d91124b829cdc19320dd4e662ab8eb6a72f3f3428c5395820604da9c9c3b706994e461788962a46b171485891ea939f250c54581d1139d24b64969235141d4e3e2c882aea6bb4d7403d43f78d9e1be218ac9150242234a00cc31507ee00629c6c6cf0d95)))) (q (q (ReplayFast.packedGroup 6 0x4040198539079a0f4c1e88ce119ba339466f826f040a0adc29b8cc91d960c1e771932c84df14e428383d119be0f4c6728cdd04c604040198007045a334c1378cd9060e32f615b8747199114e665b8263004e00b4019800701b608b4669826f19b214e463d45158a26145265bccd104e633641318cb1800e0c0a3d6c4af0f59327e2a28cd2992f0f1466e489b841a226a0d3c13d034d324e1458c8d800e0c12645c27f1edd308e15c8d8f03e92af67978580914b0dd4673461181ce17f20cec3532011001e2fe8ce7033a33441088ccd0322064c6648ccb19b20ae484c86111f3e3b84003863f1149257e3048582924f03942fe407981ca01e2452c07f0cd70d9466e4611832233247a38cca8bfb088462442c38ae633820cec221033908de4528cd8833b312484c8abd199a064c66c819119960b0c61181b7037e333c66982df115a06744b3895f08fa060433b86750be61b1411b8927231e095a161c221189242646738c49030603546138c251916085c10c8ce5199e335c66a8e8705860b0415b82c51992336466681911dfa332c84682471e8e334c32c82df0cd6429c0b2861119be11442fe8ce8957b338c55e8ce5191706546664abd99ba0f0c664818301aa07fc0fe8507056e3374673813906c22aee33086d90699243e0088cd3069e141c85648fda69e025c669473d856e07f21aecc8519a9005615b807300da0edc07380150c7218f43678f4306ba33240f98cd1058642b466c835719a507ce1b282110a1a07ca00ac35f01ce04f49b0808126be33541088ccf19a206dc794801519910d761db8c490a0e3eca00ac0e704f60d740128071027a0edc15b82c3058a0b040ff8cd90a0e062c8148cdb11fa333c9af86390d9e195c39e8015026523f60c58c27184a305c03181e10202091c3288cd286af062c6284221999a023e4878cdd011e339c012806f11fa33847608cdb0622335c7d58ecd0042088455d88ff06ae33a255dc1fb2595088666b8ecd0042339c47e8ce11d823eac1108153011e4d3c85782010a022af2487ccd7011e339c012806f1f56333c10a8abb19aa338413d92ca811f334467380f3191633a46468cd5121e1a0c0478087199e0d4402b820b0442443a645ccd119163354646ccdd121e339c1078ce311fa33847608cdb06220d8428682671f76333c0d68ff2991715cc47e8ce083ef062c03482b90ec61b4c7a8867f002607da3b1c00d001e1d8a643cf5f199910d65e08c19086a2ffa29ccc870a723122643ccdd19ce03740208365042e01f43208c850d363354118c26504620a4a642c0f91999320e0c68cc899031b3c4528ea319ba141c44cc899069931ee66b8f4d199d07c600a8017026a19740f84c738daa1b5c7708f2f026a004c0f84c6f80de03d406d4c51812e09bc3694c17863a42225dac50d19cd2afe0799095189214dc109804115552af66698ccf19aa095c1188215125d2aee10b88fd18912aae073807c91fb03cc1ea88fd06f6023c487c15319ad113e37f844e91fb015c7668cd691af03a41ee453786b6338a1abc50919b608841ab9087240a14da46ac07f0422085c6688e87199d1a36138868c914b0b0c66b48a1841e339a44fc29519cd1c960748275041a0d7c75046bd804a339a29cc0f31999133e7ee8ccc892f42546664413999242647e34295913e104c24b82948827104c24bc219042a312466b8ccf1f563332209c89f0a120d7413580e9076e01b4611829311420d2436b8f5b0e4a1c3437485370a72133c9a3841307ba11ec86d86af0eca1af42a586d305ee125c78e48a184d603a444f82930a120d741db806d00220d3436b8f5b0e4a1c3437486d30a724d1c20983dd05ee125c23d8f58913f14241ae83b70d323d6c1a6489986c6338a447c50f06220f141a746b58d6a217a444d275210a499a21cc43911fa2ed42238441121d221630a85c1182d220e5c0843716e521fe8b38b8c90f721cc55e82f9161d21ce17982f1155521b655f82f305e22ab2434cddf18f2050c6bd4865a22e216642c82f10f160bcc9614859a57a10dc55d82f916192156200842c8f5b0ee43d64853886e0484528484b96f2048452c48419c9241ba41dcd9b1a6520e684d8d64906f20dc6b683a119c120de1d2839b19bd1efe0738fd90f7d20862dd8fe6902301cc08a81568ca3025c32847f1804202b23e5c3190f951f3606f8fa08f970e4c93e839701ae05a423447c780c204ba3e1c059025d1efe1cd93428f5f261421b89868f5b039c80a40bd84de02f23d0c2dd20dd0d1e00a83468f3f1e7c7018e1d041232a23cfc79f0422082c641479f9bee085c64744c9833a13223ccc19d09951e4e95a92c88f1b235446b478b85e20bcc554478785e63aba3c2c5b70dc113162e8929689671314259478180ae022a11fc12123a63c120f2c48109062f22012c1e50f0a08fc012879f0f1a47a40e487870f421e2a012c02503ca1e1411f85350f2620543cc85b10ff6204491c87ff06460cdc2a987550dea1e023c9c78503ca08fc3c987ad0aa6209442c87bf054247a40e48f750d3a3d940b192f68f5b20ec45091e90f9a07243d0c1631f151e4e0f2823f004a1e643c285b10f2622848f4889f0f991e4e06580c9060608fc01285350f3216c43578f651e021c5c3b2878503ca17040b187930f4220e4410930110591e86050809d05e2) (q (ReplayFast.packedGroup 6 0x151434640b5a69e3ca412f408f86be2aaa00ac2211892009400a850703e6023c66881f11d6209dc667804119ba14241b28ce900fa0f4431c813b19bd023e00a850d19b900561108c49011e01c466882110f36023c05a8015000e34fa00ac5d500e21734165851b19ba08846248015058502d604780b501a2323205ac221189201c46688211016a33641398138811f00941108c490022001c6138c25011e084410b8cd1199e335c7e68f29036e0b141d982c1016a305c66d8cdd1aca40a2047c08f19d200941108c49000e03f466882831faa036c66982090cf63d0c31c8081044219ac62440fd8692023c6748025000e3f3466e9209046e33841e483cb19be33941108c49062e03f436c864306ca001c1378d6500fd08de1108c4906ca00940088c27184a18441a78ccf1e5206dc2ea8c1719b608dc02186d90c862aaa1a4c025069233440f88eb1199e09dc1a78cdc838307040ff434f844231241b28041076619321a4c08f19d200941108c49000e09d414180db041233741e28278850709d41108c49076609dc66e827986ca188213bc221016a3122047c025000e09fc04780da83e708846248211042e33447588cce811f001c012808f19c2088462483d119be33747dc86d90c861b5c7978f5b01320f4c67283b306ea184413f81f319a209bc6b2807a84df088462480050082333c65e8f2883e708846248007214a07cc7e08cd8846f0edc1a98fae83ef33a41e88cdf07a6339429b8317013201b430883b3037e334c1328c831e7d07c60038cfc8103426404041399992062c20940b784f643fa05ad099199200944938cd50c2233840038073041233741b280b7016602d409c8ce51fbe0f2c0388cd118de14340f88c73069104e684c8cc900e6082466e8365016e02cc09c81f7069a01c42868cd082730d9436a86d91dc2190c09c8377056e001446a42099892332484c892719aa09ec668827d19b2084413f8ce90a1602cc61141f7800e03743088ce1004a249c66a8c8b19d2036c66e83c901fa0c5c66f413b8d9e4cb207ec365210d023e07e8c8a802333746978ccb00220f0c1de83b719ca337c67084631d7e3332008c027005a001c0088ce5027607dc67483d301b6125c6668cdd046e334429b802d004e07dc674801119ca201c66a8209011e31245da8e7c841307dc674823719a200446728027005a333404788071892083466a41f7999a09dc09d801119ca009c6978ccb03ee33547f48ce1046e33441378cdd0a1e00b404790a10a6e31241e78fc9205a082466f86d7199e1c341238c9f0acd09de09d801119ca009c6978ccb03ee33547f48ce119ba08dc668834f04de33340478cb683ef337411b8cd10022339409d8027005a33340478fdd18921c94670413b846e334466e8cc904de09dc09d838f19d2143c0fb8cd904fa0a0c66a8cd31142227c33d8ce10d0a1b64854888f19be0e4466d413b81b208dc668801119ca33746648101016618444938ce119aa341c13f8279027633a4669865f0a1e2af21c7c23719a23324137810105160a1466c8cd303160ae47da4277846e33440088ce51a5e332c664826f0202118c66f809904ee0e3c674828b19b2062c7e1438f84ee34bc665801119ca118c66f8451046e334466e8cc904de143c0fb838f19b215141418cd284ef03640088ce5199204040598611124e338466a8d0704fe09e409d8ce919a6196436e84ce846f33340478c4904ee141c6648069046e09ec66a892704de0a046698097050e33640c586d31eb6226466e44cf9a5e332c66e845108c61d4466f4277846e09ec66a892719920a1c66c818b0502334c04b8cfa846f133c66e8cc9020200cc1108c4906be09dc283834d0daa3b840fe82b7220a08da267c01119ca009c01684cf19c10d3e013802d000e037430880db07963382008c0330a72334400882870e7a14e46688011050e33240c6826f02020d3c7a880971f12334a1a7c033069d004629c8cd100661604008892719aa09ec1a7c7470a0e07fa008ccd90bfa33740808cc90b023b2c33086d90cb614e4668818d1a5e332c087806904de00cc7a88c510022334c1a782810a0e41bc10245fd99ba040466485811d96198436c865b0a7233440c6806904de17f47a88c51121d17f66978ccb0222309c612892719aa09ec10185070e8d160629c8cd1056e12346978ccb022200cc66182008a73332429c82b91926336229cc5fd19aa337429c8ce90a1e1604664818d04de04043a387631ea1324e2fe8cd519ba14e4674850f1a521606664810104f209f46698cd90572160476545398bfa335413f8c930a71359609e8d3f9fa63332649c033012e08b466945398bfa335413f85391992063413781011ea20adc15c8c9319b117f669f85fc9a6f143c4508d369a7f249c664818d19ba09bc1068bb51a6f40dc9a4834e9a5f057c98b933c8e8f33746648101004e00b400380dd0c22036c67083cb079233943a38cde9a530adc6464d079992009c0168007201a03f466c8fcd05723342682ccf319b5160632e858099fb32147e64cfb84de04040198f51056e080267acc4919e740ac6734ce38432339a65bc5371d423122637c007041e084466a8c6f189114e6013802d000e037430880db079a338213bc03303fd09be65b8263006607f465b826f19d209dc11b4307860e04ea137ccb704c6) (ReplayFast.packedGroup 6 0x110421b8a6714fa330c2438a990f4a148c54a445194ae114452b912d153a440c8968a9d0a72295c2338a8f086e29f49b88a312302413a2c0c1ff1d62138427f45678aba4e1229cc48d0a6f119c547912d153a16c429b8539088210dc5338a7d14e6159c2e9808115322a5429188308adf44b416a4567a25a2a7429c8467151e10dc8948a7c8a93049c19c84248a73119c547889120b512de222905b0eda1d2c2b187150afa0f5425b453788ce11f4547451188ee058c94244f18b624562267c3f90855119e2338430840b16f410244979f1a4b82233ca730c3a2a74246849f150e11d4522816304de0bc452b445185e22912211c121090205ea20dc4d11d82055a122c0a709061a44122441389ca08b21e6ce4504ad0f2e9c3858287670fec24f842a872340cc730438f8ac614421b7c5d12501070616482cb050e07021b4c2ff1ba90d7e78682ba86bb17141a9c5b11f050d3e0ea83078b6e1bb42f9871f0d4e0c1a1a4c55903ae1c6c34f8307a71e13c20a4c06900ce052217dc60d084604542f342c5888a416a161c6c725c10a565bc84c511e90a4e1918115201d0a0e0f181e70abe3e9a140c73305a909e62b8856e84ef16ac15582a921de44d2139c5230b861a5a137cf1d0eca1acc3818fbf05c5090e0b4816f0332119a11bc0c5204108c62a486b705c108968a890b48443419c6334191821206440b842178346377a104c437101d023602a808c840b187c45141f78b6e3af20faca83128227347428a8483e71804306915483e300d443341ef8236046453b41a7923624420a2c0a1079e427a09dcca7027634740a28c648277050c0a08c54805701c40154139853e1c02099c4810242430420d40ff8ab6478a05dc55b014e120c121408f8ac2140a040c59d0b3e3bd203ecf091e25005e76d9262802b087c9b44013890211f45f940118b6a4aba006c0d325d1001e1dc818f0db500163c682f305f22382001cccd0006001407c8cd504d233641328cd304ce334405d82211892001c6408638800f001407c8cd519ba000c1348cd904ce334455f8c7a8007000c66e8005076e125a001c003000a03146584003800a0d7400182211892001c109820d002a333c0db8cd0800f001406e82211892019c6648cd90316001c369867f0cb6003466882b9002e004c882400d80060884624800d0082333c0db8005001f03140fe400d8006332466c818b04423124033800501ba001c36d8639018a333484a8e8700fa333a003c00319b2332400280c50182004404b8099001e334c66f8007199e06e499b8cdb002a003431c8f43002e3a1c6684017857207ba00ac005018a0884624820d03fa3342006c0050442312400a8496800f000c6648cd904423124109800719a20ae43c4400791fa000e66c8005000e3344040808f19b6125c008809719a606fc04c8cdf000a030499b8ccf001a000c15b8cc9002e335403e86390cae441203ec2211892084c00280dd114a01f2047c00506ba02040068cc90316001424b828d056e3324002822118920f541b480ff011e195c099813d0272190c37588d7095a068a09cc22119e9023e1108c490c7233ca040ccc90316001406e82211892019c36d8639011e005c0408d0519a9023e24b8004810333240c582211892001406e80c1017e00446138c25002e335466b82c1058a00ac667804104262294327402b836e305a00bcc850009001e0028cc919b2037400880070e9e05a46654005800a337200ac04306d22aaa002c0150172001200ac22118920054493801719a2099c1068bb504f2339a002c015002e33441338221189208344938cc90056141c0408ce919ce00941b28279078633940028cd9201645346cf4005841a0ae40fa86811e863b8431c9105000a226a040c015002e33441338927010100ae00a801719a2099c493802b19d202061e28d368057023c6708015002e3344133822118920834493800719ce14341b2879d0c4e1d6c66f8ce5199a00ac669867b1e860202015d29d005649f2047c015002e3344133822118920834493835f076e2ed43104017811e0a2400a91ed011e00541108c490272338c131828919d20a04669828719b204ec1a880d9124e088462481a7002e020631c8080802f025c49382211892019c00386870d921b6c0c78187199a0bec6728ccb098212ac1128c4308a2005c3ab8cde834f0a2467483c7190e339209dc2211892249c1a8809700ce151466f935719b6010c03e86391992062c64b86da8273023c1408cd3051233a400a89270442312467382190272333c34482310a8a1a6466f863d26ae40ac66d4139802a023c6738221189208641408cd304c601c44938011036e04e499b8cdb06de40ac320813b0d360a4c10f896082770884624821926ae336c1b7898c827300541108c490432023c1408cd3051233a466f854519ba0d944c6408f80e2001c0478ce11ea6337c66e808f19c201c4003813919ca0f2c35e80da8273023c670807119ce00541108c49000e009406d83cd19d214241358c830c4d023e0388015044231240038ce7004a08641ba80db0272337414a8ce903ee0f4c1e8820519ca337c15b8c8319920c1c99680050db2190c047413999ce337428383b3044231241ba8015124e001c14a8ce907a2337c7dc8f5b0db21ba432188d726c212b40d38ccc802b335400a8ce681fb))) (q (q (ReplayFast.packedGroup 6 0x193c0ba82fb0b6211f4870867d09e221b43c385230f4a21ea17dc175026644b400985d70eb6193c2d885bf05f628d4510847d05f232947ae42fb8802183434d8a9f08fa47620bac1330026175c3ad863502ea2c3491482fa8c6b04cc89680130bae1d6c32785d3151a28fc5158635128505d6306840102ea2aa454a91d882eb0bec2f38175273d193e30691170c9e2a445a38b8715f64acc997848d20a241cc0af811510e9193e88b860d0c9e1e2c33e8b1308fa0a8492b8f048f1719f452c464f8b6e2964519864f0f611d6e00985d70b7e44b4099875b22ba1e2c306847d0e2e1abc3608f65100e27347ae848d20a2057c509885f222610dc58449cda22e2194889478ba2ba1e2c403c67d222e21944e6478b94b2273421b8a4c8eb704cc89680130bae45743ad8a5114f21e2c2408f568eb7004c2eb813325661d6c6268b308eb7004c2eb92b30266313400985d7225a174c5f98bef15ca18d44cf42fb854244c43e440138c1a100453e8469225a04cc54780130eb6239c4038a3305f62ac23adcb871626296434dc5b708fa18bc77c91930f91004e306840108d244b4099915d002618bc77c869b14ce2c4a34dc4010c1a4c7c099912d091a1d6c54e915d00261c5c3b287110952129c300860b1556295c1ea90c90d36158c8c54aaba2ba004c178927f0ac6004c8ae8f0b17be3af254ed15d002618bc77c8bf315224cac5a34a999df2299a547c60d080229f4234848d026616c45478a9912361c5c3b291450ac612a4253931f0eb6235254cc60d080229f485a84210632100423484a7072642d2547ca8f08fa18342008a7d08d212343a78a8f152b120c5934a8f8b6218342008a7d08d212a4253848d02664c7c38b8765228a1d6c54a4a7d82661004306931f02be215424684a7095231a40b4802714fa16c454787170eca451454ac56311a92a3e23e8481152a2a3c3e48b70952b1f2453c4a8f951e1f249d64a8fa27e3e4c97f4a8781460a3412b4a7d90aa31a4246815f225a04cc3e4915d00261c5c31786af0eaa1d9477c8f650cea29cc5a38a4724ca2ce2539ca6705e2455c97b4a6790963ddc52c4a57896a2d1a522c47d164d28c67a582569427284c558911710bd284e7b880b11625273623e911291ab180430588d4934b25d40ea8b7292ff164c78247cf8c02182c3e7492792fa484c4bf491b890247f2488cb23086e2c9a487c5ab05564a0a47ec53f044504ce09988e78bae449a46bd12d05b923567e8857a91772dd42b28b76914b416c42548a392d215444b648a1892e416a44fcefb0845226e09088f49133048408c88e69123223c228407d80fa3dda447c121166d090e14f82ed252904ce09982430c1a223c55a8b6314962c1c14f812105f20ac434e8eab1eca3c4c7b8848d2391223e099824310de2b545128aa30242179a437c431100f12343d847cf9fa2201a3e5c3730f9918460d182ff000a3752121c4010c1a090c3e48225022a180480d83310e66184409987cb0f9e2ca4433c55116551f3e09987cf10ce179c5b448679eee1a9c3a68133080215448e0927d19862f8a3e7ca710aa21142121c6110c1a48fc200822504860d0421347cb94ea2cb42f38b6c8c231834300923b066a184491b87ca8c23183491d833508021f24308822524fa4c920e0c2dd03811f2e200931f20e61d5c093875181a644a2099c75102661f2430593150c1a1004112927d0869159e1d58180886b10042154133a25a04cc3a885530f9610c42b3849f08691f2e2188bb30acf10c425384010c1a4c7c24f875b09523f4430586010af6159c06d8289034a4534300906d0802183498f8607179644d40ef833306f24d5c87c82250502056409d879311751a263e7913e82671e343a885530d1204cc43385f123751a2634484010c1a3bc43e582428d131e343a8855302661a24433833306761004306931f0c0e20c443781c909f243e489d8aea90cf48e49298b3717f6072415089a50a5645ea344c7511062072434448318c16203e8a684fe900f0f342bd41338f1a1d442a9860d16a22ffc150812102660ac419183ab0d4a44d433a831f02be1c3a3cdc2d50f251e362a984508f130bc435147638b9e10ba3adc0d3225d1d46218849f0ea2155c2a982fd08a2304c60f868117ed1d4621884a70ea11d5e92e849f23391d46200860d08421f2493582248e9f0bc48da474794822ccc5a08681169919769aa82e11f5a197433d473d8b5616842d385ad038a4c2a121c24308d5049e0928127007118de2de86368e4b14c49c1471f84263252387c481209905f623e817c833b0edc0ce470d81be4d62271c5d309c51bb60a093328daf01c499846d3890e414a364c09319dd1af61fc936c8d6f03c4818422b8b7a318a0dcc1b904551a6e8a292d28d330aac16546978abe4c0a348c61b212d1a362db90448d1312048e544338bae10ca343c47314251a16154924e8d0312048f0466b8a5e469a32fc70f077d193e1fc848d085519360f181e703724dca320c0d7034918f607690308c4f017c78a462184f64282308c1290256018491d45fd81c2397a0cbc1972121167e14282268b1f167c735453988f60cac21b858e8a6f26942988bf688a3119c5478a57225a2a7429c853709222a1c228919721ea28c2162d2e11f1a0b12228c467151e14dc2488a87080244b454e853908a2) (ReplayFast.packedGroup 6 0x53e240816307e20a5203cc48d0c02129417f816d1d9201e4078cb13161210ec1f28b0480f301e45bf8b6f1572293c17c81210ef501e623b81631b5e4af417c83f11442116c09090710e09004630084a501e21834268819f027a12340098079050e17a40a781530022094e51a8b0b27522c24129812107e21a743528f010cea1bd422c818108320e845834011845e004c02084a505fe05b424684ad00210a5678193548023004495e8b6f149a112c14a81630dfa047c6dc8c710c7e423a008c01114422ae4082c1210209004617c82950816048452781630022199c6dc8c7107521f2a14acd271aba347c62b8fad06e6113c3304287962629645bf8b791586058c211904b1ee1094e54f8887146901e603c86010c16094c0378ed484a701e4300860b028a3b52126c5d905a905161c0881c81e31804009848d098a03c40a2424982c611dc1374145962629645bf884b020b058c3ab40f18c1a180426884a50946067c106807901b618043058fa480f300943dd87f7231220b2020c60101e207cc03c84c5041a04140208b13146a4dec9a28b088083182c00980f103e60104300860d098e1344251819f00f213141068105028a123409e937b04921db42b182970afd092614a8a5916fe212c18a414582da036c0a280250fee20bc41f90d502c63e044128dc1073a36fa106c5d700e2034421783030985041607881f30c02183402084c709a2128c0cf8079002605b4126937b04a6123409e828702a6083418182f1020a357a106c6010082182c10682492281083607881f30082183430084c7094613440cf8079049a004c9bd8253050e105c14b82630c1a1804268815303e605b415b813d0c763f6c31582ef0d92083416f8d451b06326471f86191c1108366bb8c771b5231d41068f328d9336b416f8e2e8c5736ec73b8d5f1b16391c6568e210c33039c01f820d1dc9105e300860b05123ef2143c0f103e618043068041098e13442518079002605b42eb8417085e4c74143858e882f067c18180db013e00946e1424d81e201e4300860d008213440cf84c7094607cc126937b04a509560658e490c55094e0a792b104a63cf41818f4b050e389c15587c31cc2095a129c14f0c0e17e42d782c7258a1b5c09787c31cc200743108256849b03c403c8601098a004c306804109a2131c24681f302da04f4305822f20ea105c30c86c90ac6094c6c88dc11cee3eb40b982f50cb234647a7824d04aa38fc3b18e048d931db4351ca4702422ce2129c22f0c760924129824f0d921a8c1dd875b0f1605cc675478b9f5a05cc32c8d151a1a34247a782f50ec706bc7cd475b9b7635dc67882f705ea040c0718f368d47346c0b98dc48c77180499446199e7a46bc1814417827a34ac6908d711f5a3b8409e841718ba054c6ab4417801235a203cc0f10082004c30e807885c31ec4138ca1f02422a92082c2f125c236ec73b8d8b195a1b0435f8095020a1d6c07386b31d56186430b83bb0b1a3cdc13882e080f318040f982ff0c1a1344263848d02da182c03c863b153e28d4589829f0b8a105c351463b8f622ac42e0876d24363e8a03cc079265e01e43c482f115e6058c6dd407980f22b0c51085c10d460a8420bd0d7022a048483a92bc80f301e40a7907505f2420c4258d5e80f30be472c404f825e056a020c01301e207cc0b680411b463d7c218404188621e2c0208d1101e213040208cbb02b901063c584c1012a105c078813d0026013c033881119fe34ec655824d04aa094c3e186b71bda37346e38dd10202379c0d780410c7601e2027c0f109821e2c0278115098203c40ab8cbb0ec5013e09e80130f8a3eb4770804f100e0544627824d04aa32640d78c88900f000c12682551a8a06bc6a0404f8f8a041c0348095009e0544403404f989e32ac12a86b7198232240278cb4900f02540af88a71956095435b8d6f1a82013c6b3478b8982105c078878b1bbd1f16690815118d51e2e05184c102be229c09e81511afa31f47d68ee10c7e1c341a8878b1bce0d646f4478b9de21f1a3b1c15f114d18ae2eb8f451081105e07884cf0982105c83a8151099e13046ef441787f205743b1937b05a903c600980f120ea44f420b86010c1a1af4094862b098e00b430583ca8eb7061c0c28d8a8c573afc267441787f21d8c89485d705ae377a0f7c1ef121a048446540f1802610c4252816d0256183430080f11e4a0c0c7a581a1051613444538cab1a76046c6d1816303de245c6e68df30a8a37b21e0c3c11ea103c60098431094a05b4251812b0c1a180411780f109a2068406e80f301da03e468a862b02360bc420b81191135105e52788c5082e293208dc11b1132230a315cd2b1a42352c6b88c5d0006061c0348269007a0ae46b7862b0c5a0edc6b4462b874a442c6b342b9873e1d6a078c01302da04ac75f88a7013632ac126825504a61adc078878b01b60ae41448d3b1b46378c6f68dcd1be60b7c2a28d38857334ec6d18095020a35f46f18ded1b8e37446f38dcb00d20c4c02582b9040e18aa3c5c12b0ee234ea08dc119023628ea3adc3b50c591d5e23b817b0ce619bc77c8f0122311a6e71681a10995193e0a58077136118d618586c10d861a7c3a29054862b43043e242fb862a046c08c8a7e8027004c0bac49f086104ce3ab9074802744b4099860d002616fc2e985d70eb6)) (q (ReplayFast.packedGroup 6 0x1a24579847702c6019c97f415385e2034408a907502a503465148249146502de05b811520ea03440a9c12115c603c60b1939e81a3045483a860d0c02131c5198a2708760f9451140b785e2179c5148a3308ee058c63385b10b8219bc1108eab1eca1854172853f08cd019e35c86bb0e0e1dac8d1845a800b000c00880130036009c81382ff000a44ac097886f0fae1ecc3f587e905e203c2002c431091a000c0088067016e000c06782ff018201bc83a815b0ee206840024067822a1ec403340b780060b52033c7d70f661a243f7400585ae44940028d4e8007000c067820c800702dc9bd800300220bc406883e507d60f8c30385f902a6019c34284330326418c260815719763f8c1454193832609f406d4067a6f6000c00882f1016e03441f583e31f0e175c306860103e6064c18a84a500ce132a18ac5a901b607ec2b58520832703240d0819283e703441f185ad016e3e1c9bd915d0006004417883e507d6175c30385f903e60c5400e802510a2407491c81d30c523d5a18ac5a901b60c0e0fd856b2559054e9bd80b701a20fac1f185d702563c7c0f983030b5a10140978e61003a054c06d81fb059d0c0e05b80d107c64dec19383e5264e48e409581f31e3e000c00882f10c0e17e43429063098240bc145c1930f9d019e03381a084fb15ac46a40d1816e180430684c7091a3e1c00180110026023c38980030022183430084c7091a02dc7c38013011e4b8436086bf0d3e1acc755913f05de29ca05bc5d7086210bc25284a30b5a02dc16783030196034414588d4816f10c425284a30bae10bc13e83eb016e1b5c038831500e240ec7eb809b04ad09f62d6860d0c02182c268827d059e0dcc13d829921fd0dce03886010c1615fc1448fd7206a42b412b427d860609f48d7431581960a2446a42ef82c62fb40908a8883a70c2c7c68f7e8327007401680cb025e0c0c69a41539e7628c203ec07d09f9023e17885e706161b0435f86711d563c746338a8880cf064c99f87a08007187400980031036201423b808f00ce2052047c02509e1019e2a987fe8007004c218848d00062cfc523847700ce04545a885b7165a154c4bf8eba80cf000c52385b700262cfc218848d20ea2ce41f88b511d762cb2001c003086218343008067091a0c5483a81570836453430680130c0213440a98373011d054e9d4815303a60bbc448855126fe13c47bc852f12c10dce07b8f791fc50c562188067091a045430685d70026054c9bd8315085e45342028e61011d0c9e01a8023025d0c562eb933d0f8d0bbe49b8a3d08a211dc177855314710bbe27885351ef228da0a9c1d302a624dc51e845108ee14c42a884f083a725a459e8b4b08ee074c16fc5531651074e27885351ef22c720a9c5b1276625944b688a308ee3c1427885930a5e3de475d898280070b74001411b967e291c5a68b5108ee154494c406780ce0834001811b033e0b7208dc43100ce3d7c300860b1da9019e001860d0c0212943cc82dc800718343008003094a132c99f939a80074dec300860d02a61a6c251801302da08bc095811b1a4a074c62a806705be13446aa81a101ce3c9407680f91a9e000c6a4818704d200f415c8f611aa50b7e08d812b098234ca0e9c12b02363da469941538bae07cc0a985ad085d013e00d802700de013a0a9d06f1e92389a008c5f90022054c8a682df0026187483a811503a60ac434e86a71eca1d3418a8c7f05dd0c567bf8b1285bf0a7414f82a10629074e8a68153002217e416f81d3053a0a7c18ad07d153d074e009801105be41d408a815303960ac4782869d1d56074c5878557160d0b7e009801120ea045430e81531eee1a747b282df05df2dfc0b1885f26f6445a16fc01120ea0454009815303960a847bb86a50cea1a747558f0503a60a54298855712e50a566338b7c84df09bc12942878aa22d7a137c5310a6a2d6a129d24112f5074e012914d0bf2181c30680110c3a35d483a86bd07f2182c3d2923709fe0cd440e8039024e093c776808d258a0b7431b842b040212343c98926839711dc2418b6482a7004c008861d14b228d4527816308ee133c246826f05f24dec5104011802210c2082c1630242227a078c1630242349a03ed05703be141203cd237250500460208013091a004403c88f716de10fc30e8b7e80f301e45848a4d11ea058c08c875680f301e4470843f0c3a2c4a03cc3f108e6058c22d87051df21874533843f26562312008c04100f218042628011002601f45bf8b6f08760f945ab407d88ee01f43008079098a457424680f10b260fc45bc8a4d02c6041422e81530e2e41243b291450a8a2dda0a9c60100f213145bc807d091a053c17386bb0ed6451429e8b76829f150c5bb4105949a180403c84c516f201f48ae848d0e121c1c35d87690eaa411c8a2853f16ed03c603e860100f213148ae848d01e22de452685c10542058c288845b0e0a1c2439786bb208e15045bb40f180fa180403c84c522ba0104008848d07ca058c288845b0e0a1c24379867701e210ec4258b6d064e1062078ca4916a6048438783ab083101f63008079098a0104078801080f3004409e8013091a010403c82d504a612b403e8a211572041455b407d8bb20be403e8b6f105629344138975089611dc0b186fb052a3d9c1fa83f303a6072c311407d85f2053c527812100f9) (ReplayFast.packedGroup 6 0x1e945948b49276209f44b640658c1a111422080bd00061d4404080670b62019418586c10d861a7c3a290cb05620ad42c6867d0bba13a4068817fa6f62a82068c7a526f646a205ec3f908420c8c47187a511ca23ac8df90c911d9023e00980031676183404f809b004a1fec12b87a503921ffc4068557060d01961fc860d08420c8c839801300062cec040806726f6023c0c080a301a2174c3c387a5017a21ec8ec80651559034609286070bf24afc3138127038a095a05ec60d26f61e9443d855710cd023e33992551df21d1486582b1056a2a842c687a50bba13a48d4408180ce16c400180130c1a181c2fc9247017a020451f8a350f6a28f43db808f14760fe4839812508420c8c0688441146e1e941988a391482049c2ab91bf0e2e17cc52186c10cee174c18781810c4e071454340d182fe0c2c8b186c5143e1c54068937082ff4dec98340d1891a3c82047c43720b2215a040c0030026491c03385b101022a040b1808f14f20fc4068866f0dde1abc0bf8419075629ba068c013000602040478a8114f20fc40b192471e02329422d408f8006004c0408a8102c6294492383f9011e034435586c10e864dec51582a71ef6250a068c6b30e064d541718a2b0b2642f4831408f85da4dec51540818026176403380d1149e064c040848d011d02061fc937114520bb48b1830b08821b0c2168a5f0e8a174c0408a8523822a0a0c9c01301a2293c00182e1114103460018013248e019c0b185b118ce088433786770cea3c0438c86c525c2124422e84b5073a292a05ec0030026019c05e88c311962334462816301a2494205ec003017a28fc2228193146902f6001801300ce02f45288a8118ce034633a86c525c102f60018013248e019c05e82c5149d02f622285b102c6319c11086730cde19dc3a286651e023d9438c85df0bc205240a58f210972162c2c6837501ce124c247845f05c60b9c04c839d017902de0798fe2800b00145328535128d019e0a98003002602dc068820d00ce0b86540843714ed019e1708437149a0bc4033824885c329441788ca50491083600180b701a208344508a50841b02dc0688013041a2284527420d8026034405b8153041a058c8358686841b29dc1068a4c816f0454306907305de000c00982e1274e034415080b70bb216c40908b7116de20a44168ab702c60c54939822312ea2dd429585c30bba1d0c35987032676053e173814f20bd0c5606882e10006004c9d3812116e22dbc18a832702c61244855845c864f162c0b182a10b6211545bb903f05ce150c849431585c20484068801316de058c0018b71274e0c543a185d911490c5638190b685df04840a982e101a22dcc392897485c3004c08a80d10c1a41cc09082e1133a058c9c8939c85c3004c08a80d10c1a41cc09082e101e21c945f542e181a220c4145c1c9263509f62e1852b0bb909c617881d28447181c2fc860b246e43cc26e92c6841b12443c440d1822a183483980d083e7046447441938026000c59d8a3f147a230c24884b3051a12da068c1930026000c59d80d1147e28f451d83f103e60c8c20a86f10e22215a0f9c0d1000628fc0098a3d03262cec2ec81f30e8e48e449b8a430b8614ac2488ef683e7004c0018b3b0326034451f81f30aae28e20f9c5b1194a424a068c12112c6183406881930026000c59d81f31646154c44741f39f02213c10a868c83271834068801300062cec08a85b10c02182c839820d16622cbc0c98717109e1d94146857b0ac64dd20c9c1150c1a41cc001820d1476223c2a98910816f000c05b819303e6083621b8121147d07ce30680b7232e03420c9c60d016e0454001801320e62cc459784910c1a02dc06882b705c1034608a8a35024241cc58440b78006004c05b82b7022a1834068907310a62dc45b792bd03e5034600980b701a204845278163032507ce2488248832717142ef8f7d0e8503460018013016e183406841538c1a495a068c1150b8a177c3a5871520e62dc442b8b6e816f0bb48b182ed054e171408a85b10006004c306822f20e6281c05b869f0d661c5c7529355209e0c2c78786c30d7e05047d686ad0cb20aec7a7826d0362088c2a0859507de102c068852b041647ac8648a7a81a3004c0b1899c816f0bb4845406794f2124453b40418d624d52008c2ef273d001629592788007329400887b10c3a000c00880410026019c002811520ea09c2002c0110006004c02080050c3a019c50f8ab10c0218342e08aa708ee1f6430580d1098e02dc0a981d30c2a158c1f283e311aa2a843cc8535088e22b20a9c01300060104008861d00ce2a9c300860d0c16287c55880d102a6126c24c84c708ee064c427830f0d821b0c34f8745056a3dfc0e484e910e63b4427f41939562064c3a68f7f07ca1e1c29a894a8327287c5588aa708ee19dc3538181056a064c3a18f7f042a252a0c9c7d5008e0bd411780e10c5a287c2db93b1155d054e23b80b702a6451205bc76b016e3cc20a9c56302a61b048f941538b6e11dc338869f0e061c5c0c082b10b2611641d18aa281a3004400180130082001430e8067143e2ac455384770c1a182c24684a5094646d405b91450ac61f6446a40b78b6e1d943b3869f0de21c5c3a282b1056a3dfc2c981c909d221cc282914f06462ab420c8529154a1e94550406785e202dc24680d102a6))))) (q (q (q (ReplayFast.packedGroup 6 0x88676892ac841b027c746400184ce03940008f5480cb13540ea8064840f0ffc756918c801f003c04541f189062e5a0c9c0570689061e24091de82ff25544ae843712a501f62b0807d246e43ba0a7c5a10b56146208dd1fb1432155460f410583e23baa040c6010c1647a4127858280cf07247ba40658a4e13ca009c1c90d41004675d838b0759000e001800b002644b4033814f00222d1c3068065020a04540404065980e058c032932a8023002c009912d00ce053c08d81210022028e2f38b3e8023046c1f8817f02c6053c09080030016004c896924b0b6e004435286a70cea1bd42f9818108320eac5964011829e019c0bf8163001644b44b7811b0242102400180132496004486582b1056a2ac414e81c903aa1d1c0c386f70d8e19dc185830f03020bac14680a304ae42b43af418787e2182c20c83230a0905fe0a7811b0016004c89684230ce619bc77c8f010d0e4cac59f411b82fe061c3069073022a44b40058067029e4dec08d4187802244b4033800b0026053c1508187181a26c49bd8af30b9607b41768160830f053c078806682ff019c0058013225a053c5f680f1167105861af830a80cf002c001860100ce1ccc5c3406780ce004c300800b0e662dfa033c00b05fa05845bc860d02fe1e945b0818716da0f5c19a833d00222c4c0b18b8f107a20fc0a780131302019c47d937b20e62b0c16a8127024a07b40ee816f1b4e36cc7518e831fee095a0c3c00b05fa05845bc860d203505fe00582fd171a05fc2ab8b6c82ff002c17e816116f200440058b8f09aa0fe40a78b130542000c00993a70b6e183431791d72465058630087330812002c00180131626058c95c927b15321c120a7d12d0022002c30586010026000c9238a59148e2a240b1814f15122a4417881530d821c443b2830d096a0a341ea857f0ac622120a7c0030016004c544849115210046005800300260bf40088a911512124400582fd0022291c0098a8902c629640018a91029e422c0a9c6b30e060b8c2c983e6829f291c1788a588023002c17e80111626004c5bf816300062e1c925814f017b02f45c8414f962616dc82487550d5e1c1c30990130a8a2e4205ec55316d9004600582fd0022053c05e811ba2f22ac205ec01305fa002c0a78b3f00062d1c05e80110b6e492c2fc822f02361a9435386750e2a17cc0c08ecf07522cb208dcb3f09221d5c0b0881707f216dc15a82b10b260a7485d8b4d16a2046c0ec855105ea1d5492a8f0b0e0e060407182b921e1053e00885e6820b4c8c60340bd8022000c005801305fa492c30585e7168e2cfc59c80bd0d821c44187828d167e18043058fcb1d9d02f61f885b70d3e1bc438b82b508320c8c27690f316990046005801305fa054c00886a2810341cc5f9404185da0102033c1191eee4a4422192488017004c05e80470102002c0338105088231b41a882a10a5214d44be897702c618043058253229e072412782b30af61a742b18612820b02f4023800b0102019c00191870a6a25e2068cf1b1eed02f603380810bce002a023c08100ce002c2f380470102019c005800300264e9c7bb86a50cea0a8478282950aae15445b540478006004c9d380470102002c15080670c1a3ddc34e8f65017a1e945ab816305c64dec17c8ab2817b47347bb869d1eca3c041508f0516de058c0a740478102002c00180130c1a011c05e8b5916f61e940828b70817b011c00187970102002c03380131eee1a9c3a680bd02c62ea443c824315de088c601827d135102f60408067017a002a023c0810016019c0018013008e2e046008163017b3ddc032c69d1eca4bfa023c08100ce000c02393b312f1011e040806700163ddc34e8f65008e155c001801325fe058c5e740478102002c15080670006004c63f8531253e3c12005c08100ce000c009860d0bf22cec005806507f2011c8ec8f0515520a748a6907c808f000c0058047164d023e2d88c5a80cb000c03380810016004c59d8b3122fe182c0328047122101962d887170c5e1d0c77c86f3056a08fc8f281c9064614145a040478aa62d12005c01300062cec0408067008e01940058437011e45e4552408f80ca011c00980670102000c59d800b086e1804305808f166a170c4b1827d0a561d0c3a48ca322d61a7c3918591051a0ad4103838f0af5023e023801300ce02040018b3b00ca002c21b880110064b6c2ec822312c64ecc3a34065808e004c0018b3b0102019c8e68b08808f004c0018b3b0102019c30686070bf2011c032937b18b22a7a032c7f70fe60fe4222844120e610844708b0506461e941988b07161e049c2ab91bf23b22c443428a9e808f004c0018b3b0102019c032800b80160c3c7d186c10b1a446a005c6010c160a34023800b056a1a9438a8fcb0971002e8af863504d213a410a808f0bbe163415886a50cea1c540bd818120863c8425c818707720ea42fe800b03b5023e3a1874b0ce21a7c38a818126fa12e41d481da808f18d4134915f045e178492c87430e9619c438a817b03023c8425c8187008e03841dc83a90ffa18b2032c01300062cec040860d088201943fd808f0f4a0a343ff880d0aae213a032c60d20e6111422080bd024a000c3a883f9084201840098b3b0102019c2d885f900ca0a348b8830f0d821b0c34f874505620ad414e858d0e2e08ac2ee84e902fe) (q (ReplayFast.packedGroup 6 0x3dc49b482bd057606c4136848f114217142ef87431236490c86d88fd0d163eb2249c44305fe4bca239c47308b9123e8cb8b5a88e7416c3a186b308ce3dc48cb815f02c649745ab4467a32e2c1222ecaa111422aca22dcad316c211663d88041091a115e0af8c52889f058c23b844e88ab0484651444f8d5e3d947b8444b8b921c5c7ae86ab0eca123415d861503d6158c11044438f0e2acc3c382f916090416082927c8867121c8ec442b94ca21f44f9442586460454820442382c62eaa20ec52b176d106e26b84f488331f245d5441788ee120c5c9440b88ee2c621fec48308fa2e520d0c0c701ae0682177d23f0da501968678064801b0034177420d801a083209bc00d026d0b8e00682e2855700341554289801a0a220c4c00d03110fd6006862687e7003431043f1801a2352093c00d024d01f6006807c84ab003412a4079801a01e20cbc00d032d0f2e00683ca84ef003413b43e7801a317a1efc00d1ea50f76006928a87b7003482b43ad801a18121d4c00d21f10e8e0068e48873b00348d04399801a43ba1c7c00d21410dd60068fd086e7003481d435f801a402a1abc00d1da9036e00680da869b00341ef4039801a00e2197c00d07f90b460068ea8849b11cc23f8b92836b154c33e41458aae15445cd413b823244da067c47f0656033c2c4858b0e4206d2096c5590aa227d2069c5310a46262a060c121174d01c630f8f1880df07e4952404f86220cb200dc1191945003600d800d11ad00a62a98352801b00a403792a7001900a600d804f05a200a48cc878f0f7a030401481d51086073c3d4856103920514038806f0e3e3ea48a785ab0b3a2114167852b0b8618c2060c01b009e1ef4168919900521e3c060884504fa1d0c34f8f750ff1030601485d5222a210c4248531275646c2027c0290182013c896884c816702cc03d40cf8aae14e2060c01b00de0b542f1838107ca034a027c24d003704ec39f80c10036013c3c18777019e12246ba914b0f4a1dd4191877d0efd033e060801b009e1d443bb404f80de04ec0ae806f08623d7c1c040278aae0d4a00dc06f003604540ad84090ee1006e39f80c10812006c0278782803710c4246914d0812013c0388027003604b46a88d431b3e1dfc287850d122503060378869019e03047db413b82764dec1a6804f26f604ee01487df028a01bc1978773027604548bc87bc869b01bc3b9912302750cbe01487df00de056c08a873f233217140a2807100de1ef414f8ca322e2458473d43278912131a0a2c00d103a01bc1f28144862b0c541938c1d0a662efa193c52d0a4e2eea18ac98f137e14944e1430d8b5616842d385ad0a3a4a3c90442fda3ea0ac42c9886a85df16f495b841d0c4d0bb627081b709fd014e029808a82a324b44e74137813a456a040c92b13de2812034cc0b09223052007c055036e01a404580c51fae003c76380f703ce04dc27d81e10e620204984400f80aa01a404580c51fae06dc0a8800e826b2aec09a42e38bae10bc8a685a50b5a0aaa170c3b5073e0f6432580a88573157c12d42b3891210a2155d2871b2901a603481b7052b45349a94289824e1092115c411009a0cba111cf8904b906268648403230504de02a81e709ba4d4a034cec1036e01a433c88ff0af901a602a81b700de01a4012813702a20a54877851310424b142d290c882a306dc66281e6826f06dc0378ea9219101a602a81b703ce05440348137013a026c6918d7902e633b209bc13705123a1c0db806900aa208403790ef11fe144c61592c4826f015441081b700de04dc15981ff01960c040f384f9258d04de0db8e8100aa079c27c877882230eec1ee406982a23b041a881b702224d3c79481fd269a3cac7408289027a01a46f58fab1cc501a62838069026e0edc115834d1eb6088c6a38d4d03123582111d38b1bca3eac72d41379ae639e474f938b078a2aea088c1511d820d4402a8821036e01bc15b81111ae63a747478c4702824e540f38661066613ec36c932d1d320284975890f0446331476981fe82230adc1a881b700aa01bc0888679215a07fc97288ff0196031406c8087027a079c19990ef0726040409b8e971c9a38ec73983bb01d2062c3284137826e0edc03486610cb61b649968e3d1c9e39d40c4c0e906ad04461a8850703120444115c6610db24e4a088c2b30a260adc0a88055104206dc037875d04563eec09e81e7272a30a40888d2c845734f46f88103028204da0c4c2b30a2607ec28382b702a20d4402a8821036e01bc6228deb1d2635ac0798fab0282079c19984fb031204446de822b030a3d1c33086eb0db23a241da82aa845702841e88399121e08aa155c1031d2605040378e8905723a541e982e1032a40d415580e31a2d0b866c983db1a2d0ae60a082b882230ccc04e90ef02224a2a0c4c333028231142ea809f21f6243c877928b1d120b2408883b5201636f40c48e950573115c257865e85574e4c71d8e731d120ed432841519dae0aac0a88de085573b5c6f58ec11bde0edc6188055104206dc0378683269a021c7f68dd3056e02fc06280dd1a023f5c04982b902020aac084810d1afe369428a81851bea09ac7a842b9a1de079a159ccc5052b01547f3405b80b6079a129c557209104fe09f8ca08487444c1b884f0845701c401c81ff03fa101c85d422387a223fc88584070a29) (ReplayFast.packedGroup 6 0x124e98a802509fa16a427082888917009428284ff067a0f6a233c4670a5614d44814467915e14a445c40b782b602dc0ac442389c2049a1eed2e705da389a1d3c5350a5226d2055c0c70c8100ae26e85d50b760094962802b2551017602e80ab07050aee2a9838b0e5109067ce8c1a846b155c7534229890626520fac4850c1d0206012808083a3154c92140818abe0dd42c14047808e158c04085c103a207d42958b8924da2d220fac1d10b82011c2b1896924da25ea0e8c5c1008e158c04085230a6225ac936897c808f0204069804707ca01c42be854f0abe08a414685b125de08d422d81d10a562e245a48c1b03ea28520e8c96912f626ec4de892f05e2074211ac5b10a4614c44cb896b12fa270449881f585e23e5c75e821f0d8238dc34783a7048105b62d8844f02da07d42958ebd171107d675e897a82db16c42918531081e08d44be4047808e15f4146808102da10742eb82bb03ea14ac5c4874f169107d64b4874f12f505b62d885230a62103c4be848f0469011e02382eb01020f542e081f5083a175c15d937b02d90aee246849110aa26ac2958c0883eb16c42918531081e123c33e897c82db07d40b6840f03f612c2154c43708ce4d2a0fdc5230a62103c21b89a283eb108c15d841c82df2e24295897a808f0204069804707c210c447384aa82db107414384b1086e119a023c0810cd603540b6855f008e07d4254830103f605bc3af82a9045a016a0fdc5970aea4dec24541f58abe175c06a937110aa3b0c99f859709161d7c2ba816fa15a3f5c12c416d8102113c1ea816d091a27fc2d887170c5e1c4477c84b507b905b67d8840b0102113c0b685c107aa16c49b8905103f627fc0a7862f0e223be438e83dd086e3b3c29b899d03ea1d84501416d82de05b40b4840726f105be0cc816e891f148c2988557132d05be2eb906310aa10140b7447389062f1a233c52b1341107620e89b283eb282c59e81f525b226aa22ecc53079e0b2222dcbdd0a562652227d2270847148c2988483132d10762958c1087bb05442078a8b1eea2d02069c66b01a619ac20e8988864f108c4b042c987f6121c11242c5880212a4831424d8c3e0c9a040d14b0101064e2de832f07b902060408189032507ee503844e83f34be402d41898baa00941628431219245342028401049a2bb47b681f9032a062404181570f8e0dfa0c9c0810baa064c1f08569078e116c28b4193832616b486441938862064c2ea81fb0a2e17542ec82dd059239a420090c883f711740fd845b010107ee040845d03f610c42ea85d9004a0fa406d819b0f8111762ea85d90b9a4aa222dc513070246dc777857c88b3182c97c444f93fe490a1d6c6030bf6160a0c9c19301010c261f2830925550b8e49c853114a5064e1f2802507020dec1d691b7032600dc171439da6d60e720cfc61f0c1212ec2bc4145833e05145dc444b8f02055a02dc25900b60972211c52f12d10206218848d0102108c2b1876c88471754864824d8b52145a0b0c5d905ba085a040c5d5225202040b0419f828a154c5cb4161884e24ec2988a62810302048a585d9084e2ec429887ae81034dec30f826f0baa16c4012842708460584218848d0946129404085630ad645141b980db0eca3aac0cf844b09a2160c2378299029f27fc38b4081894a128c24685d502c209340fd814f05d6020478e4423884e187c2d880250846158c2b4856b120a10c424684a5093e0dcc8a280db0eca3aac22583cb0b06134414c846f0a8e1c5a225c54f082e1aba184c61f198e0fac4af8e2c849b187c012837301b615e40cf860909a1053e0a7875e81030bac213861f0b621dac75586c706120a342bd854f0abe1abc1268b17130a4b7c04044278a6a14bc21d89a08847176416e861f004a108c0fd8431094a0dcc2bc857d0c12157c77e84d08847053c713424d88760932205c6090bfe15ea201c3f5084d0f9e240920c878f15a428d434d890646e2177c49f21e90b1601290c90b5210c457684a5094607ec06d834d010a0e0215ec55b04890aee23d8479178d0a1e5fa8681152509262418ac4844311f453041eb88060f9a0a9c2f9264212440b181530ec903060998b2116c22b4c5dd85b314d203040f5855717390306060917883d72b4c227845b175d074e1918d748363120423e8b9e82c3127c42a4133888606c40f5813304920a9c0b08b5b16b211f4143416185de0a9c2e2830b03a63c3c11081610d82148c29882c508e509262d88b1d160a2c6c15e867c826707ac22185b10c3e122415d83c716b6102c246824902662d5a205c4890c3e132c2638b53213a155c2278b56878f12b411082ef8082116421142bb960a2c743d8845d091a0bbc20541eb959a2a8455992e10b621b045628557275d06c622181b1057607ac96d843924e62ec409e848e83d7110c23382a703d60f1c5aa8481050f0a1c2d884f10a46112c5ae43c7895a088615385c50616074c3d8926d1e1e01040b086c10a4614c41e3875902c61acc24e93690e1619fc33d41eb96b60a9c2e281d30f6249b40b0850b091a158c0f58221176d123e15385c50616074c78781610d82148c29884738d661972233c5b1163a2c5c582848108bb3d5c15ec55716290aee5668ac709022b142ab84f10a62253a0d8c44308ba171423985df0e861d0435986a9092604f47208467054e))) (q (q (ReplayFast.packedGroup 6 0x2e642418f05022a04643e48903175a124c1c5832301fd04164f98acf176e0414237841a831300540c48004838327044ac893112d6131c4be41898a5214d40998015005600940c4855f038212240b39237262a0bb419789c112b2265c24585c50aa6120c23384472485070600a84b10a5214d401583a7138225644cb847d0b8a07420c4c01503120dc41b58202831300540c485c50a5214d400a89c11262265c2aa834c831314a429a802b12b104ce00a818902662e8a0c4c015000904ce0998015031214ac05b898d053e31342a98982831304cc00a802b159e2ef414f8c4d0aa62e620b3c01501a504ce00a8005002a2e8c00a802b0a6a14a421d916512b10416567842b176d02de015894f0a562b3a046c55314b5005600a81c10312009409984dd0ac248dc6ad9315065e00e404683fd082e122c0828167026238a2046c1c10056005409984dd1f52072412280150266176401582d50382110c17f8c3d031213746ad9237004a158498a8fa903920cbc27e85bd0ba6002c00680b71b0a088c046813f0ac623cc94d88c6859f03b412e424595a2288c5628aa1043b154c87540158382062409991e9039248e4191821d084e09bc1fe8014843b00ac13785b115a2275c3ee87e11566288c1248ac5059e17042f986e101fe02ec12287650d4e03a41c483870a8a087430a82b5022e0bdc628811f0c490c9e16487c884df09bc4f6855313e909be2aa855b173500562d886af0be63d9435391eb08a2272400a8a36826700ac0e085d9026504b609689f10aaa2ee20e0c1890936109c0c481c1093614bc015887b05fe157c29a84c3064e09bc8cd8361187e002c102449b838212842ec802b05aa06242af853509d10946128849a89d30bfc98a91e92472137401285d30602003405b81a3129a3752111c5d3255a3ca48848223018a3fba271c12720e512862978535098609bc27189b2884f48e42ae931523d2009426e85d320ea0c040064243890611dc56b41c1838206242ae84dd23d20c0494686368383062425082430a5e16c44ff842706d60dc40e089d10dc229c20e0c52f0b6213a40e0848323b6279a274cb6905e6133c24f8f5709a311dc5e8442793fe1714244924309a2488a121c02b0a5e277457e85550b622b6c241911304860dac21344a18a5e00ac25085c509d227fc913924306d6110454581c117ad13a64f38a0f09c70bcc220916289a3495c92244a193ba2bf48ff8af4820b12241fd8c5308d61284082442793ba1b8456d41c18b621b84241837124c10626213802b23d207240e0818909ea13445aa8ac714ba2614274829f09c63ffa268c02b0a6a1104268899e89eb00ac27a905b0a6a1d0c34f84e88313109c0e091e9039200ac0c4843b086e134401585d9159649cc8838987053e3ffc8f584e3841e06c634e86a91de506260158427038247a40e492390646134401584e30a6a06c42e0905b03121d0c2c9869f055e29248cb8a2289c700ac28044d1a46e47a491c80630aba187c26884e28a0312042e0905b03121d0c2c9869f055e24e48cb893489eb24fc89d89528383070421344e9958e47ac52e44e389c60cfa268cf290b3207f20a9c9b712da054c4d7449d893a0962265c02b129d131e10f8c4a896f187c2bd4427896e132c01584d1084e2e842638a6289a32b3421d8ae6899700ac29785311276253c4c284c7828a0a7c62644b7896e09bc8cb84c38056255c29a8acc896f00ac29785311276253c4c2898d053e1544626416187f216ec01284dd0d0a4b140b044b3a00627f42a989e8880710149bc416182c2011e19a804682c3137428084fd25ae058218dc483132101e62b08078832727044cb89ad136a40f44d141618b76009427e85f70c12100a023c4dd067a064a015c04702c20c6c01284b300fa00ac1f2861f0aba101483184a317e112ce023855d02c20c6c038861f07ca3e9412d829b096e4b32245c1271c51105624483d3098d0bb600f833d05da122a1f8c47709062f4a1eec9830a562e621c8cbbd0aaa27ca176d3150b76009427e85a90b46167420142cf8e2e4ec42aa89fc840716c429a852912621b844cb41c1a3d23c8c26e84b2832f416c889874b22fa27e20b0c02b0636011c2ec819702c21fb42d485a30b3a009413b85bb03810586015819702c2069e0d3852b0406105422288b2840710dc45a41978636011c2ae8197037b0cdc249419780560c6c023855d0bae065c21782cf21b9065e0158047063600942eb819705da4cf403e4197808e0c6c01584c50aba009413b83dd0bae16ec27e85a90b46137c2708ed1072606f403e800b03be080c0cb875f02124b8c0cd8feb06ea102a0dec5d7072206f426142cf81b2009413b8fd708624c3c3af420384060b3c06280ac859f009410190ad11fe3ac406a83f104b9065e83180250226130c0cc80851976003c1678375032e0972176c3330676009413b855d0b7613141c884f903c20ea4176875f25de4b8c2be837908623afc0ab44c58aba203a261d06307063d7c0ab441597de14ac4cf4189a0ba1052015c189008e0c6c2ae90f323d2009413b85d9060200aa25bc55d21e60cec8f485d503c20bb487241898636011c9808188896b27e421b89d28967157489a900709fd0c6e9bd831a896311041d3431b808e157418d9378893b3fbc12e449b8d6e15f224cc3a320f9) (ReplayFast.packedGroup 6 0x5400580830ad615a4015801500020bfc00f855f000a36340c485d905aa380461e8e570a0e16f405b82990ae24ddc7b08e55007602b412f873d082618da01dce5706a2008401d833901023e1434b8e511fda1e7c3df8ca0816f08bc72180c300b603a410a8e0f0356069a041c02b002a000417f801f0abe00146c681890bb20b54700857d010600ac00a800105fe176416a801f0abe00146c681891cae39741dd857d0532141c0128105016e02b41ba8e0f1a1e060c13a820b035a024c07181e8810700847c2851a81030ce40418382800300ac040802b002a0bfc00f855f000a36340c485d905aa0fa4283822f06a2390c0bf8fef1a1e0384000860d049638c4132819703ce06ac0db8e0f037f083c77441978672017c21440019fde390c2af822f093a0a0c9a780550f2600020bfc02b002a0bfc00f855f000a36340c485d905aa390c1f48507045e0d44700821502fe183422c81971fee0f3412b8d0f035606fc0708e0f034f099c774419780420ce41e68f1f085105fe721822f093a09849a78cbb000300047074135891e116c2a989bd0a56306a07ec02b05fe14ac4368e0f041e390a061d34f03fa06dc12c40b78afa005414b8507045e00ac9a781fd006e06ac1c9818905fe395c72a8e5d1c620eec07e40818ba608a202dce4500b500060008ca0803f007c06380c5002a00141f480c301020a642be856d0bea0eb401581350056174c05b4135a46e07f4096401f8056007c06b80150abe00141f08025020a05fc2ec802b05aa036406b8305015604d20bfc61f02a70d5c218410587c203642af8569078e15f483081fd0fe202d2080d1d11825007e00a800b0abe00140158025020a01f400f81530326040401585d905b2157c005802500fa007c0a981a7042d059e0158610820300ac00280150abe002c082802500fa007c0a985d905aa0bfc08081a5026b3754015886d0a562532080c02b000a005400582ff0bb20b54012810500fa04f491b855f003e054c100810106a203540c1856d02ce216472e8d851c1e142c72983c50269059e17f8e191cb239bc285886c82a748dc096934f1f0a4202082c0150abe00140bf81530056002c0828167034600ac2ec82d903120da20bfc0150016157c002802b0bb20b540bf81538b82054c0c9c3e50c3e2fc20a9c16f005607ec2ef87411d561aa40c9852b0a46054c4ab419385c607ec1438531128e4d144d1417f820a432420282d1086200840ca812f02b104162af802506ea036c2b587790a3613949a7805a815f1204239405d91ba10fc5724017873244d200ac005002e005402e861f07ca41b42ae92ed00e1017600b8015000a0f94082824d091a017401585d905aa05bc3d880ae820b005c002802b0bb216c416a816f00ba02bc179830b0d821b0c35f814f0d5a3aac0a981e4802b005400b8005032604120b7c16f0a4614c44be410593fe080c002805d005617642d882d5015e065c8ed832302de148c0bf40af820a02ba0c9c7ed066e41dc270873724a505fe2d889ff0c5e3be40c9922d02fd065e2d889ff0c5e3be491d9041022a05fc2958523137a265415d89aa82ff05fc29890cb1525064e2d8817f0a62116c50a824101fd05fe4a389bb10fa24c20a9c2f3231a1594285927708a1005601580150bb2005c43285c10b622f1425a87171eba1b043b2848d0c2a10d40a9852b02fe49d433e8a1082ff2e0c21b88ba82a717640bf81930aca054a00ac197178a005c0159113096607c40e0852b002a2b720cbc3d5178a065a0e0c5b1038225344ad81c7124907ee0fd85d905520b8e207841c848b15f4794851a845315cc9008516844711f42418ad8840f12048ee4203a44e14c4241847d132507c61ff874d0d8e081c8f892a283c716c42e08753031300ac4a6853110f5059e2528308802f00147b5801682a312042418ad4825b174c8724017802e04b40a88531090627ea0a8c483125104b6096853102a2488c931869f0d823e642418b6882a300ac099c48315b504b6096822902660544241893c82a3171423781d70836103418d413389062662096c02b0906254200bc9ff002e02bc2d889fd025a14c44e88a1713ce4ec414f86ab0d821d0c1798f7a825b02bc491829f189a452c49540af805627742988924802f176401582d5000a16c402e8105015e005c171828f05e61e52057c02b0bb20b54002805d020a02bc4a2829f189a452c4d040af8056176416a8005015e017408281e30b6221f4228893d242a029c3718d0309d60ebc1c2838b128204b48a5893e825b10dc8128150820b078c015812d0a624d8c0828ada825b24d44ab895103ae04160538d02815f02bc2e29242815f02bc00240b7a36e0c341bd831d068902be0f1802b00ba02bc015853126c61a3451640af926a255c4a881d7014e342202ec0af00b900562ad85531435001600a800503120054082816707ba04b42a98483016d04b600a898d0a562ef205bc0b70b6218bc77c91eb039245347d44105820a120c0c4801507b90416096813303e21224082818904de16c431791d91df216a45f491ea83e306241fe810504de04b42d8862f1df247ac0e8c1c9098904160c481050a56132a096c1050a460624099802b0b6204b45dc8acd053e07c45cb8eb905760fbc2198baa820b06240998015005616c45678bbd13e60e4414f81050aba)) (q (ReplayFast.packedGroup 6 0x44577838b24161e42008c5b10aa61d54371844100222b22058c115024a002c2a98ad90fce110403e8ac480170d4c04785c3001628ba003c22f000200547c085e10aa61d0c3a5874d156a2b643f287e3144a19c438a86c71e420c2c18784b9091a0ee44a8818f04d20a4400386450162047c316817d02be314c42b8ad6816317843a1867124b232e40c0408d802a088c00c404b95aa10dc56c4019802a0064014c00109e100662a8855315b500560588019002a17140008451053e328c08a812120ea2dda00cc015170a00645b585c5000211442ee829f0d02328c3a58b77022a1c5483b8b5f0882241a00cc01516d62e2c2ab84830119005602580290b8a00042d8816d0bba1d0c3a08eab0032053c0c48481002a06fc4fb92348313171400085dd0e861a7c1ae81e5110e272a0a7c5c5000217743a08eab099e12347f040198b8a00042ee87430b62053c0c4801882db00040f180010052012c0c99075022a17140b6835c837f4ec48ea8bc8809706fc2b085c5009600042ee874d0d8e1d04755802903cf187c8c68f112545062634f871b031106fe2e280010bba1d0c34f81e7003207c40df835d0aa2221c53841f1a43a0d7200cc001015e006400a41e98abe434a0f3c55f026200a2025c04b0002078e10385c506a6154c52581e316c5069e2a98b68809700a483a81150002012c2b0813082db120c6308a4a8263000c1808204805300040f48029026212d45e2835c8263171400085dd0e861a7c1fc8131088227e40f8835c82630fe42e280010bba1d0c34f85b103e2053c1ae81a704de48d40e4805a805302c40f485c5000204c491581e90b8a006c000816d03ce00a45b341e788820d4c2a98b69104a2d4c03e812520ed05b691585c5000205b2098c5dd03ce1d0c21b92cf026107c62379221244907a62ec82d5032d04c62d88717026211fc5b341e796e22d8c2a9847b06a5079600089d306a507362a989de837f154c23f835c834f00044e5835c809717142ee87430d3e16c402590cb0aa23ad438b832308ee48ec527416d8aa20d4a00fc3fb25ba314a00dc1a70036007c46f8447087e11145688aeb15f212246ba914b15be1e941918b01237e2bf200fc01b003e23e4058c5c5000202c200fc01b0b8a00040b685dc8037006c00f800111b202062a99338803f006c0d38001087e06fc55b801f010207062a98ad4810313c4040849f0802330c0e08ae8837f069c2228447003600040df81cd09121e9412481c7158907361118ad90aa607320dfc1a7088a006c00081bf1aea0c8c2d885c10bba3ad43a193b115b506fe57a81bf0aa211bc0e6c3530b86452c57b41c19efe1d0475587430ca6159426d92130b360e142299025236506fe57a85512296406c9508af6811b00041ae404ba196294a00dc5c5000216c400d808d037e17743a181c10b8a17743a1869f0222221c48440198b8a17743a1869f219648d402587410d520a7c15f86530b62154426b854b1d6a0734715835d0e76045c23b801883c70a7c22a41bf8b8a00042d885dd0e8606fc0e0d3b1119106fe2e28001053e1c4c651408d8bb20b5c0d180011bc1006e0d38001011a4e2400d40b18bba1d3436380b0803710fc2e2801b149902360df81a7088e171400084890bba1d0c34f81c120ea1e941d98115082e432c046835c8383171400085dd0e861a7c38d85b1031335d483a8323022a43dc8658188837f069c222843f0b8a00040df801b14f106fe0d384450b8a00042ee87430d3e06fc0e0846f06ba154c8668a6e837f11140df846f23a20d7200dc29f0035071e2a984f08383111422387a514c2495c86541bf888a17142ee87430d3e1c6c1fc90730842045419190cb21ee2a2a0b6c7430d3e05b20dec1d523d506b608c82b50426052a0d5c7430e36074c87b41a78bb20b6c0cbc0011cd904ce6ba832321ee04ca0c9c5550aa627920c4d3b114e1060e912871682ff15542a989d882df4bf44f0416da19a1142088c5b72761033e21b80ce81a7034c18a40e981d20442037c4e500dd059e25284c88273120411f41358b6e45ba07fc48301fd04c623c8208820b09ec2c040fd8b8a04e2070c32509b213ba061c47714d902de2af820481070b241c980d702621172040c48108ee2b8a035ce2b15cd01760cd907e8077120c268401f80ba10dc22288da802b12042418a6a801748dc002c4dd24de04b2000c0150016007c2af800500020cdc0de805b00761a0c1c1403b8b0617fc3d24001802a002c000801f0abe001409a803b051a01ac30f8071082a064a01dc2b90afa113c2b181e28017176401582d5000a0f94000801f002a157c005803b051a01ac0de8683034621a40b3403b800a0fa401585d905aa002c7f780011d020f9400f80150abe08bc1a880fd01020cdc0de81df0346021c6e78cf718f237246eb8049007502062d8844f026a05bc0c48f56801700141f28001003e002c146805b00d704d40c4816c80b70cdc929400b802a002c000800507c20fa400f80150abe12741308fe50d6e407c20584288077099c7aa4001802a00042ec802b05aa007c2af80051b1a141c1a8802503120bfc72b803b048a15a42b5805b0ae2093c7c782471e520dd49bb8d0f1c62383c0c18f610126038c035826d1caa0ed42f2405b9cae157c1178ff51c86030c02d80e91c1e06ac13381be8077) (ReplayFast.packedGroup 6 0x3a670f82ed012601b411b8e1707720ac406e826b01d21b9436d818d1b010bb670580f91b910b8e0798dc885c3342c076c0ed1b910736647803d1c1608dc70b83b9056203141cf81cd21fa08bc1198c9b044f089c70342b1846e385c70c83711c390a4e2cf8e06846f03ec6e441a1839e37ea09bcf89041d044e0d08237026e044a141c283169d078e3638677061e078c0c0428395362e3c16185b7050617cc5f2855318410a0e2378b8f1536179c08a9073050509d62da82fc84b70c043074231a0ea0a4c6ba421185e6253a046c01d005a218c3e98877025e0484046420984ea27520efd36703be4d9492689d483bf26fc9b28a1882b31a7c378815883bb1bc434f8e2b0902096a0b4c2f9046105661588593242d050e0009152802315748c283970aba4614108801121f615f201cc1df03ba00e2008c20902860044230846505c2310c2f5855d0b7605a40ef824f0532450c2dc8279221a418c16a800702b20bec6ac4169828600447d8903302d10b4e16985d105b908260a1855d230a0e4c10481dd1f910826008846108ca0e720a1c2110aba2f2c88091850726418427080c70a0a40c49818fc8802300442ae91850b5249f41048142802300442ae918521f500462ae9185226a08440508579072617fc06c80c7079e00442348895080e01e414d42e18aba084430f857922020f4489a910b0c3e41b42ae84ff0b7604fc12782e8842315748e3420f995e083c10c82111c19083e64e820f192106fe01581be82730cac09c42bb88ea0aea032c06521b10b5e2db8cb285a3195c36783c3068e0dda167c0c520210b2685882b4857f00ac2cd42bd851e0af212ac33b06660e64154825503fd0ae62b084e103ba140a155c2cf09390aa62eb869885230cdc44542898aba1fb483b931508450a1e1eb8f0a80c713f427f8063055508d62d98234850704845fe427b8242269a13ac1211411099613288a903aa22fa133c1c502a104c6241813084cb075c455404fa71a013a12fc09f0136097212bc15d00a60562109c21302b5035e06a80d70ad9092e1fa8207806e45a20f3c32309e502be04781c92731023e04084c5039629c4047802b098a072c04081e716d1023e26281cb01022da40478bd715b61a045e391790f62045424887c917a1023e26281cb011e00ec1d980ae811f020426281cb14e213140e5808116d213140478adb0056079e7bf84971651023e047920f0a9e432c34e869f1d561b040f3408f822a048483a8bc68103081c12b8081011e131400081cb0495023e00080070396131483a82ef022a023a040c081039613142a9800104e22d2a12bc00103961314911824909e1092e91384f0847f00ac13842078396131405780290396131405782490aa62fdc09080011efe1d0c338869f0de2159c8de4081898a072c00080811715016602c93028397081c125800700563dfc3a686c7047e13c47bf874d0d8e11dc0e592e101062c9211fc551047d072e0e58a4b160e48b48c342078496001c0158257040e3dfc3a686c709024b84591425b82420ad427691bc84af001c0158f7f0e8613c4125825704b609c4378869f14721cd4591425b9efe1d0c34f84ed04e228e48a38b2284af2d8c5259189160d029e05390ec849b00ac278424b800e00ac12242498f1a29c2123ccbb20620df2047c03b011d00462438010847b17c411e41618ba605820dfc1bf06a509162ab9338848303dc96a41cd81c60b8202cc059039908fe5b592e1165508a69bd800684470fe41444217966e154c5914019867a0cd400c4083864e1f2491d83190105085609090c32242176a109c78101e605620e6c151203e0314116413f8c3e04fa0b7c16f25fa0732105c483148908262ff831e84072cb41c58b3e83f73b5c1c041f58aba096a0f8cbe118160e2c60f41eb96da2e441c58b7e83cb120c23b8bd4802f0f6c00b41e3851a470a0e0c5b31f2906fe2c48122832719a40b2418f8aae17ca0c4d23f064d05fe60a8aff171a302c24887b082fb2d848ed8ad282db0fac2c1416798f204cc6eb415397fe15945fe4151a74a09620a7c48108ee2fb20a1c46908da18248e29173072504fe2f581f482670d646ec413188ee11f45e741238b663b7208fc13f1b0903fe7118430803f007c4e240c39bfe07ac01c40b18206048c1df408d906e20e46b1406b9c32050c6c0404b8096142c2868e648097384c2848e1e803f266c1c589b08037399470f850d1ce100661ed8498802b120c061401187f6007c18c846a800f00540038ac100023dfc3a686c725c22aba005c47d09e1001e008801502a20054000800702fe13c2003c001002a004400c800709e2154c5128ac508764d12003c0070036002c2ae861f002a00041f282b902ce0a6427885530fce054a00cc1c109e1004600a800700020ecc12184f10a9e04c40bf400b803217c400380150002002c7bf87430e3604cc035400b80020054003801902a235d4191936e800f00541118015000e002c02585530051002e0008015000e3e042a98ad515b21a04512400780020054046800702fe0d4c7c0858b001604543e4907720820c8c0088ac508822b62008c5b10022276c577838b01fd002e2d887550cea023c51291e7138d001e000801b002a023400380b100162b6422090771589002e3e485b10aa61d541a9800b0dc6162c83b90410646)))) (q (q (ReplayFast.packedGroup 6 0x12c04e80a1004a399c7318db526b61b54770875d1b11012e2dd803f09ba13140db800506024b141cc9238807f13147408fd7019606dc12a9135098a3a0479385ae806f048413a4017898a003c096803f002e00ce06580cd0ad9005e01f800f025a4b34019805507b6005c0dd803700f200fc007812d225a16ec2bb81f500960ea4851843080970b5417f8045800e011201fc033001e04b402a912d007e0f6c03c8017226a06ec1bc857d01ea405c3af800705aa011201fc55d00e2012c2bc8ec1007d012e06680c9014202742fa85ff1fd610c2022c283222e012a00dd1cf003500ce0198379001e04b402a8045010e1a0c97d404580660de4202800f025a44b40429379008a10c2025d11d1cb5011627d800705060b540078009239e006c1e9856d1fca2fc413f8601093a40ca01fd14d226900d688b8dd4806700cc14a4023818a09fc9cb4009806a36040118e151c26002499680f91c3100260048d430206008c70a8317077a01ac05f86d10daa1b74770838d272a0ddc7d6938b056e386c6d38e0f013a0d7c7b990e6806b00246a18d810046385470983bd00d600d470883a11a1632ec64790e9009a402436a86d91dc2190c05983be806b00fc70b8e131b9202fc01a8d0b008a323c1bc84310093130471140458046018470a4035806a00fe0118e151b920e7c1cd8d0b0c7a384201ac6b71c2d008e01a8d0b0046014402440238046386c01a8d0b1c320e14647803f008a039470b8e0b1e6a384c1b180091a8601ac35b808f1c2210440a686548047012c011927c809700d46858049817e02b2022cc8f01ce00fa01acdc9070a00d40298e1b032a02fc00480451b4e118c0b58171021e056c0894045801205cc6a140359c32002470980451c22013c70b835b006901167098e191b0200246a1841106aa012470e8e13062200246a1841100da0114049806b017e30cc08180571c3606540399111069602e402583bf01623fe410686590cc20a8c70386cd0dfe06bc1158273089901ce20880450da21b5436686fd065a112423d83ab1e15015e3768ee30ca900d67098e190012350c0358e1701c605cc6d38d81006a01cc70d84af00ad01ce23183cf1dbd00d603584ad00ae386c23181b3006a3b6202bc3b705a23f3a029cc8f01be00fe70c8e150012350c647803f00d6014c3d68e1680a738640048d43191e00fc03580bf0792014c1f6835100f618e432b86ed1b01014e1e48c8f24d612b470c80091a8600fc0358e1106da10449ae404f8632015c1bc8c40808741b47638bca801336040278e1100d600240848da700a606346478043200201fa029c04f1c2238641b58e1c8013013c7088e19017e00241a8836d00a500266e480731b4e386400484ad00d602fc7d686611dc21bfc31f84490812022465f8c8e811301ac0ce4073a0463722030ce1900d603b2027c04f1c2e384c70c8ec1191e0d8c0278e171d82323c35b8d0b00c201ac38686390c7e195c37e8073081204bc08481411b0101ce70c8009095a01ac224404f9c2601cc02783d5031a0e04993404f9c320d6c1db83192322385404486e9021a002425680e7009e06441ec40899c320d6c0bb40739c2638641ad83b7001212b405f8073063238548188d0b01c603a2039c4091c2638641ad8009095a01ac22486f90d9e4cb470a8431093e3b62027c0bf203d002605f901f0012063464740099a1600240848da701120d44035870d0c72195c027400980e600240458e610f3d022e0458e11011200247308e1d06a2342c6fb84eb011e14ea03fcc8f00d601fc38680dc8117022c04481fb1b9106461cf8d0a81bb342c3c98f350f3d022670c80090e7e045493980891596441c14f81b121950226004873f1c3249cc04481910872045405f8c35186e095c15485d7058e163c79e91070bce03740e68c9b11450646004873f1c32441c08a80090e7e38640e6854f03223864004873f24e6141470c80090e7e04540e482b50d3a1aa473082a923de2b2a0e6cbc51e0a483c14e8e271595014e0298c8e8323064400487c6833b1c343e18d0a83233bc4004ce13033a073470b82271b020024647808981123722004c06b00123b846e48fad0322369a0cec1cd1c2e0edc113806b017e42fc6c084310952129c06d82631b92022464780e71e7244346d3404f9f5a3602024c19d00920e940274227839a08cc113410d821a323a119c10d0701089e0e680bf2555073605f80ff0116073470a83511c220c4c2048f1f1a1601241d0832d0d961b3c9968e12839b02fc1e483ed01160dfc0c6ced71b91022e9ab808b06f2323c7098e1900c2385403580ed1fee342a0a6c3f70899022e05f8e131c3201840359289059e0f7c70a8ff71a1603b40458c8e82833eb46d3410d829a372207cc3611c3903b61b18317077a44cc386406b80d637240768ed71a8503ce0958129021a1082076ce1902823602074c39f1d8903766ce824a817f0b8407680bf018e03740628dc9071e382c1718c8f056203a43e6822f047208cc1138df681db037411b8e17073e0e9470a90651c2103a6171806b80d6323a06ec0dd046e385c70d84af1c31037670d8e1301da342c6e480f301f203740e68e1481bb03cc647803d01f2382c07482371c2e0ee415880dd031a0f6487e86e71936191c39c822f04660a4a0c6c2371c2e031c1d2926b1c21) (q (ReplayFast.packedGroup 6 0x45e4544407f80fe2b842ab828680ff1ec45b68a5900f3155c907406580060c0405b403d80d6007c9bd8c2d007a48f46ba806500820ff403f80070aae05f2032c01f247a375c6ba806507920fb407b813318f1019603c8ddc807b019467b801f26f6376c01e8ddd073e01fc03ccdd906b6377a01ecdd91bb6019467b806b003e4dec001822f016a01e401e808318f102d66178003016d01e694482cf060a375403c808381ee03fa03cc5bd18f201e420f8dd702ce0e8403fc007173901e661785751b9e3784134836504323d52035c4310f92410483a8065003e4dec773806b032a066441d844b05b501ae00f90750f923b9c820834100ca4dec0b881a509563d8c003807e80cb019480f8003060202dc218801f03123b9a032ccbb003e4dec82086b706ce030202ecb6115a645e453440599f4e098200fc003060202dc02c8229003e4dec16d81a3006b0bfc01a4059803e4dec2e78690803f0c049bd800307f216f42a4801f2036410491d86090bfe019402e825f00f2088c15c808304c2016478f901f0ba601aa041c56f0c9a32ec7e2815c80f3182400180eb040e098478f80e7048d01761fc85492746007c80d860926f6000c05a85ff219210c421785cf00ba0a040224065872a10c200fc08300ca44e4079807901de0cdc19183f90a920c049bd80030b7a007c0e2855f02a1007e098808f0b7e173c2e9801e80cb41d403c80ef0602000c1fc85bd219201942af805880cb020c89c808f066e0c8c9bd85bf0b9e0192079c331066e000c07981e909c503ce03c83f90a92000c30481510c124c0c11680c5206101e6180833707f215242de8ffb0ba6173c2df808322724dec07783370646001c032c1e5003f0a0c314919f222e0b5403c8e55003e07c4032807a81df4dec17f405980b2008413340ed96da2e440f5872a8097012c4c040db81b600a2075c4df064103a60d182fb1a65039e075837c81cb11bc2108bc481c704048e8855717b1037e61c8ebc81bb17cc0e086a7271d036e7ba804c815f1144000876e801702bc47588f1001a013400588ee815f23c40008051015e2392065c0010bb902fe26a81bd03aa149c868400b8002002c2a9808f11ca01440e48d308017000400540b98b6e07dc87585f3051a072435d821b04b1015e45e8001117a015c2f88051017222dc0398eb680af44b445e80b9116e22c42ab800700ae023a05cd12d117a131400081c9117a014469888ac809303ec02440b18216398204fc47d047208ec901409b931e01cc49d898f013634c44b0409b931e00ac4a791eb0d3e1b044c7802b12e20844185897081230034020408d8392078a020cb1d14c602345ad82f1027624041b78acd16b601048bc8163022a106428f408d9776030401580731a6100a62288a6f0aa602340148a90811b47e4048808d0a56250a048d12d15223dfc3a686c714a24b84026408da25a2a42014d22500510136026912d01350136048802b009a2f14058404d947e3c5c5a3809f009a2d0404680b380563dfa026c04d1e2e2d1c0158a3f2602016c5a181c90b860b2204fca3f009a202404f8b41051207ca04fcf17168e00ac51f80af164d0136048809f178a013496d8001042a28fa058cb27038e2d1204fc09126f6176404d408d8e8602348a4409b800e2d1a048d12d168d02360ea89668117302c0ea89b08113135c0e04051a25a0142029c5e305a617a2028c8d300a2014c468405188a2234c00388c50aca0142043c3370912217402f80f280f3021452c8727148d00ce16185f2801b16ec2ae800d027e00cc30f8079204a000c1f181a8805f49c424e402392322fb421e8bae803b4bc427f400d8862128c00e802f0046157430f800d17e101fe88b8cf880470074017855d0b760c0417484be801b128c252855d0c3e13742e9800d06e615ac011857a801b174c91c84dd23d212942ae861f06ae160c07a830107023c1c83a9315001900be25184a50aba187c1ba816d094612941ba80030aba16ec30f80db093a01fc14284bb0afd00760438395091a15742dd801d0062026c012861d011200bc0018301040a12fc19f8913011900be00e802f03c21312044c3e5002e0e02043c0870ac6157430f857b0ac615742dd861f06024bd4001819f0c1d021e2b180870602022425284a306e9022630f855d0b7615e40cf82e90ae9021e2b1855d096d02162b2845080ff000c12d4033806615742dd861f0862130425e83cb0b0615e41808279049e4bd203dc20316a100ce218834323d2157430f807b00660f2a03dc3430c3e01ea02aca7500aa2a2203dc55d0af101e6242849f099901ce0e4808e80e316ec8d6401b80360022037d363126a24940eb895680db3cb480b406b81de4c12030c4810429015e0e481be80ab0aec2284053800e00042ec88c505ba014c8f48e03119e09942af8f7f0e9a1b1c028856300de230c1788f971cb60a3493881f880a711440e48053119e154426b814280a7001c4628cc50ac6014602788c2809b013430d8733009b2fcc0268006809f0bc415f404d97e62dc401582711661012e33e89b8807f155410f82a702d10016002803f0bae09dc165403f800a002415b8017013a027c048809b014200946898ca91c6a399c6da80df04da00fc6c48e71030a041c1e0403f819a032c002812d0ad900162628351036e00fc2838005056e) (ReplayFast.packedGroup 6 0x2ca01ac02f006e00d40204037801a00161fe802f000a16c401b80b30e8609bc38b4037800e00ba002c02f006e01042d8800501661d0c34f8717009e154c2628b1500ce296a027c451163e01160e88f74806f00bc2d8800701661d0c3a280370c5e154422881dd26f62e9201bc02f044200d69d5809a8063120401b402f94d22e742418b210b6e2f042a985f305862d82016c1a71715006604781c901661d0c38d8019015e092200cc08f039202cc3a1869f00563dd415a801900c1008601085ef0bda0adc002894905aa27541478c3b00da037a010c2b7000a25242288021243e2752010c00d2461007600689b912ba25248bc87b1022a004424887c91361005e34f8f750305004e2ec80098012003400285b126f600b2004c005001a004c2f6803126f60022009c00d245e00142b0800326f6457401885f3003a2c4c59c8121011a47da004c059017a005c15082f10012004c8f4401796a2154c59640098506171c1788009051a3e5c88f86c102a61a7c9954009800648dc2b0802f002e0024010857c802f000c91b800d0ac200d406282cf093a005c09b4035845a07fc24e80f7041d00760068bc50ac20072018c02908a2296453a8a4705e206d2016cbc5000202cc262874303921a7c38b80db005a11442a98a3904e2292a016c0011eea0ad444882170aa610dc030401da172212c007c2f1000602e2004d2370ac2031414c822d1fea0262002d237000a0bfc16a82010089001616a8007000a16ec91c91e90ba60bfc88b83011cb64afc0128039080a10b2002d2370ac216ec002800f019203540cd8301225a00b4003911705aa07f40048e5b0062137400e80c28063035c141850b1cb900b62dd80630ebe13740ff40198aa62242007c005001a003c26e9319095617ac038400f898a001491b912d0032003c7c492710ebd006600192370ac200640ff8105018a127200cc00f000600142b0875f1e4a3cec24e400f801a003a002c0030009003e0038096800b15842d5801d26a213fc91b800d001e00b401882ad26f60cfc3d580b1225a001400b815705b9003e2b085ab09fe072400e9351053a1234006912d001e0b5413b937b07460b048ae9185037204b4056849d051a0a5c01a83750ada0b1400c4035a2ba123425383d30033013c14180ed1c4a01540e1807a801f00d42b085ab003a4d4427f85a7246e003403e8083055a006409781b9001e0b1c0cd8f3b005d003e007815501560fcc15540838216084a03ec07d002e042c0ad4035a25a0b7401a807d000a005c085800705fe445c08f800a806b0b7400681a30106001c01a408385ba4dec0418439032d02b614c92cd04a2097204cd2fb0939025e917828303923a0416a8009012e02645588ae1043a2c0a027cbc5009e0932017cf25005d013e05987430d661a7c1578451009e29542b2853f2582290a04cc1ed053e2604986896e812f28cc0f6894880b3266c2a989c4809f00ac48980290922293c0278a3c804312747228021015a0162035c1d700d502568968b79012a2dd44ba827d0e861a7c58480990392131404b8b7281333dd4526409783aa293204acf87149a2de404a800d16e625d43928b08812b2ddc5268bc516120254875855316c5025652681c923d22692021c55d09fe00347638241008501860308b2280cb0194312409380ca1a52038c40100e101ae2ac830680af04848ba4051823a0562008c27b1291002e47d89210022247c2a880570016246402885b708ee18bc3798093121500464858921001624641c5800d123a11c402885b70aa617cc36381a300d60b7417580111bb5015e02885b71216230402b81cf0579020e16e80948017020c0054093827200f448a4083917a242c02882f10542222446082dd0126155c48f800d0106025609580e881070bc4041409380a20bc415088891182025423f80930b7a245204ac0510b6e00ca049c55f08f62474001813e81074dec02e82ff05b6068c6ea407f8b6a4012035c30b11f5017e02f812908060b62032c06b00fe216c04987430dbe0194041887080cb01ac03f885b0aae01940008095012e1c6c3598099064613bc2c882e7102502663818099111602d204cc07f10b6025404c83ef07f6220423a845e816b01ac03f885b00ca001c000888d019e02d203fc06b00ca0004039807e816b4dec438406b80ca001c03580b30e8619c444b800d20862232035c065000e01ac3968745016501ae032806b000e02d43ce8095012e02dc05987430d660b9440540b780ca001c26e91e9060601940008099012e3d0471e8dab232a004205ac099012e1532049c0650b82032c03240838132024c2ab884680ff1dbc83c854a80d701940358833001a20d4003802b048a208a035c8230906019404187a700d620ac21b91bb0f7101ae032808f039201ac3a187b900fe110400f881e80ff019489d807e8107019404781c9104616c404b80ba80d71acc035407f8bc200ac3ed40798b66063a032c0650c361ccc032c0791126410c3378f6500ca206203cc7d1001a227404a809710322184241825280d71fd474887b880cb3a443e8405d801a00f6032806b007a01741fc801f086248f420f80ab044a3b7a02ec01f00d604549bd83f91aea48ec072800700b900f69bd82d5007901768cf817f00f201fc02e407980522bec03c8bda80ff01fc24892b915e6))) (q (q (ReplayFast.packedGroup 6 0x1c04b8088804300d40ea80730135005e01a804107ca018c1ea804b002d0056004803500ee00541ea832300ba018200ac0350082005c1ea83230096018a004c009004647a40e480170602058400982f3002a0082011c00d00124c0416791e91d82009428d8573004500960048025036e3a1c180804680471374576879a801344b404f8023001200bc19b80350a4e018a017c009225a027c011807900c50026896809f001200bc03c801680c301040168785003100be19b8009225a027c01a8527002d0026896809f07aa0c8c03080d300f2010401786e1001200b2030d12d013e008c1ea8323066e00d429380410097155c23d80610b66012c37082f705ea0ec411a8f0b014a1b0424a8093061d008e1f2912d004501ae03d806b00f90076896801c80d3023c039803b00a6003401a90db00d1023e039803b0052019c041d3a100d31b04034400586e2001203cc52d000901de299800480eb42d4255407380de014c03880670012467c01940699f320062033c0070aa601ea032c009012d015603d807300a600dc03a4053811e020c1d98090809f0ca4002402b85420a7c027401d803a005a003c0070012001c01e802a800f1144034805500ee001c03280870b6e4e840294007890601a4006803500f21a4c053800680a71b047cc80068057019c034805325c21b0434f802a800300048344035800200d2017c001005d00860008020803b000400e401180020042025c0010095028e0008208813f0004141409b8002077a04cc0012575025e0008628812300040f2408f8002061a045c0010235021e000926881070004917408180022c4a03fc001179901f60008a0080f7000453a407780022f9a03ac00116d901ce0008bda80e3000452c406f8002291a036c001146501a60008b9080cf00045ff406580023062031c0011371018600087a280b300045044057800227aa02ac0011439014e0008b5080a300044f1404f80022ac2022c00116710106000899a807700044ea402d800224ca00cc0011291005e0008980802700044ae400b8002269a003c9c500030004005800701661d0c34f801302de01144e5400b800e02cc3a1800b000216c426281c9002e082c126400b801a00060058019000227fc278400b839611dc0058175244d00ae99584508033001c001855f003200ac0e58001007613c40168040803300640e58001244e038c2784019800e000423e84f126f63dfc00c81cb086e220c24b8b32805b072c11f802c80830b7c5a54035971a2a5c5a6803501e2002a01bc041026a480a01ac87f169a10040278a19006a305492e815f152e00dc35a934117f100d6970803517c1013e5a68a970bce048401e8bf8808317c411e81810ce619d477c86c5056a027c187403782421ad201ac6bf1d561b0435986c7171a0bc4256855b08f601fc38b8bf90b0a161c30b92f7091a115c034402b8b2e04fa013c2d7241e01ba011c00d01a5005614f82f30d41002e020800d004e002c8968c0a8017010401580230016009c2d980351512496c51482f3002a3d5a01ac027006a44b44d84035804e00d40ea80230082303c0f291f709ae2fb40e981c0806b16cc01580230016010492d8f87006a2bc41f891da806b0104005925b004602fc2938243069d00ae013912d16fd008e013912d00b2302c2ab8bd48017009c01180410c3a002a013c007006e02cc01a84972752001c1268059000e00ac0138035011e072402b8beb0aae2f0a01bc02b004e00d404a807300ad009e020802700a100d60208035000e02cc0158743011e072401b801514da155c0df40378d3e1c6c8a482af022a16440f382b2806b0104028800701661d0c34f8041011e07247ba80368047010409e8023000a00d40278053011e072404380071506481c059405380a6013c02080550069014e027804100a30034541404f809e00d4013c0070056170400a802714d9013e01a800701661d0c34f811900e60ad201ac041006a04f4029403595122dfc08c80a280470104027802300ba013c0288059181600d408c8a0d03ae0ad4352867503ca479c5ea4059801a0102028c03502321704223805900c2469431a8fa30bbe03f4949870103921d0c3a582a3054a0204338869f0c6606b40a381db031601440bc4061808200345be4059888e170401a8119000e14bc05980d10e861d2c38d86710d3e0d248a48633022e4df40e481d9010205240a5814700ea016403280e10be206040bd80a9030a064c32240598c9219b439c8179030a059201ac023006a045483a8040806b013c54485c1088e177c3a58633006a052a011c04f027a07bc0118a4f151248642e084470bbe1d0c3a588a1232e19c4319817b028e0614083805080ab003402a4051859a0592011c13d03de013c1a880590046053c5f680510cc6193a02cc13d03de17042238073234901561f38bea809f1874020d12d00822dec5bf8a4f0d0208a404a4041808200a46038007180a02cc3a18111179d01060208b3f009e0104003868126f62cba027ca3d0083013c0208a88809f0a2c98d8041011647a414182c305e2171c3b586150c2e15948b64041847e001a01bc00d167900d603b8940805f16dc4a44005a25a00bc0028035012216c4273800701661d0c0a28716806b00bc00280010be200dc020800701661d0c01a8451009e38ac52e404f8356) (ReplayFast.packedGroup 4 0xc046400f80e6157c029800f000f0194003855b0012019a003c0650116003403e8067000e0152008c01703420042004c05100ae028c2f34007824201fa002c01d225a001401a8015001201dc9bd802d0026001c020804f00320a7c1188022801344b40028035002a014c00e8009009e01aa004c01d003644b4002803500a6002427b401da25a001401e401ba25a001404d4009800a44b401e808a800b0024820800920e617fc00a90750aba4dec8968005098a13e40218157086201240ca90c50b05001616d800480130054896937b07f2007c262801b001a108402f8005834637846ef8009000a009200dc4c5003e406c19a8125002a44b49bd82d50036033406c80c700723a1c14d87810f26007200dd37b225a0b5400684c5003e406c19a8015086200840138127018a06dc8a5809f0ada006a013c7811f220572012c2db03463772011c09900c1007e8a6841f0c1213f200ad12d26f60fe400f802305220cdc83b87ed00b64c04072811509a6072404f8087002a0092011c3f9219244b404f937b003e022c01a809b00a600ac0118425004d00ae04d803509aa022c00c852702450096003806d007601bc042803e8043027405080c900e9005e0908044802b16dc015901880130c8c00480150042005a011c5b301b900860108053006a)) (q (ReplayFast.packedGroup 2 0x2548ae800700a617cc353932b010100068ae800700a6000c0058001001a00240088036801b020c01d400b8016000c0068035065601ec006809b00a6048400382d6800300a40298007000242e4026400b8006014c8ae8059000e1c5c3608f990015000e8ae80730abe014c003862f0be63be40078017056a) (ReplayFast.packedGroup 1 0x44b4002800322ba001c000804500a600ca000c00322ba01a4000800700610006000800380e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25452 : (runProg 6 (evenMask 217) (s25452,get4 s25452 0) p25452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h63 h64 h75 h78 h84 h90 h93 h96 h99 h102 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s25452 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4382 u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z967 u84 84),(R Z5266 u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5817,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3203 126),(R Z7522 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z166,(R Z4635 u117 117),Z166,Z166⟩,⟨(R u71 Z1167 71),(R Z5390 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6794,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3503,(R (R Z7801 u99 99) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z387,Z4843,Z387,Z387⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5499 u117 117),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R Z2610 u116 116),(R (R Z6944 u16 16) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3733⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R (R Z5125 u84 84) u96 96),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),(R Z5632 u96 96),(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,⟨(R u120 (R Z2929 u116 116) 120),(R (R Z7217 u28 28) u75 75),(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4424 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R (R Z5314 u90 90) u96 96),Z1044,Z1044⟩,⟨(R Z2183 u108 108),(R Z5864 u117 117),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3318,(R Z7601 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4696 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5419 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2429,(R Z6839 u28 28),Z2429,Z2429⟩,⟨Z3566,(R (R Z7849 u108 108) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u14 Z459 14),(R Z4899 u117 117),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R Z1706 u99 99),(R Z5530 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2665 u99 99),(R (R Z7049 u75 75) u108 108),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3782⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5151 u84 84),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1931,Z5666,Z1931,Z1931⟩,⟨(R u121 Z2957 121),(R Z7301 u16 16),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4484,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1100 u30 30),(R (R Z5334 u90 90) u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2259,(R Z6602 u99 99),Z2259,Z2259⟩,⟨Z3357,(R (R Z7683 u108 108) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z319 71),Z4782,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1369,(R (R Z5439 u96 96) u117 117),Z1369,Z1369⟩,⟨Z2489,(R Z6870 u108 108),Z2489,Z2489⟩,Z3615⟩,⟨⟨Z550,(R (R Z5080 u84 84) u90 90),Z550,Z550⟩,⟨(R Z1761 u102 102),(R Z5566 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2726,(R Z7091 u108 108),Z2726,Z2726⟩,Z3858⟩,⟨⟨(R u65 Z851 65),(R (R Z5183 u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),(R Z5703 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7388 u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4547 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,(R Z5356 u90 90),Z1128,Z1128⟩,⟨Z2330,(R Z6746 u116 116),Z2330,Z2330⟩,⟨Z3430,(R (R Z7751 u28 28) u99 99),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4813 u93 93) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5462 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z6896,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3675⟩,⟨⟨(R u14 Z603 14),(R (R Z5103 u84 84) u93 93),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1826,(R Z5596 u96 96),Z1826,Z1826⟩,⟨(R u126 Z2816 126),(R Z7143 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3880⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5231 u93 93) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u120 Z2062 120),(R Z5741 u102 102),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R (R Z7451 u16 16) u28 28) u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4396 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z973,Z5275,Z973,Z973⟩,⟨Z2136,Z5823,Z2136,Z2136⟩,⟨(R u126 Z3207 126),(R Z7574 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z189,Z4654,Z189,Z189⟩,⟨(R u71 Z1174 71),(R Z5395 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2386 126),(R Z6802 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3519,(R (R Z7821 u99 99) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z418 65),(R Z4849 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5511 u93 93) u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2619,(R Z6955 u108 108),Z2619,Z2619⟩,Z3741⟩,⟨⟨(R u7 Z720 7),(R Z5132 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1877,(R Z5638 u96 96),Z1877,Z1877⟩,⟨(R u57 Z2939 57),(R (R (R Z7255 u28 28) u75 75) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4430 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5319 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2188 u108 108),(R Z6164 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3323,(R (R Z7616 u99 99) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z270,(R Z4751 u84 84),Z270,Z270⟩,⟨(R u121 Z1276 121),(R Z5424 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2440 107),(R (R Z6846 u28 28) u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3572⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5062 u84 84) u102 102),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1724,(R (R Z5536 u93 93) u102 102),Z1724,Z1724⟩,⟨Z2674,Z7062,Z2674,Z2674⟩,Z3801⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5165 u84 84),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1940,Z5680,Z1940,Z1940⟩,⟨(R u121 Z2961 121),(R Z7328 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4498 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1104,(R (R Z5340 u90 90) u96 96),Z1104,Z1104⟩,⟨(R Z2264 u43 43),Z6713,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3375,(R Z7703 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4788 u90 90) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1390 u75 75),Z5446,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R Z2502 u108 108),(R Z6884 u75 75),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3620⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z5086 u84 84) u90 90),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1788,(R Z5572 u93 93),Z1788,Z1788⟩,⟨(R Z2741 u61 61),(R Z7118 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3862⟩,⟨⟨Z864,(R Z5196 u90 90),Z864,Z864⟩,⟨(R u71 Z2007 71),(R Z5712 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7413 u16 16) u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4568,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5361 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2344,(R Z6759 u75 75),Z2344,Z2344⟩,⟨Z3441,(R (R Z7759 u28 28) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z344 7),(R Z4819 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),Z5468,(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96)⟩,⟨Z2573,Z6900,Z2573,Z2573⟩,Z3691⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5109 u84 84) u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1831,(R (R Z5602 u96 96) u102 102),Z1831,Z1831⟩,⟨(R u120 Z2857 120),(R (R Z7154 u99 99) u108 108),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3885⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5243 u96 96) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u120 Z2075 120),Z5761,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R (R Z7470 u16 16) u99 99) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4404 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z980,Z5293,Z980,Z980⟩,⟨Z2151,Z5838,Z2151,Z2151⟩,⟨(R u63 Z3231 63),(R Z7589 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z194,Z4666,Z194,Z194⟩,⟨Z1199,(R Z5401 u90 90),Z1199,Z1199⟩,⟨(R u63 Z2404 63),Z6809,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3531,(R (R Z7827 u99 99) u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z431 65),Z4863,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),(R (R Z5516 u93 93) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R (R Z6997 u28 28) u108 108),Z2635,Z2635⟩,Z3759⟩,⟨⟨(R u71 Z733 71),(R (R Z5138 u84 84) u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1919 u102 102),(R (R Z5648 u96 96) u117 117),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2946 57),(R (R Z7283 u75 75) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4148 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4442 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,(R (R Z5323 u90 90) u117 117),Z1077,Z1077⟩,⟨(R (R u107 (R (R Z2240 u75 75) u99 99) 107) u108 108),(R (R Z6344 u16 16) u116 116),(R (R u107 (R (R Z2240 u75 75) u99 99) 107) u108 108),(R (R u107 (R (R Z2240 u75 75) u99 99) 107) u108 108)⟩,⟨Z3333,(R Z7643 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4757 u84 84) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5429 u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2475 u64 64),(R Z6856 u99 99),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3589⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5068 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1740,(R Z5544 u93 93),Z1740,Z1740⟩,⟨Z2681,(R Z7070 u16 16),Z2681,Z2681⟩,Z3823⟩,⟨⟨(R u1 Z823 1),(R Z5170 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1950,Z5687,Z1950,Z1950⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7355 u28 28) u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4516 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R (R Z5345 u90 90) u96 96),Z1114,Z1114⟩,⟨Z2295,(R Z6733 u16 16),Z2295,Z2295⟩,⟨Z3386,(R Z7733 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z328 71),(R Z4794 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1430,(R Z5450 u117 117),Z1430,Z1430⟩,⟨(R Z2506 u108 108),Z6888,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3644⟩,⟨⟨Z586,(R (R Z5091 u84 84) u102 102),Z586,Z586⟩,⟨Z1818,(R (R Z5582 u93 93) u117 117),Z1818,Z1818⟩,⟨(R u62 Z2777 62),(R (R Z7130 u28 28) u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3868⟩,⟨⟨Z877,(R Z5202 u90 90),Z877,Z877⟩,⟨(R u71 Z2019 71),(R Z5726 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),(R (R Z7440 u16 16) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4575 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5367 u90 90) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 Z2351 62),Z6770,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3452,(R (R Z7768 u28 28) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z364 71),(R Z4824 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u63 Z1557 63),Z5483,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2582,(R Z6928 u108 108),Z2582,Z2582⟩,Z3708⟩,⟨⟨(R Z651 u93 93),(R (R Z5115 u84 84) u96 96),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1835,(R Z5610 u96 96),Z1835,Z1835⟩,⟨(R u120 Z2913 120),(R Z7163 u108 108),(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R Z3986 u90 90)⟩,⟨⟨Z940,Z5252,Z940,Z940⟩,⟨(R u57 Z2089 57),(R Z5770 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3191 62),(R (R (R Z7484 u16 16) u108 108) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4415 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,Z5301,Z989,Z989⟩,⟨Z2161,(R Z5848 u117 117),Z2161,Z2161⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7593 u28 28) u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4680 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1224 120),(R (R Z5408 u90 90) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u63 Z2415 63),(R Z6825 u108 108),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3547,(R Z7835 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u14 Z452 14),Z4881,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u65 Z1692 65),(R Z5524 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2661 u116 116),(R Z7027 u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3764⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5144 u84 84) u102 102) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1923 u117 117),(R Z5658 u102 102),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2952 121),(R Z7295 u16 16),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4452 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R (R (R Z5329 u90 90) u93 93) u102 102),Z1088,Z1088⟩,⟨Z2255,(R Z6493 u28 28),Z2255,Z2255⟩,⟨Z3351,Z7659,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z315 7),(R Z4763 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1358,(R Z5435 u96 96),Z1358,Z1358⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6864 u99 99),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3595⟩,⟨⟨(R Z518 u43 43),(R (R (R Z5075 u84 84) u90 90) u96 96),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1753,(R Z5549 u93 93),Z1753,Z1753⟩,⟨(R Z2691 u56 56),(R Z7076 u16 16),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3833⟩,⟨⟨(R u65 Z843 65),(R Z5176 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1986 7),(R Z5694 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7365,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4263 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4536 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,(R (R Z5350 u90 90) u96 96),Z1124,Z1124⟩,⟨(R Z2316 u61 61),(R Z6741 u99 99),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3424,(R (R Z7737 u28 28) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z332 71),(R Z4802 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5457 u102 102),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u57 Z2515 57),Z6892,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3651⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R Z5097 u84 84),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1822,(R Z5591 u96 96),Z1822,Z1822⟩,⟨(R u62 Z2790 62),(R Z7134 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3876⟩,⟨⟨Z884,(R Z5211 u102 102),Z884,Z884⟩,⟨Z2052,(R (R Z5734 u102 102) u117 117),Z2052,Z2052⟩,⟨Z3071,(R (R (R Z7446 u16 16) u28 28) u99 99),Z3071,Z3071⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨Z162,Z4624,Z162,Z162⟩,⟨(R u71 Z1158 71),(R Z5375 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 Z2360 62),(R (R Z6783 u16 16) u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3491,(R Z7789 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4834 u96 96) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u63 Z1566 63),(R Z5490 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2596,(R Z6937 u16 16),Z2596,Z2596⟩,Z3725⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R (R Z5120 u84 84) u96 96),(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨Z1857,(R Z5615 u96 96),Z1857,Z1857⟩,⟨(R u120 (R Z2925 u116 116) 120),(R (R Z7186 u75 75) u116 116),(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩,Z4018⟩,⟨⟨Z958,(R Z5261 u102 102),Z958,Z958⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5777,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3199 126),Z7501,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4374 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4384 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z968 u84 84),Z5269,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5818,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3204 126),(R (R Z7529 u28 28) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z182,(R Z4636 u117 117),Z182,Z182⟩,⟨(R u71 Z1169 71),(R Z5391 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6796 u28 28),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3505,(R Z7808 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z389 1),Z4844,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5504 u117 117),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2611,(R Z6949 u28 28),Z2611,Z2611⟩,Z3735⟩,⟨⟨Z705,(R (R Z5127 u84 84) u102 102),Z705,Z705⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5633 u96 96),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u120 (R Z2930 u116 116) 120),(R (R Z7234 u75 75) u108 108),(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4427 u96 96) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R Z5315 u90 90),Z1046,Z1046⟩,⟨(R Z2185 u108 108),Z6029,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3319,(R Z7603 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z247,Z4703,Z247,Z247⟩,⟨(R u57 Z1244 57),(R (R Z5420 u93 93) u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2432 107),(R (R Z6841 u28 28) u99 99),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3568⟩,⟨⟨Z464,(R (R Z5057 u84 84) u90 90),Z464,Z464⟩,⟨Z1712,(R (R Z5532 u93 93) u102 102),Z1712,Z1712⟩,⟨Z2668,(R (R Z7051 u75 75) u116 116),Z2668,Z2668⟩,Z3789⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5152 u84 84),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1934,Z5667,Z1934,Z1934⟩,⟨(R u121 Z2958 121),(R (R Z7303 u16 16) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4181 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4490,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1101 u30 30),(R (R Z5335 u90 90) u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2260,(R (R Z6646 u99 99) u116 116),Z2260,Z2260⟩,⟨Z3359,(R Z7688 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4785 u90 90) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1372,(R Z5441 u96 96),Z1372,Z1372⟩,⟨Z2495,(R Z6874 u108 108),Z2495,Z2495⟩,Z3616⟩,⟨⟨Z555,(R (R Z5081 u84 84) u90 90),Z555,Z555⟩,⟨Z1762,(R Z5567 u93 93),Z1762,Z1762⟩,⟨Z2729,(R Z7097 u28 28),Z2729,Z2729⟩,Z3859⟩,⟨⟨(R u65 Z853 65),(R Z5185 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1995 7),(R Z5709 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R (R Z7393 u108 108) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4548 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,(R Z5357 u90 90),Z1129,Z1129⟩,⟨Z2336,(R (R Z6749 u16 16) u75 75),Z2336,Z2336⟩,⟨Z3433,(R (R (R Z7752 u28 28) u99 99) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z338 7),(R Z4814 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5465,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),(R Z6897 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3677⟩,⟨⟨(R u14 Z609 14),(R (R Z5105 u84 84) u93 93),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1827,(R (R Z5598 u96 96) u102 102),Z1827,Z1827⟩,⟨Z2825,Z7146,Z2825,Z2825⟩,Z3881⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5233 u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u120 Z2064 120),(R (R Z5743 u102 102) u117 117),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7457 u16 16) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R Z4325 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4399 u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z974,Z5286,Z974,Z974⟩,⟨Z2140,Z5826,Z2140,Z2140⟩,⟨(R u126 Z3208 126),(R Z7578 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z190 u84 84),Z4655,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1175 71),(R Z5397 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2396 u78 78) u102 102),Z6806,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3521,(R Z7822 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z421 65),(R Z4857 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5513 u93 93) u96 96),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2620,(R Z6961 u28 28),Z2620,Z2620⟩,Z3753⟩,⟨⟨(R u7 Z722 7),(R Z5133 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1879,(R (R Z5639 u96 96) u117 117),Z1879,Z1879⟩,⟨(R u57 Z2940 57),(R (R Z7261 u75 75) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4136 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4431 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5320 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R u107 (R (R Z2237 u75 75) u99 99) 107) u108 108),(R (R Z6228 u75 75) u116 116),(R (R u107 (R (R Z2237 u75 75) u99 99) 107) u108 108),(R (R u107 (R (R Z2237 u75 75) u99 99) 107) u108 108)⟩,⟨Z3325,(R Z7621 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4752 u84 84) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u121 Z1277 121),(R Z5425 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2451 u127 127),(R Z6849 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3574⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5063 u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1729,(R (R (R Z5538 u93 93) u102 102) u117 117),Z1729,Z1729⟩,⟨Z2675,(R Z7064 u108 108),Z2675,Z2675⟩,Z3803⟩,⟨⟨Z811,(R Z5166 u84 84),Z811,Z811⟩,⟨Z1943,Z5681,Z1943,Z1943⟩,⟨(R u121 Z2962 121),(R Z7341 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4224⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4500 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1107,(R (R (R Z5341 u90 90) u96 96) u102 102),Z1107,Z1107⟩,⟨(R Z2265 u43 43),(R Z6716 u16 16),(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3380,(R (R Z7714 u99 99) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z325 71),(R Z4791 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1391 u75 75),Z5447,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R Z2503 u108 108),Z6885,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3632⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5088 u84 84) u93 93),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1789 u43 43),(R (R Z5573 u93 93) u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2744 u61 61),(R Z7124 u108 108),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3863⟩,⟨⟨Z866,(R (R Z5197 u90 90) u102 102),Z866,Z866⟩,⟨(R u71 Z2012 71),(R (R Z5713 u102 102) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3033 57),(R (R Z7419 u16 16) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4571,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5363 u90 90) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2346,(R (R Z6760 u75 75) u108 108),Z2346,Z2346⟩,⟨Z3443,(R (R Z7763 u28 28) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z361 71),(R Z4820 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1553,(R Z5469 u117 117),Z1553,Z1553⟩,⟨Z2576,(R (R Z6913 u75 75) u108 108),Z2576,Z2576⟩,Z3696⟩,⟨⟨(R Z647 u78 78),(R (R Z5110 u84 84) u93 93),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1832,(R (R (R Z5604 u96 96) u102 102) u117 117),Z1832,Z1832⟩,⟨(R u120 Z2858 120),(R (R Z7156 u99 99) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3886⟩,⟨⟨Z917,(R Z5245 u96 96),Z917,Z917⟩,⟨(R u120 Z2076 120),Z5762,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R (R Z7472 u16 16) u99 99) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4407 u93 93) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,(R Z5294 u117 117),Z982,Z982⟩,⟨Z2154,(R Z5839 u117 117),Z2154,Z2154⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7590 u28 28) u99 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4667,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1205 u56 56),(R Z5403 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2405,(R Z6811 u99 99),Z2405,Z2405⟩,⟨Z3534,(R (R (R Z7828 u99 99) u108 108) u116 116),Z3534,Z3534⟩⟩,⟨⟨(R Z436 u75 75),(R Z4864 u117 117),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u1 Z1666 1),(R (R Z5519 u93 93) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2652,(R (R Z6999 u28 28) u116 116),Z2652,Z2652⟩,Z3760⟩,⟨⟨(R u71 Z739 71),(R (R Z5141 u84 84) u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5655 u102 102),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z2947 57),(R (R (R Z7288 u75 75) u108 108) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4443 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R Z5325 u90 90),Z1079,Z1079⟩,⟨(R u107 (R (R Z2241 u75 75) u99 99) 107),(R Z6409 u28 28),(R u107 (R (R Z2241 u75 75) u99 99) 107),(R u107 (R (R Z2241 u75 75) u99 99) 107)⟩,⟨Z3337,(R (R Z7645 u28 28) u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z304 7),(R Z4758 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1312 u28 28),(R Z5431 u96 96),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6858,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3591⟩,⟨⟨Z514,(R Z5071 u84 84),Z514,Z514⟩,⟨Z1741,(R Z5545 u93 93),Z1741,Z1741⟩,⟨Z2682,(R (R Z7072 u16 16) u28 28),Z2682,Z2682⟩,Z3824⟩,⟨⟨(R u1 Z825 1),(R Z5172 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1977,(R Z5689 u117 117),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7357 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4524 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1116,(R (R Z5346 u90 90) u96 96),Z1116,Z1116⟩,⟨Z2297,Z6735,Z2297,Z2297⟩,⟨Z3388,(R (R Z7734 u28 28) u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z329 71),(R Z4797 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5452,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2507,Z6889,Z2507,Z2507⟩,Z3645⟩,⟨⟨Z589,(R Z5092 u84 84),Z589,Z589⟩,⟨Z1819,(R (R Z5587 u96 96) u102 102),Z1819,Z1819⟩,⟨(R u62 Z2780 62),(R Z7131 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3873⟩,⟨⟨Z878,(R (R Z5204 u90 90) u117 117),Z878,Z878⟩,⟨(R u71 Z2023 71),(R Z5727 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7442 u16 16) u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4576 u117 117),Z141,Z141⟩,⟨(R u7 Z1146 7),(R (R (R Z5369 u90 90) u102 102) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2354 62),(R Z6772 u99 99),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3454,(R (R Z7780 u99 99) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z365 71),(R Z4826 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u63 Z1560 63),Z5486,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2584,(R Z6933 u16 16),Z2584,Z2584⟩,Z3710⟩,⟨⟨(R u14 Z657 14),(R (R (R Z5116 u84 84) u96 96) u102 102),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1836,(R Z5611 u96 96),Z1836,Z1836⟩,⟨(R u120 Z2914 120),(R Z7165 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4002⟩,⟨⟨Z941,Z5253,Z941,Z941⟩,⟨(R u57 Z2100 57),Z5772,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z7485 u16 16) u108 108),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,(R (R Z4370 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4416 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R Z5303 u117 117),Z1023,Z1023⟩,⟨Z2162,(R Z5853 u117 117),Z2162,Z2162⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7594 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4686,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5410 u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u63 Z2417 63),(R Z6829 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3550,(R Z7842 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u14 Z453 14),Z4884,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u65 Z1694 65),(R Z5525 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z7033 u108 108),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3776⟩,⟨⟨(R u71 Z751 71),(R (R Z5146 u84 84) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1925,(R (R Z5659 u102 102) u117 117),Z1925,Z1925⟩,⟨(R u121 Z2954 121),(R (R Z7297 u16 16) u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z4456 u96 96) u117 117),Z35,Z35⟩,⟨Z1089,(R (R Z5330 u90 90) u93 93),Z1089,Z1089⟩,⟨Z2256,(R Z6533 u28 28),Z2256,Z2256⟩,⟨Z3352,(R (R Z7671 u99 99) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4764 u84 84) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1363 u28 28),(R Z5436 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2482,(R (R Z6865 u99 99) u108 108),Z2482,Z2482⟩,Z3596⟩,⟨⟨(R Z519 u43 43),(R (R Z5076 u84 84) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1754,(R Z5559 u93 93),Z1754,Z1754⟩,⟨(R Z2692 u56 56),(R (R Z7078 u16 16) u108 108),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3835⟩,⟨⟨(R u65 Z845 65),(R Z5178 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1987 7),Z5696,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7366 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4264 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4539 u102 102) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1125,(R (R Z5352 u90 90) u102 102),Z1125,Z1125⟩,⟨(R Z2318 u61 61),Z6743,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3425,(R (R Z7739 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z333 71),Z4803,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5458 u102 102),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u57 Z2518 57),Z6893,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3661⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R (R Z5098 u84 84) u117 117),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1823,(R Z5592 u96 96),Z1823,Z1823⟩,⟨(R u62 Z2792 62),(R Z7136 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3877⟩,⟨⟨Z887,Z5215,Z887,Z887⟩,⟨(R Z2053 u56 56),(R Z5736 u102 102),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3092 u64 64),(R (R Z7447 u16 16) u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4319 u96 96)⟩⟩,⟨⟨⟨Z163,Z4628,Z163,Z163⟩,⟨(R u71 Z1161 71),(R Z5377 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 Z2362 62),(R (R Z6786 u16 16) u99 99),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3498,(R (R Z7792 u108 108) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z369 71),(R Z4836 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u63 Z1569 63),Z5492,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2605,(R (R Z6939 u16 16) u99 99),Z2605,Z2605⟩,Z3726⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R (R Z5121 u84 84) u96 96),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R (R (R Z1865 u99 99) u108 108) u116 116),(R Z5625 u96 96),(R (R (R Z1865 u99 99) u108 108) u116 116),(R (R (R Z1865 u99 99) u108 108) u116 116)⟩,⟨(R u120 (R Z2926 u116 116) 120),(R (R (R Z7192 u16 16) u28 28) u75 75),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,Z4022⟩,⟨⟨Z961,(R Z5262 u102 102),Z961,Z961⟩,⟨(R u121 Z2115 121),(R Z5779 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3200 126),Z7506,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4376 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4392 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,Z5271,Z969,Z969⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5819 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3205 126),(R Z7557 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z185,Z4644,Z185,Z185⟩,⟨(R u71 Z1171 71),(R Z5392 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2377 126),Z6797,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3506,(R Z7812 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z392 1),(R Z4845 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5509 u93 93) u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2612 u116 116),Z6950,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3737⟩,⟨⟨(R u7 Z716 7),(R Z5128 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1871,(R (R Z5634 u96 96) u117 117),Z1871,Z1871⟩,⟨(R u57 Z2933 57),(R (R Z7248 u28 28) u75 75),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4428 u96 96) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1049,(R (R Z5316 u90 90) u102 102),Z1049,Z1049⟩,⟨(R Z2186 u108 108),Z6030,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3321,(R Z7612 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u14 Z262 14),Z4704,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u57 Z1245 57),(R Z5421 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2434 107),(R Z6843 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3569⟩,⟨⟨Z470,(R Z5058 u84 84),Z470,Z470⟩,⟨Z1715,(R (R Z5534 u93 93) u102 102),Z1715,Z1715⟩,⟨Z2669,(R Z7058 u28 28),Z2669,Z2669⟩,Z3799⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5153 u84 84) u117 117),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1937,(R Z5668 u117 117),Z1937,Z1937⟩,⟨(R u121 Z2959 121),(R (R Z7305 u16 16) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4494,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1102 u30 30),(R (R (R Z5336 u90 90) u93 93) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2261,(R (R Z6648 u99 99) u116 116),Z2261,Z2261⟩,⟨Z3372,(R (R Z7695 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4786 u90 90) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1376,(R Z5443 u102 102),Z1376,Z1376⟩,⟨Z2500,(R Z6876 u116 116),Z2500,Z2500⟩,Z3618⟩,⟨⟨Z561,(R (R Z5082 u84 84) u90 90),Z561,Z561⟩,⟨(R Z1763 u102 102),(R (R Z5568 u93 93) u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2735,(R Z7114 u108 108),Z2735,Z2735⟩,Z3860⟩,⟨⟨(R u65 Z854 65),(R (R Z5188 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1996 7),(R Z5710 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),(R Z7394 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨Z88,Z4560,Z88,Z88⟩,⟨(R u7 Z1132 7),(R Z5358 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2339,(R (R Z6754 u28 28) u75 75),Z2339,Z2339⟩,⟨Z3434,(R (R Z7753 u28 28) u99 99),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4815 u93 93) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5466,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z6898,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3689⟩,⟨⟨Z625,(R (R Z5107 u84 84) u93 93),Z625,Z625⟩,⟨Z1828,(R (R Z5600 u96 96) u102 102),Z1828,Z1828⟩,⟨(R u63 Z2836 63),Z7147,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3882⟩,⟨⟨(R Z913 u84 84),(R (R Z5236 u96 96) u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u120 Z2073 120),(R Z5745 u102 102),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z3120 u108 108),(R (R Z7459 u16 16) u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4327 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4400 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z976,Z5290,Z976,Z976⟩,⟨Z2147,Z5830,Z2147,Z2147⟩,⟨(R u126 Z3209 126),Z7579,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4659 u117 117),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1182,(R Z5398 u90 90),Z1182,Z1182⟩,⟨Z2401,Z6807,Z2401,Z2401⟩,⟨Z3525,(R (R Z7823 u99 99) u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z422 65),Z4860,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5514 u93 93) u96 96),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2623,(R Z6978 u108 108),Z2623,Z2623⟩,Z3756⟩,⟨⟨(R u7 Z723 7),(R (R Z5134 u84 84) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1894,(R Z5641 u96 96),Z1894,Z1894⟩,⟨(R u57 Z2941 57),(R (R (R Z7274 u75 75) u99 99) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4140 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4432 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5321 u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R Z6309 u16 16) u28 28),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3326,Z7622,Z3326,Z3326⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4754 u84 84) u93 93),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5426 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2454,(R Z6852 u108 108),Z2454,Z2454⟩,Z3575⟩,⟨⟨(R Z490 u90 90),(R Z5066 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1734,(R (R Z5540 u93 93) u102 102),Z1734,Z1734⟩,⟨Z2676,(R Z7066 u116 116),Z2676,Z2676⟩,Z3805⟩,⟨⟨(R u1 Z814 1),(R Z5167 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1945,Z5682,Z1945,Z1945⟩,⟨(R u121 Z2963 121),(R Z7349 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4506,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1110,(R (R Z5342 u90 90) u96 96),Z1110,Z1110⟩,⟨(R Z2266 u43 43),(R Z6724 u99 99),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3382,(R (R Z7716 u99 99) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z326 71),(R Z4792 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1392 u75 75),Z5448,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2504,(R Z6886 u16 16),Z2504,Z2504⟩,Z3633⟩,⟨⟨Z583,(R (R Z5089 u84 84) u96 96),Z583,Z583⟩,⟨(R Z1790 u43 43),(R Z5575 u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2745 u61 61),(R Z7126 u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3864⟩,⟨⟨Z873,(R Z5200 u90 90),Z873,Z873⟩,⟨(R u71 Z2013 71),(R Z5715 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),(R (R Z7430 u16 16) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4572,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5365 u90 90) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2347,(R Z6764 u16 16),Z2347,Z2347⟩,⟨Z3445,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z362 71),(R Z4821 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1554,Z5471,Z1554,Z1554⟩,⟨Z2579,(R (R Z6915 u75 75) u116 116),Z2579,Z2579⟩,Z3706⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1833,(R (R Z5606 u96 96) u102 102),Z1833,Z1833⟩,⟨(R (R Z2877 u117 117) u127 127),Z7158,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z3895⟩,⟨⟨Z926,(R Z5247 u102 102),Z926,Z926⟩,⟨(R Z2078 u102 102),Z5766,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u62 Z3188 62),(R (R Z7475 u16 16) u108 108),(R u62 Z3188 62),(R u62 Z3188 62)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4408 u93 93) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z983,Z5298,Z983,Z983⟩,⟨Z2157,Z5841,Z2157,Z2157⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7591 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4675,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1207 u56 56),(R (R Z5404 u90 90) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u63 Z2409 63),(R Z6816 u116 116),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3545,(R (R Z7830 u99 99) u116 116),Z3545,Z3545⟩⟩,⟨⟨Z440,Z4866,Z440,Z440⟩,⟨(R u1 Z1668 1),(R (R Z5521 u93 93) u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2657,(R Z7005 u108 108),Z2657,Z2657⟩,Z3762⟩,⟨⟨(R u71 Z740 71),(R (R Z5142 u84 84) u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5656 u102 102),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7290 u75 75) u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4447 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,(R (R (R Z5327 u90 90) u93 93) u96 96),Z1082,Z1082⟩,⟨Z2253,(R Z6410 u28 28),Z2253,Z2253⟩,⟨Z3339,(R (R Z7650 u28 28) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z305 7),(R Z4761 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5432 u96 96) u102 102),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6859 u108 108),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3593⟩,⟨⟨(R Z515 u43 43),(R (R Z5073 u84 84) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1746,(R Z5546 u93 93),Z1746,Z1746⟩,⟨Z2686,(R Z7073 u16 16),Z2686,Z2686⟩,Z3825⟩,⟨⟨(R u1 Z827 1),(R Z5173 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1981 7),Z5691,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7360 u28 28) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4258 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4532 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1119,(R (R Z5347 u90 90) u96 96),Z1119,Z1119⟩,⟨Z2306,(R Z6738 u28 28),Z2306,Z2306⟩,⟨Z3413,(R Z7735 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z330 71),(R Z4799 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5454 u102 102),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2509 57),Z6890,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩,⟨⟨(R Z593 u75 75),(R Z5095 u84 84),(R Z593 u75 75),(R Z593 u75 75)⟩,⟨Z1820,(R Z5588 u96 96),Z1820,Z1820⟩,⟨(R u62 Z2781 62),(R Z7132 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3874⟩,⟨⟨Z879,(R Z5206 u90 90),Z879,Z879⟩,⟨Z2030,(R Z5730 u102 102),Z2030,Z2030⟩,⟨(R u121 Z3059 121),(R (R Z7444 u16 16) u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4313 u93 93)⟩⟩,⟨⟨⟨Z159,Z4582,Z159,Z159⟩,⟨(R u7 Z1148 7),(R (R Z5371 u90 90) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2356 62),Z6774,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3456,(R Z7785 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z366 71),(R Z4828 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u63 Z1562 63),Z5488,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2585,(R Z6934 u16 16),Z2585,Z2585⟩,Z3713⟩,⟨⟨(R u14 Z659 14),(R (R Z5117 u84 84) u96 96),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1837,(R Z5612 u96 96),Z1837,Z1837⟩,⟨(R u120 Z2920 120),(R (R Z7168 u108 108) u116 116),(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R Z4006 u102 102)⟩,⟨⟨Z942,(R Z5254 u117 117),Z942,Z942⟩,⟨(R u57 Z2102 57),Z5774,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3195 126),(R (R Z7488 u16 16) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4371 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4422 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1030,(R Z5308 u117 117),Z1030,Z1030⟩,⟨Z2171,Z5855,Z2171,Z2171⟩,⟨(R u126 Z3302 126),(R (R Z7595 u28 28) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4687,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R (R Z5413 u90 90) u117 117),Z1235,Z1235⟩,⟨(R Z2423 u43 43),Z6830,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3563,(R (R Z7844 u108 108) u116 116),Z3563,Z3563⟩⟩,⟨⟨Z456,Z4887,Z456,Z456⟩,⟨(R u65 Z1695 65),(R Z5526 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z7043 u28 28) u75 75),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3778⟩,⟨⟨Z791,(R Z5149 u84 84),Z791,Z791⟩,⟨Z1927,(R Z5661 u102 102),Z1927,Z1927⟩,⟨(R u121 Z2955 121),(R Z7298 u16 16),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4462 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1092,(R (R Z5332 u90 90) u93 93),Z1092,Z1092⟩,⟨Z2257,(R Z6536 u28 28),Z2257,Z2257⟩,⟨Z3353,(R Z7676 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z317 7),(R Z4766 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1364 u28 28),(R Z5437 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2484,(R Z6866 u99 99),Z2484,Z2484⟩,Z3613⟩,⟨⟨Z546,(R (R (R Z5077 u84 84) u90 90) u102 102),Z546,Z546⟩,⟨Z1758,(R Z5560 u93 93),Z1758,Z1758⟩,⟨Z2722,(R (R Z7080 u16 16) u116 116),Z2722,Z2722⟩,Z3837⟩,⟨⟨(R u65 Z847 65),(R (R Z5179 u84 84) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),(R Z5698 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7381 u99 99) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4540 u102 102) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1126,(R Z5353 u90 90),Z1126,Z1126⟩,⟨(R Z2319 u61 61),(R Z6744 u108 108),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3427,(R Z7740 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z334,Z4806,Z334,Z334⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5459 u102 102),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u121 Z2535 121),(R Z6894 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3663⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R Z5100 u84 84),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨Z1824,(R Z5593 u96 96),Z1824,Z1824⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7140,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3878⟩,⟨⟨Z897,Z5216,Z897,Z897⟩,⟨(R Z2055 u56 56),(R Z5738 u102 102),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7448 u16 16) u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4321⟩⟩,⟨⟨⟨Z164,Z4631,Z164,Z164⟩,⟨(R u71 Z1163 71),(R (R Z5378 u90 90) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R Z6789 u16 16) u108 108),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3500,(R (R Z7799 u99 99) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z370 71),Z4839,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5495 u117 117),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R Z2607 u116 116),(R Z6940 u16 16),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3729⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R (R Z5122 u84 84) u96 96),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5626 u96 96),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u120 (R Z2927 u116 116) 120),(R (R (R Z7198 u16 16) u75 75) u108 108),(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩,Z4026⟩,⟨⟨(R Z964 u84 84),(R Z5263 u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2117 121),Z5781,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3201 126),(R Z7512 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4377 u93 93) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4394 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z971,(R Z5273 u117 117),Z971,Z971⟩,⟨(R u121 Z2128 121),Z5821,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3206 126),(R Z7568 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z188 u84 84),Z4650,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1172 71),(R (R Z5393 u90 90) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2380 126),(R Z6799 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3517,(R (R Z7819 u99 99) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z398 1),Z4847,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5510 u93 93) u96 96) u102 102),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2613,Z6953,Z2613,Z2613⟩,Z3739⟩,⟨⟨(R u7 Z719 7),(R Z5131 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1874,(R Z5636 u96 96),Z1874,Z1874⟩,⟨(R u57 Z2937 57),(R (R (R Z7253 u28 28) u75 75) u108 108),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4429 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1072 u117 117),(R Z5317 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2187,Z6032,Z2187,Z2187⟩,⟨Z3322,(R (R Z7614 u99 99) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u14 Z267 14),(R Z4716 u117 117),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u57 Z1248 57),(R Z5423 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2438 107),(R (R Z6844 u28 28) u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3570⟩,⟨⟨Z481,(R (R Z5059 u84 84) u93 93),Z481,Z481⟩,⟨Z1723,(R (R Z5535 u93 93) u102 102),Z1723,Z1723⟩,⟨Z2670,Z7059,Z2670,Z2670⟩,Z3800⟩,⟨⟨(R Z809 u96 96),(R Z5155 u84 84),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1939,Z5670,Z1939,Z1939⟩,⟨(R u121 Z2960 121),(R Z7322 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4203 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4495,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R (R Z5338 u90 90) u93 93),Z1103,Z1103⟩,⟨Z2262,(R Z6684 u116 116),Z2262,Z2262⟩,⟨Z3373,(R Z7701 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z322 71),(R Z4787 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1388 u75 75),Z5444,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R Z2501 u108 108),(R (R Z6879 u108 108) u116 116),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3619⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z5083 u84 84) u90 90),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1787 u43 43),(R Z5570 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2740 u61 61),(R Z7116 u116 116),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3861⟩,⟨⟨(R u65 Z856 65),(R Z5193 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1997 7),(R Z5711 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7407 u16 16) u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4562,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5359 u90 90) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2342,(R Z6756 u75 75),Z2342,Z2342⟩,⟨Z3437,(R (R Z7757 u28 28) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z341 7),(R Z4816 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5467,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2560,(R Z6899 u116 116),Z2560,Z2560⟩,Z3690⟩,⟨⟨Z638,(R (R Z5108 u84 84) u93 93),Z638,Z638⟩,⟨Z1829,(R (R Z5601 u96 96) u102 102),Z1829,Z1829⟩,⟨(R Z2848 u56 56),(R Z7148 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3883⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5241 u96 96),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2074,(R (R Z5748 u102 102) u117 117),Z2074,Z2074⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7464 u16 16) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,(R Z4328 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4403 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z977,Z5292,Z977,Z977⟩,⟨Z2149,(R Z5833 u117 117),Z2149,Z2149⟩,⟨(R u126 Z3210 126),(R Z7588 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4660 u117 117),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1193,(R (R Z5399 u90 90) u117 117),Z1193,Z1193⟩,⟨Z2403,(R Z6808 u28 28),Z2403,Z2403⟩,⟨Z3528,(R (R Z7825 u99 99) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z430 65),Z4861,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5515 u93 93) u96 96),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2632,(R Z6992 u28 28),Z2632,Z2632⟩,Z3757⟩,⟨⟨(R u7 Z725 7),(R Z5136 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1897,(R Z5645 u96 96),Z1897,Z1897⟩,⟨(R u57 Z2945 57),(R (R (R Z7276 u75 75) u99 99) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4440 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R Z5322 u90 90),Z1076,Z1076⟩,⟨(R (R u107 (R (R Z2239 u75 75) u99 99) 107) u108 108),(R (R Z6312 u16 16) u28 28),(R (R u107 (R (R Z2239 u75 75) u99 99) 107) u108 108),(R (R u107 (R (R Z2239 u75 75) u99 99) 107) u108 108)⟩,⟨Z3327,(R Z7639 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4756 u84 84),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5427 u93 93) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2459,(R Z6854 u116 116),Z2459,Z2459⟩,Z3579⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5067 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1736,(R Z5543 u93 93),Z1736,Z1736⟩,⟨Z2680,(R Z7069 u16 16),Z2680,Z2680⟩,Z3806⟩,⟨⟨(R u1 Z817 1),(R (R Z5168 u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1949,Z5685,Z1949,Z1949⟩,⟨(R u121 Z2964 121),(R Z7353 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4508,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1113,(R (R Z5344 u90 90) u96 96),Z1113,Z1113⟩,⟨(R Z2267 u43 43),(R Z6727 u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3385,(R Z7721 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z327 71),(R Z4793 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1393 u75 75),Z5449,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R Z2505 u108 108),Z6887,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3642⟩,⟨⟨Z584,(R Z5090 u84 84),Z584,Z584⟩,⟨(R Z1791 u43 43),(R Z5579 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2772,(R Z7128 u28 28),Z2772,Z2772⟩,Z3866⟩,⟨⟨Z875,(R Z5201 u90 90),Z875,Z875⟩,⟨(R u71 Z2018 71),(R Z5725 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7434 u16 16) u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4574 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5366 u90 90) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2348,Z6765,Z2348,Z2348⟩,⟨Z3451,(R (R Z7765 u28 28) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4822 u93 93) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1556,Z5481,Z1556,Z1556⟩,⟨Z2581,Z6920,Z2581,Z2581⟩,Z3707⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5113 u84 84) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1834,(R Z5609 u96 96),Z1834,Z1834⟩,⟨(R u120 Z2908 120),(R Z7159 u108 108),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R Z3978 u84 84)⟩,⟨⟨Z938,Z5248,Z938,Z938⟩,⟨Z2083,Z5769,Z2083,Z2083⟩,⟨(R u62 Z3189 62),(R (R Z7481 u16 16) u116 116),(R u62 Z3189 62),(R u62 Z3189 62)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4413 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z986,(R Z5299 u117 117),Z986,Z986⟩,⟨Z2159,Z5845,Z2159,Z2159⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7592 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4679 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1212 120),(R Z5406 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u63 Z2411 63),(R Z6822 u99 99),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3546,(R (R Z7832 u99 99) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u14 Z446 14),(R Z4879 u117 117),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R u1 Z1672 1),(R Z5522 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R Z7020 u99 99) u116 116),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3763⟩,⟨⟨(R u71 Z745 71),(R (R Z5143 u84 84) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5657 u102 102),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u121 Z2949 121),(R Z7294 u16 16),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4448 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1083,(R (R Z5328 u90 90) u93 93),Z1083,Z1083⟩,⟨Z2254,(R Z6412 u28 28),Z2254,Z2254⟩,⟨Z3341,Z7655,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z306 7),(R Z4762 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1341,(R Z5433 u96 96),Z1341,Z1341⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6863 u99 99),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3594⟩,⟨⟨(R Z517 u43 43),(R (R (R Z5074 u84 84) u90 90) u93 93),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1752,(R (R Z5547 u93 93) u117 117),Z1752,Z1752⟩,⟨(R Z2689 u56 56),(R (R Z7075 u16 16) u99 99),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3830⟩,⟨⟨(R u65 Z840 65),(R (R Z5174 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1984 7),Z5693,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7364,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4535 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1123,(R (R (R Z5348 u90 90) u96 96) u117 117),Z1123,Z1123⟩,⟨Z2310,Z6739,Z2310,Z2310⟩,⟨Z3422,(R Z7736 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z331 71),(R Z4800 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5456 u102 102),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u57 Z2512 57),(R Z6891 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3649⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R Z5096 u84 84),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨Z1821,(R Z5590 u96 96),Z1821,Z1821⟩,⟨(R u62 Z2789 62),(R (R Z7133 u28 28) u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3875⟩,⟨⟨Z882,Z5210,Z882,Z882⟩,⟨Z2041,(R Z5732 u102 102),Z2041,Z2041⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7445 u16 16) u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4314 u93 93)⟩⟩,⟨⟨⟨Z161,Z4584,Z161,Z161⟩,⟨(R u7 Z1149 7),(R Z5374 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6775 u108 108),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3458,(R Z7787 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z367 71),(R Z4830 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u63 Z1563 63),Z5489,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2586,(R (R Z6936 u16 16) u28 28),Z2586,Z2586⟩,Z3715⟩,⟨⟨(R u14 Z661 14),(R (R Z5119 u84 84) u96 96),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1838,(R (R Z5613 u96 96) u117 117),Z1838,Z1838⟩,⟨(R u120 Z2924 120),(R (R Z7184 u75 75) u108 108),(R u120 Z2924 120),(R u120 Z2924 120)⟩,Z4010⟩,⟨⟨Z943,(R Z5258 u102 102),Z943,Z943⟩,⟨(R Z2105 u43 43),(R Z5775 u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 Z3197 126),(R Z7491 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4372 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4423 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,(R (R Z5313 u90 90) u93 93),Z1032,Z1032⟩,⟨Z2180,(R Z5858 u117 117),Z2180,Z2180⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7596 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4688,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1239 57),(R (R Z5418 u93 93) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2428 107),(R Z6832 u99 99),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3564,(R Z7848 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u14 Z457 14),Z4892,(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R u65 Z1704 65),(R (R Z5528 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z7044 u75 75),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3780⟩,⟨⟨Z802,(R Z5150 u84 84),Z802,Z802⟩,⟨Z1928,Z5665,Z1928,Z1928⟩,⟨(R u121 Z2956 121),(R (R Z7300 u16 16) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4464 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,(R (R Z5333 u90 90) u93 93),Z1095,Z1095⟩,⟨Z2258,(R Z6576 u99 99),Z2258,Z2258⟩,⟨Z3355,(R Z7678 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z318 71),(R Z4768 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1365 u28 28),(R Z5438 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2488,(R (R Z6867 u99 99) u116 116),Z2488,Z2488⟩,Z3614⟩,⟨⟨Z548,(R (R Z5078 u84 84) u90 90),Z548,Z548⟩,⟨(R Z1760 u102 102),(R Z5564 u93 93),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2723,(R Z7081 u16 16),Z2723,Z2723⟩,Z3854⟩,⟨⟨(R u65 Z849 65),(R Z5181 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),Z5700,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,(R Z7384 u108 108),Z3018,Z3018⟩,(R (R Z4272 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4546 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,(R Z5355 u90 90),Z1127,Z1127⟩,⟨(R Z2320 u61 61),Z6745,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3428,(R (R (R Z7750 u28 28) u99 99) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z335 7),(R Z4809 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1461,(R (R Z5460 u102 102) u117 117),Z1461,Z1461⟩,⟨(R u121 Z2541 121),Z6895,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3672⟩,⟨⟨Z599,(R (R (R Z5102 u84 84) u93 93) u96 96),Z599,Z599⟩,⟨Z1825,(R (R Z5594 u96 96) u117 117),Z1825,Z1825⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7141 u108 108),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3879⟩,⟨⟨Z909,(R (R Z5224 u93 93) u102 102),Z909,Z909⟩,⟨Z2061,(R (R Z5739 u102 102) u117 117),Z2061,Z2061⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R (R Z7449 u16 16) u28 28) u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4322⟩⟩,⟨⟨⟨Z165,Z4632,Z165,Z165⟩,⟨(R u71 Z1165 71),(R Z5380 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2365 62),(R (R Z6791 u16 16) u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3501,(R Z7800 u99 99),Z3501,Z3501⟩⟩,⟨⟨Z386,Z4842,Z386,Z386⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z5497,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R Z2608 u116 116),(R (R Z6942 u16 16) u108 108),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3732⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R (R Z5123 u84 84) u96 96) u117 117),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),(R Z5630 u96 96),(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨(R u120 Z2928 120),(R (R (R Z7200 u16 16) u75 75) u116 116),(R u120 Z2928 120),(R u120 Z2928 120)⟩,Z4030⟩,⟨⟨(R Z966 u84 84),(R (R Z5264 u102 102) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2119 121),(R Z5784 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3202 126),Z7516,(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R Z4380 u93 93) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25452 ok25452)
