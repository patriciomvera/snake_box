import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s34723 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080980468130512980) (lf 936859780147445834) (lf 57349)) (node (lf 12416508041) (lf 112162400469046) (lf 12416508041) (lf 12416508041)) (node (lf 13758980237) (lf 128658296356966) (lf 13758980237) (lf 13758980237)) (node (lf 17114800375) (lf 8781559987581718446100) (lf 17114800375) (lf 17114800375))) (node (node (lf 139275) (lf 6863008536317934354460) (lf 139275) (lf 139275)) (node (lf 11216124835161333678096) (lf 119859250413626) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 118761551708308) (lf 7305604282303086018568) (lf 118761551708308) (lf 118761551708308)) (node (lf 3195157) (lf 7305658335394219212826) (lf 3195157) (lf 3195157))) (node (node (lf 99516339626131) (lf 9371765739143089799212) (lf 99516339626131) (lf 99516339626131)) (node (lf 34088820293658) (lf 116561655005256) (lf 34088820293658) (lf 34088820293658)) (node (lf 15504007363) (lf 5534689831825006821388) (lf 15504007363) (lf 15504007363)) (node (lf 3187075) (lf 7305676356389798494246) (lf 3187075) (lf 3187075))) (node (node (lf 2214846487) (lf 112162266251316) (lf 2214846487) (lf 2214846487)) (node (lf 56630151012419) (lf 131955623329876) (lf 56630151012419) (lf 56630151012419)) (node (lf 69826572574823) (lf 7453376395475658784780) (lf 69826572574823) (lf 69826572574823)) (node (lf 12214255627) (lf 7969885249331675054128) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 1335435) (lf 1053962168901124186) (lf 1335435) (lf 1335435)) (node (lf 102816082665643) (lf 119858981978166) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966989007) (lf 9371999957110039068772) (lf 14966989007) (lf 14966989007)) (node (lf 16711884985) (lf 720658410730946582) (lf 16711884985) (lf 16711884985))) (node (node (lf 1695883) (lf 10469507100) (lf 1695883) (lf 1695883)) (node (lf 12148170899) (lf 9371981919621785370682) (lf 12148170899) (lf 12148170899)) (node (lf 8120901705) (lf 7010510420318724866056) (lf 8120901705) (lf 8120901705)) (node (lf 3326247) (lf 8191210137324945391642) (lf 3326247) (lf 3326247))) (node (node (lf 10134634630) (lf 9150539918246993887276) (lf 10134634630) (lf 10134634630)) (node (lf 69823350956063) (lf 125357748158536) (lf 69823350956063) (lf 69823350956063)) (node (lf 65427989127207) (lf 5903633720499123699724) (lf 65427989127207) (lf 65427989127207)) (node (lf 1026906486276390940) (lf 7453340380972290916390) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 10805805200) (lf 119858847760436) (lf 10805805200) (lf 10805805200)) (node (lf 57729796874311) (lf 9372062998708729348180) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407411994799) (lf 7010438369321756573716) (lf 131407411994799) (lf 131407411994799)) (node (lf 1026922978950807610) (lf 909835988728627270) (lf 1026922978950807610) (lf 1026922978950807610)))) (node (node (node (lf 1630343) (lf 16644137080) (lf 1630343) (lf 1630343)) (node (lf 26391299309580) (lf 9371972910223507357750) (lf 26391299309580) (lf 26391299309580)) (node (lf 114912858317001) (lf 7010393326728413020168) (lf 114912858317001) (lf 114912858317001)) (node (lf 140204310388959) (lf 936849887629803542) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 9731940489) (lf 1053928081825906716) (lf 9731940489) (lf 9731940489)) (node (lf 34638307680295) (lf 119852807929920) (lf 34638307680295) (lf 34638307680295)) (node (lf 423388398255423514) (lf 891813890416492552) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3162439) (lf 7969786161343779700768) (lf 3162439) (lf 3162439))) (node (node (lf 85231410240267290920763402) (lf 9150620983040286703660) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362584096) (lf 9371999941716876279880) (lf 4362584096) (lf 4362584096)) (node (lf 62129454243941) (lf 8781343810401557757964) (lf 62129454243941) (lf 62129454243941)) (node (lf 1080958477897957420) (lf 7010555475006696325162) (lf 1080958477897957420) (lf 1080958477897957420))) (node (node (lf 15235080355) (lf 9371981916323250487348) (lf 15235080355) (lf 15235080355)) (node (lf 14564335817) (lf 1117019159478976598) (lf 14564335817) (lf 14564335817)) (node (lf 62129789599792) (lf 7010483405318030360596) (lf 62129789599792) (lf 62129789599792)) (node (lf 125353386082368) (lf 118759604682840) (lf 125353386082368) (lf 125353386082368)))) (node (node (node (lf 24740957921293) (lf 1144042956669141003) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702699) (lf 8043681238323460374586) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 5903633718300100444168) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 909809595080851478) (lf 3211529) (lf 3211529))) (node (node (lf 10403094675) (lf 9371981903129110954012) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 17046683712) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967062734) (lf 7969885227341442498568) (lf 14967062734) (lf 14967062734)) (node (lf 3342673) (lf 8781505950983259668512) (lf 3342673) (lf 3342673))) (node (node (lf 15944730714125) (lf 900818886352961588) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295867587) (lf 8486529206778466173004) (lf 14295867587) (lf 14295867587)) (node (lf 60480320978986) (lf 7453250294686092181516) (lf 60480320978986) (lf 60480320978986)) (node (lf 1026919677798285323) (lf 7674755355251759988778) (lf 1026919677798285323) (lf 1026919677798285323))) (node (node (lf 10847144912192639614982) (lf 954863182198341686) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129207314784459) (lf 9150612001129799385178) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023603) (lf 936849887495585812) (lf 2023603) (lf 2023603)) (node (lf 1053952273028038728) (lf 972881980096708670) (lf 1053952273028038728) (lf 1053952273028038728))))) (node (node (node (node (lf 548869) (lf 1138774) (lf 8781623070961850581072) (lf 548869)) (node (lf 12416589961) (lf 8412670160794827784246) (lf 12416589961) (lf 12416589961)) (node (lf 5436465227) (lf 131957099724906) (lf 5436465227) (lf 5436465227)) (node (lf 17114783927) (lf 1071938082557460500) (lf 17114783927) (lf 17114783927))) (node (node (lf 253963) (lf 100066027552796) (lf 253963) (lf 253963)) (node (lf 11879686289) (lf 125356808634426) (lf 11879686289) (lf 11879686289)) (node (lf 52232641372183) (lf 6125039683181291503624) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162395) (lf 8781415875692177211418) (lf 3162395) (lf 3162395))) (node (node (lf 98966516703378) (lf 9371783753541599313964) (lf 98966516703378) (lf 98966516703378)) (node (lf 105015911276699) (lf 9371900862525073948744) (lf 105015911276699) (lf 105015911276699)) (node (lf 8634112179769926238370) (lf 6272559594774731063308) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 810733703893778460) (lf 7305703377987562766374) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 4228112411) (lf 8634031088580233429044) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 8855464092651374805076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110621361578709332567638062) (lf 7674755338759085572108) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 1080963975456096310) (lf 8191291214212866113584) (lf 1080963975456096310) (lf 1080963975456096310)))) (node (node (node (lf 1597603) (lf 15301959780) (lf 1597603) (lf 1597603)) (node (lf 129205167038635) (lf 9150566945342316298294) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714443) (lf 8855491124144743727206) (lf 16040714443) (lf 16040714443)) (node (lf 69826438225983) (lf 7453232285785140805654) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 927837190414745734) (lf 109961632350236) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12550824099) (lf 109956934729792) (lf 12550824099) (lf 12550824099)) (node (lf 16644776148) (lf 7969741112153366380552) (lf 16644776148) (lf 16644776148)) (node (lf 3260715) (lf 7674755346455666966554) (lf 3260715) (lf 3260715))) (node (node (lf 5972877333) (lf 119858310889516) (lf 5972877333) (lf 5972877333)) (node (lf 96114251527134608588390430) (lf 136352864600136) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 131407143526567) (lf 8191029985643268849676) (lf 131407143526567) (lf 131407143526567)) (node (lf 1116978478823964700) (lf 7674737338654227218470) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 1319056) (lf 9150566944242804670516) (lf 1319056) (lf 1319056)) (node (lf 57729259986953) (lf 1080983764853276758) (lf 57729259986953) (lf 57729259986953)) (node (lf 9372026984762366017742) (lf 675621314945531924) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 1080966174479351866) (lf 108864000032838) (lf 1080966174479351866) (lf 1080966174479351866)))) (node (node (node (lf 13490069641) (lf 1035953267681312868) (lf 13490069641) (lf 13490069641)) (node (lf 11879686285) (lf 9150639002936354357302) (lf 11879686285) (lf 11879686285)) (node (lf 114912724066449) (lf 5534689829625983565832) (lf 114912724066449) (lf 114912724066449)) (node (lf 2089209) (lf 1071957876451164182) (lf 2089209) (lf 2089209))) (node (node (lf 10805715081) (lf 8486484144393913319452) (lf 10805715081) (lf 10805715081)) (node (lf 531458844581576742) (lf 136347495612480) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 122060489244874) (lf 999900281473581064) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293511) (lf 891813892027105312) (lf 3293511) (lf 3293511))) (node (node (lf 102814874558611) (lf 7822239241346715402292) (lf 102814874558611) (lf 102814874558611)) (node (lf 1630403) (lf 116561923440716) (lf 1630403) (lf 1630403)) (node (lf 62129454243913) (lf 7305631306099873546252) (lf 62129454243913) (lf 62129454243913)) (node (lf 819754091852234759) (lf 891813892698193962) (lf 819754091852234759) (lf 819754091852234759))) (node (node (lf 1482915) (lf 9372026952319524274228) (lf 1482915) (lf 1482915)) (node (lf 972891882211819656) (lf 1117024657037197398) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 132507191877809) (lf 8191075026037589147668) (lf 132507191877809) (lf 132507191877809)) (node (lf 131950724382784) (lf 130854232637544) (lf 131950724382784) (lf 131950724382784)))) (node (node (node (lf 80999653353768227677749252) (lf 1144050654123114616) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 112162668904506) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 7010438362724686807048) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 972859989864153110) (lf 3178765) (lf 3178765))) (node (node (lf 12013723795) (lf 9372026939125384740892) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1117018059967332416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 139652943790286) (lf 7674755336560062316552) (lf 139652943790286) (lf 139652943790286)) (node (lf 3318163) (lf 891800694129475616) (lf 3318163) (lf 3318163))) (node (node (lf 15944663597068) (lf 1035926877187342388) (lf 15944663597068) (lf 15944663597068)) (node (lf 15369609417) (lf 9150621000632472748108) (lf 15369609417) (lf 15369609417)) (node (lf 131407411962059) (lf 7010555458514021908492) (lf 131407411962059) (lf 131407411962059)) (node (lf 1080962874132037643) (lf 8781559999676346351658) (lf 1080962874132037643) (lf 1080962874132037643))) (node (node (lf 12282290339) (lf 1026920777310011446) (lf 12282290339) (lf 12282290339)) (node (lf 8043708269824413548682) (lf 9371981937213971415130) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135255098540210) (lf 1071957876316946452) (lf 135255098540210) (lf 135255098540210)) (node (lf 981896878281670732) (lf 7969903275824812474438) (lf 981896878281670732) (lf 981896878281670732))))) (node (node (node (node (lf 286739) (lf 131950724382806) (lf 286739) (lf 286739)) (node (lf 32438613270563) (lf 9150539923744552026166) (lf 32438613270563) (lf 32438613270563)) (node (lf 5302214727) (lf 139654083887216) (lf 5302214727) (lf 5302214727)) (node (lf 66528440295513) (lf 8191048005539336503318) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 647199) (lf 8855256896282189807644) (lf 647199) (lf 647199)) (node (lf 1080961229026328720) (lf 136351925076026) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426882133) (lf 7453205256490795139080) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293467) (lf 8781442897289941483546) (lf 3293467) (lf 3293467))) (node (node (lf 116560313417877) (lf 900814489246040108) (lf 116560313417877) (lf 116560313417877)) (node (lf 104466155454618) (lf 1053952271081717832) (lf 104466155454618) (lf 104466155454618)) (node (lf 827490) (lf 7305577262904345001996) (lf 827490) (lf 827490)) (node (lf 85771235622940) (lf 891813892429758502) (lf 85771235622940) (lf 85771235622940))) (node (node (lf 6375858207) (lf 981883680853770292) (lf 6375858207) (lf 6375858207)) (node (lf 127007486173379) (lf 8855473099850629562452) (lf 127007486173379) (lf 127007486173379)) (node (lf 140203907735787) (lf 8191327223218675843084) (lf 140203907735787) (lf 140203907735787)) (node (lf 900822189115768890) (lf 999895881279586352) (lf 900822189115768890) (lf 900822189115768890)))) (node (node (node (lf 1105927) (lf 15704580202) (lf 1105927) (lf 1105927)) (node (lf 6862972516324592599178) (lf 128655075131446) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 9372063008604333998182) (lf 1712209) (lf 1712209)) (node (lf 69826371108926) (lf 7453250300183650320406) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 3288473613) (lf 116558702215196) (lf 3288473613) (lf 3288473613)) (node (lf 434226) (lf 1144024264971190336) (lf 434226) (lf 434226)) (node (lf 1794139) (lf 7010528434717234380808) (lf 1794139) (lf 1794139)) (node (lf 3244337) (lf 828753601639006240) (lf 3244337) (lf 3244337))) (node (node (lf 2214764553) (lf 125355869110316) (lf 2214764553) (lf 2214764553)) (node (lf 140200551833775) (lf 9150611991234194735176) (lf 140200551833775) (lf 140200551833775)) (node (lf 131407143297191) (lf 6125012663782550487052) (lf 131407143297191) (lf 131407143297191)) (node (lf 94567328645164) (lf 7674755353052736733222) (lf 94567328645164) (lf 94567328645164))) (node (node (lf 6644097059) (lf 131953475846196) (lf 6644097059) (lf 6644097059)) (node (lf 57730333745161) (lf 15435874390) (lf 57730333745161) (lf 57730333745161)) (node (lf 9372026984762097385646) (lf 828747003763834900) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 109960223064128) (lf 999910180299456586) (lf 109960223064128) (lf 109960223064128)))) (node (node (node (lf 221195) (lf 1144039659006836836) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 900822184887844922) (lf 3288719399) (lf 3288719399)) (node (lf 941365585509941392) (lf 828743704423596040) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3187075) (lf 8191210135125922136086) (lf 3187075) (lf 3187075))) (node (node (lf 14027071633) (lf 126454307012636) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957927) (lf 1035947767908483136) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 7453340364479616499720) (lf 1826911) (lf 1826911)) (node (lf 3244363) (lf 999900283084193824) (lf 3244363) (lf 3244363))) (node (node (lf 837755303000948874) (lf 8412535051706494795828) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 13624729795) (lf 119860458373196) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738633) (lf 828753600296828940) (lf 66527500738633) (lf 66527500738633)) (node (lf 900818890849321012) (lf 101166479114282) (lf 900818890849321012) (lf 900818890849321012))) (node (node (lf 1482925) (lf 837769592020877366) (lf 1482925) (lf 1482925)) (node (lf 99739700883462732043010058) (lf 126458467762266) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 747678908983590932) (lf 974931) (lf 974931)) (node (lf 109960223178824) (lf 8191246185913173721150) (lf 109960223178824) (lf 109960223178824)))) (node (node (node (lf 95118293082253) (lf 6715425576528734748700) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 8855392020763685584954) (lf 16040452263) (lf 16040452263)) (node (lf 48384216547348) (lf 7969669054559328321544) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293453) (lf 6272613645666841002010) (lf 3293453) (lf 3293453))) (node (node (lf 7748434236364146507923) (lf 810742496698466348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297269) (lf 1144040757645852736) (lf 136901614297269) (lf 136901614297269)) (node (lf 7181492323) (lf 8781559980984648679432) (lf 7181492323) (lf 7181492323)) (node (lf 3228009) (lf 909815092638990368) (lf 3228009) (lf 3228009))) (node (node (lf 86322065875085) (lf 7822320306140008218676) (lf 86322065875085) (lf 86322065875085)) (node (lf 125358017413314) (lf 1035944469373567060) (lf 125358017413314) (lf 125358017413314)) (node (lf 130857656139978) (lf 909828289194442764) (lf 130857656139978) (lf 130857656139978)) (node (lf 1144013270727770164) (lf 855785096081817648) (lf 1144013270727770164) (lf 1144013270727770164))) (node (node (lf 15503646887) (lf 7822320307239519846454) (lf 15503646887) (lf 15503646887)) (node (lf 8634058124478159274122) (lf 9150666044325327929434) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147479) (lf 7674737328758622568468) (lf 8121147479) (lf 8121147479)) (node (lf 1053954472319729740) (lf 8191291226307494019142) (lf 1053954472319729740) (lf 1053954472319729740))))) (node (node (node (node (lf 1204359) (lf 14630838362) (lf 1204359) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 1035927976699150390) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 9150621013826612281444) (lf 7449731143) (lf 7449731143)) (node (lf 8121024600) (lf 7305631311597431685142) (lf 8121024600) (lf 8121024600))) (node (node (lf 1187975) (lf 102265050841116) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 9150611983537613340730) (lf 3959873587) (lf 3959873587)) (node (lf 8120901719) (lf 720650714149552136) (lf 8120901719) (lf 8120901719)) (node (lf 3211559) (lf 972878684917268506) (lf 3211559) (lf 3211559))) (node (node (lf 5838725143) (lf 112161729380396) (lf 5838725143) (lf 5838725143)) (node (lf 1564735) (lf 119860189937736) (lf 1564735) (lf 1564735)) (node (lf 57731273482311) (lf 8191020978444014092300) (lf 57731273482311) (lf 57731273482311)) (node (lf 981870490002604060) (lf 999900283486847014) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 4362346525) (lf 1053941275965440052) (lf 4362346525) (lf 4362346525)) (node (lf 1035941177416278150) (lf 9150639019429028773972) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132507192058063) (lf 5903633724897170210836) (lf 132507192058063) (lf 132507192058063)) (node (lf 102263910219834) (lf 972881985465417790) (lf 102263910219834) (lf 102263910219834)))) (node (node (node (lf 581639) (lf 16107266160) (lf 581639) (lf 581639)) (node (lf 8633913991695749628042) (lf 8486529194683838267446) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843418185) (lf 5460866824533992112136) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114783935) (lf 7674638250666331865110) (lf 17114783935) (lf 17114783935))) (node (node (lf 5435957257) (lf 9150539909450900865052) (lf 5435957257) (lf 5435957257)) (node (lf 12148170901) (lf 14227767360) (lf 12148170901) (lf 12148170901)) (node (lf 51683154083914) (lf 7010555456314998652936) (lf 51683154083914) (lf 51683154083914)) (node (lf 3244351) (lf 828759099197227040) (lf 3244351) (lf 3244351))) (node (node (lf 48380659286036) (lf 8486529189186280128556) (lf 48380659286036) (lf 48380659286036)) (node (lf 139650796011694) (lf 9150620998433449492552) (lf 139650796011694) (lf 139650796011694)) (node (lf 1071983720075411622) (lf 7305604284502109274124) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 11543085067) (lf 8191327237512327004198) (lf 11543085067) (lf 11543085067))) (node (node (lf 1466531) (lf 8855464075059188760628) (lf 1466531) (lf 1466531)) (node (lf 13490512009) (lf 17046683734) (lf 13490512009) (lf 13490512009)) (node (lf 62129856913457) (lf 7969687075554907602964) (lf 62129856913457) (lf 62129856913457)) (node (lf 119856096297024) (lf 999913478834339920) (lf 119856096297024) (lf 119856096297024)))) (node (node (node (lf 1269899) (lf 1117019160754192486) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 1026922976333267002) (lf 4228243499) (lf 4228243499)) (node (lf 1080978823225868432) (lf 7969660047360073564168) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3260675) (lf 891795196571336726) (lf 3260675) (lf 3260675))) (node (node (lf 1812111379) (lf 139648446742556) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 15435874368) (lf 135802102669479) (lf 135802102669479)) (node (lf 12913148743045081579550) (lf 855758702970912776) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178833) (lf 7453340377673756033056) (lf 3178833) (lf 3178833))) (node (node (lf 981886983751221386) (lf 102266661453876) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15235375299) (lf 128656551526476) (lf 15235375299) (lf 15235375299)) (node (lf 13282196226605860044872) (lf 8781397853597086302220) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 12080021511) (lf 7969849217236121141290) (lf 12080021511) (lf 12080021511))) (node (node (lf 125356406571170) (lf 8486340043499488362550) (lf 125356406571170) (lf 125356406571170)) (node (lf 120410416455883) (lf 139652607492186) (lf 120410416455883) (lf 120410416455883)) (node (lf 679987) (lf 7453277320681902964756) (lf 679987) (lf 679987)) (node (lf 13422878792) (lf 7969903271426765963326) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 774704907479523466) (lf 8486313007608072929308) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 62126769446959) (lf 12482953274) (lf 62126769446959) (lf 62126769446959)) (node (lf 14564368595) (lf 5903651732698609958920) (lf 14564368595) (lf 14564368595)) (node (lf 3244303) (lf 7453205266386399789082) (lf 3244303) (lf 3244303))) (node (node (lf 5704491029) (lf 819749694476828716) (lf 5704491029) (lf 5704491029)) (node (lf 1531963) (lf 918844280918343752) (lf 1531963) (lf 1531963)) (node (lf 15772459235) (lf 8191327221019652587528) (lf 15772459235) (lf 15772459235)) (node (lf 3285391) (lf 8191327234213792120864) (lf 3285391) (lf 3285391))) (node (node (lf 87971467575436) (lf 8486403092794760036404) (lf 87971467575436) (lf 87971467575436)) (node (lf 43435608825923) (lf 8412697198885266473044) (lf 43435608825923) (lf 43435608825923)) (node (lf 1071985919098699946) (lf 7305766414088694906892) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 900819990092513334) (lf 7305766433879904206896) (lf 900819990092513334) (lf 900819990092513334))) (node (node (lf 1515687) (lf 8486403093894271664182) (lf 1515687) (lf 1515687)) (node (lf 5167988748) (lf 128658162139236) (lf 5167988748) (lf 5167988748)) (node (lf 8523800631) (lf 7674755343157132083220) (lf 8523800631) (lf 8523800631)) (node (lf 14228185172) (lf 972886378143219782) (lf 14228185172) (lf 14228185172)))))) (node (node (node (node (node (lf 90117) (lf 119856096297046) (lf 972888577166475338) (lf 90117)) (node (lf 1515697) (lf 9150503894947532996662) (lf 1515697) (lf 1515697)) (node (lf 14027432077) (lf 131956831289446) (lf 14027432077) (lf 14027432077)) (node (lf 16712130791) (lf 936830093333495828) (lf 16712130791) (lf 16712130791))) (node (node (lf 253969) (lf 819740898383806492) (lf 253969) (lf 253969)) (node (lf 11879702701) (lf 8412697184591615311930) (lf 11879702701) (lf 11879702701)) (node (lf 52232775721031) (lf 7453178234893030866952) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227927) (lf 7453232287984164061210) (lf 3227927) (lf 3227927))) (node (node (lf 117108525670547) (lf 837764092986343468) (lf 117108525670547) (lf 117108525670547)) (node (lf 34088820228122) (lf 8634031099575349706824) (lf 34088820228122) (lf 34088820228122)) (node (lf 15504007331) (lf 5682263784414951669772) (lf 15504007331) (lf 15504007331)) (node (lf 3219847) (lf 7453250308979743342630) (lf 3219847) (lf 3219847))) (node (node (lf 4228128799) (lf 954862082821095476) (lf 4228128799) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 136353669906516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438324327) (lf 7969885229540465754124) (lf 69826438324327) (lf 69826438324327)) (node (lf 1026920779927552054) (lf 8781541988576371720240) (lf 1026920779927552054) (lf 1026920779927552054)))) (node (node (node (lf 1597579) (lf 1080983766665396314) (lf 1597579) (lf 1597579)) (node (lf 129204361732267) (lf 8412697182392592056374) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040730831) (lf 9150666049822886068324) (lf 16040730831) (lf 16040730831)) (node (lf 136905708208312) (lf 8781370837496880168982) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1433735) (lf 1116978477548437532) (lf 1433735) (lf 1433735)) (node (lf 12550856883) (lf 9150639005135377612858) (lf 12550856883) (lf 12550856883)) (node (lf 136903762026697) (lf 7305658325498614562824) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162411) (lf 8781505947684724785178) (lf 3162411) (lf 3162411))) (node (node (lf 12215050374) (lf 981879282807259180) (lf 12215050374) (lf 12215050374)) (node (lf 69823216705591) (lf 126457259802696) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273252903) (lf 6272568601973985820684) (lf 57731273252903) (lf 57731273252903)) (node (lf 1035913685262712860) (lf 855775195645329446) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 10805805200) (lf 8412697181293080428596) (lf 10805805200) (lf 10805805200)) (node (lf 44535120453641) (lf 14630469718) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773485263) (lf 7453160227091591118868) (lf 140203773485263) (lf 140203773485263)) (node (lf 1035930178205564986) (lf 936857586492899398) (lf 1035930178205564986) (lf 1035930178205564986)))) (node (node (node (lf 1122313) (lf 17046757502) (lf 1122313) (lf 1122313)) (node (lf 3020242956) (lf 8855473083357955145782) (lf 3020242956) (lf 3020242956)) (node (lf 132505178595533) (lf 7453115184498247565320) (lf 132505178595533) (lf 132505178595533)) (node (lf 140204310388927) (lf 972878684648833046) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10805715085) (lf 1080949679992782876) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 704576) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 909828288926007304) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211591) (lf 792721502327144480) (lf 3211591) (lf 3211591))) (node (node (lf 85232590831888008332066826) (lf 9150666019036560490540) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362469408) (lf 9150666034429723279432) (lf 4362469408) (lf 4362469408)) (node (lf 66527500755045) (lf 6272613637970259607564) (lf 66527500755045) (lf 66527500755045)) (node (lf 1116987274916986924) (lf 7453277332776530870314) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 12013887651) (lf 9150639001836842729524) (lf 12013887651) (lf 12013887651)) (node (lf 14027399305) (lf 1144040757645852758) (lf 14027399305) (lf 14027399305)) (node (lf 62129386946608) (lf 7305631310497920057364) (lf 62129386946608) (lf 62129386946608)) (node (lf 125353654517824) (lf 1071975470918910040) (lf 125353654517824) (lf 125353654517824)))) (node (node (node (lf 42333143965709) (lf 1144042957541720170) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702695) (lf 109963645616186) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 6124994647185017716744) (lf 14698586323) (lf 14698586323)) (node (lf 3227913) (lf 8781559988681230073878) (lf 3227913) (lf 3227913))) (node (node (lf 12013707411) (lf 9150638988642703196188) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1035953265466703936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17047478490) (lf 8191246156226359771144) (lf 17047478490) (lf 17047478490)) (node (lf 3211615) (lf 7453376406470775062560) (lf 3211615) (lf 3211615))) (node (node (lf 18143888187405) (lf 981883680853590068) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369609411) (lf 8855464088253328293964) (lf 15369609411) (lf 15369609411)) (node (lf 60480320782378) (lf 7969759128750899150860) (lf 60480320782378) (lf 60480320782378)) (node (lf 1026919680415924276) (lf 7969903260431649685546) (lf 1026919680415924276) (lf 1026919680415924276))) (node (node (lf 10847144912193109417990) (lf 100061330014262) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129206509461699) (lf 9371972930014716657754) (lf 129206509461699) (lf 129206509461699)) (node (lf 1859795) (lf 972878684514615316) (lf 1859795) (lf 1859795)) (node (lf 1117002667811340360) (lf 8781623061066245931070) (lf 1117002667811340360) (lf 1117002667811340360))))) (node (node (node (node (lf 548871) (lf 125353654517846) (lf 999913473465630800) (lf 548871)) (node (lf 101166882275464) (lf 8486457137089800208438) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436465223) (lf 136355146301546) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 5903651740395191353366) (lf 16577781943) (lf 16577781943))) (node (node (lf 385035) (lf 8412535038512355262492) (lf 385035) (lf 385035)) (node (lf 16174686381) (lf 126456320278586) (lf 16174686381) (lf 16174686381)) (node (lf 65426780905495) (lf 828750301493461000) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195163) (lf 7010555466210603302938) (lf 3195163) (lf 3195163))) (node (node (lf 116558702747794) (lf 981879282807078956) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015911211163) (lf 13422477384) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 6493920523659648335884) (lf 1876069) (lf 1876069)) (node (lf 810733704162213916) (lf 7453277330577507614758) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 6375596059) (lf 8855392017465150701620) (lf 6375596059) (lf 6375596059)) (node (lf 113812943986883) (lf 9150611997831264501844) (lf 113812943986883) (lf 113812943986883)) (node (lf 110621361578709332299202606) (lf 7969903243938975268876) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 1116992772475125814) (lf 8191327243009885143088) (lf 1116992772475125814) (lf 1116992772475125814)))) (node (node (node (lf 873787397950750854) (lf 15436144742) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 129204361715875) (lf 9371927874227233570870) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966972615) (lf 9150639029324633423974) (lf 14966972615) (lf 14966972615)) (node (lf 69826908110942) (lf 7969741119849947774998) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 1187857) (lf 9150485866255372320796) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 981894675969933376) (lf 12550824083) (lf 12550824083)) (node (lf 136354006204616) (lf 8191102041038283653128) (lf 136354006204616) (lf 136354006204616)) (node (lf 3309867) (lf 8781559990880253329434) (lf 3309867) (lf 3309867))) (node (node (lf 2214780937) (lf 8412697176895033917484) (lf 2214780937) (lf 2214780937)) (node (lf 96114251522628260181950494) (lf 139651399532616) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 127008828350631) (lf 675616916899020812) (lf 127008828350631) (lf 127008828350631)) (node (lf 810742494416699403) (lf 7969885243834116915238) (lf 810742494416699403) (lf 810742494416699403))) (node (node (lf 1335331) (lf 125356405981236) (lf 1335331) (lf 1335331)) (node (lf 57730333810761) (lf 1117012562409111638) (lf 57730333810761) (lf 57730333810761)) (node (lf 9372026984762366017710) (lf 5903651739295679725588) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 1116994971498381370) (lf 1071965575314260038) (lf 1116994971498381370) (lf 1116994971498381370)))) (node (node (node (lf 109960827576454) (lf 1035953267949748324) (lf 109960827576454) (lf 109960827576454)) (node (lf 96768634470540) (lf 9371999931821271629878) (lf 96768634470540) (lf 96768634470540)) (node (lf 132505178579089) (lf 5682263782215928414216) (lf 132505178579089) (lf 132505178579089)) (node (lf 2089201) (lf 7305766419586253045782) (lf 2089201) (lf 2089201))) (node (node (lf 11879456905) (lf 8634058096983858167836) (lf 11879456905) (lf 11879456905)) (node (lf 531458844581576726) (lf 139646433148992) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 122060489244826) (lf 101164197412872) (lf 122060489244826) (lf 122060489244826)) (node (lf 3342663) (lf 909828290536620064) (lf 3342663) (lf 3342663))) (node (node (lf 120407060603027) (lf 819754093999734836) (lf 120407060603027) (lf 120407060603027)) (node (lf 1663171) (lf 8634031101774372962380) (lf 1663171) (lf 1663171)) (node (lf 66527500755017) (lf 7453205258689818394636) (lf 66527500755017) (lf 66527500755017)) (node (lf 819754091852234763) (lf 909828291207708714) (lf 819754091852234763) (lf 819754091852234763))) (node (node (lf 1876131) (lf 9372062981116543303732) (lf 1876131) (lf 1876131)) (node (lf 1663051) (lf 1144046255204073558) (lf 1663051) (lf 1663051)) (node (lf 16174948529) (lf 720657311219318804) (lf 16174948529) (lf 16174948529)) (node (lf 136348770959424) (lf 7453376422963449479230) (lf 136348770959424) (lf 136348770959424)))) (node (node (node (lf 81000833945388945089052676) (lf 8043555121041219354652) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 8855355991966666555450) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 7305586267904576503816) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 8781650060673777647638) (lf 3195149) (lf 3195149))) (node (node (lf 14161207443) (lf 9372062967922403770396) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1144039658134208576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1859683) (lf 7969903241739952013320) (lf 1859683) (lf 1859683)) (node (lf 3342687) (lf 7674755349754201849888) (lf 3342687) (lf 3342687))) (node (node (lf 17594132365324) (lf 1053941275965259828) (lf 17594132365324) (lf 17594132365324)) (node (lf 15369674953) (lf 9150666036628746534988) (lf 15369674953) (lf 15369674953)) (node (lf 131407411962027) (lf 7453277316283856453644) (lf 131407411962027) (lf 131407411962027)) (node (lf 1080962875944468532) (lf 8781587021274110623786) (lf 1080962875944468532) (lf 1080962875944468532))) (node (node (lf 15503515811) (lf 1035927976698970166) (lf 15503515811) (lf 15503515811)) (node (lf 8634004080183119200394) (lf 8855491117547673960538) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023543) (lf 7453340371076686266388) (lf 2023543) (lf 2023543)) (node (lf 13691314252) (lf 909835983359918150) (lf 13691314252) (lf 13691314252))))) (node (node (node (node (lf 548899) (lf 136348770959446) (lf 548899) (lf 548899)) (node (lf 58827831877675) (lf 9371900852629469298742) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 139654620758136) (lf 6375989323) (lf 6375989323)) (node (lf 66528373178456) (lf 6125039690877872898070) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 647215) (lf 9150404801462079504412) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 139650460008506) (lf 1466419) (lf 1466419)) (node (lf 5973401685) (lf 7674566185375712411656) (lf 5973401685) (lf 5973401685)) (node (lf 3326235) (lf 891813891624452122) (lf 3326235) (lf 3326235))) (node (node (lf 1237015) (lf 8043681230626878980140) (lf 1237015) (lf 1237015)) (node (lf 104466155389082) (lf 1080973869248593992) (lf 104466155389082) (lf 104466155389082)) (node (lf 852069) (lf 7453151215494289850380) (lf 852069) (lf 852069)) (node (lf 918820095219302428) (lf 909828290939273254) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 1318945) (lf 12080300084) (lf 1318945) (lf 1318945)) (node (lf 927851487757353094) (lf 9150621005030519259220) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 132507192090831) (lf 972854492306014220) (lf 132507192090831) (lf 132507192090831)) (node (lf 918836587893719098) (lf 891817192172601406) (lf 918836587893719098) (lf 918836587893719098)))) (node (node (node (lf 73735) (lf 15704342539) (lf 73735) (lf 73735)) (node (lf 8633859947400709554314) (lf 131953610063926) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523156041) (lf 9150666053121420951658) (lf 44535523156041) (lf 44535523156041)) (node (lf 572022031244836926) (lf 828759098526138390) (lf 572022031244836926) (lf 572022031244836926))) (node (node (lf 5435957261) (lf 8486457122796149047324) (lf 5435957261) (lf 5435957261)) (node (lf 3557179412) (lf 13690830912) (lf 3557179412) (lf 3557179412)) (node (lf 52232909905947) (lf 7305676339897124077576) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260721) (lf 7453232291282698944544) (lf 3260721) (lf 3260721))) (node (node (lf 5972959253) (lf 128654404042796) (lf 5972959253) (lf 5972959253)) (node (lf 105015844192430) (lf 9371972920119112007752) (lf 105015844192430) (lf 105015844192430)) (node (lf 135805189808295) (lf 6272586616372495335436) (lf 135805189808295) (lf 135805189808295)) (node (lf 900814488306286603) (lf 8781559997477323096102) (lf 900814488306286603) (lf 900814488306286603))) (node (node (lf 3422904355) (lf 136351522422836) (lf 3422904355) (lf 3422904355)) (node (lf 468422745127460934) (lf 15704342614) (lf 468422745127460934) (lf 468422745127460934)) (node (lf 9372022478413690945710) (lf 7010456383720266088468) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 112159514787904) (lf 111063023288394) (lf 112159514787904) (lf 112159514787904)))) (node (node (node (lf 352267) (lf 1053968765970890854) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 954865381221597242) (lf 4228259887) (lf 4228259887)) (node (lf 8855378520966094717072) (lf 7305577260705321746440) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3195139) (lf 7453376400973216923670) (lf 3195139) (lf 3195139))) (node (node (lf 14027202705) (lf 128653330300956) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 1053962166686400576) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909938767) (lf 7674701293364533772296) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260747) (lf 101165808025632) (lf 3260747) (lf 3260747))) (node (node (lf 981870491076804746) (lf 9371765743541136310324) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14161600707) (lf 9150566957436944203852) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642313) (lf 7305658327697637818380) (lf 66528037642313) (lf 66528037642313)) (node (lf 918833289358835764) (lf 1071957877793341482) (lf 918833289358835764) (lf 918833289358835764))) (node (node (lf 1876141) (lf 8043618185729653817398) (lf 1876141) (lf 1876141)) (node (lf 99740291179273090748661770) (lf 128657491050586) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 828755799856988180) (lf 974899) (lf 974899)) (node (lf 109960491614280) (lf 891817186803892286) (lf 109960491614280) (lf 109960491614280)))) (node (node (node (lf 112710479126669) (lf 7379508363183486566428) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 9150539925943575281722) (lf 16040583343) (lf 16040583343)) (node (lf 48384216547348) (lf 8191029983444245594120) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326221) (lf 828750302701420570) (lf 3326221) (lf 3326221))) (node (node (lf 1220629) (lf 8043591158634331406380) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 1117021358502264896) (lf 16711622839) (lf 16711622839)) (node (lf 7181459523) (lf 7969930263337716285448) (lf 7181459523) (lf 7181459523)) (node (lf 3342697) (lf 8781559994178788212768) (lf 3342697) (lf 3342697))) (node (node (lf 88521223348365) (lf 900818887292551220) (lf 88521223348365) (lf 88521223348365)) (node (lf 125358554284226) (lf 1080980466318360660) (lf 125358554284226) (lf 125358554284226)) (node (lf 130857656139946) (lf 936849886958714892) (lf 130857656139946) (lf 130857656139946)) (node (lf 837769590141796363) (lf 891813893100847152) (lf 837769590141796363) (lf 837769590141796363))) (node (node (lf 127005875298467) (lf 900819986804178998) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 9372026973210245202010) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 7969885233938512265236) (lf 8121147447) (lf 8121147447)) (node (lf 1117004867103031372) (lf 936857581124190278) (lf 1117004867103031372) (lf 1117004867103031372))))) (node (node (node (node (lf 1335431) (lf 14630469643) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 1080963973643943990) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 9371981942711529554020) (lf 7449862223) (lf 7449862223)) (node (lf 16712130777) (lf 7453205264187376533526) (lf 16712130777) (lf 16712130777))) (node (node (lf 1433745) (lf 9150422815860589019164) (lf 1433745) (lf 1433745)) (node (lf 12282405043) (lf 9371972912422530613306) (lf 12282405043) (lf 12282405043)) (node (lf 66526426865737) (lf 6272640657369000624136) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227943) (lf 101165405372442) (lf 3227943) (lf 3227943))) (node (node (lf 5838921751) (lf 116559775957036) (lf 5838921751) (lf 5838921751)) (node (lf 35738356244535) (lf 8486484168583169130568) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029942616135) (lf 666609717644263436) (lf 61029942616135) (lf 61029942616135)) (node (lf 10470088732) (lf 101166210678822) (lf 10470088732) (lf 10470088732))) (node (node (lf 35736342732817) (lf 1080962874132316212) (lf 35736342732817) (lf 35736342732817)) (node (lf 1035941177349128326) (lf 9371999948313946046548) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192058031) (lf 6124994653782087483412) (lf 132507192058031) (lf 132507192058031)) (node (lf 981886982677020730) (lf 999903583229689918) (lf 981886982677020730) (lf 981886982677020730)))) (node (node (node (lf 1122439) (lf 16643981319) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 8634103147273783115830) (lf 1417261) (lf 1417261)) (node (lf 12396576851988690042896) (lf 5534653800828964536328) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114718431) (lf 855785094336987158) (lf 17114718431) (lf 17114718431))) (node (node (lf 3288604689) (lf 9371900838335818137628) (lf 3288604689) (lf 3288604689)) (node (lf 12416622741) (lf 1080980466318344256) (lf 12416622741) (lf 12416622741)) (node (lf 51683154083866) (lf 7453277314084833198088) (lf 51683154083866) (lf 51683154083866)) (node (lf 3277119) (lf 7010555469509138186272) (lf 3277119) (lf 3277119))) (node (node (lf 1269787) (lf 8855464070661142249516) (lf 1269787) (lf 1269787)) (node (lf 1144019321196298414) (lf 9371981927318366765128) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1108012517094375590) (lf 7453178237092054122508) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 11543863340) (lf 972868785957175334) (lf 11543863340) (lf 11543863340))) (node (node (lf 1859747) (lf 9371972909123995729972) (lf 1859747) (lf 1859747)) (node (lf 119311039013063) (lf 1080989262411497558) (lf 119311039013063) (lf 119311039013063)) (node (lf 62129856716849) (lf 6125039689778361270292) (lf 62129856716849) (lf 62129856716849)) (node (lf 1105984) (lf 114361558171728) (lf 1105984) (lf 1105984)))) (node (node (node (lf 1400971) (lf 1144040758518464614) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 1035930175722225722) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 8191020976244990836744) (lf 1728595) (lf 1728595)) (node (lf 3293443) (lf 7674755344256643710998) (lf 3293443) (lf 3293443))) (node (node (lf 1812127763) (lf 9150611967044938924060) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669463) (lf 15704342592) (lf 135802102669463) (lf 135802102669463)) (node (lf 12913288357382577569822) (lf 8781505937789120135176) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211601) (lf 7674701306558673305632) (lf 3211601) (lf 3211601))) (node (node (lf 1286173) (lf 8412553066105004310580) (lf 1286173) (lf 1286173)) (node (lf 13758963907) (lf 131955086458956) (lf 13758963907) (lf 13758963907)) (node (lf 1925227) (lf 828755799320117260) (lf 1925227) (lf 1925227)) (node (lf 12080701492) (lf 8781505956480817807402) (lf 12080701492) (lf 12080701492))) (node (node (lf 1368103) (lf 8633913996089433210934) (lf 1368103) (lf 1368103)) (node (lf 129206509478091) (lf 8486529214475047567450) (lf 129206509478091) (lf 129206509478091)) (node (lf 64877763379250) (lf 855785094202769428) (lf 64877763379250) (lf 64877763379250)) (node (lf 13422911560) (lf 8781560010671462629438) (lf 13422911560) (lf 13422911560)))) (node (node (node (lf 918820095555379338) (lf 8855247889082935050268) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 62126769446957) (lf 1080966172667199546) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530389) (lf 6125012661583527231496) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260687) (lf 7969714100451206758426) (lf 3260687) (lf 3260687))) (node (node (lf 5704687637) (lf 8043600165833586163756) (lf 5704687637) (lf 5704687637)) (node (lf 34638576050203) (lf 112163608428616) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 972852293282758664) (lf 15369789635) (lf 15369789635)) (node (lf 3309935) (lf 972865487422292000) (lf 3309935) (lf 3309935))) (node (node (lf 86321998758028) (lf 8855337974269622157364) (lf 86321998758028) (lf 86321998758028)) (node (lf 47834058006599) (lf 125358553464916) (lf 47834058006599) (lf 47834058006599)) (node (lf 1957999) (lf 7453340366678639755276) (lf 1957999) (lf 1957999)) (node (lf 954863185621057590) (lf 7453340386469849055280) (lf 954863185621057590) (lf 954863185621057590))) (node (node (lf 1368201) (lf 8855337975369133785142) (lf 1368201) (lf 1368201)) (node (lf 5369339916) (lf 131956697071716) (lf 5369339916) (lf 5369339916)) (node (lf 7986798679) (lf 7969903248337021779988) (lf 7986798679) (lf 7986798679)) (node (lf 14227767307) (lf 8781623065464292442182) (lf 14227767307) (lf 14227767307)))))) (node (node (node (node (node (lf 155653) (lf 1106006) (lf 8191327260602071187536) (lf 155653)) (node (lf 1450121) (lf 954863182332723254) (lf 1450121) (lf 1450121)) (node (lf 114362968260748) (lf 136354877866086) (lf 114362968260748) (lf 114362968260748)) (node (lf 16712130743) (lf 972858890352525332) (lf 16712130743) (lf 16712130743))) (node (node (lf 647185) (lf 7822239228152575868956) (lf 647185) (lf 647185)) (node (lf 132503030849709) (lf 8855419042361449857082) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232775720983) (lf 8191047997842755108872) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277079) (lf 8781397861293667696666) (lf 3277079) (lf 3277079))) (node (node (lf 117110136283283) (lf 102266124582956) (lf 117110136283283) (lf 117110136283283)) (node (lf 32438948806682) (lf 8855392028460266979400) (lf 32438948806682) (lf 32438948806682)) (node (lf 15772442819) (lf 5903624713299868942348) (lf 15772442819) (lf 15772442819)) (node (lf 136348770959367) (lf 8781415882289246978086) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 6375612447) (lf 116560312827956) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 139652204838996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110621361578709332567834670) (lf 8191246158425383026700) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 1035927978913873974) (lf 7969903263730184568880) (lf 1035927978913873974) (lf 1035927978913873974)))) (node (node (node (lf 1335443) (lf 1117012563684425818) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 8486484158687564480566) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 9372026978707803340900) (lf 13893198023) (lf 13893198023)) (node (lf 2089087) (lf 828753600967917590) (lf 2089087) (lf 2089087))) (node (node (lf 1695879) (lf 1144000075715313692) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 9150666026733141884986) (lf 12282388643) (lf 12282388643)) (node (lf 136354006204616) (lf 7453232278088559411208) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195179) (lf 891797395594592282) (lf 3195179) (lf 3195179))) (node (node (lf 2214780949) (lf 11543429164) (lf 2214780949) (lf 2214780949)) (node (lf 96111964126363120197550110) (lf 128656283091016) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029808136231) (lf 7010438364923710062604) (lf 61029808136231) (lf 61029808136231)) (node (lf 1053928084040663068) (lf 8781505954281794551846) (lf 1053928084040663068) (lf 1053928084040663068))) (node (node (lf 1319068) (lf 8486484157588052852788) (lf 1319068) (lf 1319068)) (node (lf 57730333745223) (lf 1026940568519524438) (lf 57730333745223) (lf 57730333745223)) (node (lf 140203773485231) (lf 7969669061156398088212) (lf 140203773485231) (lf 140203773485231)) (node (lf 1053944576715079738) (lf 972886383511928902) (lf 1053944576715079738) (lf 1053944576715079738)))) (node (node (node (lf 4899020805) (lf 17046683659) (lf 4899020805) (lf 4899020805)) (node (lf 3221594124) (lf 9150620988537844842550) (lf 3221594124) (lf 3221594124)) (node (lf 132505178595529) (lf 7969624018563054534664) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773386943) (lf 999900282413105174) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11879456909) (lf 1116978477548617756) (lf 11879456909) (lf 11879456909)) (node (lf 65425170161703) (lf 125351037157440) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610245001371) (lf 936849886690279432) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227975) (lf 8781442900588476366880) (lf 3227975) (lf 3227975))) (node (node (lf 85232590957989897477251082) (lf 9372062976718496792620) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 9372026963314640552008) (lf 1597507) (lf 1597507)) (node (lf 57731273498697) (lf 828750301761896460) (lf 57731273498697) (lf 57731273498697)) (node (lf 1144008871808172043) (lf 8781442906086034505770) (lf 1144008871808172043) (lf 1144008871808172043))) (node (node (lf 15235113123) (lf 9371999930721760002100) (lf 15235113123) (lf 15235113123)) (node (lf 14564270217) (lf 1117021358502264918) (lf 14564270217) (lf 14564270217)) (node (lf 16175194321) (lf 7453205263087864905748) (lf 16175194321) (lf 16175194321)) (node (lf 126453166161984) (lf 122058139566174) (lf 126453166161984) (lf 126453166161984)))) (node (node (node (lf 42333143932933) (lf 1117024658312331376) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819243183) (lf 9150485882748046737466) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 6272568599774962565128) (lf 14295916739) (lf 14295916739)) (node (lf 3293449) (lf 936831192845123606) (lf 3293449) (lf 3293449))) (node (node (lf 14161191059) (lf 9371999917527620468764) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 1053967664244621376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139652943790286) (lf 891787499989942280) (lf 139652943790286) (lf 139652943790286)) (node (lf 3244383) (lf 7674737335355692335136) (lf 3244383) (lf 3244383))) (node (node (lf 17594132414484) (lf 12080119860) (lf 17594132414484) (lf 17594132414484)) (node (lf 15369674947) (lf 9150611993433217990732) (lf 15369674947) (lf 15369674947)) (node (lf 58830449360938) (lf 8191120057635816423436) (lf 58830449360938) (lf 58830449360938)) (node (lf 1035926879670681652) (lf 8191264189316566958122) (lf 1035926879670681652) (lf 1035926879670681652))) (node (node (lf 88859811120685952352403462) (lf 981884780365217846) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 8855473103149164445786) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859763) (lf 999900282278887444) (lf 1859763) (lf 1859763)) (node (lf 1144024265575612488) (lf 1071961172301643838) (lf 1144024265575612488) (lf 1144024265575612488))))) (node (node (node (node (lf 286731) (lf 126452897726550) (lf 999917871512141912) (lf 286731)) (node (lf 1400875) (lf 8634031089679745056822) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 139653681234026) (lf 6376005711) (lf 6376005711)) (node (lf 1144050661371723958) (lf 7010456384819777716246) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 647179) (lf 8486322014807327686684) (lf 647179) (lf 647179)) (node (lf 132503030833297) (lf 128655343566906) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 7010483398720960593928) (lf 1777753) (lf 1777753)) (node (lf 3244315) (lf 7453277323980437848090) (lf 3244315) (lf 3244315))) (node (node (lf 116560313360530) (lf 1116987273641459756) (lf 116560313360530) (lf 116560313360530)) (node (lf 102816351084699) (lf 1026930672914841672) (lf 102816351084699) (lf 102816351084699)) (node (lf 6980149346) (lf 828743704692031500) (lf 6980149346) (lf 6980149346)) (node (lf 819740903416971292) (lf 8781442903887011250214) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 4228112407) (lf 9150539922645040398388) (lf 4228112407) (lf 4228112407)) (node (lf 127007083520195) (lf 9371972926716181774420) (lf 127007083520195) (lf 127007083520195)) (node (lf 110621361574202983892762670) (lf 8191264172823892541452) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 1144014370239397942) (lf 972874283515314224) (lf 1144014370239397942) (lf 1144014370239397942)))) (node (node (node (lf 872488965) (lf 15435874315) (lf 872488965) (lf 872488965)) (node (lf 129205167055019) (lf 125356540198966) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714439) (lf 9150666050922397696102) (lf 16040714439) (lf 16040714439)) (node (lf 69826908110910) (lf 8191102048734865047574) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 1140957193) (lf 9371846795140289593372) (lf 1140957193) (lf 1140957193)) (node (lf 6863008549520194945170) (lf 13422362688) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16644776136) (lf 8781397851398063046664) (lf 16644776136) (lf 16644776136)) (node (lf 3178801) (lf 8191327230915257237530) (lf 3178801) (lf 3178801))) (node (node (lf 5972959255) (lf 8486484153190006341676) (lf 5972959255) (lf 5972959255)) (node (lf 105015911309487) (lf 8486529204579442917448) (lf 105015911309487) (lf 105015911309487)) (node (lf 135805726941383) (lf 8781325796003048243212) (lf 135805726941383) (lf 135805726941383)) (node (lf 810742500255236140) (lf 8191246172719034187814) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 2886000675) (lf 126455917625396) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852041) (lf 1144034160575987798) (lf 48933703852041) (lf 48933703852041)) (node (lf 8855513644349823500462) (lf 6125012668180596998164) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 1144016568389681163) (lf 936859785516154954) (lf 1144016568389681163) (lf 1144016568389681163)))) (node (node (node (lf 1138699) (lf 1117018061242564708) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 9150666024534118629430) (lf 1433647) (lf 1433647)) (node (lf 132505178546321) (lf 5903624711100845686792) (lf 132505178546321) (lf 132505178546321)) (node (lf 2040049) (lf 7453340372176197894166) (lf 2040049) (lf 2040049))) (node (node (lf 14026940553) (lf 9150566931048665137180) (lf 14026940553) (lf 14026940553)) (node (lf 531458844581478422) (lf 14630469696) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 122060489179290) (lf 1071957875511640072) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162443) (lf 936849888300892192) (lf 3162443) (lf 3162443))) (node (node (lf 120409073885339) (lf 8043600170231632674868) (lf 120409073885339) (lf 120409073885339)) (node (lf 1728707) (lf 13690912844) (lf 1728707) (lf 1728707)) (node (lf 66528037642341) (lf 7969714092754625363980) (lf 66528037642341) (lf 66528037642341)) (node (lf 837768496066019380) (lf 972878685991010346) (lf 837768496066019380) (lf 837768496066019380))) (node (node (lf 15369347235) (lf 837769590544482358) (lf 15369347235) (lf 15369347235)) (node (lf 58829040083011) (lf 1144050653250650198) (lf 58829040083011) (lf 58829040083011)) (node (lf 132507124760752) (lf 828753600833699860) (lf 132507124760752) (lf 132507124760752)) (node (lf 139647305891904) (lf 7674737351848366751806) (lf 139647305891904) (lf 139647305891904)))) (node (node (node (lf 81000834017446539126980612) (lf 8412490002516081475612) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 9150503897146556252218) (lf 16040452267) (lf 16040452267)) (node (lf 981901281160872082) (lf 7453160220494521352200) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244301) (lf 1071939182069088278) (lf 3244301) (lf 3244301))) (node (node (lf 12013756563) (lf 6715425585324827770924) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 1080990361923141696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913040483) (lf 8191264170624869285896) (lf 6913040483) (lf 6913040483)) (node (lf 3178857) (lf 7969903254934091546656) (lf 3178857) (lf 3178857))) (node (node (lf 88521223397525) (lf 1080962874132135988) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369674957) (lf 9372062994310682837068) (lf 15369674957) (lf 15369674957)) (node (lf 131407411765419) (lf 792710507210866700) (lf 131407411765419) (lf 131407411765419)) (node (lf 1116991672963498036) (lf 8191327239711350259754) (lf 1116991672963498036) (lf 1116991672963498036))) (node (node (lf 12282355879) (lf 1080963973643763766) (lf 12282355879) (lf 12282355879)) (node (lf 8634058124478226456714) (lf 9150639022727563657306) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8523817079) (lf 855765300040679444) (lf 8523817079) (lf 8523817079)) (node (lf 13690830859) (lf 8781560015069509140550) (lf 13690830859) (lf 13690830859))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646433148939) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831894059) (lf 12214517814) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 8634112179761805312100) (lf 7449731147) (lf 7449731147)) (node (lf 8121139304) (lf 828750302432985110) (lf 8121139304) (lf 8121139304))) (node (node (lf 81605370723245044590002182) (lf 9371765730346996776988) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 8486529196882861523002) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882121) (lf 7969714090555602108424) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178785) (lf 909828290133966874) (lf 3178785) (lf 3178785))) (node (node (lf 3691175955) (lf 109962706092076) (lf 3691175955) (lf 3691175955)) (node (lf 102816283967642) (lf 1117002666804428872) (lf 102816283967642) (lf 102816283967642)) (node (lf 1876195) (lf 7674512144379207122956) (lf 1876195) (lf 1876195)) (node (lf 954848892238331932) (lf 936849888703545382) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 35736342749213) (lf 1026919677798563892) (lf 35736342749213) (lf 35736342749213)) (node (lf 8486430125394151096454) (lf 9371981933915436531796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192090799) (lf 8781650055176219508748) (lf 132507192090799) (lf 132507192090799)) (node (lf 954865384912748602) (lf 909831590682116158) (lf 954865384912748602) (lf 954865384912748602)))) (node (node (node (lf 188423) (lf 15704612970) (lf 188423) (lf 188423)) (node (lf 8633913991695816810634) (lf 136351656640566) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62127843434573) (lf 9372063010803357253738) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114783983) (lf 7010555464011580047382) (lf 17114783983) (lf 17114783983))) (node (node (lf 2214731785) (lf 8634031075386093895708) (lf 2214731785) (lf 2214731785)) (node (lf 434196) (lf 1117004865827602496) (lf 434196) (lf 434196)) (node (lf 52232909840411) (lf 7453250292487068925960) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309873) (lf 8191102054232423186464) (lf 3309873) (lf 3309873))) (node (node (lf 5972860937) (lf 136350985551916) (lf 5972860937) (lf 5972860937)) (node (lf 139650796044470) (lf 8634112164368642523208) (lf 139650796044470) (lf 139650796044470)) (node (lf 1108016365720846534) (lf 828747003226963980) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 94567328825388) (lf 8191291208715307974694) (lf 94567328825388) (lf 94567328825388))) (node (node (lf 1368227) (lf 139650057355316) (lf 1368227) (lf 1368227)) (node (lf 14027399367) (lf 16107044950) (lf 14027399367) (lf 14027399367)) (node (lf 1974385) (lf 7305604288900155785236) (lf 1974385) (lf 1974385)) (node (lf 5771886603) (lf 1071967774337515594) (lf 5771886603) (lf 5771886603)))) (node (node (node (lf 614411) (lf 1080990363735162982) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 102260353269818) (lf 7449485359) (lf 7449485359)) (node (lf 1080978823360118928) (lf 7453151213295266594824) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3227907) (lf 7969885235038023893014) (lf 3227907) (lf 3227907))) (node (node (lf 7674638256168252833928) (lf 131951865233436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802505339063) (lf 1117012562409111616) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364451415) (lf 7969849198544423469064) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293515) (lf 1071957877122252832) (lf 3293515) (lf 3293515))) (node (node (lf 981886983818403978) (lf 7379535397975390371892) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 15235342531) (lf 125358016593996) (lf 15235342531) (lf 15235342531)) (node (lf 13282160193960349040712) (lf 7453232280287582666764) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 954862086377865268) (lf 7305766430581369323562) (lf 954862086377865268) (lf 954862086377865268))) (node (node (lf 1876149) (lf 102266795671606) (lf 1876149) (lf 1876149)) (node (lf 99740291233317385855918090) (lf 131956025983066) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811091) (lf 7453250299084138692628) (lf 811091) (lf 811091)) (node (lf 981894678989979720) (lf 8781541996272953114686) (lf 981894678989979720) (lf 981894678989979720)))) (node (node (node (lf 112711552868493) (lf 98966515908636) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 9371900854828492554298) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5704925204) (lf 675614717875765256) (lf 5704925204) (lf 5704925204)) (node (lf 3162383) (lf 7010483408616565243930) (lf 3162383) (lf 3162383))) (node (node (lf 46732801122323) (lf 98967589650476) (lf 46732801122323) (lf 46732801122323)) (node (lf 16711622837) (lf 1117024657037197376) (lf 16711622837) (lf 16711622837)) (node (lf 7181459491) (lf 8191291192222633558024) (lf 7181459491) (lf 7181459491)) (node (lf 3244399) (lf 936836690403262496) (lf 3244399) (lf 3244399))) (node (node (lf 720662262378037388) (lf 8043681235024925491252) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125358554316994) (lf 1117009263874195540) (lf 125358554316994) (lf 125358554316994)) (node (lf 130857655943338) (lf 972878683977744396) (lf 130857655943338) (lf 130857655943338)) (node (lf 837769595577647158) (lf 909828291610361904) (lf 837769595577647158) (lf 837769595577647158))) (node (node (lf 8486322024707295297670) (lf 8043681236124437119030) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 9372063002007264231514) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800679) (lf 8191246162823429537812) (lf 8523800679) (lf 8523800679)) (node (lf 116557561380948) (lf 8781587036667273412678) (lf 116557561380948) (lf 116557561380948))))) (node (node (node (node (lf 1597575) (lf 14630871130) (lf 1597575) (lf 1597575)) (node (lf 90068884532267570048622602) (lf 1116992771199778870) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448523) (lf 8855491123045232099428) (lf 14027448523) (lf 14027448523)) (node (lf 16712130745) (lf 7969714098252183502870) (lf 16712130745) (lf 16712130745))) (node (node (lf 1695889) (lf 9371783744745506291740) (lf 1695889) (lf 1695889)) (node (lf 12550840499) (lf 8855473085556978401338) (lf 12550840499) (lf 12550840499)) (node (lf 5973385289) (lf 6494001586253917896712) (lf 5973385289) (lf 5973385289)) (node (lf 3260711) (lf 7305766421785276301338) (lf 3260711) (lf 3260711))) (node (node (lf 84023517546408279781031942) (lf 8634031084182186917932) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956091) (lf 9150566955237920948296) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029942616103) (lf 8781316788803793485836) (lf 61029942616103) (lf 61029942616103)) (node (lf 10469212171) (lf 1071957877524906022) (lf 10469212171) (lf 10469212171))) (node (node (lf 4362346513) (lf 1116991671688151092) (lf 4362346513) (lf 4362346513)) (node (lf 1646665) (lf 9150666041026793046100) (lf 1646665) (lf 1646665)) (node (lf 140203773485287) (lf 6272568606372032331796) (lf 140203773485287) (lf 140203773485287)) (node (lf 12483387450) (lf 104465953521726) (lf 12483387450) (lf 12483387450)))) (node (node (node (lf 1237127) (lf 16644104312) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 8855464076158700388406) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901283135817486237712) (lf 5903588682303826657288) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718399) (lf 891813891356016662) (lf 17114718399) (lf 17114718399))) (node (node (lf 5436088337) (lf 981870486714236956) (lf 5436088337) (lf 5436088337)) (node (lf 101167217918100) (lf 1117009263874179136) (lf 101167217918100) (lf 101167217918100)) (node (lf 51683154018330) (lf 7969786148149640167432) (lf 51683154018330) (lf 51683154018330)) (node (lf 3309887) (lf 7453277327278972731424) (lf 3309887) (lf 3309887))) (node (node (lf 50031738724379) (lf 9150611975841031946284) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356162593) (lf 8855491107652069310536) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720617126) (lf 7969687071156861091852) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 1026915279751708683) (lf 999890383721447462) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 11476983971) (lf 8855473082258443518004) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614601) (lf 1117018059967332438) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129454063665) (lf 6272613642368306118676) (lf 62129454063665) (lf 62129454063665)) (node (lf 524299) (lf 1071971072872398928) (lf 524299) (lf 524299)))) (node (node (node (lf 1663115) (lf 1080992562758418538) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 1116994970222854202) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 666607518621007880) (lf 5839167571) (lf 5839167571)) (node (lf 3318163) (lf 7969903249436533407766) (lf 3318163) (lf 3318163))) (node (node (lf 5570256915) (lf 8634112140179386712092) (lf 5570256915) (lf 5570256915)) (node (lf 105015642841239) (lf 16107044928) (lf 105015642841239) (lf 105015642841239)) (node (lf 105785658223678075989245982) (lf 7453376393276635529224) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244369) (lf 7969849211738563002400) (lf 3244369) (lf 3244369))) (node (node (lf 18143888236565) (lf 8633913994989921583156) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295834819) (lf 136353133035596) (lf 14295834819) (lf 14295834819)) (node (lf 61030076604459) (lf 7010528436916257636364) (lf 61030076604459) (lf 61030076604459)) (node (lf 12080021515) (lf 7453376411968333201450) (lf 12080021515) (lf 12080021515))) (node (node (lf 10846928735012479320070) (lf 9150422830154240180278) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410282221763) (lf 8634103167064992415834) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023651) (lf 891813891221798932) (lf 2023651) (lf 2023651)) (node (lf 1026930675263766600) (lf 7969930293024530235454) (lf 1026930675263766600) (lf 1026930675263766600)))) (node (node (node (lf 918828891648401546) (lf 9150395794262824747036) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11215908654132681342992) (lf 1116994970223034426) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916693) (lf 828747002958528520) (lf 14295916693) (lf 14295916693)) (node (lf 3293455) (lf 828753601236353050) (lf 3293455) (lf 3293455))) (node (node (lf 46732801187861) (lf 100067101294636) (lf 46732801187861) (lf 46732801187861)) (node (lf 32439015923739) (lf 9150503904843137646664) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789603) (lf 999873891047030792) (lf 15369789603) (lf 15369789603)) (node (lf 3342703) (lf 1071944679627227168) (lf 3342703) (lf 3342703))) (node (node (lf 87971467526284) (lf 9150485879449511854132) (lf 87971467526284) (lf 87971467526284)) (node (lf 56630151028807) (lf 126458065109076) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129856929895) (lf 7969849200743446724620) (lf 62129856929895) (lf 62129856929895)) (node (lf 954863185889493046) (lf 7969849220534656024624) (lf 954863185889493046) (lf 954863185889493046))) (node (node (lf 12416589991) (lf 9150485880549023481910) (lf 12416589991) (lf 12416589991)) (node (lf 14027432139) (lf 136354743648356) (lf 14027432139) (lf 14027432139)) (node (lf 7986798647) (lf 8191264177221939052564) (lf 7986798647) (lf 7986798647)) (node (lf 14228217940) (lf 999907975907491910) (lf 14228217940) (lf 14228217940)))))) (node (node (node (node (node (lf 286725) (lf 704523) (lf 972891875701358672) (lf 286725)) (node (lf 1515657) (lf 116560447045686) (lf 1515657) (lf 1515657)) (node (lf 1695823) (lf 139653412798566) (lf 1695823) (lf 1695823)) (node (lf 17114783975) (lf 999880488116797460) (lf 17114783975) (lf 17114783975))) (node (node (lf 90119) (lf 819740899860201500) (lf 90119) (lf 90119)) (node (lf 16174686383) (lf 9150566947541339553850) (lf 16174686383) (lf 16174686383)) (node (lf 48934106488855) (lf 693629116385280008) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293463) (lf 7453250302382673575962) (lf 3293463) (lf 3293463))) (node (node (lf 117110136348821) (lf 9150422824656682041388) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911276715) (lf 9150539933640156676168) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772442787) (lf 6124985642184786214924) (lf 15772442787) (lf 15772442787)) (node (lf 774704907143184412) (lf 828759099599880230) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 2080595991) (lf 8486457135990288580660) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 8634103163766457532500) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 110620845065368920025317422) (lf 8781541968785162420236) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1035927979182309430) (lf 7969930285327948841008) (lf 1035927979182309430) (lf 1035927979182309430)))) (node (node (node (lf 1597587) (lf 15301927012) (lf 1597587) (lf 1597587)) (node (lf 129204227498147) (lf 8855419040162426601526) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972619) (lf 9372063007504822370404) (lf 14966972619) (lf 14966972619)) (node (lf 69826975227999) (lf 7305658333195195957270) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1695919) (lf 900805693153017884) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 9372062984415078187066) (lf 12282388627) (lf 12282388627)) (node (lf 14564360392) (lf 7674593206973476683784) (lf 14564360392) (lf 14564360392)) (node (lf 3244331) (lf 8781541976481743814682) (lf 3244331) (lf 3244331))) (node (node (lf 1543675913) (lf 1116987273641639980) (lf 1543675913) (lf 1543675913)) (node (lf 96114251527134608856825886) (lf 131954818023496) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 131407143526599) (lf 7453160222693544607756) (lf 131407143526599) (lf 131407143526599)) (node (lf 1080949681804935196) (lf 7453376409769309945894) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 10805805200) (lf 8855419039062914973748) (lf 10805805200) (lf 10805805200)) (node (lf 48933166964745) (lf 1035947767908483158) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203773452463) (lf 8191029990041315360788) (lf 140203773452463) (lf 140203773452463)) (node (lf 1080966172666970123) (lf 999907981276201030) (lf 1080966172666970123) (lf 1080966172666970123)))) (node (node (node (lf 9740205138888510980100) (lf 17046790270) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879686315) (lf 9371981917422762115126) (lf 11879686315) (lf 11879686315)) (node (lf 132505178579145) (lf 8190984947447971807240) (lf 132505178579145) (lf 132505178579145)) (node (lf 1148553160883421374) (lf 101165136936982) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14026940557) (lf 119857237147676) (lf 14026940557) (lf 14026940557)) (node (lf 279253416822489110) (lf 131948912230464) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 120410684874907) (lf 972878683709308936) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260743) (lf 855785095008075808) (lf 3260743) (lf 3260743))) (node (node (lf 85232590957989897410068490) (lf 7527091336166825705524) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 9372062992111659581512) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642343) (lf 7010483400919983849484) (lf 66528037642343) (lf 66528037642343)) (node (lf 1144008872681259052) (lf 855785095679164458) (lf 1144008872681259052) (lf 1144008872681259052))) (node (node (lf 1417379) (lf 9150666023434607001652) (lf 1417379) (lf 1417379)) (node (lf 119311039013001) (lf 1144042956669141078) (lf 119311039013001) (lf 119311039013001)) (node (lf 16175194289) (lf 7969714097152671875092) (lf 16175194289) (lf 16175194289)) (node (lf 128652189450304) (lf 1071978769453793374) (lf 128652189450304) (lf 128652189450304)))) (node (node (node (lf 42334217805837) (lf 1144046256076603504) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468655) (lf 9371846811632964010042) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 828744803935240200) (lf 14295916691) (lf 14295916691)) (node (lf 3326217) (lf 8191327228716233981974) (lf 3326217) (lf 3326217))) (node (node (lf 10403111059) (lf 9150666010240467468316) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 1080989262411497536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17047478478) (lf 8781541966586139164680) (lf 17047478478) (lf 17047478478)) (node (lf 3277151) (lf 8191246169420499304480) (lf 3277151) (lf 3277151))) (node (node (lf 17594132414476) (lf 1026919677798383668) (lf 17594132414476) (lf 17594132414476)) (node (lf 14295867593) (lf 8855473095452583051340) (lf 14295867593) (lf 14295867593)) (node (lf 495454789460115498) (lf 8781415867995595816972) (lf 495454789460115498) (lf 495454789460115498)) (node (lf 1053941278180196404) (lf 909820590197129258) (lf 1053941278180196404) (lf 1053941278180196404))) (node (node (lf 11745419427) (lf 12214337590) (lf 11745419427) (lf 11745419427)) (node (lf 129207314768067) (lf 9150621008329054142554) (lf 129207314768067) (lf 129207314768067)) (node (lf 1728691) (lf 101165002719252) (lf 1728691) (lf 1728691)) (node (lf 1144024265844047944) (lf 7674755370644922777670) (lf 1144024265844047944) (lf 1144024265844047944))))) (node (node (node (node (lf 548875) (lf 126453166162006) (lf 1071978764487688286) (lf 548875)) (node (lf 32438747504683) (lf 8855392018564662329398) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449747535) (lf 136355548954736) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 7453178242589612261398) (lf 2039929) (lf 2039929))) (node (node (lf 385055) (lf 8633895967397272535068) (lf 385055) (lf 385055)) (node (lf 16174686353) (lf 131953878499386) (lf 16174686353) (lf 16174686353)) (node (lf 48934106603593) (lf 7305631303900850290696) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277083) (lf 792718203792261146) (lf 3277083) (lf 3277083))) (node (node (lf 954862087519248530) (lf 1144008871808335916) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 104466155454634) (lf 1035937872303800392) (lf 104466155454634) (lf 104466155454634)) (node (lf 6980149346) (lf 7010429357724455305228) (lf 6980149346) (lf 6980149346)) (node (lf 837755301926486044) (lf 855785095410728998) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 6375596055) (lf 9371900851529957670964) (lf 6375596055) (lf 6375596055)) (node (lf 127007486189767) (lf 8634112170965712289876) (lf 127007486189767) (lf 127007486189767)) (node (lf 132507192090855) (lf 8781559983183671934988) (lf 132507192090855) (lf 132507192090855)) (node (lf 102263910039610) (lf 8781623053369664536624) (lf 102263910039610) (lf 102263910039610)))) (node (node (node (lf 1409392645) (lf 15436177510) (lf 1409392645) (lf 1409392645)) (node (lf 129205167022243) (lf 126456051843126) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040845519) (lf 9372026979807314968678) (lf 16040845519) (lf 16040845519)) (node (lf 69826907979838) (lf 747680008495218710) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 2214731789) (lf 9150503880653881835548) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 1117002666804314176) (lf 1482805) (lf 1482805)) (node (lf 136354006204616) (lf 828755799051681800) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211569) (lf 972862188887408666) (lf 3211569) (lf 3211569))) (node (node (lf 5972877321) (lf 9150566939844758159404) (lf 5972877321) (lf 5972877321)) (node (lf 140200551866551) (lf 8855464086054305038408) (lf 140200551866551) (lf 140200551866551)) (node (lf 135805726941351) (lf 5903651734897633214476) (lf 135805726941351) (lf 135805726941351)) (node (lf 837764098019508268) (lf 8781541983078813581350) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 3422871587) (lf 128654940913716) (lf 3422871587) (lf 3422871587)) (node (lf 57729796874249) (lf 15301640278) (lf 57729796874249) (lf 57729796874249)) (node (lf 9372026984762365821102) (lf 6272586620770541846548) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 1144016569262653498) (lf 972888582535184458) (lf 1144016569262653498) (lf 1144016569262653498)))) (node (node (node (lf 106507) (lf 1144039658134208523) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 9372062982216054931510) (lf 3288719403) (lf 3288719403)) (node (lf 1080978823360118984) (lf 6124985639985762959368) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17047683312) (lf 7969849206241004863510) (lf 17047683312) (lf 17047683312))) (node (node (lf 11879587985) (lf 125354795368476) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091763) (lf 1026940568519524416) (lf 105015777091763) (lf 105015777091763)) (node (lf 120410617757850) (lf 7305766411889671651336) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195211) (lf 972878685319921696) (lf 3195211) (lf 3195211))) (node (node (lf 120409073868947) (lf 100067638165556) (lf 120409073868947) (lf 120409073868947)) (node (lf 1859779) (lf 1117004865827684428) (lf 1859779) (lf 1859779)) (node (lf 62129454227529) (lf 8191075021639542636556) (lf 62129454227529) (lf 62129454227529)) (node (lf 900818890580885556) (lf 999900283755282474) (lf 900818890580885556) (lf 900818890580885556))) (node (node (lf 15369412771) (lf 7379535399074901999670) (lf 15369412771) (lf 15369412771)) (node (lf 58829979623499) (lf 125358956118106) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 7453232284685629177876) (lf 974947) (lf 974947)) (node (lf 954873081225707592) (lf 7969885257028256448574) (lf 954873081225707592) (lf 954873081225707592)))) (node (node (node (lf 81000834017453136398098442) (lf 9150359765465805717532) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226791) (lf 116560715481146) (lf 12819226791) (lf 12819226791)) (node (lf 5906276434) (lf 7674521149379438624776) (lf 5906276434) (lf 5906276434)) (node (lf 3260685) (lf 6125039693076896153626) (lf 3260685) (lf 3260685))) (node (node (lf 14161240211) (lf 7379508371979579588652) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 1117019159478976576) (lf 12416639157) (lf 12416639157)) (node (lf 7181475939) (lf 909801898499457032) (lf 7181475939) (lf 7181475939)) (node (lf 3211625) (lf 8191264183819008819232) (lf 3211625) (lf 3211625))) (node (node (lf 88521223397517) (lf 1144013269854847028) (lf 88521223397517) (lf 88521223397517)) (node (lf 116561924391106) (lf 14227783764) (lf 116561924391106) (lf 116561924391106)) (node (lf 129207851638955) (lf 891813890684928012) (lf 129207851638955) (lf 129207851638955)) (node (lf 1144013269854748683) (lf 972870984980430890) (lf 1144013269854748683) (lf 1144013269854748683))) (node (node (lf 15503581351) (lf 1116992771199598646) (lf 15503581351) (lf 15503581351)) (node (lf 8634058123378647646346) (lf 9371999951612480929882) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147495) (lf 7453376399873705295892) (lf 8121147495) (lf 8121147495)) (node (lf 13691347020) (lf 7969930297422576746566) (lf 13691347020) (lf 13691347020))))) (node (node (node (node (lf 1138823) (lf 14630469639) (lf 1138823) (lf 1138823)) (node (lf 58827831861283) (lf 1026920777310191670) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989319) (lf 8855473108646722584676) (lf 6375989319) (lf 6375989319)) (node (lf 8121139288) (lf 7010483406417541988374) (lf 8121139288) (lf 8121139288))) (node (node (lf 1187979) (lf 837755296893321244) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 8855464078357723643962) (lf 3959857203) (lf 3959857203)) (node (lf 5973401673) (lf 8191075019440519381000) (lf 5973401673) (lf 5973401673)) (node (lf 3162407) (lf 936849887898239002) (lf 3162407) (lf 3162407))) (node (node (lf 3691241495) (lf 9150485875051465343020) (lf 3691241495) (lf 3691241495)) (node (lf 855786745484361882) (lf 1144024264971305032) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892455) (lf 7969660049559096819724) (lf 1892455) (lf 1892455)) (node (lf 85771235803164) (lf 972878685722574886) (lf 85771235803164) (lf 85771235803164))) (node (node (lf 2214830097) (lf 1035926877187522612) (lf 2214830097) (lf 2214830097)) (node (lf 1035937878814244998) (lf 8855491114249139077204) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 140203907735783) (lf 5682272796012252938260) (lf 140203907735783) (lf 140203907735783)) (node (lf 102260353220619) (lf 936853188446388286) (lf 102260353220619) (lf 102260353220619)))) (node (node (node (lf 319495) (lf 16107044875) (lf 319495) (lf 319495)) (node (lf 8633913990596238000266) (lf 139650191573046) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843434569) (lf 9372063014101892137072) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114783967) (lf 7453277321781414592534) (lf 17114783967) (lf 17114783967))) (node (node (lf 3288473609) (lf 8855392004271011168284) (lf 3288473609) (lf 3288473609)) (node (lf 101716973740181) (lf 116554004594752) (lf 101716973740181) (lf 101716973740181)) (node (lf 50033349713947) (lf 8191120055436793167880) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211583) (lf 7453250305681208459296) (lf 3211583) (lf 3211583))) (node (node (lf 5972959241) (lf 139649520484396) (lf 5972959241) (lf 5972959241)) (node (lf 139650796044462) (lf 8855473093253559795784) (lf 139650796044462) (lf 139650796044462)) (node (lf 1108016365720846502) (lf 7010456379322219577356) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 981879286095626284) (lf 8781587019075087368230) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 1400995) (lf 8486529193584326639668) (lf 1400995) (lf 1400995)) (node (lf 14564270279) (lf 16643981398) (lf 14564270279) (lf 14564270279)) (node (lf 62129856913489) (lf 7453178241490100633620) (lf 62129856913489) (lf 62129856913489)) (node (lf 9328836672) (lf 972891881070067792) (lf 9328836672) (lf 9328836672)))) (node (node (node (lf 1155211) (lf 1117019160485757030) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 12482773050) (lf 3154468903) (lf 3154468903)) (node (lf 1080978823360086160) (lf 7674512142180183867400) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3252619) (lf 8191246163922941165590) (lf 3252619) (lf 3252619))) (node (node (lf 1204243) (lf 136349911810076) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 15301640256) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451407) (lf 8191210127429340741640) (lf 69825364451407) (lf 69825364451407)) (node (lf 3342667) (lf 7305766425083811184672) (lf 3342667) (lf 3342667))) (node (node (lf 8043618171440365453450) (lf 837768492509249588) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161633475) (lf 126457528238156) (lf 14161633475) (lf 14161633475)) (node (lf 13282196222757368004680) (lf 8191102043237306908684) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 981883684142137396) (lf 7453340383171314171946) (lf 981883684142137396) (lf 981883684142137396))) (node (node (lf 15369412781) (lf 8412553067204515938358) (lf 15369412781) (lf 15369412781)) (node (lf 99740291233317385788735498) (lf 136354072559706) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 765693307493105684) (lf 811059) (lf 811059)) (node (lf 981894679258415176) (lf 7674755366246876266558) (lf 981894679258415176) (lf 981894679258415176)))) (node (node (node (lf 112711552966797) (lf 8412526031313100505116) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 981886979388653626) (lf 1450033) (lf 1450033)) (node (lf 5906276372) (lf 8781325793804024987656) (lf 5906276372) (lf 5906276372)) (node (lf 3211535) (lf 7305631313796454940698) (lf 3211535) (lf 3211535))) (node (node (lf 3557007381) (lf 6863008545114027376684) (lf 3557007381) (lf 3557007381)) (node (lf 136351858475188) (lf 1144050653250650176) (lf 136351858475188) (lf 136351858475188)) (node (lf 15504023779) (lf 936823496263729160) (lf 15504023779) (lf 15504023779)) (node (lf 3260783) (lf 8781587015776552484896) (lf 3260783) (lf 3260783))) (node (node (lf 87971467575444) (lf 109963242962996) (lf 87971467575444) (lf 87971467575444)) (node (lf 125358554317000) (lf 119860995244116) (lf 125358554317000) (lf 125358554317000)) (node (lf 129207784521898) (lf 101164465848332) (lf 129207784521898) (lf 129207784521898)) (node (lf 100064886784054) (lf 972878686393663536) (lf 100064886784054) (lf 100064886784054))) (node (node (lf 1450151) (lf 109963377180726) (lf 1450151) (lf 1450151)) (node (lf 5369339978) (lf 126459138850916) (lf 5369339978) (lf 5369339978)) (node (lf 8523800663) (lf 891794097059708948) (lf 8523800663) (lf 8523800663)) (node (lf 14227767303) (lf 8191327255104513048646) (lf 14227767303) (lf 14227767303))))) (node (node (node (node (lf 1204363) (lf 1026940571136852058) (lf 1204363) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 1144014369366655030) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448519) (lf 9150639028225121796196) (lf 14027448519) (lf 14027448519)) (node (lf 136905775325369) (lf 8191075027137100775446) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1433739) (lf 981870486714056732) (lf 1433739) (lf 1433739)) (node (lf 12148170915) (lf 9150620990736868098106) (lf 12148170915) (lf 12148170915)) (node (lf 8120901717) (lf 828753600028393480) (lf 8120901717) (lf 8120901717)) (node (lf 3309863) (lf 7453340374375221149722) (lf 3309863) (lf 3309863))) (node (node (lf 100065692762246) (lf 8855392013067104190508) (lf 100065692762246) (lf 100065692762246)) (node (lf 69823350956087) (lf 9371927884122838220872) (lf 69823350956087) (lf 69823350956087)) (node (lf 65427989127239) (lf 5682272791614206427148) (lf 65427989127239) (lf 65427989127239)) (node (lf 10470121500) (lf 7305766428382346068006) (lf 10470121500) (lf 10470121500))) (node (node (lf 10625612834976808796176) (lf 1144013269855027252) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933703852103) (lf 9372026969911710318676) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411994831) (lf 828744804740546580) (lf 131407411994831) (lf 131407411994831)) (node (lf 1026922976333217803) (lf 1071961177267748926) (lf 1026922976333217803) (lf 1026922976333217803)))) (node (node (node (lf 1368199) (lf 16643981323) (lf 1368199) (lf 1368199)) (node (lf 3221594154) (lf 9150611981338590085174) (lf 3221594154) (lf 3221594154)) (node (lf 12396716465226540187664) (lf 6124949611188743929864) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17114587327) (lf 909828289865531414) (lf 17114587327) (lf 17114587327))) (node (node (lf 5436219409) (lf 10469687324) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 1144030862041055296) (lf 1499191) (lf 1499191)) (node (lf 50033282596890) (lf 855785093397463048) (lf 50033282596890) (lf 50033282596890)) (node (lf 3350935) (lf 7674638256163890004000) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 8855473077860397006892) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362584112) (lf 9150639012831959007304) (lf 4362584112) (lf 4362584112)) (node (lf 9076870067985174806694) (lf 8191048000041778364428) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1053936880133685292) (lf 8781650069469870669862) (lf 1053936880133685292) (lf 1053936880133685292))) (node (node (lf 12013854883) (lf 9150620987438333214772) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125705) (lf 1144039658134208598) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129789796400) (lf 828750302298767380) (lf 62129789796400) (lf 62129789796400)) (node (lf 1138752) (lf 999917876880851032) (lf 1138752) (lf 1138752)))) (node (node (node (lf 1155085) (lf 1117021359777448042) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 900822185827434554) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 5682272789415183171592) (lf 6107603027) (lf 6107603027)) (node (lf 3178761) (lf 8191264178321450680342) (lf 3178761) (lf 3178761))) (node (node (lf 10134659219) (lf 9150620974244193681436) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 16643981376) (lf 135802505322663) (lf 135802505322663)) (node (lf 140202699612367) (lf 7674737322161552801800) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293521) (lf 855771897110446112) (lf 3293521) (lf 3293521))) (node (node (lf 18143888236557) (lf 9371783757939645825076) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369576643) (lf 139651667968076) (lf 15369576643) (lf 15369576643)) (node (lf 60480320979018) (lf 7305676342096147333132) (lf 60480320979018) (lf 60480320979018)) (node (lf 12080734260) (lf 8781541985277836836906) (lf 12080734260) (lf 12080734260))) (node (node (lf 10847144907794593103878) (lf 900819985864589366) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206375243971) (lf 8855464095949909688410) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023635) (lf 909828289731313684) (lf 2023635) (lf 2023635)) (node (lf 1035937874518523976) (lf 8191327250706466537534) (lf 1035937874518523976) (lf 1035937874518523976)))) (node (node (node (lf 918828892453707914) (lf 9371756723147742019612) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11216124826914795126800) (lf 1144016568389910586) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14564368533) (lf 7010456377123196321800) (lf 14564368533) (lf 14564368533)) (node (lf 3326223) (lf 7010510430214329516058) (lf 3326223) (lf 3326223))) (node (node (lf 83418980840616371454885892) (lf 9150404810258172526636) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 34088820293674) (lf 954873077937373256) (lf 34088820293674) (lf 34088820293674)) (node (lf 15772475619) (lf 8781650052977196253192) (lf 15772475619) (lf 15772475619)) (node (lf 3252619) (lf 828755801064947750) (lf 3252619) (lf 3252619))) (node (node (lf 2214846491) (lf 9371846808334429126708) (lf 2214846491) (lf 2214846491)) (node (lf 56630687899719) (lf 128657088397396) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826572574827) (lf 8191210129628363997196) (lf 69826572574827) (lf 69826572574827)) (node (lf 12214919222) (lf 7453376415266868084784) (lf 12214919222) (lf 12214919222))) (node (node (lf 11879637129) (lf 9371846809433940754486) (lf 11879637129) (lf 11879637129)) (node (lf 114912724082829) (lf 139653278580836) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986667575) (lf 909808495569223700) (lf 7986667575) (lf 7986667575)) (node (lf 1026937272601968724) (lf 8781650087062056714310) (lf 1026937272601968724) (lf 1026937272601968724)))))))
set_option maxRecDepth 524288 in
private def p34723 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d742928f688d1309740c4805114561a244e6915b21aa036c0958eb7034a06a40ad809d0286139c34586250e061adc19449cd996a0bec18989cc8d13097401b818900a20cf486a80db220e32d46b08eb7016e00b40d281a902b603440a18f610d1a1a2c34486ff0e061c0433186770cd2011c04a843300d5441e12e80370312014417d9106a1ab097401b80511c62349c17d90a5047a435410e4a2b945613344f2864b144e09ec12588faa2c3458474182c31c1d4586028818904fa457e7858f031c52355412982fb01b608f40a3821d21fb43f4347427d8312014401b825d058638dc6368e311a4e02dc17d81ad005a08f410f86a70d4a1aac37f87030dd2198c33b86af0ce2011c04a827f04fa01a40368199073a101c2da843707e6386c72d80d108a5457637486bca2b7097401b81892232456c8525107a14a051c34fd1070d3d456e34d86ff0d7128ae26689e514560c7418989d2a2b33c4c1618e3e8daf1afc36b51578e021a228aac02706e9454e070802aa1c7438c10f503180b640c28a8c26d0b65453e2fb862c8d5b02542dd86ac896f12dc2ed514d806e077a8a5c0bf081a025233dc67b01292d861fa8b60a293034c20f80a8a28f1184819514581a6225e21080a89103220418f8896a28716ec21e51418d82197a89fd0b30d85419e0199066a27b056c0d0513b868e447a85ed0bd012944e612b90a4a26f034c89951358d861b3e38186cea267016c13080a887db01741f65131818a02a2896c033012a19d4380865f008e001c85346c5851a02a233cc0950cea19e438086ff0cbe1b14896838287e301741f8512f807e098c054512b83120144895512d8012011a895c0db058642fa894c02d00d9447605b84112239419e14090672149449e2048033068e0e8c1c251258db210f2891c44b015129de17d848914ed19fe33f8094a243025433a87010cbe011a88fc55d07ad44761d486578066195a88dc67501291ab63568280a14f429c0ef50afa15e025288cc2fb0649445e19e8280a17b42f40f150af8cf61aee37c86ba8ca7005404a90af0ca5445637486aaa227037c0905111814e115a090c03d0241442e0c480512215443e0db824aa21b037c87446cb8d7e1b2a885c3250282442635e91078dd21a42882c677012942c617d809521620502822c095087e411433a5103a1b619b210cc2fb043144061328336a1ff014c10c50fd8df21aa287dc6e10d7e19ca87cc6ab0dd219c203cc057018a092403c50f788be127c23850f58cfa0252879c1250565419614b82b28d471a8c832827ca1af06b486b90a4a1e3150c30a50b9818642e2877c297060143b621180a8a1d7030432e50e9807a0b4c08f50e7852e0ac2872c21b21c7025485786a4a1c31c0435150df835a14940f250dd8dfe1a6a86dc6ff0cc542fe01a8095217e047286cc0d10351431635290c504fd19ae381866aa147428c13f50cb80a600dc0d690cb21af086c86ac69921a71c0c35250bda17a1a6a85dc03721951a5e0bf815f012a01ac33a87010cd1197602b80788ca31a5c34f86510cba197c36490baa1a319e404a4657812a19d433c86510cae197c36290bba176011a867c6ff0d89433601e82d30245432e0d681dea1930d1c2448388a18f02a400f8120a18b1c0c35750c380ba107405450c18dfe1a0a85fc683217b1bfc33c46b58cba1ad285dc009070942e602b817300f142de37c868ea15b42b434b50b58e021a5a859c7030d151b0638086c0a1631a2c857c7030ced055602c81548d0b1a1437c869ca15b1c0432f46818e061a0282dc05d20b542ae32e869ea15313bc2af50a78d3e025432e867c82b301640ac50a5835a07720acc0e702b1428e04a86ad8d5a1c0433a50a18bda18b284fc5f50c59427602c8158a13710ac27450998bda185284bc5530c2507060df81c10bd1425609e8164a12717b4317509184ee0cfa847c29b0579423619b908b814e139a844c1bb0055421e2fc862ea10b046c165508381de03b42f4508186220c4c1548232a0ff17a483ec025004e142283dc1c504da08ca83cc26b046111661348232889f113c04e8458a0ef17e418f82c8a0eb123c839c45d08dd41c6013836ea0df06e4836c1b7062941ae188831500b606dc1358232a08310ac2704b698572038c0844b6786a241025b1c05d084a0d441f84b6196c22d8c2a0854d16d12d8e5b5854316cd2d865b28b630a8e2d82679d06b19e60e84670506b99ca33dc1d28cdea0d309fc833c69720cb1c0435641a3813a068a672c3ab073e33921c9c0410725418e01d80c900951b1e36390618df21a1282fc0a1014a00aa0ddc1b9037617a282ec041084a0e4a82dc42707e1416615d8108a0af10bc054505581ca11b2829c6030c45414606481a2a09f0324826c03b078a012a825c0df021541262108456a08f033c14850458e021b62821c2670b61410602e842507d140fe21084e4a07301741a59038a07b107c02083b506920e5281dc03b019a0f0c025503987fa10741f45037883e0ef41c95035839e00aa819c3cf097140c61368234a05f06f4118502d879e158a815c3cf097d40a62f884990c2d409e0778152a04b2e042488bb4a04717cc30b502188ca119c015501f8c2e40762e982b0a03709ec2e1501985320c6c17f5017837a09a40fa5015942a12544fb501384f608fa808c43916b9) (ReplayFast.packedGroup 6 0x11c1ce8398802b00dc0ee869d2156418433290f5023a101c0238015073a0dec1a290c885d7077c0d682510d0e025415f82eb1a7608f435bc21b0d4e437481b42eb835a0944175821f04360bec11e8d7a8d0f077c04a82bf0d6e1a1c85e8cb521723adc0988dd50256444c718437d880e145c1ce837d07323d72865c45f0bb614847b350c987263d7285ec1df0d0e025485c90bd19a23b6409581311c9a444c6f550bd835a094415f90370d32434c10f82fb19061a2e73c8131025636dc8898e0e8d0f077c04a82bf0d6e077c04a82bf0d121a2c3434f2181b219da345c1ad04a240dc34c90d3043e0bec34546b79ef63a347a1825905f606b4341c21f05d71a9c86e81dc85c70b8c2f082ea83bf025415f8e831e423c0c78582fb04b2077c6aa823d0162087435491150d7619c4824833d1d663c4c1038ca5005a0e0403441df9d063c840c48f0304b20bec7858095057e015c13e8ca503be38a401e90b91d660cf419281310d6e373c86980df043e08740d58011047600ac885815b00fe1a0c15d8f12a173030c0d4437983220de2351c24f0d45429e01b90a6a15f00dc85e4697815e1a5a852c0552239419e12890668ca300e4328467784b219da10cc053043141ee1299116a0f3015488f505d80aa44ea828c25d2255339601c90de8e03104c86446ff8082452237ec04f22511bee12b90ca8df30eb467240478066011a0a0c0510281077601b81dc80db013c036421b80a6086a0a1c0510285051e0288146870b00e41c24069809e01a21e9c05507a50e0e01c8382871300e41c4438780720e1a0a2c0510289078601b81e083cb00dc0f241e3806e078a08ec03502390f4602a83d087ab01541ea406b809e01aa037c04f00dd087e029821e87af01541eb421d80a60872378c6ff0de11bce380911a8d9b1c0436646bf8d7e1bf2375c6bf0de51ba635f86ea8dc31afc37046e78dd21bea32dc6f90dcd005632d80148cb3196400a504985f6062412c8324a06f00dc89c502f80b641ea22cc05b08b1409e02d9078a02f010481b4fd781a241221f4c05d07d101fe02b807e80fb015c03e43eb80ba0faa1f7c05d07dd07d601f81f48473016c11c423180b608c2119c05b046508d602d82349f97016c817423780b608da1cac0410729012e01d804a80f7015c03d4f7f80b2409a0a9c05902a5054602c815082af01640ab439780820e5a1ccc04107313a7e1a8905c945700fc80b46a38d46086a4e6c5fd0bb51c0e282802a8d7b037c08f46b98806114a08fc03d023d025609180948d5f08f46b846ab81ae037c33b86a58d4a057c0ae8d128d4b352c0b08dc48d37037c82c468f84361aac3748671227a01a2091c03d024519de029818905f627340a04095812a19dc345c2071f2919de33b8e8d1e163d0c71b805103120bec06d825d035a0b0c10f86a50d561c0c37486b70d2244640a0819902b6414475e467784fa19dc344c2071e9519de33b8687840e3a5233bc1ad00a6094c17d821f0d4e1bfc34d803704a64294103915884fb081c789409584fa02546688e4d0256049c33b8ed88d0700a401381d906da043a33bc3291bd519d60288a2a812b09f404a8f0b1e06329474181df1c51198e31284e28703056c0d241df81b6062417d805304a6077c0a0815b02563acc06181a086f30de485f811d09ae1a1c8ae832a86f3135426990af0655077e029868f0df21aa410e812b024e08ec75990b91b9d025613e803704ba0de48ac82c31c1e38dc6368e3100a2062405b82fb035a087c35386a50d561bfc38186e90d3619dc35b869103be025428b8407070212c43318e5f0cea386c19e83270cfb189427246758312030c0d0805102b605cc0a080d91b45198e05b80952296105c72d8655a07a394a1c0c051028e051406b80d902b641646d1437984ba00dc1bc8c831d0e383c02981ad0256429473c869b024e1bfc6db86a7217208ec10d437984ba00dc02886631c6232d40958eb7024e3754194c173034909f61bc832904fa3c2c7818ca51d063554129805305f602dc016823d043a1aac374867100d2056c0af838084fb0b0c13e8e0e86530de486a83790d1201441948f0b1e0632947148d5504a60bec05b802d047a087435586e90ce201a4095815b0703069475943298312014401b825d065232ec7a18e371ad60bec0d680db015a00b410f86a70d4a1bfc38186550d3619dc00a81e5012a0d141c08517080e3dfc1cdc04107350ca612e803700a20ca4331c2fb035a087c35386ff0d364292194c25d031201442588e31196a358405b867d016e04bc7b1812b1d6e00b47b286631eca0ca412e8037031201440d2815b0cea44ac2038417081a3d747b0864b01a20eec22b467589a6025433a864b0e0228cc334827b00d1198e05b86628cfb1a2c270432981b6097401b818900a21abc19486b90d7a1bfc37486830cfa047426980948d5f097426b84d52255198e12e86632256135c51b466389aa28da1bccf211ef63a7c7ab8cd11c9a35ec01b825100a206b405b818701b600b411e821b21961a9c35285170dfe1c0c32a86630cee1abc00a8047012a09fc1bc84371f9640f47eb4689a2c21a2486ace831d1a34ec743803704ba013c11e90d68d134584028818922be0624028825d0d123d0c71b82fb035a036c515c147139b43f410f468b806e101c215842f217a)) (q (ReplayFast.packedGroup 6 0x134c86f910d0256398488680c70cda1bec28b85230ca919b611d866c8d071a0c0618207002a447488d86830186447485e80152252134a895c349072544a605590df221a04dc0958e5b1cba44a487ec23b057611fc086802501ca038c0ec85150bd20b5487e5129835a1a6c2de8e60a24b0d241b7511f80520dc288ec37b1cf11a0e103801521aa1a0c88dcc83026236dc886812b1c1d446614c83008d07435485e80150d06134a88bc00907051a0e86f910d0d0604ac7304683a21a05fc05d81ad006e093c02980570256396c1d785bd0d3608ec03e83f31c52101c205840f1ca61a0c73150df826204ac8668da2a1ab081c00a837b190639e41948db7219a049c707506984a214742dc9069229942f60ef8e829ebb122408e4e298de644926e7c2730b6133c60e4802a8a43077c1bd8193009633c41de8521217933c61bd80bb02fe064c0ef81ad006e093c0298cf121ea4454290821a99e3012c01d805706f600547ae81331f5a3ebc20583bf1f41148611d8dce89a70dec0ef80151c52134c04d809d0182031c67480bb02fe06b401b824f00a6148435bd0f52156445486f4521a21a31b406d817f035a093c206840f19da33c43228521057e40dc096869919d642cc27484b1099e050c072847b0576056c087452186760be418a90d7053a0aac0ad810889a700540ef837b1c5244341038c6d017605fc0d68037049e014c0968ceb0a42443463680db049e0aec35b815b21fa0afc81b86990d3a42cc8308143023a12c42698ced0c7e138a35bc1ad0cba435411d82bf0d6d148687a90ab222a077410f82bf05f20aec290510b880e102c2078cdd19e21a0e0208682a1930eec270839306a6133a7aec4071bf2103c3418e009c53081c62a81251eb9373e0bb865c9b1315dc27c850703b119961a4839a86f7077c0d68053002a0c641bd80b70cca38a4332837b03be00540d4809b01a202dc0d6824f1b123eb46b8823d005a086c34d86a7222a436c338804708721bf26c4d10b016e06b41278053063244346e781ad006e014c6c48d27030e036c88b82f9066e0ccc15f9037215643d4206840f2192363288bc21f0d5242dc1c08140a21706b412791171ae208f488590e10435445e0d6824f220e442c6898127219a349a885c65f0cd202dc11e802d0dfa01a434d804702c210e46fc5107835a42d487090df83ba087c15f827ca19319146c7468f816e093c029823d005a1a3a862c17b034119961bd80b703be06b401b824f00a6005485c90df1b8a3b2c88691071c36026c04e80c7030e036c77590c5057e40dc34c90ab2166434c87a821b081a432411d8eef09d20aec33284b1221543168868e1b01b6061c0d68037049e014c862823b057619940ad911704fa087a88bc6a921a642dc8828141081a103c17c8eef1de6191419d50c5835a00dc127805304361a6c86985bb220a431419c5107a17200540ef837b21be37148868e1b025e441c776510b82b6050a883d10d1c36036c0c380b7035a00dc1278053220e0afc81b86990d3a42ac85990d320c243d410d811d080e08ec32e815b028612c426984e11ddd441e15d90fd8c420bda86fc1271c36433476550d7828243f410f50d585762da418a8520a1973bac864c40f218b103477986451ddd41060dd81d89f6742b481b4d55a1b6011a357c42d07310dee0ef81ad00a6005418c90410d5e352c11e80b106f51abe35780bf0162355462146af835a014c18c86af1b9e310a357c0c9040e012c7d98fad077a1abc85ecf630df53ece35781ad0d3616f47d95041a17232441038eca9ec73ecc2918fa09ebb43346364eb38816429a746c0ab035138a66a58dcf847a0dea6aad03b1b111ae613986a3885a02a234dc24f218a086a344c64509cd1a1e01280e9057a0762341c273015109f617c833283bf077c759801504fa329478981311b9e44340958e288d03031c336c40300f91996088810900fe00941b681d88cc3031c35c452185ee10de324833484ff01a487c821a83bf00540ef827f1b9e09f465281271e264334714427f9e263554058823d049e014c88682071c52329401a8187005a06a40688f31034a056c034866d0cd219c486d86f30d6a011c21b827e86f70d0435141df83be00541bd8f1288670d3c1a685e886fb062c379437b85a60ca47148dcf040e049c65242eb84e618f419c41df84fa32940ef83291b9d077e09381231c51025614a82b0802b02540ef80151d1a3d0c7bd81ad04b20bec15f868281ff058479040158d0e00541758f4b1d6e081c65a812b026238c46ea80df057605e40844015812a077c1758e870d0e358400a8f570d1232d47a5802d016206240288251006e03fc34c90ab0cd6199487a8047080e0e741bd806b07e610cc7b081b181a211420d7c43907ed03fe0c48251057e07740f18011036206bc1bd80ff2226375207fc02d01620144128803706fa441434090b30282050c09a90e701fe12ce22f846e86fb00b4058837d0cbe19848ab86810282050c87390cb01fd0df61be804686f7056c0b0869b1ba900567ab82e31c620afc1038cb5005a02c41288127025e37547b1801503c642ac3328047073a0d1623f84a6802b0afc05882510312014406d8207196a00b400a81af0362145c0d28f6702b6147429185211ed23d7421683450d1a050c25890411eca12cc2ed4345a1b6) (ReplayFast.packedGroup 6 0x3bb435b869b080e106c37f83bb1de6008c2e4839522720a42338d113084209947b18671026e04ac72e86b70cc6191473184192192394a338ce1b22b604bc776842109ce1914779841921923b8a167c0151c623ed48b080dd01fe0b3c338468f9db20bec10f86a721ba3c2a338d1131d6e034c12b81ad006e1aac17d90e3043e101c88a86710d1e04dc0958e5d1cbe106c20b8e631ca6099c2e486ff0776015c2298d2707e600b40af806a8d1f0bec12b81ad006e014c70d913d1ddd0b3e8b080151c623ed406e82cf01fd0c9e2838702859f444c2108eb704ae06b435582fb043e1aa485b86bb059e198c31283270332051433ac4b109c1198e21084e6859f06b412b82fb043e1aa435d8e1b01b60b0c33a832b0962198a06ec0dd01fe0b3c88982651ec61a3c09591590d6d1a3e1328df90d6d0b3e07f911301ba095c0d68f6322b60994347812b1c7e37f43228339066e0b3c18a468f880e3d8c1328e1b2196036c19b84e905f2380206ec0dd01fd19f601380e301ca0e6c1bcc5270a5a17a206ed1131d6e095c0d6803700a61aac17d90e301ba456406d812b058619d41bc8eee81bb06b412b86ab05f6087c35490b71d6e00dc87184d10d1e19f40cc8677028a037425c467d835a095c17d821f0d521aec2038e1b01b60b0c33a832b096219f2355ced902563932347c257035a00dc17d90e3043e101c35490b70d760c9c31284e90962051c0a284cf01ae056c231810a81ff368c6ef86ab219a095c0d680371d6e37ac871840705f6034c6d1803d0d1e04c407f8d4b2262015c77780a90836099c779468f9d6e37ac871840705f6368c6e281371bf644c46f783bb0d1d44c609084e101ae380625886748d5700dc0d682571bbe368c8668eb71bd61aac8714df99dd6103477746ab880e368c01e86ab026203fc7758d4b081e015c0628ef304ce02a2355c4071b4600f46fc840f1c020484133801f22621aaa6efcddf02623b2a6f5cdeb02623b626d1d1631c3604c46d15163824e04ac6e251619d6600528afc5172079440e0d6825705f6087c35390dd2205396e28485e89bfb396c2078e629bdf37ac6fe8def0312105c871515b84ca1ada8acce5b081a397a881c2c3206d415e0d6825705f6087c35486bb01b60b0c33b819920913c86648817f18aa440c09290571e411a6e7788ee31dde148c0c5869aa297377c76581331f5d45261328290a27b036c16183790ce944ee102801499d333a41048fac86ab0d541a985e8a163014c12c90b0a1c7014c12c82fb21c542b6856914ca27308ec28b86faa25345647ca511d889e01dc148511b88660dba885c41f07293c866688f2118a9440e62a815d19213d2e1018f4aa1fb42b40ee50df881a1bca86bc2bf02454356881806aa17b171c1484fb59f6a005282bcc6d198644347c28c5505f2036486b4fb5840a080c6614f8584ca0b4c1994f758b2215d27b2c5c905213d8e0bf81871c353d8607483148d6f095c0d68053006e1ada641cc8304123a527a1c20519213c2e81b8f03857e047a75ec03d01513ade0c4817f1db13ace06781a89d5313b42884e87814e114271bc15b00f138c678982030029383e17d81890281376619b8dd5867235c615183149ad709948a24cbb8b6216bc65ac4ff0aed0ca62c980a8802b0ca400a8f748d37105c853468f8242009c1c94015865200547a5468388660dca269c42f09a5195617082dd0bd11486215839a886b094428e85b90b0d0dee139905684ff10ac1cc41df89f215da00ac3291d2a077c0d68251002a08f410d91150ce202c4029803706520dec0bf815f21ea09fc0378cc320763eb421a869a802b0ca474a83291ae20dec1948015198604c40958ddf222638fa1dec34908560e4a00ac05706f605fc05d81df04a20ca400a80c10096148432a803b00a600dc71f80df023e0afc81b90ab21ea101c05482731f6a103c20c8fad077a3e8232ac1ad00a604b47d783bf078e3d8c7d08eb31f59134e3228dce8653005419484d31e161a0c75e82070caa32ea341cf43035a095c6b5820719761a0c6ec910d1c6e04bc7c281a502b643f413f4683824e433471b427f805a02b413f44d3865200540ef825109a61a3c7438d3b035a1a0c6db910d1c1e081c0958c828d0702ec0b1802f0d051a3e65a868f026204ac6ea910d1c611a3e12881ad1d5200b43474ea98262344c886812b1a4d3a0e20f912a996b3a0c1038cb49d073a0c75b82071d513ade0d6817f00a202ec0c98251006e0494096820718863154675823d02be086c8699115057611fc8828671021a01bc00f802707e60dbc1e080d5221633a2754cc4318da00bc8868c549d0706b4128868f040e310a347c0bb02be1a0e11e827e89a7077c128832909a63a1c69d8e79035a08f4058821b0d4e445486d8671040e320c01680470dfa1a6c21c868f01a23aa2269c1df04a200dc194801506f6358475b80b1040e32d42698051030e43646b0802d1ec23a0c379865f0d06011a741c407081e10347b486891ec9134e8668e3083bf3a0c0ef8f028653005410384d319760ca432a8ebc9ecf107c1c94655826204ac6ec910d1c6d0ca686683291c6e049c6ec44d3840e00542698cb50caa37548868e31065204ac75b4e61899e13a2341c3af1ecd19b614b82fe8cab43340938e3089a7081c00a90d522361a0c86a90bd002a))) (q (q (ReplayFast.packedGroup 6 0x10401f85170b623cb68078f3d1e5a146c79f500fa01e3ff428e8ffea01f148c292900e9e6b010401f900b1fe2148c79a5223814a028c020803f0c0614ec29e864d02a94886051803f007a0b8c30282e905460cda90fc31f210d48760a68176a437010401f85970a79486601f803d05360ba290bc4f70a7548562b6856f0a69484e1288702a4230944853520f8ca24532906c2a30621482e12f914c9aab10ec6aa86dca41303040255207a0be0e52902c42d0729472e02e805b0af615748e587a50f46480e27f8578a40302740d451ff8b3e13fc29a51fd813a026c32285b2a3f70d2c1f450f981b205840a1466f87a6161c37386d480d30bec11e80690282001400890f880d31a4485b91150cde08640038068a3f312d40a350f9849e43e208ec18701b604728fbc035031e43d28fac3590bd147ce2628b66a3e3095c0f251ef86e20dd423f83c8a3db03ac08f51eb831a04728d8d1b10b0d47a6214856906b20faa8f3c12105d9431e01e90c682d7019c0b551e58bde184a8f1c54d213147862e88470a3bf154428651dd8a9a476e28785cf0c2947662f68612a3af175428851d589f2088c2b94f0b9e160aca8e9c57d09e2157a8e8c0770495473e1af802aa39b0c7c1a04cb580ba016c65a50ada15a011a8e5c05d00b6160c2ba87a4a39317f427885daa38f0a641919188a38b017402c84cc908f207426a8846a387046c72251c18a9a18528dfc323223946f62bd862c9b6336fc6d8815f1a1934c66d7919105f634c28ddc5f30c2946e6814880aa3670a548d951b7852a0aca8dac05700b205ea8d9c0f7056546c637390f49a63015c02c8d31232146be277850e9b5f016c6d791af02be05846de51af9b5e015c02d8d0902ba350a6cbc05d00b2365a8d6d1ad01f203dc3aa51ad8e1603ec38a50858bfe42128d5c45d092611c28d4c17b234f03cc1594e6f89de084c1e785649b5b015c02c81789b2f118c2674d319a620b0c6cb8e0b02c6347a698c05700b239bc6d681631a61469610983049b5f015c02d80591a6639c40b18daea347468c3c6831d0eed468e18d91a186461f328cfc02d0d37104434d519d80ba016c7ba519180ae016473ace75231f463c6e081611a8d39d68c88e74a337015c02c8e731a6a058c6d8519988ae10128cbc57f1d45465600f811ea327117c23851919b66058c69b518f82ba057c687518d82c235328c5c583213d462610982fe8387070c0e285e8a30f0aa42f481c506294616029824f21e944d62088347071244d41eb518381a611528c0c415068e14941c4517f80aa104c379517d84ba0644868517b861605428bcc0cf015145de130824722eb06dc11851738aa2153459b4b2f8a8e152c2a18b2ea2e313bc288516f84f60cfa8b6cd17025e3402166c0d101863452163c2c70ba60b328b5c4b507a143e611e806921f243fa8b4c53103e9459e0c380db02811b1e20a855d04b602cc1fa806b0cd2438436683d307aa002c00986c7027e087a8b2c05b04d602a28b1c0ed2139458663b855d18d94576280915b8c1617a28acc4190a360e128a5c0e7023d3e162128f84a2830c2c1358332a27b0c2c813513b80ce0fea89cc561063208341875131818a01f288ec2130afe3d6a886c07702f9441e276850ea19703840a850c98afe18b282bc2f105cd412613583389f6b10bc2d84f8586a20e527b1c5d70a213d86063807c9e9710047a1c34b06dd3c8623184809e17175c2864ef3853a0c52260c4d509813bc618e83029bf3013c0298df89ddf01dc776c14d02f53bae2f68dfa9db313443154ecb852a0c7c1654eb7869a0dba750c1cb00553a3611483149cc712442384e5d8afe158a729c4f90ae139361f084c89c7f05342654e3785260aca718c5ed0c2d384613583369c1b11c42e886169c03118c26446c5850a1b126fec5f10c2d37ee24686169bf309ec120416981fa05a26f7c4910c2d37ae11485729bbf08a41874dc5852e0c126d1c1b7046533a62f58616990713bc2b24c4388be12fa381c0370d92433c85590d1001a4532363c055082a1bca355c349076e0e4a195c2fb06551a9e35581870d4d1aae3558e0d031e3a82355c18d0312064470846a783160624728469b868e0ea4347c3852282011a345c0d1112d19de01a84890e021b1c08e467189fe15c2192c253067a43d48ae8324859f099c2e484230b5906760738150832f027404d8dcf02ab13fc2d740ff81da0a740a840dd82a2055407784c8802b00547a580151c62037405580ff016a02e405681a91dd6352c7658e7904ae06b40cb819d1c36443406f868e833b04bc77691031db2099477885cb0c420a44327823b0c7a1bec28e8ef2832f39e46d18dc5032e3b648748f611f09065e06c8e370ced03fe00a8c8301fe03747188015059e19c40cb913b1985065e0558257035a082464880af033a065c621868b18da443406f8cd105f6087c35486bb1e064122345c209025a415c6758cd104ca0f0445085cb223919c612b81ad1e42082433883c7229519c6055804a859f037400a82cf017a33a2167c0151e8603fe74680dd9f6a458434591611f6a38c400a80ff01ba0b3c33891131ec6099406982570d3604dc0958e5d1cbe441c35b8669080e106c20b8e631ca6172437f83bb0522114c02b823b07e61bf4693469b9ec609940698257035a014c70d8eef025e) (ReplayFast.packedGroup 6 0x19460b180af00d514f60188041007600f4635923d024a323a1d2c2bf215d00c61d2839d014a026400e8c5300620dbc23f853d07460ea42288e028a7b00ec1ce801d06de11fc05280990ca2114462b4031988a0e941ce8ce10076314c29e803d0062122462483a91b5100c665e853d18a60e7462583a918960fcc20b80a5013200fc01e8e031ba236a41fe840308ae063c6ff8d1b068e00c48c08e08806302b402a803f1ba2028c018801b0d86433c367866b21a20f4c37e82570ab608ec1198dd6989700ec1f98417007e00f4018801918ae312462783fd080631541a38c5d0a461c0436186cf07a212c425a8c4b02a648f40be4cbd98a600ec1d183a118b9314e020803b197a33ac6f88df718a533ae62283a5073a338623f84ab8c4212aa66fc581063e427a65ec39d074a14f426880a50132115c22883fd094e11e42648805103213543258842988b0e740528099007e00ec622923908ad32a66288ddd07463782622c03b188a32a47118cc4995331141d18da6988b00ec0208cc11bea3e8a1d2c3a50a7a337c6228ca9197a0e74052809908a20fcc01f803d0062006467583a91c0a3e3479d8e6907fa100c05b8251031e400c6708d9299d732f41ce80a5013211441f98041007e00f401880191be63e0472a8f2b016e063c12883fd08063fa46c18ce1a2fe00b4334806b02b6416265ec39d1ccd32a691d8c4599be14f41ce8e67073a029404c8451008200fc01e803b006232f46708c711952105c0c78cfb0a460ff42018ceb188a1c04058921299bf0e941ce80a50132172c22b43a5808200ec80386f9074a3fcc66f43a5874a0e9c67b5007a436401c7f9521b808200ec6798cfaa41b06b485350bb874e401e1d483a3200d403e12b90ba9fe701047034fef829a4832711c3a91f7537d61d78fa88a7b486c29e8df507460ea47119241105537d62e4883d00763fbc415854b1bea33ea7f7c5c9107a0e740528099008200ec4029223092a139c67d900f08ae33ca711c37f100914f62e4883d0a7a01047f79243248e10c42e4883d008200ec3fc849b1c463fca921c5c9107a0e7492487f9093612941ce85c9107a01047fc92430a9620aa924c53d0b9220f47f78041248f11fc1b688270aa237d47fc523f8ba60aca6fac5c91bea20f27f7c39d014a0264020803b003a11441b7847f247e3fbc7038cdea47f0e74052809908a200741b7847f008200ec7f9ce0719c13fbe020803b0df1381e70383ad075e3fe2703cfef07623fca29ec0410076381c629853d1be237de1d78df68a7b381c29e4df5892a201229ec0411bea0e7405280991bee172441e84570a9614f44154e07873a029404c803f248e0e8c1d48e031ba2381c22b923f10561494704c5c51c11491e01d839d0b92399c2568c589093152c2a888488d2f014434b52458d9e1a62920c39d014a02641d3900724824032921c0a5013201047fb8fef248314f422b523f814a14f680784e68a7314f42ee8538a47b02640d4523b808248ec1d883a71f5148ee7d283a91f8148e62e5820a9e933d2411e8f729a9348e473b81611a9148e60b1815d1a7148d6020803d1c32049c6e1522d8bda18aa910c3e10ae1486e1ce85c90959403e303921a9c470e742524e13868e0f426d3c041007633041d08cca8ca3010401d8c5d0742314a2e4d00f245a1724402811b0ca2128c3bc877b85e6192491046518b92201408d9235024e02640d4900f091a00642398da70ef5172691a922d013206a4807848d0b9219443ec813109461fe4402847388ba11ca328c0b9014a010401f803d1c3e388470c8e1309ce102c29186510d1e388c8a6468f8026001c3474e2384be097471186451c2d48d6052803d007648d479a8c72a46b48d491bc11b100948d691680990352403c00c87d90efe128c6d3d219021a0bcc6d3522d8b92029479a922ca467010401e803b18ea0e846355231808200ec64c83a1191d369e01e803b1b4d48be2fb862e822b045c08a8652a45b010401d922d1ffa0ebc671522d87460e8467e522b87463e9a914c0fb08ed403e91585c92452403c020803b19f20e8c7fb52298b9210c491487d8a45717242188e672453010401d83c8a433181417892188b93403c2e45227814a139a733c805092e1f622e4c5c9244e00f47338805244602640d4812b1df1489e2e48805244e488c01e8099035204dc70f5227900a17240979222a44b192419c5223808200f401d8cf918e6121c67141558a76055429e500f814a3cd632484e69c5b331c0968c668b93029432484e70b91369e4068da718a200f401d8dc9824a319a6d3c03d101a00ec645480d901a04ac0988d9e901b36fc0938e148b9318842e480a501323ee432684568f0b04ac76845c98c92029404c84a309ce172440681a90f09203605284e70032369c08682f11019369e01e803b1b4e31cc0928c5a9b4f00f46e481311b4d203605284e71c5a028c01e801906721dfc4068dc9026248946d3480d807a00ec63982c319ad1e1601e803b192e372470f45c9901a192405284e71c5a010401f803b2442488c3c28f35201e17241054f3d999239140938de48f0b0294273803d0f09203632480a509ce00f479e86212442488c3c2c785238620326e4c0990032049c09581a91b92489617a810c9c5b026401f803d007632ac716812b03523ad279ec0a50146)) (q (ReplayFast.packedGroup 6 0x17b430b8491133526661e5820d12da270c4e289991c614a46173926581ce054a4b6d26516c608341e5896d1702158c2b2857b0afa13ac9488b7c92db49945b1820d079625b446a85630aca15ec2be84eb252223424b6c3cb041a49944b680fd0aca175423a4fb181a2115a4b6d26516c608341e5929512da262c2b185650af615f42759291130d25b64b685eb1bdf37bc4c9496d879608345b1896d1f62191c18c832f129e26c42f9833f0ac616e430a496d92da158c2b2857b0afa13ac9488968a52b15942b184eb09e215ec4df92918c0e14d2932cb7f11a649944d7524f8ace4a0c927528b885216ba460c491118149ee22f84b909aa2f124ccc4911331493e10683cb249e4952939d23f0c293ec610683cb1f61159e941830516c608341e5864924f610a49489293251649cc9498e5d0ace300a939c3cb24e54a2e4d7928b16fd4a4e27b9286a523192410683cb24b22dfc6068bd308be4a3e25c928d89aa2eca945c8d317a603f422f8474971f2e3c5cb5289848e082a943c6030a692e3e2c08b8ea4e730449398c06966f15fc2c18b36a50b15fc2c18c02972315fc2c18b90a50749f493d5281946249fe26a921ea4fb10a42218b398516173237ccb390df12fbe26a8bb091cb2fbc22f88e4a4f70c1493cc34b07e149de2a89098a4cb2f4c6058bb308be4992777c45d24c92f1e64189aa860b2f1c1824a959906158c54b857d15292f1e02e83dd1dde2f1c265846b16792f1e77783dd02962f1a777c14d1dde132c93ac0e5021926262be8b94904f26244c78e5d13150c16182882694f70c7453d52738afa158a938d1d90c2617c44cf482787ba132c413846b178f017459ec1b724d9239647280fd178d2cd659a8b3ca4df2a3418e8c0ca4db08e4935c0a3005549a63368a8c904f132c2358826a4cf12446fe526581fa398a5e3cbc71cc630d2413c225041a209a92fc0fd236d209e02e83dd00560f2c018925f104d498e6ed8de90c52379292dc5d508dd1c6e2c0909e860b04ec10683cb24b60c14930871b1b8a15949288a6e860b0f2c1068959135e15942eb8304a4c33714546525b87ba017492d925d0062497e1b487d8a4bb08940a7802aa4b708940a783dd041a01741e58827005549666418bfb1cba2ffa92bc20d24ab0f2c91d524fa49e494e641856516f6233c928c5d72499493e5fc8c0b23ba3022413c8311906209a926c0fd0565492e2758564a49303f415a45678b0613c42b35247863a0d023a7c0310e9d490e6e28aa28f9f00c43e75241837a09a411c523d877614e24b5c09b047200940a8495d81fa11da4adc95b12ba25aa91dc9ab190626ba38dcdc5113105a63ad871b02d21fe28bdc26b22f60064054523988e248d62ec82b2a46738c447249c784da16ba4adc5650bae13bc182895a92bb257477889c49387272c4e38e5d1385355605c8d548cdf1054337406984a601a2858c1892161438e0c490e28d0f037c34352318a8614f28bec03722f919de0c7867686570964195467d885a19f2833c0b720cd488e2f28310a3f3062c8fc51738a8645ca90dc26522f1130623084c08433096410c507b817641ea83cc41520f14176208905c99cb096c672470180721c02328c02f0ca1484e0738120a41f1504883516984e245a2905c29d061d40be2b5902e9f9709a47e54fe99fd201f28f8c34b07d5463611980a707d546062928dfea2ff175425f50e9829a133285dc14d200f132c2f383149fe701440298dc49fd3026c04e823300520faa7d8c57b0ac53e362178f8184da02a27a7c42b0d5539ee0a68d3c9cdb0a8c1724e6581f646aa717c54d0c311a3e2fb862a83c31a3c0f04e238bca14ea704c5e705d1381e14e83109c0710a4136856d0b5937fe347920e9bef06b48f84df58506076262bcc57231a39ea6f9c80d198d37c62fd85f10bee30c26ebc4d5228d37462a785490aa630626d3cb35167615f45a04b358b0215fc59a4d938c1633ce27b853496732ce46794cf7862a091c83546f9967233dc37c8cfa967342ec7034b2f8a82153c2a68b38965b2cc45978b2c9b07030403d4d3d88c6132a695c5e9086633ae281802a99130c5419d4459837a1162629c0ef098e4272627c427098a1392625c0e721d1311628283df0ae1215e55c849115bd16ae0da81f48b5316a405385aa9093014406d81870ca51c8e2498499170514f62f78614895714949054031807a00ec255853d00621c8c91e8c608e470ea401e923d1c4100c601e84ab0a7a00c4079839d0326215c1d183a9109205f4732803d014a0264020803f08ae17146958e2f1cda14e40b185250e4521261ce8c4b1091215e01884ab007a00ec42b8c3b02c6064c079817d0e35215e01d84ab007a313c9198c6e909300f41d183a91cc912ae675839d18a6311429e8031014a026401f803b1a7a049c6c184ab0c42364c91e8c891926148c42b884906da11426c9c127073a010401f8539014a026401d923d1926171422b4d83807648f464c4d3d824a00c2675c031024a14f41d1923d246133862c78538997b13140a94c6b857e450262bc16302ba34f2629c031024e00c40948c5298ab192c2734c53806200ec092923d1929312e052809918951bf67e38fb10aba3d3a29ed23d0a790d0e13d83428a7b00c437e80f3246a14f2627c0a501320e74625c40308a11bf629e81310061) (q (ReplayFast.packedGroup 6 0x83492c91a917f949664678bfd24ab03f4706515d854645722b1c3050ac62ce620e91f08ac70f2c1068b390af6158c4d7524d86a210941f5524b8bce0c428d4c4911766320c5d74dd5829a132c803846b06ae08945e3d05f07d50c1618290bb02d12a560a98dd4951b17b42fc8a3491d3124445f43ffa04625320b4c30502d20c4c18a82a307fe0bac3258339050a17320b4c16902a6009c93e83f090c300c43ec4169860a401c09d886111d2017c0b448e98516092a1ffc3ff0b96092a430c05d060a401c0a783dd0fbb071c015466da562218229fc60d0bd107161b384ad249a23a410683cb038a496454689ae838b49343ee88e9104e49045b1820d079607142ef85e30c8e14fc18c91a9178e19b454a51a9a4d226ba0e2c64916f2209c9208b63041a01741e58481069603cc93681c512da49548d49065152923a63ee88e9003a089403b924b24c3017481084810696040c015524b80ba0d2c23f802b029205ea474c36d11d12cf626a84b891d32cf447482250fba083492692610c9e017400e902107960d2c01582ab062218e49255261844a01743ee801d20422cf4474820d0796498430d92570556492e92585e8a4c3089402e801d0696498401552438aa64262785c5f709aa18ba59ecb3d23a62cf492188e9044a01743ee801d204208845b186490c364a2c92b82ab062217a483e929706712cf692188e9044a01743ee801d041a0f2c1b3834b07e200ac2149261167a193c4cc8f0aa4c30aac18882210c920ce491dc60505e6188a785d23b1e1649768118a30a4af01741a5802aa49b1f741fe834b07e210a459c52438c9a192c52451d386ce12b28bdc4290b9929261b38a48967b302c581cb87164923a611287dd003a0174810836d0fba474c1128b3d06160c3409d822116c608341e5917b0c9e23a4214863523ea0fc2474c9990c8e181c0fa88e91605454e02e84810696454a8e9d17b167a1f748e94f0b91c62cfc60f8c330a9e03dc78551d38616193c1a583f10852191c30391a997f2302c9188c00967b1f74106836d0c962cf41e58c8302762f3c5d784c117fd2cf6325813b07962cf28bdc30d02761f7410683cb0c92054c07084810c3617a42758565167b2ecc5e984c1181925ae025820a92b7038408447dd88c6132c3ee896b027608341e5836d12b649846418dc5151129266058bf9164a49dc606495b8796256a4b5c46309961f741ee805d12d6052c59e496b88c6132c3ee924102760f641ee820d00ba0f2c4b5917b0c92192c8d48025047209b41b683670c8e0e4c2f58607149146a63249241041a01741e5926d06ce070c1c9836d0bd6181c31a8a49a4aa29248d48dc5152946a65928617170f12545d94a499492490a3eec3dd041a01741e5925d06ce0db43ee4a0d80621f8a3d8c0310f611f763f08c8300621f723f0c0310fc1159e5a28c2f0a8a3092182c3050ace01dc5068b79213a4a625bcc025004e08e405383f0951b2a3456d926f0cd9292652485630aca320c2be84eb12da30625b9c58317b528362b38305254e2dcc506925700ee08341e5924d23522de25b9cb73141a08341e5924d190615942e792b896e74934506925700ee08341e58b8716e646a62b285d711d204ec8d44b8796c608341e586492536266452491d30aca13ac2e785d709de28fc60c860712da191c0ed8319059129266418c22941b29249578a0d249a2e1a506cb970a9a478c30a8b9b0be64a6c4cc8a0ca55f495c52492b517a5493e22480a8a49b0894731401d803a4932524d25714922f4c9278b7ea51f064c1a0524f88be0f2c9478c0c949301dc1e5864925362fb45cc899914920a5492782b2a54f0c142b38225041a0f2c731864b254e4abc95992bb16f64af61068c82a57717b41e58c832573185c95bc491175d4ad607d90f6a5670f2c958cc8317fd4abe1e58c83255b19345fe52ab9906309a5bccc8316f14a9e32592a716fd4aa609d8c42a54f4a8c952cc0d0bda271430b52a38c9a302a950c5d905614a7e2fc929d863e18b294dc0770852380c1f88607004e0d5c1ac9299061a17a294cc10d02f54a5e0f88538a52b009c0865257844a398c92b52838bda494624d8616a49f310c079813b02f5398e03b83631cc6493605283f0a2ff0d641f84999865e2662731c05d06c60fc4015809d029206a40bc4ba988ba2ea25b9cc8317be39745f14b0399062f7c2b185650afa13ac4b68bda933318243234827885209b441348e9a2fe15922b3c3050ace23a24b6c6070a7d23a60db8239014e49e2413c23900520fc22b3d283060a159c927896d041a0f2c41388e913322c0c72e856506d2173c5b98b0896072e6c2f6836916062dce2a98614960b151c30a4999973239745d048e9973e2e741b48b051c62239624a8b72904f209c94183050ace493c4b6820d0796266447488e51cba15942ea85d708de126c1b4924d115923964728bf38bda0da44e4861697e3151c84c49c989362c924e2c491176523a647483691c62126c59348e997e623a422f80fd1cc62f2a4ccc20d079626644e28e5d0aca494447549c597da238c22f80fd08e20da459f848f1789270e18c862c93332fc4473845f01fa11c41b48b43091e2f22413c3052506159c4b6820d0796209c1e5820d2506159c182924f12da270c4cc89c51cba15942e7836912fe126c84b49c59392) (ReplayFast.packedGroup 6 0xa1400e81c5060922d6151832d061d0c161ec805d06ce100443086c504950a1600e864b235222d414292b907964b2415184630c1645742f483eb0a06417a142c8b5003a0c1400e864b1cf60f2c46e891d190638c4106848d050a3c8418780f31c6d24765168e31052a123415980f31e412376926801d0c96118c73d83cb11ba42a464192310af60834142830f0bc2179429a8c0691bb29043e0d1b7123a408a182c3cb0c96493446e9007054646a4231805d0f821eec8548583060a2b623e0c2a308c601741e587c11fd20c14571500795d642a42bd91af0a864a5c57848dd8c9639ec46e85ed0c2e25be2468f2101e60ad248ec0f3091a120246ec2a307962ffc641820d061e0c6419f8277049601ec04e91f0916b26cc00e8e7b0c9626d448e88b512ce49341e590a9190615ec4b7820d050a4aec18748b58bda493432583cb1356253c18f88b52152320c4d6857b041a237414292cc923b0a8c00e864b2352118c02e83cb0eb626ac8549007060b182c8ae891c803b00741828b7ea0ef0c7c19f43058c9a0c127b1c2a30c0a17a2731c5e10a75237616481db0a710c1632583049153237419f4305860a22a420e927891530c1445490751cc62d8c957842906c60fc2731ce63003a0f2c83b4e63803a2e126eac339061d22a600e83051cc637544548b8297e70a8c18b48a997e6111c5c288a921312fce1e58b6317e642a42bd8b851c62426424688a90b9a14e40ff83c89cc700745bd4dd596c60f2c1f683ef014e10a41ab835916f62e0c5f9915d067214d42f092bd061d2fce9188b7c803b192c00e4bab88be11745d54be98dce1b2200ec64d003a0c145f4834b07de0f2c6068bd317e649ea5f4cbf9135e189e7b182b0803b19341828627003a2d8c1a583f108520fbc22192af17d20f2c6ea845f1fd22fbc25c4dd59fd22f425f4c34b07e22d8c21483ef08864abc053805d07962fa45fa8c3109e215941068c4302764b3a5f4cbe909360da45954be987962fa430b85cf0bde17cc2b292a9148d2fa65f485ef0c2d05a62c185f50c5500763138305003a05a41f78029246905a60b48305039a398a6b8c4d5175d1a460f88dd48c4f424418283cb0d2235c422f92ab17fa13bc8548c83041a12e4621862702764b142ed52aba2e24adc7184d71a2e22f3a348c3cb136a2f6434892ab041a02546218a4f027635c2348c45f0b6a0be45ff90a91906257412d80f50972310c20d818b02821a4437392310b154aa610682a325514b3e6ec9080a59b0a4c187527789222ee2706c0fb1c1942468489276a5974abc964cc131fd23012848d24921214b1e24683c8a5534aa418a52c585260c5295dc5e10bca14d254ac153152942461828b63079641d41a583f1088610a495789b51fd226b283ac34b07dd2a5654a8312860b192c1824b4b892a185a4e6c2951399158e2bd85cc860b0c1455c830516962dfc2b183fd07960ac42eb82930aca157c106857b061e173418c909096970c144c248a996f6154458043058c9a0c142b18b4b25320da495d88d920ea38c424d88a8a0eb22ac83a88c4a53346a41ec9298a5870a8c960c60b05d14aee924926d257603f42b18b4b06d2383495fc49109362c2a95dc05d0ac646a45a583dd0eb63a82951c4f72537182c94d527d898e17a25a5cb4b25462d2c93e52b9812a28d25a5cb4b0ac60f6418292b923524a6446952b99696158c18283d907964ae493792bd21754ae68d488cf2533053485d84cb0bce0c44135823300364a648b252ad8aca083481190bb10e14a660399298a4fb45c49564b4b8ac649244d78b4b0c9a26cc4a792a7204525be93e896ea54f12444c95007936a160c4d64b4ba3520f7402e83cb1356320c854820d200e131c15189b50eb6160c4d6860b123b33ac2f448c192ee15448d745638c96158a45ac5fd21e1158e2b190bb1182247445d88b5249a0f2c7f488b306960fac20e8429255d247618288c1254e24745a5806707960fe2953c8c1249a0f2c1a583eb083a10a49578b8520ef3fa45be48e3852a41da46ec2770b9923062b190bb249a4a9c95c834b07d6107421492af0c9a237447185ef0c9a238c4608616a573158c85d92a7249a0d2c1f5841d08524abc1e588d91fd22342959c57b253d4ac69578fe910f147d61ab91f4a55f14e40fb85cca54f49241829252a4db19344d9525391ea0f2c8c6c7f713013fa627885830abd215e42b8fe9029a4a626eac60b1cd9090e03382428ac70c142b18857804a009c8c647f780ce0fe22b1c34b07d606dc82f43058c9a0c12142c28506710c16325926d16fe0c146ea926d11620c149368563130a2e0c3fb8abf0bda185c42b8ab68fef37542da83cb03a61fdc3fdc29305611fde11d830f06320cfc1a08b850fee1fec9298b7b212606540cd824f2152106c85151e58a86479294dc1f10a7549b60e9926c850b026c142928b80f6092a93ec58312d149b61828dd524da234c93bd249135d49b6936917117f949b6936926f91d249a2936d24922e226aa934c6170ba211ba92cc3590a1148d60138f4300ba473a919c41d22f52f1e1a58bc68ac7074c2b151a988d6053c26545638c96158a4aed23508e9158e10683cb0ac62dec6418b7e8ac719342b1820d060a37541e59259190625748d488e3178a03f48d5495d9906257491988e2a4b3158c1828dd50796))))) (q (q (q (ReplayFast.packedGroup 6 0x281c5c28b0116ee2dfc1e785f3246a185a27dc7d109f64bfa981cb5d23322f5c8158c0aa5ff0a8c97f52f9a5f2320a980c17702f6030c03e52ff835e2d748cc8bd718164b86970902aa5fb117c81552f980520dba27dc7d125f206bc524860905464b9475b85e909f64b5297cd2fd035e4be497d52fd835e1f4497e92ff17090fde1e783f6a5ff2d245808b7716fe38c41e791e6a5fb42645c2515b89ee456a97dcb2b17b2126c25952f99be638c227ec4fd09f64b1a97bc36320de4b1a505c5f30bde282a97ac2950be60b22979c5e509fa320a978c10d21714bbe2f789c0a5332e845cc918b172546665eb913988be2e0a840c475170541b64d98977093626125e3ca07093627da3e8c1af0fa205345e3906d0c7e0c4418985e70556016c84084cea0db1f440d78bc7029a139c1ec84cf08d6029405083630056179c8364bc7a53243a23e8c1af06c60da45e3864b0fa21f8e02b805d012e02848cc47d18fa24b1c0db91388fa337cc01887d11bfa1f8a89cd2b7258e0c3c31c9138a5db0fc420252eb80b2005c9685139804a11b489c52e7a56e0c3a6f9cdf3257e123a96ac1b71ccf4b549634df396de2e0c24a8b00978f06bc1b484a525ce0bdc5e38019007600f404c8e67021a06a46f94bc7a59206bc1b48363256e4b1c01284fd08da17a430681b7036a0c3c5e382eb014e4ba61c98538a5cf0da443082a325ca4b8e1b192e2a5cb01640108c82a5c7072c963448f9652123c5db52d98a8e14f28efc5ed0be617bc52342cb82420b8a0d7c36b06ca06bc08391b5039e218496341af86da0dac8ef92d90c960b2c4d08981135e26c40d78976a3bf118c73d814d099e109c8ef52d986da0b2c96c52e1827641aa96fc4d520654b76278857d0ac1252e2f985f112954b6e29d853503de16ba96cc9a1132626044d78dd7136949c69699270a5af0e3429c52d5814608ca969c49913254aa64d08981205626ba4cdd029133525e62a9897889bf25dc2a989b085970b2c95484631cf6053426f91df099d4aa6165864925514b46188831300b64ada967c05900b60c4a954c36d06d60b2c32592a9255640b4965d2bd25614b2604b81a91b594b1e95b802b258b052464152aba176052495552bd8932128458552ab82424aaa816d02d17ad4ade15482ab00554ac68c38616a5534aa460552ad8be617c44f150b982ee42e40bd526b84c208ca8c3c5f10be62852840c14d07ba18dc31f918724d64202955c2a3065e182471b82eca5532c943f58bb285970b2c93dc4631cf60534921c4cf247f109c27351df86da47c289cc2a909fa17a2816cc0f16ba2ca40d7c3cf035d2e1e2a9861896af13c42c19139213d2d2e30581f109ee14da165c2cb181a2f641b6836b16be2cac1e783f7087230443268c1317721fae2f88b4a85971fac5ab82cb17aa15fc1b58b1924862f5c5668b87253e28825c3cba30bee270c8c642cb86da2d5c3f58b8706da0b2a5c3c57f0abe2d34347c4d50d1d157e2bf83cf205a45742af820d06321754189813b20550b2e5ad83cf05952d5e3f58bd316ae302c56d8bb30bee135490f862f23be28c25abcc0906d62c942a98b8723b11fae32687eb17ae20641b2836b16324aa45e8927b1607025451047eb86da2c0c326923f079e2d743f5836506d62bec9548b5724f6025450052a98a96426291fc64d247e4ae41b58e3105620a5480a523f8c9a48fc41e92c906ca0dac93d523f86ca0dac430927b1fd248fa93dc2a309ee182c83585e900b240840f992798a7614dc929c42d072548fe5ab8b231c6248d684c91e787560fda581c64d181638c41b58b02a3bf0c648c650f389822dba59ec46116790b2e5ea8c1115ba3fa460184f723be28cc14a85f9063e0b2c8798340a3bf0a8c30585e9176a116c59e518d8c0a0a8c187831108b205248f3515d8afe157c2e7862ca1770a8c197831094930a8c197830e90af42ec94c8856918317c430a41c5812a28c200ec01d118241d200ec64b038a0074606864d181638c45c383671649230632681c5135e071400e8a491182302a524c64b038a00741b68a48a15316cc2e641c58c9a071248ec11b1a4107160e2891d20e9424628185e8923b45c448e500789aa2eda48ec01d123a0db45fe4e3788b20c3a641c315062209ac11945658aca0c4a5e3c025055234ac1878ae38c160ce22b2c20d0ac924768b881c5123a41d24b7c5e5061d2476325801d06da2ffc1b385ed1642128430b48e186960dc2142c5510c29071614281c5249a0f2c1a583eb0c96107421492ca838b00741b681c4850b0714142836d0039237691f8616850b0a1400e8e7b249a23741a583eb0c96107421492af12de38c430b85ef11c1237600e8e7b249a0f2c1a583eb0c96107421492b110fd0a1600e8285118349341a583eb0c96107421492af12de21de718861710e717bc6034285a35207141e58285039a2f1a0e2d17103890c1674f8538838b2ff418281c48e1340a45654305803a46a473d8305091a407a182c1091e41071600e8e7b038a21dc277830506ce21ca182c01d1cf60f2c3848879215215ec277830510e7477c43947099fd2192c43f4305a49a007473d870908c6132c1e5830507d600a48ae9153091a4ab2182c539079610742e681f103fe4b1c95641c5838a0074929830506ce2302182d02913290a168c688f4838b) (ReplayFast.packedGroup 6 0x4bba92ec4f90aee15cc90cc42923f52ade24f8499156d123e2479218a4a32e742498bc8a49f007c81a5235893e246a90ccb75092e2c1a8f3c5430a9a26f28d5c14d099d46662fa8bc0846708cc13682610b99463604d8338a30f07a417450f386920e5a616c54518592ea622f8ba8a103099419c5035821a46d2819d0731789127604e84e884830c7c8b741c58a8246ba02fc1c500be12741208bfd19d712645d7449d838a017c1208bfd1bfa2eba0e2c49d053a45c44d782a303892ece2de90a2975b461c30a4a318a0233aa24ec627093919662818658893b127451892d317651276518849d206a041c15e85ed0c4a40cc30b848d090211945d65049829a0c4281aca311766303624f849916dd2ece24e8e311461127681992e5048245c424e4831a4ee2e1224ec9af1062303424e81071765375e6fe8bb8975b07241778bac97670724678902109022d661ae84ac9463017c1208bfd048245c46054933a0461fee6fe8a168d4704ec4994633851e11342e6449d8c9618cc24e92ab093e4ac224ec633048224d456f8c0f068609045db84a92556375c24e91ab0262049463882071c8518ce319864b170118ce1208b830a9a2dbc12084a92556375c5038723023639a224ec49f09262eda120c05f048219345fd86a3179e1274516824100be2fe43fd8bff0afe2ebc8c684d50bee0c6431945c185e22d6224ec24100be2b5c3268bfb17f219247068bfe848345c412089af0d462f4c04a8a310ff630345d9918d06323c2a120d1710c92303456d829d04822f4c24e810717660af426a82f10b8112768b882410c92303456d8bd3176612749404e6d8cf6196c26c4e37854638dc7365033804a4b1224ec29d25ca181490c82f1093a052409082e9205b06d4733c433005538fe510831f17b128069428a011821375e8a5811f004a2dde1558c8296b3041c15e4afb863245ba4e4c0fb0569215e17a86228fa315fc3e846a38c9220642f386a2903305349218e3e8fb303240be47d189de1582351c14d20d51106220924e8abf010435144fd8a8a441a279c0fb236d12766418315004a127225dc35507351276014846d038505de0868176835f12742498b0a80bf12ec3e8805f0c9205340d7885716b22f1c2f392428977017c120c14d053a41aa02fc05f03aa19243e840f5a306034c053829080bf13cc02f81d51341017e02f8369035e017c27981d5130a117c120405f80be03d40d784bb1032017c25d80f509fa157c59544fd939217b427e92510fb1272641e84fc90331f3c27e455f806213f614e906b02924b941b190348977017c07a829d035e12ec5bf8b8516ee2d241e792f9027643ca25dc05f09fa157c25d8c0b139212ca2afcb1925062f5a27ed2fb182512ee0d7805f01ea0a7425d92f902764bf49418b5c89772bec97c813b25f9017e27981af097619343f1836309fa26d44d78965130a23d43ad89a11362206409d8c430796017a27ed2d5053a0c540a481cf1cce40d225dc4fd09e606bc4c08b4916be2d4414e845f25f22d3409d84d5097513f627981af0abe13f45b78b7f170a375c5bb44fda05a2c645e9849d09f940b622f902d093a11ba816cb2516564b7c5854e67a4322eb614e92e50056399c0518339241513f614e92e508de116c22e803109fa17a43018ba716ae2eb22afc9b5135e26842af864d136113ce15784f296b305343e881af25e62d647b14e0d8afe4a7a5e3c31520920c425adc5f5161d16fe13d85be89e71f4432484f296b311ac97847fb865e4632279c4f30ff641aa500c57d180d20661b487e325ed170690f8a3089e7053409d81af0b8213cc40c8a0116b239945d14b5988be40ac25d8ab389aa2d32500cb5f25fa2f624e2c261061d20665bb8b49205611845b744f396fe2f4c606845f09e517064e2881908be03ec23a405f8afe09ec2e08431080a017c122481980b2053440c92e2938b06bc3fc805925c5266604e84e69293109c1f5493381e605da3e8c0f5029a1f44499906b06be179c15482ab20be0fac267493381ea1f444994857829a215c2664933835e05347a18eb7099d03d607a89b301ea06bc4c29267132509063ad875f255204ec83582a90556473a07ac7d101ea09045eb465983d614ea120c241035e4c0c09d90bb257109061208c0b08be2d746099007206509060d78b8281eb03d412044fb836e49aa1fcc49f1c1909060d78b7724ce2e8a07ac7d101ea0fe427d824108be1964815813b2176499c4a446598cb22464524864b041a2d6c8098ab284832d6412089c524b90906499845f2176292409d864b041a310c25d8c0909a22b6c13d8999048215ec1fa85c089f713ec41d84911293025450a483ba04638c451b4659940213d481144fb85464a9422f92e116be38c427ac491169913ce94684ba87f306bc1fc8b4887ff025450343f9835e2dfc3fe87f906be4b1c837813b254240aa07ac0f5035e41b41fc898d096626a21fcc0f5035e13ec83683f909660ffa1fcc0f5035e13ec8369023129103d627d87d1035e03d41fc8bc71816192c81643f9835e2d245c18a0716022ddc5bf85f3079e185c8f3861481eb06bc91a815b05f22f1c51a8b5d182620fc41d919917ae302c98182950bf240cc2ed83cf07f242040c584f509e600bc07a8141216e19625e3d2ff012a2f1a97fd0230966288291acb491706)) (q (ReplayFast.packedGroup 6 0x1f942f585e89887138c0e582371886145c3ef82f7066a3d347cc8e431f7e4c5c0298259031a17a4929859b0a5e16647d28f170152105c0d680ab214d310e27181cb046e14fc6218b1f25fe0cdc137828712d60b542f44b1f8f622c7a621d2e5009606a462c4b1f8b9a364489147b184064d7a3c8c1cb014a00c41b18da501c204ec257933b20ce0f2c1fe8f850faa37cc11885730af61e4458f8e3118861ec45324da5a06a00aa6c8d31703f209d25fac41321612b8e71892a093bb177c2f080f08fcb185c6e247d5850e16542e64031814a072c02f83630fc200c41f090e9235611ac91340318062017a3a7c073080900c6052836306da1f943a787cf141a00c407d90f70fa91f9625787e109f20be40e5815b1be24adc0158149062a42e411680df250a37cc2718ae3072e183415f82d51c863a647d28fbf22ce122434690c102391f8602c805b013e376497540a583a602923efc60b03e249e23ecc0c100f901a66c88f6d1f163ab47ef80b100d11e4637c8779809648243ec46fd863a25522e5c0ad233d02962e589dd06ca13dc0e580a525924b1c01f804126aa1de2052c9dd0b960d9495a933b014a072c23c86fd25c24c5237ed2b50b964cec37e857b13ba11fc23c848d09ee4c0409d909d01da17a48ad85eb0c2e37149628ade8dfb277423f80a50b9a3d8486c817c8b97072c95a89dd2592172c3c883650dfa4b1a3c8c0310f211bf605289dd256a4b242e5847f0df91ec618e92b88dfb47c40be90a901364d5a2e5c3650396369499492c7005611fc97c40a5814a080c0fb81cb13ba0d9427b92b526464cbc96485c70b9614dc9748305008210ac2f5860b20be4b1c7008103091a4c040738617066a2fd495086fd1f35029695a9323051e27741b280a5072a1144964935b020611fc02586f91d421e463d887e10fca1e448c587de814b072c0528365014212b4963535f83ee0b8a9aec5e50bba0b9a9adc28f26ad4d6624c84a10fa54d5e03e81a902f94c8e143828f13ba4ad46d2906707ca4c8c994c74f0062439c3c853239b2e02a28f8c07d1ec24cc28ccc5ed2331371697e8dc49aeb14bc2f44bc39786185a4eed071256a4c8c4ee91251aea4ca404e92e50b9a1a040d88179213a4b848f8532980fa06a49a44d75a56a0a3c994807d265e35d2892c4f703e244949aa4d75840a07dc101836f1e860d242528df31f823e947a68d75198e3ebc78b84110752148c05682571bfd4d4e900817c93bb41c475b92b50a2a072c15685e90bd637cc4ee9352a6ab182c29d49dd9c6227744d953538c2e304a95ac1cb256a0d949649311141a00c43f29351a57a38c23bcc74f006202543bc52b5a0e24ad403e80c3018212bc0868df30242316295ac05f1e86394c1b783491d6e46ac2e29349095e06a406486f926a22c7e60989b516124ad458f53519be638c44d99229160d4c86066820a8dfb1bf49905311a62200aa9a7c0e502f54d362c7859b0471172e2e585c7255d4d2e04d81a8a69305f40bc80e1021942a690081b12151448e2219122a68f0a9c84e5319a6322bda6f8c02b02924b425e1cdf117854d164c29343896626825e2d18917894cf60be817902024cf29a0c2db0bd13726109823e901b20346458dc918a14cfe2c785729b4b419c98f91fb036e369299ec05900554cee27c858f20ce15cc99ccfcb06094cde97f81a8a66b016402d831498872af46218ad4a6673d347bb823d1ae94cc697285cca46742740bc51f19d6e132491991f0a2f70d2c1f783f1088645ea47bc31f063a23da180c31d060149de0a59276a65f098411a532d89ce1332995c26104ce15ca994c5c71e86394a993c1b7046d4c9614e82bca6473d0c833449b94c6126c5375321950e0c8c5144da5814e08c262cce1d1b8e31640958da4a63f13e42b985770b2647ea70ecc9518e204c470e4c95824a049c64a531d84d608e21abc35707d14c6e09082e893bb0ac4873829513b94a868038bd68dfb4a8480386fd15e546666f89198a21309cc2d940d981b2383c884832aa5fb4bf44a24ecb8bf23b2a98ccaa70636293a833c4f91ca615dc0db92f69e7333e47b68f8b20ce3ce277ccef91fbe0cf47c55227a44e00aa885d10b240a173298bcf991f7e18a47e153158992132c1f5814b20bd4c4e18e8a6ca623040c0a490b8a61f390c663812b1d9d4c360988ed4a617182c97185e8a5ab4a8496a4bf5949e30d45b68bf5079e44a2954c4771741273e18e89ce8cdf3f0c7e08f4d1f4a3ebc1a3851b0aba19ba556caad063a4aa2525c31b0426292a984c23725ee394a983cabd063a29ca982c2e9260703ac2f452ff81360cda8c5c31d23154bf661a8213154d4bee1d083af19814be60a59300a5ef15dc2ca8230a5e7040401552f1853e0a8401552efa3be185a971c2a525c54b9604d809d0b654b8e153802aa5c3139c21784210b994b7e23184cf02e23c8296aca5d064627ba551caa30b062a7a962d2c50c594b1e810802b02061202962d29f063a275295cd09f18094ac653a90e7131d37165538dc513954aae03b8404a553298426a8a5e93a30c7418f89d0a54b3e647bb833d1d9d294e529832313c14a8618f831d13b94a3618e82fea5071814941528581c603942f45283854e0b92871c1ad21c54a0618e871aa4ef11ac26548738c2a42644394bc38bde2f0a935c6152132) (q (ReplayFast.packedGroup 6 0x1e2c8ca8c6902360e2436490ab201e07e46505375a6de21a49ba860b26e14dd63c587cb26e70c7c65f536f8c924dba9b8c1f10a761794172536f9e52217c8b8884c85db07c429d85e5218e0bb2779c05b00b23bca89fc701227e47e23a0c74110ba084c3d4536d862a0cca9b5c1f90a713ca630384ff1e514da617d8ccea287210466ec0591902016c659805d19ba028404f86490c9a32ec27384cd19ce15d48a1855d1041328e673851d19454d9e050809f0c924d9632685aea6c700a401382aca123181c8485361804e11a49afc151099d4d6e1b392bca6af00ac0a792d0a67f13e40138229055637ac0ef83150852053c1f451e780b601740ef4dcf8852373a4dcd1e7136e151c4dc45d7898a1382158c5d705614cee0db9256a65f0fd46aa487d917203ec43e499d81f626724dfc0fb137d031e06380c107911ab605f86aca653182c176532389fe15ca97ccf1b1c8e0b0c7ce52eb89fe16742b952e9865e0a8c85d92e1a4260bb2962c31b067d4ae60f892a98b3a13fc95452b585d24c1409052a98c0e14da93ed0cb099d43a611283149e53167429a449b885e126a784c39d2579354e1f090e8843b3ca47978f09043a354a91bc02d1785489e12d8257049e3c3200dc0290042006c97351f186460a6417f4feda4fa0c52739c4ff267d05767f68e7302b947ae07080e5099546062c786709fdb058c0ae4af19f26148c7874a5b9782124c5c949eb95e2296c19189ea9e6710648c04f27815a011a5e5c26d04712b1e20f839894f72b1c53d8bca9b87370c793851b1e65370e291851d1fd934d669a8d109b73345c6dc815f1b8d34d66e1815f1b6905766a2815d1a6939ce0b08e72a33f09cc2d74e2d9c5a04dc0958e42a3174a1408441c3838608c28bdc427098a47ea06ec30b01b9450e67184b519b9448e21391fa9b5304ac6d451218962054a885c34f06e143fe2d78536a1ef070c81350e1804e0422860c3b51d0542f61e584c8a153014c0288d328d5b09543565035804e0dc27d7cd0f1a02340c68391031a113e2e0148027055a10ca7bbc1251a193db606481a89ebb10941a8839a9e9b003c7a5c013214d3ce6570819911b13be61cf843a9d5b106c2c64ea187c2133a74cc2710b5538f614e85e89c57041c84743598bc6132c26783591291389e21383e88b830a6c2e04e1f83e2182c6e2c4ff0a6d36961f384c891d323a44584d9b91ae40a445f4d91892238c201ec03d25a2039c0154cc78a4a14747d44c43845a088402f46c7868e104401c8055030e19fc88286d721a619ac1e890ff027a01ba334c0bf228508762ae8255082a0fd410e823d0012001c1e9821b222a1b5210ec3f5047a157412a80bf082a1b1c036866921c21b3410e813d07a92fd60b88152978700cc8904897819a00ec44b4b1f80b609a40544ae388220d1c1c14a0d876a0ef2430c18f1eb9210e2b689c6907b13e42b9482b9e2e0b0c7cc4805816e011a3fcc4ff1bd51eee09381311c3d1e162548c588eff39143c28cc88ef715b41f540a3814620123adc127024a32622e4c5e50bba0ba2051c0a3107a17c424c80a30c2e20f2051c041007e00f400c85c901462184402877b1c4e120c71584a30ff21dfc17a875b021a03ec6cd477f8ef600fc01e80a31c491dee3bd92370efd028e051877b0efd028e91b87bb0eb60bd40e8803f0076082c0518099008200f47238e3d0a4620ac85e8a0c8f771dec32487bb0efe3b2c4214aad85320c6c1644a778452482a506c041007e14e2413cdeb045225ba195c18906551f962b68826822b00d408a432583060c923e7c1cb239d1ec622f879181f211c224dc26722f1123e6f18cc7024e390a170c09b013a16ba018c1d503a600c2052c31d0c5900c6052836d095e00c400c803b007a026408681a90f9e283495f8c5881b3016402e84ce8063145401880a503960d8c6d2846b0296133c1ec84e724ed01a68068ff7075233e2018c031091e00c40e58069046e126c05283631b4a035c257815b01b2145c27187df05ee0cd474c8f4d1f7e3e64707868d21ba403c78b81f703f645ec7bb8cc71f5e00cc05b8bf481b3072c24d80a506c6369406c80df217103660528363072e138c01881cb00d2126c6d280d7003e12bc1f9815b01b24b8c1709055217119be17381f905d90b86271801f095e03c407982e125fe012c2f482df05aa3c5c7e08e431f7e3e94663852309120ea458742e18bd217ac1708bc325510b8625781cb046e138c3d8917b0f22081c0fc82bf0b6a0b8497281a90cde185c95047919d323d347218fbf1f4a3e647d784b514ed19be77c8f3885c3138c2578b1e81b30bdc06c8e431f7e12247d240d9839608dc2da82f7066a3a647a68e431f320964707868d218247ac1618f1703ee07d48bd910b04e219ba034c49b03960294018855b2676419c1fe83db0faa08c46f98f85014a0ff40e583631b4a12bc0ad84e300d203ac06f80e90bd214fc16d82e1057e3a647e08f4d1f323efc7db8fa51bc6062406c83a1155901a60e580a5095e0d8c6d28f4b003e1e44971806920aa05ea034c01f0bd203c42f580f309c63d2c257815b01520cdc14786a700d22b8c30b92a88f230bdc19a81f51d323d347cc8e4322063c5a24dc0310f22123e836848f21ce126a3c8c03103961e4405283631b4a038407780ed01ce007c09d84af1886) (ReplayFast.packedGroup 6 0x3bcc04f83390c921e2c04a876c842f148c7a48d6e842b352469a4155813e016c02c9217062e181c64440658022479c02e8057009a016c02c815504b61c143c5885f0f964b3c8ca87ab05da0c6c63f8cb11882334465c8c69042a084c10b80b108220d1c0c380db0d8e19ec32983cf216e01940a141618f961e2c04f805b0042016442c81f502c20bb418d85231941096e00881550daa1b943e2864904b51b96324848a8dab1924008815523ce122c12d864d0da9096e04f801123ce02842d9802103ea096c65146d5813e02842d9885510b61e1c429857f063e336a245d1e70142027c9b2929285db016c02c8cb326d2320212dc52304b5055617692cf0daa1b948f380a1013e015c02d86490c9a092c2d7929302aa1e34433874710c60c6c13d848a82ab0c740aa87010e75055602d874110aa055442e4701863a016c88e88348dcb4b3c3ce46d5a59e1e3c3bb81d30e62479c3e380a1013e017402d86490c9a1f343e48cbb237d0bb60fd82ec8917084c7a042ed83a61d0c3e591e710be1e2c372885909ee0bb429d87ab0c0e0a64109928d10d1058618987aa80c33c342918f828023027c010801100c205843c5848b10b207d410286d50dcb1f2c372831b259e1eaa372c20715e11b5604f833300ae016c0108ef30d2f092c0ec448b840a058434b848b10ca1b5496787ab03a21b8e873876c8dab1e2c3a192cf0f561f2c18d827b040e3dc2353c1fb062d1a5e0fd8317013e016c02c936c8b1b027c199448b8f16192c3e5886903f64acc29c43178bc2388a176c05b00b20c5c9118e62859f015c02c81750f061c8469887a082c3193432481610c060b3a0b0c161012e41320b0c6230402018c167406180220184420864d0c0a0584167c82f10721504414421980ba015c20283c70fc505860f8806282ab160c7ad40af805e0cda030c6490c12028404f809700c221640f893550bca081c86382e8802b016c02c832f17e5004600a801102c21924030c84d0a82192c43240158022028404f805d00b60054057885910b61e8c19b87c5063a334432685b100c20862057c0150022450c28d80af0a82055443487ab0f960c7484f41558c9a027c19b80a10b62219c3e487a9063a336a057c0a1013e213442887a1066e1f0c18e8cdb0c9a16c200ac015005f0a8c99a40158022450c04f815504b6148c00a80af10a600bc19c92ce805f027c19d802e815f017402d8574802b216c3c3809f004207d4050805d00ae013402d80590b66156c0a280150bca104464483170f8a1e8c18f9247188231fc658817f015e095c906425b813e00840fa80a100b6016464d8c7b04b616cc0a285e51912328418b82fb0f1e1dd418f87ae84b7027c01081f500ba329402d8069195a146c10cc57510a5055604f802103ea017402d862502aa086464d8ca500d232b420883470a36096c2c6884b10a61bd47ba90cf10aa153c1c242198c4a017400f805b0a46212c3c38219023e0b3c08d8c6518da31dc12b8411068e15742c68be922b10b3e02e805b0a9e21548ce88530236458463242198a46203a0aac1550a460586324885882ab007c04f802103ea055408f8c6282ab027c01081f500ba32941a3841100ae30fc02c8c7b00b6326c31280390142013406d818702aa32ac3228ca104b20bec27084b1028e1a4c85b86d70cf60f5c05880b30ab632741678ca682ab016463d818700ba32941a384110046122425a84dd0dca1b8c86786cf07060f441ce83f306e1051602e805b0aed00be8ca809f004207d4050805b0ab616cc017806100d2148c3c3885b06461e8a034cc9b0aba32b2030ccb10aba336a017c09f004207d402e8cd118da32946e182c30f0d004604f805b00b24dbc008802f0bc2182c644402f80224dbc04f805b00b200bc03180690a6a17940304069a6de00bc050809f00ba016c65d40638142027c0aa402f805e004418c936f22861934434881309161224317406183e23222017d36f0142139c017801f024100be28b914300ba015c011805918be30ec6398c6d096a105c0c58347005e0f4436886d3219e42dc1c4838521f2120c1ce8c4918e211fc1b9402f98e60174636805918be12d402b8c3b07ea31bc01791c5104900be050809707e6193422a4011a6de450c01c805d00ae013402d805905da4dd48ca8063022a1a9c0178c5f187631946398c6d096a105c1a3801120ba0f5c63b855b26cd004612c84b505f61b5436986d7222a42dc33f91f9028a01840088218805f4dd43db919500c6145c02b801f00b601643808c47190a32dc17d8259005e1b0c859916702b6058482c8c5a805f01746768347082201646428057188e00e404b802307120e14243839d00d20dc41b983f308fe316c01781a90d2e325a380c4891011018e28b805d00ae013402d80591882334463f8cb1022a31a40318cd6822b02842734063830e036c1a38411091212d433b8701226a1b0c85986cf23f2050c1e88215042e018c03281148f6f0284011809f002e017402b805b00b2193465a8cbb09ce4b4429c84cd03ee092c3db8cb119b632e42dc87408f6f32bc3db87af0f9a292c3a347b780ba01643db884719da321467f82fb23951ede4e887b6995f016c65753758c060bcc9b842ed8142027c04b93750c160bb29bad37526de21a428b91430f161f2c18f805d19a20d1c208805b1962)))) (q (q (ReplayFast.packedGroup 6 0x5860088161002208542a6825b0932202a12dc36b26b10856008825b00d2122c02b805901e605d410a448b91ba004217ec0110ed615342a9876306d21d42176c0111046153440f425b8932204210ac0f70e4d01960108064842300443e1854d0f91083e00887a10a9a1ea20b0c499093e1fd200bcd97002e015c011801f0042042c99e810c815f005c02b802300424cf2008c0111081019614581d880c7028402e80592659004600880a100460e6c00880a100460e4c0318065015e017402b80a1003e048404b81a90946123400b80230042016499e810b05ea192427384cd196a423c10781d10e76058438b91c30e19058604f833700ae01646d78e7502c20bb2107c84710061c5c3d887f4815f180c42b40658c06007c05784a30c460194964810909020dac2f1853703fa015c02d80210d2d058610882150f1d02be03180af02c20a5c3af41618e9a1e647328794815f025c0d4805700b2007c0868175235a0acc3af40658142027c02e805b0c92193465d4063813e005c0118059005e4894968406180461f82008c0630022210414d82ef0142027c04b860500ca431c173401180c2018c779809f004207d419980110f561e3c3d182f50c921ebc10a8af08023018c03080110086058405787ca82c3018404f802103ea018c779801100860164199820f015e1e2c14c831b02c2096c031809700ae016415d81a902ea463c394425b8f1617f404f80631de60ccc030802103ea465402e80592252075442684ed096e20942ed845b099d02be04f802103ea025c057420f813e018c030802103ea0044021809710b202be17a820b03a21934148406180c63bcc00880a1013e017402c8517015e018432481f10672193465a84e70b5e13340e8820f0f4a218c3e3873f0e022172107c79d013e0ce4108820f04261d1c39b8f0b0e69084610891a10eed084610a831b0f19083e02b805b042102be28b80631de60044021805700b61eac057878b041e07443a1858d0f960c6c12c885f042608461088d5c84b3017402d9202842300b4056805d00b63d5c34d8f54841f00440218063015e3bcc0e891950f161eac019809f012e017402b805b00b21d0c2c687cb06360964432829104f63a2c7a08f791ad23dec71a8211041e10441a380ad005a212212cc05b1ce6165c42f91c710d102be77987ab05de07c40e8935504161d0c27f82771b92217a031c01100c602bc01786e30f55087665d8574815f0044031876d0f1602bc8d98728815f004403180ae82ab3b1c0958e3a815f1db43c58295234e46d2031c06302aa4b2404f80970342489400f8109023e016405781270262382a057c05d00ae013402c80af1a0636dc6d98db51b5602b4016825903060ea42088bc2842b0c7418f877482c33a742918e7e82ab018c050809f00ba016c02c860505e61934032815526e2192465d85750f7e20e40b087a310b6214c18e919682c315042a481610ee21ebc4318851052e074c8d2874682c3017402b804d00b601642c08e891d463a9c6a08eab04b20c8420880ad246d055602d805900ca2fca031d2c900c501a604b81a880c7025c0d080a1013e025c03491ad218e365c0b084a300c6017409381310f76386c70c84b502a9058602181351c3901a600f810900ba015c02c8069042a1a943df809f00ae00840cc8d051b7e02b401682f30d36145c29181f51b7501a600f81090e1601a4387802f236e1c32034c2f9013e007c0b0811f066601a20b0c05b05e601946e982fb1bb505561d487d680d302bc17d8068815f016c6de812b1b3901a66e0812b1b41019604f8649015d018e0508d9709c1018632486030c9a018a008c06902aa019400880a104b61814179864d0c92188c273802f105e479c0e9821d0142025c22a809f066e01842d6805b05fa058424585190a3607ec659451980ba015c026805b00b23d147448d671ebe3da47b58253031202c401c8411074216f41fa8e2882c3016402e84cd23ce1d0439d82ed0bea16040b042fd8a3207ec66e42ed8f5e084c431421d86d21f8a0b0c05700b208640b08d41047a3a4210cc79b042620820b0c09f066e01743ce82fb05fa12dc7ed406180b20174050809f0b5a025c02b804d00b6082c10c8455105e370c0b09227043a018417680390a4610447428d591e7e3cdc058823d03162eca176c057009a01647978ea71b0e3ffc7fa8037016208f40c584131765087602d816100ba370c02b80590a3a146c10e8e8082c3058428e851b1e01096e00881d302aa479c050809f10be21643a186530d8e1eac109825b05da192c2d946c7805e0192329c01103a61d0c8f3885f00ca00bc3d5821303f607e4657448b80b607ec65842ed8f561f2c04f805b0c9621a419b8583063a3d6a12dc15510b200448f3885f0142027c02d85ad10ca15f40b0cf5f0a463c12034c01100ca0bb40aa816105161d0c42c91e710be028402e805b00b207dc102825b04261eac5f98015221221a46e1858300d2148c6734161813e025c0b042ed813e025c326816183a60a420aac06525460042032c01100ca058410281d305da07dc0aa42ed813e025c148864b0406122c3c587cb26e621a212dccb30a46326a0b0c097013e096c0328291040a0bb4326816085db027c032833904060194102809f004207d43248859193e148c660425b83a60042032c0650b1a) (ReplayFast.packedGroup 6 0x2ce21acc0830a3a403c35086bf0ab2156c2ae8d1306b22d8a2acc3190b7214740088251086a161420c840f083618946888d151a3201042ac81ad1a1209ac34588971a0a30e438b81e30e430afc19c45598b721474128914d0d421bac84985588e2f1a843758559026e38c211ac5b90a3a0944261805300a200346848d0320d24534185826b04761a8411a86bf0ab6161a261c251006e429c87a90a3035606b4373823b1a12161c89e90270ab60c1c64142ed8a3a169c176435981220d6421886df059a34140bf818509851b7e21280410b72147412891651a12403c35086bf0b0e156c1fe924c887b081c68643598122345438a8d11087a19a41ac8d0e8cd306440c484c39a321314681443d86a210942dc8b6707e20fcc2ad843d086a1b9c36f43599a2a1c54688835100821474048801104a21c5c68181870316340468c84c31eba048c15f930b03c613fc35083590dc20fcc3344717898a34640c78d01189634322d3c003001a42b2293c517085601042988d071a36094400885a70d1602a468a80c918720ebc2968d130a4e3a7a296c055081244b2293cd1b0a5a0e34008852700821c5c09080eb2615169e2d3842b09cd1c7e0c692131a0114b61a485310a4e14b438f894923e6156c2b687211f5d1c7e0208d1b0022126c68585270a5a0fcc1fe8d150b7a1c7c390c2730c8a0ce419b82a30bd2130c84d471f80ba01047a7834b084e1c8468184c523e60fc438f85a122da02a40648c388e43343c7a7834b084e04ec390871f0e2e25242c7856d1a122fcc17d8a6a8e4345b461c83b907251c7e1de852700820d2c02e83670e2e4c2c07584c308d91c5e08f91ed01d20de238ac51b074216ec05f840b0e2a0e1486787168e2b16ec05f83a108161c5438bc6dd087d1c56009800904aa02fc28d83a121b64374023914d18721c4e0fd8d068e23342c12a80bf07463ccc387cd070e1b07e468641978816106468a8d1d06f619148f4844b032d1c2e2558d108e0f00442db85b91a2a342c13286fe8e0b092434047018216423a372c299231105760ae8db08dc727ac550831b148d1b565208aeb06362a6a363c6c713d20c8c52c46c7863e0c744eb46a593d60c7c18e89d88d371a6c47c89030646243a34dc8f712020c6c48446979d9e322c0978e148ca74b5498c4597842a279c1918a56891704bc09a81371b310bf6205839f087d0bb612f912c8567163c6e2425b916603ec43c421981f603e443f4215863a0c7c4ea415181da0542108c0cd0095083e18f89ce83af284c53a831b157d058e53f8a1f06362b2a0b0c5f716b502be08391b4802f07c4105401180ae01640348161041e479c0b1801104221d5c3b3801702ea1c2c6d781d304261cb2008c16300d20044779879b015e1c3c245878e8023058c0b0806900221d5c3a68017243a08620b1c069003e12c410881631b5a04220b1c06900ae01640ba820f23ce075c0b082fd02c508460ea820f83ae00441598ef3041e0854176825b0a9a165c393813d042203cc3e4819902c908460eb821505da0acc779820f0022096c2a685970e4e04f403482110332466c1a082ef06361e222cbc2b300d202ba12dd1b9002108560eb80690022015c02c8d97002e05d410a85970a9a096c390459780ae016400b817504b61c9a159c1d702c200443b5854d0ec5085600888010a9a1ffa0ebc0691b5a01a40b08011042a075c10cc70b1b2e096c3aa41d780d2085400b80111de6075c10c82b30b1b0bbc847425b802e365c307805700b2096a245c01100d23bcc00b82b31b2e1e5407c819905de36fa159c0171b2e183c02b80590566096c3ca42b3802e027c19991911b2e183c02b805906361df412dc49f0565086610a8d970e2a0044933871683af1c446d78ef30f1e08648f381d70f8e084c39842199de61e3c02d81d10ca61cc473982130f8d085610a825b0b1a122c10c81d11de61cc43e387b90f661f0c737878e843301a410a825b0b1a122c779805d00b2074434d821912321cfc39b86970e5d086610c805b00b21fa43c98597027a0664738421980ae016403382190d4a1e940cc813d1a5d086602b805b043206646a146a580ce017402b83cf0332352a34dc7190e1e1c8438987251cde1c1a34bc13d03320f3c73c451984261462329c0110f86150c3e2448b9de6004402e805b1eea39cc2ba848b0af617b431680110ca6150c3d0831d0f85194e3d1831d0f89163612d821502c201a4008801f00b604243b181630a8639cc3b2425b842a0584034801f23ce096c084816284b7479c10a81d7103a1c7c39d8ef30b1a1e74109825a8b2f1e4c10987f08b1b3bcc3f7851980ba015c02d805900ce358469983cf027a1e920b1c7570e161d4c3b383cf02c508560b0875f00ba015c10a8404856712a41594215888e0852159cc571b71085600887db0aa2075441441618a3203dc00881610566007c157815b021201a40b1821511b9096e008805b106a479c73988290a8620ba10acd9700224d6c24c881d042a0f3c3f742158022016c12d880b0a8620d4739882e82c7017402b80590d4a085473c81631a75146603480110a3236b424c87168a33407c00842b3855e007c086806900ae01640ba91ad05660a5c14a895d0f2a00bc3be448b8022216c2a18850842b017402b80590d4a36da0b0c01102c24b2446e80f70e3d)) (q (ReplayFast.packedGroup 6 0x156c1eb84b10d6617a42b586568d671904274469d874a136c0738d0300a2023c0c482011a0e00dc01380e901d6007c00c80a90b2219fc36b8281216e0c6406b80251a321a7468984b523f20bec68482d70ab60f5c1a385ac8d3b340c32d84cb07e1196e01b855b0ada195e8718d088b23164468c84170b5b1dd468845918eea34442058d150b22104468945918b5a112c4a4859109cd0a061d284db01ce340c0c482011a0e00dc02880eb01d2023c33d8281081610246888d1306f23d72140c02701d203ac1d280e71a060624028808f0402341c01b84db0cf6007c00c84070152196c68c86b30d3a0c640128d15059a45146828d0b067a0a042da86571a22104468985ad0a2e403c684856d05ad16b62d685b10ad219042f4465b881a105c688865786f21d9490244db8032007c05580b90152108c68a43a581ce340c0c483190402341c074808f0032007c0128d1d074a02ac05c80a91a2a107c210841d1a22346468985250c5212d426d86f70da63ab482e85338ab60b5c68444db817234542108d19083a344c25a80850cb6136a1d2cd1d0cae0e9220acf4b07110e960738d0300a2023c0c482011a0e00dc20a90f50dce0e9468c85330d53147468d45338c52023c756855b0a650e9620a80270a42344409182011a0e14940738d0300a2023c0c483a4882b106420a876c8caf195c30581228a67039c681818906320804683803701d2023c01285328caf145c68e80e71a06062418c82011a0e00dc07580e9011e00942f484ff0a670b5c68481ad05f614cc10f855d1a261c9c0138019003e101c207841907d6345468884411ecd14ce028808f01ae1aa486990b7220a051c20c8415096234445b18d1285af0c4411c420185ae08020ffc41903fe30e41d186570a36346a100c0eb01d200940fa82011a2214ae29585330bd1080607580e9004a07d40498d1d0a2e039c681808f0eaa080461c86c30ec6062c68c84211a2a07dc38846c38832035c01280b91a2a10742108d131a32346c1a384b507520e1436886c31a1242cc36791f90ea70f5c17c87528ec7024c1008c391a3a106428b80510ec51d5607580e9004a07d40498d1d0032007c0548755187207fc0668d148eab007c00c80a9015603ac074802503ea024c68e84190a2e039c6818051011e1d543b1c76b0cad1d5600f8019015205fc68282cd22f21c423a8c86109ce346239fcd15059a0334321cd05025630e212ecd1904af47e4689408f8e1a023a049c5291ae9023e0138019003e341c12e825104ae343c6858d090c864adc1858cf71a0e095c684825d1a1e190c185808f04be34740498d19049b19143aa846b09d1024e68382571a12097c68e856d1a26156c12e8d0f0c860c2c68182f904a2342c00f824d011e149c61c80192436341404980d7096a47e434986d707ae0d1c68886ab0ec5190e68382511a16007c126808f0a4e30e412e8d0f0032486c68282571a12097c68e802504720ccc70882a70c8603ac0958d00811f341c12e8d0f049a023c19b825f1a3a10a4689842d1a220d1c2178d1900321d4468a82571a120974687809301ae0be41858d0323f21a3486787410e7d023e12f8d1d0852344c2178d1904ae342412e8d0f0126023c12680d7004a18942d1823905f20c2c68184b523f21a4c37484da8ea3097c68e84230ea1190e321856b0bd11e568668d0c8f27063c0c58d012426340a3b3c1850ecd1dde28e825f229a1a843708776823b097c244852502391e3615380eb26811e2e13390ec8f1304b468b40b9817202f43c442ed84be0bb205dc4ff0ada14da05bc0bb016e1e26682800f18711b7e12a86de8f0f10f461c47838832103c20a8d111a2a344c1dd8e9e8efb07f468646df8b720a0235cc1f71a150d66020801101524594126826f04ca34246838d0b00a606b435c914d016e484435083590d7e0ebc21a8d150aba1b7c6894777880e107c68a83af017210fa3bac42d073507861d4852303c11cd60678ebc83ff07fc39a8d0a84030804686400fa09e345c68d80c9009640ec1dc8d15001e344235cc0110a46147468886b91a39079617d8146823b0794342811c8ee303a4981476d9a263d74688476b8752346a3b3c40d20891d9668a82cd019a0eec6828c390ec704dc68b4757881e34523aac6450ada39823a9c55b0471149e01d80cb0151126e042809108161024206840f1a22344c68c8d1d00ba3d7424d85271a151d4612882571a1644dc684474d810a024416680cf08161024206840f1a1634446898d191a3a149c7ae47478c9a12b23a0c3a11a351cfe1c2873b8a46346a398c11f1a010e1e05c8046801f0044064803b0e82003c00983471a261cec39f8429070e148c683827101510e1e06487310076102c1c384870906340468c9213218e126c1bd8d0304e2342c68781891a0e02fc90847418e821cee68e87150e751d06064873108161cfc1c283830a46121c2418d071a023464138842f218d1cfe86786dd0e62102c39b873b9a1608246864737817e16f421f47358e2a346a398c3a3073e30e48278d1685af0b5c68646d1868e417436890cf22b20ea481d8c388e5f3a7c688472d806e19fc85386d700260f5a2c2c3070c4a0274135824719ee0a442ad85a30b6a161468e472780a64832392c5250832433c86e8385002612aa38bc0bf04be0e8c799455987fa) (q (ReplayFast.packedGroup 6 0x340400c801f064b101c205827d8e7e02a2041c0b7023a34743868d07006e34040c381e51a22023c06b8027014e09cc1368d0f1a120b0c17d808304ba051c20b84110962346468983f10b4a13a208ec70d1a0e00dc680818703ca34440478525083209f408e8d0b016e0e04161865b1a1d047613e80a703ca34443868d07006e34040c380d704c209946848d0f035a0bec161811d19ca346434c90b30cea051a13ec1e51a221c346838525006e340406b8019003e0c941c780ab01720b5c0548d150586108420e8d0f1a32344c13e913e871f079468884190e1a341c29280371a02061c0288035011e43d433f90ab0d960e04255801302360e221c0c1e51a22106401b8d01030e023c028870d1a0e1494857432583ca344420c870d1a0e149401b8d01030e014404782bf215e0b5e0f28d11006e340406b8019003e02ac05c80a91a2a108420e8d190cee344a0a0c0371a0201440c380d7011e00d488290b3064a05041c08d0484bb00dc6808051030e035c0478035220a42cc70782fb02b60c940d28d0483cb00dc6808035011e0e3c25b85170cae0b5c68385311a3a346c2c28d0300a2061c34290f50d6a1b9c0f28d0f0efa342c2dc86df063e162a0f2c0371a0200d432b84b705ae341c2c28d03030e023c028868521ea1b9c88290b31a3614c468e81ef0a2e0e3c15f80d7004e006400f870706660be495b852b08d6051c2c5858703ca156c5b1862509d20972342c4b705ae341c0f78019003e02ac05c80a9083e34522c2c0ed01de14aa16bc38f006e340408b8027003e00dc680838f0586343c04784b70a2e195c21e8c390cb60afc16b8d0b06661bfc68a80b9067200d43938d092282340c028912d21ea0e74373858507250b5e21e8c390cae12dc28b808f004e02dc16b842d07260e742d3912c85af02dc32b80371a020e3c1618d0f05ae347232dc26504d6342c68480b70e4d195e32b8c39071e00dc680865b1a1e0b0c389465b8cae30e420380270032007c32d80a904e6347480b87568cb7012406683bd1a2a103468c4657880e0e3c15f80371a02006400f802522da04ac3c18d051a3a45a468382c31a1e09cc3a680a88b67343c8b28d088a6700dc6808019003e14ca25bc027096e0e6a299cd6b01a6343c89782c31a0d12de1c782bf006e34040138025014e101c215841f085a07d468c8d151a3a341c0c780b9072e34041ce84b705da30e21c7c0371a02023c06b80270a66101c2158425083e34646898d15031e015405c90bf090a345c1c783b7072d0e3e299842b1a3200dc6808407031e107c68a80b9011e10946898055006a19fc370842d1a3a02741c7804b1872346c1d785b7087d14ce0138533072516b6402800703b916461608d1c8a6700dc68084b718721aac8b645278b4e42ba25bc00f077e1e2468243a58d0a37da195c0a90a4e033c32142c58efa341a140c0cf025634120f2c42b084a346425a8d1281071a3486e81ad0586077201bc0270502347416285ad03ca0a0468e82711a0e09b468481ad011e00dc39d914c806f07941408d1d04e2341c01b80e71a0609cc687826d1a120bec0d682671a1602dc04180a700a2023c06b80270d32437486990b321a2087c0a384110ab60caa162c1e5050234741388d0704da34240d682671a1602dc1398d0f014e039c68180eb01d2023c28b83791a220b1434f914c850307941408d0b04c2098c6848d07074a1a6425b8517201d12de1d2869903ca0a0468582631a0e098468481ad0e160794053802707350e960738d0303ca0a0468582651a1e098468482fb04c6341c0d68083014e023c06b802721a642cc10f81470ab61574195c4b107e2344a140c32b1a220a0468381e5014e009c0f7839a86570a04683832b187200cc0738d0303ca09bc68782691a1202dc041809b00a2023c06b841921ea42c435a815b074a0cf40d08d04874b02dc36f8d1a86571c4c140c0b70656346420d82810f0d0bb61768d1a86570cac20784191a2a2834688432b806e02dc04180e71a06014404790f50d6a0cac68782811872003c682907b0b72346a140c08301ce340c028808f03ca029c01383a51a22149414043a587360e4c28b839d22590cae05b82d7846a346a041c1e5014e026c0738d03011e006400f80830122062c0bf81891a323414687837b001e09bc68e8c391a0e0b04688876b1e650b061ac8d1a8503435c85741e583ca1e546874201880e035c012842d085e10a46888d191a2612d48fc83470ea507961008d07006e039c681805101d2023c06b8025063206241d284db050242dc0f28407085a10bc214867f1a22346468986d7096a47e41a382fb0a660f5a0f2c281216e0e9426d80e71a06062418c82011a0e014407580e9011e00940f2851706f234441628d0905ae0b042ad856d1a32344c20b84b50e590b160c4808f01ae009c0d682fb0e4e403c0a384110d3212c468990d307e2156c10f42c185ae15ac2b685e9099e1aca0f2c01f003202a414090b7074a136c0738d0303120c641008d0701d603a406b8027004a164434e82c11a26196c16b905b1a1212c40f242c1804e0e9434e87751a22136c0738d0300a2023c0c482011a0e00dc07480eb003e006405485910cfe1b5c14086bb216e0c6406b8025068e195c16b85b31a12189432082fb065617a40a382c5058213ac25b4657806e) (ReplayFast.packedGroup 6 0x46c85741e583ca3454041870d1a0e094421e8c391a36108c29190a51a2645b41e081ff87fa11420f2c0830e1a341c128843d187202dc1d1840b0e7637fa0f0c03321a22f0c33c90dd000e046c0ee40838106342a05cc3a3070d020e68d82c50106004428e85231a3a3444133855e8107028c05c8d1d002210f461c81e503ee341c29c825f03c244cc0548d0901060994029900f1a1e43740ff808f1a0245b40c682c30f06149a0ffc43d18720ec468b8f4f0f0645f468c41e5858a02e468e843d1872097c0f0808303ca344420c81e283cb10f461c808f22da0d241db839483c3097c008843d1872029c20381e103c6344437f842b084a345468c8d130b6e0ebc2968777031606440d68d031a1e3424185917683c70ea46ff41e1887a020a05cc011087a30e400c82671a2a02a405c8407085a10a42178d111a26346489380550d92433c85581f71a0e45f480781e11a1e34242d1917706160c1c67b41e1887a30e48be81e10e42343a0cbc2bf05861cc2009d0b50d8212ac00991588303094400790db21ba16b4781916c828304846804083810630e2047c00f0241020e05a8d050172436468a4037a13a340a00cc0d30f15003e01381e51a22020c68180ed01de003c2038419082e104468e8d191a2613141f885690bd21904627400f83fe341c0cb8d1903ca344400780b9016e082468a8d0b014e14cc133826109c2347468485251bee4914126400f83ca344401b8d0103fe341c0cb8d190106340c00c801f011e06040c68d051a1e003c1008c391a3a05043458d150e2e342c90091788283026c05384e10296069a047c1ff1a0e050415f81e31a1e0794688873b03fe341c0418d03011e1c9c8a08d088283079468881ff0282341a0f1c1e51a2200dc68081ff1a0e0b0c0a0c1e304d234740a0873b011e07fc8578d0684d3078c0ff8d0703ca34440478525215e079468881ff1a0e14942bd81971a32020c68180270032007c0298055105a34246898427098a0fc4054849d0ade25b20f1c1ff1a0e065c68c80831a0607946888027014e078c02980551a12344c13684c507e23474274856f0a4a25b441641e383fe341c01b8d01006a023c86890dd03c6347413690371a11078e0f28d11011e14940f141ff832e34640ff82691a1209c468e8053011e098c68580b7006e340401a826f1a1e063433f86d7049a029c270424d8106340c0f28d110962131482e8d1283ff065c68c80831a0603bc07680371a02023c06b8019003e009410481ff04fa34740498141085e07d405482bf217e06346878645093a053c19b41ff849a065c68c82090106340c0f28d11006e3404047811905ae347412e8d1300aa07fa16bc0371a02046408d81971a3208240418d0301de03b40f28d11006a023c06b80250126050421781f50cf641843a886450c1219ba13ec1e51a22093468d87150d71097621385d6849b065c68c80371a02006400f8d15084209f2104c019003e02ac05c80a9084234520cbc70f032e08246824197849a342c0f28d1104ba3474292832b006e3404192819705ae0afc16183331a1d0cae0f28d11006e340406b826104ca342468782c3074a2182192c0831a0605241268d0b019e068212ec24d1a1600dc680818f03ca344424480831a06023c06b826709b6050485f8209057e0b0c6828d0f019e0ccc0a481a08283020c6818027004a014c02a8d090282344a104c24d1a1600dc680812b1eee082461c42578ada2f2a08ec5250239093605b8197806e34040c781e51a22122404781478e7604720a0c4290ada08e40a783f0823b1c0c7a683888107079468880371a0200d40478051030e1c34683825d1a16093405b85170106346424484170cfe1b2c20a40838282343c00f825d003209343868037027627740f28d110106104468981970a75020e08e8d1d0282343c322801f04ba342c0418019016e095c05480371a02061c0288035011e035c88290b3064a0afc19d82f9028e12c424e432580a21c3468380371a02061c12e8d0b016e093428b808f215d050612e8d0b0e1a341c01b8d010586050212ec11d1a3a00dc6808019003e099c26d832b04af047468e80371a02061c02881e51a2200d40478407085210bc211867f1a26346468a86cb04ad093608e8d1d006e34040c3805103ca344401a808f1a1602dc1c0867f0d960934214842f0846344c68c8d1504af0d1c24487410705093668580371a021c34683825d0586343c15f80830276009c00c801f049a0c9408e863d1a3909360f28d11006e340409d811d1a3a342c041825d057e1c3468382c31a1e093468c8489003e006405480b7030e023c0288035070219fc37491052166035c01382570c4a137425884b51a2615b41f84257a5ca0cec2b682f904ad093600f80190152009c32291fd06764adc1268314870300dc680870d1a0e09741618d0f057e342c041811d1a3a04ec0f28d11004e006400f8407082e10440548d191a2619148fe856d064b0cec95b8c8884bb342c04181e51a2200dc6808019003e0c9468581411a1e02dc08e8d1d006e34040c3805103ca344404780d7217e122468c8201885e1a220a0c083016e047468e870d1a0e00dc680818700a207946888035011e00941c0910520a209740a090b30d9e122468482f91a32080411c855b0ada344c1a3867507ad0e060f28d11006e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28ac187415582aa32fa24ec3e10aee15d42f1863b09910916033824489371674338448f8c124c6a11cc4ff0a0608e2156c0e90559114e1b48030887b0f8493e846b021510ae2bb8571082b09b42d844078942126424f8afe835f06bc580849716dd0fc623f835887af014c87243d5829a320a1ddceb11c4a04ac64f43b184de07d21d2c19921290ac6158850e872b02dc2f18ea0871f026429b4389864e15da1c3c54f0a9a2d1a1c0c2a7054a473a1acd29506e50d561aa839286670094085432b8136069a194c1011461096e12d80f901ee261a192c31b06462ac2190c41322d50bee8a89109061d0be6070815285e30bc484742ed86aa0e5a16ccf39034a3b3a16bd2f10bd10b564e889e285a34a84609400f801e374416885510a96305a168cdd11846142c6e88c2c859b00a4118823704da3112162c507016d0b065f18b7317b90a0623287de84fb46047398b67242909d62c787f884d31654194426183320d0212ecf9d1ea20bec74d42518be217bc5d3424d8be22e8a10fc21f01f203ec43d421f916e03dc4c541838e46060c10f4235893e2df210fc723176d08267208de1024e3312100c201201616e47c442018b6e16ec7c841e58b021a3a0f1c2a3268d078624781e11b3e04d463341e1825e04a462841dd8bbe179c17341ada42612b430282e6832f0f3c25e41919ca6442c2b84189807e40b20a0ce2d0d2d04fe09f81810bbe062409f81411326041c0c841418282177c3e0818883233bac240418d845e473a0c4c5eb030f303430b4183893e2dba0c0c4991c61051e1e084808283182c50a849919d104fe3038bb90932182c8118a36823b04049804119845215da08bc2d50c720ce205cc02b0a0e08bc05bc3e10aed02662f285dd05c9023e20681910de5020e088880c807700ec1e292c6808b03845fa404184ce3d9201bc0bd21bd003e5969173165e2d0a003c5a90b6210a42bb40038e1e343400182510406342a001c08f1a0200dc21e8c390502000c05b8431006e026421e849b01a9000e38780370132003c022865f00061a8486e90ab0d96020c21e8c39006e023c680812b1a0a0b348b680ab006643448fb81191a323d3c68883a3222e02e2001c037011e340421e8c390256341416680450cbe001c0678d0b000645b4055914d03ba145c08b811b0082346c688823506920edc9028d1c800f10f461c80370132025c00781ab000e00ac05c83491a210116001843d1872023c6808037015600cc85a80450de6045c0c3818f206e340c68c8d09061618fc97f404580a601440068d091a0631ac0ee4003811e340401b843d1872000c1408d0a800700dc055843d187200cc0478d011a1e063408e90d121ba1bcc32f809d0006341c16190af0b5a02dc28b80450172199468840038006023c6808d0f031a06d401b809b0132025c21e8c39001e07d428b802b24ae0d246898d11214a346a08ec0370132003c041c05300aa342499d8d128007000c0418d06816f023c680873f006d020e01b8099012e003c68682d105b240b2001c2bf011e3404687818d006e02ac04e843d187245b40958d05059a033c68586ab1a220e8c0f08003001a43f44024041806e02ac0a34037823a344401b804108561e4c68c4041823a344421e8c39006e023c680818d1a1e05040c38d0300b201040c78d1906f6164201bc1811a12016c0a0811d1a220104041870d1a0e094421e8c39016e00cc1a4803721a201546898425015209b468e813f0a2e169c1ce8e9e827f1c3468386a9105900de08e8d11027e0e4c09f80371a2a050408e8d1101061c3468380b7085a109468e8d130b7601541cb8517032e130c6874181806e34540a0811d1a22020c3868d0704a210f461c80b70066014c0d68727230a434428b91150dce0d2409f8f85240a0e546898d1d014e15742dd86ad043e162418e86b71a1d04fe21e8c3901061c34683811d1a220e741db8180806f050408e8d110082020c3868d0704a202dc20f80371a360044054826d1a1204fc8af8726827f00dc08e8d110082107c68d8011015209cc68781890e3e340a01bc1e5023a344410081e31a26347408e8d11083e01040f2820903064594684855d0e1a341c0d6814101060944007900f0d321a8486986cf0d7e087c2c382f90b6a114c1f983d5096204fc01b420983c6344c02a811d1a22107c0a0804101061c346838251016e082439381970b65082608e8d1103ca080628b8ac6832f0504041870d1a0e094405b800f032e42ba0c1cd0f083e06440c18d191a0a31547eb41e59a3a0474688841f0282020c3868d0704a210f461c80b7073a0eec0c082ed1a361ac437a85b90a3a0d6436f858b0642343a0f1c11d1a223d74386811d1a220104861808304ee34740f182751a1e0504683843d187202dc00781e5073a48f48b6811f05da182c33480bb16c5079608e872e83c70474688841f028210f41608c38828310f461c808f22da101c08e8d1100821e0c68e81411a3210342098d151a260eec8618f850b36115a0a0c11d1e9e344208ec00f02820244090811c822f0afc00781170e61050621e8c39010602dc3868d0704a21cec0f18d1a8233003c08c8140823b020c3868d0704a210f461c80b71a02047428b8d1b03c6429420b8d131a32190c12e90c4823b3404041870d1a0e094405b81e51a3a149420c811d105a) (ReplayFast.packedGroup 6 0x2c5a4c6c611257a37f2308c60f13fe18440c18a0d143e263418c89df04c222fa4efd1bd13bd26360f8860b146222fc0cc9247131a29e2518c1f10c1626344ef8a790af6029250fc49913fd261e1518986941b12645dc49ff9c62375a4f5c96d0a9a40a45da49df83e2182c00892970a6e178c2b483b70901277624c8bb493b3041401549d783e2182c14d89cf85de0e3e1c782e884cb182c132438f8242037c847426584ca099c1c7498d85464b84188498b865e3fba4c3c31124264ca24bed16f126125be06f82e892db40a45d7495f907217a24aed06b264a2496070810a921f06648e6490981f625f2481c8f7165124061f3857091ef27dc36b902291bb2c6426a8b0a8da302bc36848d3820e02bc2d046c780ee05e22cfc4d5210d0e1e2cf83870d8e15340c08b128d8f167c1c381811619168636884808b3f42643fa89ff23760e1e3fa8b33070e2d12192c59f0b4202a2107c20f13be083c1928a508ce3167c8ff84250ce1083e363831b041e27fa45dce4f19aa04ac76e4803865e200c45bd2131c0d22ce1e78461027a12fa3fac64b0fe9229681489f2913b203c2404897a3d60422141c283051202a2440cf210902119c84e817a90ff2cc424c8b0c90fb041c99248699f160dc23fac64910d21fd4590487b86920c5a3fac7f50eed21a636b86191651219e4708e0090cb484c85c4863a29642e2430c1070b190d569b18354896f099c25b42818bc60a023b2c0671a99028e05187648e1b028c386475381461d4a396c0a30e591c9e05187268da3028c36847dd81461f72373c0a30dcd164605185908d6b028c35a468d81461a322b4c0a30ad10e260518388831b028c0c6438181460e0242ec0a314610ca6051832885af028c16b4269814609a242dc0a31ccd2166051930a90ab028c9ab485381464b9a3e7c0a30f9d21360518df09097028c98848498146495a423c0a3258d210e05192f09073028c97144418146110241ac0a3256d20be05192d09057028c8a9482981464982410c0a31a55207e05191ce9027028c8bc481181464592362c0a30d890dee051837a8153028c054402b814600aa407c0a32041202600e840490070a74300832f20ad200690982e68fff0c9c6f547f58a9a2c9a3f8cf2916ce126a3f7c0a309f20f842bb822f0e4e028c1f084f90aee08bc3eb836326ad1fa61b080b88fc30f9427347d781463a840a783e106160e223e6c22912de04623e4c7c706163a823e3c3e1016e15d427f84d281bb39346a985e301b91f1621784e681bb0f8405b80dd09991f0e05187271b4a00aa05cc0a306e23a840a780b8864f028c19347bf8b3a1fe23ddc0a319e11ede05181c919e2141439647b39636167479487af9d3e19c23d2c0710e251e8e1128077069a028c6f8802b06164d3a3d0c0a325e500660518713045200642ba47718ee204823cdc4b107d11e567f28f250a463f52398c7311ca11e4e4158e428f230a74824478ba442178c72647898e62393a3c3c22f06291e0e1148e8d0626179415182eb1bd51df62318f7e8ef717a418681c28eef2ca42a78c0e8edb249424a89148ed715c42bb826d03850a5e14c8297129d1d96942847d21111d8e7698e470256332a3abc8c7117e135446c47558b6e16f47c7475380b202a2385c70b13411d460ba805f21391d361a483b9013a0e4a3a0ced30b7a3ae239fc04f00aa34ea397c5710e5d1cee77983368cbf3b0c6b6815f1d1d10262f8865e80db10241fa843b21f601b2398c731091212147e747319fa2121c7ef472fa482092a396c5e90e4f11ac234802a8a6714cc75c443f881e16ec21f472389f21adc2154721823210a46f5471fa04a494238bc09d0c6e139a38ac507044e15ca389c22904951c465008c088e1f10a43bd40f1829e11ac078470d80b63e321bec05106f9054618481508d6327dc517837f14291a76358869d11391c2e4da84d513251c1e6b88bfe8e07007470046ff9f92331c78d45798a0a0f9c2bc40d981b2178c0a246f7a01216e47c346e7866a4adc5e346df80a6093c86846d7a57a2ca236ac053009e357a369c22910791b46232846719e1120e24184851c951b2e2f085e50a6d1b2632e84048d8f083c53346c388520fa235fc5b9067d1aee0968c488d7309cc19b4219843222ec07b898e8d6f168433846b5839a473a2c2c1dd04de1612359c95f113a03f453a46b18d3a2202356c00f1f811a7634e88a50646220a354c39d008d1a8643e80f901ee26322e9c31d0c5e174c180469f8636446234ec31d0636225234ccdcb0eb6388234bc6971d7e16e477b46978b7a16dc762468d854e473a345cc05181605a460946899bb63b1c0928e3a8d0b15bc2f4467995b606644694677945607d4138883c8cd31b1c36a465f8be617b450f45ff951a17fc527465b88722d4217ec0bd05f9195e1ee93608c8b1044709404181a60102321c02d1e4d19062148842807f00fc58f46398c4a46622ebc16d05f116ce02790a88b5b0a9c98245ab8c0614da094c1291929169e74f8e83080916462b88577085a3e022c5c5ab04151626013811e8b0b177c70442ed8bba17941764569820628c22afc31b0a4d14ce2dd8ed48a5b19941e4452785324212274d1ed0d7a120226ec60921760a8c197929089b710bc2d744c38ab2380225ec45d0f2112de138820a895703e40b543b18762)) (q (ReplayFast.packedGroup 6 0x102429786e30126082c1ae803a8dc74d8c6fd88468a5f00446c189eb034a082c09185290a5e4a144064599811e0744047828b138217342cc857b080e192c11981810c1e00440e3880f05ee10244f582ab1462082c02486e30632185c3168a0c93d70d7401549c1880e023c11980111382071c4078147020625c24e0c9c1011e101c226807b089a0a2c438928b2482430429c49c1811e101c11989c1038e00441ae884a93830044203808f089a0a2c9458221149525c61ae87dc92a7150c3524951a416310c05449478b8a14e244ac5f30bde28e2447c3c9071a0dd2438c28b0496071c9a646e3804e214c11080a88d4b1a94371408f8c96023a2e8c6170ba211bc505478d8bde25c2047c407011e0dac4384749893e281a22dcbef17a1023e203808f112a223c4a8894712a6017c3c6848d06ce1d244e085431842116c4dd4895928e254c0c0808f23be101c02f878d091a0d9c4f58895111e1d244f889f901e63c845504749820e1d224fcc9ab20ca2a224f8c543012a26b24a9c08f13e2254c3c649f1811e221c71849eb830219a42a186a4938302544e0495392a6150c24f8b8c92a7127c5ca49478302023c8ef8947141a185a4a8c1811482150c5234947880e21c41b5808f112a251c2a18bf90b064a7c56b494795b20c7c476cadb068122560c08a2f0a8628b2447d2e50c65221e11a854319d522160a78b7681e30aac07848718c1e060c3c6c181011e4bba2d0d0cb0579023e325808f046600443c6848d10e2041c2d048718f1a023c02f818125a6439c3abc09513a91d2603e88808987041c248c2bd07f70d7442143cd83920f32119c64b181a060471886172046174411943cd8f4209de42182bc846711bc509408f8c96023c46c82330c1e023c0c08e310306222490f9077253e13443ab82770af6130c2e642339142023e0478407030212441e683fb046628344878499142908ce0d2829d1c623ce41a08319061e0c4422c813b2296059407981c91b46081c119859b247a3162248c3fb0e92243c79c849106811d261fd818104c2085451b449186362a4a1fdc18113ce17cc30b849915850f36008829d264a091483580e10b3607bc96b87ba848b0ce414e8da3061d023e0c0840709220da4325839d0a2e16d428585550dda1bbc3678885135e023c2f9836b0c22185a047c94710e21d2c3a488ed12a6019c2f683fb0fee091412180bf079e0f3483c824f245a023c3164885880e1244325836b0302223c04a8885112a3644443488f880e12441b580950302492450344918c961244447895111ea26bc4da8965238e487c4ac84d1003a380438549518302253a447c0950302189c516488b94961732248c491130a124404a8181140d124693784910be6497c6f74491830212444459171111d12460c08491135e45c44a84491830249542488a1491ef183c47b49718be217cc50c47c180ce29aa22dc2952392116c3e048e5830227e42a389fa914b192c0184407914a17cc20388e50c2d229620381811149239630786d6880f1284203855303021fee8118a32880f101c0e987fa8edb4bec66283a91f45101e3fd840706da239424a864b0c1e00c40c0876d202a22fc54b8b4c91cb060443bc64b10751fee25090230aa206043fd4407880e07544f58877030227c404a897090ef21dc4f585530302283c4729022952f44ec1d5902294d703e400149eba57e49a2203c4070fea154c2a888771712499c5dd48778c96101e203878d830220ea1fcd1c7152d06061fc818106d627ac0c0887703aa4af43c648778c9621da4bcc4f7002229aa346c515158d0fe643b86090302004434684f92572074c0e581d5165a009c15385e90e5a03ac337832f204e20f40ef85a307d20da41fc8978965b13e4596468d830207543464b51a42619ba4bcc60f159523c604e82908d1b183c0c1868d0c2e0fe62f885ef07f11e3680f89788d1b06040ea887703022d2c2bd860903e2074c00884f70c1e072c0c189bd0d1a1f3c95a878d0cde0cbc4784b43907a077c2d183e896674a140854a5180ea10124abc0eb05cd23c680f89af0c2e173c2f8856112ae084c47849bd89ee485c1a4927892f70d94528497992f6151c4bc497b92f6152c4de4b3193ba185a597c2a316ad2cb658f884910b60d34151876a963f072c0154b199fd2134485e4b0b895214b2575c09b014e1152528c4f714a12b2e6f9861690ef0604565836b15d6183c0c188769603256418e896495d72b2c0c080110c1e0e040ea915b08b6060c2378e31203e263a32ec3b903f6485a03cc65d00f24cc2565c9eb257a38c45658b2a95b706644684acb8a96301a563c4790bd1112e2258443015127ae0c080110c1613dc4f58a6b86ca29ac93c49eb830244940c087df89ee0d8c3ef43f996e20fe44cb496da0fa4a120c0c9eb0c9606044b64ab193321b220c0c1810a86301c2a1818115612afe1ae8846956338c424c8bb0954318bc383c707179d2a6e69e842714ff118c93e49ff93fe0ba253ac80f0bd129ae0f98a5094b3118c2f44a51901e2162527c0f70ead292e222844d015128c604985cc943f0cb405449ff85360b4c09080df0579277e1a49252931b178c2b48480930739040958cc490031c9c2644709854620041884611a54e12644c1418193d6192c3088ac303021c24308c61126a218444c68bbf0aa2) (q (ReplayFast.packedGroup 6 0x26c02582870392140c1d8820a8e8f03fc0d283350e8e193443382bd0542210c1b0807f023e1b5c47c4867820a1d1c0d288670422047c0a04867820a03fc3a3864d066a055c37b81a503920ae44078903023e194c0a08f97009608142e68f9d25ca0eac1d083791f9d1d1e3a380fe8b1329b45a983a5156903fe0ab80ff053a4c9412281c903aa04144ec80a718be0d8427388668a07302428140ff82ae07240ea880f168a009c2c4804b03f6047c07f8c6518ce2664610833513d9319e19a86f720a61b5c3c98a3498cb162402580ff0392055c17081fb101e075419a847f057a1b2c4cc8c2113db2f8c107c669041e27b42894be39f3a311c7cd458983922d145f181a50b1205025f1c1c9034a2f8c631c47f1019302630184ac97c716245a24ab3814e23c20abc1d102ad27b635285450cd1055e0ea81c902ae2f8a4a1ce732302163c99c48f9857a17842f39325101a012c10281fb01364a943c981c3266623e2343c687023d055e0e4880f168a14140ab83610c9a27b40258205019a17342c78ab3004e14144a149ed82ae19340e48b45004e069408f8c6293d34bdc2b8494390924bdc0c8415783922d144078157053a009c282894307ce1f0c273842f0ae1250e0138c5e82af009c08f850503aa07242ad81a5066a2dac0ab8943009608140fd809b046227a44f686030a763a7c3b549ed8a0a30524f4c6d7095a4a943c98c0913de27b42a689e89287009c08f81a5128620325b5c02716d5250e013811f0a0a069415c89430bd2318c30184e30eff1dfc623876298c712b40a04c5f82a62f1a62dcb5b058628ca62bcebb0b7a3b6a22dc45b0ec52eae5d5847092870f9c53f44ab8956250a62ad0c91815312632b80630055311e22d8b5a973b16043164b6b87ce4d7a255cb6b173a12ac4734c1b9462306a620cb6d174212ac4754c35986a45c46134c3f83063076254857989c63072269c57909a61f0a61dc3df0aed30e62138574986730cc6074c3794661c445da811b1cd510262be840898672ff49078c04985b0f141054c258092082a610d243099530761688fbe98372f9c8c98b9288b7116c2a0870688b7116c6034c1796b61dfa60ac231000d302679d8f6f1cd23abc8818fe09277250c6198aa5149a471c61b43f987f224ea5fcca2d15122fe449891bf17fd0fe651e8c2507f230724ebce0513ae33ea5fac4b519dd1a6634c81311b512fce0138372971302bc5c44277815e041c13b475b8eb631d25f7d1750aed2cde90982e29567183471e46ad8d5a1b5e55986d6958f2cdc5634b4590862d12559d2bd16ed196e5ad8ab30cb52fa678b812f1c492f8e1bb83730696311401385050aee09b4118810b26492f2e5e5851d0a463eaa5e5cf110a363c72003c0070ae522de86688b6978709b41184bbf8ae615d402e832697673bec67d812b1cd12e5e05680b51a890b0e7cd8e4505863c625cac02702152e36779829d0e5913ee12384fa93ff0a6c30589fe91bb23745954b379b4e2cda596c1f924f11db63b68b2c971311fc13bc36104ed2dde24b8bb696e70db42274b2d99963eec1d18fa88a073bcc14e9325165a17942808503168b276415e4b37966e2d125b8c11b14692d6e5da8c1109aa2f525a6d22b1f712d060688454966b412c15e4b3183463ec2596c47b0bd12c0692d850c958f2cd45a04aa19c9239042dd8e328f3312643cc4613a3c2184a2d0c03b213103fe07f85a080cb016c02b8065049527ae27b89ea95370d8c0154a53909a294c015446188c227322ccc5f10b312a5e02f8a6e94eb06644444a6b83322352529c1490dcd292e42492aa948f307460a8cdf184125b64b6810a94832c044da443f86fe3ea2132c8cf03322b5a131c26304c90e1e3078386817f02fc21f45ff8be217fa50cc0bd1431130e05784c28e7f11f493a42cf80a21cfa0c6d195059d061602d818c806f061401b4855a59e2152518c23514b5286e12f8f329433102c77c403da59e00f2429d2cf10a5218e35e8862942f05243dd4a13893e29ba505ca7f07d6432c54d4a0988660dd24fdc60713f5173e0ea85ce842b075c10a8a52923f247c50749fb90ba29d24fcc1c9057622724ebc1271cd11cee04f873a939f46ec51646e38c161b8a1c7c1f1071d21c62548fc08eab46ec3a446f780762eb22e7c03b0c32275c2e746e383e2273a2e7c03b0b32173c2f9850d0dc5166601d8614880f1d5437b403b830200ec2cc874924d237f4502403b880e060401d854d0b32285c2f886e30c2d16662f98617007621c42cc486d868621b2438c871080f0dac20349eb8c0e1cb248fcb97173e247c8e38a70807700ec0c089ea8493092489849f190ba29624f5ca330be600ec59849c197f6150c6014971830228f42a18a4290e3183c0c190228dc7126450b45998a9a33aa297c5f10be6286a204c57f183508ce00885df0cb2203a0e3ce3b025e32fa049c181141e1534504408f884616ba01dc08f03a2024c119808f080e06043078011051610242e681d30c96071c17b852f0b32009c01d8e9904151666203808f002225c4119452f901e4b944f5907d06ce4a2c5e582ab0a7d102604784070126074c11981810c1e004432581c7101e27ac0a3907d0c1a4a12049c40701260d9c1194093811e0744047840713820a2c2e6859910e208cc32581810c1e00440e3880f05ee) (ReplayFast.packedGroup 6 0x3f5497e84770a3e18b208fc4c3004e0e3429c81fb023e12a40aa440981fe01040d78277041e1bdc3268652841f18cc0138c450a0a15c41f381d1041d09de0e880ff035e19340188903008209dc37b8653066a0d241a78409097a1dac19184fd07f11dae7f2854508ef0fe454f4409804e14e429a8c0903f6047c0aa427783a209da1fcc941185630c48e38a4486472a8c5534277804e00a462288af177e0f9c118809b041f01f419141af808203fc23b8c450ed607441b1827706b6083c48f83f9158e06bc2a78545185224fc54e8a43238e30ba1fcc40907f1247e19a8f9e835f1d1c0d78b00881310245728a4714751d1e3a38b91171d1dae23b835b008211dc62286f7066a1dac4818653069214e40fb8b77095a3df47f18fe10b72303a3b5c50106924a1a23bc34903a211dc020876b1276009c0148023103e0cd411b891f0a2245c42768c0092771dac013802908ee008c40f834f0dee010494385350ca607442f5893b18aa30d248fcbf907f123c628e851b1e3d1f6634e858a88ef075407f804106960d3c478834d004e0ddc08381d1260211dc0be87d900fa092404d858a91e34a1c327476b808219a628284db869615c2020c0ff0082220a1c5c4a720a501061a4804085ab0e341c5404181fe010416a84db0c9a1714202805704ee0f341ad8669120512f654c8c27147e12f449e4751a3ae11ba334d209095e1be226dc0ff110603fc02082d50c9e136c2d4905317120d6c25344db910600a41a781d10a050b861e68505059b0b3461d40418082193402081d505aa03fc33484c306ea45540148023069a0d3c0e888f103a2180c29d882104e23f2c3b582b919760b8426d920100fa13243a8491995262b8418d8a3691e316a421580a71829220e96483cc8cd3075416a80ff06ee0dc481a81070da20d3c0e882bd2602178423b817d00fa1dac1704529813602742d84477a402427427384c88083074407f888311a60b5402084770cd21f641e181c903aa08141ba88af0dee08dc3298183066a14a47be8d7d047a3d62457c50513d119a607f8883008211dc2e283c888ef234c0188376808303fc44188d305aa22bc02087d9078607540fd8375069e060c19a84770cd23f647ee8fe116c235f2334c78f0cd111de07f88d3066a0c5c29d8123057a17ac3c980f30c2e11da133c267052114a619a869b1fb23f746be83f51231010616a83c9096e2bac020808f22ea14a42bb48af81fe220c469888783aa0dda334c5130cd111de23b8a1083633d840d8817c896f12dc2d888f10b15220e07f84ad098612a242bc1fb0ed90b5607f805d06960f320b1c2d502c5210e329862c8f5315b411b4323835248ca16ac2d50646274452a4747973e26245cd46a795be4a7c51a40418a72010410542458b1e166c122469d81a60a421c5c351071610aa344d1710a41197e54c8c2315d2309c9408c188b1303442964521a0662e62281c577178615c225ed1c7183d0fee53e8bc5124d0f1e8088b28877f479435242879b2e075e5b587ba838f04b41a04157979a2e8425e88ea82ab071c7cc40ff83a2055c0eb850303ae03fc1fd81d503a206940ab8335050e0af4150864d023e055434442878c9a0754085907d01ca007c4928b95057207440e482870e5a17ac26584d10a420cd40aa8f9d0b5218bc0d28f39180e3b5c28d8ee082ab05541df8a7b0926247a143c5a90d7a0cd42718be30cbe0efc6238c3683af055c2c480ff07f607540e88157066a0a1c15e85e70bc2179442b864d028a123442181550ed60f9c0eb428781fe0fec0ab864d0216039449286bd066a07540e881c9034a0a1c42b81410bba07ec60a80a71842139c62d8be3077f19a490786a4850f0cd424681551842075e2718be282ab1a7433486a509da143c2a0874681ff0fec07f81d1034a055c30190530c9a1a9c0eb82b9124a41ac0aa41d7857a0a8408f880d03f60efc18b415583a20cd40ea848d034a1af459984eb03ae055410283c70a220a1a0ebc69d03ae1ea4191831f14ad1a9e27f8cb516660af41508843023e0e34353880c87f7055c2c483fa90cf221c30a43fb83a20cd40ea81a502ae0fec3438141030608140fd92a50f26278444184bd13c5184e0cc8ade842b194c10a849f0d3a194c3c7821501f2184a0ebc163097a075a3d4c2d5097a281a3a3ca7b097a29c455d855f141d0fee0ab84a8831b178c0a2880e82af072407f818d07f60af44ae80ff02ae06340e4864d07f60af447c8011066a1d1a3c7c66912a6194a32fc3351f3a19a488386a487f7179c15c8480831b063423f9324831b03fc23f82bd078a219a0abc1a503aa072407f815703f6063415e895d066a03fc0e881d5034a055c0fd818d057a081487581c911f201640088f9d0d3a1a6c8d1865f0f5209ec3c7418d853a0ae419a83fb0022144c0c64157839203fc45782bd02ae257677988f882af055c47cc35d13b122be14e886782ae0fea3a3cf9d175a194a0abc33502ad162614e9325124a2f1a16cc589115d03fe07f80971de61cec0258157a32a06940aa91a30f3903fe0e8815701fe0b64281c29d12b90b6607f81570a061d1c15e85e10c461bdc16c4747821607545f942d99be60cd47cc92d505b1140e07f84a6850f0cd40d2826507f219a462b8ede81ff055c0d280ff0e8e4c9412286bd0136012c0a0829d048a)))) (q (q (ReplayFast.packedGroup 6 0x3bcc1ad892485f73bcc1b089d882730a7414c83190622452c0d2830f045e02ec17d83e30272081c14289c1096d04e614e8319062204ec0798a6b13ba059409c88910236230a1f1c29d05320c64188830f045e083435b82fb2296069405d826507c6081c14290131272151c25b43e381e604ec0b2886c85f72b748a58ad7034a02ec2a682fb040e12da17dcad705f60a7477980e106b727ec17fc78d0e0d0bee55b8e2e85330a6417d82ff14d60d0217fc54d068246ec53a42fb84ca0d0214cc9e70be60e2c8e08adc850b07e495440bb83aa02ea0c8c19911ad02ee02082f5032202ec37b865318162a4451a86e503a224d205dc1d100820bd40c8876b017509862cb89188177010417a80bb032210241308c13152228d456f8bfd180a13b42fc862d050a2ab2130ce73041a2a4451a901915bd0856483855f124d06c651f8a990abe2ef205dc1b100820bd405d848d11a6060a05dc0bb25dd083e71f8acc817706442048e7323023f2c67480ba8363010417a8191066a10240d8820f0ca6220c1308a3505320bfc1068e7306b613b42fe82c9042a0d0479c862d050b14742874215834a2bdc353862d0a3a3b7a107c20f23be08543c78614842b477c19a807f042a18542a188ed15b108560d282651a8e24c4467806716a9083e24c9181041e163c7398fcb0a722d9c05d85eb034a0cd430b848d03063c841dc86bd0f21083e4818943041e220c27e835a841f477c481828510fe185a0d8c04105ea06c4204820f06ce0f8c0c88215088e304c17d857b11522b7a1f1c1b1041e0d9c43343bf8c26235a107c04105ea1b5c10742fb86b617d4421420f8322010417a8903041e2ff40d883350ca612b417d435b923e30c217dc1a51dba3f84353854515b5083e02082f51206083c7848551032206c402082f5066a0efc2568fe0841f21fc49941b1881206447398943088e1f548ba419183a207540c8805f0322010414e8ef305ea06c446981c914a60d3c219834b091a17ac2b8857b0c2e1a620d8c04105ea060c0c882fb00820bd449f88b903620d6c2bd89fd041d0d6e20483e30a0a18cc1ad857087c724ec0c8435b83223bcc4a9893b004e0f8c03e8bbf12a245040bd41b19172010417a8459036215ec10787511832309c28f909e85f70a7420482fb0b2a14fc6ea822f1de60d6c529453f853a010417a84590c1a1a0a0d8c1910812010417d82bb040624ec2e68505036210742b842fb9de631144a98a172171064622c819105f6075429f42fb853a0bec053883a8a7f064414e84090b2a37542b5853f0cd121fe250887e8a7f0a746ea822f08b23bcc02082f50a7d22e622c92ee8cd3010417a81910af61a6422c8866832307540c8845900823bcc20482f50576072410185cd0cd2203c0a3466990ce19a444187511d52296a433d1df10ce185a0c8c1d500820bd40c886f708b222e45a3890f155d22e637b8c130dee220c50785130a8a22e20c8c40900820a744438ef30576080c2e68a03207215d40c88a3b845a112a501cef301e21eec193890093f30be464149ed864e2962353c613114511660e8845913da017a22cc1d108b11a663538c1288b310244f6829d147627e4204829d13da116429c838d0dee01044438ef305ea0aec101906b0f76173407880ef088e051c34c8a8d140528ee2cd883a93fb1d442598be093f33bcc02082f513fa12b44fc4a0f8dee2b7a4fec041034a0bd414e88871be612bc15d820718b127b620480411ce6163c11689fd13d9280e1688adf0c5e0c7c51a49fd9de6080c44549ed808210242c7918103f20c124f4c20d25b9278e59f8afd079e2c72487c9fd121e22aa4f0c4f10ac127460cc8342938b071457949898a8642624bec4d10af61e2a4a9c2bb008124fe14e814d178d24ee14e8ef30f7605245e3492186ba1eea383c7070c2d247e57788b991be243c5224887a2962f1a29fc80f0a7d220e1328a3f184e4734574483b9b46375207cc0f912411e463c88137025a31a23c8cc8d025e385a22cc1ef08b23752130c89b04c229723b5c6530933126441d475b89fe15cc7e585368933194c24c81628e0f277467586b78a9a2eb2334c66917411a66475894515ee06646204669917228444878abc864711fc191462b9f0a1abc2b841f5814e07d2148c0d322922714148451f95d228fc18f8c26897b2e2c5f087b111b512de34c875b18b911de66c8edf026237b2204c04105ea193a1fcc4ad11a50e2e56b897d17f50c8e5ca8372858713fc35b8bee851f280c2af8b4e84ef198c558411f9f823b4c0968e4681ff1934306404181fe010477983cd03a2017c08f8668848b053423483e7099d06be0538338823f047c326857b01fe010477983cd053a4c9435e81d5039206bc1d881550f2210cc2f5828f09c609dc122428f8c5609de62385130e0d09161618a36835f047c07f80411de60f3414e86030865047e02081d101fe017c779864f023e09142ca81af04d1083e55e8ba1253e28420d7c049051e162a08fc0ff0082074443e811f0c9a0e2c294804b096d05561398338823f010414e80ff03a2017c0e48ef3079a193c12283b1023e0f7c2e285c7080a01cc4b5411f808203fc43e8886808303fc44181d1035e09dc1af864d01fe0cd40208277035e083c01482370812047c37b84bd069205541918ea907f1055619a8fe51eb6) (ReplayFast.packedGroup 6 0x20ec16c416b82d62d9446d8243127903e6020829b0c0a48ec2518b3505d20cc41734067842a03e4033823500820a6c0eb84ab050e07544b644ab842a019c2ef927d03ae0d2c93e89492196132a0ebc21501f2019c0e480d90e4e075c93e87e123d512462ee8633066d0dd65ba8b9306fe2c1a0c6c04105362cd41744067846a03e4020818d042a019c0ea860512da03e411a804100ce085423f923a80cf04e407c81d1042a01fc07982d109c606943c2819111ae353c609893500ce18e431793131569063611a80f900820a6c0ea818d06ea123e3028a0886eb04e407c81d103aa063410a80f3057a07241ba42bd82d6197a15cc4a72475063609c823501f201040e8829b042a04141a78327031a18142f5807f01e60b4427181a518261e140c88d4f126a18bc46b831d00ce29b210ac23501f208520c6d2b50bd207a40c6428f83d207b460a4215a11e010206ac04901a905ae28885d509da11d45c941538aee15c42d2917481f3192432582b902a603e414d8609042a0a1c0ea816a850f282c8fa8a7e842b0a1c07cc64901f204e415e8183095207440d280f300fe1e1410a886d051e06443b242bd82a603e415c8a0b005204144248a7e81f319240e882b90272069415e8183095201fc07c42bd846a365c790849109590ae632482bd057218240a9829b091e0ccc5ca90550bd20754284448f8272054c15c81d109560af430482350536041424781e90d0512ae42f87290f561d0c3f9851910490af611a908f0573054c324823503a2069409c887f042a21b40c8828f00ce01fc6a24287846a423a0a9c15305720a1a14fcb430696077a143c15303a20a1c14d86490b110a1e0a982a10bce0a1c324813902a60a6c14f85e103a2192c270851306ca2d0a0a9c64902a60754325816b846a074409c878f09562cd40d28183095206443e3814104f60814760415382d608d40e881391b2e0af407981050b2e17f43008785042a21b40a9828e874b2edc353837f15b505ae15e80f302d6192c0ea864903a204e4249878f0956483c60d416b857a03cc11a8139020a05ac2fe8649074905ae32482bd03a204e4079875b02d61e12249cbbd097a124c5c542bd846a0af22c4c07f027208b43e0831b181d0aee5088b750abe29ca11ac2bb0ea60bbc17a81d5040e048c433823506ee060c2548c59240216240d4486785de04e417a81d50176192c289c1b110ce144a057c2f5015e0fe23eac1d518651d4e0e882ef0176192c3a942d9834a243445189ef156a2b2435380671239085610a88fe82d70b644368153832205aa001c29d20d6081c45b8003116e3bcc17a8f2116b203c2001c2f505de04e40a9802707de1f540d28191126a2d74001806711ad03e63e0828f10da06446a68dc700ce03e2001c003187a049c690428f851e29b243fc8a3156a2b2452e8ad511662bca3c7c78f15e912ae4738199095521be46f854111b51f0648688a3156a1f0455e486d912623142af889a90cf210c3cc40f181e21eea421c1b10a822a7c5778bc10abe29123a9c2f502721d4c607483b83220d0418c83110276059446b47fb95ea2ba44e28aee8fab243445189ef15e62ad45648ad500ce046c1e78d26836306c457447cb952228d42af8bb68f0b1e1448647c79282483c49e475395be1d4c49a4799954a2bd4526855f179113861189027014e1694270431b83220c6a270c4e10c8d1e3e574920f15dd0c6e1a08343120e0c6c47f43a58e521eac3e583a510491e164518ab50d4e05aa3adc90d120e21bc1d2892e8ea706441a14751834a060c3c2473b8ae615d428283e8827307440ea81388dcb182c0f882b28d6f09dc26444998392257209cc139030212642898cea8933126409c4699869e0b322e7cb370621143e12e87c30b26139a22cc2690ae50e2650f831086eb45541ba8849115d0cc60f68336859b0c9c166802a85ff00ac1f3838884bb2efc02d8327120200aa09cc22d05fe04e414d84590662143c09c818105fe173c02c805b1de61e6439d825c8b9f0724287813905fe173c0c0908f11f2144c307887e8cd3060430a44d38616134a1a7c73b028a04849ae433185fe04e414d83310c12173c71581810cd207241a792b50bd207ec2328467101e417c04b90c703421d8a1a7c34f0a111a0e082885a8cd3143c09c82ff0b9e38ac304848d03020a6c0e48669003e025c98d81a1024207ec3b14669853617f4407810509010cc6304833103da0b92329cef3048a0f320ebc1c90e4e075a319c27304d615ca2e7cc0d0a1d116630581f108b2173a2fec609064e17a495a81e9101d165e6cb89ec8a7f182485d832f16a1116627f92b4833b0f840e485030bc617747508e4d033a11649ae451f885e10aa287c1390933060430c4459a1ee1f1a170d2c905c1102651e854714710bfe17f82ef04590f8e3c68614815f02bc49042ff85de04e637b80bb05fe1bdc30781388717474c46942ff85fe0d6e303859d0eb504e605d864b027108b632580ba827304e4116887d03061fec0c18e2f053108b609c822d046b072477988d316b2212a116c0bb06b60a14103829d045a40942e8422d845a48c411a8e2e845b33ac1c5831906220c3c8a5822d095231644eb92010ea61624007435b82720d6c08390250ff50d6e35b829999d624ca09cc0bb02720a6414e831906224c94070830f045e)) (q (ReplayFast.packedGroup 6 0x37212ec0a70e4508d602c8834845b262c40c4201912e3c820ebc1190e420fa2003c2291bd60c9400341d59b2e118c42c40b390922002036c0b300d9074693283108393182c0f889bc83630d7c426419d845e212a0c8cb2b08722d7a0c6c42f1ca505ae4c9849512ed059641e8e530462029c8fd41018866040209cc4e1046d04761b387e3101d042e2ce883c820b3d743ba8574820306ec72d40f18296047205dc5a50b4602a2033c63b04b901062278fb6801f0f8475084cd0bc618ec9104003801e010414e86e30176192400780bb0c0e010414e8ef3000603c4194806703921cb2078c1d10272003c05d86070006019c078833301e6010414e8101190604ec46b861302c9040600780bb0c0e000c03380f10666010427f8b8c81e3010414e8ef3001e04144f84067800603cc09c8067001e0104779829d0176000c08289fb08fa4242001c00f0176181c020829d1de64c9445b81c903a20a1483580f10006052442d40f180820724779800f171a1404078400380824c9410388b70ea201040e8829d01764c94007828520d63dfc00191d30901000e02081d1264a01fc00140f98a9e2c02020c00f00820bd4301864901760a6c1c740af81be4c6a020c00f0082040402080af0536003c0f8860701f102be09c80ae820302ec14d860b071d03e64ff82e4815f28d45db8a910abe2b7a020c04105de04e407c82a1056e02bc0c1819d217204ec237845d159229f434f8a1c81f304e400782ef017603e40c181d503620a1434440f98272010400782ef0176181c36881d50bd206c4275851080830bbc0b580ba801f003c17a80f91de60a740808605008210cc1e64041801e03e4080860505ea072414e81d1264a3bcc020906b01c2216a020c191001e040432680f91006181417a9325053a074477981d50082063415c8701166a2ccc49281a503da07dc0fd80e5062a3a8481784e30882305c22d820102150646080800f05ea03e40c8932481f3003c17a81d5008203e408081d10b821934302858d01e6072496482e1079a192431185a9091a08d4085874708e611c422f8ba90582483c5d3410b89c63f246238fc681f30404085819105b2003c17a80f905710646007860505ea11fc3114157894648ea085c00f05e2040600786490175003e007819105de423c0e8829d1de601041438101079a017c62283df0b261714202817100e60e22080c19105de003c0e882870c9601040e4908f053a3bcc08089f920d61c9c07087bb07ba1ada080c19105de0a1c020800f0392423c17d81830272192c08584a9124a0394750857880cf060c0eb400f80ce0104007813902ae02ec0e882ef0b1a03cc08081c90d324b240c183cd045a08d639383dd099e13240b88663080908b65d582bd1741055e00781570b1a0404304829b03920bbc033818310e2004442d41578272192c0ab81d50f961fea0abc00f0082074417082ef0082003c964864b00ce04e417084a90f32060c43181d51086055c0798101059a0c9c014819d17560f8424e92210456168c31d84cd02e202a4202844906e5067615d8abc82af081c4eb406780820e2c007c19d001e074409c822d00ce03cc0c18a9102ae0af456f831d08e211cc2ec83fa845b067400780bb05de010409c8067030610f460e419d801e01040e48067020a3124007804106ce02ec17781390dae12b42bc4067801e163405d400f8c9607440338609053605ac020813903920754007822d033a195c28488410e5908b62498c0f0636441c11a88de801f010409c81d506ce43cc00781a50fea12b436b822d074a3fe218dc49310de150411acb9317ce28c43d8416b83a205aa116c4ad0dae3bea0b5c64b05de019e09c879906362b7a020c23500ce05ac14e887d03aa08b41a7848f00810d3e324822d82d60744033805f046a08b4033816b10fa04e43298c3e845b05ac14e853f032304e40ea822d186505ae03382350322010414d81d510c2123c03382350322010443081d502d604e40e4858d01e6060c61a92c9069e1c9c6028521163205a21a7cc3517560af69839298842b025c02541918c92019c0c8829b0c1207544308a088323075409c816b00ce08d40d881910986060c344419180ce04e436b84ad11a61a220b5c067046a04e40b582d90082074414d81d50b1a03cc08081c9069e0f340c8864d115e060c1f381d797562e0a0c8c0f3091e0af20b5c067046a38ac05d864900ce08d426183f880cf019c11a829d03a205ac8359325124a08d403381d703aa0b649929113034a0644326849911c212b40a08e011332012a0c8c067046a3bcc14e82d900820724992864f0c0a1a0a0b5c235042a193403381d5032204e414e81d1264a03cc4928315041a05aa10ac23505b201040338ef30392075c393829d050e18143db814f1841064616c823500ce3bcc0e481d7264a041428781d7046a019c77981c90e4e2d141f384cf264a04143e18121053a04e40e8821505b2010407984d32416173c0fd81f7034a26643318785181e06443b1870d0d2d0b66324864b050f04e43ea41d7850e08d403381d7264a072414e81d113f2085402084e30c0a19340ea8b35031a06940fd877e850f19240eb4215853a3bcc082880f064e17a47b186010175075e09c823500ce0a740e881d5264a03cc0d281d709c60b443c281911da1075e03f84dd0d0e) (q (ReplayFast.packedGroup 6 0x13e418285ab06d60edc0c18ece84ff109474f8f5d06d2182c39691fa83ff394c76a855b0a16004e20c8ed30026322c0fd8eb1040a3ae421a86f50e4a0e741d08ecd019a10740ff40138a360ea400985550b7216dc75c8ecd03ee1c147588b971435004e28d84190dda1bac3608667070a00240098eb103f607dc64588051d7109ce1849162845b14a40d4412998b2122c116812902663182116c48b0d7631320f6c7911175078e2418730835b3acc0be4151a3ea0fa2080d2011f6103e604d8e86816b0e6404e804a80830cc405786090fea0a9405a864b0c9212b436b804101f214fc1ac8041020201dc0ec410183b20dcc886834b24023ec420240f9834a3b3c2af8265181e03e45c140b5815e19243258688815f06b405a81010c16414c15286d70af2078c24e80af054605441ac41e3a0a61b5c2bc8f211bc6143c3504101816a06b408081e30dae0c8c2bc8513045a0d6428082e325fe012c0d4930e83c702d491d41518a0202cc84682e2820348ec36b857906ea09fc7d240b5835a12b405a84f50b2e130c30282a50b8a124c01382a7206a4b049098101041625ac904903b013a4bb2080ccf7220102d605a81ad02a2482425685190c0a0814290865b05461c4c08041518b8a12b205ac1ad095a129c05a83f10c0a0a9428c886505c617241748f630b5a42e484681e31092380205ac1ad095a146430284a702a202d487085c50fba2da44b741518c0a140417185c905d205447b1908d099502d61ef81a5035a12b428c82ed0c0a0a9432684a709c607b41b0802b10724a0c34182e924263a3497f8337014e09cc22b80b485db0bb41cc8f63014e0cdc29043df895a18140d68519053902d635188dd016906b60d683318c1e12b495e865e835b06b432581ad0d0e07ec32684ad0dae0a2c2bc83df06460d640f48727045a040c41483310b0a4b7c39743df8af23c846f186970d410dd67908de306ea24244df837f13390c8e36b84ad034a0efc76741ad83e21a24343864903f607c4344923b035a0c8c1f881f10d1248ec253844f03d221941ef846304fe08b43b6903506621f7405984d30b0a266456381a9199a4c346f443238d1248ec2538323034a15ac280880c8ad743cc0f643df889e138c1048f3d11ba2d6c31c819083db069422784e30d4623746648de502623b420d6c1f10d1207b40f4923b035a07ec2b541ad87e201dc253817b06c20f7c0f1884b035915ae0f8868924760c8c0f886892476129c1b08397034a18140f681e907be138c34c82651e721a9c3b681f70fba203c41c868308060ff42f4824b003238442b581ad24c6057409888d10a8a332a353c1a50d4d0f7e344860507be118c341802a8d4f138c34c88dd199204c46f246a389c632a43518a4f0e151a8e5a68cc88d3f3db40be46999da6311c768469790ca0782344c4ad0d591a1e0f481d88d070a9c83f41ad866e06b2020c3c70081197e0c08fc0816b33247688f191f8e3e9c05a8a1a8a27177c289465b9c22195e880824a8b771a5c77a8efd0b763b0a329c42709c918e65ad84390cb516163e280b283bb16140ee435392ae17a213fc27f1eba0e5c1a984c88c67072c54d4613a06215ac3d493088bfb20e434645d589f248822c8c4250b21173e30284f703e2485c2d68349163d0cc6280935d066217222e2c605054a07622e0c60508f20d944af40af8c1602ba269c3e7070e11c2003c2a31bbe134c746832d0b1a001c14487a48b2f07c4290458d82920c9a06ac13d21dd01d603a80d48b1316b4015455f86ce14fe30582a5095a0d84407802b093a1202297c16f0495148694182ca8a3f484c61044c383e2130c9098c210a331814289c5e30bce4ad2287c4c322262192280d2130979130e0f892c325820b8c35c86ca87bf118c2618e4d1d42179490982e707be423227ac60520a607c427f853726aa10b435544e186c2211a24ec2a701be127226ec2a31bbd099e2948266878f0f1c60744d385460cbc6ef44c39c9a488405b89990e1912f62318c20895739341f08386893b07c4960449989ea2d22057c0af2581006e112801a89271f7443d885a83bb0cdc0ee42a5804a0a940f4931a891f0a2c389447d86c20fe2170c47d05c215441b388f685e3018441a819d1ba90b8617882e088fb183c0c1887705c1117e0ec81b71b11116e0a48314870f147c2b842e1870e153428582e0870f142c30c875506ce12841c3400f801e117c2f1845a88e707ac0ec400f829a003a238d2770509117e1f091aa88b748843e28d528893419435190ee87f30fe4426443d9fa61494791441b93ba408a1c5c54d071508d611482bb1bbe08d41894409a53e25f490f43fb89da27321fcc22f10a50f7e23187e8879b112c52843a58af61fe21c7c3e102321f342f187d685df000c31382ee85eb025451742efa3b60bbc17a438b812a28ca1c4c3cb041a15da1a7c18106674b4c30c432989fe216218dc18123b50bee2588b6685eb15344cd42ef8a861bdc001894f05de192c00189b485df16d42ad896510ea1d643ae82ee85e342648dd864b146d0bbe8e6831f067e06540cd90a12126095420d91b085c314bc38342d983021022166c18121310b064a58614857b479c3f742bb8a0a30ea15bc36b12f10a8604b8800853b000c82040bd817a1d9a14dc60925d10a1e02d87a2850b47143e140dd8f92) (ReplayFast.packedGroup 6 0x40058c9f01963c1c0248f1307ea01b41e9823b047a156c6d18efe809300cc64f80491d3d131626180d31e2a02ac04e86d908760fd478986ab1d3e3c5c1dc8137193d130e0698f15013a0e742618f17073e44ac788449d9b9a127478944c3813a1aac0698f151e220e8478d44a99cfa484c712449d82b6057c73e80e11979034e06680d30415124e64f8eb109170eec0988483a2263732228c5a91f9111360a687828883192421ac2f30985003e007805e884f114c98f441d8882292a17fc14f05fd10661b588a4881f0ff422741e383c61e221f4c4c51c4d0f7e23f810c870f046c1ce90f3024639620f3c9b10a8226aa0dfc1e7037e37521bac965136209ec47a436f8962138a1acc02b1072461a10cc111262e08646f14331870e13220f9ce5316ce33ca0e6d01d0c29072617986050e11058627b8603165902be1988161162e02bc58781c916264b643248b14839305843258b1682c3072458680af161e18948738a5f02c215ec2c0858316262c4436989110c9a00c44538b1503922c3441e820d04862be41b68aff1be649520b0c0af02c2270c04a89f321ce297c0e68b1303e62c5430282a303922c341ac84f91ec61f4c33781cb086603ac0154359812a27cc8738a5f039a2c4c0f98b150c0a072458682f303a638da0f9c0af17e22c3a0e6c09513e619341668b14839302bc587850b0fea2c5c0b081c914be2aa44c48b15039a193458941cd863a2e720e4caa903922c440578b0f0a161fd458b858302c2073494e89f2839b02bc28587f5162e2cbc58741c9815e142c3fa8b1702c22c3c0e490f116290726326850b0fea2c5c55480af161e2c4c2a085810b7e24440578b0f0a161fd458b80950e3627cc18c84dc815f2aa40f9860f03921fd43e981cd13e6000c17980ae839b07243fa8b1725660732198c00312e50bc6179869083e707243fa8b1703e62c4c58691e3162907ce0e48b0d039a163c32681f31629091e305897b0546446a0e4c1c9048d0736178890306622c4c37281cc86630bc458a833123ba2c32198cb4b048f000c123897285e30734164c4ff0f5e4a1a0e6c00312e6073458a81f3161a2d2c123c09513e507ce28587f50b422c5a0e6cb1100061f4c5548649162e07343268b13039e38344f941cf85e601020e6c649162e2aa4301800312e613dc5a5853713e6076c47141a18bf20b220cec06908ca119c23185e70bc6177c90081a508f2192432688810352026c0d081cd07d206742bb41cd8bbe192423285e306ce138493c81f305e106862d781890b5503c623285df0bc60dac93c84670bce062203fc615213217bc59d403f84522a5201ec03f069601fc1f783e908524c7c2e681b722ee091c10280f1105e00f40d1820305f2203203fc07f007e06842e6834b0852192c02e81cd039d0ab60c08b28839f139c26540ff83a601f203fc64d00fe1b5c1b5818280ff0d2c01f81a10b9a1c3c03f842907d6192c627864d01fe0dac45281ce81ff214c1b780030c9a0d641ba869f01fe0cc415682b481ff03fc71889b286eb47ac08643598b9a163c3268b0a81ff439c7188a9080ff00fc0d085cd069610a41f5858f1eba192c627864d01fe01fc1b584a9018d0cc64cf9073131d0ab635992b121ce267c93389ca80ff193445281d300fd06e637e8960834306e43258c4f069601740d091a9163d06860e5834b22ee06e42e3883d07d60274263864b189e01740159315034247ac073820504062032100c8e911ad06e62e3834b00ba06e421384cb039b11ac58f41b987d613e42b9882f22ed00fe59c841d23f60cc4100803f0372072c42491eb08e2177c265844d07820f0c07381a7025106e602e84f90702113439681b708b106d60dc82ac81ff01f403d81cd08e100fe59c8331083a47ec01f84f900ba072c3938355099500fe100844d16721074325803f076a338407f403f836a19dc01f8e7284032ce420e91fb066213e402e8f4308c634f41aa8201036a20ac1ac8c090ced0d662e084ac84032ce427c841d23f63d0c23183311a7a0d5432583590c0a00c40e7cd3d08c612b441581cf04010d6659c834b083a13e48fd8f4308c60cc469e83550726338422880d3019a03e4325860d0396162c30f882a86ab17a40dd80ed10910cc6325866286472b6c56c42b394d62b7209fc60f23b6004401d81810aa213fc739858f027e0acc29a81bd12060edc55f413f8bd6476c30b848d007639cc8c08829037a04fc159430986d60bb2182ccc3199212d463e42f7861203c41b482ec81e303c4176411780060bda078c309036e016c08b844d088a03c440881b082f304b40978c9881e3045c7b0830900b606dc182881f06d6419c81c80f121b24d2208bc309036e016c08b81b122ee184c2e64117860a0c2402d81b704d644f40bc881f09f24c042e3928505d609a408b82df184905e62e682491d6605e2184c64d114a0bb2182c05f264d0bb60db800303b109fe74685e50231097e0ef825d22e907fe1aa8392816302c436f40138ab6142c76a8e5303fe004c76441ff9ca60d2c41e81b709f23b4c00881ff107209fa0ffce53084a0d2c41e8ed509f2142c769825f07263b4c76a836b076a0edc7668ecf20a616dc0ff85cd0e3d097e2ad8a2b0c5640f4758839d1d9a097c28e85b7081e161c2aa86f10de907fe72981ff1d9210940fb86651ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x256405d80d9939202c205dc0bb152205c4001901f12b102ee09a8a630f3a193405d82f30b9e43cc545815f087e29e205dc64d0006256409a8a8f14c6275406c860303a60db452b890514d2113c13d843914f202ec08d810f1c7207f44de40d9826a193406c417194c6125c53c40d981b22a3a09aca63026a2a443f58a78826b000c4ac81350f3a073a0afca8b151e15042a48a8906d6298a09ac9d514f2046c09a40bb886e02ea09aca5713aa19247658a92821f29e44ea86490a022a4c130859f150103664ea836b14c629e4545837f0a920e1a067ce65016103163248260817729e44ea811b0c9209848d98e3b10c6226205cc5470a962c9a03cc0bb0ffd01be5b88bb680c7118c75b401d857e3eec6658fc11aee3d4400083ad00dd003e09a864b00c601e41b0846306da0d9c05c800f00061c0c00e827680f304d4007864b00f20f840af80d90d022ac203cc18902fe000c09a800f02e2043c32580630c66063c20286c921d6030c062809b013a1734972885d019e062c01482a903d6214c6ea807905a61aac094418b826a05fc007818f0d92192c0318171013a062a0c7c64b00c604d40b88633088e110c1b980290317139c05941898c96018c09a81710c660bb20bfc00300390366325806307c2036451d840482e30094442416597961bfa03cc01d026a003c03c86c8803b192c0b2801c80f304d4007864b231a4d5403c8999101105961ec84e682bf192c03183e101b21e2c11782a104d1036606c8395058a0bfa09ac64b026a139c1458135085e110c2e64135a38a04d48d491c5099211a43ee4135871e000c00e40db8442107206bc3250ff1034e1e1858a819f43ac239820a8197131c7bf40c186360bba05fc0e102e20422058c0b10006261405f891b03a60ac45bd40b1818202c406080bf12362ae40658319063e0c745038a6f0c9a0a8c17884dd17020c3c5be89e916fd032e00189850196407431640cb8182193435f8b808183000c4c283ff1706060430a85f116dd02fe55c80498092281c0018095130901263fe804916fe02fc53782a3018218140658b8104f60bcc19f831905e20b945be920f16f613e41a9818881971934060cb83030242645c291db16f6192c5c086150b7e17bc2bd8b4b16f9012602480bf8006439c4c240bd84f63722024c0bd0ab619345c185a1009102f62ad823b152e2e044e888b0816319245c2406f9f66190a036caf11f3901ae185931c8093192c5c24047906a0c5201cd21902c900de2589038806b18444d94001800200d40d48eb0806b000412a8c9f006e389409680351e2d00de12a8c9f222637340998f17000200d61e2820512d500ce06f83de801703a409040018002327c0058f1717d204d4241400180021d3478840018182354402780c91d62032c783800b1e2e00040698f15015600cc1f983f51e260d2c89183e9096239f40af817f006a050c06b80db0242389201ac40b00721a4c85b91570dc219ec34a82fd04f2067a019c0d31e2a102c0648eb1018235440058f170002130c50c86dd0db6433c367866b0ca2373401980090706121c8898e24806703046a880c91d6219446e680ab00d600cc0ad815f09620be473e400b80160f140658f070002130c0698f1513323c6c2de864b164d002e0238c9f1aa2130c1dd8097013a026c01a8eb110263c1c36e80d31e2a002c788840b098600da01ac193092500ce055865100d6191424e400b9e9e000678c80011e2200cc6a880351d620324024800b1e2501260648c9f005a02fc0698f15081a130c6aa80cf1e0e032464f804f0072034c78a840d098602ac04e83f306fa3bfc1a5824f07d6156c02490d3222a44148fb818b0951012611e824f0072086c0d58849077602c40c5818f1cfa039c7124035809e00e40698f15098600d405e8255193e032c0248f06806b02fc0698f15081a130c12a8c9f01963c1c129824f1e1e3bfc01a86dd0db6433c367866b00da3c4c1a383f515c60c841e884891cfa12c4712830b02b101b6055809b0ada0df40db8da304ae08ec185806d00dd0df61f9834b0e1d09560218193091502fe78e83d3009e00e40698f15081a130c0558255017e1b64379837d031e12a2024c5bd1e3500ce06280c10415000678c800100663c4c1a880491aa203147838255049e3c7477f84010e1d012678c80d31e2a103402486730dc200d41e9cf07019e032c24940499e3200040198f1306a2025c0248c9f019603247838eb104aa093c78e8eff0e1e15b41f98b630ca237348f581b7005501260698f15081a0f4c78380cf1d6201240988dcc87a7130c01a86dd0777436c321406d82be39f2024c04300d900ce0698f15081a00cc36e90db009101b688983ba8093130c0238d510c861d3464f40478182030c24940338986034c78a80ab08760fd46a880c5006e3c1a000c0d31e2a3c6420684c30002354406080c501863c1c01b8c9f0066034c78a840d01561b641be83bb242639f201ac4c301a600dc78a400181a63c5478c840d098602ac04e804f0002389401a818f0de619fc36c86e908760fcc1fa8f1316ce12c426c84850d563c5a000c0d31e2a3c6420684c30156027404d809700023ac40648735193e3c1c01680470cce1b8401bc7371e35002e64f802d01a63c5420684c3265d000602780d31e2a3c6420684c30136131436680370066) (ReplayFast.packedGroup 6 0x15da084c02b259204220bccbb302f2073a123cf731f260cf4764421b8036017a0fec111002246b46f341f5951a17fc5e641e7813644420e7cc75026e38820e4d0f30df107161cb8399005207d20d9c5410a8a2c9a0d5c0030076073496941a1a0ca03620cfc003000d062e4b8854d05b10626001896082d72804600416980064d220afc14905760c9c42982eb0ae50516179800302ae010208ec365108d03f62738e4c81bb051422c400f801e0372059c11d090102be8e280b280ff141416a403193ee2c840af816b00fe02bc018836d02d2060484c9273115a03f458441699156492458340af82be01fc0e9805e80630a8c0b493350062074c0e583d5048e0624057416982d2072c2d081810fce091c439416983a60a8c5a3891711562bf459f87f70796278c9248b071c02118c268915b02d230120c4cac70b322d1c3478b1c80ff057c0b5807f015e06240c088c083130db457e864f09f200c40e988ab031e245a03fc2a303120abc0c587df1652060403f418b895e37cc10390712236043416d8b290302275a0c4cdf3094a0ab47e0416b82be0a8c302923b0d1a129a0afc15f02d60ae20bfc1cb05e6181427c91e703a6173c147825f069616220b5d23b0c0a0d940b591e70bf905ae1798b2b039605ac0e9823701b218145938b25122a15fc1098f511ea60adc2d4416b8c9a057e8738a67059a2992065ca2f180e0c7c56c400782be26bc0d989b1038a26ac0bf89ad000e032c4a791af088215344d940cb819626d40af89af036607f2003c15f135e001c4c089a10196264c3859146819719240af89af02d626cc01d80ca82bf25940bf89ad02be03640c492eb041a062c4d99019069e253a0c5c649031326d40c4894f02be036414b8a4112ca156c0bf816b0476406437d81a0831326d40c5817f135a13fc0c4857b03e216aa0c4c15f148226d48a7899282bf001c0bf89ad09fe05ac3df8deb023208a439089b50af6062485089b30c06057c1518f631fda0d5a0afc17f135a05ac4b281b313621efc4da815f129d06264da8965063e067c4a7413d943e1372003c1b3136205ac00381d31356153c4bb83670279057e706929f074a26ba09ec0b1000e06cc4d8817f135a05ac0e989ab0a9a26cc32489b512ca04f44a7923b088212349a1413d863e17e4316862f0afe26bc204870a800f06244b289b5000e253c18f85f9036626c409e90c9135d04f60bf89ad000e253c4da896502d604f41068229035504f69599322800f001c4d7816b0197074c8d789aa800f26d40bf89ad213226cc00384351341001e4da819f213226cc0bf89ad09fe06cc0b5875f027a03641518f631d1a046400380ca827b42644d9855b02fe04f44d6816b04761bec179815e827b25940b58303027604f443a928f0d8d06ce0d9864d1366192c0c0864d24e226ca0d9c1b302d6074c4d582e124d906ce0b5817f135a06cc32589b504ea0364739820d039247c44a741c982fe26b40d9860b04fa05fc4d6860b02d606cc0e4864b136a09d406c8e73041a13fc4b28a5905264a320e4c0b10c9605ac0bf89ad036609d406c8e73041a25944da8a41251a1764237847502660d020d9c64d0c9626d42d089b282ff05fc0d989b3038a19340f341b382d6150c0e989aa82ff145c0bf81b324d626ca0e2c1d302d506ce0bf89b50c9a26c44b281b319be253a0d9c64d136205fc4da896525021c6c06c819f05462d5c4d7419f82d60c6426e8a4082ff192429e89b282d7067c4d881b3135a05ac4d9896502fe26d42fa858119be18b44a78319039229020d9c17f02d626cc32681c512ca26d40d988f51362387c120894e838b06cc2c789b10af625944da816b136623d494f894f05e645bc18c8691148106ce0cf89b1135e05ac4d981c5129e259470681b2838b067c10d89b1135e26b40e781c51355090e3248450843705ac4d9819f136226bc32489b50afe11044c9868f1341073e0b589b30ebe073c10d894f047b0bcc2e7421b82fe26d44d7819f03fb26c4706896482ff05ac0bf41cf935a05ac4d9819f1362073c179894f12ca337c0d941cf935a264c2fd819f136226bc2be84f111ea05ac4d98649136a16a47e4854912ee0dac058862d0ac2117418c820d0426176c96680d8836719244da419fa4da05ae0b5819f135a17bc3258b05136105ae0cf89ad0bde05ac87889aa833f06cc4d5819f129e0bbc2f981cf136a47044d8813f0162127c71841cf8c9606cc4d5819f129e17cc8e089b0833f067c0c092b924e106ce0b581b3136213dc3078607033e4bac24d859d19e610940e784df0a6e0ed4355830903ee00d420341cf8582067c2ce8b4a8367192c0b5419f80760cca0b5c16b0b4226d20b5c8f509f205ac43a819f031e26020cfc9b50c1e0da41b6906d03664d141f082bd20cd05ae4da860f033e2604229836902d606ce26f91d8833f0fcc0cf81b3107a48642bd89b50bda072c76c8470836723d410682f706ea08fa0d5d1f101b1067e27c89b50bda077c2b881cb17860bdc2bd89b1033e25dc0b59096833f26d42f6875f138606c20c7c24307121fda0c5c2cd136506263248333136505fe32489b282e3174c1808ef109ae17640d9902b07ad057e0f88000826b12dc169847681b3000c4ac8757017704d454880bb02ae000c06c8958826b06044608a78821f049c66540bb8006)) (q (ReplayFast.packedGroup 6 0x153402ac6150be2248a01cc649009e020402a8039125e2f845438ad504f602546e4920f14522fb495c8c0480ab19240278081007201548ee8acf1506022429e8bdb06b602f45ee40898076151c1ad8bda80ab24ac02a808924621fc4496408985c248c495c892c80ab1664491403980aa24bc5438ad504f6372401c8bec8103013c8738a6080ab072c02a81cc8073072c01c4055807600e627c815306d200e2027c0030c9226a44ba8055000600ec2a68547009e268c4d283690c0e07ca02ac649000626a402a85f11321015600186490c2a26a2027c0030076151c2ce89a4809b086c4264047a0724aba00cc14d00be091417b8046801b006400686690bde20b402a92b90032035c006c0550032022400687810be6408c30a85470aa620b40268081009e1efc399836b2469013e0278081009a074c3a2404f8f7a1e04040804d0112015494f857b0da602540274081809a003400c87bd0f0217cc30a8547105a153404480550e7a1efc3fc92b3109d01363de8df9001b1e0402a80190f7a183c2f98615009a0c7c94f857b001a145c28e8081107a28ac08b8000801b1ef400c902300aa156c006808d0116161c37a90dd229a071c1634081803217cc30a92310a3a4bd4040404d8032106c32580950099022604481510f5a056432587a682b3006404481510ee617cc30a87ad00aa15342a3879f105a074c1ad415180aa00643de81510be62ab430a81db1fe60134001864b25521da42a3882c82a3000c7f9874a81af0b3433485f110290206001876080d70ba413782e680ab0064029c03b03561862028c1810399013e001872a803300643de8051009e06640b3401980321c72026c0030edd006641f86490032206c0288055108a130440340198c92035c00c805f00a61814179804c80a700643de864d108a1ce441b82410f010136151804d00a201540a68e95062a08bc2b7872c80373d740b240198c920544040806b009e01540298d610032006c6bd92ff1021006e02a806b009e02040ac8d8f003609d20acc081009e01540358019059e1ae46bd815103ca0564693801b1b1a05c424484851b021aac6c5415183ca0064040806b003619240278055014e0b3c0ac8d271b1a0cdc6bd8151085a08946c0415180aa013c13b406b803600640f28081009e05a405386490852109419b8221032e0564129916318a615bc2f486050c0601ac4168a2b02a209520b4c01b003207940408169044219240278053009a1ae46ae822705064742113c053009e16cc0ac8d231aca2d9c36a8225891205c2110c0810032192432b804f0102014c6b3801b0c92359412b8d5c82d3006c00c81e50102013c3f28649044218143018335105a3d74515819704aa05640b44221803207943f286491c22065c8b18c530d0a094a0cbc01b0c920204028804f1a7e350412b8d3682d301ac0a8c171009e095c6c384891a5901ae0278d7f1af2349424488068037079432484e28033079404081510c92193400c8653010207940a886490c9a0064028804f00a6006c6998d3f0d8e05ec11482210c822d8c6a08d39050e01ac19c86bd1a6e347c3148489102901ae7b1920122fd006e0a88081009e014c00d830b23a2356c7598c4b0c42350c691812d1ac5006e00d8149010207940a88a4b0c9219341fe801983a6013402a804f00a610146b082cf00320894110806b011e35ec6c7903f1b1a18a40cb41518c92089c0b481e5010209f414985b304e60a5c1f681510e261814840429781024d4a149c30b045205d490083ec84fb02040f2822720ea0134389882708520a0a113c08102d219249a98081009e015416780531ac20c2c6bd822903ca193413e4169844e05a213ec04f00aa014c6b089c709ca09de6c782759b1a095e314884482d3020416781e50292015402782cf0bae352c0908d27025a362c23f8168844f079404082270c9209d402682290e4216342d94227809a0fb4141871283cb020406b814d089a079432484bc83cb01340a682cf00a2014c0278d33044a089c0018eed029a0b3c94a894903c9089e0a68eed0c920f641ee87a1097a139c0f2ceed24ee04320cbc05500a619b206bc64901ad05c63da8815063a1e5a040c6490101021e74682ab00f10206326805100a6211404082770f790206040817100ee206c0cb808709aa201a0cbc0771d1a09fc11382ab109105c602a8053106e211406b844d1cba20ca06bc84501131ef4028805304ed021e02887ed1066065c40d40818c9a192412b86490c9a01c403b823b0102021c044808b009a01443de87ed106e211413e881b02e2036406b882d03ca201a13ec7bd00a2014c0a682779de2036213ac64d04af01540298833106e397442242559aae36542928d8484a72de484e413f84521f3417585748183119c2318465044e00aa01ac0c1246200d412a8253180e04fc8ee8c1084ab095400180d921ce001a12ac5ed04aa19a417742558006094c01a927b213206042a1854d000e095409f82f484ab2d6c519921f15b900d60018253006a20c480f8253136a00d63078255006a38c212ac2cd012a1d2471842538006001c32591db03020e2a0d0c1a1000d093e1a4837082330c9c127834b02310426010801f0211089e0148226831718540c580951371089e2838226839f016c0e74227844e073a127c02b106a43a20e7c5730d86) (q (ReplayFast.packedGroup 6 0x2968f38bd717b200342a981cb00620da40d8925d063208340528095047e23ea02ac2130b06278201fc4eb0a1900ee04a89e4801b00ec326800c8077000c5eb8007118e00fc01d8031049a185c24a8ba280770dac01d403f81623bbc5d1403b811a02f41778a22801b00340018007118e03dc0d0400d801a024c510400d8546023400688cd0c0a00ec0c48196807700345ea803b17b20c6401f88cb0afe18b42fb88bc807f0c64006889f17aa00ec01f916f10d500fe19683190e322f641518e8d007e3dfc01383290e362322006cbd500762f6404682a300aa003456a87b9121606cc18c832d031e2b4c746803f1efe009c194871b15a1063e2bf862d0bee2b02006c08d05462f5c302818f17aa00ec02a8929103a2f641518319065a00345e98e8d007e3dfc01383290e362f42006c8170afe0d048ae833f0c5a066c0ca82790bee18c4209800c83671814151818e832f0744173418f8622499417982e68317123491c405580aa0d0c566403b811a00ea0c4c2f3119906163268a8482e3154c1b5803082bf137411481d7065a009c54a414b8006259a07dc003137502f615f82ef119e000c8d98006817302c407d8006814b16e48504031817a02e400180070fb600c459180a502962c8427b90e7017603c47b1414b8fb6029405c80bd0273142c0a240a5817202f417980bd033e00c459180b10296414a018c18503a6057c05e8171030a19345938189027217d42c0929d213e029418c84f923ce142c05e8003039600c44fb89550c0a0bcc151835310b504e60c2850b02be000c09c897e831302f40c2864d164e05c40c4827b02be145c2d48ac70316000c4fb8cdf12fe46cc456805f258a299a0c5c0bd0c9a2c9c28582bf00060bcc018897f15f602f430280031f3e38dc0dc4189830a057c2858003027223ba0c2cb21030a02f20b8c0bd02e22c840c2d1070c9a06ca0b8c18902be142c09c415f8c9202f20a5c48d245104e604a8030821701c426e82a3143e3a342c68720817b2ca404680b993ee024e0018095000d00e602980790072000c04682ef000e02c4516925f119d00e60468093007202e2049c0930ba100e60e5860f09f2060c8f38093017a20f40ef85a3069620d43c6872d00722b2a05ec003017a183c6f9901f000d02f6049878d00f208a430784f906d2185c91a8171031e0802049c1830126014c2ce8e53017a3a7c67940bd8216167412c8369036e07cc40f81d30179024e02992b9027101e604680350532052c1b48078810f0aa43c3407982960234043809300f2000c83781d906c6052c049808720de023432580790006076437b84f90fc6060c58f92852171052e046864b012601e437b8003030a054c0af80270f9e0d24794814b09422e1c0cb415f8306023437b8093000601e40c2808702a613e40d58b1e82a7023409cc0350531021e049808d0dee060c043808d0dee01640498149029a060c09c8b1f08660c3414f414b811a192c59383e30a8e2c8a09cc08d006a192c04980790dee0bb409c92eb0315021e0a4805902be08bc186885a80f31bdc02bc0570e260a2403c827f00ba021a03cc0570e260a2402c807880af015c038808700f3052403c4093811a00d414c8093011a1bdc27c81d302960f840a9414b8306023404981d30dee479c27c815307ce2c7c0a581aba50a4c0205cc0031426439c30840938172074c325808d006a06ac09c86170be6024c2598a22835700d467540b98c96023437b8035017204e41ad818b97ee151c5fd4139811a071a05cc0b9011a1bdc00181390c1e060c7c5917516860da46f940b9811a1bdc00181390c96060c30c835b22ea3e2c5a183690172408c4728553148504e604686f70306000c2d281ab031620f411581388317000c04686f70b4a06ac325803506b622540c541c7806a273a0d5c0a70e2a088c8ea873b1bea47420cbd01f1335061601091e703b1060e0c2818319d106163008bb70162117423781838c02060a0b8c49916b9006e00d8e5282d3400c80684b51d5d059e17b842681af078c5d880d70f2905666718e5702563b9a0a8c4f70c061cb2057d1a9015d03ae99f822903be1ad47a140d791e210f205ec35b055627aa046c6690be217bc001831b00a2265c4ca81810c3206ac05e859d09fe19a42f5860f0216035c6f98d9306d206dc04640d7830218641b592bc817b060484c8a0d0c3100360068e6c803b13dc94d860b0cba0d7c00e80111072456c27b83b7017a2c7a00ec4f725362d2c27b860b071a14c42d6801d23ce2c7a00ecb4b0a620da41da83b70772005c12484fb003902f6075928503c102360d591e71ca60e043968b66811706940a04089835e139a040c4d5142901560cc8acc809f19245ec401597b200543258bd4802b00540e9808b17b200ee3248bd6802b2f64324801517ad00e61b491fa802b2f6401c804f00aa477401d80150af602045678089030216fa044d1dd0dee288c2ce91bb0a8e2f6a040c0890dee167404040898c120a8c197866f149240bc13685e91b4603ac0c240158112182400a82a3065e42ec04587cf01ce19ba045d1dd179d02268ee8bcf0dee394c1b48b671e52020604a8a2504a22c1201dc5b5010200ec05c87b281032aac3fa85bf0af618542f985ef13ea2d2c58d405597b2244c040892b00aa00ec2a3892d06d2181c2ce81f28103) (ReplayFast.packedGroup 6 0x1c614580710c964cda038c1d300c601c4389824b0182083427781a901a204e2038c0c300e206a2061c1a701a2030c1258713041a03040e9806309de04e62b18560807707340738171031a17dc317921f063200ec09c41cd89a21c0c0ca41c783a606ea0e1c1d3018206ee8b880628373001c04a8138836f39ec006406380c62ff2037c06300dd01260318048836b018c0fa41b380c60efa0cdc0631809065e03183c6832b018c168418f80c61dda0c6c0630d1506260319138830f018c803418580c6155a0c0c063179105c60318bb682cf018c56f415d80c62d720a9c06313dd054603189348293018c4a2413d80c6303a09cc063146904760318af681fb018c5b640e780c6304a072c06311fd036e0318a4c81af018c47540cf8a8a00c2060c063181502f61858e10817749dc00640b788c60032031c06302a60dac606901f033d02be23184650bc6073c06040a5845204f445a8593111502360a4807723a2443c06d408b8992003203ccd3d0019006600c816680db03dc15a406788660dc2031c08d259500d6564808d006a018c56240358c1e00d2031d2cb255a0dac0c34035806a2b22029c33504c2035a027c1170115012608b83bf034a3b42023c5231d6900e601784dd045204f41bd8c38803b169c20f8660803712b4423400f8396074c8c0858f12860d2c4248e9f0092011a000c00d001e007400083e50b46394a000c01b23ce1f3c000801b06d6007401c8c05030613e48f3802508d61cb41c080ed0cee132c332863b02c9007600e800109f2013c2b88053007a193a029c4f9009e15cc0db857107ca09ac19b84e7015d013e27c91e7009e072c39380530b26139c05786b880a7373c198404f80360d7c00e804f007a16540ef81b710aa074c118404f80360d7c00084f923ce072c0e9872710aa097c60a8271009e18341aa8c20809f479c0e587270a3e0b8a00dc1cb003a018c00d8053009e0a12029c05300ce0a12029c1b7037618d441e401b803a018c27c862b00020094838801b0992132c4158355091a17ac02986350c1219dc0b286171809014e00e806309f2006c26484cb06aa0004306801d004a018c00d84c909f202bc265835500a6039c24882e280a713e433b82df03a600f4147401b8036013a028c52912d5013e02784e68037074c00e9071004e479c27c8025168a018c31d863f0c6e15cc2b888550e5a4a141aa81c31f9620e4980809b065601ec00d815d111a025443c404f87ca063200ec4f923ce0d8c1f085d5016e09b40db872700563a84726814f085e18ec3868503079a10aa007c00d003a074c27c800f009e0d940ea91e703962c7c02482c31d3e3ca427c800f009e0d940ea81cb23ce2c7c02489430002193a024d1e7106a053c4f58048801f479c1b183e10586072c42a8727001d013e27c91e700c63d0c24d918104ba394c0ef84c9099e1dec38b8324803b00348f3835f003a072c0e987cf00a23ca40298539264607bc027917480a7479c000835f003a072c0e987cf00a23ca42c7864e80a31c9c00183b7077201441bc867d106a06d40f040518e4e4c8c028852b106a3f2a028d3232552082c8bb804f829e012637388548003479c27c81cb0e4e074c324864d009e0da43e7835f00a605fc091800104be180c32e8355250a0142000c4f90c92072c8f38727009e1f3c1af80530c9a05fc19a81230092074c19880011eba2ec460a86a526564d2c33b8f931c7630b424392a480a721548d48f630111013e8f384f903961c9c0e986490c9a00c402984ab066218ac22788490eda012c04d899923523052024c049009e2b64029d1e703961c9c324864d0c06414c338803101fa26f4355844f10ad013e02481d30396000c27c91e706d60da43e780b1009e180c11e81510cba4a1409180ed00a3203498081a4809f25a47328bb08093193432484f923ce072c3938517066200061f283e70c9213e432691e703961c9c28b84ab03a601247ae804f0a5208b46e790430b62105403e885504e205fc091800100da30b434d8217023d013e28b84f9003615cc33b8f631f95012628b86490c9a13e4018862b089e1db402581fb0a52006a006cacd001a067a00ac5490061003600680511605003600689c9009202545108015103a04e2006c04f0c4a2e8c03c8053001a4b2400a8145019d01e6510820f00ab0a54842404f809e0052028c051179e014e0e9892880a3014c0288bd904f60cfc18e8319002a18141798709017501460288bdf1046014c5ec823b002a08f45f281cb00f206140bf805517d501e65ef8823002a181400682a300be13e47b1885b01de039485c40538c920052028c64d002b01445ec864b0029014600680150c4a2f5c02986f700f208ec0b38051179d01e60288bcf03a601445eb80530dee189400a800d02ce24aa029c08d17ad00ee0f88986802b00540298bd6802b00ec00a8bdf00a300d45eb401597ae00d45eb803b00a200543f58ba480a302f45eb8181007615345118003012a268a01dc00317ae01e44b18051007501e65eb811d00f202345134079823a2f5c0068189014a01e40b881cd17ad02965eb811d0312074c5ec85ed00a2185487380a513a50626001808d129904765eb91e7001a06245ec8079039600345eb9023091a04720c4c003031202544d34189863e074c001809522de23ca05ed09917ad)))) (q (q (ReplayFast.packedGroup 6 0x65c2e14057833600bc02f80570c9613b490780db08c2060202bd2c9011a02dc06880870186212a01cc609065e0a6c0fc8708805f074c0319171005e015c060402f83a6018c05980c109de00e4046864f005e0c442f380d107961592059c039011a08a4189802f0c9d00e632780b302ba00bc07380d7018200e426e81b881af0f3c59e8170808f011c7d640c7811a0372059c64d005e08d40e140a3813a02842c8408f9bce43cc6ee815f037a31441088de080df33f45fa8c86809f013c7728ef502be324a027c04f032a06f464c404f991e05fc77440499c82049476640479f7212d474b401b8036004407884f70c060d941b581a5137a07ac01585e9250a03a40b081fb1019006e0e9801101e213dc30185e909ee180c1b6836500222c7c05180ed2601003e007801b0c9a075200dc00f0036011c067860300224304024809d08464a1c42e8569028e40d40d4910d05390126007801b008e033c008804910ba15a40a39035080619347d8817c8093003c00d8047019e180c008853b0382193402780490bd1013e1ae8361089d0126015884701da4a142518101206a100c0ba4047819e003c3018011101e430432c401b819e006c1da823300360f0400780cf028e0ed4301864d06ce0d74008804909fe011a024c2d72315011e324905315d6023c9b5401b8036108479a800e803743040d28047003600f2023c047207601e401b8049009e057c77184b51ced013e63c84b51921011e860800f0036113c59880472242009407080b3207600f43108ec902be322a024cc9702be3b9a023c00f00361df4207808b0c92198a01ec265023a0aca00dc64d001f003c00d81d5031e018a00dc3b5019e08cc007801b06ce460c1da835d07820f0c0678011007a12040248559008d01267948663011601e44158011065207ac08b820a808f022c06884e701c2181c32c802a807b0d9c22a80c71682145c21880110f3619d401e80c11e520ca40738187024601bc0ac8c731a52172c72f403d86ce0fdc0ae401b819e107c211853903e2107c00781d500c640ec00d847f0d7a00f408e80db039e060201ec35d00361af423f903b019e107c2118539002207ac42380fa803740ec067841f084614e4008801b007a048c09481a303d62afa01ec00f019e113c0f580b280370f04256400f819e43041198149009e003c00d80fd00c5006e325804f01f2011c19d8663003600f4045864b036a035c3b581870c5d003e3258149009e198c06780470006052c031800f039a011c00d80488297142c07ed035223e212407e4149819e0db41fe80fd00c503ee0d2811718c60502023c0cf009e0a04023801103e2430429c859b0895011e0f8860b002243044de8317206a208200dc011009e033c07d81eb00360d2c8c080c1008e06ea07dd0c1128e033a027c0cf00220f041da804f157e07ac4a3404f86d60d9c06783b50466018c222835d07820f0c32580110292051c07d85590dca33840f5802b01be013a0a4c79b01fb46048b880c081af192c06b843106da074c07e913b0291033e067819b02960dac75480628297033c0cd8431002a072409e836d114a05740e98d9b2276054207dc4e70115033e32681d703aa052c15f80fb207a033c0ef864903b2078433184e903c6076a0f0c14b01f607540eb8567081e11e433181db24fe022a0efc0fb03aa075c067814b063e19242b340cf95da033c57341db9762033c5dd41d9a31a06bc22b41d7829603ec1e183670782192415f8aeb0672048c86c81ed15ba0c7c60841d586d62dca0a5c0fb02961934519414b802248ec251864d089e0db40a240fb81f6052c0ea8541247628ba0eac14b01f607541b5923b145907560a580fb0b6a0054227836d247628e20a5c0fb0b6a00442518015023a113c1b68145147103ee2da80fb002a0474227836d17ed03ee81e83c106d6192407d85410296301a0e8c0b70901052e2a086490b6a0afc1b38aeb06722b6415f831f243e13445d884e903c503ee32480950296000c07d8cdf136d073e09c811b1caa057c63841c98336033c03141c7832a3eea0c2c39d030906fe1ce838480630ecc01841bd874200c20d9c39f006106561d18030831b0e9c018417f875e00c20afc3a90061053e1d58030829b0eb40184139892e00c209ac37f006104762a78030821712c4236410589620fba075c4b121390036265800c81bb133400640d1899e0032061c3e7001902960a7800c811b0534006407b88d20032038c05901190196326817e808b06f402240478c9a1062022c1e9037d00ee833825e807300bc53b4035839200c2017c64b00ca00bc18c80030076073408e922f006900be061864b1ce6066c068802f008a1c4c14686c503ee00e406e82690a0a15d408283e5032a3cb2022c0c300ca192c05280d105460c54017810b00f626640228e01029e0f9c3ee404580ca192c06180a501a200bc085807b133202746c182a3062a39cc0cd807106320654022815f24ca20342ee81f9097620340d98159008e04d2068c0c300ca192c05281af231a123c03d844d23f604fa052ce7303360d9c01881d309fa018a032c0650186070c05291e701d502960318e731d52066a03ac2ab08b5019600181c301a201c41b48065088e0a2c03a85cd014a0baa068c0d103a6018a068c0310186071c0608e7309fa066a061c2290385) (ReplayFast.packedGroup 6 0xdc002836b0396178400083b101ca000c009918d035e452403e86652692059406383230a65004e04880e5005a1784000803b01d2016c0e98369006e221c0e59335103e0ec41af836b000606c41878311018e02941b7821900a23d7408281650646004a028c0051ca613ec550812d0a6500ee01d8091005a1784000805b03960ec40e980e901ca099c028403b8076016c01685e100024cd42ee81d3039603a405380d3166203240d340d380be136c42640a7812200b42f080010396016c1d881d301d2029c04e8ab312d5029e048802d0bc2000401d83112296072c02d83b103a603a405382912642115a053d0f3000a00d410280a703661e4c35840a7848e029c7fd87931ff23cac28e8a2e814f053c97c89e68077016c07480e50122076401a918d009500de57580f501a500060e981cb0122016c07480e5000216a411b8037018a039419a80031f3e3d1c7ca855d135e439c04a89da806f03a4072805b000216a404883351eba03147c98f9d1f3e146c0b540018122039419a802d0bba074c0e5805b01d2000401d8c1506963d7401b80a70f3600141b482611f2606cc7cc402181ce00840a681b3199d039e6698fcd031a3f72010ccd5032a3f3a008c0290042004203dc07b01ce338c0d98cf881cf05340ca8ff681bf135401840198b560062068c243003101960328018818b031400c40bb833a0062056c161003102ae11e8018812348ec00c40859ec6006202dd0530031013630e80188093186c00c40478c0a0062021c603003100e62518018805b188c00c40278c420062008c3f9043500361fc804c80170b2400c4009801a48fc06840058092331400280091d3e02ca004c0091d9a00140058049041200e425381a5240211ec023816d0cea0342005c0091d9a012466280050242009c9008393016500260018049198a04dc098898300123eda002c049198a3eec0088005005a002c720812f076e3eda005c0192696480409187350c0a005c00584ba805b00640018049198a3b34098898300863784909815701be05dc08840058006012466283c9000a3b340988983001300cc6f0400580323e8c7dd80050a363ef428b86490c9a08b2002c01900920f24251805b1f463eec662802d0a160da40c286ed0dd61b043338005037e002407386a91ae602ac07f400580323eec02483c90946016c016850b030a1bac33386ef21660da40ad8fa30c9233140488085082e10443548fb91f5a00141b7917b02863a5a02dc003009233140d281111d9a04c46f0402d803201241e480031f7600443248cc5005a39040198de102623b34900934b09ce048c09087351f7202ec00b805a805b00640ad80490792128c0018cc5022604ac1048ecd02e64a548f78d7307e602b401690d501cd012607783c501de3db407c8049068a378207cc0032226378405c8019242603bc8898f6d1d9a128c10a9209024605140ba864d047a0acc19180151f7503be00c8f6d1d9a3edc09681331c82378491d86bc8087010c09889830d7a3782018c0190c9a000c608800700622ffc08e82b0806330440788bb915c20db40c880ef0062301c0e9801b203624da078c0b11392001a077c13917710326064803481db0bcc00c40c7843e031a074c64d0031018e031808c81cf02b435440e58c92006206dc0570166330206bc0d70167015c0598fa881af332c660800f00ad031e00181a5056604446df401b80360062061c0190c0626f2060ce491f8e12147e140b382fe3e8a051c16d0349021e00c80a3117e2284001923b000e222414a9085063e021a051c0190332000c003923b01ee46dc4f340878c923ce203fc5a900fe1dd203dcff1200a063467a4073826a13540ac406d816e022a031c0ef021500c609a801500610066001800721ce018c6cd801901b1018e001806d000d011e23d816d008e022a030c305032a3e9c74984b51f41007600e844e80b72ec426a8c0680af015c0af81bd1989015e0e38cca807339047db812f025a33148318ecc804b0094890906e805f00940148507005608bc5df857708521e6a00cc19f005e017c01c80610c9e00643138062807300bc02f8039011a021c02b805b00ba02ca02dc08d018e034431f924a80af01ec06180d0807300bc325805f00720f2c02b85e500b615da02bc057005e192c02dc20d027a0544809816680af00e41e5802f00be15d431e830e807300e401780570312017c25f813b06260c542f2863d0ae500e601c80a3145600bc02b818900be192c25c84d1097e04ec03980d7004e14142b880c100b6066c1b186af089e065c8008fe70a463cc202dc05b0f9d0306017820d00ae062405180390181035e02d883500ae00bc0c484b909a212fc09d80730146066c01c805f0c960c441758e5300c6483c09e40c18336192c0018063000e0fec07280db2026054a039c0570306028c017805f045e310c02d864b0006380c2b78647060e17a48fa80c107b602a4039873f02f503063cd81ab20bd028e017805f01460bb497540b387f200ac31f80ba814700bc02f859d093613fc02b818319e6028c1a880b30f364aa40fc800081670da474f4057807200bc02f864b0006015c9758007041a02cc11f80c104f6025406d40c1812a054a059c02f02a1015e0178039033e015c04a80e480af067c01c864b00ae018c0cd813d02ce09ec1b5801506da)) (q (ReplayFast.packedGroup 6 0x1f7400980110086069408180a30012074c00192c9000a00a41b08abf023221a2009c043034a004407292012592263400480e925b60d2402192850fb90046004800501ca00ec86c80110002074c103888f06ed00460e9934b034a010c03b92ab069600440d6817b23a20dcc0388c5304720d52008d2c90002010c10187dd23a2003411c9284801300040768008801703cc0d04009802a0694004810701ca4804273800b002100260728015007648042738011034a01a4240800906c202ec1b38393001a482434080208023074405180788017039402180e9002a00ec90084e7034a01a4008810120c6005c02f847d0086005407481a501ca4804273803b0202418c00b805f0016004c00480f313be01ec04091b7000d005e0ff802080230054072803b00d206941b3800901e62afc00881a0802703a400a8043034a4d2c009806906ce2afc0f580e500764804008898d0a6e19642738009014601e417d9175197500560748005032602c40018007002a13cc4f34015800e13cc519834311f90026240930102de02ea002c0ed000303940008005001207c400b8263002a0b8c9618336802b002400281f1002a000400b801f2202195416e84ff242633da00fc009008e0b8c04c8770802b144c00440018002000c00a803900ad00560028009000608540558040800b0014074800100720054001801f00662194063920f034a000c12d8086803f00240008005078a00e4001801f0e7e0d3401190b900c6077200fc009000a00041e28003003e4d2c01682a707be2032016c009008e01aa00fc0090002001401c80150a16011c001802d249e007c1a5883905d217a417381c124b215bc1ac8075066d00b60028001078a00e4011c0030061007e0118001000a0f1485c801f2402203200fc001000a00e40018009249e0f0402380e9002a142c27380a901161d3c8aa80eb003e0a8c0428709038210cc28480bd0439008e0048001000a011c01c80150a16000c08680e101c61a0c17383371bb23a34176400581d2001200fc009008e4c6c15192ff059500160168005002a142c004804700060a9402480410096016400f802300ba08549038060805b005428580090006113c3f18040802b005401680b100021234839402d80a2014c000803901d216a401680d121e63eac0af81bd199a40ec002401580a203a40008bb117722ed42c0805500720054068805300a9015e0038001091a02c405c923880a70024023800100ca0a8c346405180b60024001805110a20102028cbf70012011c00182a50092012c020801f0046025c04f80a1042a202c90390c7035201ca025c001094e0024001807900b20102024c00900060454020401b9fd63ff425a8ea48013048c00d80010072000c1e280090063069404140098012000400d80390a2a0d7c018836900960124942404b83a600040249083260100c60018b1f021a46d40fe401b801203a4000801b03aa129a00dc009006213dc021807d01ca000402583bd1d3e1aac1c880a1163e420c06e80df094e006c7e2404b801200c406181fb01b500c600481d301d200c4025805300a2079c3ec40538012074c07481c507322acc105405180ae02cc029404b80620004253800903a603a404d809d0b160e6434e80d68063000425380e501d2418c05a804b019a14a48c68999000a00c403f805080fb2b0c004808900860004046807d003611fc4de8e471bce07ec087407d80fa023600080030072001c04a89c9140902265d880e5177203a45da8cdf1429021e1918dbe80ff000401c81bd1c8e3b4c092847f011d01f625380008013039402d80310006001c02a800900fa46dc02d8001000628b408e83f11bcd01f6072805b006201540048003000e03cc0498a2d01ee04744448e47024e1de466540098006001c07480e514662ed400491b30236421c2cf88d51c7613440db833480b7000401c80558162000c05c8003000e062c000402d806205ac2c0871080030244000401381ca00c2000c001000a40ec00981230281002656e831f146500060488013000203a402d807d00122b5c2a08adc8013004c04880a500060004016805b0bbe01f40038009145a01545d7400981d203942a08c11001228ca03ec123023d0026001800701ca03a48d98cdf176a23542cf85270012023406c405b814a03a4072809100b6300c091807d0112021c7ce85b71f3d01f6074805b00fa02440728c031762029405380c100fe05540f140a7802616dc08f40a58122016c07280cb063201f401685e10122016c07480c5061e28ac05283b90cca082c9448ab2814b024402d8a2b000203a40728003014a05942d4813f08bd0296515864102c9021e8458fb480fb016c879807d029e06cc7d4407d80b643cc7d281bd1f81014e0258cc080a33e9c7d586291f250086010807b01be058a01dd18d0351004e86c805b002600de83180348027016c072920109ce024409180e9045a004c29681fb0772014a009c0e5012200b42f08013006e016c1878a2b1eda4a2201bc335231a06bc4089081178e14bc0d3401380b64d2c04880e9208e3db42c5400181ca024401685e10396000499a803b06be207c00981a52402213403a918d1021004e04880e5007603a402d81d306d200dc002836b0006004c133852900fa4d2406380870e81004e048803b01d2016c01681d306d2) (q (ReplayFast.packedGroup 4 0x36422480d511b23c2c45f4009802e0024000835d002a0084002800306d6039400f80e9079200340d78665001e12040848835104217a41bc810301c213ac27f8315041a006c00885bb04ca3ce43e88678802314445fd400f802a002400083c901ca001400681af0cca0d741b380e90bc6179c23380b7266a00ac0178045233e0062006c00106ba000c00a92cf001a20bc4ad81d1004a2272004c001002a008400284e92076003c0bc4001802e001400a84e90012000c072801f01d2008c0008011003a093c027817910d2019c01e92bb0f8a03940748015036e004c5d7811d17690076002801509d2002400180e506c2007489585a7035e04a40f680bf105e098200ec01101d21f8c00a836100460004004801f009e1964270802b113a099401e803f25090046011801f01d2007432c80e9089e1f8c00a836101ca198c00e800f07fa00ac44e806d01c20042011c005002a13a40048035019e05e2004c0e9002a0024080803680030dac1b280008043008486c8f6d079100861ae800924020e6a000c0ad0001007e02680008037080c0004017840e000200ac0270001004e06f807a802305a4037818d0035002600080270086069496492012696002407480e50022263400984810176119403b8847015e07ac87f40138022069496480090206) (ReplayFast.packedGroup 0 0x180f1002a0014000800300420024003800b03a1001e0728007018a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34723 : (runProg 6 (evenMask 217) (s34723,get4 s34723 0) p34723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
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
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h48 h54 h58 h61 h64 h76 h79 h82 h84 h96 h98 h107 h112 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s34723 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4580,(R Z7835 u116 116),(R u1 Z3 1)⟩,⟨(R u84 Z1004 84),(R (R Z5457 u48 48) u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u98 Z1957 98),(R (R Z5843 u48 48) u112 112),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 Z3045 121),Z7162,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4952,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1207 u20 20),(R (R Z5559 u48 48) u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6772,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3413,Z7325,Z3413,Z3413⟩⟩,⟨⟨Z472,Z5221,Z472,Z472⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5665 u48 48) u112 112),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2547 121),Z6884,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3866,Z7571,Z3866,Z3866⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5366 u48 48) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1777,(R (R Z5771 u48 48) u112 112),Z1777,Z1777⟩,⟨Z2830,Z7016,Z2830,Z2830⟩,⟨(R (R Z4343 u48 48) u112 112),Z7714,(R (R Z4343 u48 48) u112 112),(R (R Z4343 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4636,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1051,(R (R Z5481 u48 48) u112 112),Z1051,Z1051⟩,⟨(R u71 Z2012 71),Z5859,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u128 Z3116 128),(R Z7200 u116 116),(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4984 u48 48) u96 96) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1271 121),Z5580,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2262 12),Z6809,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3506,Z7367,Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z5275,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1563,(R (R Z5687 u48 48) u112 112),Z1563,Z1563⟩,⟨Z2622,Z6902,Z2622,Z2622⟩,⟨Z4100,Z7599,Z4100,Z4100⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R (R Z5390 u48 48) u112 112),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1824,Z5788,Z1824,Z1824⟩,⟨Z2864,Z7044,Z2864,Z2864⟩,⟨Z4400,(R Z7748 u28 28),Z4400,Z4400⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4668 u48 48) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5498,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2057,Z6722,Z2057,Z2057⟩,⟨Z3254,(R Z7252 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z361 71),(R Z5025 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1352,(R (R Z5617 u96 96) u107 107),Z1352,Z1352⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z6841 u28 28),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3642,Z7440,Z3642,Z3642⟩⟩,⟨⟨Z620,Z5305,Z620,Z620⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5704,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2667,Z6931,Z2667,Z2667⟩,⟨Z4244,Z7634,Z4244,Z4244⟩⟩,⟨⟨(R u65 Z853 65),Z5411,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1855 98),(R Z5809 u107 107),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7073,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨(R Z4446 u96 96),(R (R Z7764 u28 28) u116 116),(R Z4446 u96 96),(R Z4446 u96 96)⟩⟩⟩,⟨⟨⟨Z261,Z4719,Z261,Z261⟩,⟨(R u71 Z1158 71),Z5524,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z6749,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,(R Z7281 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z418 65),Z5050,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,(R (R (R Z5637 u48 48) u96 96) u112 112),Z1386,Z1386⟩,⟨(R (R (R Z2449 u79 79) u107 107) u112 112),Z6865,(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R (R Z2449 u79 79) u107 107) u112 112)⟩,⟨Z3696,Z7460,Z3696,Z3696⟩⟩,⟨⟨Z657,(R Z5340 u96 96),Z657,Z657⟩,⟨(R u98 Z1743 98),Z5738,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6976,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4291,Z7673,Z4291,Z4291⟩⟩,⟨⟨(R Z941 u20 20),(R Z5433 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1905,Z5826,Z1905,Z1905⟩,⟨(R u121 Z2957 121),(R Z7132 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4498,(R Z7792 u116 116),Z4498,Z4498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4596 u48 48) u107 107) u112 112),Z7845,(R u1 Z7 1)⟩,⟨(R u84 Z1013 84),Z5467,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1981 7),(R (R Z5847 u48 48) u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3057 121),(R Z7172 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4959 u48 48) u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1220 84),(R (R Z5566 u48 48) u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2207,Z6780,Z2207,Z2207⟩,⟨Z3441,Z7342,Z3441,Z3441⟩⟩,⟨⟨(R (R Z487 u66 66) u76 76),Z5234,(R (R Z487 u66 66) u76 76),(R (R Z487 u66 66) u76 76)⟩,⟨Z1485,Z5671,Z1485,Z1485⟩,⟨Z2556,Z6889,Z2556,Z2556⟩,⟨Z4058,Z7581,Z4058,Z4058⟩⟩,⟨⟨(R u7 Z719 7),Z5378,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,Z5776,Z1791,Z1791⟩,⟨Z2849,Z7022,Z2849,Z2849⟩,⟨Z4360,Z7724,Z4360,Z4360⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4652 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1058,Z5486,Z1058,Z1058⟩,⟨(R u71 Z2019 71),Z5863,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3231,Z7221,Z3231,Z3231⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4995 u48 48) u112 112),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u121 Z1279 121),(R (R Z5589 u96 96) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6814,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3522,Z7383,Z3522,Z3522⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5285 u48 48) u112 112),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1578,(R (R Z5691 u48 48) u112 112),Z1578,Z1578⟩,⟨Z2652,Z6914,Z2652,Z2652⟩,⟨Z4116,Z7613,Z4116,Z4116⟩⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),Z5395,(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1828,(R Z5793 u107 107),Z1828,Z1828⟩,⟨Z2872,(R Z7051 u116 116),Z2872,Z2872⟩,⟨Z4412,(R (R Z7752 u28 28) u116 116),Z4412,Z4412⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4674,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u82 Z1114 82),Z5504,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2069,Z6731,Z2069,Z2069⟩,⟨(R u128 (R u126 Z3291 126) 128),(R Z7256 u28 28),(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨(R u71 Z365 71),Z5031,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5623 u96 96) u107 107),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6845 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3649,(R Z7446 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z631,Z5317,Z631,Z631⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5710 u48 48) u112 112),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2672,Z6939,Z2672,Z2672⟩,⟨Z4253,(R Z7645 u28 28),Z4253,Z4253⟩⟩,⟨⟨(R u84 (R u82 Z892 82) 84),Z5416,(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨(R Z1869 u116 116),(R Z5814 u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2914,Z7079,Z2914,Z2914⟩,⟨(R Z4460 u96 96),(R (R Z7768 u28 28) u116 116),(R Z4460 u96 96),(R Z4460 u96 96)⟩⟩⟩,⟨⟨⟨Z268,Z4732,Z268,Z268⟩,⟨(R u71 Z1167 71),(R (R Z5535 u48 48) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6755,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,(R Z7288 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z427 65),Z5055,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R Z5641 u96 96),Z1391,Z1391⟩,⟨(R (R Z2453 u79 79) u107 107),Z6869,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3756,(R Z7472 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5347 u96 96),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u98 Z1750 98),Z5745,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2757,Z6983,Z2757,Z2757⟩,⟨Z4303,Z7677,Z4303,Z4303⟩⟩,⟨⟨(R u84 Z945 84),(R Z5437 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1919,Z5831,Z1919,Z1919⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7136 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨Z4524,Z7819,Z4524,Z4524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4612 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1028,Z5471,Z1028,Z1028⟩,⟨(R u7 Z1990 7),(R (R Z5851 u48 48) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3079,Z7185,Z3079,Z3079⟩⟩,⟨⟨(R u7 Z315 7),Z4963,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1232 u96 96),(R (R Z5570 u48 48) u112 112),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2245,Z6787,Z2245,Z2245⟩,⟨Z3447,Z7352,Z3447,Z3447⟩⟩,⟨⟨(R (R Z492 u66 66) u76 76),(R Z5249 u107 107),(R (R Z492 u66 66) u76 76),(R (R Z492 u66 66) u76 76)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5676 u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R (R (R Z2585 u18 18) u34 34) u54 54) u58 58) u178 178),Z6894,(R (R (R (R (R Z2585 u18 18) u34 34) u54 54) u58 58) u178 178),(R (R (R (R (R Z2585 u18 18) u34 34) u54 54) u58 58) u178 178)⟩,⟨(R Z4072 u96 96),(R Z7590 u28 28),(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5382 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1803,Z5780,Z1803,Z1803⟩,⟨Z2853,Z7031,Z2853,Z2853⟩,⟨Z4374,(R Z7730 u116 116),Z4374,Z4374⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4658 u48 48) u112 112),Z88,Z88⟩,⟨Z1070,(R (R Z5490 u48 48) u112 112),Z1070,Z1070⟩,⟨Z2030,Z5868,Z2030,Z2030⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7232,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5014 u48 48) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154),(R Z5597 u96 96),(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2295,Z6820,Z2295,Z2295⟩,⟨Z3547,(R Z7413 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z5292 u48 48) u112 112),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1597,Z5696,Z1597,Z1597⟩,⟨Z2658,Z6919,Z2658,Z2658⟩,⟨(R Z4204 u96 96),Z7618,(R Z4204 u96 96),(R Z4204 u96 96)⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5400 u48 48) u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1838,(R (R (R Z5797 u48 48) u107 107) u112 112),Z1838,Z1838⟩,⟨Z2876,(R Z7058 u28 28),Z2876,Z2876⟩,⟨(R Z4422 u96 96),(R Z7756 u28 28),(R Z4422 u96 96),(R Z4422 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4692,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5509 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2078 u112 112),(R Z6738 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3318,Z7262,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z5037 u48 48) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1369,(R Z5627 u96 96),Z1369,Z1369⟩,⟨Z2401,Z6850,Z2401,Z2401⟩,⟨Z3665,(R Z7450 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R Z646 u79 79),Z5321,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u65 Z1698 65),(R (R Z5725 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2680,(R Z6961 u28 28),Z2680,Z2680⟩,⟨Z4268,(R (R Z7650 u28 28) u116 116),Z4268,Z4268⟩⟩,⟨⟨(R u84 (R u82 Z901 82) 84),(R Z5422 u107 107),(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨Z1893,(R (R Z5818 u48 48) u112 112),Z1893,Z1893⟩,⟨(R u57 Z2940 57),(R Z7105 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4478 u107 107),Z7779,(R Z4478 u107 107),(R Z4478 u107 107)⟩⟩⟩,⟨⟨⟨Z287,Z4937,Z287,Z287⟩,⟨(R u71 Z1174 71),Z5548,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6760,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3378,Z7295,Z3378,Z3378⟩⟩,⟨⟨Z436,(R Z5199 u107 107),Z436,Z436⟩,⟨Z1424,(R Z5646 u96 96),Z1424,Z1424⟩,⟨(R u57 Z2518 57),Z6873,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3795,(R Z7477 u116 116),Z3795,Z3795⟩⟩,⟨⟨Z683,Z5353,Z683,Z683⟩,⟨(R u98 (R Z1761 u66 66) 98),(R Z5756 u107 107),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6995 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z4312,(R Z7688 u28 28),Z4312,Z4312⟩⟩,⟨⟨(R u84 Z952 84),Z5444,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1923,Z5835,Z1923,Z1923⟩,⟨(R u57 Z3021 57),Z7153,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4540,Z7824,Z4540,Z4540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4622 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1044,(R Z5476 u107 107),Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z5855,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7195,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4972 u48 48) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),Z5575,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2252 12),(R Z6791 u116 116),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3500,(R Z7358 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z5261 u48 48) u112 112),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1553,(R (R Z5680 u48 48) u112 112),Z1553,Z1553⟩,⟨Z2616,Z6898,Z2616,Z2616⟩,⟨Z4092,(R Z7594 u28 28),Z4092,Z4092⟩⟩,⟨⟨(R u12 Z770 12),(R Z5386 u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1816 u107 107),Z5784,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2857,Z7038,Z2857,Z2857⟩,⟨(R Z4388 u107 107),(R Z7737 u28 28),(R Z4388 u107 107),(R Z4388 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4664 u48 48) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1075,Z5494,Z1075,Z1075⟩,⟨Z2042,Z6713,Z2042,Z2042⟩,⟨(R u128 Z3244 128),Z7243,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u7 Z341 7),Z5019,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u82 Z1322 82),(R (R (R Z5610 u48 48) u96 96) u112 112),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6830,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3609,(R Z7434 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),Z5298,(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5700,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R Z2662 u116 116),Z6925,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R (R Z4227 u48 48) u112 112),Z7627,(R (R Z4227 u48 48) u112 112),(R (R Z4227 u48 48) u112 112)⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z5405,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u98 Z1848 98),(R (R (R Z5801 u48 48) u107 107) u112 112),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2885,Z7064,Z2885,Z2885⟩,⟨(R Z4440 u96 96),(R Z7760 u28 28),(R Z4440 u96 96),(R Z4440 u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4704,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5515 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2082 u112 112),Z6744,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3323,(R Z7276 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5041 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1376,(R (R (R Z5633 u48 48) u96 96) u112 112),Z1376,Z1376⟩,⟨(R Z2423 u48 48),(R Z6854 u116 116),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3689,Z7455,Z3689,Z3689⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z5333 u48 48) u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1704 65),(R (R Z5734 u48 48) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2691 u20 20),Z6970,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨(R (R Z4285 u48 48) u112 112),Z7656,(R (R Z4285 u48 48) u112 112),(R (R Z4285 u48 48) u112 112)⟩⟩,⟨⟨(R u82 (R Z915 u66 66) 82),Z5426,(R u82 (R Z915 u66 66) 82),(R u82 (R Z915 u66 66) 82)⟩,⟨Z1899,(R (R Z5822 u48 48) u112 112),Z1899,Z1899⟩,⟨(R u57 Z2947 57),Z7122,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4486 u48 48) u112 112),Z7783,(R (R Z4486 u48 48) u112 112),(R (R Z4486 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4947,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1191,(R (R (R Z5552 u48 48) u107 107) u112 112),Z1191,Z1191⟩,⟨(R u98 Z2164 98),Z6764,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3385,Z7301,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z453 12),(R Z5209 u96 96),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1447,(R Z5654 u107 107),Z1447,Z1447⟩,⟨(R u121 Z2538 121),Z6878,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3823,Z7483,Z3823,Z3823⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5358,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1766,Z5762,Z1766,Z1766⟩,⟨(R Z2771 u125 125),Z7002,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z4322,Z7698,Z4322,Z4322⟩⟩,⟨⟨(R u84 (R u82 Z998 82) 84),Z5449,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R Z5839 u48 48) u112 112),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3031 57),Z7158,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R Z4562 u48 48) u112 112),(R Z7828 u116 116),(R (R Z4562 u48 48) u112 112),(R (R Z4562 u48 48) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4592 u107 107),(R Z7838 u116 116),(R u1 Z4 1)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z5462,(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R u98 Z1963 98),(R (R Z5844 u48 48) u112 112),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 Z3046 121),(R Z7165 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4953 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1209 84),Z5560,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2194,Z6773,Z2194,Z2194⟩,⟨Z3425,Z7326,Z3425,Z3425⟩⟩,⟨⟨Z473,(R Z5222 u96 96),Z473,Z473⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5668,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2548 121),Z6885,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3868,Z7572,Z3868,Z3868⟩⟩,⟨⟨(R u7 Z713 7),(R Z5373 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1787,(R (R Z5772 u48 48) u112 112),Z1787,Z1787⟩,⟨Z2836,Z7018,Z2836,Z2836⟩,⟨Z4348,Z7717,Z4348,Z4348⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4640,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1053,Z5482,Z1053,Z1053⟩,⟨(R u71 Z2013 71),Z5860,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7201,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4989 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1274 121),Z5582,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2282,Z6811,Z2282,Z2282⟩,⟨Z3517,Z7369,Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z5277 u107 107),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1566,(R (R Z5688 u48 48) u112 112),Z1566,Z1566⟩,⟨Z2623,Z6905,Z2623,Z2623⟩,⟨Z4102,(R Z7603 u116 116),Z4102,Z4102⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),Z5391,(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1825,(R (R (R Z5789 u48 48) u107 107) u112 112),Z1825,Z1825⟩,⟨Z2865,Z7047,Z2865,Z2865⟩,⟨Z4404,(R Z7749 u28 28),Z4404,Z4404⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4670 u48 48) u112 112),Z141,Z141⟩,⟨(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150),Z5500,(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150)⟩,⟨Z2059,Z6725,Z2059,Z2059⟩,⟨Z3255,(R Z7253 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z362 71),(R Z5026 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,(R (R (R (R Z5618 u48 48) u96 96) u107 107) u112 112),Z1358,Z1358⟩,⟨Z2332,(R Z6842 u28 28),Z2332,Z2332⟩,⟨Z3644,(R Z7442 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z621,Z5310,Z621,Z621⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5705,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2668,Z6934,Z2668,Z2668⟩,⟨Z4248,Z7637,Z4248,Z4248⟩⟩,⟨⟨(R u65 Z854 65),Z5413,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1857 98),(R Z5810 u107 107),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7075,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨(R Z4448 u96 96),(R Z7765 u28 28),(R Z4448 u96 96),(R Z4448 u96 96)⟩⟩⟩,⟨⟨⟨Z262,Z4720,Z262,Z262⟩,⟨(R u71 Z1161 71),(R (R Z5525 u48 48) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z6751,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3353,Z7282,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z421 65),Z5052,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,(R Z5638 u96 96),Z1388,Z1388⟩,⟨(R (R (R Z2450 u79 79) u107 107) u112 112),Z6866,(R (R (R Z2450 u79 79) u107 107) u112 112),(R (R (R Z2450 u79 79) u107 107) u112 112)⟩,⟨Z3752,Z7468,Z3752,Z3752⟩⟩,⟨⟨Z663,(R Z5344 u96 96),Z663,Z663⟩,⟨(R u98 Z1744 98),Z5740,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6978,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4292,Z7674,Z4292,Z4292⟩⟩,⟨⟨(R Z942 u20 20),(R (R Z5434 u96 96) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1909,Z5827,Z1909,Z1909⟩,⟨(R u121 Z2961 121),(R Z7133 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4506,Z7793,Z4506,Z4506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4600 u107 107),(R Z7846 u116 116),(R u1 Z11 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5468,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1984 7),(R (R Z5848 u48 48) u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),Z7173,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4960,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1221 84),(R (R Z5567 u48 48) u112 112),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2209,(R Z6783 u28 28),Z2209,Z2209⟩,⟨Z3443,Z7344,Z3443,Z3443⟩⟩,⟨⟨(R (R Z488 u66 66) u76 76),(R Z5239 u96 96),(R (R Z488 u66 66) u76 76),(R (R Z488 u66 66) u76 76)⟩,⟨Z1487,(R (R (R Z5673 u48 48) u107 107) u112 112),Z1487,Z1487⟩,⟨Z2560,Z6890,Z2560,Z2560⟩,⟨Z4060,Z7582,Z4060,Z4060⟩⟩,⟨⟨(R u7 Z720 7),Z5379,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1792,Z5777,Z1792,Z1792⟩,⟨Z2850,Z7023,Z2850,Z2850⟩,⟨Z4364,Z7727,Z4364,Z4364⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z4654 u48 48) u112 112),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1062,Z5487,Z1062,Z1062⟩,⟨(R u71 Z2021 71),Z5864,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7223,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z334,Z5000,Z334,Z334⟩,⟨(R u121 Z1280 121),(R Z5590 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6815,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3524,Z7387,Z3524,Z3524⟩⟩,⟨⟨(R u12 Z551 12),Z5286,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1579,(R (R Z5692 u48 48) u112 112),Z1579,Z1579⟩,⟨Z2655,(R Z6915 u116 116),Z2655,Z2655⟩,⟨Z4191,Z7614,Z4191,Z4191⟩⟩,⟨⟨Z811,(R (R Z5397 u48 48) u112 112),Z811,Z811⟩,⟨Z1835,(R Z5794 u107 107),Z1835,Z1835⟩,⟨Z2873,Z7053,Z2873,Z2873⟩,⟨Z4416,(R Z7753 u28 28),Z4416,Z4416⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4676,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5505,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2072,Z6732,Z2072,Z2072⟩,⟨(R u128 (R u126 Z3292 126) 128),Z7258,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨(R u71 Z366 71),Z5032,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5624 u96 96) u107 107),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6846 u28 28) u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3651,(R Z7447 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z632,(R Z5318 u107 107),Z632,Z632⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5713,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2674,Z6940,Z2674,Z2674⟩,⟨Z4255,(R Z7646 u28 28),Z4255,Z4255⟩⟩,⟨⟨(R u84 (R u82 Z894 82) 84),Z5417,(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨Z1871,(R Z5815 u107 107),Z1871,Z1871⟩,⟨(R u128 Z2924 128),(R Z7080 u116 116),(R u128 Z2924 128),(R u128 Z2924 128)⟩,⟨(R Z4464 u96 96),Z7776,(R Z4464 u96 96),(R Z4464 u96 96)⟩⟩⟩,⟨⟨⟨Z269,Z4929,Z269,Z269⟩,⟨(R u71 Z1169 71),Z5539,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z6757,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,Z7291,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z428 65),Z5056,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,(R Z5642 u96 96),Z1392,Z1392⟩,⟨Z2507,Z6870,Z2507,Z2507⟩,⟨Z3757,Z7474,Z3757,Z3757⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5348 u96 96),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u98 Z1752 98),Z5750,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2758,Z6986,Z2758,Z2758⟩,⟨Z4304,Z7681,Z4304,Z4304⟩⟩,⟨⟨(R u84 Z947 84),(R Z5438 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1920,Z5832,Z1920,Z1920⟩,⟨Z3018,Z7139,Z3018,Z3018⟩,⟨(R (R Z4526 u48 48) u112 112),(R Z7821 u116 116),(R (R Z4526 u48 48) u112 112),(R (R Z4526 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4616 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,Z5472,Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R (R Z5852 u48 48) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7189,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z316 7),Z4964,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,(R (R Z5571 u48 48) u112 112),Z1235,Z1235⟩,⟨(R u12 Z2246 12),Z6788,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3449,(R Z7355 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z493,Z5250,Z493,Z493⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5677 u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R (R (R Z2586 u18 18) u34 34) u54 54) u58 58) u178 178),Z6895,(R (R (R (R (R Z2586 u18 18) u34 34) u54 54) u58 58) u178 178),(R (R (R (R (R Z2586 u18 18) u34 34) u54 54) u58 58) u178 178)⟩,⟨Z4080,(R Z7591 u28 28),Z4080,Z4080⟩⟩,⟨⟨Z758,(R (R (R Z5383 u48 48) u107 107) u112 112),Z758,Z758⟩,⟨(R Z1813 u107 107),Z5781,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2854,(R Z7032 u116 116),Z2854,Z2854⟩,⟨Z4380,(R Z7734 u28 28),Z4380,Z4380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4659 u48 48) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1072,(R (R Z5491 u48 48) u112 112),Z1072,Z1072⟩,⟨Z2031,Z5869,Z2031,Z2031⟩,⟨(R (R Z3237 u61 61) u191 191),(R Z7238 u28 28),(R (R Z3237 u61 61) u191 191),(R (R Z3237 u61 61) u191 191)⟩⟩,⟨⟨(R u7 Z338 7),Z5016,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5601 u48 48) u96 96) u112 112),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2308,Z6822,Z2308,Z2308⟩,⟨Z3548,Z7417,Z3548,Z3548⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z5294 u48 48) u112 112),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5697,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2659,Z6920,Z2659,Z2659⟩,⟨Z4207,Z7622,Z4207,Z4207⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5401 u48 48) u112 112),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1839 u34 34) u164 164),(R (R (R Z5798 u48 48) u107 107) u112 112),(R (R Z1839 u34 34) u164 164),(R (R Z1839 u34 34) u164 164)⟩,⟨Z2877,Z7059,Z2877,Z2877⟩,⟨(R Z4428 u96 96),(R (R Z7757 u28 28) u116 116),(R Z4428 u96 96),(R Z4428 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4696,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5511 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2079,Z6741,Z2079,Z2079⟩,⟨Z3319,Z7272,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5038 u48 48) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,(R Z5628 u96 96),Z1373,Z1373⟩,⟨Z2412,Z6851,Z2412,Z2412⟩,⟨Z3666,(R (R Z7451 u28 28) u116 116),Z3666,Z3666⟩⟩,⟨⟨(R Z647 u79 79),Z5326,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u65 Z1700 65),Z5730,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2683,Z6964,Z2683,Z2683⟩,⟨Z4272,(R Z7651 u28 28),Z4272,Z4272⟩⟩,⟨⟨(R u84 (R u82 Z903 82) 84),Z5423,(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨Z1894,(R (R Z5819 u48 48) u112 112),Z1894,Z1894⟩,⟨(R u57 Z2941 57),(R Z7108 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4480 u107 107),(R Z7780 u116 116),(R Z4480 u107 107),(R Z4480 u107 107)⟩⟩⟩,⟨⟨⟨Z288,Z4940,Z288,Z288⟩,⟨(R u71 Z1175 71),Z5549,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2160 u34 34) u58 58) u170 170),Z6761,(R (R (R Z2160 u34 34) u58 58) u170 170),(R (R (R Z2160 u34 34) u58 58) u170 170)⟩,⟨Z3380,(R Z7297 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z440,Z5200,Z440,Z440⟩,⟨(R u84 Z1429 84),(R Z5648 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2524 57),Z6874,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3800,Z7478,Z3800,Z3800⟩⟩,⟨⟨Z689,(R Z5354 u107 107),Z689,Z689⟩,⟨(R u98 (R Z1762 u66 66) 98),(R Z5758 u107 107),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6996 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z4315,(R Z7690 u28 28),Z4315,Z4315⟩⟩,⟨⟨Z958,(R Z5445 u107 107),Z958,Z958⟩,⟨Z1924,Z5836,Z1924,Z1924⟩,⟨(R u57 Z3022 57),Z7154,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4548,(R Z7825 u116 116),Z4548,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4623 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,(R Z5478 u107 107),Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z5856,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u128 Z3103 128),Z7196,(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4977,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1265 121),Z5576,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2256,Z6806,Z2256,Z2256⟩,⟨Z3501,(R (R Z7360 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5270 u48 48) u112 112),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1554,Z5682,Z1554,Z1554⟩,⟨Z2619,(R Z6899 u116 116),Z2619,Z2619⟩,⟨(R (R Z4094 u48 48) u112 112),(R (R Z7595 u28 28) u116 116),(R (R Z4094 u48 48) u112 112),(R (R Z4094 u48 48) u112 112)⟩⟩,⟨⟨Z772,(R Z5387 u107 107),Z772,Z772⟩,⟨(R Z1817 u107 107),Z5785,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2858,Z7040,Z2858,Z2858⟩,⟨Z4392,(R Z7738 u28 28),Z4392,Z4392⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4665 u48 48) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,Z5495,Z1076,Z1076⟩,⟨(R Z2052 u48 48),Z6714,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u128 Z3245 128),(R Z7248 u28 28),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u7 Z342 7),Z5020,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u82 Z1328 82),(R Z5614 u96 96),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6833,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3610,Z7435,Z3610,Z3610⟩⟩,⟨⟨Z599,Z5300,Z599,Z599⟩,⟨(R Z1605 u79 79),Z5701,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R Z2663 u116 116),Z6926,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R (R Z4228 u48 48) u112 112),(R Z7628 u116 116),(R (R Z4228 u48 48) u112 112),(R (R Z4228 u48 48) u112 112)⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5407,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1849,(R Z5804 u107 107),Z1849,Z1849⟩,⟨Z2888,Z7069,Z2888,Z2888⟩,⟨(R (R (R Z4442 u48 48) u96 96) u112 112),(R (R Z7761 u28 28) u116 116),(R (R (R Z4442 u48 48) u96 96) u112 112),(R (R (R Z4442 u48 48) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4708,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5516 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z6745,Z2083,Z2083⟩,⟨Z3325,Z7278,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z398 1),Z5045,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1377,(R (R (R Z5634 u48 48) u96 96) u112 112),Z1377,Z1377⟩,⟨(R Z2425 u48 48),Z6855,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3690,Z7456,Z3690,Z3690⟩⟩,⟨⟨Z652,Z5334,Z652,Z652⟩,⟨(R u98 Z1739 98),(R (R Z5735 u48 48) u112 112),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2719,(R Z6972 u28 28),Z2719,Z2719⟩,⟨(R (R Z4286 u48 48) u112 112),Z7659,(R (R Z4286 u48 48) u112 112),(R (R Z4286 u48 48) u112 112)⟩⟩,⟨⟨Z917,Z5427,Z917,Z917⟩,⟨Z1900,Z5823,Z1900,Z1900⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7128 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨(R (R Z4488 u48 48) u112 112),Z7786,(R (R Z4488 u48 48) u112 112),(R (R Z4488 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4949,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1197,(R Z5556 u107 107),Z1197,Z1197⟩,⟨Z2166,Z6766,Z2166,Z2166⟩,⟨Z3386,Z7303,Z3386,Z3386⟩⟩,⟨⟨(R u12 Z456 12),Z5214,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1461,(R (R Z5656 u48 48) u112 112),Z1461,Z1461⟩,⟨(R u121 Z2541 121),(R Z6879 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3824,(R Z7484 u116 116),Z3824,Z3824⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5360,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1770,(R (R Z5768 u48 48) u112 112),Z1770,Z1770⟩,⟨Z2825,Z7003,Z2825,Z2825⟩,⟨Z4330,Z7699,Z4330,Z4330⟩⟩,⟨⟨(R u84 (R u82 Z999 82) 84),Z5451,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R Z5840 u48 48) u112 112),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3032 57),Z7159,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4563 u48 48) u112 112),Z7829,(R (R Z4563 u48 48) u112 112),(R (R Z4563 u48 48) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4594 u48 48) u107 107) u112 112),Z7843,(R u1 Z5 1)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R Z5464 u107 107),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5845 u48 48) u112 112),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z3048 121),(R Z7168 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4956,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1212,Z5563,Z1212,Z1212⟩,⟨Z2196,Z6776,Z2196,Z2196⟩,⟨Z3427,Z7331,Z3427,Z3427⟩⟩,⟨⟨Z476,(R (R Z5228 u48 48) u112 112),Z476,Z476⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5669,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2550 121),Z6886,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3966,Z7577,Z3966,Z3966⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5375 u48 48) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R (R Z5773 u48 48) u112 112),Z1788,Z1788⟩,⟨Z2847,Z7019,Z2847,Z2847⟩,⟨Z4350,Z7719,Z4350,Z4350⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,Z5483,Z1054,Z1054⟩,⟨(R u71 Z2016 71),Z5861,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3211,(R Z7217 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z329 71),(R Z4990 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),Z5584,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6812,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3519,(R Z7381 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u12 Z547 12),(R (R (R Z5278 u48 48) u107 107) u112 112),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1574,(R (R Z5689 u48 48) u112 112),Z1574,Z1574⟩,⟨Z2632,Z6908,Z2632,Z2632⟩,⟨Z4108,Z7604,Z4108,Z4108⟩⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),Z5392,(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1826,(R Z5790 u107 107),Z1826,Z1826⟩,⟨Z2866,Z7049,Z2866,Z2866⟩,⟨Z4408,(R Z7750 u28 28),Z4408,Z4408⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4671 u48 48) u112 112),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150),Z5501,(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150)⟩,⟨Z2062,Z6727,Z2062,Z2062⟩,⟨Z3257,(R Z7254 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z363 71),(R Z5027 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1359,(R (R Z5619 u96 96) u107 107),Z1359,Z1359⟩,⟨Z2336,(R Z6843 u28 28),Z2336,Z2336⟩,⟨Z3645,Z7443,Z3645,Z3645⟩⟩,⟨⟨Z623,Z5312,Z623,Z623⟩,⟨Z1659,Z5706,Z1659,Z1659⟩,⟨Z2669,(R Z6936 u28 28),Z2669,Z2669⟩,⟨Z4251,Z7642,Z4251,Z4251⟩⟩,⟨⟨(R u65 Z856 65),Z5414,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1859 98),(R Z5812 u107 107),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u128 Z2912 128),Z7076,(R u128 Z2912 128),(R u128 Z2912 128)⟩,⟨(R Z4452 u96 96),(R (R Z7766 u28 28) u116 116),(R Z4452 u96 96),(R Z4452 u96 96)⟩⟩⟩,⟨⟨⟨Z265,Z4724,Z265,Z265⟩,⟨(R u71 Z1163 71),Z5530,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z6752,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3357,(R Z7285 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z422 65),Z5053,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,(R Z5639 u96 96),Z1389,Z1389⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z6867 u116 116),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3753,Z7469,Z3753,Z3753⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z5345 u48 48) u96 96) u112 112),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u98 Z1746 98),Z5741,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6979,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4296,Z7675,Z4296,Z4296⟩⟩,⟨⟨Z943,(R Z5435 u96 96),Z943,Z943⟩,⟨Z1911,Z5829,Z1911,Z1911⟩,⟨(R u121 Z2962 121),(R Z7134 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4510,(R Z7796 u116 116),Z4510,Z4510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4602 u107 107),(R Z7849 u116 116),(R u1 Z13 1)⟩,⟨Z1023,Z5469,Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R (R Z5849 u48 48) u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3069 u107 107),Z7179,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z310 7),Z4961,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1224,(R (R Z5568 u48 48) u112 112),Z1224,Z1224⟩,⟨Z2242,Z6784,Z2242,Z2242⟩,⟨Z3445,Z7347,Z3445,Z3445⟩⟩,⟨⟨(R (R Z490 u66 66) u76 76),(R Z5245 u96 96),(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨Z1490,(R Z5674 u107 107),Z1490,Z1490⟩,⟨(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R Z6891 u28 28),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178)⟩,⟨Z4064,Z7587,Z4064,Z4064⟩⟩,⟨⟨(R u7 Z722 7),Z5380,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1794,Z5778,Z1794,Z1794⟩,⟨Z2851,Z7024,Z2851,Z2851⟩,⟨Z4368,(R Z7728 u116 116),Z4368,Z4368⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4655 u48 48) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1064,(R (R Z5488 u48 48) u112 112),Z1064,Z1064⟩,⟨(R u71 Z2022 71),Z5866,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7224,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z335 7),Z5001,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1282,(R (R (R Z5591 u48 48) u96 96) u112 112),Z1282,Z1282⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6817,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3545,Z7392,Z3545,Z3545⟩⟩,⟨⟨(R u12 Z553 12),Z5287,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1590,Z5693,Z1590,Z1590⟩,⟨Z2656,Z6916,Z2656,Z2656⟩,⟨Z4192,Z7615,Z4192,Z4192⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5398 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1836,(R Z5795 u107 107),Z1836,Z1836⟩,⟨Z2874,Z7055,Z2874,Z2874⟩,⟨Z4419,(R Z7754 u28 28),Z4419,Z4419⟩⟩⟩,⟨⟨⟨Z194,Z4688,Z194,Z194⟩,⟨Z1129,Z5506,Z1129,Z1129⟩,⟨Z2075,Z6733,Z2075,Z2075⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7259,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u71 Z367 71),Z5034,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1366 u28 28) u155 155),(R (R (R Z5625 u48 48) u96 96) u112 112),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6847 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3661,(R Z7448 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z635,Z5319,Z635,Z635⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R (R Z5718 u48 48) u107 107) u112 112),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2677,Z6942,Z2677,Z2677⟩,⟨Z4260,(R Z7648 u28 28),Z4260,Z4260⟩⟩,⟨⟨(R u82 Z897 82),(R Z5418 u96 96),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1877,(R Z5816 u107 107),Z1877,Z1877⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7097 u28 28),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩,⟨(R Z4468 u96 96),Z7777,(R Z4468 u96 96),(R Z4468 u96 96)⟩⟩⟩,⟨⟨⟨Z270,Z4931,Z270,Z270⟩,⟨(R u71 Z1171 71),Z5540,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2131 u107 107),Z6758,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3375,(R Z7292 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z430 65),Z5193,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,(R Z5644 u96 96),Z1393,Z1393⟩,⟨(R u57 Z2509 57),Z6871,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3793,Z7475,Z3793,Z3793⟩⟩,⟨⟨Z679,(R Z5349 u96 96),Z679,Z679⟩,⟨(R u98 Z1755 98),Z5752,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2761,(R Z6990 u116 116),Z2761,Z2761⟩,⟨Z4308,Z7682,Z4308,Z4308⟩⟩,⟨⟨(R u84 Z948 84),(R Z5440 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1921,Z5833,Z1921,Z1921⟩,⟨(R u57 Z3019 57),(R Z7143 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4527 u48 48) u112 112),Z7822,(R (R Z4527 u48 48) u112 112),(R (R Z4527 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4619 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1038,(R (R (R Z5474 u48 48) u107 107) u112 112),Z1038,Z1038⟩,⟨(R u7 Z1993 7),Z5853,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7192 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z317 7),Z4965,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),Z5572,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2250,Z6789,Z2250,Z2250⟩,⟨Z3469,(R Z7356 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z5251 u48 48) u112 112),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5678 u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u98 (R u82 Z2596 82) 98),Z6896,(R u98 (R u82 Z2596 82) 98),(R u98 (R u82 Z2596 82) 98)⟩,⟨Z4084,(R Z7592 u28 28),Z4084,Z4084⟩⟩,⟨⟨Z761,(R Z5384 u107 107),Z761,Z761⟩,⟨Z1814,Z5782,Z1814,Z1814⟩,⟨Z2855,Z7035,Z2855,Z2855⟩,⟨Z4384,(R Z7735 u28 28),Z4384,Z4384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4660 u48 48) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1073,(R (R Z5492 u48 48) u112 112),Z1073,Z1073⟩,⟨Z2033,Z5871,Z2033,Z2033⟩,⟨(R u128 Z3242 128),Z7239,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u7 Z339 7),Z5017,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58) u154 154),(R Z5606 u96 96),(R (R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2310,Z6823,Z2310,Z2310⟩,⟨Z3550,Z7420,Z3550,Z3550⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5296 u48 48) u112 112),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5698,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R Z2660 u116 116),(R Z6922 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4220 u107 107),Z7624,(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z5402 u48 48) u112 112),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u98 Z1845 98),(R (R (R Z5799 u48 48) u107 107) u112 112),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2878,Z7061,Z2878,Z2878⟩,⟨(R (R Z4435 u96 96) u107 107),(R Z7758 u28 28),(R (R Z4435 u96 96) u107 107),(R (R Z4435 u96 96) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4700,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5512 u96 96) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2080 u112 112),Z6742,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3321,Z7274,Z3321,Z3321⟩⟩,⟨⟨Z386,(R (R Z5039 u48 48) u112 112),Z386,Z386⟩,⟨Z1374,(R Z5630 u96 96),Z1374,Z1374⟩,⟨Z2413,Z6852,Z2413,Z2413⟩,⟨Z3668,(R Z7452 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R Z649 u79 79),Z5328,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u65 Z1701 65),(R (R Z5732 u48 48) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2689 u20 20),Z6965,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z4276,Z7653,Z4276,Z4276⟩⟩,⟨⟨(R u84 (R u82 Z905 82) 84),(R (R Z5424 u48 48) u112 112),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1895,(R (R Z5820 u48 48) u112 112),Z1895,Z1895⟩,⟨(R u57 Z2945 57),Z7112,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4482,Z7781,Z4482,Z4482⟩⟩⟩,⟨⟨⟨Z289,(R (R Z4945 u48 48) u112 112),Z289,Z289⟩,⟨Z1177,Z5550,Z1177,Z1177⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R Z6762 u116 116),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3382,Z7298,Z3382,Z3382⟩⟩,⟨⟨Z450,(R (R Z5201 u48 48) u112 112),Z450,Z450⟩,⟨(R u84 Z1435 84),(R Z5650 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2525 57),Z6875,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3821,(R Z7481 u116 116),Z3821,Z3821⟩⟩,⟨⟨(R Z700 u110 110),Z5355,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u98 (R Z1763 u66 66) 98),(R Z5759 u107 107),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6997 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z4316,(R Z7691 u28 28),Z4316,Z4316⟩⟩,⟨⟨Z969,Z5446,Z969,Z969⟩,⟨Z1928,Z5837,Z1928,Z1928⟩,⟨(R u57 Z3029 57),Z7155,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4556 u107 107),Z7826,(R Z4556 u107 107),(R Z4556 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4624 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1047,(R Z5479 u107 107),Z1047,Z1047⟩,⟨(R u71 Z2007 71),Z5857,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u128 Z3104 128),Z7198,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4978,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1268 121),Z5578,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u12 Z2257 12),Z6807,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3503,Z7363,Z3503,Z3503⟩⟩,⟨⟨Z519,Z5273,Z519,Z519⟩,⟨Z1557,Z5685,Z1557,Z1557⟩,⟨Z2620,Z6900,Z2620,Z2620⟩,⟨(R (R Z4095 u48 48) u112 112),(R Z7596 u28 28),(R (R Z4095 u48 48) u112 112),(R (R Z4095 u48 48) u112 112)⟩⟩,⟨⟨(R u12 Z775 12),(R Z5388 u107 107),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1818,Z5786,Z1818,Z1818⟩,⟨Z2862,Z7041,Z2862,Z2862⟩,⟨(R (R Z4396 u48 48) u112 112),(R (R Z7739 u28 28) u116 116),(R (R Z4396 u48 48) u112 112),(R (R Z4396 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4666 u48 48) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,Z5496,Z1079,Z1079⟩,⟨Z2053,Z6716,Z2053,Z2053⟩,⟨(R u128 Z3246 128),(R Z7250 u28 28),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z5021 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5615 u96 96),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6835,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3611,Z7438,Z3611,Z3611⟩⟩,⟨⟨Z609,Z5301,Z609,Z609⟩,⟨Z1614,Z5702,Z1614,Z1614⟩,⟨(R Z2664 u116 116),Z6928,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4231,(R Z7630 u116 116),Z4231,Z4231⟩⟩,⟨⟨(R u65 Z849 65),Z5409,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1851,(R Z5805 u107 107),Z1851,Z1851⟩,⟨Z2897,Z7070,Z2897,Z2897⟩,⟨(R (R (R Z4443 u48 48) u96 96) u112 112),(R Z7762 u28 28),(R (R (R Z4443 u48 48) u96 96) u112 112),(R (R (R Z4443 u48 48) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4712,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5519 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),(R Z6746 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3326,Z7279,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z405 1),Z5047,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1379,(R (R (R Z5635 u48 48) u96 96) u112 112),Z1379,Z1379⟩,⟨Z2427,Z6863,Z2427,Z2427⟩,⟨Z3691,Z7457,Z3691,Z3691⟩⟩,⟨⟨Z653,Z5336,Z653,Z653⟩,⟨(R u98 Z1740 98),(R (R Z5736 u48 48) u112 112),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2735,Z6973,Z2735,Z2735⟩,⟨(R (R Z4287 u48 48) u112 112),Z7667,(R (R Z4287 u48 48) u112 112),(R (R Z4287 u48 48) u112 112)⟩⟩,⟨⟨(R Z938 u20 20),Z5429,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1902,Z5824,Z1902,Z1902⟩,⟨(R u121 Z2955 121),(R Z7130 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4490,Z7787,Z4490,Z4490⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4950,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z1203 u20 20),(R Z5557 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u98 Z2171 98),(R Z6769 u28 28),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3388,(R Z7322 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z459,(R (R Z5215 u48 48) u112 112),Z459,Z459⟩,⟨Z1464,Z5661,Z1464,Z1464⟩,⟨(R u121 Z2542 121),(R Z6881 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3825,(R Z7488 u116 116),Z3825,Z3825⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5361,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1771,(R (R Z5769 u48 48) u112 112),Z1771,Z1771⟩,⟨Z2826,Z7005,Z2826,Z2826⟩,⟨Z4332,Z7701,Z4332,Z4332⟩⟩,⟨⟨(R u84 Z1001 84),Z5452,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u98 Z1951 98),(R (R Z5841 u48 48) u112 112),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z3033 57),Z7160,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4564 u48 48) u112 112),(R Z7830 u116 116),(R (R Z4564 u48 48) u112 112),(R (R Z4564 u48 48) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4595 u48 48) u107 107) u112 112),(R Z7844 u116 116),(R u1 Z6 1)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R Z5466 u48 48) u112 112),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1977,(R (R Z5846 u48 48) u112 112),Z1977,Z1977⟩,⟨(R u121 Z3055 121),(R Z7170 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4957 u107 107),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u84 Z1215 84),Z5564,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2198,(R Z6777 u116 116),Z2198,Z2198⟩,⟨Z3428,Z7337,Z3428,Z3428⟩⟩,⟨⟨Z485,Z5233,Z485,Z485⟩,⟨Z1484,Z5670,Z1484,Z1484⟩,⟨(R u121 Z2551 121),Z6888,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z4056,(R Z7578 u28 28),Z4056,Z4056⟩⟩,⟨⟨(R u7 Z716 7),Z5377,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,Z5775,Z1790,Z1790⟩,⟨Z2848,Z7021,Z2848,Z2848⟩,⟨Z4352,Z7723,Z4352,Z4352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4650 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1056,Z5485,Z1056,Z1056⟩,⟨(R u71 Z2018 71),Z5862,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3228,Z7220,Z3228,Z3228⟩⟩,⟨⟨(R u71 Z332 71),(R Z4993 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),Z5586,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6813,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3521,Z7382,Z3521,Z3521⟩⟩,⟨⟨(R u12 Z548 12),(R Z5283 u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1577,(R (R Z5690 u48 48) u112 112),Z1577,Z1577⟩,⟨Z2651,Z6911,Z2651,Z2651⟩,⟨Z4112,Z7612,Z4112,Z4112⟩⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),Z5394,(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨Z1827,(R Z5791 u107 107),Z1827,Z1827⟩,⟨Z2869,Z7050,Z2869,Z2869⟩,⟨Z4411,(R Z7751 u28 28),Z4411,Z4411⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4672 u48 48) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u82 Z1103 82),Z5502,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2068,Z6728,Z2068,Z2068⟩,⟨(R Z3263 u125 125),(R (R Z7255 u28 28) u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5029 u48 48) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1362 u28 28) u155 155),(R (R Z5622 u96 96) u107 107),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨Z2339,(R Z6844 u28 28),Z2339,Z2339⟩,⟨Z3647,(R Z7444 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z625,Z5316,Z625,Z625⟩,⟨(R u1 Z1672 1),Z5707,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2671,Z6937,Z2671,Z2671⟩,⟨Z4252,(R Z7643 u28 28),Z4252,Z4252⟩⟩,⟨⟨(R u84 (R u82 Z891 82) 84),Z5415,(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,⟨Z1862,(R Z5813 u107 107),Z1862,Z1862⟩,⟨(R u128 Z2913 128),Z7078,(R u128 Z2913 128),(R u128 Z2913 128)⟩,⟨(R Z4456 u96 96),(R Z7767 u28 28),(R Z4456 u96 96),(R Z4456 u96 96)⟩⟩⟩,⟨⟨⟨Z267,Z4728,Z267,Z267⟩,⟨(R u71 Z1165 71),Z5531,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),(R Z6754 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3359,Z7287,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z424 65),Z5054,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,(R Z5640 u96 96),Z1390,Z1390⟩,⟨(R (R (R Z2452 u79 79) u107 107) u112 112),Z6868,(R (R (R Z2452 u79 79) u107 107) u112 112),(R (R (R Z2452 u79 79) u107 107) u112 112)⟩,⟨Z3754,Z7471,Z3754,Z3754⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5346 u96 96),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u98 Z1749 98),Z5744,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R Z2745 u61 61) u181 181),Z6981,(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩,⟨Z4300,(R Z7676 u116 116),Z4300,Z4300⟩⟩,⟨⟨(R u84 Z944 84),(R (R (R Z5436 u48 48) u96 96) u112 112),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1914,Z5830,Z1914,Z1914⟩,⟨(R u121 Z2963 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4512,Z7818,Z4512,Z4512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4604 u107 107),(R Z7852 u116 116),(R u1 Z14 1)⟩,⟨Z1025,Z5470,Z1025,Z1025⟩,⟨(R u7 Z1987 7),(R (R Z5850 u48 48) u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,Z7182,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z314 7),Z4962,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1227 84),(R (R Z5569 u48 48) u112 112),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2244,Z6786,Z2244,Z2244⟩,⟨Z3446,(R Z7351 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R Z491 u66 66),(R Z5246 u96 96),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5675 u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178),Z6892,(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178)⟩,⟨Z4068,(R Z7588 u28 28),Z4068,Z4068⟩⟩,⟨⟨(R u7 Z723 7),Z5381,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1797,Z5779,Z1797,Z1797⟩,⟨Z2852,Z7026,Z2852,Z2852⟩,⟨(R Z4372 u96 96),Z7729,(R Z4372 u96 96),(R Z4372 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4656 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1067,(R (R Z5489 u48 48) u112 112),Z1067,Z1067⟩,⟨(R u71 Z2023 71),Z5867,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7225 u116 116),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z336 7),Z5010,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1288,(R Z5596 u96 96),Z1288,Z1288⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6819 u28 28),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3546,(R Z7393 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u12 Z555 12),Z5290,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1592,Z5695,Z1592,Z1592⟩,⟨Z2657,Z6917,Z2657,Z2657⟩,⟨Z4200,Z7617,Z4200,Z4200⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5399 u48 48) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1837,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1837,Z1837⟩,⟨Z2875,Z7056,Z2875,Z2875⟩,⟨Z4420,(R Z7755 u28 28),Z4420,Z4420⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4691,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),Z5508,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2077 u112 112),Z6735,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u128 (R (R Z3315 u96 96) u112 112) 128),Z7261,(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5036 u48 48) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1368,(R Z5626 u96 96),Z1368,Z1368⟩,⟨(R (R Z2346 u110 110) u125 125),Z6849,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3663,(R Z7449 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z644,(R (R Z5320 u48 48) u112 112),Z644,Z644⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5723 u107 107),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2678,Z6943,Z2678,Z2678⟩,⟨Z4266,(R Z7649 u28 28),Z4266,Z4266⟩⟩,⟨⟨(R u82 Z899 82),Z5419,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1879,(R (R Z5817 u48 48) u112 112),Z1879,Z1879⟩,⟨(R u57 Z2939 57),Z7101,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4474,Z7778,Z4474,Z4474⟩⟩⟩,⟨⟨⟨Z271,Z4935,Z271,Z271⟩,⟨(R u71 Z1172 71),(R (R Z5544 u48 48) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),Z6759,(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3376,Z7294,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z431 65),Z5196,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1422 84),(R Z5645 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2512 57),(R Z6872 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3794,Z7476,Z3794,Z3794⟩⟩,⟨⟨Z680,(R Z5351 u96 96),Z680,Z680⟩,⟨(R u98 (R Z1760 u66 66) 98),(R (R (R Z5754 u48 48) u107 107) u112 112),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,⟨Z2764,(R Z6994 u28 28),Z2764,Z2764⟩,⟨Z4311,(R Z7683 u116 116),Z4311,Z4311⟩⟩,⟨⟨(R u84 Z950 84),(R Z5441 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1922,Z5834,Z1922,Z1922⟩,⟨(R u57 Z3020 57),Z7152,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4528 u48 48) u112 112),Z7823,(R (R Z4528 u48 48) u112 112),(R (R Z4528 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4621 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1041,(R Z5475 u107 107),Z1041,Z1041⟩,⟨(R u7 Z1995 7),Z5854,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7193,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4966 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),Z5574,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2251 12),Z6790,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3498,(R Z7357 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z499 12),Z5256,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1499 u125 125),(R Z5679 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2613,Z6897,Z2613,Z2613⟩,⟨(R Z4088 u107 107),(R Z7593 u28 28),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩,⟨⟨(R u12 Z769 12),(R Z5385 u107 107),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R Z1815 u107 107),Z5783,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2856,Z7037,Z2856,Z2856⟩,⟨(R Z4387 u107 107),(R Z7736 u28 28),(R Z4387 u107 107),(R Z4387 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4663 u48 48) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1074,(R (R Z5493 u48 48) u112 112),Z1074,Z1074⟩,⟨Z2036,Z5872,Z2036,Z2036⟩,⟨(R u128 Z3243 128),Z7242,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u7 Z340 7),Z5018,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1317,(R (R Z5608 u96 96) u107 107),Z1317,Z1317⟩,⟨Z2313,Z6826,Z2313,Z2313⟩,⟨Z3608,Z7428,Z3608,Z3608⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5297 u48 48) u112 112),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5699,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2661 u116 116),Z6923,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4224,Z7626,Z4224,Z4224⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5403,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u98 Z1846 98),(R (R (R Z5800 u48 48) u107 107) u112 112),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2884,Z7062,Z2884,Z2884⟩,⟨(R (R Z4436 u96 96) u107 107),(R Z7759 u28 28),(R (R Z4436 u96 96) u107 107),(R (R Z4436 u96 96) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4702,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5514 u48 48) u96 96) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2081 u112 112),Z6743,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3322,Z7275,Z3322,Z3322⟩⟩,⟨⟨Z387,(R (R Z5040 u48 48) u112 112),Z387,Z387⟩,⟨Z1375,(R (R (R Z5632 u48 48) u96 96) u112 112),Z1375,Z1375⟩,⟨Z2415,Z6853,Z2415,Z2415⟩,⟨Z3670,Z7454,Z3670,Z3670⟩⟩,⟨⟨Z650,(R Z5331 u107 107),Z650,Z650⟩,⟨(R u65 Z1703 65),(R (R Z5733 u48 48) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2690 u20 20),Z6968,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z4284,Z7654,Z4284,Z4284⟩⟩,⟨⟨(R u82 Z908 82),Z5425,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1897,(R (R Z5821 u48 48) u112 112),Z1897,Z1897⟩,⟨(R u57 Z2946 57),(R Z7116 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4484,Z7782,Z4484,Z4484⟩⟩⟩,⟨⟨⟨Z293,Z4946,Z293,Z293⟩,⟨Z1182,(R Z5551 u107 107),Z1182,Z1182⟩,⟨(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),Z6763,(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3384,Z7300,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z452 12),Z5208,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5652 u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u121 Z2535 121),(R Z6876 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3822,Z7482,Z3822,Z3822⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5356 u48 48) u112 112),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u98 (R Z1764 u66 66) 98),(R (R Z5761 u48 48) u112 112),(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z6999 u28 28) u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨(R Z4320 u96 96),(R Z7693 u28 28),(R Z4320 u96 96),(R Z4320 u96 96)⟩⟩,⟨⟨(R u84 (R u82 Z997 82) 84),(R (R Z5447 u48 48) u112 112),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R Z5838 u48 48) u112 112),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3030 57),(R Z7156 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4561 u48 48) u112 112),Z7827,(R (R Z4561 u48 48) u112 112),(R (R Z4561 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4628,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1049,(R Z5480 u107 107),Z1049,Z1049⟩,⟨(R u71 Z2010 71),Z5858,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3107,Z7199,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z325 71),(R Z4983 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1270 121),Z5579,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u12 Z2258 12),(R Z6808 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3505,Z7364,Z3505,Z3505⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5274,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1560,Z5686,Z1560,Z1560⟩,⟨Z2621,Z6901,Z2621,Z2621⟩,⟨(R (R Z4096 u48 48) u112 112),Z7598,(R (R Z4096 u48 48) u112 112),(R (R Z4096 u48 48) u112 112)⟩⟩,⟨⟨(R Z782 u48 48),(R Z5389 u107 107),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1823,Z5787,Z1823,Z1823⟩,⟨Z2863,(R Z7043 u28 28),Z2863,Z2863⟩,⟨Z4399,(R Z7740 u28 28),Z4399,Z4399⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4667 u48 48) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150),Z5497,(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150)⟩,⟨(R Z2055 u48 48),Z6718,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u128 Z3247 128),(R Z7251 u28 28),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5022 u48 48) u107 107) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,(R Z5616 u96 96),Z1341,Z1341⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6839 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3613,Z7439,Z3613,Z3613⟩⟩,⟨⟨Z615,Z5304,Z615,Z615⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5703,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2665,Z6929,Z2665,Z2665⟩,⟨Z4240,Z7631,Z4240,Z4240⟩⟩,⟨⟨(R u65 Z851 65),Z5410,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1853,(R Z5806 u107 107),Z1853,Z1853⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7072 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨(R (R (R Z4444 u48 48) u96 96) u112 112),(R Z7763 u28 28),(R (R (R Z4444 u48 48) u96 96) u112 112),(R (R (R Z4444 u48 48) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨Z247,Z4716,Z247,Z247⟩,⟨(R u7 Z1148 7),(R Z5523 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z6748,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3351,Z7280,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z415 65),Z5049,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1385,(R (R (R Z5636 u48 48) u96 96) u112 112),Z1385,Z1385⟩,⟨Z2441,Z6864,Z2441,Z2441⟩,⟨Z3694,(R Z7459 u116 116),Z3694,Z3694⟩⟩,⟨⟨Z654,Z5339,Z654,Z654⟩,⟨(R u98 Z1741 98),(R (R Z5737 u48 48) u112 112),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6975,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R (R Z4288 u48 48) u112 112),Z7672,(R (R Z4288 u48 48) u112 112),(R (R Z4288 u48 48) u112 112)⟩⟩,⟨⟨(R Z940 u20 20),(R Z5431 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1903,Z5825,Z1903,Z1903⟩,⟨(R u121 Z2956 121),(R Z7131 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4494,Z7791,Z4494,Z4494⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4951,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1205 u20 20),(R Z5558 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u98 Z2177 98),Z6770,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3390,Z7323,Z3390,Z3390⟩⟩,⟨⟨Z465,Z5220,Z465,Z465⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5663 u107 107),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2544 121),Z6882,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3854,(R Z7568 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u7 Z707 7),Z5362,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1773,(R (R Z5770 u48 48) u112 112),Z1773,Z1773⟩,⟨Z2827,Z7006,Z2827,Z2827⟩,⟨(R (R Z4342 u48 48) u112 112),Z7712,(R (R Z4342 u48 48) u112 112),(R (R Z4342 u48 48) u112 112)⟩⟩,⟨⟨(R u84 Z1002 84),Z5453,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1954,(R (R Z5842 u48 48) u112 112),Z1954,Z1954⟩,⟨(R u57 Z3034 57),(R Z7161 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4568,Z7831,Z4568,Z4568⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34723 ok34723)
